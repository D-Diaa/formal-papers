module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ContactObstruction
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ExceptionalWitness
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Basic

import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Exceptional Non-Spherical Symmetric Double Flag Obstructions

This module proves Lie-algebraic non-sphericity (`¬ t.IsLieSphericalDoubleFlag ht K J`) for every
proper parabolic subset `J` outside the Littelmann--Stembridge spherical list in the five
exceptional Dynkin types (`G₂`, `F₄`, `E₆`, `E₇`, `E₈`), combining the contact-parabolic
obstruction from `ContactObstruction` with the root-count bound `|Φ⁺| ≤ 2 |Φ_J⁺| + rank`.

The `G₂` and `F₄` obstructions rely purely on root-count bounds and hold over any field `K` of
characteristic `0` (without requiring `IsAlgClosed K`). The `E₆`, `E₇`, and `E₈` obstructions
additionally use the simply-laced contact-parabolic obstruction at the adjoint node and therefore
require `[IsAlgClosed K]`.

## Main declarations

Under `TauCeti.DynkinType`:
* `not_isLieSphericalDoubleFlag_G2`: no proper `J` in type `G₂` is Lie-spherical over any
  characteristic-`0` field `K`.
* `not_isLieSphericalDoubleFlag_F4`: no proper `J` in type `F₄` is Lie-spherical over any
  characteristic-`0` field `K`.
* `not_isLieSphericalDoubleFlag_E6`: no proper `J ∉ {{0}ᶜ, {5}ᶜ}` in type `E₆` is Lie-spherical
  over an algebraically closed field `K` of characteristic `0`.
* `not_isLieSphericalDoubleFlag_E7`: no proper `J ≠ {6}ᶜ` in type `E₇` is Lie-spherical over an
  algebraically closed field `K` of characteristic `0`.
* `not_isLieSphericalDoubleFlag_E8`: no proper `J` in type `E₈` is Lie-spherical over an
  algebraically closed field `K` of characteristic `0`.
-/

public section

open scoped Matrix

namespace TauCeti.DynkinType

universe u

section ExceptionalG2

private theorem g2_root_eq_sum_simple (ht : DynkinType.G2.Valid)
    (γ : Fin DynkinType.G2.numRoots) :
    (DynkinType.G2.rationalRootSystem ht).root γ =
      ∑ i : Fin DynkinType.G2.rank,
        ((g2Coeff γ i : ℤ) : ℚ) •
          (DynkinType.G2.rationalRootSystem ht).root (DynkinType.G2.simpleIndex ht i) := by
  have hZ : (DynkinType.G2.simplyConnectedRootDatum ht).root γ =
      ∑ i : Fin DynkinType.G2.rank,
        g2Coeff γ i •
          (DynkinType.G2.simplyConnectedRootDatum ht).root (DynkinType.G2.simpleIndex ht i) := by
    let γ' : Fin 12 := ⟨γ.1, γ.2⟩
    have h1 : g2Root γ' = ∑ i : Fin 2, g2Coeff γ' i • g2Root (Fin.castAdd 10 i) := by
      rw [Fin.sum_univ_two]
      exact g2Root_eq_smul_add_smul γ'
    rw [simplyConnectedRootDatum_G2, g2SimplyConnectedRootDatum_root]
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact congrArg (fun x ↦ g2Coeff γ' i • g2Root x) (simpleIndex_G2 ht i).symm
  ext k
  have hk := congrFun hZ k
  simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul,
    root_rationalRootSystem] at hk ⊢
  exact_mod_cast hk

private theorem parabolicHeight_G2_compl_singleton (ht : DynkinType.G2.Valid)
    (node : Fin DynkinType.G2.rank) (γ : Fin DynkinType.G2.numRoots) :
    DynkinType.G2.parabolicHeight ht ({node}ᶜ) ((DynkinType.G2.rationalRootSystem ht).root γ) =
      ((g2Coeff γ node : ℤ) : ℚ) := by
  rw [g2_root_eq_sum_simple ht γ, map_sum, Finset.sum_eq_single node]
  · rw [map_smul, smul_eq_mul,
      DynkinType.G2.parabolicHeight_root_simpleIndex_of_notMem ht
        (Set.notMem_compl_iff.mpr (Set.mem_singleton node)), mul_one]
  · intro i _ hne
    rw [map_smul, smul_eq_mul,
      DynkinType.G2.parabolicHeight_root_simpleIndex_of_mem ht (Set.mem_compl hne), mul_zero]
  · intro h; exact (h (Finset.mem_univ node)).elim

/-- Over any field `K` of characteristic `0` (not necessarily algebraically closed), no proper
parabolic subset `J ≠ Set.univ` in type `G₂` is Lie-spherical for the symmetric double flag. -/
theorem not_isLieSphericalDoubleFlag_G2 (ht : DynkinType.G2.Valid)
    (K : Type u) [Field K] [CharZero K]
    {J : Set (Fin DynkinType.G2.rank)} (hJ : J ≠ Set.univ) :
    ¬ DynkinType.G2.IsLieSphericalDoubleFlag ht K J := by
  have hex : ∃ j : Fin DynkinType.G2.rank, j ∉ J := by
    by_contra h
    exact hJ (Set.eq_univ_iff_forall.mpr fun j ↦ by by_contra hj; exact h ⟨j, hj⟩)
  obtain ⟨j, hj⟩ := hex
  have hsub : J ⊆ {j}ᶜ := fun k hk hkj ↦ hj (by rwa [Set.mem_singleton_iff.mp hkj] at hk)
  intro hsph
  have hmax := DynkinType.G2.isLieSphericalDoubleFlag_mono ht K hsub hsph
  let posIdx : Fin 6 → Fin DynkinType.G2.numRoots :=
    fun k ↦ ⟨k.1, by change k.1 < 12; omega⟩
  let g2PosC : Fin 6 → Fin 2 → ℤ :=
    ![![1, 0], ![0, 1], ![1, 1], ![2, 1], ![3, 1], ![3, 2]]
  have hg2_eq : ∀ k : Fin 6, g2Coeff (posIdx k) = g2PosC k := by
    intro k
    change g2Coeff ⟨k.1, by omega⟩ = g2PosC k
    rw [g2Coeff_apply]
    revert k; decide
  have hpos : ∀ k : Fin 6, (DynkinType.G2.rationalBase ht).IsPos (posIdx k) := by
    intro k
    have hsum : (0 : ℤ) < ∑ i : Fin 2, g2PosC k i := by revert k; decide
    have hh : DynkinType.G2.parabolicHeight ht ∅
        ((DynkinType.G2.rationalRootSystem ht).root (posIdx k)) =
        ((∑ i : Fin 2, g2PosC k i : ℤ) : ℚ) := by
      rw [g2_root_eq_sum_simple ht (posIdx k), map_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul,
        DynkinType.G2.parabolicHeight_root_simpleIndex_of_notMem ht (Set.notMem_empty i),
        mul_one, hg2_eq k]
    rw [DynkinType.G2.parabolicHeight_empty_root ht (posIdx k)] at hh
    rw [RootPairing.Base.isPos_iff]
    have hq : (0 : ℚ) < ((DynkinType.G2.rationalBase ht).height (posIdx k) : ℚ) := by
      rw [hh]; exact_mod_cast hsum
    exact_mod_cast hq
  have hcard : ∀ i : Fin 2,
      2 * (Finset.univ.filter fun k : Fin 6 ↦ g2PosC k i = 0).card + 2 < 6 := by decide
  refine not_isLieSphericalDoubleFlag_of_posIdx_filter_card DynkinType.G2 ht K ({j}ᶜ) posIdx
    (fun a b hab ↦ Fin.ext (congrArg (fun x : Fin DynkinType.G2.numRoots ↦ x.1) hab)) (by decide)
    hpos (fun k ↦ g2PosC k j = 0) (fun k hk ↦ ?_) (hcard j) hmax
  rw [parabolicHeight_G2_compl_singleton, hg2_eq k] at hk
  exact_mod_cast hk

end ExceptionalG2

section ExceptionalF4

private def f4PosCoeff : Fin 24 → Fin 4 → ℤ := ![
  ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
  ![0, 0, 1, 1], ![0, 1, 1, 0], ![0, 1, 1, 1], ![0, 1, 2, 0],
  ![0, 1, 2, 1], ![0, 1, 2, 2], ![1, 1, 0, 0], ![1, 1, 1, 0],
  ![1, 1, 1, 1], ![1, 1, 2, 0], ![1, 1, 2, 1], ![1, 1, 2, 2],
  ![1, 2, 2, 0], ![1, 2, 2, 1], ![1, 2, 2, 2], ![1, 2, 3, 1],
  ![1, 2, 3, 2], ![1, 2, 4, 2], ![1, 3, 4, 2], ![2, 3, 4, 2]]

private def f4PosIdx (k : Fin 24) : Fin DynkinType.F4.numRoots :=
  Fin.castAdd 24 k

private theorem f4Root_castAdd_eq_sum (k : Fin 24) :
    f4Root (Fin.castAdd 24 k) =
      ∑ i : Fin 4, f4PosCoeff k i • f4Root (Fin.castAdd 44 i) := by
  revert k; decide

private theorem f4_root_pos_eq_sum_simple (ht : DynkinType.F4.Valid) (k : Fin 24) :
    (DynkinType.F4.rationalRootSystem ht).root (f4PosIdx k) =
      ∑ i : Fin DynkinType.F4.rank,
        ((f4PosCoeff k i : ℤ) : ℚ) •
          (DynkinType.F4.rationalRootSystem ht).root (DynkinType.F4.simpleIndex ht i) := by
  have hZ : (DynkinType.F4.simplyConnectedRootDatum ht).root (f4PosIdx k) =
      ∑ i : Fin DynkinType.F4.rank,
        f4PosCoeff k i •
          (DynkinType.F4.simplyConnectedRootDatum ht).root (DynkinType.F4.simpleIndex ht i) := by
    rw [simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_root]
    refine (f4Root_castAdd_eq_sum k).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact congrArg (fun x ↦ f4PosCoeff k i • f4Root x) (simpleIndex_F4 ht i).symm
  ext r
  have hr := congrFun hZ r
  simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul,
    root_rationalRootSystem] at hr ⊢
  exact_mod_cast hr

private theorem parabolicHeight_F4_pos_compl_singleton (ht : DynkinType.F4.Valid)
    (node : Fin DynkinType.F4.rank) (k : Fin 24) :
    DynkinType.F4.parabolicHeight ht ({node}ᶜ)
        ((DynkinType.F4.rationalRootSystem ht).root (f4PosIdx k)) =
      ((f4PosCoeff k node : ℤ) : ℚ) := by
  rw [f4_root_pos_eq_sum_simple ht k, map_sum, Finset.sum_eq_single node]
  · rw [map_smul, smul_eq_mul,
      DynkinType.F4.parabolicHeight_root_simpleIndex_of_notMem ht
        (Set.notMem_compl_iff.mpr (Set.mem_singleton node)), mul_one]
  · intro i _ hne
    rw [map_smul, smul_eq_mul,
      DynkinType.F4.parabolicHeight_root_simpleIndex_of_mem ht (Set.mem_compl hne), mul_zero]
  · intro h; exact (h (Finset.mem_univ node)).elim

/-- Over any field `K` of characteristic `0` (not necessarily algebraically closed), no proper
parabolic subset `J ≠ Set.univ` in type `F₄` is Lie-spherical for the symmetric double flag. -/
theorem not_isLieSphericalDoubleFlag_F4 (ht : DynkinType.F4.Valid)
    (K : Type u) [Field K] [CharZero K]
    {J : Set (Fin DynkinType.F4.rank)} (hJ : J ≠ Set.univ) :
    ¬ DynkinType.F4.IsLieSphericalDoubleFlag ht K J := by
  have hex : ∃ j : Fin DynkinType.F4.rank, j ∉ J := by
    by_contra h
    exact hJ (Set.eq_univ_iff_forall.mpr fun j ↦ by by_contra hj; exact h ⟨j, hj⟩)
  obtain ⟨j, hj⟩ := hex
  have hsub : J ⊆ {j}ᶜ := fun k hk hkj ↦ hj (by rwa [Set.mem_singleton_iff.mp hkj] at hk)
  intro hsph
  have hmax := DynkinType.F4.isLieSphericalDoubleFlag_mono ht K hsub hsph
  have hpos : ∀ k : Fin 24, (DynkinType.F4.rationalBase ht).IsPos (f4PosIdx k) := by
    intro k
    have hsum : (0 : ℤ) < ∑ i : Fin 4, f4PosCoeff k i := by revert k; decide
    have hh : DynkinType.F4.parabolicHeight ht ∅
        ((DynkinType.F4.rationalRootSystem ht).root (f4PosIdx k)) =
        ((∑ i : Fin 4, f4PosCoeff k i : ℤ) : ℚ) := by
      rw [f4_root_pos_eq_sum_simple ht k, map_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul,
        DynkinType.F4.parabolicHeight_root_simpleIndex_of_notMem ht (Set.notMem_empty i), mul_one]
    rw [DynkinType.F4.parabolicHeight_empty_root ht (f4PosIdx k)] at hh
    rw [RootPairing.Base.isPos_iff]
    have hq : (0 : ℚ) < ((DynkinType.F4.rationalBase ht).height (f4PosIdx k) : ℚ) := by
      rw [hh]; exact_mod_cast hsum
    exact_mod_cast hq
  have hcard : ∀ i : Fin 4,
      2 * (Finset.univ.filter fun k : Fin 24 ↦ f4PosCoeff k i = 0).card + 4 < 24 := by decide
  refine not_isLieSphericalDoubleFlag_of_posIdx_filter_card DynkinType.F4 ht K ({j}ᶜ) f4PosIdx
    (fun a b hab ↦ Fin.ext (congrArg (fun x : Fin DynkinType.F4.numRoots ↦ x.1) hab)) (by decide)
    hpos (fun k ↦ f4PosCoeff k j = 0) (fun k hk ↦ ?_) (hcard j) hmax
  rw [parabolicHeight_F4_pos_compl_singleton] at hk
  exact_mod_cast hk

end ExceptionalF4

section ExceptionalE6

private theorem e6PosIdx_injective (ht : DynkinType.E6.Valid) :
    Function.Injective (e6PosIdx ht) := by
  intro a b hab
  have hcor := congrArg (DynkinType.E6.simplyConnectedRootDatum ht).coroot hab
  have hvec : e6PosVec a = e6PosVec b := by
    ext i
    have hi := congrFun hcor ⟨i.1, i.2⟩
    simpa only [coroot_e6PosIdx] using hi
  have hinj : Function.Injective e6PosVec := by decide
  exact hinj hvec

private theorem not_isLieSphericalDoubleFlag_E6_compl_one (ht : DynkinType.E6.Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ DynkinType.E6.IsLieSphericalDoubleFlag ht K
      ({(⟨1, by decide⟩ : Fin DynkinType.E6.rank)}ᶜ) := by
  let i₀ : Fin DynkinType.E6.rank := ⟨1, by decide⟩
  let θ : Fin DynkinType.E6.numRoots := e6PosIdx ht 35
  let β : Fin DynkinType.E6.numRoots := e6PosIdx ht 34
  have hroot_vec : ∀ k : Fin 36,
      (DynkinType.E6.simplyConnectedRootDatum ht).root (e6PosIdx ht k) =
        fun r : Fin DynkinType.E6.rank ↦ (e6PosVec k ᵥ* CartanMatrix.E 6) r := by
    intro k
    rw [DynkinType.E6.root_eq_coroot_vecMul_cartanMatrix ht isSimplyLaced_E6, coroot_e6PosIdx,
      cartanMatrix_E6]
    rfl
  have hθ : (DynkinType.E6.simplyConnectedRootDatum ht).root θ = Pi.single i₀ 1 := by
    rw [hroot_vec 35]
    have h : ∀ r : Fin 6,
        (e6PosVec 35 ᵥ* CartanMatrix.E 6) r = Pi.single (M := fun _ : Fin 6 ↦ ℤ) 1 1 r := by
      decide
    ext r
    exact h r
  have hadd : (DynkinType.E6.simplyConnectedRootDatum ht).root θ =
      (DynkinType.E6.simplyConnectedRootDatum ht).root (DynkinType.E6.simpleIndex ht i₀) +
        (DynkinType.E6.simplyConnectedRootDatum ht).root β := by
    rw [hroot_vec 35, hroot_vec 34, DynkinType.E6.root_simpleIndex ht i₀, cartanMatrix_E6]
    have h : ∀ r : Fin 6, (e6PosVec 35 ᵥ* CartanMatrix.E 6) r =
        CartanMatrix.E 6 1 r + (e6PosVec 34 ᵥ* CartanMatrix.E 6) r := by decide
    ext r
    exact h r
  exact not_isLieSphericalDoubleFlag_of_simplyLaced_contact isSimplyLaced_E6 K i₀ θ β hθ hadd

/-- Over an algebraically closed field `K` of characteristic `0`, every proper parabolic subset
`J ≠ Set.univ` in type `E₆` other than `{⟨0, _⟩}ᶜ` and `{⟨5, _⟩}ᶜ` is not Lie-spherical for the
symmetric double flag. -/
theorem not_isLieSphericalDoubleFlag_E6 (ht : DynkinType.E6.Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin DynkinType.E6.rank)} (hJ : J ≠ Set.univ)
    (h0 : J ≠ ({(⟨0, by decide⟩ : Fin DynkinType.E6.rank)}ᶜ))
    (h5 : J ≠ ({(⟨5, by decide⟩ : Fin DynkinType.E6.rank)}ᶜ)) :
    ¬ DynkinType.E6.IsLieSphericalDoubleFlag ht K J := by
  let i0 : Fin DynkinType.E6.rank := ⟨0, by decide⟩
  let i1 : Fin DynkinType.E6.rank := ⟨1, by decide⟩
  let i5 : Fin DynkinType.E6.rank := ⟨5, by decide⟩
  by_cases h1 : i1 ∉ J
  · intro hsph
    have hsub : J ⊆ {i1}ᶜ := fun k hk hki ↦ h1 (by rwa [Set.mem_singleton_iff.mp hki] at hk)
    exact not_isLieSphericalDoubleFlag_E6_compl_one ht K
      (DynkinType.E6.isLieSphericalDoubleFlag_mono ht K hsub hsph)
  · by_cases hmid : ∃ j : Fin DynkinType.E6.rank, j ∉ J ∧ (j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4)
    · obtain ⟨j, hj, hjmid⟩ := hmid
      intro hsph
      have hsub : J ⊆ {j}ᶜ := fun k hk hkj ↦ hj (by rwa [Set.mem_singleton_iff.mp hkj] at hk)
      have hmax := DynkinType.E6.isLieSphericalDoubleFlag_mono ht K hsub hsph
      have hcard : ∀ i : Fin 6, i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 →
          2 * (Finset.univ.filter fun k : Fin 36 ↦ e6PosVec k i = 0).card + 6 < 36 := by decide
      refine not_isLieSphericalDoubleFlag_of_posIdx_filter_card DynkinType.E6 ht K ({j}ᶜ)
        (e6PosIdx ht) (e6PosIdx_injective ht) (by decide) (isPos_e6PosIdx ht)
        (fun k ↦ e6PosVec k j = 0) (fun k hk ↦ ?_) (hcard j hjmid) hmax
      rw [parabolicHeight_E6_compl_singleton, coroot_e6PosIdx] at hk
      exact_mod_cast hk
    · -- Otherwise `Jᶜ ⊆ {0, 5}`, so `J ≠ univ, {0}ᶜ, {5}ᶜ` forces `0, 5 ∉ J`.
      have hcompl : ∀ k : Fin DynkinType.E6.rank, k ∉ J → k = i0 ∨ k = i5 := by
        intro k hk
        have hlt : k.1 < 6 := k.2
        by_cases hk0 : k.1 = 0
        · exact Or.inl (Fin.ext hk0)
        · by_cases hk1 : k.1 = 1
          · exact (h1 (by rwa [show i1 = k from Fin.ext hk1.symm])).elim
          · by_cases hk5 : k.1 = 5
            · exact Or.inr (Fin.ext hk5)
            · exact (hmid ⟨k, hk, by omega⟩).elim
      have h05 : i0 ∉ J ∧ i5 ∉ J := by
        by_cases h0J : i0 ∉ J
        · by_cases h5J : i5 ∉ J
          · exact ⟨h0J, h5J⟩
          · exfalso; apply h0; ext k; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            refine ⟨fun hk hk0 ↦ h0J (by subst hk0; exact hk), fun hk ↦ ?_⟩
            by_contra hkn
            rcases hcompl k hkn with rfl | rfl
            · exact hk rfl
            · exact h5J hkn
        · by_cases h5J : i5 ∉ J
          · exfalso; apply h5; ext k; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            refine ⟨fun hk hk5 ↦ h5J (by subst hk5; exact hk), fun hk ↦ ?_⟩
            by_contra hkn
            rcases hcompl k hkn with rfl | rfl
            · exact h0J hkn
            · exact hk rfl
          · exfalso; apply hJ; ext k; simp only [Set.mem_univ, iff_true]
            by_contra hkn
            rcases hcompl k hkn with rfl | rfl
            · exact h0J hkn
            · exact h5J hkn
      intro hsph
      have hsub : J ⊆ ({i0, i5}ᶜ : Set (Fin DynkinType.E6.rank)) := by
        intro k hk hmem
        rcases hmem with rfl | rfl
        · exact h05.1 hk
        · exact h05.2 hk
      have hpair := DynkinType.E6.isLieSphericalDoubleFlag_mono ht K hsub hsph
      have hcard : 2 * (Finset.univ.filter fun k : Fin 36 ↦
          e6PosVec k 0 = 0 ∧ e6PosVec k 5 = 0).card + 6 < 36 := by decide
      have hnn : ∀ k : Fin 36, 0 ≤ e6PosVec k 0 ∧ 0 ≤ e6PosVec k 5 := by decide
      refine not_isLieSphericalDoubleFlag_of_posIdx_filter_card DynkinType.E6 ht K ({i0, i5}ᶜ)
        (e6PosIdx ht) (e6PosIdx_injective ht) (by decide) (isPos_e6PosIdx ht)
        (fun k ↦ e6PosVec k 0 = 0 ∧ e6PosVec k 5 = 0) (fun k hk ↦ ?_) hcard hpair
      rw [parabolicHeight_compl_pair_of_isSimplyLaced isSimplyLaced_E6 (by decide : i0 ≠ i5),
        coroot_e6PosIdx] at hk
      have hsum : e6PosVec k 0 + e6PosVec k 5 = 0 := by
        have hq : ((e6PosVec k 0 + e6PosVec k 5 : ℤ) : ℚ) = 0 := by
          rw [Int.cast_add]; exact hk
        exact_mod_cast hq
      have ⟨hnn0, hnn5⟩ := hnn k
      omega

end ExceptionalE6

section ExceptionalE7

private theorem not_isLieSphericalDoubleFlag_E7_compl_zero (ht : DynkinType.E7.Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ DynkinType.E7.IsLieSphericalDoubleFlag ht K
      ({(⟨0, by decide⟩ : Fin DynkinType.E7.rank)}ᶜ) := by
  let i₀ : Fin DynkinType.E7.rank := ⟨0, by decide⟩
  let θ : Fin DynkinType.E7.numRoots := e7PosIdx 62
  let β : Fin DynkinType.E7.numRoots := e7PosIdx 61
  have hroot_vec : ∀ k : Fin 63,
      (DynkinType.E7.simplyConnectedRootDatum ht).root (e7PosIdx k) =
        fun r : Fin DynkinType.E7.rank ↦ (e7PositiveCoroot k ᵥ* CartanMatrix.E 7) r := by
    intro k
    rw [DynkinType.E7.root_eq_coroot_vecMul_cartanMatrix ht isSimplyLaced_E7, coroot_e7PosIdx,
      cartanMatrix_E7]
    rfl
  have hθ : (DynkinType.E7.simplyConnectedRootDatum ht).root θ = Pi.single i₀ 1 := by
    rw [hroot_vec 62]
    have h : ∀ r : Fin 7,
        (e7PositiveCoroot 62 ᵥ* CartanMatrix.E 7) r =
          Pi.single (M := fun _ : Fin 7 ↦ ℤ) 0 1 r := by decide
    ext r
    exact h r
  have hadd : (DynkinType.E7.simplyConnectedRootDatum ht).root θ =
      (DynkinType.E7.simplyConnectedRootDatum ht).root (DynkinType.E7.simpleIndex ht i₀) +
        (DynkinType.E7.simplyConnectedRootDatum ht).root β := by
    rw [hroot_vec 62, hroot_vec 61, DynkinType.E7.root_simpleIndex ht i₀, cartanMatrix_E7]
    have h : ∀ r : Fin 7, (e7PositiveCoroot 62 ᵥ* CartanMatrix.E 7) r =
        CartanMatrix.E 7 0 r + (e7PositiveCoroot 61 ᵥ* CartanMatrix.E 7) r := by decide
    ext r
    exact h r
  exact not_isLieSphericalDoubleFlag_of_simplyLaced_contact isSimplyLaced_E7 K i₀ θ β hθ hadd

/-- Over an algebraically closed field `K` of characteristic `0`, every proper parabolic subset
`J ≠ Set.univ` in type `E₇` other than `{⟨6, _⟩}ᶜ` is not Lie-spherical for the symmetric double
flag. -/
theorem not_isLieSphericalDoubleFlag_E7 (ht : DynkinType.E7.Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin DynkinType.E7.rank)} (hJ : J ≠ Set.univ)
    (h6 : J ≠ ({(⟨6, by decide⟩ : Fin DynkinType.E7.rank)}ᶜ)) :
    ¬ DynkinType.E7.IsLieSphericalDoubleFlag ht K J := by
  let i0 : Fin DynkinType.E7.rank := ⟨0, by decide⟩
  let i6 : Fin DynkinType.E7.rank := ⟨6, by decide⟩
  have hex : ∃ j : Fin DynkinType.E7.rank, j ∉ J ∧ j ≠ i6 := by
    by_contra h
    have hall : ∀ j : Fin DynkinType.E7.rank, j ≠ i6 → j ∈ J := fun j hj ↦ by
      by_contra hjn; exact h ⟨j, hjn, hj⟩
    by_cases h6J : i6 ∈ J
    · apply hJ; ext k; simp only [Set.mem_univ, iff_true]
      by_cases hk : k = i6
      · rwa [hk]
      · exact hall k hk
    · apply h6; ext k; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun hk hk6 ↦ h6J (by subst hk6; exact hk), hall k⟩
  obtain ⟨j, hj, hj6⟩ := hex
  have hsub : J ⊆ {j}ᶜ := fun k hk hkj ↦ hj (by rwa [Set.mem_singleton_iff.mp hkj] at hk)
  intro hsph
  have hmax := DynkinType.E7.isLieSphericalDoubleFlag_mono ht K hsub hsph
  by_cases hj0 : j = i0
  · subst hj0
    exact not_isLieSphericalDoubleFlag_E7_compl_zero ht K hmax
  · have hmid : 1 ≤ j.1 ∧ j.1 ≤ 5 := by
      have hlt : j.1 < 7 := j.2
      have hne0 : j.1 ≠ 0 := fun h0 ↦ hj0 (Fin.ext h0)
      have hne6 : j.1 ≠ 6 := fun h6' ↦ hj6 (Fin.ext h6')
      omega
    have hcard : ∀ i : Fin 7, 1 ≤ i.1 ∧ i.1 ≤ 5 →
        2 * (Finset.univ.filter fun k : Fin 63 ↦ e7PositiveCoroot k i = 0).card + 7 < 63 := by
      decide
    refine not_isLieSphericalDoubleFlag_of_posIdx_filter_card DynkinType.E7 ht K ({j}ᶜ)
      e7PosIdx
      (fun a b hab ↦ Fin.ext (congrArg (fun x : Fin DynkinType.E7.numRoots ↦ x.1) hab))
      (by decide) (isPos_e7PosIdx ht) (fun k ↦ e7PositiveCoroot k j = 0)
      (fun k hk ↦ ?_) (hcard j hmid) hmax
    rw [parabolicHeight_E7_compl_singleton, coroot_e7PosIdx] at hk
    exact_mod_cast hk

end ExceptionalE7

section ExceptionalE8

private def e8PosVecTable : Fin 12 → Fin 10 → (Fin 8 → ℤ) := ![
  ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1, 1, 0]],
  ![![0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1, 1, 0], ![0, 0, 0, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 0, 0]],
  ![![0, 1, 1, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 1, 0, 0],
    ![0, 1, 1, 1, 1, 0, 0, 0], ![1, 0, 1, 1, 1, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1, 1]],
  ![![0, 0, 1, 1, 1, 1, 1, 0], ![0, 1, 0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 1, 0, 0],
    ![0, 1, 1, 2, 1, 0, 0, 0], ![1, 0, 1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 1, 0, 0, 0],
    ![0, 0, 1, 1, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 1, 0],
    ![0, 1, 1, 2, 1, 1, 0, 0]],
  ![![1, 0, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 0, 0], ![1, 1, 1, 2, 1, 0, 0, 0],
    ![0, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 1, 1, 1, 0], ![0, 1, 1, 2, 2, 1, 0, 0],
    ![1, 0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 2, 1, 1, 0, 0],
    ![1, 1, 2, 2, 1, 0, 0, 0]],
  ![![0, 1, 1, 2, 1, 1, 1, 1], ![0, 1, 1, 2, 2, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 2, 1, 1, 1, 0], ![1, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 2, 2, 1, 1, 0, 0],
    ![0, 1, 1, 2, 2, 1, 1, 1], ![0, 1, 1, 2, 2, 2, 1, 0], ![1, 1, 1, 2, 1, 1, 1, 1],
    ![1, 1, 1, 2, 2, 1, 1, 0]],
  ![![1, 1, 2, 2, 1, 1, 1, 0], ![1, 1, 2, 2, 2, 1, 0, 0], ![0, 1, 1, 2, 2, 2, 1, 1],
    ![1, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 1, 2, 2, 2, 1, 0], ![1, 1, 2, 2, 1, 1, 1, 1],
    ![1, 1, 2, 2, 2, 1, 1, 0], ![1, 1, 2, 3, 2, 1, 0, 0], ![0, 1, 1, 2, 2, 2, 2, 1],
    ![1, 1, 1, 2, 2, 2, 1, 1]],
  ![![1, 1, 2, 2, 2, 1, 1, 1], ![1, 1, 2, 2, 2, 2, 1, 0], ![1, 1, 2, 3, 2, 1, 1, 0],
    ![1, 2, 2, 3, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2, 1, 1],
    ![1, 1, 2, 3, 2, 1, 1, 1], ![1, 1, 2, 3, 2, 2, 1, 0], ![1, 2, 2, 3, 2, 1, 1, 0],
    ![1, 1, 2, 2, 2, 2, 2, 1]],
  ![![1, 1, 2, 3, 2, 2, 1, 1], ![1, 1, 2, 3, 3, 2, 1, 0], ![1, 2, 2, 3, 2, 1, 1, 1],
    ![1, 2, 2, 3, 2, 2, 1, 0], ![1, 1, 2, 3, 2, 2, 2, 1], ![1, 1, 2, 3, 3, 2, 1, 1],
    ![1, 2, 2, 3, 2, 2, 1, 1], ![1, 2, 2, 3, 3, 2, 1, 0], ![1, 1, 2, 3, 3, 2, 2, 1],
    ![1, 2, 2, 3, 2, 2, 2, 1]],
  ![![1, 2, 2, 3, 3, 2, 1, 1], ![1, 2, 2, 4, 3, 2, 1, 0], ![1, 1, 2, 3, 3, 3, 2, 1],
    ![1, 2, 2, 3, 3, 2, 2, 1], ![1, 2, 2, 4, 3, 2, 1, 1], ![1, 2, 3, 4, 3, 2, 1, 0],
    ![1, 2, 2, 3, 3, 3, 2, 1], ![1, 2, 2, 4, 3, 2, 2, 1], ![1, 2, 3, 4, 3, 2, 1, 1],
    ![2, 2, 3, 4, 3, 2, 1, 0]],
  ![![1, 2, 2, 4, 3, 3, 2, 1], ![1, 2, 3, 4, 3, 2, 2, 1], ![2, 2, 3, 4, 3, 2, 1, 1],
    ![1, 2, 2, 4, 4, 3, 2, 1], ![1, 2, 3, 4, 3, 3, 2, 1], ![2, 2, 3, 4, 3, 2, 2, 1],
    ![1, 2, 3, 4, 4, 3, 2, 1], ![2, 2, 3, 4, 3, 3, 2, 1], ![1, 2, 3, 5, 4, 3, 2, 1],
    ![2, 2, 3, 4, 4, 3, 2, 1]],
  ![![1, 3, 3, 5, 4, 3, 2, 1], ![2, 2, 3, 5, 4, 3, 2, 1], ![2, 2, 4, 5, 4, 3, 2, 1],
    ![2, 3, 3, 5, 4, 3, 2, 1], ![2, 3, 4, 5, 4, 3, 2, 1], ![2, 3, 4, 6, 4, 3, 2, 1],
    ![2, 3, 4, 6, 5, 3, 2, 1], ![2, 3, 4, 6, 5, 4, 2, 1], ![2, 3, 4, 6, 5, 4, 3, 1],
    ![2, 3, 4, 6, 5, 4, 3, 2]]]

private def e8PosVec (k : Fin 120) : Fin 8 → ℤ :=
  e8PosVecTable ⟨k.1 / 10, by omega⟩ ⟨k.1 % 10, by omega⟩

private def e8VecCode (x : Fin 8 → ℤ) : ℤ :=
  x 0 + 7 * x 1 + 49 * x 2 + 343 * x 3 + 2401 * x 4 + 16807 * x 5 +
    117649 * x 6 + 823543 * x 7

private theorem e8PosVec_injective : Function.Injective e8PosVec := by
  apply Function.Injective.of_comp (f := e8VecCode)
  decide +kernel

private theorem e8PosVec_norm_chunk (c : Fin 12) (r : Fin 10) :
    (e8PosVec ⟨10 * c.1 + r.1, by omega⟩ ᵥ* CartanMatrix.E 8) ⬝ᵥ
      e8PosVec ⟨10 * c.1 + r.1, by omega⟩ = 2 := by
  fin_cases c <;> decide +kernel +revert

private theorem e8PosVec_norm (k : Fin 120) :
    (e8PosVec k ᵥ* CartanMatrix.E 8) ⬝ᵥ e8PosVec k = 2 := by
  let c : Fin 12 := ⟨k.1 / 10, by omega⟩
  let r : Fin 10 := ⟨k.1 % 10, by omega⟩
  have hk : k = ⟨10 * c.1 + r.1, by omega⟩ := Fin.ext (by dsimp [c, r]; omega)
  rw [hk]
  exact e8PosVec_norm_chunk c r

private theorem e8PosVec_sum_pos (k : Fin 120) : (0 : ℤ) < ∑ i : Fin 8, e8PosVec k i := by
  decide +kernel +revert

private theorem e8PosVec_card_bound : ∀ i : Fin 7,
    2 * (Finset.univ.filter fun k : Fin 120 ↦ e8PosVec k ⟨i.1, by omega⟩ = 0).card + 8 <
      120 := by
  decide +kernel

private noncomputable def e8PosIdx (k : Fin 120) : Fin DynkinType.E8.numRoots :=
  ⟨(exists_e8Coroot_eq (e8PosVec_norm k)).choose.1,
    (exists_e8Coroot_eq (e8PosVec_norm k)).choose.2⟩

private theorem coroot_e8PosIdx (ht : DynkinType.E8.Valid) (k : Fin 120) :
    (DynkinType.E8.simplyConnectedRootDatum ht).coroot (e8PosIdx k) = e8PosVec k := by
  ext i
  rw [simplyConnectedRootDatum_E8, e8SimplyConnectedRootDatum_coroot]
  exact congrFun (exists_e8Coroot_eq (e8PosVec_norm k)).choose_spec i

private theorem not_isLieSphericalDoubleFlag_E8_compl_seven (ht : DynkinType.E8.Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ DynkinType.E8.IsLieSphericalDoubleFlag ht K
      ({(⟨7, by decide⟩ : Fin DynkinType.E8.rank)}ᶜ) := by
  let i₀ : Fin DynkinType.E8.rank := ⟨7, by decide⟩
  let θ : Fin DynkinType.E8.numRoots := e8PosIdx 119
  let β : Fin DynkinType.E8.numRoots := e8PosIdx 118
  have hroot_vec : ∀ k : Fin 120,
      (DynkinType.E8.simplyConnectedRootDatum ht).root (e8PosIdx k) =
        fun r : Fin DynkinType.E8.rank ↦ (e8PosVec k ᵥ* CartanMatrix.E 8) r := by
    intro k
    rw [DynkinType.E8.root_eq_coroot_vecMul_cartanMatrix ht isSimplyLaced_E8, coroot_e8PosIdx,
      cartanMatrix_E8]
    rfl
  have hθ : (DynkinType.E8.simplyConnectedRootDatum ht).root θ = Pi.single i₀ 1 := by
    rw [hroot_vec 119]
    have h : ∀ r : Fin 8,
        (e8PosVec 119 ᵥ* CartanMatrix.E 8) r = Pi.single (M := fun _ : Fin 8 ↦ ℤ) 7 1 r := by
      decide
    ext r
    exact h r
  have hadd : (DynkinType.E8.simplyConnectedRootDatum ht).root θ =
      (DynkinType.E8.simplyConnectedRootDatum ht).root (DynkinType.E8.simpleIndex ht i₀) +
        (DynkinType.E8.simplyConnectedRootDatum ht).root β := by
    rw [hroot_vec 119, hroot_vec 118, DynkinType.E8.root_simpleIndex ht i₀, cartanMatrix_E8]
    have h : ∀ r : Fin 8, (e8PosVec 119 ᵥ* CartanMatrix.E 8) r =
        CartanMatrix.E 8 7 r + (e8PosVec 118 ᵥ* CartanMatrix.E 8) r := by decide
    ext r
    exact h r
  exact not_isLieSphericalDoubleFlag_of_simplyLaced_contact isSimplyLaced_E8 K i₀ θ β hθ hadd

/-- Over an algebraically closed field `K` of characteristic `0`, no proper parabolic subset
`J ≠ Set.univ` in type `E₈` is Lie-spherical for the symmetric double flag. -/
theorem not_isLieSphericalDoubleFlag_E8 (ht : DynkinType.E8.Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin DynkinType.E8.rank)} (hJ : J ≠ Set.univ) :
    ¬ DynkinType.E8.IsLieSphericalDoubleFlag ht K J := by
  have hex : ∃ j : Fin DynkinType.E8.rank, j ∉ J := by
    by_contra h
    exact hJ (Set.eq_univ_iff_forall.mpr fun j ↦ by by_contra hj; exact h ⟨j, hj⟩)
  obtain ⟨j, hj⟩ := hex
  have hsub : J ⊆ {j}ᶜ := fun k hk hkj ↦ hj (by rwa [Set.mem_singleton_iff.mp hkj] at hk)
  intro hsph
  have hmax := DynkinType.E8.isLieSphericalDoubleFlag_mono ht K hsub hsph
  by_cases hj7 : j = ⟨7, by decide⟩
  · subst hj7
    exact not_isLieSphericalDoubleFlag_E8_compl_seven ht K hmax
  · have hjlt : j.1 < 7 := by
      have h8 : j.1 < 8 := j.2
      have hne7 : j.1 ≠ 7 := fun h7 ↦ hj7 (Fin.ext h7)
      omega
    have hinj : Function.Injective e8PosIdx := fun a b hab ↦ by
      have hc := congrArg (DynkinType.E8.simplyConnectedRootDatum ht).coroot hab
      exact e8PosVec_injective (funext fun r ↦ by
        have hr := congrFun hc r
        simpa only [coroot_e8PosIdx] using hr)
    have hpos : ∀ k : Fin 120, (DynkinType.E8.rationalBase ht).IsPos (e8PosIdx k) := by
      intro k
      have hh := parabolicHeight_empty_of_isSimplyLaced (ht := ht) isSimplyLaced_E8 (e8PosIdx k)
      rw [DynkinType.E8.parabolicHeight_empty_root ht (e8PosIdx k), coroot_e8PosIdx] at hh
      rw [RootPairing.Base.isPos_iff]
      have hsum : (0 : ℚ) < ∑ i : Fin DynkinType.E8.rank, (e8PosVec k i : ℚ) := by
        have hz : (0 : ℚ) < ((∑ i : Fin 8, e8PosVec k i : ℤ) : ℚ) := by
          exact_mod_cast e8PosVec_sum_pos k
        rw [Int.cast_sum] at hz
        exact hz
      have hq : (0 : ℚ) < ((DynkinType.E8.rationalBase ht).height (e8PosIdx k) : ℚ) := by
        rw [hh]; exact hsum
      exact_mod_cast hq
    refine not_isLieSphericalDoubleFlag_of_posIdx_filter_card DynkinType.E8 ht K ({j}ᶜ)
      e8PosIdx hinj (by decide) hpos
      (fun k ↦ e8PosVec k j = 0) (fun k hk ↦ ?_) (e8PosVec_card_bound ⟨j.1, hjlt⟩) hmax
    rw [parabolicHeight_compl_singleton_of_isSimplyLaced isSimplyLaced_E8, coroot_e8PosIdx] at hk
    exact_mod_cast hk

end ExceptionalE8

end TauCeti.DynkinType
