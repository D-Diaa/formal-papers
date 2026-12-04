/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ReedMuller.GeneralizedHammingWeight

import PaperLib.InformationTheory.GeneralizedHammingWeight.Coweight
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.NormNum
import TauCeti.InformationTheory.Coding.Additive.SingleCoordinate
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Puncturing–Shortening Duality, Wei Generalized Hamming Weights, and Reed–Muller Prefix Bridge

This module bridges additive and linear code puncturing/shortening operations with Euclidean
orthogonality duality, dimension–distance bounds, Victor K. Wei's generalized Hamming weight
hierarchy and duality partition, and binary Reed–Muller prefix shortening. All results are proved
over standard Lean axioms on canonical `TauCeti.LinearCode`, `TauCeti.AdditiveCode`, and
`TauCeti.reedMullerCode` carriers.

## Main definitions

* `PaperLib.InformationTheory.Coding.shortenSubcodeSupportEquiv`: canonical Hamming-isometric
  linear equivalence between the subcode of words supported in $s$ and `TauCeti.shorten C s`.
* `PaperLib.InformationTheory.Coding.reedMullerPrefixSupport`: coordinate support flat
  $\{x \in \mathbb{F}_2^n \mid \forall j < t,\ x_j = 1\}$ of the canonical $t$-prefix binary
  Reed–Muller subcode.

## Main results

* `linearCode_puncture_carrier_eq`, `linearCode_shorten_carrier_eq`,
  `mem_additivePuncture_iff_mem_linearPuncture`, `mem_additiveShorten_iff_mem_linearShorten`:
  carrier equalities identifying linear puncturing/shortening with additive-code puncturing and
  shortening on underlying additive subgroups.
* `puncture_shorten_orthogonalDual_eq`, `punctureAt_shortenAt_orthogonalDual_eq`,
  `finrank_shorten_compl_sub_dual_eq`, `isSelfOrthogonal_shorten_of_isSelfDual`,
  `euclideanDual_puncture_of_isSelfDual`: Euclidean duality interchanging puncturing and
  shortening, rank–nullity dimension identities, and self-dual specializations.
* `puncture_empty_eq_bot`, `shorten_empty_eq_bot`, `puncture_mono_shorten_le`,
  `hammingNorm_shortenSubcodeSupportEquiv`: functoriality and Hamming isometry.
* `puncture_dimension_distance_bounds`, `finrank_puncture_eq_of_card_compl_lt_hammingMinDist`,
  `finrank_shorten_eq_sSup_subcodeSupport`: dimension–distance bounds, sub-distance dimension
  preservation, and variational shortening dimension.
* `weiGeneralizedWeight_strictMonotone`, `weiGeneralizedWeight_singletonBound`,
  `weiGeneralizedWeight_eq_singletonBound_of_isMDS`, `generalizedHammingWeight_le_shorten`,
  `generalizedHammingWeight_le_puncture_add_card_compl`,
  `generalizedHammingWeight_eq_sInf_shorten_ncard`, `weiDuality_coweight_partition`: Wei's
  generalized Hamming weight hierarchy, shortening/puncturing bounds, and duality partition.
* `reedMuller_finrank_shorten_le_weiMaxDim`, `reedMullerPrefix_shorten_weiDim`,
  `finrank_puncture_reedMullerCode_compl_prefixSupport`: sharp binary Reed–Muller shortening upper
  bound and exact attainment on the prefix flat $S_t$.

## References

* V. K. Wei, *Generalized Hamming weights for linear codes* (1991), *IEEE Transactions on
  Information Theory* 37, no. 5, 1412–1418, doi:10.1109/18.133259.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
  North-Holland Mathematical Library 16, North-Holland, Amsterdam, ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes* (2003), Cambridge
  University Press, Cambridge, ISBN 978-0-521-78280-7.
-/

public section

namespace PaperLib.InformationTheory.Coding

open Submodule TauCeti

/-! ### Section 1: Additive–linear puncturing/shortening bridge, functoriality, and duality -/

section AdditiveLinearBridgeAndDuality

variable {F ι : Type*} [Field F]

/-- Puncturing a linear code agrees at the underlying `AddSubgroup` level with additive-code
puncturing. -/
theorem linearCode_puncture_carrier_eq (C : TauCeti.LinearCode F ι) (s : Set ι) :
    (TauCeti.puncture C s).toAddSubgroup =
      TauCeti.AdditiveCode.puncture C.toAddSubgroup s :=
  TauCeti.LinearCode.puncture_toAddSubgroup C s

/-- Shortening a linear code agrees at the underlying `AddSubgroup` level with additive-code
shortening. -/
theorem linearCode_shorten_carrier_eq (C : TauCeti.LinearCode F ι) (s : Set ι) :
    (TauCeti.shorten C s).toAddSubgroup =
      TauCeti.AdditiveCode.shorten C.toAddSubgroup s :=
  TauCeti.LinearCode.shorten_toAddSubgroup C s

/-- Membership in the additive punctured code coincides with membership in the linear punctured
code. -/
theorem mem_additivePuncture_iff_mem_linearPuncture {C : TauCeti.LinearCode F ι} {s : Set ι}
    {y : s → F} :
    y ∈ TauCeti.AdditiveCode.puncture C.toAddSubgroup s ↔ y ∈ TauCeti.puncture C s := by
  rw [← linearCode_puncture_carrier_eq]
  rfl

/-- Membership in the additive shortened code coincides with membership in the linear shortened
code. -/
theorem mem_additiveShorten_iff_mem_linearShorten {C : TauCeti.LinearCode F ι} {s : Set ι}
    {y : s → F} :
    y ∈ TauCeti.AdditiveCode.shorten C.toAddSubgroup s ↔ y ∈ TauCeti.shorten C s := by
  rw [← linearCode_shorten_carrier_eq]
  rfl

/-- **Fundamental puncturing–shortening orthogonal duality**: for any linear code `C` on a finite
coordinate set `ι` and retained coordinate subset `s : Set ι`, Euclidean duality interchanges
`TauCeti.puncture` and `TauCeti.shorten`, both agree with the underlying `TauCeti.AdditiveCode`
carriers, and shortening on `s` and puncturing on `sᶜ` satisfy the rank–nullity identity
$\dim_F C_s + \dim_F C^{s^c} = \dim_F C$. -/
theorem puncture_shorten_orthogonalDual_eq [Fintype ι] (C : TauCeti.LinearCode F ι) (s : Set ι)
    [Fintype s] :
    (TauCeti.puncture C s).euclideanDual = TauCeti.shorten C.euclideanDual s ∧
      (TauCeti.shorten C s).euclideanDual = TauCeti.puncture C.euclideanDual s ∧
      (TauCeti.puncture C s).toAddSubgroup = TauCeti.AdditiveCode.puncture C.toAddSubgroup s ∧
      (TauCeti.shorten C s).toAddSubgroup = TauCeti.AdditiveCode.shorten C.toAddSubgroup s ∧
      Module.finrank F (TauCeti.shorten C s) + Module.finrank F (TauCeti.puncture C sᶜ) =
        Module.finrank F C :=
  ⟨TauCeti.euclideanDual_puncture s C, TauCeti.euclideanDual_shorten s C,
    linearCode_puncture_carrier_eq C s, linearCode_shorten_carrier_eq C s,
    TauCeti.finrank_shorten_add_finrank_puncture_compl C s⟩

/-- Single-coordinate puncturing–shortening Euclidean duality and rank–nullity dimension split. -/
theorem punctureAt_shortenAt_orthogonalDual_eq [Fintype ι] [DecidableEq ι]
    (C : TauCeti.LinearCode F ι) (i : ι) :
    (TauCeti.punctureAt C i).euclideanDual = TauCeti.shortenAt C.euclideanDual i ∧
      (TauCeti.shortenAt C i).euclideanDual = TauCeti.punctureAt C.euclideanDual i ∧
      Module.finrank F (TauCeti.shortenAt C i) + Module.finrank F (TauCeti.puncture C {i}) =
        Module.finrank F C := by
  have hrn :
      Module.finrank F (TauCeti.shortenAt C i) + Module.finrank F (TauCeti.puncture C {i}) =
        Module.finrank F C := by
    have h := TauCeti.finrank_shorten_add_finrank_puncture_compl C ({i}ᶜ : Set ι)
    rw [compl_compl] at h
    rw [TauCeti.shortenAt_def]
    exact h
  exact ⟨TauCeti.euclideanDual_punctureAt C i, TauCeti.euclideanDual_shortenAt C i, hrn⟩

/-- Integer dimension-difference identity between shortening a linear code on `sᶜ` and shortening
its Euclidean dual on `s`: $\dim_F C_{s^c} - \dim_F (C^\perp)_s = \dim_F C - |s|$. -/
theorem finrank_shorten_compl_sub_dual_eq [Fintype ι] (C : TauCeti.LinearCode F ι) (s : Set ι) :
    (Module.finrank F (TauCeti.shorten C sᶜ) : ℤ) -
        (Module.finrank F (TauCeti.shorten C.euclideanDual s) : ℤ) =
      (Module.finrank F C : ℤ) - (s.ncard : ℤ) := by
  have h := InformationTheory.finrank_shorten_compl_sub_scaledDual C (1 : ι → Fˣ) s
  rwa [InformationTheory.scaledDual_one] at h

/-- Shortening a Euclidean self-dual linear code on any retained coordinate subset produces a
Euclidean self-orthogonal code. -/
theorem isSelfOrthogonal_shorten_of_isSelfDual [Fintype ι] {C : TauCeti.LinearCode F ι}
    (hC : C.IsSelfDual) (s : Set ι) [Fintype s] :
    (TauCeti.shorten C s).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le, TauCeti.euclideanDual_shorten s C,
    ← Submodule.isSelfDual_iff.mp hC]
  exact TauCeti.shorten_le_puncture C s

/-- For a Euclidean self-dual linear code `C`, the Euclidean dual of `puncture C s` equals
`shorten C s` and lies inside `puncture C s`. -/
theorem euclideanDual_puncture_of_isSelfDual [Fintype ι] {C : TauCeti.LinearCode F ι}
    (hC : C.IsSelfDual) (s : Set ι) [Fintype s] :
    (TauCeti.puncture C s).euclideanDual = TauCeti.shorten C s ∧
      (TauCeti.puncture C s).euclideanDual ≤ TauCeti.puncture C s := by
  have heq : (TauCeti.puncture C s).euclideanDual = TauCeti.shorten C s := by
    rw [TauCeti.euclideanDual_puncture s C, ← Submodule.isSelfDual_iff.mp hC]
  exact ⟨heq, heq.le.trans (TauCeti.shorten_le_puncture C s)⟩

/-- Puncturing any linear code onto the empty coordinate set yields the zero code `⊥`. -/
@[scoped simp]
theorem puncture_empty_eq_bot (C : TauCeti.LinearCode F ι) :
    TauCeti.puncture C (∅ : Set ι) = ⊥ := by
  ext y
  simp only [Submodule.mem_bot]
  exact ⟨fun _ ↦ Subsingleton.elim y 0, fun hy ↦ hy ▸ (TauCeti.puncture C (∅ : Set ι)).zero_mem⟩

/-- Shortening any linear code onto the empty coordinate set yields the zero code `⊥`. -/
@[scoped simp]
theorem shorten_empty_eq_bot (C : TauCeti.LinearCode F ι) :
    TauCeti.shorten C (∅ : Set ι) = ⊥ := by
  ext y
  simp only [Submodule.mem_bot]
  exact ⟨fun _ ↦ Subsingleton.elim y 0, fun hy ↦ hy ▸ (TauCeti.shorten C (∅ : Set ι)).zero_mem⟩

/-- Monotonicity and inclusion relations for puncturing and shortening under subcode inclusion. -/
theorem puncture_mono_shorten_le {C D : TauCeti.LinearCode F ι} (hCD : C ≤ D) (s : Set ι) :
    TauCeti.shorten C s ≤ TauCeti.puncture C s ∧
      TauCeti.puncture C s ≤ TauCeti.puncture D s ∧
      TauCeti.shorten C s ≤ TauCeti.shorten D s :=
  ⟨TauCeti.shorten_le_puncture C s, TauCeti.puncture_mono hCD s, TauCeti.shorten_mono hCD s⟩

/-- Canonical linear equivalence between the ambient subcode of words in `C` vanishing outside `s`
and the shortened code `TauCeti.shorten C s`, given by coordinate restriction and zero extension. -/
noncomputable def shortenSubcodeSupportEquiv (C : TauCeti.LinearCode F ι) (s : Set ι) :
    (C ⊓ Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule F F) : Submodule F (ι → F)) ≃ₗ[F]
      TauCeti.shorten C s where
  toFun x :=
    ⟨fun j : s ↦ (x : ι → F) j.1,
      TauCeti.mem_shorten.mpr
        ⟨x.1, x.2.1, fun i hi ↦ by simpa using Submodule.mem_pi.mp x.2.2 i hi, fun _ ↦ rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y :=
    ⟨Subtype.val.extend (y : s → F) 0,
      Submodule.mem_inf.mpr
        ⟨TauCeti.mem_shorten_iff_extend_mem.mp y.2,
          Submodule.mem_pi.mpr fun i hi ↦ by
            have h0 : Subtype.val.extend (y : s → F) 0 i = 0 :=
              Function.extend_val_apply' hi
            simpa using h0⟩⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    change Subtype.val.extend (fun j : s ↦ (x : ι → F) j.1) 0 i = (x : ι → F) i
    by_cases hi : i ∈ s
    · exact Subtype.val_injective.extend_apply (fun j : s ↦ (x : ι → F) j.1) 0 ⟨i, hi⟩
    · have hx0 : (x : ι → F) i = 0 := by
        simpa using Submodule.mem_pi.mp x.2.2 i hi
      rw [Function.extend_val_apply' hi, hx0]
      rfl
  right_inv y := by
    apply Subtype.ext
    ext j
    exact Subtype.val_injective.extend_apply (y : s → F) 0 j

/-- Coordinate evaluation formula for `shortenSubcodeSupportEquiv`. -/
theorem shortenSubcodeSupportEquiv_def (C : TauCeti.LinearCode F ι) (s : Set ι)
    (x : (C ⊓ Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule F F) : Submodule F (ι → F))) :
    ((shortenSubcodeSupportEquiv C s x : TauCeti.shorten C s) : s → F) =
      fun j : s ↦ (x : ι → F) j.1 := by
  rfl

/-- Applying `shortenSubcodeSupportEquiv` restricts a word vanishing outside `s` to `s`. -/
@[simp]
theorem shortenSubcodeSupportEquiv_apply (C : TauCeti.LinearCode F ι) (s : Set ι)
    (x : (C ⊓ Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule F F) : Submodule F (ι → F))) (j : s) :
    ((shortenSubcodeSupportEquiv C s x : TauCeti.shorten C s) : s → F) j = (x : ι → F) j.1 := by
  rfl

/-- Applying the inverse of `shortenSubcodeSupportEquiv` extends a shortened word by zero outside
`s`. -/
@[simp]
theorem shortenSubcodeSupportEquiv_symm_apply (C : TauCeti.LinearCode F ι) (s : Set ι)
    (y : TauCeti.shorten C s) :
    (((shortenSubcodeSupportEquiv C s).symm y :
        (C ⊓ Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule F F) : Submodule F (ι → F))) : ι → F) =
      Subtype.val.extend (y : s → F) 0 := by
  rfl

/-- `shortenSubcodeSupportEquiv` preserves Hamming weight. -/
theorem hammingNorm_shortenSubcodeSupportEquiv [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) (s : Set ι) [DecidablePred (· ∈ s)]
    (x : (C ⊓ Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule F F) : Submodule F (ι → F))) :
    hammingNorm ((shortenSubcodeSupportEquiv C s x : TauCeti.shorten C s) : s → F) =
      hammingNorm (x : ι → F) := by
  have hsplit := TauCeti.hammingNorm_eq_domRestrict_add_domRestrict_compl s (x : ι → F)
  have hzero : sᶜ.domRestrict (x : ι → F) = 0 := by
    ext i
    simpa using Submodule.mem_pi.mp x.2.2 i.1 i.2
  rw [hzero, hammingNorm_zero, add_zero] at hsplit
  exact hsplit.symm

end AdditiveLinearBridgeAndDuality

/-! ### Section 2: Dimension–distance bounds and dimension preservation -/

section DimensionDistanceBounds

variable {F ι : Type*} [Field F]

/-- **Comprehensive puncturing–shortening dimension and minimum-distance bounds**: for any linear
code `C` over a field `F` on a finite index set `ι` and any retained subset `s : Set ι`, puncturing
and shortening each drop the dimension by at most `|sᶜ|`, puncturing drops the minimum Hamming
distance by at most `|sᶜ|`, and shortening preserves or increases minimum distance whenever the
shortened code is nonzero. -/
theorem puncture_dimension_distance_bounds [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) (s : Set ι) [DecidablePred (· ∈ s)] :
    Module.finrank F (TauCeti.puncture C s) ≤ Module.finrank F C ∧
      Module.finrank F C ≤ Module.finrank F (TauCeti.puncture C s) + sᶜ.ncard ∧
      Module.finrank F (TauCeti.shorten C s) ≤ Module.finrank F C ∧
      Module.finrank F C ≤ Module.finrank F (TauCeti.shorten C s) + sᶜ.ncard ∧
      Set.hammingMinDist (C : Set (ι → F)) ≤
        Set.hammingMinDist (TauCeti.puncture C s : Set (s → F)) + Fintype.card ↥sᶜ ∧
      (TauCeti.shorten C s ≠ ⊥ →
        Set.hammingMinDist (C : Set (ι → F)) ≤
          Set.hammingMinDist (TauCeti.shorten C s : Set (s → F))) :=
  ⟨TauCeti.finrank_puncture_le C s,
    TauCeti.finrank_le_finrank_puncture_add_ncard_compl C s,
    TauCeti.finrank_shorten_le C s,
    TauCeti.finrank_le_finrank_shorten_add_ncard_compl C s,
    TauCeti.hammingMinDist_le_hammingMinDist_puncture_add_card_compl C s,
    fun hS ↦ TauCeti.hammingMinDist_le_hammingMinDist_shorten C s hS⟩

/-- **Dimension preservation under sub-distance puncturing**: if `C ≠ ⊥` and fewer than
`d_min(C)` coordinates are deleted (`|sᶜ| < d_min(C)`), then puncturing `C` to `s` preserves its
dimension. -/
theorem finrank_puncture_eq_of_card_compl_lt_hammingMinDist [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {s : Set ι} [DecidablePred (· ∈ s)] (hC : C ≠ ⊥)
    (hs : Fintype.card ↥sᶜ < (C : Set (ι → F)).hammingMinDist) :
    Module.finrank F (TauCeti.puncture C s) = Module.finrank F C := by
  refine TauCeti.finrank_puncture_eq C s fun x hx hxs ↦ ?_
  by_contra hx0
  have hspan_le : Submodule.span F ({x} : Set (ι → F)) ≤ C :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hspan_dim : Module.finrank F (Submodule.span F ({x} : Set (ι → F))) = 1 :=
    finrank_span_singleton hx0
  have hghw_le : TauCeti.generalizedHammingWeight C 1 ≤ (Function.support x).ncard := by
    rw [← TauCeti.subcodeSupport_span_singleton (F := F) x]
    exact TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hspan_le hspan_dim
  have hsupp_sub : Function.support x ⊆ sᶜ := fun i hi his ↦ hi (hxs ⟨i, his⟩)
  have hncard_le : (Function.support x).ncard ≤ Fintype.card ↥sᶜ := by
    calc
      (Function.support x).ncard ≤ sᶜ.ncard := Set.ncard_le_ncard hsupp_sub
      _ = Fintype.card ↥sᶜ := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hC] at hghw_le
  omega

/-- Variational characterization of the shortened dimension: `finrank F (TauCeti.shorten C s)`
equals the supremum of dimensions of subcodes `D ≤ C` whose coordinate support lies in `s`. -/
theorem finrank_shorten_eq_sSup_subcodeSupport [Finite ι] (C : TauCeti.LinearCode F ι)
    (s : Set ι) :
    Module.finrank F (TauCeti.shorten C s) =
      sSup {r : ℕ | ∃ D ≤ C, TauCeti.subcodeSupport D ⊆ s ∧ Module.finrank F D = r} := by
  have hbdd :
      BddAbove {r : ℕ | ∃ D ≤ C, TauCeti.subcodeSupport D ⊆ s ∧ Module.finrank F D = r} := by
    refine ⟨Module.finrank F (TauCeti.shorten C s), ?_⟩
    rintro r ⟨D, hDC, hsupp, rfl⟩
    exact TauCeti.finrank_le_finrank_shorten_of_subcodeSupport_subset hDC hsupp
  obtain ⟨D₀, hD₀C, hD₀dim, hD₀supp⟩ :=
    TauCeti.exists_subcode_finrank_eq_and_subcodeSupport_subset C (S := s) le_rfl
  have hmem :
      Module.finrank F (TauCeti.shorten C s) ∈
        {r : ℕ | ∃ D ≤ C, TauCeti.subcodeSupport D ⊆ s ∧ Module.finrank F D = r} :=
    ⟨D₀, hD₀C, hD₀supp, hD₀dim⟩
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ ?_)
  rintro r ⟨D, hDC, hsupp, rfl⟩
  exact TauCeti.finrank_le_finrank_shorten_of_subcodeSupport_subset hDC hsupp

end DimensionDistanceBounds

/-! ### Section 3: Wei generalized Hamming weight hierarchy, operations, and duality -/

section WeiHierarchyAndDuality

variable {F ι : Type*} [Field F]

/-- **Wei's strict monotonicity and gap inequality**: on `0 ≤ r ≤ dim_F C`, the generalized Hamming
weights `TauCeti.generalizedHammingWeight C` are strictly increasing and satisfy the gap bound
`d_r(C) + m ≤ d_{r + m}(C)` whenever `r + m ≤ dim_F C`. -/
theorem weiGeneralizedWeight_strictMonotone [Finite ι] (C : TauCeti.LinearCode F ι) :
    StrictMonoOn (TauCeti.generalizedHammingWeight C) (Set.Iic (Module.finrank F C)) ∧
      (∀ {i j : ℕ}, i < j → j ≤ Module.finrank F C →
        TauCeti.generalizedHammingWeight C i < TauCeti.generalizedHammingWeight C j) ∧
      (∀ {r m : ℕ}, r + m ≤ Module.finrank F C →
        TauCeti.generalizedHammingWeight C r + m ≤
          TauCeti.generalizedHammingWeight C (r + m)) := by
  refine ⟨fun i _ j hj hij ↦ TauCeti.generalizedHammingWeight_strictMonoOn C hij hj,
    fun hij hj ↦ TauCeti.generalizedHammingWeight_strictMonoOn C hij hj, ?_⟩
  intro r m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hrm
    have hprev := ih (by omega)
    have hstep := TauCeti.generalizedHammingWeight_lt_succ C (r := r + m) (by omega)
    have hadd : r + (m + 1) = r + m + 1 := by omega
    rw [hadd]
    omega

/-- **Wei's generalized Singleton bound** together with the dimension lower bound and ambient
length upper bound: for `r ≤ dim_F C`, `r ≤ d_r(C) ≤ n - k + r` and `d_r(C) ≤ n`. -/
theorem weiGeneralizedWeight_singletonBound [Fintype ι] (C : TauCeti.LinearCode F ι) {r : ℕ}
    (hr : r ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight C r ≤ Fintype.card ι - Module.finrank F C + r ∧
      r ≤ TauCeti.generalizedHammingWeight C r ∧
      TauCeti.generalizedHammingWeight C r ≤ Fintype.card ι :=
  ⟨TauCeti.generalizedHammingWeight_le_card_sub_finrank_add C hr,
    TauCeti.le_generalizedHammingWeight_self C hr,
    TauCeti.generalizedHammingWeight_le_card C hr⟩

/-- An MDS linear code attains Wei's generalized Singleton bound at every positive index
`1 ≤ r ≤ dim_F C`. -/
theorem weiGeneralizedWeight_eq_singletonBound_of_isMDS [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} (hMDS : TauCeti.IsMDS C) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight C r = Fintype.card ι - Module.finrank F C + r :=
  TauCeti.generalizedHammingWeight_eq_of_isMDS hMDS hr1 hr

/-- **Monotonicity of generalized Hamming weights under shortening**: for any coordinate subset `s`
and `r ≤ dim_F (shorten C s)`, shortening never decreases the `r`-th generalized Hamming weight. -/
theorem generalizedHammingWeight_le_shorten [Finite ι] (C : TauCeti.LinearCode F ι) (s : Set ι)
    {r : ℕ} (hr : r ≤ Module.finrank F (TauCeti.shorten C s)) :
    TauCeti.generalizedHammingWeight C r ≤
      TauCeti.generalizedHammingWeight (TauCeti.shorten C s) r := by
  let _ := Fintype.ofFinite ι
  obtain ⟨D, hDS, hDdim, hDsupp⟩ :=
    TauCeti.exists_subcode_ncard_subcodeSupport_eq (TauCeti.shorten C s) hr
  let N : TauCeti.LinearCode F ι := C ⊓ Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule F F)
  let e := shortenSubcodeSupportEquiv C s
  let D₀ : Submodule F (TauCeti.shorten C s) := D.comap (TauCeti.shorten C s).subtype
  let D' : TauCeti.LinearCode F ι := (D₀.map e.symm.toLinearMap).map N.subtype
  have hD'_le : D' ≤ C := (Submodule.map_subtype_le N _).trans inf_le_left
  have hD₀_map : D₀.map (TauCeti.shorten C s).subtype = D :=
    Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hDS)
  have hD'_dim : Module.finrank F D' = r := by
    rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
    have hfin := Submodule.finrank_map_subtype_eq (TauCeti.shorten C s) D₀
    rw [hD₀_map, hDdim] at hfin
    exact hfin.symm
  have hsupp_sub : TauCeti.subcodeSupport D' ⊆ Subtype.val '' TauCeti.subcodeSupport D := by
    intro i hi'
    rcases TauCeti.mem_subcodeSupport.mp hi' with ⟨x, hx, hxi⟩
    rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Submodule.mem_map.mp hu with ⟨y, hy, rfl⟩
    have hyD : (y : s → F) ∈ D := hy
    have hi : i ∈ s := by
      by_contra his
      apply hxi
      change ((e.symm y : N) : ι → F) i = 0
      rw [shortenSubcodeSupportEquiv_symm_apply, Function.extend_val_apply' his]
      rfl
    refine ⟨⟨i, hi⟩, TauCeti.mem_subcodeSupport.mpr ⟨(y : s → F), hyD, ?_⟩, rfl⟩
    have hval : ((e.symm y : N) : ι → F) i = (y : s → F) ⟨i, hi⟩ := by
      rw [shortenSubcodeSupportEquiv_symm_apply]
      exact Subtype.val_injective.extend_apply (y : s → F) 0 ⟨i, hi⟩
    rwa [← hval]
  calc
    TauCeti.generalizedHammingWeight C r ≤ (TauCeti.subcodeSupport D').ncard :=
      TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hD'_le hD'_dim
    _ ≤ (Subtype.val '' TauCeti.subcodeSupport D).ncard := Set.ncard_le_ncard hsupp_sub
    _ = (TauCeti.subcodeSupport D).ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    _ = TauCeti.generalizedHammingWeight (TauCeti.shorten C s) r := hDsupp

/-- **Puncturing perturbation bound for generalized Hamming weights**: puncturing `C` to `s`
decreases the `r`-th generalized Hamming weight by at most `|sᶜ|`, whenever
`r ≤ dim_F (puncture C s)`. -/
theorem generalizedHammingWeight_le_puncture_add_card_compl [Fintype ι]
    (C : TauCeti.LinearCode F ι) (s : Set ι) [DecidablePred (· ∈ s)] {r : ℕ}
    (hr : r ≤ Module.finrank F (TauCeti.puncture C s)) :
    TauCeti.generalizedHammingWeight C r ≤
      TauCeti.generalizedHammingWeight (TauCeti.puncture C s) r + Fintype.card ↥sᶜ := by
  classical
  obtain ⟨D, hDP, hDdim, hDsupp⟩ :=
    TauCeti.exists_subcode_ncard_subcodeSupport_eq (TauCeti.puncture C s) hr
  let b : Module.Basis (Fin r) F D := Module.finBasisOfFinrankEq F D hDdim
  have hlift_ex : ∀ k : Fin r, ∃ x ∈ C, ∀ j : s, x j.1 = (b k : s → F) j := fun k ↦
    TauCeti.mem_puncture.mp (hDP (b k).2)
  let lift : Fin r → (ι → F) := fun k ↦ Classical.choose (hlift_ex k)
  have hlift_mem : ∀ k : Fin r, lift k ∈ C := fun k ↦ (Classical.choose_spec (hlift_ex k)).1
  have hlift_eq : ∀ k : Fin r, ∀ j : s, lift k j.1 = (b k : s → F) j :=
    fun k ↦ (Classical.choose_spec (hlift_ex k)).2
  let res : (ι → F) →ₗ[F] (s → F) := LinearMap.funLeft F F (Subtype.val : s → ι)
  have hres_lift : res ∘ lift = (fun k : Fin r ↦ (b k : s → F)) := by
    ext k j
    exact hlift_eq k j
  have hli_b : LinearIndependent F (fun k : Fin r ↦ (b k : s → F)) :=
    b.linearIndependent.map' D.subtype D.ker_subtype
  have hli_lift : LinearIndependent F lift :=
    LinearIndependent.of_comp res (by rwa [hres_lift])
  let D' : TauCeti.LinearCode F ι := Submodule.span F (Set.range lift)
  have hD'_le : D' ≤ C := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hlift_mem k)
  have hD'_dim : Module.finrank F D' = r := by
    rw [finrank_span_eq_card hli_lift, Fintype.card_fin]
  have hres_mem : ∀ x ∈ D', res x ∈ D := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by simpa [map_add] using D.add_mem hu hv)
      (fun a u _ hu ↦ by simpa [map_smul] using D.smul_mem a hu) hx
    rintro _ ⟨k, rfl⟩
    have hk : res (lift k) = (b k : s → F) := congrFun hres_lift k
    rw [hk]
    exact (b k).2
  have hsupp_sub :
      TauCeti.subcodeSupport D' ⊆ (Subtype.val '' TauCeti.subcodeSupport D) ∪ sᶜ := by
    intro i hi'
    rcases TauCeti.mem_subcodeSupport.mp hi' with ⟨x, hx, hxi⟩
    by_cases hi : i ∈ s
    · refine Or.inl ⟨⟨i, hi⟩, TauCeti.mem_subcodeSupport.mpr ⟨res x, hres_mem x hx, ?_⟩, rfl⟩
      exact hxi
    · exact Or.inr hi
  have hsc_card : sᶜ.ncard = Fintype.card ↥sᶜ := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  calc
    TauCeti.generalizedHammingWeight C r ≤ (TauCeti.subcodeSupport D').ncard :=
      TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hD'_le hD'_dim
    _ ≤ ((Subtype.val '' TauCeti.subcodeSupport D) ∪ sᶜ).ncard :=
      Set.ncard_le_ncard hsupp_sub
    _ ≤ (Subtype.val '' TauCeti.subcodeSupport D).ncard + sᶜ.ncard :=
      Set.ncard_union_le _ _
    _ = (TauCeti.subcodeSupport D).ncard + Fintype.card ↥sᶜ := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, hsc_card]
    _ = TauCeti.generalizedHammingWeight (TauCeti.puncture C s) r + Fintype.card ↥sᶜ := by
      rw [hDsupp]

/-- Infimum-shortening characterization of `TauCeti.generalizedHammingWeight C r`: for
`r ≤ dim_F C`, `d_r(C)` is the smallest cardinality of a coordinate subset `s` for which the
shortened code `TauCeti.shorten C s` has dimension at least `r`. -/
theorem generalizedHammingWeight_eq_sInf_shorten_ncard [Finite ι] (C : TauCeti.LinearCode F ι)
    {r : ℕ} (hr : r ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight C r =
      sInf {m : ℕ | ∃ s : Set ι, s.ncard = m ∧ r ≤ Module.finrank F (TauCeti.shorten C s)} := by
  let _ := Fintype.ofFinite ι
  have hcard := TauCeti.generalizedHammingWeight_le_card C hr
  have hmem :
      TauCeti.generalizedHammingWeight C r ∈
        {m : ℕ | ∃ s : Set ι, s.ncard = m ∧ r ≤ Module.finrank F (TauCeti.shorten C s)} :=
    (TauCeti.generalizedHammingWeight_le_iff_exists_shorten hr hcard).mp le_rfl
  refine le_antisymm (le_csInf ⟨_, hmem⟩ ?_) (Nat.sInf_le hmem)
  rintro m ⟨s, hs, hrm⟩
  have hm_le : m ≤ Fintype.card ι := by
    rw [← hs]
    simpa using Set.ncard_le_ncard (Set.subset_univ s)
  exact (TauCeti.generalizedHammingWeight_le_iff_exists_shorten hr hm_le).mpr ⟨s, hs, hrm⟩

/-- **Wei's duality partition theorem**: for any linear code `C` of length `n = Fintype.card ι` and
dimension `k = Module.finrank F C`, the primal generalized Hamming weight set
$\{d_r(C) \mid 1 \le r \le k\}$ and the dual complement set
$\{n + 1 - d_s(C^\perp) \mid 1 \le s \le n - k\}$ form a disjoint partition of $\{1, \dots, n\}$
of cardinalities `k` and `n - k`. -/
theorem weiDuality_coweight_partition [Fintype ι] (C : TauCeti.LinearCode F ι) :
    Disjoint
        ((Finset.Icc 1 (Module.finrank F C)).image (TauCeti.generalizedHammingWeight C))
        ((Finset.Icc 1 (Module.finrank F C.euclideanDual)).image
          fun s ↦ Fintype.card ι + 1 - TauCeti.generalizedHammingWeight C.euclideanDual s) ∧
      ((Finset.Icc 1 (Module.finrank F C)).image (TauCeti.generalizedHammingWeight C)) ∪
        ((Finset.Icc 1 (Module.finrank F C.euclideanDual)).image
          fun s ↦ Fintype.card ι + 1 - TauCeti.generalizedHammingWeight C.euclideanDual s) =
        Finset.Icc 1 (Fintype.card ι) ∧
      ((Finset.Icc 1 (Module.finrank F C)).image (TauCeti.generalizedHammingWeight C)).card =
        Module.finrank F C ∧
      ((Finset.Icc 1 (Module.finrank F C.euclideanDual)).image
        fun s ↦ Fintype.card ι + 1 - TauCeti.generalizedHammingWeight C.euclideanDual s).card =
        Fintype.card ι - Module.finrank F C := by
  let P : Finset ℕ :=
    (Finset.Icc 1 (Module.finrank F C)).image (TauCeti.generalizedHammingWeight C)
  let Q : Finset ℕ :=
    (Finset.Icc 1 (Module.finrank F C.euclideanDual)).image
      fun s ↦ Fintype.card ι + 1 - TauCeti.generalizedHammingWeight C.euclideanDual s
  have hP_eq : P = TauCeti.ghwFinset C := by
    rw [TauCeti.ghwFinset_def]
  have hQ_eq :
      Q = (TauCeti.ghwFinset C.euclideanDual).image (fun d ↦ Fintype.card ι + 1 - d) := by
    rw [TauCeti.ghwFinset_def, Finset.image_image]
    rfl
  have hP_sdiff : P = Finset.Icc 1 (Fintype.card ι) \ Q := by
    rw [hP_eq, hQ_eq]
    exact TauCeti.ghwFinset_eq_sdiff_image_euclideanDual C
  have hQ_sub : Q ⊆ Finset.Icc 1 (Fintype.card ι) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hsk⟩
    have hd1 := TauCeti.one_le_generalizedHammingWeight C.euclideanDual hs1 hsk
    have hdn := TauCeti.generalizedHammingWeight_le_card C.euclideanDual hsk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj : Disjoint P Q := by
    rw [hP_sdiff]
    exact Finset.sdiff_disjoint
  have hunion : P ∪ Q = Finset.Icc 1 (Fintype.card ι) := by
    rw [hP_sdiff]
    exact Finset.sdiff_union_of_subset hQ_sub
  have hPcard : P.card = Module.finrank F C := by
    rw [hP_eq]
    exact TauCeti.card_ghwFinset C
  have hQcard : Q.card = Fintype.card ι - Module.finrank F C := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Nat.card_Icc, hPcard] at hsum
    have hle := Submodule.finrank_le C
    rw [Module.finrank_fintype_fun_eq_card] at hle
    omega
  exact ⟨hdisj, hunion, hPcard, hQcard⟩

end WeiHierarchyAndDuality

/-! ### Section 4: Reed–Muller prefix shortening, Wei dimension bridge, and concrete witnesses -/

section ReedMullerPrefixBridge

/-- Coordinate support flat $\{x \in \mathbb{F}_2^n \mid \forall j < t,\ x_j = 1\}$ of the
canonical $t$-prefix binary Reed–Muller subcode `ReedMuller.reedMullerPrefixSubcode n d t`. -/
def reedMullerPrefixSupport (n t : ℕ) : Set (Fin n → ZMod 2) :=
  (TauCeti.coordOneFlat (Finset.univ.filter fun j : Fin n ↦ j.val < t) :
    Set (Fin n → ZMod 2))

/-- Definitional equation for `reedMullerPrefixSupport`. -/
theorem reedMullerPrefixSupport_def (n t : ℕ) :
    reedMullerPrefixSupport n t =
      (TauCeti.coordOneFlat (Finset.univ.filter fun j : Fin n ↦ j.val < t) :
        Set (Fin n → ZMod 2)) := by
  rfl

/-- Membership characterization of `reedMullerPrefixSupport n t`: a binary point
`x : Fin n → ZMod 2` lies in the `t`-prefix flat iff its first `t` coordinates equal `1`. -/
theorem mem_reedMullerPrefixSupport_iff {n t : ℕ} {x : Fin n → ZMod 2} :
    x ∈ reedMullerPrefixSupport n t ↔ ∀ j : Fin n, j.val < t → x j = 1 := by
  rw [reedMullerPrefixSupport_def, SetLike.mem_coe, TauCeti.mem_coordOneFlat_iff]
  simp

/-- The `t`-prefix coordinate flat `reedMullerPrefixSupport n t` has cardinality `2 ^ (n - t)`. -/
@[simp]
theorem ncard_reedMullerPrefixSupport (n t : ℕ) :
    (reedMullerPrefixSupport n t).ncard = 2 ^ (n - t) := by
  have hsupp := ReedMuller.subcodeSupport_reedMullerPrefixSubcode (n := n) (d := t) (t := t) le_rfl
  have hcard :=
    ReedMuller.ncard_subcodeSupport_reedMullerPrefixSubcode (n := n) (d := t) (t := t) le_rfl
  rw [reedMullerPrefixSupport_def, ← hsupp]
  exact hcard

/-- **Sharp Wei shortening upper bound for binary Reed–Muller codes**: shortening
$\mathcal{R}_2(d, n)$ onto ANY coordinate subset $S \subseteq \mathbb{F}_2^n$ yields a code of
dimension at most `ReedMuller.weiMaxDim n d S.ncard`. -/
theorem reedMuller_finrank_shorten_le_weiMaxDim (n : ℕ) (d : ℤ) (S : Set (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (TauCeti.shorten (TauCeti.reedMullerCode (ZMod 2) d n) S) ≤
      ReedMuller.weiMaxDim n d S.ncard := by
  obtain ⟨D, hDC, hdim, hsupp⟩ :=
    TauCeti.exists_subcode_finrank_eq_and_subcodeSupport_subset
      (TauCeti.reedMullerCode (ZMod 2) d n) (S := S) le_rfl
  rw [← hdim]
  exact (ReedMuller.finrank_le_weiMaxDim_ncard_subcodeSupport n d D hDC).trans
    (ReedMuller.weiMaxDim_mono_s n d (Set.ncard_le_ncard hsupp))

/-- **Exact Reed–Muller prefix-shortening compatibility**: for `t ≤ d` and
`S := reedMullerPrefixSupport n t`, shortening $\mathcal{R}_2(d, n)$ to `S` attains Wei's upper
bound `ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t))`, coincides with both puncturing and shortening
the canonical prefix subcode `ReedMuller.reedMullerPrefixSubcode n d t` to `S`, and yields the
exact generalized Hamming weight `2 ^ (n - t)` at that dimension. -/
theorem reedMullerPrefix_shorten_weiDim {n d t : ℕ} (htd : t ≤ d) :
    Module.finrank (ZMod 2)
        (TauCeti.shorten (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
          (reedMullerPrefixSupport n t)) =
      ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t)) ∧
      TauCeti.puncture (ReedMuller.reedMullerPrefixSubcode n d t) (reedMullerPrefixSupport n t) =
        TauCeti.shorten (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
          (reedMullerPrefixSupport n t) ∧
      TauCeti.shorten (ReedMuller.reedMullerPrefixSubcode n d t) (reedMullerPrefixSupport n t) =
        TauCeti.shorten (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
          (reedMullerPrefixSupport n t) ∧
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
        (ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t))) = 2 ^ (n - t) := by
  let S : Set (Fin n → ZMod 2) := reedMullerPrefixSupport n t
  let RM : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) :=
    TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
  let P : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) :=
    ReedMuller.reedMullerPrefixSubcode n d t
  have hP_le : P ≤ RM := ReedMuller.reedMullerPrefixSubcode_le_reedMullerCode n d t
  have hP_supp : TauCeti.subcodeSupport P = S :=
    ReedMuller.subcodeSupport_reedMullerPrefixSubcode htd
  have hP_vanish : ∀ x ∈ P, ∀ i ∉ S, x i = 0 :=
    TauCeti.subcodeSupport_subset_iff.mp hP_supp.subset
  have hP_dim : Module.finrank (ZMod 2) P = ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t)) := by
    rw [ReedMuller.finrank_reedMullerPrefixSubcode htd, ReedMuller.weiMaxDim_two_pow_sub htd]
  have hP_shorten_dim : Module.finrank (ZMod 2) (TauCeti.shorten P S) =
      ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t)) := by
    rw [TauCeti.finrank_shorten_eq P S]
    have hinf : (P ⊓ Submodule.pi Sᶜ fun _ ↦ (⊥ : Submodule (ZMod 2) (ZMod 2))) = P := by
      refine inf_eq_left.mpr fun x hx ↦ Submodule.mem_pi.mpr fun i hi ↦ ?_
      simpa using hP_vanish x hx i hi
    rw [hinf, hP_dim]
  have hshort_le : TauCeti.shorten P S ≤ TauCeti.shorten RM S := TauCeti.shorten_mono hP_le S
  have hdim_ge : ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t)) ≤
      Module.finrank (ZMod 2) (TauCeti.shorten RM S) := by
    rw [← hP_shorten_dim]
    exact Submodule.finrank_mono hshort_le
  have hdim_le : Module.finrank (ZMod 2) (TauCeti.shorten RM S) ≤
      ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t)) := by
    simpa [S, ncard_reedMullerPrefixSupport] using
      reedMuller_finrank_shorten_le_weiMaxDim n (d : ℤ) S
  have hdim_eq : Module.finrank (ZMod 2) (TauCeti.shorten RM S) =
      ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t)) := le_antisymm hdim_le hdim_ge
  have hshort_eq : TauCeti.shorten P S = TauCeti.shorten RM S :=
    Submodule.eq_of_le_of_finrank_eq hshort_le (hP_shorten_dim.trans hdim_eq.symm)
  have hpunc_eq_short : TauCeti.puncture P S = TauCeti.shorten P S := by
    refine le_antisymm ?_ (TauCeti.shorten_le_puncture P S)
    intro y hy
    rcases TauCeti.mem_puncture.mp hy with ⟨x, hx, hxy⟩
    exact TauCeti.mem_shorten.mpr ⟨x, hx, hP_vanish x hx, hxy⟩
  have hghw : TauCeti.generalizedHammingWeight RM
      (ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t))) = 2 ^ (n - t) := by
    rw [← hP_dim]
    exact ReedMuller.generalizedHammingWeight_reedMullerCode_finrank_prefixSubcode htd
  exact ⟨hdim_eq, hpunc_eq_short.trans hshort_eq, hshort_eq, hghw⟩

/-- Exact dimension of puncturing the binary Reed–Muller code $\mathcal{R}_2(d, n)$ onto the
complement of the `t`-prefix flat, bridged with Wei's complement duality identity. -/
theorem finrank_puncture_reedMullerCode_compl_prefixSupport {n d t : ℕ} (htd : t ≤ d) :
    Module.finrank (ZMod 2)
        (TauCeti.puncture (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
          (reedMullerPrefixSupport n t)ᶜ) =
      ReedMuller.weiMaxDim n (d : ℤ) (2 ^ n) - ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t)) ∧
      Module.finrank (ZMod 2)
          (TauCeti.puncture (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
            (reedMullerPrefixSupport n t)ᶜ) =
        (2 ^ n - 2 ^ (n - t)) -
          ReedMuller.weiMaxDim n ((n : ℤ) - (d : ℤ) - 1) (2 ^ n - 2 ^ (n - t)) := by
  have hrn := TauCeti.finrank_shorten_add_finrank_puncture_compl
    (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) (reedMullerPrefixSupport n t)
  have hrm_dim : Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) =
      ReedMuller.weiMaxDim n (d : ℤ) (2 ^ n) := by
    rw [ReedMuller.finrank_reedMullerCode_zmod_two, ReedMuller.weiMaxDim_two_pow]
  have hshort_dim := (reedMullerPrefix_shorten_weiDim (n := n) htd).1
  have hdiff :
      Module.finrank (ZMod 2)
          (TauCeti.puncture (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
            (reedMullerPrefixSupport n t)ᶜ) =
        ReedMuller.weiMaxDim n (d : ℤ) (2 ^ n) - ReedMuller.weiMaxDim n (d : ℤ) (2 ^ (n - t)) := by
    omega
  have hdual := ReedMuller.weiMaxDim_complement_duality n (d : ℤ)
    (s := 2 ^ (n - t)) (Nat.pow_le_pow_right (by omega) (Nat.sub_le n t))
  exact ⟨hdiff, hdiff.trans hdual⟩

/-! ### Concrete non-degenerate witnesses -/

/-- Non-degenerate Reed–Muller prefix-shortening witness on $\mathcal{R}_2(2, 4)$ at `t = 1`:
$\dim \mathcal{R}_2(2, 4) = 11$, shortened dimension $4 = W(4, 2, 8)$, punctured complement
dimension $7$, and generalized Hamming weights $d_1 = 4 < d_4 = 8 \le 9$. -/
private theorem reedMuller_two_four_prefix_shorten_witness :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 2 4) = 11 ∧
      Module.finrank (ZMod 2)
        (TauCeti.shorten (TauCeti.reedMullerCode (ZMod 2) 2 4) (reedMullerPrefixSupport 4 1)) = 4 ∧
      ReedMuller.weiMaxDim 4 2 8 = 4 ∧
      Module.finrank (ZMod 2)
        (TauCeti.puncture (TauCeti.reedMullerCode (ZMod 2) 2 4) (reedMullerPrefixSupport 4 1)ᶜ) =
        7 ∧
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 4 = 8 ∧
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 1 = 4 ∧
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 1 <
        TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 4 ∧
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 4 ≤ 9 := by
  have hrm : Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 2 4) = 11 := by
    simpa using (ReedMuller.finrank_reedMullerCode_zmod_two 4 2).trans (by decide)
  have hwei8 : ReedMuller.weiMaxDim 4 2 8 = 4 := by
    have h := ReedMuller.weiMaxDim_two_pow_sub (n := 4) (d := 2) (t := 1) (by omega)
    norm_num at h
    simpa using h.trans (by decide)
  have hbridge := reedMullerPrefix_shorten_weiDim (n := 4) (d := 2) (t := 1) (by omega)
  have hshort :
      Module.finrank (ZMod 2)
        (TauCeti.shorten (TauCeti.reedMullerCode (ZMod 2) 2 4) (reedMullerPrefixSupport 4 1)) =
        4 := by
    simpa [hwei8] using hbridge.1
  have hpunc :
      Module.finrank (ZMod 2)
        (TauCeti.puncture (TauCeti.reedMullerCode (ZMod 2) 2 4) (reedMullerPrefixSupport 4 1)ᶜ) =
        7 := by
    have hrn := TauCeti.finrank_shorten_add_finrank_puncture_compl
      (TauCeti.reedMullerCode (ZMod 2) 2 4) (reedMullerPrefixSupport 4 1)
    omega
  have hd4 : TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 4 = 8 := by
    simpa [hwei8] using hbridge.2.2.2
  have hd1 : TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 1 = 4 := by
    have hwei4 : ReedMuller.weiMaxDim 4 2 4 = 1 := by
      have h := ReedMuller.weiMaxDim_two_pow_sub (n := 4) (d := 2) (t := 2) le_rfl
      norm_num at h
      simpa using h.trans (by decide)
    have hbridge2 := reedMullerPrefix_shorten_weiDim (n := 4) (d := 2) (t := 2) le_rfl
    simpa [hwei4] using hbridge2.2.2.2
  have hlt :
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 1 <
        TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 4 :=
    (weiGeneralizedWeight_strictMonotone (TauCeti.reedMullerCode (ZMod 2) 2 4)).2.1
      (by norm_num) (by omega)
  have hsing :
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 4 ≤ 9 := by
    omega
  exact ⟨hrm, hshort, hwei8, hpunc, hd4, hd1, hlt, hsing⟩

/-- Concrete non-degenerate Wei duality and puncturing–shortening witness on the binary length-$4$
single-parity-check code and its Euclidean dual (the repetition code):
$d_1 = 2 < d_2 = 3 < d_3 = 4$, dual $d_1 = 4$, and exact single-coordinate puncturing/shortening
duality and dimensions. -/
private theorem singleParityCheck_fin_four_wei_duality_witness :
    (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)).euclideanDual =
        TauCeti.repetitionCode (ZMod 2) (Fin 4) ∧
      TauCeti.generalizedHammingWeight (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) 1 = 2 ∧
      TauCeti.generalizedHammingWeight (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) 2 = 3 ∧
      TauCeti.generalizedHammingWeight (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) 3 = 4 ∧
      TauCeti.generalizedHammingWeight (TauCeti.repetitionCode (ZMod 2) (Fin 4)) 1 = 4 ∧
      (TauCeti.punctureAt (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4))
          (0 : Fin 4)).euclideanDual =
        TauCeti.shortenAt (TauCeti.repetitionCode (ZMod 2) (Fin 4)) (0 : Fin 4) ∧
      Module.finrank (ZMod 2)
        (TauCeti.shortenAt (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) (0 : Fin 4)) = 2 ∧
      Module.finrank (ZMod 2)
        (TauCeti.punctureAt (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) (0 : Fin 4)) = 3 := by
  let C : TauCeti.LinearCode (ZMod 2) (Fin 4) := TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)
  have hdual : C.euclideanDual = TauCeti.repetitionCode (ZMod 2) (Fin 4) :=
    TauCeti.euclideanDual_singleParityCheckCode (ZMod 2) (Fin 4)
  have hdimC : Module.finrank (ZMod 2) C = 3 := by
    simp [C]
  have hmdsC : TauCeti.IsMDS C :=
    TauCeti.isMDS_singleParityCheckCode (by decide)
  have hd1 : TauCeti.generalizedHammingWeight C 1 = 2 := by
    have h := weiGeneralizedWeight_eq_singletonBound_of_isMDS hmdsC (r := 1) le_rfl (by omega)
    simpa [hdimC] using h
  have hd2 : TauCeti.generalizedHammingWeight C 2 = 3 := by
    have h := weiGeneralizedWeight_eq_singletonBound_of_isMDS hmdsC (r := 2) (by omega) (by omega)
    simpa [hdimC] using h
  have hd3 : TauCeti.generalizedHammingWeight C 3 = 4 := by
    have h := weiGeneralizedWeight_eq_singletonBound_of_isMDS hmdsC (r := 3) (by omega) (by omega)
    simpa [hdimC] using h
  have hmdsR : TauCeti.IsMDS (TauCeti.repetitionCode (ZMod 2) (Fin 4)) :=
    TauCeti.isMDS_repetitionCode
  have hdimR : Module.finrank (ZMod 2) (TauCeti.repetitionCode (ZMod 2) (Fin 4)) = 1 :=
    TauCeti.finrank_repetitionCode
  have hdR1 : TauCeti.generalizedHammingWeight (TauCeti.repetitionCode (ZMod 2) (Fin 4)) 1 = 4 := by
    have h := weiGeneralizedWeight_eq_singletonBound_of_isMDS hmdsR (r := 1) le_rfl (by omega)
    simpa [hdimR] using h
  have hpunc_dual :
      (TauCeti.punctureAt C (0 : Fin 4)).euclideanDual =
        TauCeti.shortenAt (TauCeti.repetitionCode (ZMod 2) (Fin 4)) (0 : Fin 4) := by
    rw [(punctureAt_shortenAt_orthogonalDual_eq C (0 : Fin 4)).1, hdual]
  have hshort_dim : Module.finrank (ZMod 2) (TauCeti.shortenAt C (0 : Fin 4)) = 2 := by
    have hex : ∃ x ∈ C, x (0 : Fin 4) ≠ 0 := by
      refine ⟨![1, 1, 0, 0], ?_, by decide⟩
      rw [TauCeti.mem_singleParityCheckCode]
      decide
    have hstep := TauCeti.finrank_shortenAt_add_one_of_exists_ne_zero C hex
    omega
  have hpunc_dim : Module.finrank (ZMod 2) (TauCeti.punctureAt C (0 : Fin 4)) = 3 := by
    have hmindist : (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 :=
      TauCeti.hammingMinDist_singleParityCheckCode (by decide)
    have h := TauCeti.finrank_punctureAt_eq C (0 : Fin 4) (by omega)
    omega
  exact ⟨hdual, hd1, hd2, hd3, hdR1, hpunc_dual, hshort_dim, hpunc_dim⟩

end ReedMullerPrefixBridge

end PaperLib.InformationTheory.Coding
