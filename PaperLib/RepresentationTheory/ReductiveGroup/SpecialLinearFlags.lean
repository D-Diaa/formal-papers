module

public import PaperLib.RepresentationTheory.ReductiveGroup.FlagBorelWeil

import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Map

/-!
# General-Rank Borel--Weil Semi-Invariant Vanishing and Dominance for `SLₙ`

This module develops the general-rank (`Fin n`) Borel--Weil semi-invariant and costandard-module
classification for the special linear group scheme `SLₙ` over any commutative ring `R`, under
standard Lean axioms:

* Matrix entries `slnEntry`, diagonal Borel characters `slnBorelDiagChar`, determinant relation
  `prod_slnBorelDiagChar_eq_one`, fundamental Borel weights `slnBorelFundWeight`, and integer
  Borel weights `slnBorelWeight`.
* Bottom-row flag minors / Plücker coordinates `slnFlagMinor` and their `Bₙ`-semi-invariance
  `slnFlagMinor_mem_semiInvariantSubmodule`.
* Explicit highest-weight vectors `slnHighestWeightVector` for dominant weights `Monotone μ`,
  their `Bₙ`-semi-invariance `slnHighestWeightVector_mem_semiInvariantSubmodule`, and non-vanishing
  via counit normalization `counit_slnHighestWeightVector_eq_one`.
* Non-dominant Borel--Weil vanishing `semiInvariantSubmodule_slnBorelWeight_eq_bot_of_not_monotone`
  over every commutative ring `R` via rank-one root-subgroup reductions `SL₂ ↪ SLₙ` and scalar
  extension to `O(SLₙ)`.
* Equivalence of non-vanishing with dominance (`Monotone μ`) for both semi-invariant submodules
  over any nontrivial commutative ring (`semiInvariantSubmodule_slnBorelWeight_ne_bot_iff`) and
  costandard modules over any field (`costandardModule_slnBorelWeight_ne_bot_iff`).

## Main declarations

* `Matrix.SpecialLinearGroup.slnEntry`, `Matrix.SpecialLinearGroup.slnBorelDiagChar`,
  `Matrix.SpecialLinearGroup.prod_slnBorelDiagChar_eq_one`.
* `Matrix.SpecialLinearGroup.slnBorelFundWeight`, `Matrix.SpecialLinearGroup.slnBorelWeight`,
  `Matrix.SpecialLinearGroup.slnBorelWeight_def`,
  `Matrix.SpecialLinearGroup.slnBorelWeight_zero`,
  `Matrix.SpecialLinearGroup.slnBorelWeight_add`,
  `Matrix.SpecialLinearGroup.slnBorelWeight_neg`.
* `Matrix.SpecialLinearGroup.slnFlagMinor`,
  `Matrix.SpecialLinearGroup.slnFlagMinor_mem_semiInvariantSubmodule`.
* `Matrix.SpecialLinearGroup.slnHighestWeightVector`,
  `Matrix.SpecialLinearGroup.slnHighestWeightVector_mem_semiInvariantSubmodule`,
  `Matrix.SpecialLinearGroup.counit_slnHighestWeightVector_eq_one`.
* `Matrix.SpecialLinearGroup.semiInvariantSubmodule_slnBorelWeight_eq_bot_of_not_monotone`,
  `Matrix.SpecialLinearGroup.semiInvariantSubmodule_slnBorelWeight_ne_bot_iff`,
  `Matrix.SpecialLinearGroup.costandardModule_slnBorelWeight_ne_bot_iff`.
-/

public section

namespace Matrix.SpecialLinearGroup

section SLnBorelWeil

open TauCeti TauCeti.SpecialLinear CategoryTheory WithConv

universe u

attribute [local instance] Comodule.cofree GeneralLinear.standardComodule
  SpecialLinear.standardComodule

/-- Generic `(i, j)` matrix entry in `O(SLₙ)` over a commutative ring `R`. -/
noncomputable def slnEntry (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) :
    coordinateHopfAlgebra R n :=
  (GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom i j

private theorem slnEntry_eq_coefficientMatrix (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) :
    slnEntry R n i j =
      Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)) i j := by
  rw [slnEntry, coefficientMatrix_basisFun, Matrix.map_apply]

private theorem upperTriangularMap_slnEntry_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    {i j : Fin n} (hij : j < i) :
    (UpperTriangular.coordinateMap R n).hom (slnEntry R n i j) = 0 :=
  UpperTriangular.coordinateMap_coordinateMap_genericMatrix_eq_zero_of_lt hij

private theorem comul_slnEntry (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) :
    Coalgebra.comul (R := R) (slnEntry R n i j) =
      ∑ k : Fin n, slnEntry R n i k ⊗ₜ[R] slnEntry R n k j := by
  simp_rw [slnEntry_eq_coefficientMatrix]
  exact Comodule.comul_coefficientMatrix_eq_sum (Pi.basisFun R (Fin n)) i j

private theorem counit_slnEntry (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) :
    Coalgebra.counit (R := R) (slnEntry R n i j) = if i = j then 1 else 0 := by
  rw [slnEntry_eq_coefficientMatrix, Comodule.counit_coefficientMatrix]

private theorem isGroupLikeElem_slnBorelDiag (R : Type u) [CommRing R] (n : ℕ) (i : Fin n) :
    IsGroupLikeElem R ((UpperTriangular.coordinateMap R n).hom (slnEntry R n i i)) where
  counit_eq_one := by
    have hc := LinearMap.congr_fun
      (UpperTriangular.coordinateMap R n).hom.toCoalgHom.counit_comp (slnEntry R n i i)
    change Coalgebra.counit ((UpperTriangular.coordinateMap R n).hom (slnEntry R n i i)) =
      Coalgebra.counit (slnEntry R n i i) at hc
    rw [hc, counit_slnEntry, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  comul_eq_tmul_self := by
    let π := (UpperTriangular.coordinateMap R n).hom
    have hc := (LinearMap.congr_fun π.toCoalgHom.map_comp_comul (slnEntry R n i i)).symm
    change Coalgebra.comul (π (slnEntry R n i i)) =
      TensorProduct.map (π : coordinateHopfAlgebra R n →ₗ[R] _)
        (π : coordinateHopfAlgebra R n →ₗ[R] _) (Coalgebra.comul (slnEntry R n i i)) at hc
    rw [hc, comul_slnEntry, map_sum]
    refine Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)
    rw [TensorProduct.map_tmul]
    rcases lt_or_gt_of_ne hk with hki | hik
    · change π (slnEntry R n i k) ⊗ₜ[R] π (slnEntry R n k i) = 0
      rw [upperTriangularMap_slnEntry_eq_zero hki, TensorProduct.zero_tmul]
    · change π (slnEntry R n i k) ⊗ₜ[R] π (slnEntry R n k i) = 0
      rw [upperTriangularMap_slnEntry_eq_zero hik, TensorProduct.tmul_zero]

/-- The `i`-th diagonal character `χ_i : GroupLike R O(Bₙ)` of the upper-triangular Borel
subgroup of `SLₙ`. -/
noncomputable def slnBorelDiagChar (R : Type u) [CommRing R] (n : ℕ) (i : Fin n) :
    GroupLike R (UpperTriangular.coordinateHopfAlgebra R n) :=
  ⟨(UpperTriangular.coordinateMap R n).hom (slnEntry R n i i),
    isGroupLikeElem_slnBorelDiag R n i⟩

private theorem groupLike_coe_prod {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A]
    {ι : Type*} (s : Finset ι) (f : ι → GroupLike R A) :
    ((∏ i ∈ s, f i : GroupLike R A) : A) = ∏ i ∈ s, (f i : A) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, GroupLike.val_mul, ih]

/-- The product of all `n` diagonal Borel characters of `SLₙ` equals `1`. -/
theorem prod_slnBorelDiagChar_eq_one (R : Type u) [CommRing R] (n : ℕ) :
    (∏ i : Fin n, slnBorelDiagChar R n i) = 1 := by
  ext
  rw [groupLike_coe_prod, GroupLike.val_one]
  let π := (UpperTriangular.coordinateMap R n).hom
  let M : Matrix (Fin n) (Fin n) (UpperTriangular.coordinateHopfAlgebra R n) :=
    ((GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom).map π
  have hup : M.BlockTriangular id := fun i j hij ↦
    UpperTriangular.coordinateMap_coordinateMap_genericMatrix_eq_zero_of_lt hij
  have hM : M = π.toAlgHom.mapMatrix
      ((GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom) := by
    ext i j; rfl
  have hdet1 : M.det = 1 := by
    rw [hM, ← AlgHom.map_det, det_map_genericMatrix_coordinateMap, map_one]
  exact (Matrix.det_of_isUpperTriangular hup).symm.trans hdet1

/-- The `k`-th fundamental Borel weight character of `SLₙ` (`0 ≤ k ≤ n`), given by the product
of the bottom `k` diagonal Borel characters `∏_{a < k} χ_{n - k + a}`. -/
noncomputable def slnBorelFundWeight (R : Type u) [CommRing R] (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    GroupLike R (UpperTriangular.coordinateHopfAlgebra R n) :=
  ∏ a : Fin k, slnBorelDiagChar R n ⟨n - k + a.1, by omega⟩

/-- The integer-indexed Borel weight character `χ(μ) = ∏_{i < n} χ_i^{μ(i)}` of `SLₙ` for
`μ : Fin n → ℤ`. -/
noncomputable def slnBorelWeight (R : Type u) [CommRing R] (n : ℕ) (μ : Fin n → ℤ) :
    GroupLike R (UpperTriangular.coordinateHopfAlgebra R n) :=
  ∏ i : Fin n, slnBorelDiagChar R n i ^ (μ i)

/-- Unfolds `Matrix.SpecialLinearGroup.slnBorelWeight`. -/
theorem slnBorelWeight_def (R : Type u) [CommRing R] (n : ℕ) (μ : Fin n → ℤ) :
    slnBorelWeight R n μ = ∏ i : Fin n, slnBorelDiagChar R n i ^ (μ i) := by rfl

/-- At `μ = 0`, `slnBorelWeight R n 0` is the trivial character `1`. -/
@[simp, grind =]
theorem slnBorelWeight_zero (R : Type u) [CommRing R] (n : ℕ) :
    slnBorelWeight R n 0 = 1 := by
  simp [slnBorelWeight]

/-- Weight characters of `SLₙ` multiply additively: `χ(μ + ν) = χ(μ) * χ(ν)`. -/
@[simp, grind =]
theorem slnBorelWeight_add (R : Type u) [CommRing R] (n : ℕ) (μ ν : Fin n → ℤ) :
    slnBorelWeight R n (μ + ν) = slnBorelWeight R n μ * slnBorelWeight R n ν := by
  simp only [slnBorelWeight, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ _root_.zpow_add (slnBorelDiagChar R n i) (μ i) (ν i)

/-- Negating the weight inverts the Borel character of `SLₙ`: `χ(-μ) = χ(μ)⁻¹`. -/
@[simp, grind =]
theorem slnBorelWeight_neg (R : Type u) [CommRing R] (n : ℕ) (μ : Fin n → ℤ) :
    slnBorelWeight R n (-μ) = (slnBorelWeight R n μ)⁻¹ := by
  simp only [slnBorelWeight, Pi.neg_apply]
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ _root_.zpow_neg (slnBorelDiagChar R n i) (μ i)

/-- **Flag minor / Plücker coordinate** in `O(SLₙ)`: the `k × k` minor on the bottom `k` rows
`{n - k, ..., n - 1}` and columns `col : Fin k → Fin n`. -/
noncomputable def slnFlagMinor (R : Type u) [CommRing R] (n : ℕ) {k : ℕ} (hk : k ≤ n)
    (col : Fin k → Fin n) : coordinateHopfAlgebra R n :=
  Matrix.det (Matrix.of fun r c : Fin k ↦ slnEntry R n ⟨n - k + r.1, by omega⟩ (col c))

private theorem prod_tmul_one {R D H : Type*} [CommRing R] [CommRing D] [CommRing H]
    [Algebra R D] [Algebra R H] {m : ℕ} (f : Fin m → D) :
    (∏ r : Fin m, f r ⊗ₜ[R] (1 : H)) = (∏ r : Fin m, f r) ⊗ₜ[R] (1 : H) := by
  induction m with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, ih,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]

private theorem slnFlagMinor_coact_entry (R : Type u) [CommRing R] (n : ℕ) {k : ℕ}
    (hk : k ≤ n) (col : Fin k → Fin n) (r c : Fin k) :
    (Algebra.TensorProduct.map (UpperTriangular.coordinateMap R n).hom.toAlgHom
        (AlgHom.id R (coordinateHopfAlgebra R n)))
      (Bialgebra.comulAlgHom R (coordinateHopfAlgebra R n)
        (slnEntry R n ⟨n - k + r.1, by omega⟩ (col c))) =
      ∑ s : Fin k,
        (if r.1 ≤ s.1 then
          (UpperTriangular.coordinateMap R n).hom
            (slnEntry R n ⟨n - k + r.1, by omega⟩ ⟨n - k + s.1, by omega⟩) ⊗ₜ[R]
            (1 : coordinateHopfAlgebra R n)
        else 0) *
        ((1 : UpperTriangular.coordinateHopfAlgebra R n) ⊗ₜ[R]
          slnEntry R n ⟨n - k + s.1, by omega⟩ (col c)) := by
  classical
  let H := coordinateHopfAlgebra R n
  let D := UpperTriangular.coordinateHopfAlgebra R n
  let π := (UpperTriangular.coordinateMap R n).hom
  let rowIdx : Fin k → Fin n := fun i ↦ ⟨n - k + i.1, by omega⟩
  have hlin : (Algebra.TensorProduct.map π.toAlgHom (AlgHom.id R H)).toLinearMap =
      TensorProduct.map (π : H →ₗ[R] D) LinearMap.id := by ext a b; rfl
  change (Algebra.TensorProduct.map π.toAlgHom (AlgHom.id R H)).toLinearMap
    (Coalgebra.comul (R := R) (slnEntry R n (rowIdx r) (col c))) = _
  rw [hlin, comul_slnEntry, map_sum]
  let S : Finset (Fin n) := Finset.univ.image rowIdx
  have hsub : (∑ m : Fin n, TensorProduct.map (π : H →ₗ[R] D) LinearMap.id
      (slnEntry R n (rowIdx r) m ⊗ₜ[R] slnEntry R n m (col c))) =
      ∑ m ∈ S, TensorProduct.map (π : H →ₗ[R] D) LinearMap.id
        (slnEntry R n (rowIdx r) m ⊗ₜ[R] slnEntry R n m (col c)) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ ?_).symm
    have hlt : m < rowIdx r := by
      by_contra hle
      rw [not_lt] at hle
      have hm1 : n - k ≤ m.1 := by
        have : (rowIdx r).1 ≤ m.1 := hle
        dsimp [rowIdx] at this
        omega
      exact hm (Finset.mem_image.mpr
        ⟨⟨m.1 - (n - k), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [rowIdx]; omega)⟩)
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change π (slnEntry R n (rowIdx r) m) ⊗ₜ[R] slnEntry R n m (col c) = 0
    rw [upperTriangularMap_slnEntry_eq_zero hlt, TensorProduct.zero_tmul]
  rw [hsub, Finset.sum_image (fun s₁ _ s₂ _ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [rowIdx] at hv; omega))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  change π (slnEntry R n (rowIdx r) (rowIdx s)) ⊗ₜ[R] slnEntry R n (rowIdx s) (col c) =
    (if r.1 ≤ s.1 then π (slnEntry R n (rowIdx r) (rowIdx s)) ⊗ₜ[R] (1 : H) else 0) *
      ((1 : D) ⊗ₜ[R] slnEntry R n (rowIdx s) (col c))
  split_ifs with hrs
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · have hlt : rowIdx s < rowIdx r := Fin.mk_lt_mk.mpr (by omega)
    rw [zero_mul, upperTriangularMap_slnEntry_eq_zero hlt, TensorProduct.zero_tmul]

/-- **Flag minors are `Bₙ`-semi-invariant over every commutative ring `R`**: every `k × k` bottom
flag minor lies in `O(SLₙ)^(slnBorelFundWeight R n hk)`. -/
theorem slnFlagMinor_mem_semiInvariantSubmodule (R : Type u) [CommRing R] (n : ℕ) {k : ℕ}
    (hk : k ≤ n) (col : Fin k → Fin n) :
    slnFlagMinor R n hk col ∈
      Bialgebra.semiInvariantSubmodule (UpperTriangular.coordinateMap R n).hom
        (slnBorelFundWeight R n hk) := by
  rw [Bialgebra.mem_semiInvariantSubmodule_iff]
  let H := coordinateHopfAlgebra R n
  let D := UpperTriangular.coordinateHopfAlgebra R n
  let π := (UpperTriangular.coordinateMap R n).hom
  let F : H →ₐ[R] TensorProduct R D H :=
    (Algebra.TensorProduct.map π.toAlgHom (AlgHom.id R H)).comp (Bialgebra.comulAlgHom R H)
  have hF (x : H) :
      F x = TensorProduct.map (π : H →ₗ[R] D) LinearMap.id (Coalgebra.comul (R := R) x) := by
    have hl : (Algebra.TensorProduct.map π.toAlgHom (AlgHom.id R H)).toLinearMap =
        TensorProduct.map (π : H →ₗ[R] D) LinearMap.id := by ext a b; rfl
    exact LinearMap.congr_fun hl (Coalgebra.comul (R := R) x)
  rw [← hF, slnFlagMinor, AlgHom.map_det]
  let rowIdx : Fin k → Fin n := fun r ↦ ⟨n - k + r.1, by omega⟩
  let B : Matrix (Fin k) (Fin k) (TensorProduct R D H) := Matrix.of fun r s : Fin k ↦
    if r.1 ≤ s.1 then π (slnEntry R n (rowIdx r) (rowIdx s)) ⊗ₜ[R] (1 : H) else 0
  let Xsub : Matrix (Fin k) (Fin k) (TensorProduct R D H) := Matrix.of fun s c : Fin k ↦
    (1 : D) ⊗ₜ[R] slnEntry R n (rowIdx s) (col c)
  have hmat : F.mapMatrix (Matrix.of fun r c : Fin k ↦ slnEntry R n (rowIdx r) (col c)) =
      B * Xsub := by
    ext r c
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply]
    exact slnFlagMinor_coact_entry R n hk col r c
  rw [hmat, Matrix.det_mul, Matrix.det_of_isUpperTriangular (fun r s hrs ↦ by
    dsimp only [B, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hrs h).elim)]
  have hB : (∏ r : Fin k, B r r) = (slnBorelFundWeight R n hk : D) ⊗ₜ[R] (1 : H) := by
    have hdiag : ∀ r : Fin k, B r r = π (slnEntry R n (rowIdx r) (rowIdx r)) ⊗ₜ[R] (1 : H) := by
      intro r
      dsimp only [B, Matrix.of_apply]
      exact ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim
    simp_rw [hdiag, prod_tmul_one]
    rw [slnBorelFundWeight, groupLike_coe_prod]; rfl
  have hXsub : Xsub.det = (1 : D) ⊗ₜ[R] slnFlagMinor R n hk col := by
    let g : H →ₐ[R] TensorProduct R D H := Algebra.TensorProduct.includeRight
    have hg : g.mapMatrix (Matrix.of fun s c : Fin k ↦ slnEntry R n (rowIdx s) (col c)) = Xsub := by
      ext s c; rfl
    rw [← hg, ← AlgHom.map_det, slnFlagMinor]; rfl
  rw [hB, hXsub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; rfl

/-- **Highest-weight vector in `O(SLₙ)`** of dominant weight `μ : Fin n → ℤ` (`Monotone μ`),
defined as the product of powers of principal bottom-right flag minors
`∏_{k < n - 1} Δ_{n - 1 - k}^{μ(k + 1) - μ(k)}`. -/
noncomputable def slnHighestWeightVector (R : Type u) [CommRing R] (n : ℕ) (μ : Fin n → ℤ)
    (_hμ : Monotone μ) : coordinateHopfAlgebra R n :=
  ∏ k : Fin (n - 1),
    (slnFlagMinor R n (by omega : n - 1 - k.1 ≤ n)
      (fun a ↦ ⟨k.1 + 1 + a.1, by omega⟩)) ^
      (μ ⟨k.1 + 1, by omega⟩ - μ ⟨k.1, by omega⟩).toNat

private theorem commGroup_prod_zpow {G ι : Type*} [CommGroup G] (s : Finset ι) (f : ι → G)
    (c : ℤ) : (∏ i ∈ s, f i) ^ c = ∏ i ∈ s, f i ^ c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]

private theorem slnBorelFundWeight_zpow (R : Type u) [CommRing R] (n k : ℕ) (hk : k ≤ n) (c : ℤ) :
    slnBorelFundWeight R n hk ^ c =
      ∏ j : Fin n, if n - k ≤ j.1 then slnBorelDiagChar R n j ^ c else 1 := by
  rw [slnBorelFundWeight, commGroup_prod_zpow, ← Finset.prod_filter]
  refine Finset.prod_bij (fun (a : Fin k) _ ↦ ⟨n - k + a.1, by omega⟩)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
    (fun j hj ↦ ⟨⟨j.1 - (n - k), by have := (Finset.mem_filter.mp hj).2; omega⟩,
      Finset.mem_univ _,
      Fin.ext (by have hj2 := (Finset.mem_filter.mp hj).2; dsimp only; omega)⟩)
    (fun _ _ ↦ rfl)

private theorem slnBorelWeight_telescope (R : Type u) [CommRing R] (n : ℕ) (μ : Fin n → ℤ)
    (hμ : Monotone μ) (hk : ∀ k : Fin (n - 1), n - 1 - k.1 ≤ n)
    (hk1 : ∀ k : Fin (n - 1), k.1 + 1 < n) (hk0 : ∀ k : Fin (n - 1), k.1 < n) :
    (∏ k : Fin (n - 1),
      slnBorelFundWeight R n (hk k) ^
        (μ ⟨k.1 + 1, hk1 k⟩ - μ ⟨k.1, hk0 k⟩).toNat) = slnBorelWeight R n μ := by
  let d := slnBorelDiagChar R n
  have hfw (k : Fin (n - 1)) :
      slnBorelFundWeight R n (hk k) ^ (μ ⟨k.1 + 1, hk1 k⟩ - μ ⟨k.1, hk0 k⟩).toNat =
      ∏ j : Fin n, if k.1 < j.1 then
        d j ^ (μ ⟨k.1 + 1, hk1 k⟩ - μ ⟨k.1, hk0 k⟩) else 1 := by
    have hexp : ((μ ⟨k.1 + 1, hk1 k⟩ - μ ⟨k.1, hk0 k⟩).toNat : ℤ) =
        μ ⟨k.1 + 1, hk1 k⟩ - μ ⟨k.1, hk0 k⟩ :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hμ (Fin.mk_le_mk.mpr (by omega))))
    rw [← zpow_natCast, hexp, slnBorelFundWeight_zpow]
    dsimp only [d]
    exact Finset.prod_congr rfl fun j _ ↦ by
      have hiff : n - (n - 1 - k.1) ≤ j.1 ↔ k.1 < j.1 := by omega
      simp_rw [hiff]
  simp_rw [hfw]
  rw [Finset.prod_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [slnBorelWeight]
  · have hcol (j : Fin n) :
        (∏ k : Fin (n - 1), if k.1 < j.1 then
          d j ^ (μ ⟨k.1 + 1, hk1 k⟩ - μ ⟨k.1, hk0 k⟩) else 1) =
        d j ^ (μ j - μ ⟨0, hn⟩) := by
      have hj2 := j.2
      rw [← Finset.prod_filter]
      let step : ℕ → GroupLike R (UpperTriangular.coordinateHopfAlgebra R n) :=
        fun k ↦ if hk' : k + 1 < n then d j ^ (μ ⟨k + 1, hk'⟩ - μ ⟨k, by omega⟩) else 1
      have hbij : (∏ k ∈ (Finset.univ.filter fun k : Fin (n - 1) ↦ k.1 < j.1),
          d j ^ (μ ⟨k.1 + 1, hk1 k⟩ - μ ⟨k.1, hk0 k⟩)) =
          ∏ k ∈ Finset.range j.1, step k :=
        Finset.prod_bij (fun (k : Fin (n - 1)) _ ↦ k.1)
          (fun _ hk' ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk').2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk' ↦ by
            have hklt : k < j.1 := Finset.mem_range.mp hk'
            exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩)
          (fun k _ ↦ by
            have hk1' := hk1 k
            dsimp only [step]
            split_ifs
            rfl)
      rw [hbij]
      suffices h : ∀ m (hm : m ≤ j.1),
          (∏ k ∈ Finset.range m, step k) = d j ^ (μ ⟨m, by omega⟩ - μ ⟨0, hn⟩) from
        h j.1 le_rfl
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        have hm1 : m + 1 ≤ j.1 := hm
        have hm_lt : m + 1 < n := by omega
        rw [Finset.prod_range_succ, ih (by omega)]
        dsimp only [step]
        split_ifs
        rw [← _root_.zpow_add (d j)]; congr 1; omega
    simp_rw [hcol]
    have hsplit : (∏ j : Fin n, d j ^ (μ j - μ ⟨0, hn⟩)) =
        (∏ j : Fin n, d j ^ μ j) * (∏ j : Fin n, (d j)⁻¹ ^ μ ⟨0, hn⟩) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [sub_eq_add_neg, _root_.zpow_add (d j), _root_.zpow_neg (d j),
          _root_.inv_zpow (d j) (μ ⟨0, hn⟩)]
    have hinv : (∏ j : Fin n, (d j)⁻¹ ^ μ ⟨0, hn⟩) = (∏ j : Fin n, d j)⁻¹ ^ μ ⟨0, hn⟩ := by
      rw [← commGroup_prod_zpow, Finset.prod_inv_distrib]
    rw [hsplit, hinv]
    change slnBorelWeight R n μ * (∏ j : Fin n, slnBorelDiagChar R n j)⁻¹ ^ μ ⟨0, hn⟩ = _
    rw [prod_slnBorelDiagChar_eq_one, inv_one, _root_.one_zpow, mul_one]

/-- Every highest-weight vector `slnHighestWeightVector R n μ hμ` lies in
`Bialgebra.semiInvariantSubmodule (UpperTriangular.coordinateMap R n).hom (slnBorelWeight R n μ)`
over every commutative ring `R`. -/
theorem slnHighestWeightVector_mem_semiInvariantSubmodule (R : Type u) [CommRing R] (n : ℕ)
    (μ : Fin n → ℤ) (hμ : Monotone μ) :
    slnHighestWeightVector R n μ hμ ∈
      Bialgebra.semiInvariantSubmodule (UpperTriangular.coordinateMap R n).hom
        (slnBorelWeight R n μ) := by
  classical
  have hprod : ∀ s : Finset (Fin (n - 1)),
      (∏ k ∈ s,
        (slnFlagMinor R n (by omega : n - 1 - k.1 ≤ n)
          (fun a ↦ ⟨k.1 + 1 + a.1, by omega⟩)) ^
          (μ ⟨k.1 + 1, by omega⟩ - μ ⟨k.1, by omega⟩).toNat) ∈
        Bialgebra.semiInvariantSubmodule (UpperTriangular.coordinateMap R n).hom
          (∏ k ∈ s,
            slnBorelFundWeight R n (by omega : n - 1 - k.1 ≤ n) ^
              (μ ⟨k.1 + 1, by omega⟩ - μ ⟨k.1, by omega⟩).toNat) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty]
      exact Bialgebra.one_mem_semiInvariantSubmodule_one _
    | insert k s hk ih =>
      simp only [Finset.prod_insert hk]
      exact Bialgebra.mul_mem_semiInvariantSubmodule
        (Bialgebra.pow_mem_semiInvariantSubmodule
          (slnFlagMinor_mem_semiInvariantSubmodule R n (by omega : n - 1 - k.1 ≤ n) _) _) ih
  have hmem := hprod Finset.univ
  rw [slnBorelWeight_telescope R n μ hμ] at hmem
  exact hmem

/-- The counit of `slnHighestWeightVector R n μ hμ` equals `1` over every commutative ring `R`;
in particular, `slnHighestWeightVector R n μ hμ ≠ 0` whenever `[Nontrivial R]`. -/
theorem counit_slnHighestWeightVector_eq_one (R : Type u) [CommRing R] (n : ℕ) (μ : Fin n → ℤ)
    (hμ : Monotone μ) :
    Coalgebra.counit (R := R) (slnHighestWeightVector R n μ hμ) = 1 := by
  change Bialgebra.counitAlgHom R (coordinateHopfAlgebra R n) (slnHighestWeightVector R n μ hμ) = 1
  rw [slnHighestWeightVector, map_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [map_pow, slnFlagMinor, AlgHom.map_det]
  have hid : (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R n)).mapMatrix
      (Matrix.of fun r c : Fin (n - 1 - k.1) ↦
        slnEntry R n ⟨n - (n - 1 - k.1) + r.1, by omega⟩ ⟨k.1 + 1 + c.1, by omega⟩) =
      (1 : Matrix (Fin (n - 1 - k.1)) (Fin (n - 1 - k.1)) R) := by
    ext r c
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Bialgebra.counitAlgHom_apply,
      counit_slnEntry, Matrix.one_apply]
    have heq : (⟨n - (n - 1 - k.1) + r.1, by omega⟩ : Fin n) = ⟨k.1 + 1 + c.1, by omega⟩ ↔
        r = c := by simp only [Fin.ext_iff]; omega
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (heq.mp h1)).elim
    · exact (h1 (heq.mpr h2)).elim
    · rfl
  rw [hid, Matrix.det_one, one_pow]

private noncomputable def sl2EmbedSLnRawMatrix {A : Type*} [CommRing A] (n k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j : Fin n ↦
    if hi : i.1 = k ∨ i.1 = k + 1 then
      if hj : j.1 = k ∨ j.1 = k + 1 then
        M ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩
      else 0
    else if i = j then 1 else 0

private noncomputable def sl2EmbedEquiv (n k : ℕ) (hk : k + 1 < n) :
    Fin n ≃ Fin 2 ⊕ Fin (n - 2) where
  toFun i :=
    if hi : i.1 = k ∨ i.1 = k + 1 then Sum.inl ⟨i.1 - k, by omega⟩
    else
      have hi2 := i.2
      Sum.inr ⟨if i.1 < k then i.1 else i.1 - 2, by split_ifs <;> omega⟩
  invFun s := match s with
    | Sum.inl t => ⟨k + t.1, by omega⟩
    | Sum.inr t =>
      have ht2 := t.2
      ⟨if t.1 < k then t.1 else t.1 + 2, by split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.2
    ext
    rcases eq_or_ne i.1 k with hik | hik
    · simp only [hik, true_or, ↓reduceDIte]; omega
    · rcases eq_or_ne i.1 (k + 1) with hik1 | hik1
      · simp only [hik1, or_true, ↓reduceDIte]; omega
      · have hnot : ¬(i.1 = k ∨ i.1 = k + 1) := fun h ↦ h.elim hik hik1
        simp only [hnot, ↓reduceDIte]
        by_cases hlt : i.1 < k
        · simp only [hlt, ↓reduceIte]
        · have hlt2 : ¬(i.1 - 2 < k) := by omega
          simp only [hlt, ↓reduceIte, hlt2]; omega
  right_inv s := by
    rcases s with t | t
    · have ht := t.2
      have hor : k + t.1 = k ∨ k + t.1 = k + 1 := by omega
      simp only [hor, ↓reduceDIte]
      apply congrArg Sum.inl; ext; dsimp; omega
    · have ht := t.2
      by_cases htk : t.1 < k
      · have hnot : ¬(t.1 = k ∨ t.1 = k + 1) := by omega
        simp only [htk, ↓reduceIte, hnot, ↓reduceDIte]
      · have hnot : ¬(t.1 + 2 = k ∨ t.1 + 2 = k + 1) := by omega
        have hlt2 : ¬(t.1 + 2 < k) := by omega
        simp only [htk, ↓reduceIte, hnot, ↓reduceDIte, hlt2]
        apply congrArg Sum.inr; ext; simp

private theorem reindex_sl2EmbedSLnRawMatrix {A : Type*} [CommRing A] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) (M : Matrix (Fin 2) (Fin 2) A) :
    Matrix.reindex (sl2EmbedEquiv n k hk) (sl2EmbedEquiv n k hk) (sl2EmbedSLnRawMatrix n k M) =
      Matrix.fromBlocks M 0 0 (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) A) := by
  ext a b; rcases a with a | a <;> rcases b with b | b
  · have ha := a.2; have hb := b.2
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, sl2EmbedSLnRawMatrix, Matrix.of_apply,
      Matrix.fromBlocks_apply₁₁, sl2EmbedEquiv, Equiv.coe_fn_symm_mk]
    have ha' : k + a.1 = k ∨ k + a.1 = k + 1 := by omega
    have hb' : k + b.1 = k ∨ k + b.1 = k + 1 := by omega
    simp only [ha', hb', ↓reduceDIte]
    congr 1 <;> ext <;> dsimp <;> omega
  · have ha := a.2; have hb := b.2
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, sl2EmbedSLnRawMatrix, Matrix.of_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, sl2EmbedEquiv, Equiv.coe_fn_symm_mk]
    have ha' : k + a.1 = k ∨ k + a.1 = k + 1 := by omega
    by_cases hbk : b.1 < k
    · have hb' : ¬(b.1 = k ∨ b.1 = k + 1) := by omega
      simp only [hbk, ↓reduceIte, ha', ↓reduceDIte, hb']
    · have hb' : ¬(b.1 + 2 = k ∨ b.1 + 2 = k + 1) := by omega
      simp only [hbk, ↓reduceIte, ha', ↓reduceDIte, hb']
  · have ha := a.2; have hb := b.2
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, sl2EmbedSLnRawMatrix, Matrix.of_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, sl2EmbedEquiv, Equiv.coe_fn_symm_mk]
    by_cases hak : a.1 < k
    · have ha' : ¬(a.1 = k ∨ a.1 = k + 1) := by omega
      simp only [hak, ↓reduceIte, ha', ↓reduceDIte]
      exact ite_eq_right_iff.mpr fun h ↦
        (by have := congrArg Fin.val h; dsimp at this; omega)
    · have ha' : ¬(a.1 + 2 = k ∨ a.1 + 2 = k + 1) := by omega
      simp only [hak, ↓reduceIte, ha', ↓reduceDIte]
      exact ite_eq_right_iff.mpr fun h ↦
        (by have := congrArg Fin.val h; dsimp at this; omega)
  · have ha := a.2; have hb := b.2
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, sl2EmbedSLnRawMatrix, Matrix.of_apply,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, sl2EmbedEquiv, Equiv.coe_fn_symm_mk]
    simp only [Fin.ext_iff]
    by_cases hak : a.1 < k <;> by_cases hbk : b.1 < k
    · have ha' : ¬(a.1 = k ∨ a.1 = k + 1) := by omega
      simp only [hak, hbk, ↓reduceIte, ha', ↓reduceDIte]
    · have ha' : ¬(a.1 = k ∨ a.1 = k + 1) := by omega
      simp only [hak, hbk, ↓reduceIte, ha', ↓reduceDIte]
      split_ifs <;> first | rfl | (exfalso; omega)
    · have ha' : ¬(a.1 + 2 = k ∨ a.1 + 2 = k + 1) := by omega
      simp only [hak, hbk, ↓reduceIte, ha', ↓reduceDIte]
      split_ifs <;> first | rfl | (exfalso; omega)
    · have ha' : ¬(a.1 + 2 = k ∨ a.1 + 2 = k + 1) := by omega
      simp only [hak, hbk, ↓reduceIte, ha', ↓reduceDIte]
      split_ifs <;> first | rfl | (exfalso; omega)

private theorem sl2EmbedSLnRawMatrix_det {A : Type*} [CommRing A] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) (M : Matrix (Fin 2) (Fin 2) A) :
    (sl2EmbedSLnRawMatrix n k M).det = M.det := by
  rw [← Matrix.det_reindex_self (sl2EmbedEquiv n k hk), reindex_sl2EmbedSLnRawMatrix,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private theorem sl2EmbedSLnRawMatrix_one {A : Type*} [CommRing A] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) :
    sl2EmbedSLnRawMatrix n k (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  apply (Matrix.reindex (sl2EmbedEquiv n k hk) (sl2EmbedEquiv n k hk)).injective
  rw [reindex_sl2EmbedSLnRawMatrix, Matrix.fromBlocks_one]
  ext a b; rcases a with a | a <;> rcases b with b | b <;>
    simp [Matrix.reindex_apply, Matrix.one_apply]

private theorem sl2EmbedSLnRawMatrix_mul {A : Type*} [CommRing A] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) (M N : Matrix (Fin 2) (Fin 2) A) :
    sl2EmbedSLnRawMatrix n k (M * N) =
      sl2EmbedSLnRawMatrix n k M * sl2EmbedSLnRawMatrix n k N := by
  let e := sl2EmbedEquiv n k hk
  apply (Matrix.reindex e e).injective
  have hrm (X Y : Matrix (Fin n) (Fin n) A) :
      Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y := by
    simp only [Matrix.reindex_apply]
    exact Matrix.submatrix_mul X Y e.symm e.symm e.symm e.symm.bijective
  rw [hrm, reindex_sl2EmbedSLnRawMatrix, reindex_sl2EmbedSLnRawMatrix,
    reindex_sl2EmbedSLnRawMatrix, Matrix.fromBlocks_multiply]
  simp

private noncomputable def sl2EmbedSLnMonoidHom {A : Type*} [CommRing A] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) :
    Matrix.SpecialLinearGroup (Fin 2) A →* Matrix.SpecialLinearGroup (Fin n) A where
  toFun g := ⟨sl2EmbedSLnRawMatrix n k g.1,
    (sl2EmbedSLnRawMatrix_det k hk g.1).trans g.2⟩
  map_one' := Subtype.ext (sl2EmbedSLnRawMatrix_one k hk)
  map_mul' g h := Subtype.ext (sl2EmbedSLnRawMatrix_mul k hk g.1 h.1)

private noncomputable def sl2EmbedSLnPointsMap (R : Type u) [CommRing R] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := R) (H := coordinateHopfAlgebra R 2) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R n) where
  app A := GrpCat.ofHom ((pointsMulEquiv (R := R) (A := A) n).symm.toMonoidHom.comp
    ((sl2EmbedSLnMonoidHom k hk).comp (pointsMulEquiv (R := R) (A := A) 2).toMonoidHom))
  naturality {A B} f := by
    ext g
    apply (pointsMulEquiv (R := R) (A := B) n).injective
    let g' : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] A) := g
    have h1 : (pointsMulEquiv (R := R) (A := B) n)
        ((GrpCat.Hom.hom (HopfAlgebra.pointsFunctor.map f ≫
          GrpCat.ofHom ((pointsMulEquiv (R := R) (A := B) n).symm.toMonoidHom.comp
            ((sl2EmbedSLnMonoidHom k hk).comp
              (pointsMulEquiv (R := R) (A := B) 2).toMonoidHom)))) g) =
        sl2EmbedSLnMonoidHom k hk
          (pointsMulEquiv (R := R) (A := B) 2 (AlgHom.mapValue f.hom g')) := by
      change (pointsMulEquiv (R := R) (A := B) n)
        ((pointsMulEquiv (R := R) (A := B) n).symm
          (sl2EmbedSLnMonoidHom k hk
            (pointsMulEquiv (R := R) (A := B) 2 (AlgHom.mapValue f.hom g')))) = _
      exact MulEquiv.apply_symm_apply _ _
    have h2 : (pointsMulEquiv (R := R) (A := B) n)
        ((GrpCat.Hom.hom (GrpCat.ofHom ((pointsMulEquiv (R := R) (A := A) n).symm.toMonoidHom.comp
            ((sl2EmbedSLnMonoidHom k hk).comp
              (pointsMulEquiv (R := R) (A := A) 2).toMonoidHom)) ≫
          HopfAlgebra.pointsFunctor.map f)) g) =
        Matrix.SpecialLinearGroup.map f.hom.toRingHom
          (sl2EmbedSLnMonoidHom k hk (pointsMulEquiv (R := R) (A := A) 2 g')) := by
      change (pointsMulEquiv (R := R) (A := B) n) (AlgHom.mapValue f.hom
        ((pointsMulEquiv (R := R) (A := A) n).symm
          (sl2EmbedSLnMonoidHom k hk (pointsMulEquiv (R := R) (A := A) 2 g')))) = _
      rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
    calc (pointsMulEquiv (R := R) (A := B) n)
          ((GrpCat.Hom.hom (HopfAlgebra.pointsFunctor.map f ≫
            GrpCat.ofHom ((pointsMulEquiv (R := R) (A := B) n).symm.toMonoidHom.comp
              ((sl2EmbedSLnMonoidHom k hk).comp
                (pointsMulEquiv (R := R) (A := B) 2).toMonoidHom)))) g)
        = sl2EmbedSLnMonoidHom k hk
            (pointsMulEquiv (R := R) (A := B) 2 (AlgHom.mapValue f.hom g')) := h1
      _ = Matrix.SpecialLinearGroup.map f.hom.toRingHom
            (sl2EmbedSLnMonoidHom k hk (pointsMulEquiv (R := R) (A := A) 2 g')) := by
          rw [pointsMulEquiv_mapValue]
          apply Subtype.ext; ext i j
          simp only [Matrix.SpecialLinearGroup.map_apply_coe, sl2EmbedSLnMonoidHom,
            sl2EmbedSLnRawMatrix, MonoidHom.coe_mk]
          change sl2EmbedSLnRawMatrix n k
            (Matrix.SpecialLinearGroup.map f.hom.toRingHom
              (pointsMulEquiv (R := R) (A := A) 2 g')).1 i j =
            f.hom (sl2EmbedSLnRawMatrix n k (pointsMulEquiv (R := R) (A := A) 2 g').1 i j)
          dsimp only [sl2EmbedSLnRawMatrix, Matrix.of_apply]
          split_ifs <;> simp
      _ = (pointsMulEquiv (R := R) (A := B) n)
          ((GrpCat.Hom.hom (GrpCat.ofHom ((pointsMulEquiv (R := R) (A := A) n).symm.toMonoidHom.comp
              ((sl2EmbedSLnMonoidHom k hk).comp
                (pointsMulEquiv (R := R) (A := A) 2).toMonoidHom)) ≫
            HopfAlgebra.pointsFunctor.map f)) g) := h2.symm

private noncomputable def sl2EmbedSLnCoordinateMap (R : Type u) [CommRing R] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) :
    coordinateHopfAlgebra R n ⟶ coordinateHopfAlgebra R 2 :=
  CommHopfAlgCat.homOfPointsMap (sl2EmbedSLnPointsMap R k hk)

private theorem sl2EmbedSLnCoordinateMap_slnEntry (R : Type u) [CommRing R] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) (i j : Fin n) :
    (sl2EmbedSLnCoordinateMap R k hk).hom (slnEntry R n i j) =
      if hi : i.1 = k ∨ i.1 = k + 1 then
        if hj : j.1 = k ∨ j.1 = k + 1 then
          slnEntry R 2 ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩
        else 0
      else if i = j then 1 else 0 := by
  let H2 := coordinateHopfAlgebra R 2
  let q : WithConv (H2 →ₐ[R] H2) := toConv (AlgHom.id R H2)
  let p : WithConv (coordinateHopfAlgebra R n →ₐ[R] H2) :=
    (CommHopfAlgCat.Hom.mapPointsFunctor
      (sl2EmbedSLnCoordinateMap R k hk)).app (CommAlgCat.of R H2) q
  have hmap : p = (sl2EmbedSLnPointsMap R k hk).app (CommAlgCat.of R H2) q :=
    congrArg (fun α ↦ α.app (CommAlgCat.of R H2) q)
      (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap (sl2EmbedSLnPointsMap R k hk))
  have hent := congrArg
    (fun p' : WithConv (coordinateHopfAlgebra R n →ₐ[R] H2) ↦
      (pointsMulEquiv (R := R) (A := H2) n p' : Matrix (Fin n) (Fin n) H2) i j) hmap
  have happ : (sl2EmbedSLnPointsMap R k hk).app (CommAlgCat.of R H2) q =
      (pointsMulEquiv (R := R) (A := H2) n).symm
        (sl2EmbedSLnMonoidHom k hk (pointsMulEquiv (R := R) (A := H2) 2 q)) := rfl
  rw [happ, MulEquiv.apply_symm_apply, coe_pointsMulEquiv_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply] at hent
  change (sl2EmbedSLnCoordinateMap R k hk).hom (slnEntry R n i j) = _ at hent
  rw [hent]
  change (Matrix.of fun r s : Fin n ↦
    if hr : r.1 = k ∨ r.1 = k + 1 then
      if hs : s.1 = k ∨ s.1 = k + 1 then
        ((pointsMulEquiv (R := R) (A := H2) 2 q : Matrix (Fin 2) (Fin 2) H2)
          ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩)
      else 0
    else if r = s then 1 else 0) i j = _
  rw [Matrix.of_apply]
  split_ifs with hi hj heq
  · rw [coe_pointsMulEquiv_apply]; rfl
  · rfl
  · rfl
  · rfl

private noncomputable def sl2EmbedSLnBorelCoordinateMap (R : Type u) [CommRing R] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) :
    UpperTriangular.coordinateHopfAlgebra R n ⟶ Borel.coordinateHopfAlgebra R :=
  CommHopfAlgCat.liftQuotient (UpperTriangular.definingHopfIdeal R n)
    (sl2EmbedSLnCoordinateMap R k hk ≫ Borel.coordinateMap R) (by
      rw [UpperTriangular.definingHopfIdeal_toIdeal, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, j, hij, rfl⟩ :=
        (GeneralLinear.UpperTriangular.mem_definingRelationSet_iff R n x).mp hx
      rw [← GeneralLinear.genericMatrix_apply R n i j, SetLike.mem_coe, RingHom.mem_ker]
      change (Borel.coordinateMap R).hom
        ((sl2EmbedSLnCoordinateMap R k hk).hom (slnEntry R n i j)) = 0
      rw [sl2EmbedSLnCoordinateMap_slnEntry]
      split_ifs with hi hj heq
      · have hij2 : (⟨j.1 - k, by omega⟩ : Fin 2) < ⟨i.1 - k, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hij; omega)
        exact upperTriangularMap_slnEntry_eq_zero hij2
      · exact map_zero _
      · exact (Fin.ne_of_gt hij heq).elim
      · exact map_zero _)

private theorem sl2EmbedSLn_borel_comm (R : Type u) [CommRing R] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) :
    UpperTriangular.coordinateMap R n ≫ sl2EmbedSLnBorelCoordinateMap R k hk =
      sl2EmbedSLnCoordinateMap R k hk ≫ Borel.coordinateMap R :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

private theorem coe_sl2BorelFundWeight (R : Type u) [CommRing R] :
    (sl2BorelFundWeight R : Borel.coordinateHopfAlgebra R) =
      (Borel.coordinateMap R).hom (slnEntry R 2 1 1) := by
  let B2 := Borel.coordinateHopfAlgebra R
  let p₀ : HopfAlgebra.points (R := R) (H := B2) (CommAlgCat.of R B2) :=
    WithConv.toConv (AlgHom.id R B2)
  let g₀ : SL2Borel B2 := Borel.pointsMulEquiv (R := R) (A := B2) p₀
  have hdet : g₀.1 0 0 * g₀.1 1 1 = 1 := by
    have hd := g₀.1.2
    rw [Matrix.det_fin_two] at hd
    have h10 : (g₀.1 : Matrix (Fin 2) (Fin 2) B2) 1 0 = 0 := SL2Borel.apply_one_zero g₀
    simpa [h10] using hd
  let t : B2ˣ := ⟨g₀.1 0 0, g₀.1 1 1, hdet, mul_comm (g₀.1 0 0) (g₀.1 1 1) ▸ hdet⟩
  have hg₀ : g₀ = SL2Borel.mk t (g₀.1 0 1) := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [t]
  have hp₀ : (Borel.pointsMulEquiv (R := R) (A := B2)).symm (SL2Borel.mk t (g₀.1 0 1)) = p₀ := by
    rw [← hg₀]; exact MulEquiv.symm_apply_apply _ p₀
  have h1 := ofConv_borelPointsMulEquiv_symm_sl2BorelWeight (R := R) (A := B2) t (g₀.1 0 1) 1
  rw [hp₀, sl2BorelWeight_def, zpow_one, zpow_one] at h1
  change (sl2BorelFundWeight R : B2) = ((t⁻¹ : B2ˣ) : B2) at h1
  have hqp := Borel.quotientPointsHom_pointsMulEquiv_symm (R := R) (A := B2) g₀
  rw [MulEquiv.symm_apply_apply] at hqp
  have hq := congrArg
    (fun q ↦ (pointsMulEquiv (R := R) (A := B2) 2 q : Matrix (Fin 2) (Fin 2) B2) 1 1) hqp
  rw [MulEquiv.apply_symm_apply, coe_pointsMulEquiv_apply,
    CommHopfAlgCat.quotientPointsHom_apply_apply] at hq
  change p₀.ofConv ((Borel.coordinateMap R).hom (slnEntry R 2 1 1)) = g₀.1 1 1 at hq
  exact h1.trans hq.symm

private theorem sl2EmbedSLnBorel_map_slnBorelWeight (R : Type u) [CommRing R] {n : ℕ}
    (k : ℕ) (hk : k + 1 < n) (μ : Fin n → ℤ) :
    (sl2EmbedSLnBorelCoordinateMap R k hk).hom
        (slnBorelWeight R n μ : UpperTriangular.coordinateHopfAlgebra R n) =
      (sl2BorelWeight R (μ ⟨k + 1, hk⟩ - μ ⟨k, by omega⟩) : Borel.coordinateHopfAlgebra R) := by
  let ψ := (sl2EmbedSLnBorelCoordinateMap R k hk).hom
  have hdiag (i : Fin n) :
      ψ (slnBorelDiagChar R n i : UpperTriangular.coordinateHopfAlgebra R n) =
        if hi : i.1 = k ∨ i.1 = k + 1 then
          (Borel.coordinateMap R).hom (slnEntry R 2 ⟨i.1 - k, by omega⟩ ⟨i.1 - k, by omega⟩)
        else 1 := by
    have hcomm := congrArg (fun f ↦ f.hom (slnEntry R n i i)) (sl2EmbedSLn_borel_comm R k hk)
    change ψ (slnBorelDiagChar R n i : UpperTriangular.coordinateHopfAlgebra R n) =
      (Borel.coordinateMap R).hom ((sl2EmbedSLnCoordinateMap R k hk).hom (slnEntry R n i i))
      at hcomm
    rw [hcomm, sl2EmbedSLnCoordinateMap_slnEntry]
    split_ifs with h1 heq
    · rfl
    · simp
    · exact (heq rfl).elim
  have hprod01 : (Borel.coordinateMap R).hom (slnEntry R 2 0 0) *
      (Borel.coordinateMap R).hom (slnEntry R 2 1 1) = 1 := by
    let M : Matrix (Fin 2) (Fin 2) (Borel.coordinateHopfAlgebra R) :=
      ((GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom).map
        (Borel.coordinateMap R).hom
    have hup : M.BlockTriangular id := fun i j hij ↦
      UpperTriangular.coordinateMap_coordinateMap_genericMatrix_eq_zero_of_lt hij
    have hdet := Matrix.det_of_isUpperTriangular hup
    rw [Fin.prod_univ_two] at hdet
    have h1 : M.det = 1 := by
      change (((GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom).map
        (Borel.coordinateMap R).hom.toAlgHom).det = 1
      rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, det_map_genericMatrix_coordinateMap, map_one]
    exact hdet.symm.trans h1
  have h0_inv : ψ.mapGroupLike (slnBorelDiagChar R n ⟨k, by omega⟩) =
      (sl2BorelFundWeight R)⁻¹ := by
    ext
    rw [BialgHom.val_mapGroupLike]
    change ψ (slnBorelDiagChar R n ⟨k, by omega⟩ : UpperTriangular.coordinateHopfAlgebra R n) =
      (((GroupLike.toUnits R (sl2BorelFundWeight R))⁻¹ :
        (Borel.coordinateHopfAlgebra R)ˣ) : Borel.coordinateHopfAlgebra R)
    rw [hdiag ⟨k, by omega⟩]
    split_ifs with h
    · have h0 : (⟨k - k, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp)
      rw [h0]
      have hu : (sl2BorelFundWeight R : Borel.coordinateHopfAlgebra R) *
          (((GroupLike.toUnits R (sl2BorelFundWeight R))⁻¹ :
            (Borel.coordinateHopfAlgebra R)ˣ) : Borel.coordinateHopfAlgebra R) = 1 :=
        (GroupLike.toUnits R (sl2BorelFundWeight R)).mul_inv
      rw [coe_sl2BorelFundWeight R] at hu
      have hmul := congrArg (· * (((GroupLike.toUnits R (sl2BorelFundWeight R))⁻¹ :
        (Borel.coordinateHopfAlgebra R)ˣ) : Borel.coordinateHopfAlgebra R)) hprod01
      rwa [mul_assoc, hu, mul_one, one_mul] at hmul
    · exact (h (Or.inl rfl)).elim
  have h1_fw : ψ.mapGroupLike (slnBorelDiagChar R n ⟨k + 1, hk⟩) = sl2BorelFundWeight R := by
    ext
    rw [BialgHom.val_mapGroupLike]
    change ψ (slnBorelDiagChar R n ⟨k + 1, hk⟩ : UpperTriangular.coordinateHopfAlgebra R n) =
      (sl2BorelFundWeight R : Borel.coordinateHopfAlgebra R)
    rw [hdiag ⟨k + 1, hk⟩]
    split_ifs with h
    · have h1 : (⟨k + 1 - k, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp)
      rw [h1, coe_sl2BorelFundWeight R]
    · exact (h (Or.inr rfl)).elim
  have hother (i : Fin n) (hi : ¬(i.1 = k ∨ i.1 = k + 1)) :
      ψ.mapGroupLike (slnBorelDiagChar R n i) = 1 := by
    ext; rw [BialgHom.val_mapGroupLike, GroupLike.val_one]
    change ψ (slnBorelDiagChar R n i : UpperTriangular.coordinateHopfAlgebra R n) = 1
    rw [hdiag i, dite_eq_right_iff.mpr fun h ↦ (hi h).elim]
  have hgl : ψ.mapGroupLike (slnBorelWeight R n μ) =
      sl2BorelWeight R (μ ⟨k + 1, hk⟩ - μ ⟨k, by omega⟩) := by
    rw [slnBorelWeight, map_prod]
    have hterm (i : Fin n) :
        ψ.mapGroupLike (slnBorelDiagChar R n i ^ μ i) =
          if i.1 = k ∨ i.1 = k + 1 then
            if i.1 = k then sl2BorelWeight R (-μ ⟨k, by omega⟩)
            else sl2BorelWeight R (μ ⟨k + 1, hk⟩)
          else 1 := by
      rw [map_zpow]
      split_ifs with hi hik
      · rw [show i = ⟨k, by omega⟩ from Fin.ext hik, h0_inv, sl2BorelWeight_def,
          ← _root_.zpow_neg_one (sl2BorelFundWeight R), ← _root_.zpow_mul, neg_one_mul]
      · have hik1 : i.1 = k + 1 := by omega
        rw [show i = ⟨k + 1, hk⟩ from Fin.ext hik1, h1_fw, sl2BorelWeight_def]
      · rw [hother i hi, _root_.one_zpow]
    simp_rw [hterm]
    have hk_ne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, hk⟩ :=
      Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
    rw [← Finset.prod_filter]
    have htwo : (Finset.univ.filter fun i : Fin n ↦ i.1 = k ∨ i.1 = k + 1) =
        {⟨k, by omega⟩, ⟨k + 1, hk⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
    rw [htwo, Finset.prod_pair hk_ne]
    simp only [↓reduceIte, Nat.add_eq_left, one_ne_zero]
    rw [← sl2BorelWeight_add]
    congr 1
    omega
  exact (BialgHom.val_mapGroupLike ψ (slnBorelWeight R n μ)).symm.trans
    (congrArg GroupLike.val hgl)

private theorem baseChange_sl2BorelWeight (R H : Type u) [CommRing R] [CommRing H] [Algebra R H]
    (m : ℤ) :
    (UpperTriangular.coordinateHopfAlgebraBaseChangeIso R H 2).hom.hom
        ((1 : H) ⊗ₜ[R] (sl2BorelWeight R m : Borel.coordinateHopfAlgebra R)) =
      (sl2BorelWeight H m : Borel.coordinateHopfAlgebra H) := by
  let B2 := Borel.coordinateHopfAlgebra R
  let B2H := Borel.coordinateHopfAlgebra H
  let eB2 := (UpperTriangular.coordinateHopfAlgebraBaseChangeIso R H 2).hom.hom
  let f : B2 →+* B2H := eB2.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hf_fw : f (sl2BorelFundWeight R : B2) = (sl2BorelFundWeight H : B2H) := by
    rw [coe_sl2BorelFundWeight R, coe_sl2BorelFundWeight H]
    change eB2 ((1 : H) ⊗ₜ[R] (Borel.coordinateMap R).hom (slnEntry R 2 1 1)) =
      (Borel.coordinateMap H).hom (slnEntry H 2 1 1)
    rw [UpperTriangular.coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap]
    congr 1
    rw [slnEntry, slnEntry, Matrix.map_apply, Matrix.map_apply,
      SpecialLinear.coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap]
    congr 1
    simpa [GeneralLinear.genericMatrix_apply] using
      GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_apply.{u, u} R H 2 1
        (MvPolynomial.X ((1 : Fin 2), (1 : Fin 2)))
  have hunit : Units.map f.toMonoidHom (GroupLike.toUnits R (sl2BorelFundWeight R)) =
      GroupLike.toUnits H (sl2BorelFundWeight H) := Units.ext hf_fw
  have hzpow := congrArg (fun u : B2Hˣ ↦ ((u ^ m : B2Hˣ) : B2H)) hunit
  have hcoe (A B : Type u) [CommRing A] [CommRing B] [HopfAlgebra A B] (g : GroupLike A B) :
      (((GroupLike.toUnits A g ^ m : Bˣ) : B)) = ((g ^ m : GroupLike A B) : B) := by
    rw [← map_zpow (GroupLike.toUnits A (A := B))]; rfl
  rw [← map_zpow (Units.map f.toMonoidHom), Units.coe_map, RingHom.toMonoidHom_eq_coe] at hzpow
  change f (((GroupLike.toUnits R (sl2BorelFundWeight R) ^ m : B2ˣ) : B2)) = _ at hzpow
  rw [hcoe R B2 (sl2BorelFundWeight R), hcoe H B2H (sl2BorelFundWeight H)] at hzpow
  rw [sl2BorelWeight_def, sl2BorelWeight_def]
  exact hzpow

private noncomputable def slnBaseChangeRMap {R : Type u} [CommRing R] {H H2 B2 H2H B2H : Type*}
    [CommRing H] [CommRing H2] [CommRing B2] [CommRing H2H] [CommRing B2H]
    [Algebra R H] [Algebra R H2] [Algebra R B2]
    [Algebra H H2H] [Algebra H B2H]
    (eB2 : TensorProduct R H B2 →ₐ[H] B2H)
    (eH2 : TensorProduct R H H2 →ₐ[H] H2H) :
    TensorProduct R B2 (TensorProduct R H2 H) →+ TensorProduct H B2H H2H :=
  let swapH2 := TensorProduct.comm R H2 H
  TensorProduct.liftAddHom
    { toFun := fun b ↦
        { toFun := fun u ↦ eB2 (1 ⊗ₜ[R] b) ⊗ₜ[H] eH2 (swapH2 u)
          map_zero' := by simp
          map_add' := fun u₁ u₂ ↦ by rw [map_add, map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun _ ↦ by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
        rw [TensorProduct.tmul_zero, map_zero, TensorProduct.zero_tmul]
      map_add' := fun b₁ b₂ ↦ AddMonoidHom.ext fun u ↦ by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply]
        rw [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul] }
    (fun r b u ↦ by
      have heH2_smul : ∀ (h : H) (w : TensorProduct R H H2), eH2 (h • w) = h • eH2 w :=
        fun h w ↦ eH2.toLinearMap.map_smul h w
      have heB2_smul : ∀ (h : H) (w : TensorProduct R H B2), eB2 (h • w) = h • eB2 w :=
        fun h w ↦ eB2.toLinearMap.map_smul h w
      have h1 : (1 : H) ⊗ₜ[R] (r • b) = algebraMap R H r • ((1 : H) ⊗ₜ[R] b) := by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
          smul_eq_mul, mul_one]
      have h2 : ∀ z : TensorProduct R H H2, r • z = algebraMap R H r • z := by
        intro z
        refine TensorProduct.inductionOn z (fun h x ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
        · rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm (algebraMap R H r) h]
          symm
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
        · rw [smul_add, smul_add, hz₁, hz₂]
      change eB2 (1 ⊗ₜ[R] (r • b)) ⊗ₜ[H] eH2 (swapH2 u) =
        eB2 (1 ⊗ₜ[R] b) ⊗ₜ[H] eH2 (swapH2 (r • u))
      rw [h1, heB2_smul, swapH2.map_smul r u, h2 (swapH2 u), heH2_smul,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul])

private theorem slnBaseChangeRMap_tmul {R : Type u} [CommRing R] {H H2 B2 H2H B2H : Type*}
    [CommRing H] [CommRing H2] [CommRing B2] [CommRing H2H] [CommRing B2H]
    [Algebra R H] [Algebra R H2] [Algebra R B2]
    [Algebra H H2H] [Algebra H B2H]
    (eB2 : TensorProduct R H B2 →ₐ[H] B2H)
    (eH2 : TensorProduct R H H2 →ₐ[H] H2H)
    (b : B2) (u : TensorProduct R H2 H) :
    slnBaseChangeRMap eB2 eH2 (b ⊗ₜ[R] u) =
      eB2 ((1 : H) ⊗ₜ[R] b) ⊗ₜ[H] eH2 (TensorProduct.comm R H2 H u) := rfl

private theorem slnBaseChangeRMap_apply {R : Type u} [CommRing R] {H H2 B2 H2H B2H : Type*}
    [CommRing H] [CommRing H2] [CommRing B2] [CommRing H2H] [CommRing B2H]
    [Algebra R H] [Algebra R H2] [Algebra R B2]
    [Algebra H H2H] [Algebra H B2H]
    (eB2 : TensorProduct R H B2 →ₐ[H] B2H)
    (eH2 : TensorProduct R H H2 →ₐ[H] H2H)
    (b : B2) (x : H2) (h : H) :
    slnBaseChangeRMap eB2 eH2 (b ⊗ₜ[R] (x ⊗ₜ[R] h)) =
      eB2 ((1 : H) ⊗ₜ[R] b) ⊗ₜ[H] eH2 (h ⊗ₜ[R] x) := rfl

private theorem slnBaseChange_coact_eq {R : Type u} [CommRing R] {H H2 B2 H2H B2H : Type*}
    [CommRing H] [CommRing H2] [CommRing B2] [CommRing H2H] [CommRing B2H]
    [Algebra R H] [Bialgebra R H2] [Bialgebra R B2]
    [Bialgebra H H2H] [Bialgebra H B2H]
    (π2 : H2 →ₐc[R] B2) (π2H : H2H →ₐc[H] B2H)
    (eH2 : TensorProduct R H H2 →ₐc[H] H2H) (eB2 : TensorProduct R H B2 →ₐ[H] B2H)
    (hpi_comm : ∀ b : H2, π2H (eH2 (1 ⊗ₜ[R] b)) = eB2 (1 ⊗ₜ[R] π2 b))
    (u : TensorProduct R H2 H) :
    TensorProduct.map (π2H : H2H →ₗ[H] B2H) LinearMap.id
        (Coalgebra.comul (R := H) (eH2 (TensorProduct.comm R H2 H u))) =
      slnBaseChangeRMap eB2 eH2.toAlgHom
        ((TensorProduct.assoc R B2 H2 H)
          (TensorProduct.map
            (TensorProduct.map (π2 : H2 →ₗ[R] B2) LinearMap.id ∘ₗ
              Coalgebra.comul (R := R)) LinearMap.id u)) := by
  let incH2 : H2 →+* H2H :=
    eH2.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hinc_co (x : H2) : Coalgebra.comul (R := H) (incH2 x) =
      TensorProduct.map eH2.toLinearMap eH2.toLinearMap
        (TensorProduct.AlgebraTensorModule.distribBaseChange R H H2 H2
          ((1 : H) ⊗ₜ[R] Coalgebra.comul (R := R) x)) := by
    have hc := (LinearMap.congr_fun eH2.toCoalgHom.map_comp_comul (1 ⊗ₜ[R] x)).symm
    change Coalgebra.comul (R := H) (incH2 x) =
      TensorProduct.map eH2.toLinearMap eH2.toLinearMap
        (Coalgebra.comul (R := H) (1 ⊗ₜ[R] x)) at hc
    rw [hc, ← Bialgebra.comulAlgHom_apply, TensorProduct.comulAlgHom_baseChange]
    rfl
  let L : TensorProduct R H2 H →+ TensorProduct H B2H H2H :=
    (TensorProduct.map (π2H : H2H →ₗ[H] B2H) LinearMap.id ∘ₗ
      Coalgebra.comul (R := H)).toAddMonoidHom.comp
      (eH2.toLinearMap.toAddMonoidHom.comp (TensorProduct.comm R H2 H).toAddMonoidHom)
  let R' : TensorProduct R H2 H →+ TensorProduct H B2H H2H :=
    (slnBaseChangeRMap eB2 eH2.toAlgHom).comp
      ((TensorProduct.assoc R B2 H2 H).toAddMonoidHom.comp
        (TensorProduct.map
          (TensorProduct.map (π2 : H2 →ₗ[R] B2) LinearMap.id ∘ₗ
            Coalgebra.comul (R := R)) LinearMap.id).toAddMonoidHom)
  suffices hLR : ∀ z : TensorProduct R H2 H, L z = R' z from hLR u
  intro z
  refine TensorProduct.inductionOn z (fun x h ↦ ?_)
    (fun u₁ u₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
  change TensorProduct.map (π2H : H2H →ₗ[H] B2H) LinearMap.id
      (Coalgebra.comul (R := H) (eH2 (h ⊗ₜ[R] x))) =
    slnBaseChangeRMap eB2 eH2.toAlgHom
      ((TensorProduct.assoc R B2 H2 H)
        ((TensorProduct.map (π2 : H2 →ₗ[R] B2) LinearMap.id (Coalgebra.comul (R := R) x)) ⊗ₜ[R]
          h))
  have heH2_xh : eH2 (h ⊗ₜ[R] x) = h • incH2 x := by
    have htm : (h ⊗ₜ[R] x : TensorProduct R H H2) = h • ((1 : H) ⊗ₜ[R] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change eH2 (h ⊗ₜ[R] x) = h • eH2 (1 ⊗ₜ[R] x)
    rw [htm]
    exact eH2.toLinearMap.map_smul h (1 ⊗ₜ[R] x)
  have hcomul_xh : Coalgebra.comul (R := H) (eH2 (h ⊗ₜ[R] x)) =
      h • Coalgebra.comul (R := H) (incH2 x) := by
    rw [heH2_xh]
    exact (Coalgebra.comul (R := H)).map_smul h (incH2 x)
  rw [hcomul_xh, hinc_co]
  have hsmL : (TensorProduct.map (π2H : H2H →ₗ[H] B2H) LinearMap.id)
      (h • (TensorProduct.map eH2.toLinearMap eH2.toLinearMap)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R H H2 H2)
          ((1 : H) ⊗ₜ[R] Coalgebra.comul (R := R) x))) =
      h • (TensorProduct.map (π2H : H2H →ₗ[H] B2H) LinearMap.id)
        ((TensorProduct.map eH2.toLinearMap eH2.toLinearMap)
          ((TensorProduct.AlgebraTensorModule.distribBaseChange R H H2 H2)
            ((1 : H) ⊗ₜ[R] Coalgebra.comul (R := R) x))) :=
    map_smul _ h _
  rw [hsmL]
  let inc1 : TensorProduct R H2 H2 →+ TensorProduct R H (TensorProduct R H2 H2) :=
    (TensorProduct.mk R H (TensorProduct R H2 H2) (1 : H)).toAddMonoidHom
  let L2 : TensorProduct R H2 H2 →+ TensorProduct H B2H H2H :=
    (smulAddHom H (TensorProduct H B2H H2H) h).comp
      ((TensorProduct.map (π2H : H2H →ₗ[H] B2H) LinearMap.id).toAddMonoidHom.comp
        ((TensorProduct.map eH2.toLinearMap eH2.toLinearMap).toAddMonoidHom.comp
          ((TensorProduct.AlgebraTensorModule.distribBaseChange R H H2 H2).toAddMonoidHom.comp
            inc1)))
  let tmulH : TensorProduct R B2 H2 →+ TensorProduct R (TensorProduct R B2 H2) H :=
    ((TensorProduct.mk R (TensorProduct R B2 H2) H).flip h).toAddMonoidHom
  let R2 : TensorProduct R H2 H2 →+ TensorProduct H B2H H2H :=
    (slnBaseChangeRMap eB2 eH2.toAlgHom).comp
      ((TensorProduct.assoc R B2 H2 H).toAddMonoidHom.comp
        (tmulH.comp (TensorProduct.map (π2 : H2 →ₗ[R] B2) LinearMap.id).toAddMonoidHom))
  suffices hLR2 : ∀ w : TensorProduct R H2 H2, L2 w = R2 w from hLR2 (Coalgebra.comul (R := R) x)
  intro w
  refine TensorProduct.inductionOn w (fun b x' ↦ ?_)
    (fun w₁ w₂ hw₁ hw₂ ↦ by rw [map_add, map_add, hw₁, hw₂])
  change h • (π2H (eH2 ((1 : H) ⊗ₜ[R] b)) ⊗ₜ[H] eH2 ((1 : H) ⊗ₜ[R] x')) =
    eB2 ((1 : H) ⊗ₜ[R] π2 b) ⊗ₜ[H] eH2 (h ⊗ₜ[R] x')
  have hsm2 : eH2 (h ⊗ₜ[R] x') = h • eH2 ((1 : H) ⊗ₜ[R] x') := by
    have htm : (h ⊗ₜ[R] x' : TensorProduct R H H2) = h • ((1 : H) ⊗ₜ[R] x') := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htm]
    exact eH2.toLinearMap.map_smul h (1 ⊗ₜ[R] x')
  rw [hpi_comm b, hsm2, TensorProduct.tmul_smul]

private theorem slnBaseChange_coassoc_eq {R : Type u} [CommRing R] {H Bn H2 B2 : Type*}
    [CommRing H] [CommRing Bn] [CommRing H2] [CommRing B2]
    [Bialgebra R H] [Bialgebra R Bn] [Bialgebra R H2] [Bialgebra R B2]
    (πn : H →ₐc[R] Bn) (π2 : H2 →ₐc[R] B2) (φ : H →ₐc[R] H2) (ψ : Bn →ₐc[R] B2)
    (hcomm : ∀ x : H, ψ (πn x) = π2 (φ x))
    {wB : GroupLike R Bn} {w2 : GroupLike R B2} (hw : (ψ wB : B2) = w2)
    (f : H) (hf : f ∈ Bialgebra.semiInvariantSubmodule πn wB) :
    (TensorProduct.assoc R B2 H2 H)
      (TensorProduct.map
        (TensorProduct.map (π2 : H2 →ₗ[R] B2) LinearMap.id ∘ₗ
          Coalgebra.comul (R := R)) LinearMap.id
        (TensorProduct.map (φ : H →ₗ[R] H2) LinearMap.id (Coalgebra.comul (R := R) f))) =
      (w2 : B2) ⊗ₜ[R]
        (TensorProduct.map (φ : H →ₗ[R] H2) LinearMap.id (Coalgebra.comul (R := R) f)) := by
  let idH : H →ₗ[R] H := LinearMap.id
  let idH2 : H2 →ₗ[R] H2 := LinearMap.id
  let idHH : TensorProduct R H H →ₗ[R] TensorProduct R H H := LinearMap.id
  let idH2H : TensorProduct R H2 H →ₗ[R] TensorProduct R H2 H := LinearMap.id
  let φH : TensorProduct R H H →ₗ[R] TensorProduct R H2 H := TensorProduct.map (φ : H →ₗ[R] H2) idH
  let ψπn : H →ₗ[R] B2 := (ψ : Bn →ₗ[R] B2) ∘ₗ (πn : H →ₗ[R] Bn)
  have ha := congrArg (TensorProduct.map ψπn φH)
    (LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := H)) f)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_def,
    LinearMap.lTensor_def] at ha
  have hL_eq : (TensorProduct.map ψπn φH)
      ((TensorProduct.assoc R H H H)
        (TensorProduct.map (Coalgebra.comul (R := R)) idH (Coalgebra.comul (R := R) f))) =
      (TensorProduct.assoc R B2 H2 H)
        (TensorProduct.map (TensorProduct.map (π2 : H2 →ₗ[R] B2) idH2 ∘ₗ
            Coalgebra.comul (R := R)) idH
          (φH (Coalgebra.comul (R := R) f))) := by
    let map3 : TensorProduct R H (TensorProduct R H H) →ₗ[R]
        TensorProduct R B2 (TensorProduct R H2 H) :=
      TensorProduct.map ψπn φH
    let F1 : TensorProduct R H H →ₗ[R] TensorProduct R B2 (TensorProduct R H2 H) :=
      (map3 ∘ₗ (TensorProduct.assoc R H H H).toLinearMap) ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R)) idH
    let m2 : TensorProduct R H2 H →ₗ[R] TensorProduct R (TensorProduct R B2 H2) H :=
      TensorProduct.map (TensorProduct.map (π2 : H2 →ₗ[R] B2) idH2 ∘ₗ Coalgebra.comul (R := R)) idH
    let F2 : TensorProduct R H H →ₗ[R] TensorProduct R B2 (TensorProduct R H2 H) :=
      ((TensorProduct.assoc R B2 H2 H).toLinearMap ∘ₗ m2) ∘ₗ φH
    have hF : F1 = F2 := by
      refine TensorProduct.ext' fun a b ↦ ?_
      change (TensorProduct.map ψπn φH)
          (TensorProduct.assoc R H H H (Coalgebra.comul (R := R) a ⊗ₜ[R] b)) =
        (TensorProduct.assoc R B2 H2 H)
          ((TensorProduct.map (π2 : H2 →ₗ[R] B2) idH2
            (Coalgebra.comul (R := R) (φ a))) ⊗ₜ[R] b)
      have hφa := (LinearMap.congr_fun φ.toCoalgHom.map_comp_comul a).symm
      change Coalgebra.comul (R := R) (φ a) =
        TensorProduct.map (φ : H →ₗ[R] H2) (φ : H →ₗ[R] H2) (Coalgebra.comul (R := R) a) at hφa
      rw [hφa]
      let G1 : TensorProduct R H H →+ TensorProduct R B2 (TensorProduct R H2 H) :=
        (map3 ∘ₗ
          (TensorProduct.assoc R H H H).toLinearMap).toAddMonoidHom.comp
          ((TensorProduct.mk R (TensorProduct R H H) H).flip b).toAddMonoidHom
      let G2 : TensorProduct R H H →+ TensorProduct R B2 (TensorProduct R H2 H) :=
        (TensorProduct.assoc R B2 H2 H).toLinearMap.toAddMonoidHom.comp
          (((TensorProduct.mk R (TensorProduct R B2 H2) H).flip b).toAddMonoidHom.comp
            (TensorProduct.map (π2 : H2 →ₗ[R] B2) idH2 ∘ₗ
              TensorProduct.map (φ : H →ₗ[R] H2) (φ : H →ₗ[R] H2)).toAddMonoidHom)
      suffices hG : ∀ z : TensorProduct R H H, G1 z = G2 z from hG (Coalgebra.comul (R := R) a)
      intro z
      refine TensorProduct.inductionOn z (fun x y ↦ ?_)
        (fun w₁ w₂ hw₁ hw₂ ↦ by rw [map_add, map_add, hw₁, hw₂])
      change (ψ (πn x) ⊗ₜ[R] (φ y ⊗ₜ[R] b)) = (π2 (φ x) ⊗ₜ[R] (φ y ⊗ₜ[R] b))
      rw [hcomm x]
    have hL1 : (TensorProduct.map ψπn φH)
        ((TensorProduct.assoc R H H H)
          (TensorProduct.map (Coalgebra.comul (R := R)) idH (Coalgebra.comul (R := R) f))) =
        F1 (Coalgebra.comul (R := R) f) := rfl
    have hL2 : (TensorProduct.assoc R B2 H2 H)
        (TensorProduct.map (TensorProduct.map (π2 : H2 →ₗ[R] B2) idH2 ∘ₗ
            Coalgebra.comul (R := R)) idH
          (φH (Coalgebra.comul (R := R) f))) =
        F2 (Coalgebra.comul (R := R) f) := rfl
    rw [hL1, hL2, hF]
  have hR_eq : (TensorProduct.map ψπn φH)
      (TensorProduct.map idH (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R) f)) =
      (w2 : B2) ⊗ₜ[R] (φH (Coalgebra.comul (R := R) f)) := by
    have h1 : (TensorProduct.map ψπn φH)
        (TensorProduct.map idH (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R) f)) =
        TensorProduct.map (ψ : Bn →ₗ[R] B2) idH2H
          (TensorProduct.map (πn : H →ₗ[R] Bn) (φH ∘ₗ Coalgebra.comul (R := R))
            (Coalgebra.comul (R := R) f)) := by
      let H1 : TensorProduct R H H →ₗ[R] TensorProduct R B2 (TensorProduct R H2 H) :=
        TensorProduct.map ψπn φH ∘ₗ TensorProduct.map idH (Coalgebra.comul (R := R))
      let H2' : TensorProduct R H H →ₗ[R] TensorProduct R B2 (TensorProduct R H2 H) :=
        TensorProduct.map (ψ : Bn →ₗ[R] B2) idH2H ∘ₗ
          TensorProduct.map (πn : H →ₗ[R] Bn) (φH ∘ₗ Coalgebra.comul (R := R))
      have hH : H1 = H2' := TensorProduct.ext' fun a b ↦ rfl
      exact LinearMap.congr_fun hH (Coalgebra.comul (R := R) f)
    have h2 : TensorProduct.map (πn : H →ₗ[R] Bn) (φH ∘ₗ Coalgebra.comul (R := R))
        (Coalgebra.comul (R := R) f) =
        (wB : Bn) ⊗ₜ[R] (φH (Coalgebra.comul (R := R) f)) := by
      let idBn : Bn →ₗ[R] Bn := LinearMap.id
      have hcomp : TensorProduct.map (πn : H →ₗ[R] Bn) (φH ∘ₗ Coalgebra.comul (R := R)) =
          TensorProduct.map idBn (φH ∘ₗ Coalgebra.comul (R := R)) ∘ₗ
            TensorProduct.map (πn : H →ₗ[R] Bn) idH :=
        TensorProduct.ext' fun a b ↦ rfl
      rw [hcomp, LinearMap.comp_apply, Bialgebra.mem_semiInvariantSubmodule_iff.mp hf,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
    rw [h1, h2, TensorProduct.map_tmul, LinearMap.id_apply]
    exact congrArg (fun x : B2 ↦ x ⊗ₜ[R] (φH (Coalgebra.comul (R := R) f))) hw
  exact hL_eq.symm.trans (ha.trans hR_eq)

/-- **Non-dominant Borel--Weil vanishing for `SLₙ` over every commutative ring `R`**:
if `μ : Fin n → ℤ` is not monotone (`¬ Monotone μ`), then
`Bialgebra.semiInvariantSubmodule (UpperTriangular.coordinateMap R n).hom (slnBorelWeight R n μ) =
  ⊥`. -/
theorem semiInvariantSubmodule_slnBorelWeight_eq_bot_of_not_monotone (R : Type u) [CommRing R]
    (n : ℕ) {μ : Fin n → ℤ} (hμ : ¬ Monotone μ) :
    Bialgebra.semiInvariantSubmodule (UpperTriangular.coordinateMap R n).hom
        (slnBorelWeight R n μ) = ⊥ := by
  have hadj : ∃ k : ℕ, ∃ hk : k + 1 < n, μ ⟨k + 1, hk⟩ < μ ⟨k, by omega⟩ := by
    by_contra h; push Not at h
    refine hμ fun a b hab ↦ ?_
    have hstep : ∀ d : ℕ, ∀ hbd : a.1 + d < n, μ a ≤ μ ⟨a.1 + d, hbd⟩ := by
      intro d; induction d with
      | zero => intro hbd; simp [Fin.eta]
      | succ d ih => intro hbd; exact (ih (by omega)).trans (h (a.1 + d) hbd)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hab : a.1 ≤ b.1)
    exact (Fin.ext hd.symm : (⟨a.1 + d, hd ▸ b.2⟩ : Fin n) = b) ▸ hstep d (hd ▸ b.2)
  obtain ⟨k, hk, hlt⟩ := hadj
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
  let H := coordinateHopfAlgebra R n
  let Bn := UpperTriangular.coordinateHopfAlgebra R n
  let H2 := coordinateHopfAlgebra R 2
  let B2 := Borel.coordinateHopfAlgebra R
  let φ : H →ₐc[R] H2 := (sl2EmbedSLnCoordinateMap R k hk).hom
  let ψ : Bn →ₐc[R] B2 := (sl2EmbedSLnBorelCoordinateMap R k hk).hom
  let πn := (UpperTriangular.coordinateMap R n).hom
  let π2 := (Borel.coordinateMap R).hom
  let π2H := (Borel.coordinateMap H).hom
  let eH2 := (SpecialLinear.coordinateHopfAlgebraBaseChangeIso R H 2).hom.hom
  let eB2 := (UpperTriangular.coordinateHopfAlgebraBaseChangeIso R H 2).hom.hom
  let swapH2 := TensorProduct.comm R H2 H
  let u := TensorProduct.map (φ : H →ₗ[R] H2) LinearMap.id (Coalgebra.comul (R := R) f)
  let zH2 : coordinateHopfAlgebra H 2 := eH2 (swapH2 u)
  have hz_semi : zH2 ∈ Bialgebra.semiInvariantSubmodule (Borel.coordinateMap H).hom
      (sl2BorelWeight H (μ ⟨k + 1, hk⟩ - μ ⟨k, by omega⟩)) := by
    rw [Bialgebra.mem_semiInvariantSubmodule_iff]
    have hpi_comm : ∀ b : H2, π2H (eH2 (1 ⊗ₜ[R] b)) = eB2 (1 ⊗ₜ[R] π2 b) := fun b ↦
      congrArg (fun g : CommHopfAlgCat.baseChange (coordinateHopfAlgebra R 2) ⟶
          UpperTriangular.coordinateHopfAlgebra H 2 ↦ g.hom (1 ⊗ₜ[R] b))
        (UpperTriangular.baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom
          R H 2).symm
    have hcomm : ∀ x : H, ψ (πn x) = π2 (φ x) := fun x ↦
      congrArg (fun g : coordinateHopfAlgebra R n ⟶ Borel.coordinateHopfAlgebra R ↦ g.hom x)
        (sl2EmbedSLn_borel_comm R k hk)
    change TensorProduct.map (π2H : coordinateHopfAlgebra H 2 →ₗ[H] Borel.coordinateHopfAlgebra H)
        LinearMap.id (Coalgebra.comul (R := H) (eH2 (swapH2 u))) = _
    rw [slnBaseChange_coact_eq π2 π2H eH2 eB2.toAlgHom hpi_comm u,
      slnBaseChange_coassoc_eq πn π2 φ ψ hcomm (sl2EmbedSLnBorel_map_slnBorelWeight R k hk μ) f hf,
      slnBaseChangeRMap_tmul]
    congr 1
    exact baseChange_sl2BorelWeight R H (μ ⟨k + 1, hk⟩ - μ ⟨k, by omega⟩)
  have hz0 : zH2 = 0 := by
    rw [semiInvariantSubmodule_sl2BorelWeight_eq_bot_of_neg H (sub_neg.mpr hlt)] at hz_semi
    exact (Submodule.mem_bot H).mp hz_semi
  have hz_zero : u = 0 := by
    have hinv := congrArg (SpecialLinear.coordinateHopfAlgebraBaseChangeIso R H 2).inv.hom hz0
    have hid : ∀ w : TensorProduct R H H2,
        (SpecialLinear.coordinateHopfAlgebraBaseChangeIso R H 2).inv.hom (eH2 w) = w :=
      fun w ↦ congrArg (fun g ↦ g.hom w)
        (SpecialLinear.coordinateHopfAlgebraBaseChangeIso R H 2).hom_inv_id
    rw [hid, map_zero] at hinv
    exact swapH2.injective hinv
  have hcounit := congrArg ((TensorProduct.lid R H).toLinearMap ∘ₗ
    (Bialgebra.counitAlgHom R H2).toLinearMap.rTensor H) hz_zero
  have hrec : (TensorProduct.lid R H)
      ((Bialgebra.counitAlgHom R H2).toLinearMap.rTensor H u) = f := by
    have hcomp : (Bialgebra.counitAlgHom R H2).toLinearMap.rTensor H ∘ₗ
        TensorProduct.map (φ : H →ₗ[R] H2) LinearMap.id =
        (Coalgebra.counit (R := R) (A := H)).rTensor H := by
      refine TensorProduct.ext' fun a b ↦ ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        Bialgebra.counitAlgHom_apply]
      congr 1; exact LinearMap.congr_fun φ.toCoalgHom.counit_comp a
    rw [← LinearMap.comp_apply, hcomp, ← LinearMap.comp_apply,
      LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := R)) f,
      TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul]
  exact hrec.symm.trans hcounit

/-- **Non-emptiness / dominance equivalence for `SLₙ` semi-invariants**: over any nontrivial
commutative ring `R`, `Bialgebra.semiInvariantSubmodule (UpperTriangular.coordinateMap R n).hom
(slnBorelWeight R n μ) ≠ ⊥` if and only if `Monotone μ` (i.e. `μ 0 ≤ μ 1 ≤ ... ≤ μ (n - 1)`). -/
theorem semiInvariantSubmodule_slnBorelWeight_ne_bot_iff (R : Type u) [CommRing R] [Nontrivial R]
    (n : ℕ) (μ : Fin n → ℤ) :
    Bialgebra.semiInvariantSubmodule (UpperTriangular.coordinateMap R n).hom
        (slnBorelWeight R n μ) ≠ ⊥ ↔ Monotone μ := by
  constructor
  · intro hne; by_contra hnot
    exact hne (semiInvariantSubmodule_slnBorelWeight_eq_bot_of_not_monotone R n hnot)
  · intro hμ heq
    have hmem := slnHighestWeightVector_mem_semiInvariantSubmodule R n μ hμ
    rw [heq, Submodule.mem_bot] at hmem
    have hc := congrArg (Coalgebra.counit (R := R)) hmem
    rw [counit_slnHighestWeightVector_eq_one, map_zero] at hc
    exact one_ne_zero hc

/-- **Dominance classification for `SLₙ` costandard modules**: over any field `k`,
`Bialgebra.costandardModule (UpperTriangular.coordinateMap k n).hom (slnBorelWeight k n μ) ≠ ⊥`
if and only if `Monotone μ`. -/
theorem costandardModule_slnBorelWeight_ne_bot_iff (k : Type u) [Field k] (n : ℕ) (μ : Fin n → ℤ) :
    Bialgebra.costandardModule (UpperTriangular.coordinateMap k n).hom
        (slnBorelWeight k n μ) ≠ ⊥ ↔ Monotone μ := by
  let e := Bialgebra.costandardSemiInvariantEquiv
    (UpperTriangular.coordinateMap k n).hom (slnBorelWeight k n μ)
  constructor
  · intro hne
    refine (semiInvariantSubmodule_slnBorelWeight_ne_bot_iff k n μ).mp fun hbot ↦ hne ?_
    rw [eq_bot_iff]; intro x hx
    have hmem : (e ⟨x, hx⟩ : coordinateHopfAlgebra k n) ∈
        (⊥ : Submodule k (coordinateHopfAlgebra k n)) :=
      IsConcreteLE.le_iff.mp hbot.le (e ⟨x, hx⟩).2
    have hsemi : e ⟨x, hx⟩ = 0 := Subtype.ext ((Submodule.mem_bot k).mp hmem)
    exact Subcomodule.mem_bot.mpr
      (congrArg Subtype.val (e.injective (hsemi.trans (map_zero e).symm)))
  · intro hμ hbot
    refine (semiInvariantSubmodule_slnBorelWeight_ne_bot_iff k n μ).mpr hμ ?_
    rw [eq_bot_iff]; intro f hf
    have hx : (e.symm ⟨f, hf⟩).1 ∈
        (⊥ : Subcomodule k (coordinateHopfAlgebra k n)
          (TensorProduct k (Bialgebra.CharacterComodule (slnBorelWeight k n μ))
            (coordinateHopfAlgebra k n))) :=
      IsConcreteLE.le_iff.mp hbot.le (e.symm ⟨f, hf⟩).2
    have h0 : e.symm ⟨f, hf⟩ = 0 := Subtype.ext (Subcomodule.mem_bot.mp hx)
    have hf0 := congrArg (fun z : Bialgebra.semiInvariantSubmodule
        (UpperTriangular.coordinateMap k n).hom (slnBorelWeight k n μ) ↦
        (z : coordinateHopfAlgebra k n))
      ((e.apply_symm_apply ⟨f, hf⟩).symm.trans ((congrArg e h0).trans (map_zero e)))
    exact (Submodule.mem_bot k).mpr hf0

end SLnBorelWeil

end Matrix.SpecialLinearGroup
