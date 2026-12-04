module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.Pi.Basic
public import TauCeti.RepresentationTheory.Rep.Dual
public import TauCeti.RepresentationTheory.SymmetricPower

import PaperLib.RepresentationTheory.Modular.GreenVertex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.FinCases
import TauCeti.Data.Sym.Basic
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RepresentationTheory.Regular
import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Two-Dimensional Upper Unipotent Representations, Symmetric Powers, and Regular Splittings

Two-dimensional upper-triangular unipotent representations `Representation.upperUnipotentTwo ω`
associated with group homomorphisms `ω : G →* Multiplicative k`, the structure and isomorphism
classification of two-dimensional representations of finite `p`-groups in characteristic `p`,
canonical bases and explicit binomial action formulas on symmetric powers `Sym[R]^m (Fin 2 → R)`
and their duals, canonical chain inclusions and dual projections, and the Dickson--Vandermonde
evaluation splitting `S^{d + |G|}(W) ≅ S^d(W) ⊞ k[G]` when `ω` is injective over a field.

## Main declarations

- `Representation.upperUnipotentTwo`, `Representation.upperUnipotentTwo_det`,
  `Representation.upperUnipotentTwo_injective_iff`: 2-dimensional upper unipotent representations.
- `Representation.IsSpecialLinearFinTwo`: determinant-one predicate for 2-dimensional
  representations.
- `Rep.exists_upperUnipotentTwo_iso_of_finrank_two`, `Rep.upperUnipotentTwo_indecomposable_iff`,
  `Rep.upperUnipotentTwo_iso_iff`: classification of 2-dimensional modular representations of
  finite `p`-groups.
- `Representation.symFinTwoBasis`, `Representation.dualSymFinTwoBasis`,
  `Representation.upperUnipotentTwo_symmetricPower_apply_basis`,
  `Representation.upperUnipotentTwo_dualSymmetricPower_apply_basis`: canonical bases and binomial
  action formulas.
- `Rep.symUpperUnipotentIncl`, `Rep.dualSymUpperUnipotentProj`, `Rep.ker_dualSymUpperUnipotentProj`:
  chain inclusions and dual projections.
- `Rep.upperUnipotentTwo_sym_pred_card_iso_leftRegular`,
  `Rep.upperUnipotentTwo_sym_add_card_iso`, `Rep.upperUnipotentTwo_dualSym_add_card_iso`,
  `Rep.upperUnipotentTwo_dualSym_mod_card_iso`: Dickson--Vandermonde regular-summand splittings.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct MonoidAlgebra

namespace Representation

/-! ### 1. Upper-Triangular 2-Dimensional Unipotent Representations & `SL₂` Predicate -/

section UpperUnipotent

variable {k G : Type*} [CommRing k] [Group G]

/-- The 2-dimensional upper-triangular unipotent representation of `G` over `k` associated with
`ω : G →* Multiplicative k`, acting by `![v 0 + (ω g).toAdd * v 1, v 1]`. -/
def upperUnipotentTwo (ω : G →* Multiplicative k) : Representation k G (Fin 2 → k) where
  toFun g :=
    { toFun := fun v ↦ ![v 0 + (ω g).toAdd * v 1, v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add, add_assoc, add_left_comm]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [mul_add, mul_left_comm] }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' g h := LinearMap.ext fun v ↦ by
    ext i; fin_cases i <;> simp [add_mul, add_left_comm, add_comm]

/-- Definitional characterization of `Representation.upperUnipotentTwo`. -/
theorem upperUnipotentTwo_def (ω : G →* Multiplicative k) (g : G) :
    upperUnipotentTwo ω g =
      { toFun := fun v ↦ ![v 0 + (ω g).toAdd * v 1, v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add, add_assoc, add_left_comm]
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [mul_add, mul_left_comm] } :=
  rfl

/-- Pointwise evaluation of `Representation.upperUnipotentTwo`. -/
@[simp, grind =]
theorem upperUnipotentTwo_apply (ω : G →* Multiplicative k) (g : G) (v : Fin 2 → k) :
    upperUnipotentTwo ω g v = ![v 0 + (ω g).toAdd * v 1, v 1] :=
  rfl

/-- Every operator in `Representation.upperUnipotentTwo ω` has determinant `1`. -/
@[simp]
theorem upperUnipotentTwo_det (ω : G →* Multiplicative k) (g : G) :
    LinearMap.det (upperUnipotentTwo ω g) = 1 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun k (Fin 2)), Matrix.det_fin_two]
  simp

/-- `Representation.upperUnipotentTwo ω` is faithful if and only if `ω` is injective. -/
theorem upperUnipotentTwo_injective_iff (ω : G →* Multiplicative k) :
    Function.Injective (upperUnipotentTwo ω) ↔ Function.Injective ω := by
  refine ⟨fun hinj a b hab ↦ ?_, fun hinj g h hgh ↦ ?_⟩
  · have heq : upperUnipotentTwo ω a = upperUnipotentTwo ω b := by
      ext v i; fin_cases i <;> simp [hab]
    exact hinj heq
  · have h0 := congr_fun (LinearMap.congr_fun hgh ![0, 1]) 0
    simp only [upperUnipotentTwo_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_add, mul_one] at h0
    exact hinj (Multiplicative.toAdd.injective h0)

end UpperUnipotent

section SpecialLinear

/-- Predicate asserting that every group element in a 2-dimensional representation `ρ` acts with
determinant `1`. -/
def IsSpecialLinearFinTwo {R G : Type*} [CommRing R] [Monoid G]
    (ρ : Representation R G (Fin 2 → R)) : Prop :=
  ∀ g : G, LinearMap.det (ρ g) = 1

/-- Definitional unfolding of `Representation.IsSpecialLinearFinTwo`. -/
theorem isSpecialLinearFinTwo_def {R G : Type*} [CommRing R] [Monoid G]
    (ρ : Representation R G (Fin 2 → R)) :
    ρ.IsSpecialLinearFinTwo ↔ ∀ g : G, LinearMap.det (ρ g) = 1 :=
  Iff.rfl

/-- `Representation.upperUnipotentTwo ω` satisfies `IsSpecialLinearFinTwo`. -/
@[simp]
theorem upperUnipotentTwo_isSpecialLinearFinTwo {k G : Type*} [CommRing k] [Group G]
    (ω : G →* Multiplicative k) : (upperUnipotentTwo ω).IsSpecialLinearFinTwo :=
  upperUnipotentTwo_det ω

end SpecialLinear

/-! ### 2. Canonical Bases and Explicit Binomial Formulas on Symmetric Powers -/

section SymFinTwoBasis

private def symFinTwoTuple (m : ℕ) (i : Fin (m + 1)) : Fin m → Fin 2 :=
  fun t ↦ if t.1 < m - i.1 then 0 else 1

private theorem symFinTwoTuple_eq_zero_iff (m : ℕ) (i : Fin (m + 1)) (t : Fin m) :
    symFinTwoTuple m i t = 0 ↔ t.1 < m - i.1 := by
  unfold symFinTwoTuple; split_ifs with h <;> simp [h]

private theorem card_filter_lt_eq (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun t : Fin m ↦ t.1 < k).card = k := by
  have himg : (Finset.univ.filter fun t : Fin m ↦ t.1 < k) =
      Finset.univ.image (Fin.castLE hk) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

private theorem ofFn_symFinTwoTuple (m : ℕ) (i : Fin (m + 1)) :
    Sym.ofFn (symFinTwoTuple m i) = (TauCeti.symFinTwoEquiv m).symm (Fin.rev i) := by
  apply (TauCeti.symFinTwoEquiv m).injective
  rw [(TauCeti.symFinTwoEquiv m).apply_symm_apply i.rev, Fin.ext_iff,
    TauCeti.coe_symFinTwoEquiv_apply, Sym.count_coe_ofFn, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
  simp_rw [symFinTwoTuple_eq_zero_iff]
  exact card_filter_lt_eq m (m - i.1) (Nat.sub_le m i.1)

/-- Canonical basis of `Sym[R]^m (Fin 2 → R)` indexed by `Fin (m + 1)`, where the `i`-th basis
vector has `m - i` copies of the first coordinate vector and `i` copies of the second. -/
noncomputable def symFinTwoBasis (R : Type) [CommRing R] (m : ℕ) :
    Module.Basis (Fin (m + 1)) R (Sym[R]^m (Fin 2 → R)) :=
  ((Pi.basisFun R (Fin 2)).symmetricPower m).reindex
    ((TauCeti.symFinTwoEquiv m).trans Fin.revPerm)

private theorem symFinTwoBasis_eq_tprod (R : Type) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    symFinTwoBasis R m i =
      ⨂ₛ[R] t : Fin m, Pi.basisFun R (Fin 2) (symFinTwoTuple m i t) := by
  rw [symFinTwoBasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    Fin.revPerm_symm, Fin.revPerm_apply, Module.Basis.symmetricPower_apply,
    ← ofFn_symFinTwoTuple, SymmetricPower.tprodOfSym_ofFn]

/-- Expressing the `i`-th canonical basis vector of `Sym[R]^m (Fin 2 → R)` as an explicit pure
symmetric tensor. -/
theorem symFinTwoBasis_apply (R : Type) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    symFinTwoBasis R m i =
      ⨂ₛ[R] t : Fin m, Pi.basisFun R (Fin 2) (if t.1 < m - i.1 then 0 else 1) :=
  symFinTwoBasis_eq_tprod R m i

/-- Dual basis of `Module.Dual R (Sym[R]^m (Fin 2 → R))` dual to `symFinTwoBasis R m`. -/
noncomputable def dualSymFinTwoBasis (R : Type) [CommRing R] (m : ℕ) :
    Module.Basis (Fin (m + 1)) R (Module.Dual R (Sym[R]^m (Fin 2 → R))) :=
  (symFinTwoBasis R m).dualBasis

/-- Kronecker delta evaluation of `dualSymFinTwoBasis` on `symFinTwoBasis`. -/
@[simp]
theorem dualSymFinTwoBasis_apply_symFinTwoBasis (R : Type) [CommRing R] (m : ℕ)
    (i j : Fin (m + 1)) :
    dualSymFinTwoBasis R m i (symFinTwoBasis R m j) = if i = j then 1 else 0 := by
  by_cases hij : i = j <;> simp [dualSymFinTwoBasis, hij]

/-- Action of `upperUnipotentTwo ω g` on the canonical basis `symFinTwoBasis R m` of
`Sym[R]^m (Fin 2 → R)`. -/
theorem upperUnipotentTwo_symmetricPower_apply_basis
    {R : Type} {G : Type*} [CommRing R] [Group G] (ω : G →* Multiplicative R)
    (m : ℕ) (g : G) (i : Fin (m + 1)) :
    ((upperUnipotentTwo ω).symmetricPower m g) (symFinTwoBasis R m i) =
      ∑ j : Fin (i.1 + 1), ((Nat.choose i.1 j.1 : R) * (ω g).toAdd ^ j.1) •
        symFinTwoBasis R m ⟨i.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  classical
  rw [symFinTwoBasis_eq_tprod, symmetricPower_apply_tprod]
  let e := Pi.basisFun R (Fin 2)
  let u : Fin m → (Fin 2 → R) := fun t ↦ e (symFinTwoTuple m i t)
  let v : Fin m → (Fin 2 → R) := fun t ↦ if t.1 < m - i.1 then 0 else (ω g).toAdd • e 0
  have huv : ∀ t : Fin m, upperUnipotentTwo ω g (e (symFinTwoTuple m i t)) = v t + u t :=
    fun t ↦ by
      dsimp [u, v, symFinTwoTuple, e]
      split_ifs with ht <;> (ext a; fin_cases a <;> simp)
  rw [congr_arg (SymmetricPower.tprod R) (funext huv)]
  change (SymmetricPower.tprod R) (v + u) = _
  rw [(SymmetricPower.tprod R).map_add_univ v u]
  let S : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ m - i.1 ≤ t.1
  have hScard : S.card = i.1 := by
    have hcomp : S = Finset.univ \ (Finset.univ.filter fun t : Fin m ↦ t.1 < m - i.1) := by
      ext t; simp [S, not_lt]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_fin,
      card_filter_lt_eq m (m - i.1) (Nat.sub_le m i.1)]
    omega
  have hzero : ∀ s : Finset (Fin m), s ∉ S.powerset →
      (SymmetricPower.tprod R) (s.piecewise v u) = 0 := by
    intro s hs
    obtain ⟨t₀, ht₀s, ht₀S⟩ := Finset.not_subset.mp (Finset.mem_powerset.not.mp hs)
    have ht₀lt : t₀.1 < m - i.1 := by
      have : ¬ (m - i.1 ≤ t₀.1) := by simpa [S] using ht₀S
      omega
    refine (SymmetricPower.tprod R).map_coord_zero t₀ ?_
    change (if t₀ ∈ s then v t₀ else u t₀) = 0
    simp [ht₀s, v, ht₀lt]
  rw [← Finset.sum_subset (Finset.subset_univ S.powerset) fun s _ hs ↦ hzero s hs,
    Finset.sum_powerset, hScard,
    Fin.sum_univ_eq_sum_range (fun j ↦ ((Nat.choose i.1 j : R) * (ω g).toAdd ^ j) •
      symFinTwoBasis R m ⟨i.1 - j, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hterm : ∀ s ∈ S.powersetCard j,
      (SymmetricPower.tprod R) (s.piecewise v u) =
        (ω g).toAdd ^ j • symFinTwoBasis R m ⟨i.1 - j, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
    intro s hs
    obtain ⟨hsS, hscard⟩ := Finset.mem_powersetCard.mp hs
    let c : Fin m → R := fun t ↦ if t ∈ s then (ω g).toAdd else 1
    let f : Fin m → Fin 2 := fun t ↦ if t ∈ s then 0 else symFinTwoTuple m i t
    have hrew : s.piecewise v u = fun t ↦ c t • e (f t) := by
      funext t; change (if t ∈ s then v t else u t) = c t • e (f t)
      by_cases hts : t ∈ s
      · have htS : m - i.1 ≤ t.1 := (Finset.mem_filter.mp (hsS hts)).2
        simp [c, f, hts, v, not_lt.mpr htS]
      · simp [c, f, hts, u]
    rw [hrew, (SymmetricPower.tprod R).map_smul_univ c (fun t ↦ e (f t))]
    have hprod : (∏ t : Fin m, c t) = (ω g).toAdd ^ j := by
      rw [← (Finset.prod_sdiff (Finset.subset_univ s)),
        Finset.prod_eq_one fun t ht ↦ by simp [c, (Finset.mem_sdiff.mp ht).2], one_mul,
        Finset.prod_congr rfl (g := fun _ ↦ (ω g).toAdd) fun t ht ↦ by simp [c, ht],
        Finset.prod_const, hscard]
    have hbas : (⨂ₛ[R] t : Fin m, e (f t)) =
        symFinTwoBasis R m ⟨i.1 - j, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
      rw [symFinTwoBasis_eq_tprod, ← SymmetricPower.tprodOfSym_ofFn,
        ← SymmetricPower.tprodOfSym_ofFn]
      congr 1; apply (TauCeti.symFinTwoEquiv m).injective
      rw [Fin.ext_iff, TauCeti.coe_symFinTwoEquiv_apply, TauCeti.coe_symFinTwoEquiv_apply,
        Sym.count_coe_ofFn, Sym.count_coe_ofFn]
      have hf0 : (Finset.univ.filter fun t : Fin m ↦ f t = 0) =
          (Finset.univ.filter fun t : Fin m ↦ t.1 < m - i.1) ∪ s := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, f]
        by_cases hts : t ∈ s <;> simp [hts, symFinTwoTuple_eq_zero_iff]
      have hdisj : Disjoint (Finset.univ.filter fun t : Fin m ↦ t.1 < m - i.1) s :=
        Finset.disjoint_left.mpr fun t ht hts ↦ by
          have := (Finset.mem_filter.mp ht).2
          have := (Finset.mem_filter.mp (hsS hts)).2
          omega
      rw [hf0, Finset.card_union_of_disjoint hdisj,
        card_filter_lt_eq m (m - i.1) (Nat.sub_le m i.1), hscard]
      simp_rw [symFinTwoTuple_eq_zero_iff]
      rw [card_filter_lt_eq m (m - (i.1 - j)) (Nat.sub_le m _)]; omega
    simp_rw [RingHom.id_apply]; rw [hprod, hbas]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hScard,
    ← Nat.cast_smul_eq_nsmul R, smul_smul]

/-- Action of `((upperUnipotentTwo ω).symmetricPower m).dual g` on the dual basis
`dualSymFinTwoBasis R m` of `Module.Dual R (Sym[R]^m (Fin 2 → R))`. -/
theorem upperUnipotentTwo_dualSymmetricPower_apply_basis
    {R : Type} {G : Type*} [CommRing R] [Group G] (ω : G →* Multiplicative R)
    (m : ℕ) (g : G) (i : Fin (m + 1)) :
    ((upperUnipotentTwo ω).symmetricPower m).dual g (dualSymFinTwoBasis R m i) =
      ∑ j : Fin (m - i.1 + 1), ((Nat.choose (i.1 + j.1) i.1 : R) * (-(ω g).toAdd) ^ j.1) •
        dualSymFinTwoBasis R m ⟨i.1 + j.1, by omega⟩ := by
  classical
  refine (symFinTwoBasis R m).ext fun k ↦ ?_
  rw [dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    upperUnipotentTwo_symmetricPower_apply_basis, map_inv, toAdd_inv]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    dualSymFinTwoBasis_apply_symFinTwoBasis, mul_ite, mul_one, mul_zero]
  have hk2 := k.2
  by_cases hik : i.1 ≤ k.1
  · have hL : (∑ x : Fin (k.1 + 1),
        if i = (⟨k.1 - x.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ : Fin (m + 1)) then
          (Nat.choose k.1 x.1 : R) * (-(ω g).toAdd) ^ x.1 else 0) =
        (Nat.choose k.1 (k.1 - i.1) : R) * (-(ω g).toAdd) ^ (k.1 - i.1) := by
      rw [Finset.sum_eq_single ⟨k.1 - i.1, by omega⟩]
      · simp [Nat.sub_sub_self hik]
      · intro x _ hx; split_ifs with heq
        · exfalso; apply hx; have hx2 := x.2; rw [Fin.ext_iff] at heq; ext; dsimp at heq ⊢; omega
        · rfl
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have hR : (∑ x : Fin (m - i.1 + 1),
        if (⟨i.1 + x.1, by omega⟩ : Fin (m + 1)) = k then
          (Nat.choose (i.1 + x.1) i.1 : R) * (-(ω g).toAdd) ^ x.1 else 0) =
        (Nat.choose k.1 i.1 : R) * (-(ω g).toAdd) ^ (k.1 - i.1) := by
      rw [Finset.sum_eq_single ⟨k.1 - i.1, by omega⟩]
      · simp [Nat.add_sub_cancel' hik]
      · intro x _ hx; split_ifs with heq
        · exfalso; apply hx; have hx2 := x.2; rw [Fin.ext_iff] at heq; ext; dsimp at heq ⊢; omega
        · rfl
      · intro hx; exact absurd (Finset.mem_univ _) hx
    rw [hL, hR, Nat.choose_symm hik]
  · rw [Finset.sum_eq_zero fun x _ ↦ by
        split_ifs with heq
        · exfalso; apply hik; have := congrArg Fin.val heq; dsimp at this; omega
        · rfl,
      Finset.sum_eq_zero fun x _ ↦ by
        split_ifs with heq
        · exfalso; apply hik; have := congrArg Fin.val heq; dsimp at this; omega
        · rfl]

end SymFinTwoBasis

end Representation

namespace Rep

open CategoryTheory Representation

/-! ### 3. Two-Dimensional `p`-Group Structure, Indecomposability, and Classification -/

section StructureTheorem

private noncomputable def prodIsoBiprod {k : Type u} {G : Type v} [CommRing k] [Group G]
    (A B : Rep.{w} k G) : Rep.of (A.ρ.prod B.ρ) ≅ A ⊞ B :=
  biprod.uniqueUpToIso A B (Rep.binaryBiconeIsBilimit A B)

private theorem upperUnipotentTwo_end_upperTriangular {k : Type u} {G : Type v} [Field k]
    [Group G] (ω : G →* Multiplicative k) (hω : ω ≠ 1)
    (f : End (Rep.of (Representation.upperUnipotentTwo ω))) :
    (f.asHom.hom ![1, 0]) 1 = 0 ∧ (f.asHom.hom ![1, 0]) 0 = (f.asHom.hom ![0, 1]) 1 := by
  have hg₀ : ∃ g₀ : G, (ω g₀).toAdd ≠ 0 := by
    by_contra! hzero
    exact hω (MonoidHom.ext fun g ↦ Multiplicative.toAdd.injective (hzero g))
  obtain ⟨g₀, hg₀⟩ := hg₀
  have hcomm := fun v ↦ Rep.hom_comm_apply f.asHom g₀ v
  have h0 := hcomm ![1, 0]
  have h0_eq : (upperUnipotentTwo ω g₀) ![1, 0] = ![1, 0] := by ext i; fin_cases i <;> simp
  rw [h0_eq, upperUnipotentTwo_apply] at h0
  have h10_snd : (f.asHom.hom ![1, 0]) 1 = 0 := by
    have hc := congr_fun h0 0
    simp only [Matrix.cons_val_zero, left_eq_add, mul_eq_zero] at hc
    exact hc.resolve_left hg₀
  have h1 := hcomm ![0, 1]
  have h1_eq : (upperUnipotentTwo ω g₀) ![0, 1] = (ω g₀).toAdd • ![1, 0] + ![0, 1] := by
    ext i; fin_cases i <;> simp
  rw [h1_eq, map_add, map_smul, upperUnipotentTwo_apply] at h1
  have hdiag : (f.asHom.hom ![1, 0]) 0 = (f.asHom.hom ![0, 1]) 1 := by
    have hc := congr_fun h1 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hc
    have hmul : (ω g₀).toAdd * (f.asHom.hom ![1, 0]) 0 =
        (ω g₀).toAdd * (f.asHom.hom ![0, 1]) 1 := by
      have : (ω g₀).toAdd * (f.asHom.hom ![1, 0]) 0 + (f.asHom.hom ![0, 1]) 0 =
          (f.asHom.hom ![0, 1]) 0 + (ω g₀).toAdd * (f.asHom.hom ![0, 1]) 1 := hc
      rw [add_comm ((f.asHom.hom ![0, 1]) 0)] at this
      exact add_right_cancel this
    exact mul_left_cancel₀ hg₀ hmul
  exact ⟨h10_snd, hdiag⟩

private theorem upperUnipotentTwo_end_apply {k : Type u} {G : Type v} [Field k] [Group G]
    (ω : G →* Multiplicative k) (hω : ω ≠ 1)
    (f : End (Rep.of (Representation.upperUnipotentTwo ω))) (v : Fin 2 → k) :
    f.asHom.hom v =
      ![(f.asHom.hom ![1, 0]) 0 * v 0 + (f.asHom.hom ![0, 1]) 0 * v 1,
        (f.asHom.hom ![1, 0]) 0 * v 1] := by
  obtain ⟨h10, hdiag⟩ := upperUnipotentTwo_end_upperTriangular ω hω f
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  ext i; fin_cases i
  · simp [mul_comm]
  · simp [h10, ← hdiag, mul_comm]

private theorem upperUnipotentTwo_end_isLocalRing {k : Type u} {G : Type v} [Field k] [Group G]
    (ω : G →* Multiplicative k) (hω : ω ≠ 1) :
    IsLocalRing (End (Rep.of (Representation.upperUnipotentTwo ω))) := by
  let M := Rep.of (Representation.upperUnipotentTwo ω)
  let a : End M → k := fun f ↦ (f.asHom.hom ![1, 0]) 0
  have ha_zero : a 0 = 0 := by dsimp [a]; rfl
  have ha_one : a 1 = 1 := by simp [a]
  have ha_add : ∀ f g : End M, a (f + g) = a f + a g := fun f g ↦ by
    change ((f + g).asHom.hom ![1, 0]) 0 = (f.asHom.hom ![1, 0]) 0 + (g.asHom.hom ![1, 0]) 0
    rw [End.add_asHom, Rep.add_hom]
    rfl
  have ha_isUnit : ∀ f : End M, a f ≠ 0 → IsUnit f := by
    intro f haf
    let c : k := a f
    let b : k := (f.asHom.hom ![0, 1]) 0
    have hf_sq : (f - c • (1 : End M)) * (f - c • (1 : End M)) = 0 := by
      apply CategoryTheory.End.ext
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro (v : Fin 2 → k)
      have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
      have hsub : ∀ x : Fin 2 → k,
          ((f - c • (1 : End M)).asHom.hom x : Fin 2 → k) = f.asHom.hom x - c • x := fun x ↦ by
        rw [End.sub_asHom, Rep.sub_hom, End.smul_asHom, Rep.smul_hom, End.one_asHom, Rep.hom_id]
        rfl
      have h0 : ((f - c • (1 : End M)).asHom.hom ![1, 0] : Fin 2 → k) = 0 := by
        rw [hsub, upperUnipotentTwo_end_apply ω hω f ![1, 0]]
        ext i; fin_cases i
        · change (f.asHom.hom ![1, 0]) 0 * 1 + (f.asHom.hom ![0, 1]) 0 * 0 - c * 1 = 0
          simp [c, a]
        · change (f.asHom.hom ![1, 0]) 0 * 0 - c * 0 = 0
          simp
      have h1 : ((f - c • (1 : End M)).asHom.hom ![0, 1] : Fin 2 → k) = b • ![1, 0] := by
        rw [hsub, upperUnipotentTwo_end_apply ω hω f ![0, 1]]
        ext i; fin_cases i
        · change (f.asHom.hom ![1, 0]) 0 * 0 + (f.asHom.hom ![0, 1]) 0 * 1 - c * 0 = b * 1
          simp [b]
        · change (f.asHom.hom ![1, 0]) 0 * 1 - c * 1 = b * 0
          simp [c, a]
      rw [End.mul_asHom, Rep.hom_comp, End.zero_asHom, Rep.zero_hom]
      change (f - c • (1 : End M)).asHom.hom ((f - c • (1 : End M)).asHom.hom v) = 0
      rw [hv, map_add, map_smul, map_smul, h0, h1, smul_zero, zero_add, smul_smul,
        map_smul, h0, smul_zero]
    let g : End M := (2 * c⁻¹) • (1 : End M) - (c⁻¹ * c⁻¹) • f
    have hfg : f * g = 1 := by
      have hidem : f * f = (2 * c) • f - (c * c) • (1 : End M) := by
        have hsub : (f - c • (1 : End M)) * (f - c • (1 : End M)) =
            f * f - (2 * c) • f + (c * c) • (1 : End M) := by
          rw [sub_mul, mul_sub, mul_sub]
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul, smul_smul]
          rw [two_mul, add_smul]
          abel
        have hsub' : f * f = (f - c • (1 : End M)) * (f - c • (1 : End M)) +
            ((2 * c) • f - (c * c) • (1 : End M)) := by
          rw [hsub]; abel
        rw [hsub', hf_sq, zero_add]
      dsimp [g]
      rw [mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_one, hidem,
        smul_sub, smul_smul, smul_smul]
      have h1 : (c⁻¹ * c⁻¹) * (2 * c) = 2 * c⁻¹ := by
        calc (c⁻¹ * c⁻¹) * (2 * c) = 2 * (c⁻¹ * (c⁻¹ * c)) := by ring
          _ = 2 * c⁻¹ := by rw [inv_mul_cancel₀ haf, mul_one]
      have h2 : (c⁻¹ * c⁻¹) * (c * c) = 1 := by
        calc (c⁻¹ * c⁻¹) * (c * c) = (c⁻¹ * c) * (c⁻¹ * c) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ haf, mul_one]
      rw [h1, h2, one_smul]
      abel
    have hgf : g * f = 1 := by
      have hcomm : f * g = g * f := by
        dsimp [g]
        rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
      rw [← hcomm, hfg]
    exact ⟨⟨f, g, hfg, hgf⟩, rfl⟩
  have hnontriv : Nontrivial (End M) := ⟨⟨1, 0, fun h ↦ by
    have := congrArg a h
    rw [ha_one, ha_zero] at this
    exact one_ne_zero this⟩⟩
  refine { toNontrivial := hnontriv, isUnit_or_isUnit_of_add_one := fun {f g} hfg ↦ ?_ }
  have hsum : a f + a g = 1 := by rw [← ha_add, hfg, ha_one]
  by_cases hf : a f = 0
  · rw [hf, zero_add] at hsum
    exact Or.inr (ha_isUnit g (hsum ▸ one_ne_zero))
  · exact Or.inl (ha_isUnit f hf)

/-- **Indecomposability criterion for `upperUnipotentTwo ω`**: over a field `k`,
`Rep.of (Representation.upperUnipotentTwo ω)` is indecomposable if and only if `ω ≠ 1`. -/
theorem upperUnipotentTwo_indecomposable_iff {k : Type u} {G : Type v} [Field k] [Group G]
    (ω : G →* Multiplicative k) :
    Indecomposable (Rep.of (Representation.upperUnipotentTwo ω)) ↔ ω ≠ 1 := by
  constructor
  · intro hind h1
    subst h1
    let T := Rep.trivial k G k
    let e : (Fin 2 → k) ≃ₗ[k] k × k :=
      { toFun := fun v ↦ (v 0, v 1)
        invFun := fun p ↦ ![p.1, p.2]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have eRep : (Representation.upperUnipotentTwo (1 : G →* Multiplicative k)).Equiv
        (T.ρ.prod T.ρ) := by
      refine .mk e fun g ↦ LinearMap.ext fun v ↦ ?_
      simp [e, T]
    have hiso : Rep.of (Representation.upperUnipotentTwo (1 : G →* Multiplicative k)) ≅ T ⊞ T :=
      (Rep.mkIso eRep).trans (prodIsoBiprod T T)
    rcases hind.2 T T hiso with hZ | hZ <;> exact hZ.eq_of_src (𝟙 T) 0 |> fun h ↦
      one_ne_zero (congrArg (fun f : T ⟶ T ↦ f.hom (1 : k)) h)
  · intro hω
    have : IsLocalRing (End (Rep.of (Representation.upperUnipotentTwo ω))) :=
      upperUnipotentTwo_end_isLocalRing ω hω
    exact (Rep.indecomposable_iff_isLocalRing_end_of_field
      (Rep.of (Representation.upperUnipotentTwo ω))).mpr this

/-- **Classification of 2-dimensional modular representations of finite `p`-groups**: over a field
`k` of characteristic `p`, every 2-dimensional `k[G]`-module `W` of a finite `p`-group `G` is
isomorphic to `Rep.of (Representation.upperUnipotentTwo ω)` for some homomorphism
`ω : G →* Multiplicative k`. -/
theorem exists_upperUnipotentTwo_iso_of_finrank_two {k : Type u} {G : Type v} [Field k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Group G] [Finite G] (hG : IsPGroup p G)
    (W : Rep.{u} k G) (hdim : Module.finrank k W = 2) :
    ∃ ω : G →* Multiplicative k, Nonempty (W ≅ Rep.of (Representation.upperUnipotentTwo ω)) := by
  have hdimV : Module.finrank k W.V = 2 := hdim
  have : Module.Finite k W.V := Module.finite_of_finrank_pos (R := k) (by omega)
  have : Nontrivial W.V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have hpowW : ∀ g : G, ∃ n : ℕ, W.ρ g ^ p ^ n = 1 := fun g ↦ by
    obtain ⟨n, hn⟩ := hG g
    exact ⟨n, by rw [← map_pow, hn, map_one]⟩
  obtain ⟨e₀, he₀, hfix₀⟩ := W.ρ.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one p hpowW
  let S : Submodule k W.V := Submodule.span k {e₀}
  have hS_stable : ∀ g : G, ∀ x ∈ S, W.ρ g x ∈ S := by
    intro g x hx
    rw [Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, by rw [map_smul, hfix₀ g]⟩
  let Q := W.V ⧸ S
  have hS_dim : Module.finrank k S = 1 := finrank_span_singleton he₀
  have hQ_dim : Module.finrank k Q = 1 := by
    have hq := S.finrank_quotient_add_finrank
    change Module.finrank k Q + Module.finrank k S = Module.finrank k W.V at hq
    omega
  have : Nontrivial Q := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  let ρQ : Representation k G Q :=
    { toFun := fun g ↦ Submodule.mapQ S S (W.ρ g) fun x hx ↦ hS_stable g x hx
      map_one' := LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
        simp [Submodule.mapQ_apply]
      map_mul' := fun g h ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
        simp [Submodule.mapQ_apply, mul_apply_eq_comp] }
  have hpowQ : ∀ g : G, ∃ n : ℕ, ρQ g ^ p ^ n = 1 := fun g ↦ by
    obtain ⟨n, hn⟩ := hpowW g
    refine ⟨n, LinearMap.ext fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    have hpow_mk : ∀ m : ℕ, (ρQ g ^ m) (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ((W.ρ g ^ m) x) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
        rfl
    rw [hpow_mk (p ^ n), hn]
    rfl
  obtain ⟨q₀, hq₀, hfixQ₀⟩ := ρQ.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one p hpowQ
  have hfixQ : ∀ (g : G) (q : Q), ρQ g q = q := by
    intro g q
    have : Submodule.span k {q₀} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hq₀).trans hQ_dim.symm)
    have hq_mem : q ∈ Submodule.span k {q₀} := this ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq_mem
    rw [map_smul, hfixQ₀ g]
  obtain ⟨e₁, he₁⟩ := Submodule.Quotient.mk_surjective S q₀
  have hli : LinearIndependent k ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hq1 : (c 1) • q₀ = 0 := by
      have hmk := congrArg S.mkQ hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
        map_smul, map_zero] at hmk
      have he₀_mk : S.mkQ e₀ = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton e₀))
      have he₁_mk : S.mkQ e₁ = q₀ := he₁
      rwa [he₀_mk, he₁_mk, smul_zero, zero_add] at hmk
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hq1).resolve_right hq₀
    have hc0 : c 0 = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc1,
        zero_smul, add_zero, smul_eq_zero] at hc
      exact hc.resolve_right he₀
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 2) k W.V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdimV])
  have hb0 : b 0 = e₀ := by simp [b]
  have hb1 : b 1 = e₁ := by simp [b]
  let φ : G → k := fun g ↦ b.repr (W.ρ g e₁) 0
  have hact_e₁ : ∀ g : G, W.ρ g e₁ = φ g • e₀ + e₁ := fun g ↦ by
    have hdiff : W.ρ g e₁ - e₁ ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero S, Submodule.Quotient.mk_sub, sub_eq_zero]
      have := hfixQ g q₀
      rwa [← he₁] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff
    have hrepr : W.ρ g e₁ = c • e₀ + e₁ := eq_add_of_sub_eq hc.symm
    have hφ : φ g = c := by
      dsimp [φ]
      rw [hrepr, map_add, map_smul, ← hb0, ← hb1, b.repr_self, b.repr_self]
      simp
    rwa [hφ]
  have hφ_one : φ 1 = 0 := by
    simp [φ, ← hb1]
  have hφ_mul : ∀ g h : G, φ (g * h) = φ g + φ h := fun g h ↦ by
    have hmul : W.ρ (g * h) e₁ = (φ g + φ h) • e₀ + e₁ := by
      rw [W.ρ_mul, LinearMap.comp_apply, hact_e₁ h, map_add, map_smul, hfix₀ g, hact_e₁ g]
      rw [add_smul]; abel
    have hrhs : b.repr ((φ g + φ h) • e₀ + e₁) 0 = φ g + φ h := by
      rw [← hb0, ← hb1]
      simp
    dsimp [φ]
    rw [hmul, hrhs]
  let ω : G →* Multiplicative k :=
    { toFun := fun g ↦ Multiplicative.ofAdd (φ g)
      map_one' := by simp [hφ_one]
      map_mul' := fun g h ↦ by simp [hφ_mul g h] }
  have eEquiv : W.ρ.Equiv (Representation.upperUnipotentTwo ω) := by
    refine .mk b.equivFun fun g ↦ LinearMap.ext fun x ↦ ?_
    have hx : x = b.equivFun x 0 • e₀ + b.equivFun x 1 • e₁ := by
      conv_lhs => rw [← b.sum_repr x]
      rw [Fin.sum_univ_two, hb0, hb1]
      simp [b.equivFun_apply]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    conv_lhs => rw [hx, map_add, map_smul, map_smul, hfix₀ g, hact_e₁ g]
    ext i; fin_cases i
    · simp only [map_add, map_smul, ← hb0, ← hb1, b.equivFun_apply, b.repr_self,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
        upperUnipotentTwo_apply]
      simp [ω, mul_comm]
    · simp [← hb0, ← hb1, b.equivFun_apply]
  exact ⟨ω, ⟨Rep.mkIso eEquiv⟩⟩

/-- **Isomorphism criterion for `upperUnipotentTwo`**: two 2-dimensional upper unipotent
representations over a field `k` are isomorphic if and only if either both homomorphisms are
trivial or they differ by multiplication by a unit of `k`. -/
theorem upperUnipotentTwo_iso_iff {k : Type u} {G : Type v} [Field k] [Group G]
    (ω₁ ω₂ : G →* Multiplicative k) :
    Nonempty (Rep.of (Representation.upperUnipotentTwo ω₁) ≅
      Rep.of (Representation.upperUnipotentTwo ω₂)) ↔
      (ω₁ = 1 ∧ ω₂ = 1) ∨ ∃ c : kˣ, ∀ g, (ω₁ g).toAdd = (c : k) * (ω₂ g).toAdd := by
  constructor
  · rintro ⟨e⟩
    by_cases h1 : ω₁ = 1
    · left; refine ⟨h1, ?_⟩
      by_contra h2
      have hind2 : Indecomposable (Rep.of (Representation.upperUnipotentTwo ω₂)) :=
        (upperUnipotentTwo_indecomposable_iff ω₂).mpr h2
      have hind1 : Indecomposable (Rep.of (Representation.upperUnipotentTwo ω₁)) :=
        hind2.of_iso e.symm
      exact (upperUnipotentTwo_indecomposable_iff ω₁).mp hind1 h1
    · by_cases h2 : ω₂ = 1
      · exfalso
        have hind1 : Indecomposable (Rep.of (Representation.upperUnipotentTwo ω₁)) :=
          (upperUnipotentTwo_indecomposable_iff ω₁).mpr h1
        have hind2 : Indecomposable (Rep.of (Representation.upperUnipotentTwo ω₂)) :=
          hind1.of_iso e
        exact (upperUnipotentTwo_indecomposable_iff ω₂).mp hind2 h2
      · right
        obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, (ω₂ g₀).toAdd ≠ 0 := by
          by_contra! hz
          exact h2 (MonoidHom.ext fun g ↦ Multiplicative.toAdd.injective (hz g))
        have hcomm : ∀ (g : G) (v : Fin 2 → k),
            e.hom.hom (upperUnipotentTwo ω₁ g v) = upperUnipotentTwo ω₂ g (e.hom.hom v) :=
          fun g v ↦ Rep.hom_comm_apply e.hom g v
        have hfix_fst : (e.hom.hom ![1, 0]) 1 = 0 := by
          have h0 := hcomm g₀ ![1, 0]
          have hfix0 : upperUnipotentTwo ω₁ g₀ ![1, 0] = ![1, 0] := by
            ext i; fin_cases i <;> simp
          rw [hfix0, upperUnipotentTwo_apply] at h0
          have hc := congr_fun h0 0
          simp only [Matrix.cons_val_zero, left_eq_add, mul_eq_zero] at hc
          exact hc.resolve_left hg₀
        let a : k := (e.hom.hom ![1, 0]) 0
        let b : k := (e.hom.hom ![0, 1]) 0
        let d : k := (e.hom.hom ![0, 1]) 1
        have ha : a ≠ 0 := by
          intro ha0
          have he0 : e.hom.hom ![1, 0] = 0 := by
            ext i; fin_cases i
            · exact ha0
            · exact hfix_fst
          have hinj : Function.Injective e.hom.hom :=
            (Rep.mono_iff_injective e.hom).mp inferInstance
          have := hinj (he0.trans (map_zero _).symm)
          exact one_ne_zero (congr_fun this 0)
        have hd : d ≠ 0 := by
          intro hd0
          have hsurj : Function.Surjective e.hom.hom :=
            (Rep.epi_iff_surjective e.hom).mp inferInstance
          obtain ⟨v, hv⟩ := hsurj ![0, 1]
          have hv_eq : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
          have hv1 := congr_fun hv 1
          rw [hv_eq, map_add, map_smul, map_smul] at hv1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hfix_fst, d, hd0, mul_zero, add_zero] at hv1
          exact zero_ne_one hv1
        refine ⟨Units.mk0 (d * a⁻¹) (mul_ne_zero hd (inv_ne_zero ha)), fun g ↦ ?_⟩
        have h1_g := hcomm g ![0, 1]
        have he_val : upperUnipotentTwo ω₁ g ![0, 1] = (ω₁ g).toAdd • ![1, 0] + ![0, 1] := by
          ext i; fin_cases i <;> simp
        rw [he_val, map_add, map_smul, upperUnipotentTwo_apply] at h1_g
        have hc := congr_fun h1_g 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hc
        have hmul : (ω₁ g).toAdd * a = (ω₂ g).toAdd * d := by
          have : (ω₁ g).toAdd * a + b = b + (ω₂ g).toAdd * d := hc
          rw [add_comm b] at this
          exact add_right_cancel this
        calc (ω₁ g).toAdd = ((ω₁ g).toAdd * a) * a⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
          _ = ((ω₂ g).toAdd * d) * a⁻¹ := by rw [hmul]
          _ = (Units.mk0 (d * a⁻¹) _ : k) * (ω₂ g).toAdd := by simp; ring
  · rintro (⟨rfl, rfl⟩ | ⟨c, hc⟩)
    · exact ⟨Iso.refl _⟩
    · let eLin : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) :=
        { toFun := fun v ↦ ![(c : k) * v 0, v 1]
          invFun := fun v ↦ ![((c⁻¹ : kˣ) : k) * v 0, v 1]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [mul_left_comm]
          left_inv := fun v ↦ by ext i; fin_cases i <;> simp
          right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
      have eEquiv : (upperUnipotentTwo ω₂).Equiv (upperUnipotentTwo ω₁) := by
        refine .mk eLin fun g ↦ LinearMap.ext fun v ↦ ?_
        ext i; fin_cases i
        · simp [eLin, hc g, mul_add, mul_assoc]
        · simp [eLin]
      exact ⟨(Rep.mkIso eEquiv).symm⟩

end StructureTheorem

/-! ### 4. Chain Inclusions and Dual Projections on Symmetric Powers -/

section ChainMaps

variable {R : Type} {G : Type*} [CommRing R] [Group G] (ω : G →* Multiplicative R)

/-- Canonical `G`-equivariant inclusion `S^l(W) ↪ S^m(W)` (`l ≤ m`) for
`W = Rep.of (Representation.upperUnipotentTwo ω)`, sending the `i`-th canonical basis vector to
the `i`-th canonical basis vector in degree `m`. -/
noncomputable def symUpperUnipotentIncl {l m : ℕ} (hlm : l ≤ m) :
    Rep.of ((upperUnipotentTwo ω).symmetricPower l) ⟶
      Rep.of ((upperUnipotentTwo ω).symmetricPower m) :=
  Rep.ofHom
    { toLinearMap := (symFinTwoBasis R l).constr R fun i ↦
        symFinTwoBasis R m ⟨i.1, by omega⟩
      isIntertwining' := fun g ↦ (symFinTwoBasis R l).ext fun i ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, Module.Basis.constr_basis,
          upperUnipotentTwo_symmetricPower_apply_basis, map_sum, map_smul] }

/-- Evaluation of `Rep.symUpperUnipotentIncl` on `symFinTwoBasis`. -/
@[simp]
theorem symUpperUnipotentIncl_hom_apply_basis {l m : ℕ} (hlm : l ≤ m) (i : Fin (l + 1)) :
    (symUpperUnipotentIncl ω hlm).hom (symFinTwoBasis R l i) =
      symFinTwoBasis R m ⟨i.1, by omega⟩ := by
  simp [symUpperUnipotentIncl]

/-- `Rep.symUpperUnipotentIncl` is a monomorphism. -/
instance symUpperUnipotentIncl_mono {l m : ℕ} (hlm : l ≤ m) :
    Mono (symUpperUnipotentIncl ω hlm) := by
  rw [Rep.mono_iff_injective]
  intro x y hxy
  rw [← (symFinTwoBasis R l).sum_repr x, ← (symFinTwoBasis R l).sum_repr y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrepr := congrArg (fun z ↦ (symFinTwoBasis R m).repr z ⟨i.1, by omega⟩) hxy
  have eval_repr : ∀ u : Sym[R]^l(Fin 2 → R),
      (symFinTwoBasis R m).repr ((symUpperUnipotentIncl ω hlm).hom u) ⟨i.1, by omega⟩ =
        (symFinTwoBasis R l).repr u i := fun u ↦ by
    conv_lhs => rw [← (symFinTwoBasis R l).sum_repr u]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single i]
    · rw [map_smul, symUpperUnipotentIncl_hom_apply_basis, map_smul,
        Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
    · intro k _ hki
      have hne : (⟨k.1, by omega⟩ : Fin (m + 1)) ≠ ⟨i.1, by omega⟩ := fun h ↦
        hki (Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h))
      rw [map_smul, symUpperUnipotentIncl_hom_apply_basis, map_smul,
        Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [eval_repr x, eval_repr y] at hrepr
  rw [hrepr]

/-- Canonical `G`-equivariant projection `S^m(W)^* ↠ S^l(W)^*` (`l ≤ m`) dual to
`Rep.symUpperUnipotentIncl`. -/
noncomputable def dualSymUpperUnipotentProj {l m : ℕ} (hlm : l ≤ m) :
    Rep.of (((upperUnipotentTwo ω).symmetricPower m).dual) ⟶
      Rep.of (((upperUnipotentTwo ω).symmetricPower l).dual) :=
  Rep.dualMap (symUpperUnipotentIncl ω hlm)

/-- Evaluation of `Rep.dualSymUpperUnipotentProj` on `dualSymFinTwoBasis R m i` for `i ≤ l`. -/
@[simp]
theorem dualSymUpperUnipotentProj_hom_apply_basis_of_le {l m : ℕ} (hlm : l ≤ m)
    (i : Fin (m + 1)) (hi : i.1 ≤ l) :
    (dualSymUpperUnipotentProj ω hlm).hom (dualSymFinTwoBasis R m i) =
      dualSymFinTwoBasis R l ⟨i.1, by omega⟩ := by
  refine (symFinTwoBasis R l).ext fun k ↦ ?_
  rw [dualSymUpperUnipotentProj, Rep.dualMap_hom_apply, symUpperUnipotentIncl_hom_apply_basis,
    dualSymFinTwoBasis_apply_symFinTwoBasis, dualSymFinTwoBasis_apply_symFinTwoBasis]
  simp [Fin.ext_iff]

/-- Vanishing of `Rep.dualSymUpperUnipotentProj` on `dualSymFinTwoBasis R m i` for `l < i`. -/
@[simp]
theorem dualSymUpperUnipotentProj_hom_apply_basis_of_lt {l m : ℕ} (hlm : l ≤ m)
    (i : Fin (m + 1)) (hi : l < i.1) :
    (dualSymUpperUnipotentProj ω hlm).hom (dualSymFinTwoBasis R m i) = 0 := by
  refine (symFinTwoBasis R l).ext fun k ↦ ?_
  rw [dualSymUpperUnipotentProj, Rep.dualMap_hom_apply, symUpperUnipotentIncl_hom_apply_basis,
    dualSymFinTwoBasis_apply_symFinTwoBasis]
  have hk := k.2
  have hne : i ≠ ⟨k.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

/-- `Rep.dualSymUpperUnipotentProj` is an epimorphism. -/
instance dualSymUpperUnipotentProj_epi {l m : ℕ} (hlm : l ≤ m) :
    Epi (dualSymUpperUnipotentProj ω hlm) := by
  rw [Rep.epi_iff_surjective]
  intro y
  refine ⟨∑ k : Fin (l + 1),
      ((dualSymFinTwoBasis R l).repr y k) • dualSymFinTwoBasis R m ⟨k.1, by omega⟩, ?_⟩
  simp only [map_sum, map_smul]
  conv_rhs => rw [← (dualSymFinTwoBasis R l).sum_repr y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dualSymUpperUnipotentProj_hom_apply_basis_of_le ω hlm _ (Nat.lt_succ_iff.mp k.2)]

/-- Explicit basis description of `ker (Rep.dualSymUpperUnipotentProj ω hlm)` as the span of
`{dualSymFinTwoBasis R m j | l < j}`. -/
theorem ker_dualSymUpperUnipotentProj {l m : ℕ} (hlm : l ≤ m) :
    LinearMap.ker (dualSymUpperUnipotentProj ω hlm).hom.toLinearMap =
      Submodule.span R
        {x | ∃ j : Fin (m + 1), l < j.1 ∧ x = dualSymFinTwoBasis R m j} := by
  ext φ
  rw [LinearMap.mem_ker]
  constructor
  · intro hφ
    rw [← (dualSymFinTwoBasis R m).sum_repr φ]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j.1 ≤ l
    · have hcoeff : (dualSymFinTwoBasis R m).repr φ j = 0 := by
        have hzero : (dualSymUpperUnipotentProj ω hlm).hom.toLinearMap φ = 0 := hφ
        conv_lhs at hzero => rw [← (dualSymFinTwoBasis R m).sum_repr φ]
        simp only [Representation.IntertwiningMap.toLinearMap_apply, map_sum, map_smul] at hzero
        have hcomp := congrArg
          (fun ψ ↦ (dualSymFinTwoBasis R l).repr ψ ⟨j.1, by omega⟩) hzero
        simp only [map_sum, map_smul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcomp
        have heq : (∑ i : Fin (m + 1), (dualSymFinTwoBasis R m).repr φ i •
            (dualSymFinTwoBasis R l).repr
              ((dualSymUpperUnipotentProj ω hlm).hom (dualSymFinTwoBasis R m i)))
              ⟨j.1, by omega⟩ =
            (dualSymFinTwoBasis R m).repr φ j := by
          simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · rw [dualSymUpperUnipotentProj_hom_apply_basis_of_le ω hlm j hj,
              Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
          · intro i _ hij
            by_cases hi : i.1 ≤ l
            · have hne : (⟨i.1, by omega⟩ : Fin (l + 1)) ≠ ⟨j.1, by omega⟩ := fun h ↦
                hij (Fin.ext (congrArg (Fin.val : Fin (l + 1) → ℕ) h))
              rw [dualSymUpperUnipotentProj_hom_apply_basis_of_le ω hlm i hi,
                Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
            · rw [dualSymUpperUnipotentProj_hom_apply_basis_of_lt ω hlm i (by omega),
                map_zero, Finsupp.zero_apply, mul_zero]
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
        rwa [← heq]
      rw [hcoeff, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by omega, rfl⟩)
  · intro hφ
    refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb,
      add_zero]) (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hφ
    rintro x ⟨j, hj, rfl⟩
    exact dualSymUpperUnipotentProj_hom_apply_basis_of_lt ω hlm j hj

end ChainMaps

/-! ### 5. Dickson--Vandermonde Evaluation Splitting into Regular Summands -/

section DicksonSplitting

private noncomputable def bivMonom (m : ℕ) (i : Fin (m + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (m - i.1) + Finsupp.single 1 i.1

private theorem bivMonom_injective (m : ℕ) : Function.Injective (bivMonom m) := by
  intro i j hij
  have h1 := congrArg (fun α : Fin 2 →₀ ℕ ↦ α 1) hij
  simp only [bivMonom, Finsupp.add_apply, Finsupp.single_apply] at h1
  exact Fin.ext (by simpa using h1)

private noncomputable def toBivPoly (R : Type) [CommRing R] (m : ℕ) :
    Sym[R]^m (Fin 2 → R) →ₗ[R] MvPolynomial (Fin 2) R :=
  (symFinTwoBasis R m).constr R fun i ↦ MvPolynomial.monomial (bivMonom m i) 1

private theorem toBivPoly_basis (R : Type) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    toBivPoly R m (symFinTwoBasis R m i) =
      MvPolynomial.X 0 ^ (m - i.1) * MvPolynomial.X 1 ^ i.1 := by
  rw [toBivPoly, Module.Basis.constr_basis, bivMonom, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem toBivPoly_injective (R : Type) [CommRing R] (m : ℕ) :
    Function.Injective (toBivPoly R m) := by
  intro x y hxy
  rw [← (symFinTwoBasis R m).sum_repr x, ← (symFinTwoBasis R m).sum_repr y]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : ∀ u : Sym[R]^m (Fin 2 → R),
      (toBivPoly R m u).coeff (bivMonom m j) = (symFinTwoBasis R m).repr u j := fun u ↦ by
    conv_lhs => rw [← (symFinTwoBasis R m).sum_repr u]
    simp only [toBivPoly, map_sum, map_smul, Module.Basis.constr_basis, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [bivMonom_injective m |>.ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have := congrArg (fun P : MvPolynomial (Fin 2) R ↦ P.coeff (bivMonom m j)) hxy
  rw [hc x, hc y] at this
  rw [this]

private theorem toBivPoly_homog (R : Type) [CommRing R] (m : ℕ) (u : Sym[R]^m(Fin 2 → R))
    {α : Fin 2 →₀ ℕ} (hα : α ∈ (toBivPoly R m u).support) : α 0 + α 1 = m := by
  rw [← (symFinTwoBasis R m).sum_repr u, map_sum] at hα
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
  have hsupp : α ∈ (MvPolynomial.monomial (bivMonom m i) ((symFinTwoBasis R m).repr u i)).support :=
    by simpa [toBivPoly, MvPolynomial.smul_monomial] using hi
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hsupp)
  simp [bivMonom]; omega

private noncomputable def fromBivPoly (R : Type) [CommRing R] (m : ℕ)
    (P : MvPolynomial (Fin 2) R) : Sym[R]^m(Fin 2 → R) :=
  ∑ i : Fin (m + 1), P.coeff (bivMonom m i) • symFinTwoBasis R m i

private theorem toBivPoly_fromBivPoly {R : Type} [CommRing R] (m : ℕ)
    (P : MvPolynomial (Fin 2) R) (hP : ∀ α ∈ P.support, α 0 + α 1 = m) :
    toBivPoly R m (fromBivPoly R m P) = P := by
  classical
  ext α
  simp only [fromBivPoly, map_sum, map_smul, toBivPoly, Module.Basis.constr_basis,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hα : α ∈ P.support
  · have hdeg := hP α hα
    let j : Fin (m + 1) := ⟨α 1, by omega⟩
    have hj : bivMonom m j = α := by
      ext a; fin_cases a
      · simp [bivMonom, j]; omega
      · simp [bivMonom, j]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hij
      rw [ite_eq_right fun h ↦ (hij (bivMonom_injective m (h.trans hj.symm))).elim]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · rw [Finsupp.notMem_support_iff.mp hα]
    exact Finset.sum_eq_zero fun i _ ↦ by
      split_ifs with h
      · rw [h, Finsupp.notMem_support_iff.mp hα]
      · rfl

private noncomputable def bivAction {R : Type*} [CommRing R] (c : R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + c • MvPolynomial.X 0]

private theorem toBivPoly_equivariant {R : Type} {G : Type*} [CommRing R] [Group G]
    (ω : G →* Multiplicative R) (m : ℕ) (g : G) (u : Sym[R]^m(Fin 2 → R)) :
    toBivPoly R m (((upperUnipotentTwo ω).symmetricPower m g) u) =
      bivAction (ω g).toAdd (toBivPoly R m u) := by
  classical
  rw [← (symFinTwoBasis R m).sum_repr u]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [upperUnipotentTwo_symmetricPower_apply_basis, map_sum, toBivPoly_basis, map_mul, map_pow,
    map_pow]
  simp only [bivAction, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_smul, toBivPoly_basis]
  rw [add_comm (MvPolynomial.X 1) _, add_pow, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j ↦ ((Nat.choose i.1 j : R) * (ω g).toAdd ^ j) •
      (MvPolynomial.X 0 ^ (m - (i.1 - j)) * MvPolynomial.X 1 ^ (i.1 - j)))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hmi : m - i.1 + j = m - (i.1 - j) := by have := i.2; omega
  rw [smul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hpow : MvPolynomial.X 0 ^ (m - i.1) * MvPolynomial.X 0 ^ j =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ (m - (i.1 - j)) := by
    rw [← pow_add, hmi]
  have hcast : (Nat.choose i.1 j : MvPolynomial (Fin 2) R) =
      MvPolynomial.C (Nat.choose i.1 j : R) := by simp
  calc (MvPolynomial.C (σ := Fin 2) ((Nat.choose i.1 j : R) * (ω g).toAdd ^ j) :
          MvPolynomial (Fin 2) R) *
        (MvPolynomial.X 0 ^ (m - (i.1 - j)) * MvPolynomial.X 1 ^ (i.1 - j))
      = (MvPolynomial.C (σ := Fin 2) (Nat.choose i.1 j : R) *
          MvPolynomial.C (σ := Fin 2) ((ω g).toAdd ^ j)) *
          ((MvPolynomial.X 0 ^ (m - i.1) * MvPolynomial.X 0 ^ j) *
            MvPolynomial.X 1 ^ (i.1 - j)) := by rw [map_mul, hpow]
    _ = MvPolynomial.X 0 ^ (m - i.1) *
          ((MvPolynomial.C (σ := Fin 2) ((ω g).toAdd ^ j) * MvPolynomial.X 0 ^ j) *
            MvPolynomial.X 1 ^ (i.1 - j) * (Nat.choose i.1 j : MvPolynomial (Fin 2) R)) := by
        rw [hcast]; ring

private noncomputable def dicksonNormPoly {k G : Type*} [CommRing k] [Group G] [Fintype G]
    (ω : G →* Multiplicative k) : MvPolynomial (Fin 2) k :=
  ∏ g : G, (MvPolynomial.X 1 + (ω g).toAdd • MvPolynomial.X 0)

private theorem dicksonNormPoly_homog {k G : Type*} [CommRing k] [Group G] [Fintype G]
    (ω : G →* Multiplicative k) :
    ∀ α ∈ (dicksonNormPoly ω).support, α 0 + α 1 = Nat.card G := by
  classical
  rw [dicksonNormPoly, Nat.card_eq_fintype_card]
  have hprod : ∀ s : Finset G, ∀ α ∈ (∏ g ∈ s,
      (MvPolynomial.X 1 + (ω g).toAdd • MvPolynomial.X 0 : MvPolynomial (Fin 2) k)).support,
      α 0 + α 1 = s.card := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro α hα
      simp only [Finset.prod_empty, Finset.card_empty] at hα ⊢
      have h1 : (1 : MvPolynomial (Fin 2) k) = MvPolynomial.C 1 := by simp
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
      simp
    | insert g s hgs ih =>
      intro α hα
      rw [Finset.prod_insert hgs] at hα
      obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα)
      have h1 : α₁ 0 + α₁ 1 = 1 := by
        rcases Finset.mem_union.mp (Finsupp.support_add hα₁) with h | h
        · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
          simp
        · have hs := Finsupp.support_smul h
          obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
          simp
      have h2 := ih α₂ hα₂
      rw [Finset.card_insert_of_notMem hgs]
      simp only [Finsupp.add_apply]; omega
  exact hprod Finset.univ

private theorem dicksonNormPoly_ne_zero {k G : Type*} [Field k] [Group G] [Fintype G]
    (ω : G →* Multiplicative k) : dicksonNormPoly ω ≠ 0 := by
  classical
  rw [dicksonNormPoly, Finset.prod_ne_zero_iff]
  intro g _ h0
  have hc := congrArg (fun P : MvPolynomial (Fin 2) k ↦ P.coeff (Finsupp.single 1 1)) h0
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_X, smul_eq_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hneq : ¬ (Finsupp.single (0 : Fin 2) 1 = Finsupp.single (1 : Fin 2) 1) := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp at this
  simp [hneq] at hc

private theorem dicksonNormPoly_invariant {k G : Type*} [CommRing k] [Group G] [Fintype G]
    (ω : G →* Multiplicative k) (h : G) :
    bivAction (ω h).toAdd (dicksonNormPoly ω) = dicksonNormPoly ω := by
  dsimp [dicksonNormPoly]
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
  simp only [bivAction, map_add, map_smul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Equiv.coe_mulLeft]
  rw [add_assoc, ← add_smul, ← toAdd_mul, ← map_mul]

private theorem dicksonNormPoly_eval_eq_zero {k G : Type*} [CommRing k] [Group G] [Fintype G]
    (ω : G →* Multiplicative k) (h : G) :
    MvPolynomial.eval ![1, -(ω h).toAdd] (dicksonNormPoly ω) = 0 := by
  dsimp [dicksonNormPoly]
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ h) (by simp)

/-- Evaluation morphism `S^d(W) ⟶ k[G]` sending `symFinTwoBasis k d i` to
`∑ g : G, (-(ω g).toAdd) ^ i.1 • single g 1`. -/
noncomputable def symUpperUnipotentEval {k G : Type} [CommRing k] [Group G] [Finite G]
    (ω : G →* Multiplicative k) (d : ℕ) :
    Rep.of ((upperUnipotentTwo ω).symmetricPower d) ⟶ Rep.leftRegular k G :=
  let _inst : Fintype G := Fintype.ofFinite G
  Rep.ofHom
    { toLinearMap := (symFinTwoBasis k d).constr k fun i ↦
        ∑ g : G, (-(ω g).toAdd) ^ i.1 • MonoidAlgebra.single g (1 : k)
      isIntertwining' := fun h ↦ (symFinTwoBasis k d).ext fun i ↦ by
        classical
        simp only [LinearMap.coe_comp, Function.comp_apply, Module.Basis.constr_basis,
          upperUnipotentTwo_symmetricPower_apply_basis, map_sum, map_smul, Finset.smul_sum,
          smul_smul, Representation.ofMulAction_single, smul_eq_mul]
        rw [Finset.sum_comm]
        have hrhs : (∑ x : G, (-(ω x).toAdd) ^ i.1 • MonoidAlgebra.single (h * x) (1 : k)) =
            ∑ g : G, (-(ω (h⁻¹ * g)).toAdd) ^ i.1 • MonoidAlgebra.single g (1 : k) :=
          Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun x ↦ by simp
        rw [hrhs]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have harg : -(ω (h⁻¹ * g)).toAdd = (ω h).toAdd + -(ω g).toAdd := by
          rw [map_mul, toAdd_mul, map_inv, toAdd_inv]; ring
        rw [harg, add_pow, Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun j ↦
          ((Nat.choose i.1 j : k) * (ω h).toAdd ^ j * (-(ω g).toAdd) ^ (i.1 - j)) •
            MonoidAlgebra.single g (1 : k))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; ring }

/-- Evaluation of `Rep.symUpperUnipotentEval` on `symFinTwoBasis`. -/
@[simp]
theorem symUpperUnipotentEval_hom_apply_basis {k G : Type} [CommRing k] [Group G] [Fintype G]
    (ω : G →* Multiplicative k) (d : ℕ) (i : Fin (d + 1)) :
    (symUpperUnipotentEval ω d).hom (symFinTwoBasis k d i) =
      ∑ g : G, (-(ω g).toAdd) ^ i.1 • MonoidAlgebra.single g (1 : k) := by
  dsimp [symUpperUnipotentEval]
  rw [Module.Basis.constr_basis, Subsingleton.elim (Fintype.ofFinite G) ‹Fintype G›]

private theorem symUpperUnipotentEval_coeff_eq_eval {k G : Type} [CommRing k]
    [Group G] [Finite G] (ω : G →* Multiplicative k) (d : ℕ) (u : Sym[k]^d(Fin 2 → k)) (g : G) :
    ((symUpperUnipotentEval ω d).hom u).coeff g =
      MvPolynomial.eval ![1, -(ω g).toAdd] (toBivPoly k d u) := by
  classical
  cases nonempty_fintype G
  have hLHS : ((symUpperUnipotentEval ω d).hom u).coeff g =
      ∑ i : Fin (d + 1), ((symFinTwoBasis k d).repr u i) * (-(ω g).toAdd) ^ i.1 := by
    conv_lhs => rw [← (symFinTwoBasis k d).sum_repr u]
    rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, symUpperUnipotentEval_hom_apply_basis, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single g]
    · simp
    · intro x _ hxg; simp [hxg.symm]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  have hRHS : MvPolynomial.eval ![1, -(ω g).toAdd] (toBivPoly k d u) =
      ∑ i : Fin (d + 1), ((symFinTwoBasis k d).repr u i) * (-(ω g).toAdd) ^ i.1 := by
    conv_lhs => rw [← (symFinTwoBasis k d).sum_repr u]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, toBivPoly_basis, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp
  exact hLHS.trans hRHS.symm

private theorem symUpperUnipotentEval_pred_bijective {k G : Type} [Field k] [Group G] [Finite G]
    (ω : G →* Multiplicative k) (hω : Function.Injective ω) :
    Function.Bijective (symUpperUnipotentEval ω (Nat.card G - 1)).hom.toLinearMap := by
  classical
  cases nonempty_fintype G
  let q := Fintype.card G
  have hq : Nat.card G = q := Nat.card_eq_fintype_card
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hq_pos
  let eG : G ≃ Fin q := Fintype.equivFin G
  let b₁ : Module.Basis (Fin q) k (Sym[k]^(q - 1)(Fin 2 → k)) :=
    (symFinTwoBasis k (q - 1)).reindex (finCongr hq_eq)
  let b₂ : Module.Basis (Fin q) k (MonoidAlgebra k G) :=
    (MonoidAlgebra.basis G k).reindex eG
  let f : Sym[k]^(q - 1)(Fin 2 → k) →ₗ[k] MonoidAlgebra k G :=
    (symUpperUnipotentEval ω (q - 1)).hom.toLinearMap
  let A : Matrix (Fin q) (Fin q) k := LinearMap.toMatrix b₁ b₂ f
  have hA_eq : A = (Matrix.vandermonde fun r : Fin q ↦ -(ω (eG.symm r)).toAdd) := by
    ext r c
    dsimp [A, b₁, b₂, f]
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
    change (((symUpperUnipotentEval ω (q - 1)).hom (symFinTwoBasis k (q - 1)
      ⟨c.1, by omega⟩)).coeff (eG.symm r)) = _
    rw [symUpperUnipotentEval_hom_apply_basis, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (eG.symm r)]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  have hv_inj : Function.Injective fun r : Fin q ↦ -(ω (eG.symm r)).toAdd :=
    neg_injective.comp (Multiplicative.toAdd.injective.comp (hω.comp eG.symm.injective))
  have hdet : A.det ≠ 0 := by
    rw [hA_eq, Matrix.det_vandermonde_ne_zero_iff]
    exact hv_inj
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet)
  obtain ⟨u, hu⟩ := hunit
  let gInv : MonoidAlgebra k G →ₗ[k] Sym[k]^(q - 1)(Fin 2 → k) :=
    Matrix.toLin b₂ b₁ (u⁻¹ : (Matrix (Fin q) (Fin q) k)ˣ)
  have h1 : f.comp gInv = LinearMap.id := by
    apply (LinearMap.toMatrix b₂ b₂).injective
    rw [LinearMap.toMatrix_comp b₂ b₁ b₂ f gInv, LinearMap.toMatrix_id,
      LinearMap.toMatrix_toLin, show LinearMap.toMatrix b₁ b₂ f = A from rfl, ← hu]
    exact u.mul_inv
  have h2 : gInv.comp f = LinearMap.id := by
    apply (LinearMap.toMatrix b₁ b₁).injective
    rw [LinearMap.toMatrix_comp b₁ b₂ b₁ gInv f, LinearMap.toMatrix_id,
      LinearMap.toMatrix_toLin, show LinearMap.toMatrix b₁ b₂ f = A from rfl, ← hu]
    exact u.inv_mul
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hx := LinearMap.congr_fun h2 x
    have hy := LinearMap.congr_fun h2 y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  have hsurj : Function.Surjective f := fun y ↦ ⟨gInv y, by
    simpa [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun h1 y⟩
  rw [hq]
  exact ⟨hinj, hsurj⟩

/-- **Vandermonde degree-`|G| - 1` regular isomorphism**: for a finite group `G` and an injective
homomorphism `ω : G →* Multiplicative k` into a field `k`, `S^{|G| - 1}(W) ≅ k[G]`. -/
theorem upperUnipotentTwo_sym_pred_card_iso_leftRegular {k G : Type} [Field k] [Group G]
    [Finite G] (ω : G →* Multiplicative k) (hω : Function.Injective ω) :
    Nonempty (Rep.of ((upperUnipotentTwo ω).symmetricPower (Nat.card G - 1)) ≅
      Rep.leftRegular k G) := by
  cases nonempty_fintype G
  exact ⟨Rep.mkIso (.mk
    (LinearEquiv.ofBijective (symUpperUnipotentEval ω (Nat.card G - 1)).hom.toLinearMap
      (symUpperUnipotentEval_pred_bijective ω hω))
    (symUpperUnipotentEval ω (Nat.card G - 1)).hom.isIntertwining')⟩

/-- **Dual Vandermonde degree-`|G| - 1` regular isomorphism**: `(S^{|G| - 1}(W))^* ≅ k[G]`. -/
theorem upperUnipotentTwo_dualSym_pred_card_iso_leftRegular {k G : Type} [Field k] [Group G]
    [Finite G] (ω : G →* Multiplicative k) (hω : Function.Injective ω) :
    Nonempty (Rep.of (((upperUnipotentTwo ω).symmetricPower (Nat.card G - 1)).dual) ≅
      Rep.leftRegular k G) := by
  obtain ⟨iso⟩ := upperUnipotentTwo_sym_pred_card_iso_leftRegular ω hω
  exact ⟨Rep.mkIso ((Representation.Equiv.dual (Representation.equivOfIso iso)).trans
    Representation.dualLeftRegularEquiv)⟩

private noncomputable def symMulDicksonIncl {k : Type} {G : Type*} [Field k] [Group G] [Fintype G]
    (ω : G →* Multiplicative k) (d : ℕ) :
    Rep.of ((upperUnipotentTwo ω).symmetricPower d) ⟶
      Rep.of ((upperUnipotentTwo ω).symmetricPower (d + Nat.card G)) :=
  let toLin : Sym[k]^d(Fin 2 → k) →ₗ[k] Sym[k]^(d + Nat.card G)(Fin 2 → k) :=
    { toFun := fun u ↦ fromBivPoly k (d + Nat.card G) (dicksonNormPoly ω * toBivPoly k d u)
      map_add' := fun u v ↦ by
        simp [map_add, mul_add, fromBivPoly, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp [map_smul, fromBivPoly, smul_smul, Finset.smul_sum] }
  have hhomog : ∀ u, ∀ α ∈ (dicksonNormPoly ω * toBivPoly k d u).support,
      α 0 + α 1 = d + Nat.card G := fun u α hα ↦ by
    obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα)
    have h1 := dicksonNormPoly_homog ω α₁ hα₁
    have h2 := toBivPoly_homog k d u hα₂
    simp only [Finsupp.add_apply]; omega
  Rep.ofHom
    { toLinearMap := toLin
      isIntertwining' := fun g ↦ LinearMap.ext fun u ↦ (toBivPoly_injective k _).eq_iff.mp <| by
        change toBivPoly k (d + Nat.card G) (toLin (((upperUnipotentTwo ω).symmetricPower d g) u)) =
          toBivPoly k (d + Nat.card G)
            (((upperUnipotentTwo ω).symmetricPower (d + Nat.card G) g) (toLin u))
        rw [toBivPoly_equivariant]
        change toBivPoly k (d + Nat.card G) (fromBivPoly k (d + Nat.card G) _) =
          bivAction (ω g).toAdd (toBivPoly k (d + Nat.card G) (fromBivPoly k (d + Nat.card G) _))
        rw [toBivPoly_fromBivPoly _ _ (hhomog _), toBivPoly_fromBivPoly _ _ (hhomog _),
          toBivPoly_equivariant, map_mul, dicksonNormPoly_invariant] }

private theorem symMulDicksonIncl_toBivPoly {k : Type} {G : Type*} [Field k] [Group G] [Fintype G]
    (ω : G →* Multiplicative k) (d : ℕ) (u : Sym[k]^d(Fin 2 → k)) :
    toBivPoly k (d + Nat.card G) ((symMulDicksonIncl ω d).hom u) =
      dicksonNormPoly ω * toBivPoly k d u := by
  refine toBivPoly_fromBivPoly (d + Nat.card G) _ fun α hα ↦ ?_
  obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα)
  have h1 := dicksonNormPoly_homog ω α₁ hα₁
  have h2 := toBivPoly_homog k d u hα₂
  simp only [Finsupp.add_apply]; omega

/-- **Dickson regular-summand splitting**: for a finite group `G` and an injective homomorphism
`ω : G →* Multiplicative k` into a field `k`, `S^{d + |G|}(W) ≅ S^d(W) ⊞ k[G]`. -/
theorem upperUnipotentTwo_sym_add_card_iso {k G : Type} [Field k] [Group G] [Finite G]
    (ω : G →* Multiplicative k) (hω : Function.Injective ω) (d : ℕ) :
    Nonempty (Rep.of ((upperUnipotentTwo ω).symmetricPower (d + Nat.card G)) ≅
      Rep.of ((upperUnipotentTwo ω).symmetricPower d) ⊞ Rep.leftRegular k G) := by
  classical
  cases nonempty_fintype G
  let ι := symMulDicksonIncl ω d
  let π := symUpperUnipotentEval ω (d + Nat.card G)
  have hcomp : ι ≫ π = 0 := by
    ext1
    apply Representation.IntertwiningMap.ext
    refine LinearMap.ext_on (SymmetricPower.span_tprod_eq_top k (Fin d) (Fin 2 → k)) ?_
    rintro _ ⟨v, rfl⟩
    apply MonoidAlgebra.ext
    ext g
    change ((symUpperUnipotentEval ω (d + Nat.card G)).hom
        ((symMulDicksonIncl ω d).hom (⨂ₛ[k] i, v i))).coeff g = 0
    rw [symUpperUnipotentEval_coeff_eq_eval, symMulDicksonIncl_toBivPoly, map_mul,
      dicksonNormPoly_eval_eq_zero, zero_mul]
  have hmono : Mono ι := by
    rw [Rep.mono_iff_injective]
    intro u v huv
    have hmul : dicksonNormPoly ω * toBivPoly k d u = dicksonNormPoly ω * toBivPoly k d v := by
      rw [← symMulDicksonIncl_toBivPoly, ← symMulDicksonIncl_toBivPoly, huv]
    exact toBivPoly_injective k d (mul_left_cancel₀ (dicksonNormPoly_ne_zero ω) hmul)
  have hepi : Epi π := by
    rw [Rep.epi_iff_surjective]
    intro y
    have hq_pos : 0 < Nat.card G := Nat.card_pos
    have hincl_comp :
        symUpperUnipotentIncl ω (by omega : Nat.card G - 1 ≤ d + Nat.card G) ≫ π =
        symUpperUnipotentEval ω (Nat.card G - 1) := by
      ext1
      apply Representation.IntertwiningMap.ext
      refine (symFinTwoBasis k (Nat.card G - 1)).ext fun i ↦ ?_
      dsimp [π]
      change (symUpperUnipotentEval ω (d + Nat.card G)).hom
          ((symUpperUnipotentIncl ω _).hom (symFinTwoBasis k (Nat.card G - 1) i)) =
        (symUpperUnipotentEval ω (Nat.card G - 1)).hom (symFinTwoBasis k (Nat.card G - 1) i)
      rw [symUpperUnipotentIncl_hom_apply_basis, symUpperUnipotentEval_hom_apply_basis,
        symUpperUnipotentEval_hom_apply_basis]
    obtain ⟨w, hw⟩ := (symUpperUnipotentEval_pred_bijective ω hω).2 y
    refine ⟨(symUpperUnipotentIncl ω (by omega : Nat.card G - 1 ≤ d + Nat.card G)).hom w, ?_⟩
    exact (congrArg (fun f ↦ Rep.Hom.hom f w) hincl_comp).trans hw
  have hle : LinearMap.range ι.hom.toLinearMap ≤ LinearMap.ker π.hom.toLinearMap := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    exact congrArg (fun f ↦ Rep.Hom.hom f u) hcomp
  have hfin_range : Module.finrank k (LinearMap.range ι.hom.toLinearMap) = d + 1 := by
    rw [LinearMap.finrank_range_of_inj ((Rep.mono_iff_injective ι).mp hmono)]
    change Module.finrank k (Sym[k]^d(Fin 2 → k)) = d + 1
    rw [Module.finrank_eq_card_basis (symFinTwoBasis k d), Fintype.card_fin]
  have hfin_ker : Module.finrank k (LinearMap.ker π.hom.toLinearMap) = d + 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker π.hom.toLinearMap
    have hrange : LinearMap.range π.hom.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr ((Rep.epi_iff_surjective π).mp hepi)
    rw [hrange, finrank_top] at hrk
    change Module.finrank k (MonoidAlgebra k G) +
        Module.finrank k (LinearMap.ker π.hom.toLinearMap) =
      Module.finrank k (Sym[k]^(d + Nat.card G)(Fin 2 → k)) at hrk
    rw [Module.finrank_eq_card_basis (symFinTwoBasis k (d + Nat.card G)),
      Module.finrank_eq_card_basis (MonoidAlgebra.basis G k), Fintype.card_fin,
      ← Nat.card_eq_fintype_card] at hrk
    omega
  have hfin_dom : Module.Finite k (Sym[k]^(d + Nat.card G)(Fin 2 → k)) :=
    Module.Finite.of_basis (symFinTwoBasis k (d + Nat.card G))
  have hexact : LinearMap.range ι.hom.toLinearMap = LinearMap.ker π.hom.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hle (hfin_range.trans hfin_ker.symm)
  let S : ShortComplex (Rep.{0} k G) := ShortComplex.mk ι π hcomp
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact S).mpr
      (LinearMap.exact_iff.mpr hexact.symm)) hmono hepi
  exact ⟨hS.splittingOfProjective.isoBinaryBiproduct⟩

private noncomputable def dualBiprodIso {R : Type u} {G : Type v} [CommRing R] [Group G]
    (X Y : Rep.{w} R G) : (X ⊞ Y).dual ≅ X.dual ⊞ Y.dual where
  hom := biprod.lift (Rep.dualMap biprod.inl) (Rep.dualMap biprod.inr)
  inv := biprod.desc (Rep.dualMap biprod.fst) (Rep.dualMap biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← Rep.dualMap_comp, ← Rep.dualMap_comp]
    have h : (biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl +
        (biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr = 𝟙 (X ⊞ Y) := biprod.total
    have hadd : Rep.dualMap ((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl) +
        Rep.dualMap ((biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr) =
        Rep.dualMap ((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl +
          (biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr) := by
      ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro φ
      apply LinearMap.ext; intro x
      change ((Rep.dualMap ((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl) +
          Rep.dualMap ((biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr)).hom φ) x =
        ((Rep.dualMap ((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl +
          (biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr)).hom φ) x
      rw [Rep.add_hom, Rep.dualMap_hom_apply]
      change ((Rep.dualMap ((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl)).hom φ) x +
          ((Rep.dualMap ((biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr)).hom φ) x =
        φ (((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl).hom x +
          ((biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr).hom x)
      rw [Rep.dualMap_hom_apply, Rep.dualMap_hom_apply, map_add]
    rw [hadd, h, Rep.dualMap_id]
  inv_hom_id := by
    have hzeroXY : Rep.dualMap (0 : X ⟶ Y) = 0 := by
      ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro φ
      apply LinearMap.ext; intro x
      change (Rep.dualMap (0 : X ⟶ Y)).hom φ x = (0 : Y.dual ⟶ X.dual).hom φ x
      rw [Rep.dualMap_hom_apply, Rep.zero_hom, Rep.zero_hom]
      simp
    have hzeroYX : Rep.dualMap (0 : Y ⟶ X) = 0 := by
      ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro φ
      apply LinearMap.ext; intro x
      change (Rep.dualMap (0 : Y ⟶ X)).hom φ x = (0 : X.dual ⟶ Y.dual).hom φ x
      rw [Rep.dualMap_hom_apply, Rep.zero_hom, Rep.zero_hom]
      simp
    apply biprod.hom_ext <;> apply biprod.hom_ext'
    · rw [Category.assoc, biprod.lift_fst, ← Category.assoc, biprod.inl_desc,
        ← Rep.dualMap_comp, biprod.inl_fst, Rep.dualMap_id, Category.id_comp, biprod.inl_fst]
    · rw [Category.assoc, biprod.lift_fst, ← Category.assoc, biprod.inr_desc,
        ← Rep.dualMap_comp, biprod.inl_snd, hzeroXY, Category.id_comp, biprod.inr_fst]
    · rw [Category.assoc, biprod.lift_snd, ← Category.assoc, biprod.inl_desc,
        ← Rep.dualMap_comp, biprod.inr_fst, hzeroYX, Category.id_comp, biprod.inl_snd]
    · rw [Category.assoc, biprod.lift_snd, ← Category.assoc, biprod.inr_desc,
        ← Rep.dualMap_comp, biprod.inr_snd, Rep.dualMap_id, Category.id_comp, biprod.inr_snd]

/-- **Dual Dickson regular-summand splitting**: for a finite group `G` and an injective homomorphism
`ω : G →* Multiplicative k` into a field `k`, `(S^{d + |G|}(W))^* ≅ (S^d(W))^* ⊞ k[G]`. -/
theorem upperUnipotentTwo_dualSym_add_card_iso {k G : Type} [Field k] [Group G] [Finite G]
    (ω : G →* Multiplicative k) (hω : Function.Injective ω) (d : ℕ) :
    Nonempty (Rep.of (((upperUnipotentTwo ω).symmetricPower (d + Nat.card G)).dual) ≅
      Rep.of (((upperUnipotentTwo ω).symmetricPower d).dual) ⊞ Rep.leftRegular k G) := by
  obtain ⟨iso⟩ := upperUnipotentTwo_sym_add_card_iso ω hω d
  let dIso : Rep.of (((upperUnipotentTwo ω).symmetricPower (d + Nat.card G)).dual) ≅
      (Rep.of ((upperUnipotentTwo ω).symmetricPower (d + Nat.card G))).dual := Iso.refl _
  let e1 : (Rep.of ((upperUnipotentTwo ω).symmetricPower (d + Nat.card G))).dual ≅
      (Rep.of ((upperUnipotentTwo ω).symmetricPower d) ⊞ Rep.leftRegular k G).dual :=
    Rep.mkIso (Representation.Equiv.dual (Representation.equivOfIso iso))
  let e2 := dualBiprodIso (Rep.of ((upperUnipotentTwo ω).symmetricPower d)) (Rep.leftRegular k G)
  let eReg : (Rep.leftRegular k G).dual ≅ Rep.leftRegular k G :=
    Rep.mkIso Representation.dualLeftRegularEquiv
  exact ⟨dIso ≪≫ e1 ≪≫ e2 ≪≫ biprod.mapIso (Iso.refl _) eReg⟩

private noncomputable def piFinSuccIso {k : Type u} {G : Type v} [CommRing k] [Group G]
    (M : Rep.{0, u, v} k G) (m : ℕ) :
    Rep.pi (fun _ : Fin m ↦ M) ⊞ M ≅ Rep.pi (fun _ : Fin (m + 1) ↦ M) :=
  let e : ((Fin m → M.V) × M.V) ≃ₗ[k] (Fin (m + 1) → M.V) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun f ↦ (Fin.init f, f (Fin.last m))
      map_add' := fun p q ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' := fun r p ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      left_inv := fun ⟨f, x⟩ ↦ by ext <;> simp
      right_inv := fun f ↦ by simp }
  let isoProd : Rep.pi (fun _ : Fin m ↦ M) ⊞ M ≅
      Rep.of ((Rep.pi (fun _ : Fin m ↦ M)).ρ.prod M.ρ) :=
    (prodIsoBiprod (Rep.pi (fun _ : Fin m ↦ M)) M).symm
  let equivPi : ((Rep.pi (fun _ : Fin m ↦ M)).ρ.prod M.ρ).Equiv
      (Rep.pi (fun _ : Fin (m + 1) ↦ M)).ρ := by
    refine .mk e fun g ↦ LinearMap.ext fun p ↦ ?_
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp [e]
  isoProd ≪≫ Rep.mkIso equivPi

/-- **Remainder-reduction decomposition**: for a finite group `G` and an injective homomorphism
`ω : G →* Multiplicative k` into a field `k`,
`(S^d(W))^* ≅ (S^{d % |G|}(W))^* ⊞ k[G]^{⌊d / |G|⌋}`. -/
theorem upperUnipotentTwo_dualSym_mod_card_iso {k G : Type} [Field k] [Group G] [Finite G]
    (ω : G →* Multiplicative k) (hω : Function.Injective ω) (d : ℕ) :
    Nonempty (Rep.of (((upperUnipotentTwo ω).symmetricPower d).dual) ≅
      Rep.of (((upperUnipotentTwo ω).symmetricPower (d % Nat.card G)).dual) ⊞
        Rep.pi (fun _ : Fin (d / Nat.card G) ↦ Rep.leftRegular k G)) := by
  have hstep : ∀ (r m : ℕ),
      Nonempty (Rep.of (((upperUnipotentTwo ω).symmetricPower (r + m * Nat.card G)).dual) ≅
        Rep.of (((upperUnipotentTwo ω).symmetricPower r).dual) ⊞
          Rep.pi (fun _ : Fin m ↦ Rep.leftRegular k G)) := by
    intro r m
    induction m with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      let Z := Rep.pi (fun _ : Fin 0 ↦ Rep.leftRegular k G)
      have hZ : IsZero Z := (Rep.isZero_iff Z).mpr inferInstance
      exact ⟨{
        hom := biprod.inl
        inv := biprod.fst
        hom_inv_id := biprod.inl_fst
        inv_hom_id := by
          apply biprod.hom_ext
          · rw [Category.assoc, biprod.inl_fst, Category.id_comp, Category.comp_id]
          · exact hZ.eq_of_tgt _ _ }⟩
    | succ m ih =>
      obtain ⟨ih_iso⟩ := ih
      obtain ⟨add_iso⟩ := upperUnipotentTwo_dualSym_add_card_iso ω hω (r + m * Nat.card G)
      have heq : r + (m + 1) * Nat.card G = r + m * Nat.card G + Nat.card G := by ring
      rw [heq]
      exact ⟨add_iso ≪≫
        biprod.mapIso ih_iso (Iso.refl _) ≪≫
        biprod.associator _ _ _ ≪≫
        biprod.mapIso (Iso.refl _) (piFinSuccIso (Rep.leftRegular k G) m)⟩
  obtain ⟨iso⟩ := hstep (d % Nat.card G) (d / Nat.card G)
  rw [Nat.mod_add_div' d (Nat.card G)] at iso
  exact ⟨iso⟩

end DicksonSplitting

end Rep
