/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import PaperLib.Algebra.MonoidAlgebra.ClassTrace
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.MonoidAlgebra.Torsion

import Mathlib.GroupTheory.SpecificGroups.Alternating

-- Proof-only: expose `TauCeti.groupAlgebraSubgroupAverage` for `groupAlgebraSubgroupAverage_def`.
import all TauCeti.Algebra.MonoidAlgebra.Torsion

/-!
# Normalized Subgroup Averages, Involution Positivity, and Regular Actions

Extends `TauCeti.groupAlgebraSubgroupAverage` (`TauCeti.Algebra.MonoidAlgebra.Torsion`) and the
scoped `⋆`-algebra structure `GroupStarAlgebra`
(`PaperLib.Algebra.Category.StarAlgCat.Adjunction`) with the algebraic, combinatorial,
`⋆`-positivity, and regular-action calculus of finite subgroup averages in group algebras `k[G]`
under standard Lean axioms:

1. **Algebraic API** (`def:ma-subgroup-average`, `prop:ma-subgroup-average-api`): definitional
   expansion, basis sum, `Fintype` independence, coefficient formulas, extreme cases (`⊥`, `⊤`),
   right `H`-invariance, conjugation bridging `ConjAct.toConjAct g • H` and
   `H.map (MulAut.conj g).toMonoidHom`, centrality for normal subgroups, and subgroup absorption.
2. **Fiber double-counting & products** (`thm:ma-subgroup-average-mul`): unconditional bijection
   `PaperLib.Subgroup.mulEquivProdInf` yielding `|H₁ * H₂| * |H₁ ⊓ H₂| = |H₁| * |H₂|`, product
   coefficients for trivial character sums and normalized averages, finite-set sum form, and
   `e_{H₁} * e_{H₂} = e_⊤` when `H₁ * H₂ = Set.univ`.
3. **Involution positivity & centered conjugation sums** (`thm:ma-star-positivity-conj-avg`):
   `(f * star f).coeff 1` and `(star f * f).coeff 1` over `ℂ`, faithful `C*`-positivity
   (`f * star f = 0 ↔ f = 0`, `star f * f = 0 ↔ f = 0`), self-adjointness of `e_H` over star-fields,
   and `PaperLib.MonoidAlgebra.conjAvgCentered k H` with centrality, class-sum expansion,
   self-adjointness, `e_⊤`-annihilation, identity coefficient `|G| / |H| - 1`, and mutual
   orthogonality.
4. **Regular left action on `G → R`** (`prop:ma-left-action-fun`):
   `PaperLib.MonoidAlgebra.leftActFun`, `leftActLinearMap`, and
   `leftActAlgHom : R[G] →ₐ[R] Module.End R (G → R)` (avoiding global `Module` diamonds),
   characterizing fixed points of `e_H` and the kernel of `e_⊤`.

## Main declarations

* `PaperLib.Subgroup.fintypeTop` (scoped in `PaperLib.SubgroupAverage`),
  `PaperLib.Subgroup.conjAct_smul_eq_map_conj`, `PaperLib.Subgroup.mulEquivProdInf`,
  `PaperLib.Subgroup.card_mul_mul_card_inf`.
* `PaperLib.MonoidAlgebra.groupAlgebraSubgroupAverage_def`,
  `PaperLib.MonoidAlgebra.coeff_groupAlgebraSubgroupAverage`,
  `PaperLib.MonoidAlgebra.groupAlgebraSubgroupAverage_mul_single`,
  `PaperLib.MonoidAlgebra.single_mul_groupAlgebraSubgroupAverage_mul_single_inv`,
  `PaperLib.MonoidAlgebra.groupAlgebraSubgroupAverage_mul_of_le`,
  `PaperLib.MonoidAlgebra.groupAlgebraSubgroupAverage_mul_of_ge`,
  `PaperLib.MonoidAlgebra.coeff_groupAlgebraSubgroupAverage_mul`,
  `PaperLib.MonoidAlgebra.groupAlgebraSubgroupAverage_mul_eq_sum`,
  `PaperLib.MonoidAlgebra.groupAlgebraSubgroupAverage_mul_eq_top`,
  `PaperLib.MonoidAlgebra.star_groupAlgebraSubgroupAverage`.
* `PaperLib.MonoidAlgebra.coeff_mul_star_one`, `PaperLib.MonoidAlgebra.coeff_star_mul_one`,
  `PaperLib.MonoidAlgebra.mul_star_eq_zero_iff`, `PaperLib.MonoidAlgebra.star_mul_eq_zero_iff`,
  `PaperLib.MonoidAlgebra.conjAvgCentered`, `PaperLib.MonoidAlgebra.conjAvgCentered_mem_center`,
  `PaperLib.MonoidAlgebra.conjAvgCentered_eq_sum_fcClassSum`,
  `PaperLib.MonoidAlgebra.star_conjAvgCentered`,
  `PaperLib.MonoidAlgebra.coeff_conjAvgCentered_one`,
  `PaperLib.MonoidAlgebra.conjAvgCentered_ne_zero_of_lt_top`,
  `PaperLib.MonoidAlgebra.conjAvgCentered_mul_conjAvgCentered_eq_zero`.
* `PaperLib.MonoidAlgebra.leftActFun`, `PaperLib.MonoidAlgebra.leftActLinearMap`,
  `PaperLib.MonoidAlgebra.leftActAlgHom`,
  `PaperLib.MonoidAlgebra.leftActFun_groupAlgebraSubgroupAverage_eq_self_iff`,
  `PaperLib.MonoidAlgebra.leftActFun_groupAlgebraSubgroupAverage_top_eq_zero_iff`.

## References

* D. S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience, New York, 1977.
* G. Karpilovsky, *The Algebraic Structure of Crossed Products*, North-Holland Mathematics Studies
  **142**, North-Holland, Amsterdam, 1987, doi:10.1016/s0304-0208(08)x7098-7.
-/

open scoped MonoidAlgebra Pointwise

namespace PaperLib

private lemma coeff_finset_sum_apply {R G ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

/-! ### 1. Subgroup Conjugation Bridge and Fiber Double-Counting -/

namespace Subgroup

variable {G : Type*} [Group G]

/-- Canonical `Fintype` instance on `(⊤ : Subgroup G)` induced by `[Fintype G]`, scoped in
`PaperLib.SubgroupAverage` to avoid global instance diamonds. -/
@[instance_reducible]
public def fintypeTop [Fintype G] : Fintype (⊤ : Subgroup G) :=
  Fintype.ofEquiv G _root_.Subgroup.topEquiv.symm.toEquiv

scoped[PaperLib.SubgroupAverage] attribute [instance] PaperLib.Subgroup.fintypeTop

/-- Conjugation action `ConjAct.toConjAct g • H` equals `H.map (MulAut.conj g).toMonoidHom`. -/
public theorem conjAct_smul_eq_map_conj (g : G) (H : Subgroup G) :
    ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom := by
  ext x
  simp only [_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem, _root_.Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun hx ↦ ⟨g⁻¹ * x * g, by simpa [ConjAct.smul_def, mul_assoc] using hx, by group⟩, ?_⟩
  rintro ⟨h, hh, rfl⟩; simpa [ConjAct.smul_def, mul_assoc] using hh

/-- Explicit bijection `H₁ × H₂ ≃ ((H₁ : Set G) * (H₂ : Set G)) × (H₁ ⊓ H₂ : Subgroup G)`. -/
public noncomputable def mulEquivProdInf (H₁ H₂ : Subgroup G) :
    (H₁ × H₂) ≃ ↥((H₁ : Set G) * (H₂ : Set G)) × ↥(H₁ ⊓ H₂ : Subgroup G) := by
  classical
  let pick : ↥((H₁ : Set G) * (H₂ : Set G)) → H₁ × H₂ := fun p ↦
    let h := Set.mem_mul.mp p.2
    (⟨h.choose, h.choose_spec.1⟩, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩)
  have hpick : ∀ p, ((pick p).1 : G) * (pick p).2 = p.1 := fun p ↦
    (Set.mem_mul.mp p.2).choose_spec.2.choose_spec.2
  refine
    { toFun := fun q ↦
        let p : ↥((H₁ : Set G) * (H₂ : Set G)) := ⟨(q.1 : G) * q.2, Set.mul_mem_mul q.1.2 q.2.2⟩
        have hx₁ : ((pick p).1 : G)⁻¹ * q.1 ∈ H₁ := H₁.mul_mem (H₁.inv_mem (pick p).1.2) q.1.2
        have hx₂ : ((pick p).1 : G)⁻¹ * q.1 ∈ H₂ := by
          have heq : ((pick p).1 : G)⁻¹ * q.1 = (pick p).2 * (q.2 : G)⁻¹ := by
            have hm : ((pick p).1 : G) * (pick p).2 = (q.1 : G) * q.2 := hpick p
            calc ((pick p).1 : G)⁻¹ * q.1
                = ((pick p).1 : G)⁻¹ * ((q.1 : G) * q.2) * (q.2 : G)⁻¹ := by group
              _ = ((pick p).1 : G)⁻¹ * (((pick p).1 : G) * (pick p).2) * (q.2 : G)⁻¹ := by
                  rw [← hm]
              _ = (pick p).2 * (q.2 : G)⁻¹ := by group
          rw [heq]; exact H₂.mul_mem (pick p).2.2 (H₂.inv_mem q.2.2)
        (p, ⟨((pick p).1 : G)⁻¹ * q.1, hx₁, hx₂⟩)
      invFun := fun r ↦
        (⟨((pick r.1).1 : G) * r.2, H₁.mul_mem (pick r.1).1.2 r.2.2.1⟩,
         ⟨(r.2 : G)⁻¹ * (pick r.1).2, H₂.mul_mem (H₂.inv_mem r.2.2.2) (pick r.1).2.2⟩)
      left_inv := fun q ↦ by
        let p : ↥((H₁ : Set G) * (H₂ : Set G)) := ⟨(q.1 : G) * q.2, Set.mul_mem_mul q.1.2 q.2.2⟩
        refine Prod.ext (Subtype.ext (by dsimp only; group)) (Subtype.ext ?_)
        change (((pick p).1 : G)⁻¹ * q.1)⁻¹ * (pick p).2 = q.2
        rw [mul_inv_rev, inv_inv, mul_assoc, hpick p]
        exact inv_mul_cancel_left (q.1 : G) (q.2 : G)
      right_inv := fun r ↦ by
        have hprod : ((pick r.1).1 : G) * r.2 * ((r.2 : G)⁻¹ * (pick r.1).2) = r.1 := by
          rw [mul_assoc, mul_inv_cancel_left, hpick r.1]
        refine Prod.ext (Subtype.ext hprod) (Subtype.ext ?_)
        dsimp only
        have hp : (⟨((pick r.1).1 : G) * r.2 * ((r.2 : G)⁻¹ * (pick r.1).2),
            Set.mul_mem_mul (H₁.mul_mem (pick r.1).1.2 r.2.2.1)
              (H₂.mul_mem (H₂.inv_mem r.2.2.2) (pick r.1).2.2)⟩ :
            ↥((H₁ : Set G) * (H₂ : Set G))) = r.1 := Subtype.ext hprod
        rw [hp]; group }

/-- Unconditional product-set cardinality identity `|H₁ * H₂| * |H₁ ⊓ H₂| = |H₁| * |H₂|`. -/
public theorem card_mul_mul_card_inf (H₁ H₂ : Subgroup G) :
    Nat.card ((H₁ : Set G) * (H₂ : Set G)) * Nat.card (H₁ ⊓ H₂ : Subgroup G) =
      Nat.card H₁ * Nat.card H₂ := by
  rw [← Nat.card_prod, ← Nat.card_prod]
  exact (Nat.card_congr (mulEquivProdInf H₁ H₂)).symm

end Subgroup

/-! ### 2. Algebraic API for `TauCeti.groupAlgebraSubgroupAverage` -/

namespace MonoidAlgebra

section SubgroupAverageAPI

open _root_.MonoidAlgebra _root_.TauCeti

variable {G : Type*} [Group G] (k : Type*) [Field k]

/-- Definitional expansion of `TauCeti.groupAlgebraSubgroupAverage`. -/
public theorem groupAlgebraSubgroupAverage_def (H : Subgroup G) [Fintype H] :
    groupAlgebraSubgroupAverage k H =
      (Fintype.card H : k)⁻¹ • subgroupCharSum (1 : G →* k) H := by rfl

/-- Explicit finite-sum expansion of `groupAlgebraSubgroupAverage k H` in basis monomials. -/
public theorem groupAlgebraSubgroupAverage_eq_sum (H : Subgroup G) [Fintype H] :
    groupAlgebraSubgroupAverage k H =
      (Fintype.card H : k)⁻¹ • ∑ h : H, single (h : G) (1 : k) := by
  rw [groupAlgebraSubgroupAverage_def, subgroupCharSum_def]; simp [of_apply]

/-- Independence of `groupAlgebraSubgroupAverage` from the chosen `Fintype` instance on `H`. -/
public theorem groupAlgebraSubgroupAverage_congr_fintype (H : Subgroup G)
    (inst₁ inst₂ : Fintype H) :
    @groupAlgebraSubgroupAverage G _ k _ H inst₁ =
      @groupAlgebraSubgroupAverage G _ k _ H inst₂ := by
  congr 1; exact Subsingleton.elim inst₁ inst₂

/-- Equality of subgroup averages induced by equality of subgroups. -/
public theorem groupAlgebraSubgroupAverage_congr_subgroup {H₁ H₂ : Subgroup G}
    [Fintype H₁] [Fintype H₂] (h : H₁ = H₂) :
    groupAlgebraSubgroupAverage k H₁ = groupAlgebraSubgroupAverage k H₂ := by
  subst h; exact groupAlgebraSubgroupAverage_congr_fintype k H₁ _ _

/-- Coefficient formula for `groupAlgebraSubgroupAverage k H`. -/
@[simp] public theorem coeff_groupAlgebraSubgroupAverage (H : Subgroup G) [Fintype H]
    [DecidablePred (· ∈ H)] (g : G) :
    (groupAlgebraSubgroupAverage k H).coeff g =
      if g ∈ H then (Fintype.card H : k)⁻¹ else 0 := by
  rw [groupAlgebraSubgroupAverage_def, coeff_smul_apply, subgroupCharSum_coeff]
  split_ifs <;> simp

/-- Coefficient of `groupAlgebraSubgroupAverage k H` at `g ∈ H`. -/
public theorem coeff_groupAlgebraSubgroupAverage_of_mem (H : Subgroup G) [Fintype H] {g : G}
    (hg : g ∈ H) : (groupAlgebraSubgroupAverage k H).coeff g = (Fintype.card H : k)⁻¹ := by
  classical simp [hg]

/-- Coefficient of `groupAlgebraSubgroupAverage k H` at `g ∉ H` is `0`. -/
public theorem coeff_groupAlgebraSubgroupAverage_of_notMem (H : Subgroup G) [Fintype H] {g : G}
    (hg : g ∉ H) : (groupAlgebraSubgroupAverage k H).coeff g = 0 := by
  classical simp [hg]

/-- Identity coefficient of `groupAlgebraSubgroupAverage k H` is `(Fintype.card H : k)⁻¹`. -/
@[simp] public theorem coeff_groupAlgebraSubgroupAverage_one (H : Subgroup G) [Fintype H] :
    (groupAlgebraSubgroupAverage k H).coeff 1 = (Fintype.card H : k)⁻¹ :=
  coeff_groupAlgebraSubgroupAverage_of_mem k H H.one_mem

/-- The normalized average over the trivial subgroup `⊥` is `1`. -/
@[simp] public theorem groupAlgebraSubgroupAverage_bot [Fintype (⊥ : Subgroup G)] :
    groupAlgebraSubgroupAverage k (⊥ : Subgroup G) = 1 := by
  rw [groupAlgebraSubgroupAverage_def, subgroupCharSum_eq_one _ _ rfl]; simp

/-- The normalized average over `⊤` is `(Fintype.card G : k)⁻¹ • ∑ g : G, single g 1`. -/
public theorem groupAlgebraSubgroupAverage_top [Fintype G] [Fintype (⊤ : Subgroup G)] :
    groupAlgebraSubgroupAverage k (⊤ : Subgroup G) =
      (Fintype.card G : k)⁻¹ • ∑ g : G, single g (1 : k) := by
  rw [groupAlgebraSubgroupAverage_def, subgroupCharSum_eq_sum_of_eq_top _ _ rfl]
  simp [of_apply]

/-- Every coefficient of `groupAlgebraSubgroupAverage k ⊤` equals `(Fintype.card G : k)⁻¹`. -/
@[simp] public theorem coeff_groupAlgebraSubgroupAverage_top [Fintype G] [Fintype (⊤ : Subgroup G)]
    (g : G) :
    (groupAlgebraSubgroupAverage k (⊤ : Subgroup G)).coeff g = (Fintype.card G : k)⁻¹ := by
  rw [coeff_groupAlgebraSubgroupAverage_of_mem k ⊤ (_root_.Subgroup.mem_top g),
    Fintype.card_congr _root_.Subgroup.topEquiv.toEquiv]

/-- Right multiplication by a member of `H` fixes `groupAlgebraSubgroupAverage k H`. -/
@[simp] public theorem groupAlgebraSubgroupAverage_mul_single (H : Subgroup G) [Fintype H] (x : H) :
    groupAlgebraSubgroupAverage k H * single (x : G) (1 : k) =
      groupAlgebraSubgroupAverage k H := by
  rw [groupAlgebraSubgroupAverage_def, smul_mul_assoc, subgroupCharSum_mul_single]; simp

/-- Conjugating `groupAlgebraSubgroupAverage k H` by `single g 1` yields the average over
`ConjAct.toConjAct g • H`. -/
public theorem single_mul_groupAlgebraSubgroupAverage_mul_single_inv (g : G) (H : Subgroup G)
    [Fintype H] [Fintype ↥(ConjAct.toConjAct g • H)] :
    single g (1 : k) * groupAlgebraSubgroupAverage k H * single g⁻¹ (1 : k) =
      groupAlgebraSubgroupAverage k (ConjAct.toConjAct g • H) := by
  classical
  have hcard : Fintype.card ↥(ConjAct.toConjAct g • H) = Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Subgroup.conjAct_smul_eq_map_conj]
    exact (Nat.card_congr (_root_.Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).toEquiv).symm
  apply coeff_injective; ext x
  rw [coeff_mul_single_apply, coeff_single_mul_apply,
    coeff_groupAlgebraSubgroupAverage, coeff_groupAlgebraSubgroupAverage, inv_inv, one_mul, mul_one,
    hcard]
  have hmem : g⁻¹ * (x * g) ∈ H ↔ x ∈ ConjAct.toConjAct g • H := by
    rw [_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp [ConjAct.smul_def, mul_assoc]
  simp [hmem]

/-- Conjugation formula expressed via `H.map (MulAut.conj g).toMonoidHom`. -/
public theorem single_mul_groupAlgebraSubgroupAverage_mul_single_inv_map (g : G) (H : Subgroup G)
    [Fintype H] [Fintype ↥(H.map (MulAut.conj g).toMonoidHom)] :
    single g (1 : k) * groupAlgebraSubgroupAverage k H * single g⁻¹ (1 : k) =
      groupAlgebraSubgroupAverage k (H.map (MulAut.conj g).toMonoidHom) := by
  have heq : ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom :=
    Subgroup.conjAct_smul_eq_map_conj g H
  have _ : Fintype ↥(ConjAct.toConjAct g • H) := heq.symm ▸ inferInstance
  rw [single_mul_groupAlgebraSubgroupAverage_mul_single_inv k g H]
  exact groupAlgebraSubgroupAverage_congr_subgroup k heq

/-- If `H` is a normal finite subgroup of `G`, then `groupAlgebraSubgroupAverage k H` is central. -/
public theorem groupAlgebraSubgroupAverage_mem_center_of_normal (H : Subgroup G) [Fintype H]
    [H.Normal] :
    groupAlgebraSubgroupAverage k H ∈ Subalgebra.center k (_root_.MonoidAlgebra k G) := by
  classical
  rw [mem_center_iff_coeff_conj]; intro x g
  rw [coeff_groupAlgebraSubgroupAverage, coeff_groupAlgebraSubgroupAverage]
  have hmem : x * g * x⁻¹ ∈ H ↔ g ∈ H :=
    ⟨fun h ↦ by simpa [mul_assoc] using (inferInstance : H.Normal).conj_mem _ h x⁻¹,
      fun h ↦ (inferInstance : H.Normal).conj_mem g h x⟩
  simp [hmem]

/-- Left subgroup absorption: if `H₁ ≤ H₂` and `(|H₁| : k) ≠ 0`, then `e_{H₁} * e_{H₂} = e_{H₂}`. -/
public theorem groupAlgebraSubgroupAverage_mul_of_le {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (h : H₁ ≤ H₂) (hH₁ : (Fintype.card H₁ : k) ≠ 0) :
    groupAlgebraSubgroupAverage k H₁ * groupAlgebraSubgroupAverage k H₂ =
      groupAlgebraSubgroupAverage k H₂ := by
  rw [groupAlgebraSubgroupAverage_eq_sum k H₁, smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ x : H₁, single (x : G) (1 : k) * groupAlgebraSubgroupAverage k H₂ =
      groupAlgebraSubgroupAverage k H₂ := fun x ↦
    single_mul_groupAlgebraSubgroupAverage k H₂ ⟨x.1, h x.2⟩
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hH₁, one_smul]

/-- Right subgroup absorption: if `H₁ ≤ H₂` and `(|H₁| : k) ≠ 0`, then `e_{H₂} * e_{H₁} = e_{H₂}`.
-/
public theorem groupAlgebraSubgroupAverage_mul_of_ge {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (h : H₁ ≤ H₂) (hH₁ : (Fintype.card H₁ : k) ≠ 0) :
    groupAlgebraSubgroupAverage k H₂ * groupAlgebraSubgroupAverage k H₁ =
      groupAlgebraSubgroupAverage k H₂ := by
  rw [groupAlgebraSubgroupAverage_eq_sum k H₁, mul_smul_comm, Finset.mul_sum]
  have hterm : ∀ x : H₁, groupAlgebraSubgroupAverage k H₂ * single (x : G) (1 : k) =
      groupAlgebraSubgroupAverage k H₂ := fun x ↦
    groupAlgebraSubgroupAverage_mul_single k H₂ ⟨x.1, h x.2⟩
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hH₁, one_smul]

/-- Left absorption into `e_⊤`: `e_H * e_⊤ = e_⊤` when `(|H| : k) ≠ 0`. -/
public theorem groupAlgebraSubgroupAverage_mul_top [Fintype (⊤ : Subgroup G)] (H : Subgroup G)
    [Fintype H] (hH : (Fintype.card H : k) ≠ 0) :
    groupAlgebraSubgroupAverage k H * groupAlgebraSubgroupAverage k (⊤ : Subgroup G) =
      groupAlgebraSubgroupAverage k (⊤ : Subgroup G) :=
  groupAlgebraSubgroupAverage_mul_of_le k le_top hH

/-- Right absorption into `e_⊤`: `e_⊤ * e_H = e_⊤` when `(|H| : k) ≠ 0`. -/
public theorem groupAlgebraSubgroupAverage_top_mul [Fintype (⊤ : Subgroup G)] (H : Subgroup G)
    [Fintype H] (hH : (Fintype.card H : k) ≠ 0) :
    groupAlgebraSubgroupAverage k (⊤ : Subgroup G) * groupAlgebraSubgroupAverage k H =
      groupAlgebraSubgroupAverage k (⊤ : Subgroup G) :=
  groupAlgebraSubgroupAverage_mul_of_ge k le_top hH

/-! ### 3. Products of Two Subgroup Averages -/

/-- Unnormalized product of two trivial-character subgroup sums: coefficient at `g` is
`Nat.card (H₁ ⊓ H₂ : Subgroup G)` on `(H₁ : Set G) * (H₂ : Set G)` and `0` outside. -/
public theorem coeff_subgroupCharSum_one_mul (H₁ H₂ : Subgroup G) [Fintype H₁] [Fintype H₂]
    [DecidablePred (· ∈ (H₁ : Set G) * (H₂ : Set G))] (g : G) :
    (subgroupCharSum (1 : G →* k) H₁ * subgroupCharSum (1 : G →* k) H₂).coeff g =
      if g ∈ (H₁ : Set G) * (H₂ : Set G) then
        (Nat.card (H₁ ⊓ H₂ : Subgroup G) : k)
      else 0 := by
  classical
  have hsum : (subgroupCharSum (1 : G →* k) H₁ * subgroupCharSum (1 : G →* k) H₂).coeff g =
      ∑ h₁ : H₁, if (h₁ : G)⁻¹ * g ∈ H₂ then (1 : k) else 0 := by
    rw [subgroupCharSum_def _ H₁, Finset.sum_mul, coeff_finset_sum_apply]
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    simp [of_apply]
  rw [hsum]
  split_ifs with hg
  · obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    let e : ↥(H₁ ⊓ H₂ : Subgroup G) ≃ { h₁ : H₁ // (h₁ : G)⁻¹ * (a * b) ∈ H₂ } :=
      { toFun := fun x ↦ ⟨⟨a * x, H₁.mul_mem ha x.2.1⟩, by
          have : (a * x)⁻¹ * (a * b) = (x : G)⁻¹ * b := by group
          rw [this]; exact H₂.mul_mem (H₂.inv_mem x.2.2) hb⟩
        invFun := fun y ↦ ⟨a⁻¹ * y.1, H₁.mul_mem (H₁.inv_mem ha) y.1.2, by
          have : a⁻¹ * y.1 = b * ((y.1 : G)⁻¹ * (a * b))⁻¹ := by group
          rw [this]; exact H₂.mul_mem hb (H₂.inv_mem y.2)⟩
        left_inv := fun x ↦ Subtype.ext (by dsimp only; group)
        right_inv := fun y ↦ Subtype.ext (Subtype.ext (by dsimp only; group)) }
    have hcard : (Finset.univ.filter fun h₁ : H₁ ↦ (h₁ : G)⁻¹ * (a * b) ∈ H₂).card =
        Nat.card (H₁ ⊓ H₂ : Subgroup G) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e.symm]
    simp [Finset.sum_boole, hcard]
  · refine Finset.sum_eq_zero fun h₁ _ ↦ ?_
    have hnot : (h₁ : G)⁻¹ * g ∉ H₂ := fun hh₂ ↦
      hg (Set.mem_mul.mpr ⟨h₁, h₁.2, (h₁ : G)⁻¹ * g, hh₂, by group⟩)
    simp [hnot]

/-- Exact coefficient formula for the product of two finite subgroup averages when both subgroup
orders are nonzero in `k`. -/
public theorem coeff_groupAlgebraSubgroupAverage_mul (H₁ H₂ : Subgroup G) [Fintype H₁] [Fintype H₂]
    [DecidablePred (· ∈ (H₁ : Set G) * (H₂ : Set G))]
    (h₁ : (Fintype.card H₁ : k) ≠ 0) (h₂ : (Fintype.card H₂ : k) ≠ 0) (g : G) :
    (groupAlgebraSubgroupAverage k H₁ * groupAlgebraSubgroupAverage k H₂).coeff g =
      if g ∈ (H₁ : Set G) * (H₂ : Set G) then
        (Nat.card ((H₁ : Set G) * (H₂ : Set G)) : k)⁻¹
      else 0 := by
  rw [groupAlgebraSubgroupAverage_def k H₁, groupAlgebraSubgroupAverage_def k H₂,
    smul_mul_smul_comm, coeff_smul_apply, coeff_subgroupCharSum_one_mul]
  split_ifs with hg
  · have hnat : Nat.card ((H₁ : Set G) * (H₂ : Set G)) * Nat.card (H₁ ⊓ H₂ : Subgroup G) =
        Fintype.card H₁ * Fintype.card H₂ := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_mul_mul_card_inf H₁ H₂
    have hcast : (Nat.card ((H₁ : Set G) * (H₂ : Set G)) : k) *
        (Nat.card (H₁ ⊓ H₂ : Subgroup G) : k) =
        (Fintype.card H₁ : k) * (Fintype.card H₂ : k) := by
      rw [← Nat.cast_mul, hnat, Nat.cast_mul]
    have hprod_ne : (Nat.card ((H₁ : Set G) * (H₂ : Set G)) : k) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hcast; exact mul_ne_zero h₁ h₂ hcast.symm
    rw [smul_eq_mul]
    calc (Fintype.card H₁ : k)⁻¹ * (Fintype.card H₂ : k)⁻¹ *
          (Nat.card (H₁ ⊓ H₂ : Subgroup G) : k)
        = (Nat.card ((H₁ : Set G) * (H₂ : Set G)) : k)⁻¹ *
          ((Nat.card ((H₁ : Set G) * (H₂ : Set G)) : k) *
            (Nat.card (H₁ ⊓ H₂ : Subgroup G) : k)) *
          ((Fintype.card H₁ : k) * (Fintype.card H₂ : k))⁻¹ := by
          field_simp [h₁, h₂, hprod_ne]
      _ = (Nat.card ((H₁ : Set G) * (H₂ : Set G)) : k)⁻¹ := by
          rw [hcast, mul_assoc, mul_inv_cancel₀ (mul_ne_zero h₁ h₂), mul_one]
  · simp

/-- Sum form of `e_{H₁} * e_{H₂}` over any `Finset` `S` realizing `(H₁ : Set G) * (H₂ : Set G)`. -/
public theorem groupAlgebraSubgroupAverage_mul_eq_sum (H₁ H₂ : Subgroup G) [Fintype H₁] [Fintype H₂]
    (S : Finset G) (hS : (S : Set G) = (H₁ : Set G) * (H₂ : Set G))
    (h₁ : (Fintype.card H₁ : k) ≠ 0) (h₂ : (Fintype.card H₂ : k) ≠ 0) :
    groupAlgebraSubgroupAverage k H₁ * groupAlgebraSubgroupAverage k H₂ =
      (S.card : k)⁻¹ • ∑ g ∈ S, single g (1 : k) := by
  classical
  have hcard : Nat.card ((H₁ : Set G) * (H₂ : Set G)) = S.card := by
    rw [← hS, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  apply coeff_injective; ext x
  rw [coeff_groupAlgebraSubgroupAverage_mul k H₁ H₂ h₁ h₂ x, hcard, coeff_smul_apply,
    coeff_finset_sum_apply]
  have hmem : x ∈ (H₁ : Set G) * (H₂ : Set G) ↔ x ∈ S := by rw [← hS, Finset.mem_coe]
  simp [hmem, Finsupp.single_apply, Finset.sum_ite_eq']

/-- **Factorizing-product corollary**: if `H₁ * H₂ = Set.univ` and both orders are nonzero in `k`,
then `e_{H₁} * e_{H₂} = e_⊤`. -/
public theorem groupAlgebraSubgroupAverage_mul_eq_top [Fintype (⊤ : Subgroup G)]
    (H₁ H₂ : Subgroup G) [Fintype H₁] [Fintype H₂]
    (hprod : (H₁ : Set G) * (H₂ : Set G) = Set.univ)
    (h₁ : (Fintype.card H₁ : k) ≠ 0) (h₂ : (Fintype.card H₂ : k) ≠ 0) :
    groupAlgebraSubgroupAverage k H₁ * groupAlgebraSubgroupAverage k H₂ =
      groupAlgebraSubgroupAverage k (⊤ : Subgroup G) := by
  let _ : Fintype G := Fintype.ofEquiv ↥(⊤ : Subgroup G) _root_.Subgroup.topEquiv.toEquiv
  have hS : ((Finset.univ : Finset G) : Set G) = (H₁ : Set G) * (H₂ : Set G) := by
    rw [Finset.coe_univ, hprod]
  rw [groupAlgebraSubgroupAverage_mul_eq_sum k H₁ H₂ Finset.univ hS h₁ h₂,
    groupAlgebraSubgroupAverage_top k, Finset.card_univ]

section StarAverage

open scoped GroupStarAlgebra

/-- Over any star-field `k`, every finite subgroup average is invariant under the involution. -/
@[simp] public theorem star_groupAlgebraSubgroupAverage [StarRing k] (H : Subgroup G) [Fintype H] :
    star (groupAlgebraSubgroupAverage k H) = groupAlgebraSubgroupAverage k H := by
  classical
  apply coeff_injective; ext g
  rw [coeff_star_of_group, coeff_groupAlgebraSubgroupAverage,
    coeff_groupAlgebraSubgroupAverage, _root_.Subgroup.inv_mem_iff]
  split_ifs
  · by_cases h0 : (Fintype.card H : k) = 0
    · simp [h0]
    · apply mul_left_cancel₀ h0
      calc (Fintype.card H : k) * star (Fintype.card H : k)⁻¹
          = star (Fintype.card H : k) * star (Fintype.card H : k)⁻¹ := by rw [star_natCast]
        _ = star ((Fintype.card H : k)⁻¹ * (Fintype.card H : k)) := (star_mul _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ h0, star_one]
        _ = (Fintype.card H : k) * (Fintype.card H : k)⁻¹ := (mul_inv_cancel₀ h0).symm
  · exact star_zero k

end StarAverage

end SubgroupAverageAPI

/-! ### 4. Involution Positivity over `ℂ` and Centered Conjugation Sums -/

section ComplexStarPositivity

open _root_.MonoidAlgebra
open scoped GroupStarAlgebra

variable {G : Type*} [Group G]

/-- Identity coefficient of `f * star f` in `ℂ[G]` is `∑ g ∈ supp f, normSq (f.coeff g)`. -/
public theorem coeff_mul_star_one (f : _root_.MonoidAlgebra ℂ G) :
    (f * star f).coeff 1 = ∑ g ∈ f.coeff.support, ((Complex.normSq (f.coeff g) : ℝ) : ℂ) := by
  rw [coeff_mul_apply_left, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [mul_one, coeff_star_of_group, inv_inv]; exact Complex.mul_conj (f.coeff g)

/-- Identity coefficient of `star f * f` in `ℂ[G]` is `∑ g ∈ supp f, normSq (f.coeff g)`. -/
public theorem coeff_star_mul_one (f : _root_.MonoidAlgebra ℂ G) :
    (star f * f).coeff 1 = ∑ g ∈ f.coeff.support, ((Complex.normSq (f.coeff g) : ℝ) : ℂ) := by
  rw [coeff_mul_apply_right, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [one_mul, coeff_star_of_group, inv_inv]
  exact (Complex.normSq_eq_conj_mul_self (z := f.coeff g)).symm

/-- **Faithful `C*`-positivity** (right star): `f * star f = 0 ↔ f = 0` in `ℂ[G]`. -/
@[simp] public theorem mul_star_eq_zero_iff (f : _root_.MonoidAlgebra ℂ G) :
    f * star f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 : (f * star f).coeff 1 = 0 := by simp [h]
  rw [coeff_mul_star_one] at h1
  have hreal : ∑ g ∈ f.coeff.support, Complex.normSq (f.coeff g) = 0 := by
    have hre := congrArg Complex.reAddGroupHom h1
    rw [map_sum, map_zero] at hre
    simpa [Complex.coe_reAddGroupHom] using hre
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun g _ ↦ Complex.normSq_nonneg _)] at hreal
  apply coeff_injective; ext g
  by_cases hg : g ∈ f.coeff.support
  · exact Complex.normSq_eq_zero.mp (hreal g hg)
  · exact Finsupp.notMem_support_iff.mp hg

/-- **Faithful `C*`-positivity** (left star): `star f * f = 0 ↔ f = 0` in `ℂ[G]`. -/
@[simp] public theorem star_mul_eq_zero_iff (f : _root_.MonoidAlgebra ℂ G) :
    star f * f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsf : star f = 0 := (mul_star_eq_zero_iff (star f)).mp (by simpa [star_star] using h)
  simpa [star_star] using congrArg star hsf

end ComplexStarPositivity

section ConjAvgCentered

open _root_.MonoidAlgebra

variable (k : Type*) [Field k] {G : Type*} [Group G] [Fintype G]

/-- The **centered conjugation sum** of a subgroup `H` in a finite group algebra `k[G]`:
`∑ g : G, single g 1 * e_H * single g⁻¹ 1 - |G| • e_⊤`. -/
public noncomputable def conjAvgCentered (H : Subgroup G) [Fintype H] : _root_.MonoidAlgebra k G :=
  let _ : Fintype (⊤ : Subgroup G) := Subgroup.fintypeTop
  (∑ g : G, single g (1 : k) * TauCeti.groupAlgebraSubgroupAverage k H * single g⁻¹ (1 : k)) -
    (Fintype.card G : k) • TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G)

/-- Definitional expansion of `PaperLib.MonoidAlgebra.conjAvgCentered` for any
`Fintype (⊤ : Subgroup G)`. -/
public theorem conjAvgCentered_def [Fintype (⊤ : Subgroup G)] (H : Subgroup G) [Fintype H] :
    conjAvgCentered k H =
      (∑ g : G, single g (1 : k) * TauCeti.groupAlgebraSubgroupAverage k H * single g⁻¹ (1 : k)) -
        (Fintype.card G : k) • TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G) := by
  change _ - (Fintype.card G : k) •
    @TauCeti.groupAlgebraSubgroupAverage G _ k _ ⊤ Subgroup.fintypeTop = _
  congr 2; exact groupAlgebraSubgroupAverage_congr_fintype k ⊤ _ _

/-- Independence of `conjAvgCentered` from the chosen `Fintype` instance on `H`. -/
public theorem conjAvgCentered_congr_fintype (H : Subgroup G) (inst₁ inst₂ : Fintype H) :
    @conjAvgCentered k _ G _ _ H inst₁ = @conjAvgCentered k _ G _ _ H inst₂ := by
  congr 1; exact Subsingleton.elim inst₁ inst₂

private lemma card_subgroup_ne_zero_of_card_ne_zero (H : Subgroup G) [Fintype H]
    (hG : (Fintype.card G : k) ≠ 0) : (Fintype.card H : k) ≠ 0 := by
  obtain ⟨m, hm⟩ : Fintype.card H ∣ Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using _root_.Subgroup.card_subgroup_dvd_card H
  intro hH; apply hG; rw [hm, Nat.cast_mul, hH, zero_mul]

/-- The centered conjugation sum of the whole group `⊤` is `0`. -/
@[simp] public theorem conjAvgCentered_top [Fintype (⊤ : Subgroup G)] :
    conjAvgCentered k (⊤ : Subgroup G) = 0 := by
  rw [conjAvgCentered_def]
  have hterm : ∀ g : G, single g (1 : k) * TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G) *
      single g⁻¹ (1 : k) = TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G) := fun g ↦ by
    rw [TauCeti.single_mul_groupAlgebraSubgroupAverage k ⊤ ⟨g, _root_.Subgroup.mem_top g⟩,
      groupAlgebraSubgroupAverage_mul_single k ⊤ ⟨g⁻¹, _root_.Subgroup.mem_top g⁻¹⟩]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, sub_self]

/-- The centered conjugation sum lies in the center `Subalgebra.center k k[G]`. -/
public theorem conjAvgCentered_mem_center (H : Subgroup G) [Fintype H] :
    conjAvgCentered k H ∈ Subalgebra.center k (_root_.MonoidAlgebra k G) := by
  let _ : Fintype (⊤ : Subgroup G) := Subgroup.fintypeTop
  rw [conjAvgCentered_def]
  refine Subalgebra.sub_mem _ ?_ (Subalgebra.smul_mem _
    (groupAlgebraSubgroupAverage_mem_center_of_normal k ⊤) _)
  rw [mem_center_iff_coeff_conj]; intro x y
  rw [coeff_finset_sum_apply, coeff_finset_sum_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun g ↦ ?_
  rw [coeff_mul_single_apply, coeff_single_mul_apply, coeff_mul_single_apply,
    coeff_single_mul_apply, inv_inv, inv_inv, one_mul, mul_one, one_mul, mul_one]
  change (TauCeti.groupAlgebraSubgroupAverage k H).coeff (g⁻¹ * (x * y * x⁻¹ * g)) =
    (TauCeti.groupAlgebraSubgroupAverage k H).coeff ((x⁻¹ * g)⁻¹ * (y * (x⁻¹ * g)))
  congr 1; group

/-- The coefficients of `conjAvgCentered k H` are invariant under group conjugation. -/
public theorem coeff_conjAvgCentered_conj (H : Subgroup G) [Fintype H] (x g : G) :
    (conjAvgCentered k H).coeff (x * g * x⁻¹) = (conjAvgCentered k H).coeff g :=
  (mem_center_iff_coeff_conj.mp (conjAvgCentered_mem_center k H)) x g

/-- The coefficients of `conjAvgCentered k H` are constant on conjugacy classes. -/
public theorem coeff_conjAvgCentered_eq_of_isConj (H : Subgroup G) [Fintype H] {g h : G}
    (hgh : IsConj g h) : (conjAvgCentered k H).coeff g = (conjAvgCentered k H).coeff h :=
  (mem_center_iff_coeff_eq_of_isConj.mp (conjAvgCentered_mem_center k H)) hgh

/-- Expansion of `conjAvgCentered k H` in the finite conjugacy-class-sum basis of the center. -/
public theorem conjAvgCentered_eq_sum_fcClassSum (H : Subgroup G) [Fintype H] :
    conjAvgCentered k H =
      ((fcClassSumBasis k G).repr ⟨conjAvgCentered k H, conjAvgCentered_mem_center k H⟩).sum
        fun C r ↦ r • fcClassSum k C := by
  let z : Subalgebra.center k (_root_.MonoidAlgebra k G) :=
    ⟨conjAvgCentered k H, conjAvgCentered_mem_center k H⟩
  have h := congrArg (Subalgebra.val (Subalgebra.center k (_root_.MonoidAlgebra k G)))
    ((fcClassSumBasis k G).linearCombination_repr z).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h
  rw [Finsupp.sum]
  refine h.trans (Finset.sum_congr rfl fun C _ ↦ ?_)
  change (Subalgebra.val _ (((fcClassSumBasis k G).repr z) C • fcClassSumBasis k G C)) = _
  rw [map_smul, fcClassSumBasis_apply, Subalgebra.coe_val, coe_fcClassSumCenter]

section StarCentered

open scoped GroupStarAlgebra

/-- Over any star-field `k`, `conjAvgCentered k H` is invariant under the group involution. -/
@[simp] public theorem star_conjAvgCentered [StarRing k] (H : Subgroup G) [Fintype H] :
    star (conjAvgCentered k H) = conjAvgCentered k H := by
  let _ : Fintype (⊤ : Subgroup G) := Subgroup.fintypeTop
  rw [conjAvgCentered_def, star_sub, star_sum, star_smul, star_natCast,
    star_groupAlgebraSubgroupAverage]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [star_mul, mul_assoc, star_groupAlgebraSubgroupAverage]

end StarCentered

/-- Left annihilation of `conjAvgCentered k H` by `e_⊤`. -/
public theorem groupAlgebraSubgroupAverage_top_mul_conjAvgCentered [Fintype (⊤ : Subgroup G)]
    (H : Subgroup G) [Fintype H] (hG : (Fintype.card G : k) ≠ 0) :
    TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G) * conjAvgCentered k H = 0 := by
  have hH := card_subgroup_ne_zero_of_card_ne_zero k H hG
  rw [conjAvgCentered_def, mul_sub, Finset.mul_sum, mul_smul_comm]
  have hterm : ∀ g : G,
      TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G) *
        (single g (1 : k) * TauCeti.groupAlgebraSubgroupAverage k H * single g⁻¹ (1 : k)) =
        TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G) := fun g ↦ by
    rw [← mul_assoc, ← mul_assoc,
      groupAlgebraSubgroupAverage_mul_single k ⊤ ⟨g, _root_.Subgroup.mem_top g⟩,
      groupAlgebraSubgroupAverage_top_mul k H hH,
      groupAlgebraSubgroupAverage_mul_single k ⊤ ⟨g⁻¹, _root_.Subgroup.mem_top g⁻¹⟩]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  rw [(TauCeti.isIdempotentElem_groupAlgebraSubgroupAverage k ⊤).eq, sub_self]

/-- Right annihilation of `conjAvgCentered k H` by `e_⊤`. -/
public theorem conjAvgCentered_mul_groupAlgebraSubgroupAverage_top [Fintype (⊤ : Subgroup G)]
    (H : Subgroup G) [Fintype H] (hG : (Fintype.card G : k) ≠ 0) :
    conjAvgCentered k H * TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G) = 0 := by
  rw [← Subalgebra.mem_center_iff.mp (conjAvgCentered_mem_center k H)
    (TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G))]
  exact groupAlgebraSubgroupAverage_top_mul_conjAvgCentered k H hG

/-- Exact identity coefficient: `(conjAvgCentered k H).coeff 1 = |G| / |H| - 1` when `|G| ≠ 0`. -/
public theorem coeff_conjAvgCentered_one (H : Subgroup G) [Fintype H]
    (hG : (Fintype.card G : k) ≠ 0) :
    (conjAvgCentered k H).coeff 1 = (Fintype.card G : k) / (Fintype.card H : k) - 1 := by
  let _ : Fintype (⊤ : Subgroup G) := Subgroup.fintypeTop
  rw [conjAvgCentered_def, coeff_sub, Finsupp.sub_apply, coeff_finset_sum_apply, coeff_smul_apply,
    coeff_groupAlgebraSubgroupAverage_top]
  have hterm : ∀ g : G,
      (single g (1 : k) * TauCeti.groupAlgebraSubgroupAverage k H * single g⁻¹ (1 : k)).coeff 1 =
        (Fintype.card H : k)⁻¹ := fun g ↦ by
    rw [coeff_mul_single_apply, coeff_single_mul_apply, inv_inv, one_mul, mul_one, one_mul,
      inv_mul_cancel, coeff_groupAlgebraSubgroupAverage_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul,
    mul_inv_cancel₀ hG, div_eq_mul_inv]

/-- Over a field of characteristic `0`, `conjAvgCentered k H ≠ 0` for every proper `H < ⊤`. -/
public theorem conjAvgCentered_ne_zero_of_lt_top [CharZero k] {H : Subgroup G} [Fintype H]
    (hH : H < ⊤) : conjAvgCentered k H ≠ 0 := by
  intro hzero
  have hG : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hHne : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 := congrArg (fun a : _root_.MonoidAlgebra k G ↦ a.coeff 1) hzero
  rw [coeff_conjAvgCentered_one k H hG, coeff_zero, Finsupp.zero_apply, sub_eq_zero,
    div_eq_one_iff_eq hHne] at h1
  have hcard : Fintype.card G = Fintype.card H := Nat.cast_injective h1
  exact hH.ne (_root_.Subgroup.eq_top_of_card_eq H
    (by simpa [Nat.card_eq_fintype_card] using hcard.symm))

/-- If every pair of conjugates of `H₁` and `H₂` factorizes `G`, then each conjugate of `e_{H₁}`
annihilates `conjAvgCentered k H₂`. -/
public theorem conj_groupAlgebraSubgroupAverage_mul_conjAvgCentered_eq_zero
    {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (hfac : ∀ g h : G,
      ((ConjAct.toConjAct g • H₁ : Subgroup G) : Set G) *
        ((ConjAct.toConjAct h • H₂ : Subgroup G) : Set G) = Set.univ)
    (hG : (Fintype.card G : k) ≠ 0) (g : G) :
    (single g (1 : k) * TauCeti.groupAlgebraSubgroupAverage k H₁ * single g⁻¹ (1 : k)) *
      conjAvgCentered k H₂ = 0 := by
  classical
  let _ : Fintype (⊤ : Subgroup G) := Subgroup.fintypeTop
  have hH₁ : (Fintype.card ↥(ConjAct.toConjAct g • H₁) : k) ≠ 0 :=
    card_subgroup_ne_zero_of_card_ne_zero k (ConjAct.toConjAct g • H₁) hG
  rw [single_mul_groupAlgebraSubgroupAverage_mul_single_inv k g H₁,
    conjAvgCentered_def, mul_sub, Finset.mul_sum, mul_smul_comm]
  have hterm : ∀ h : G,
      TauCeti.groupAlgebraSubgroupAverage k (ConjAct.toConjAct g • H₁) *
        (single h (1 : k) * TauCeti.groupAlgebraSubgroupAverage k H₂ * single h⁻¹ (1 : k)) =
        TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G) := fun h ↦ by
    have hH₂ : (Fintype.card ↥(ConjAct.toConjAct h • H₂) : k) ≠ 0 :=
      card_subgroup_ne_zero_of_card_ne_zero k (ConjAct.toConjAct h • H₂) hG
    rw [single_mul_groupAlgebraSubgroupAverage_mul_single_inv k h H₂]
    exact groupAlgebraSubgroupAverage_mul_eq_top k
      (ConjAct.toConjAct g • H₁) (ConjAct.toConjAct h • H₂) (hfac g h) hH₁ hH₂
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  rw [groupAlgebraSubgroupAverage_mul_top k (ConjAct.toConjAct g • H₁) hH₁, sub_self]

/-- **Mutual orthogonality** of centered conjugation sums under universal conjugate factorization.
-/
public theorem conjAvgCentered_mul_conjAvgCentered_eq_zero
    {H₁ H₂ : Subgroup G} [Fintype H₁] [Fintype H₂]
    (hfac : ∀ g h : G,
      ((ConjAct.toConjAct g • H₁ : Subgroup G) : Set G) *
        ((ConjAct.toConjAct h • H₂ : Subgroup G) : Set G) = Set.univ)
    (hG : (Fintype.card G : k) ≠ 0) :
    conjAvgCentered k H₁ * conjAvgCentered k H₂ = 0 := by
  let _ : Fintype (⊤ : Subgroup G) := Subgroup.fintypeTop
  rw [conjAvgCentered_def k H₁, sub_mul, Finset.sum_mul, smul_mul_assoc,
    groupAlgebraSubgroupAverage_top_mul_conjAvgCentered k H₂ hG, smul_zero, sub_zero]
  exact Finset.sum_eq_zero fun g _ ↦
    conj_groupAlgebraSubgroupAverage_mul_conjAvgCentered_eq_zero k hfac hG g

end ConjAvgCentered

/-! ### 5. Regular Left Action on Function Spaces `G → R` -/

section LeftActFun

open _root_.MonoidAlgebra

variable {R G : Type*} [Semiring R] [Group G]

/-- Regular left action of `MonoidAlgebra R G` on `G → R`:
`(leftActFun a φ) x = a.coeff.sum fun g c ↦ c * φ (g⁻¹ * x)`. Bundled explicitly rather than as
a global `Module` instance to avoid diamond conflicts on `G → R`. -/
public def leftActFun (a : _root_.MonoidAlgebra R G) (φ : G → R) : G → R :=
  fun x ↦ a.coeff.sum fun g c ↦ c * φ (g⁻¹ * x)

/-- Definitional evaluation formula for `PaperLib.MonoidAlgebra.leftActFun`. -/
public theorem leftActFun_def (a : _root_.MonoidAlgebra R G) (φ : G → R) (x : G) :
    leftActFun a φ x = a.coeff.sum fun g c ↦ c * φ (g⁻¹ * x) := by rfl

@[simp] public theorem leftActFun_zero (φ : G → R) :
    leftActFun (0 : _root_.MonoidAlgebra R G) φ = 0 := by
  ext x; simp [leftActFun_def]

@[simp] public theorem leftActFun_add (a b : _root_.MonoidAlgebra R G) (φ : G → R) :
    leftActFun (a + b) φ = leftActFun a φ + leftActFun b φ := by
  ext x; simp only [leftActFun_def, coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

@[simp] public theorem leftActFun_single (g : G) (c : R) (φ : G → R) (x : G) :
    leftActFun (single g c) φ x = c * φ (g⁻¹ * x) := by
  simp [leftActFun_def, Finsupp.sum_single_index]

@[simp] public theorem leftActFun_one (φ : G → R) :
    leftActFun (1 : _root_.MonoidAlgebra R G) φ = φ := by
  ext x; simp [one_def]

/-- `leftActFun` preserves finite sums in the algebra argument. -/
public theorem leftActFun_sum {ι : Type*} (s : Finset ι)
    (f : ι → _root_.MonoidAlgebra R G) (φ : G → R) :
    leftActFun (∑ i ∈ s, f i) φ = ∑ i ∈ s, leftActFun (f i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp] public theorem leftActFun_mul (a b : _root_.MonoidAlgebra R G) (φ : G → R) :
    leftActFun (a * b) φ = leftActFun a (leftActFun b φ) := by
  induction a using _root_.MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single g c =>
    induction b using _root_.MonoidAlgebra.induction_linear with
    | zero => ext x; simp [leftActFun_def]
    | add b₁ b₂ h₁ h₂ =>
      have hlin : ∀ ψ₁ ψ₂ : G → R, leftActFun (single g c) (ψ₁ + ψ₂) =
          leftActFun (single g c) ψ₁ + leftActFun (single g c) ψ₂ := fun ψ₁ ψ₂ ↦ by
        ext x; simp [mul_add]
      rw [mul_add, leftActFun_add, h₁, h₂, leftActFun_add, hlin]
    | single h d => ext x; simp [single_mul_single, mul_assoc]

end LeftActFun

section LeftActCommSemiring

open _root_.MonoidAlgebra

variable {R G : Type*} [CommSemiring R] [Group G]

@[simp] public theorem leftActFun_smul (r : R) (a : _root_.MonoidAlgebra R G) (φ : G → R) :
    leftActFun (r • a) φ = r • leftActFun a φ := by
  induction a using _root_.MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [smul_add, h₁, h₂]
  | single g c => ext x; simp [smul_single, mul_assoc]

/-- The regular left action of `a : R[G]` bundled as an `R`-linear endomorphism of `G → R`. -/
public def leftActLinearMap (a : _root_.MonoidAlgebra R G) : (G → R) →ₗ[R] (G → R) where
  toFun := leftActFun a
  map_add' φ ψ := by
    ext x; simp only [leftActFun_def, Pi.add_apply, mul_add]; exact Finsupp.sum_add
  map_smul' r φ := by
    ext x
    simp only [leftActFun_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring

/-- Evaluation of `PaperLib.MonoidAlgebra.leftActLinearMap`. -/
@[simp] public theorem leftActLinearMap_apply (a : _root_.MonoidAlgebra R G) (φ : G → R) :
    leftActLinearMap a φ = leftActFun a φ := by rfl

variable (R G) in
/-- The regular left representation `R[G] →ₐ[R] Module.End R (G → R)`. -/
public def leftActAlgHom : _root_.MonoidAlgebra R G →ₐ[R] Module.End R (G → R) where
  toFun := leftActLinearMap
  map_one' := LinearMap.ext leftActFun_one
  map_mul' a b := LinearMap.ext (leftActFun_mul a b)
  map_zero' := LinearMap.ext leftActFun_zero
  map_add' a b := LinearMap.ext (leftActFun_add a b)
  commutes' r := LinearMap.ext fun φ ↦ by
    ext x; change leftActFun (algebraMap R (_root_.MonoidAlgebra R G) r) φ x = r • φ x
    rw [Algebra.algebraMap_eq_smul_one, leftActFun_smul, leftActFun_one]; rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.leftActAlgHom`. -/
@[simp] public theorem leftActAlgHom_apply (a : _root_.MonoidAlgebra R G) (φ : G → R) :
    leftActAlgHom R G a φ = leftActFun a φ := by rfl

end LeftActCommSemiring

section LeftActField

open _root_.MonoidAlgebra

variable {k G : Type*} [Field k] [Group G]

/-- Regular left action of `groupAlgebraSubgroupAverage k H` on `φ : G → k`. -/
public theorem leftActFun_groupAlgebraSubgroupAverage (H : Subgroup G) [Fintype H]
    (φ : G → k) (x : G) :
    leftActFun (TauCeti.groupAlgebraSubgroupAverage k H) φ x =
      (Fintype.card H : k)⁻¹ * ∑ h : H, φ ((h : G) * x) := by
  rw [groupAlgebraSubgroupAverage_eq_sum, leftActFun_smul, Pi.smul_apply, smul_eq_mul,
    leftActFun_sum, Finset.sum_apply]
  congr 1; exact Fintype.sum_equiv (Equiv.inv H) _ _ fun h ↦ by simp

/-- Fixed vectors of `groupAlgebraSubgroupAverage k H` are precisely left `H`-invariant functions
(when `(Fintype.card H : k) ≠ 0`). -/
public theorem leftActFun_groupAlgebraSubgroupAverage_eq_self_iff (H : Subgroup G) [Fintype H]
    (hH : (Fintype.card H : k) ≠ 0) (φ : G → k) :
    leftActFun (TauCeti.groupAlgebraSubgroupAverage k H) φ = φ ↔
      ∀ h ∈ H, ∀ x : G, φ (h * x) = φ x := by
  refine ⟨fun hfix h hh x ↦ ?_, fun hinv ↦ ?_⟩
  · have hmul : leftActFun (single h⁻¹ (1 : k)) φ = φ := by
      calc leftActFun (single h⁻¹ (1 : k)) φ
          = leftActFun (single h⁻¹ (1 : k))
              (leftActFun (TauCeti.groupAlgebraSubgroupAverage k H) φ) := by rw [hfix]
        _ = leftActFun (single h⁻¹ (1 : k) * TauCeti.groupAlgebraSubgroupAverage k H) φ :=
            (leftActFun_mul _ _ _).symm
        _ = leftActFun (TauCeti.groupAlgebraSubgroupAverage k H) φ := by
            rw [TauCeti.single_mul_groupAlgebraSubgroupAverage k H ⟨h⁻¹, H.inv_mem hh⟩]
        _ = φ := hfix
    simpa using congrFun hmul x
  · ext x; rw [leftActFun_groupAlgebraSubgroupAverage]
    have hterm : ∀ h : H, φ ((h : G) * x) = φ x := fun h ↦ hinv h.1 h.2 x
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hH, one_mul]

/-- Over a finite group `G`, `groupAlgebraSubgroupAverage k ⊤` maps `φ` to its constant average. -/
public theorem leftActFun_groupAlgebraSubgroupAverage_top [Fintype G] [Fintype (⊤ : Subgroup G)]
    (φ : G → k) (x : G) :
    leftActFun (TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G)) φ x =
      (Fintype.card G : k)⁻¹ * ∑ g : G, φ g := by
  rw [leftActFun_groupAlgebraSubgroupAverage, Fintype.card_congr _root_.Subgroup.topEquiv.toEquiv]
  congr 1
  exact Fintype.sum_equiv (_root_.Subgroup.topEquiv.toEquiv.trans (Equiv.mulRight x)) _ _
    fun _ ↦ rfl

/-- Over a finite group `G` with `(|G| : k) ≠ 0`, `e_⊤` annihilates `φ` iff `∑ g : G, φ g = 0`. -/
public theorem leftActFun_groupAlgebraSubgroupAverage_top_eq_zero_iff [Fintype G]
    [Fintype (⊤ : Subgroup G)] (hG : (Fintype.card G : k) ≠ 0) (φ : G → k) :
    leftActFun (TauCeti.groupAlgebraSubgroupAverage k (⊤ : Subgroup G)) φ = 0 ↔
      ∑ g : G, φ g = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hsum ↦ by
    ext x; rw [leftActFun_groupAlgebraSubgroupAverage_top, hsum, mul_zero, Pi.zero_apply]⟩
  have h1 := congrFun hzero 1
  rw [leftActFun_groupAlgebraSubgroupAverage_top, Pi.zero_apply, mul_eq_zero] at h1
  exact h1.resolve_left (inv_ne_zero hG)

end LeftActField

/-! ### 6. Non-Vacuity and Sharpness Checks in `Equiv.Perm (Fin 3)` -/

section Witnesses

open _root_.MonoidAlgebra
open scoped PaperLib.SubgroupAverage

private lemma swap_notMem_alternatingGroup {i j : Fin 3} (hij : i ≠ j) :
    Equiv.swap i j ∉ alternatingGroup (Fin 3) := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hij]; decide

private lemma mem_zpowers_swap_iff {i j : Fin 3} (σ : Equiv.Perm (Fin 3)) :
    σ ∈ _root_.Subgroup.zpowers (Equiv.swap i j) → σ = 1 ∨ σ = Equiv.swap i j := by
  intro hσ; obtain ⟨n, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp hσ
  have hsq : (Equiv.swap i j) ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact Equiv.swap_mul_self i j
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [← two_mul, zpow_mul, hsq, one_zpow]
  · right; rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]

private lemma card_zpowers_swap {i j : Fin 3} (hij : i ≠ j) :
    Nat.card (_root_.Subgroup.zpowers (Equiv.swap i j)) = 2 := by
  have hsq : (Equiv.swap i j) ^ 2 = 1 := by rw [sq]; exact Equiv.swap_mul_self i j
  have hne : Equiv.swap i j ≠ 1 := fun h ↦ by
    have hji : j = i := by
      simpa [Equiv.swap_apply_left] using congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ i) h
    exact hij hji.symm
  rw [Nat.card_zpowers, orderOf_eq_prime hsq hne]

private lemma card_alternatingGroup_fin3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma alternating_mul_zpowers_swap_eq_univ {i j : Fin 3} (hij : i ≠ j) :
    ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) *
      ((_root_.Subgroup.zpowers (Equiv.swap i j) : Subgroup (Equiv.Perm (Fin 3))) :
        Set (Equiv.Perm (Fin 3))) = Set.univ := by
  have hdisj : alternatingGroup (Fin 3) ⊓ _root_.Subgroup.zpowers (Equiv.swap i j) = ⊥ := by
    rw [eq_bot_iff]; rintro σ ⟨hσA, hσS⟩
    rcases mem_zpowers_swap_iff σ hσS with rfl | rfl
    · exact _root_.Subgroup.mem_bot.mpr rfl
    · exact False.elim (swap_notMem_alternatingGroup hij hσA)
  have hmul := Subgroup.card_mul_mul_card_inf (alternatingGroup (Fin 3))
    (_root_.Subgroup.zpowers (Equiv.swap i j))
  rw [hdisj, _root_.Subgroup.card_bot, mul_one, card_alternatingGroup_fin3,
    card_zpowers_swap hij] at hmul
  have hcard_univ : (Set.univ : Set (Equiv.Perm (Fin 3))).ncard = 6 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [hcard_univ, ← Nat.card_coe_set_eq, hmul])

private lemma permFin3_swap_mul_swap_card_eq_four :
    Nat.card (((_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :
          Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) *
        ((_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) :
          Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))) = 4 := by
  have hdisj : _root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ⊓
      _root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) = ⊥ := by
    rw [eq_bot_iff]; rintro σ ⟨h1, h2⟩
    rcases mem_zpowers_swap_iff σ h1 with rfl | rfl
    · exact _root_.Subgroup.mem_bot.mpr rfl
    · rcases mem_zpowers_swap_iff _ h2 with h | h <;> exact absurd h (by decide)
  have hmul := Subgroup.card_mul_mul_card_inf
    (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
    (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2))
  rw [hdisj, _root_.Subgroup.card_bot, mul_one, card_zpowers_swap (by decide),
    card_zpowers_swap (by decide)] at hmul
  exact hmul

example :
    TauCeti.groupAlgebraSubgroupAverage ℂ (alternatingGroup (Fin 3)) *
        TauCeti.groupAlgebraSubgroupAverage ℂ (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) =
      TauCeti.groupAlgebraSubgroupAverage ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
  groupAlgebraSubgroupAverage_mul_eq_top ℂ _ _ (alternating_mul_zpowers_swap_eq_univ (by decide))
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

example :
    TauCeti.groupAlgebraSubgroupAverage ℂ (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) *
        TauCeti.groupAlgebraSubgroupAverage ℂ (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)) ≠
      TauCeti.groupAlgebraSubgroupAverage ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
  classical
  intro heq
  have h1 := congrArg (fun a : _root_.MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ a.coeff 1) heq
  rw [coeff_groupAlgebraSubgroupAverage_mul ℂ _ _
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    coeff_groupAlgebraSubgroupAverage_top] at h1
  have hmem : (1 : Equiv.Perm (Fin 3)) ∈
      ((_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :
          Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) *
        ((_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) :
          Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) :=
    Set.mem_mul.mpr ⟨1, _root_.Subgroup.one_mem _, 1, _root_.Subgroup.one_mem _, mul_one 1⟩
  simp only [hmem, ↓reduceIte, permFin3_swap_mul_swap_card_eq_four] at h1
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [hcard] at h1; norm_num at h1

example :
    conjAvgCentered ℂ (alternatingGroup (Fin 3)) ≠ 0 ∧
      conjAvgCentered ℂ (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ≠ 0 ∧
      conjAvgCentered ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 0 ∧
      conjAvgCentered ℂ (alternatingGroup (Fin 3)) *
        conjAvgCentered ℂ (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 0 := by
  have hAlt_lt : alternatingGroup (Fin 3) < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
    swap_notMem_alternatingGroup (show (0 : Fin 3) ≠ 1 by decide)
      (h ▸ _root_.Subgroup.mem_top _)
  have hSwap_lt : _root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) < ⊤ :=
    lt_top_iff_ne_top.mpr fun h ↦ by
    have hcard : Nat.card (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) =
        Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by rw [h]
    rw [card_zpowers_swap (by decide), _root_.Subgroup.card_top, Nat.card_eq_fintype_card] at hcard
    exact absurd hcard (by decide)
  refine ⟨conjAvgCentered_ne_zero_of_lt_top ℂ hAlt_lt,
    conjAvgCentered_ne_zero_of_lt_top ℂ hSwap_lt, conjAvgCentered_top ℂ, ?_⟩
  refine conjAvgCentered_mul_conjAvgCentered_eq_zero ℂ (fun g h ↦ ?_)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hg : ConjAct.toConjAct g • alternatingGroup (Fin 3) = alternatingGroup (Fin 3) :=
    _root_.Subgroup.Normal.conjAct (inferInstance : (alternatingGroup (Fin 3)).Normal) _
  have htrans : (ConjAct.toConjAct h • _root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :
      Subgroup (Equiv.Perm (Fin 3))) = _root_.Subgroup.zpowers (Equiv.swap (h 0) (h 1)) := by
    rw [Subgroup.conjAct_smul_eq_map_conj, MonoidHom.map_zpowers]
    congr 1
    refine Equiv.Perm.ext fun x ↦ ?_
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def]
    by_cases hx0 : x = h 0
    · subst hx0; simp
    · by_cases hx1 : x = h 1
      · subst hx1; simp
      · have h0' : h.symm x ≠ 0 := fun e ↦ hx0 (by simpa using congrArg h e)
        have h1' : h.symm x ≠ 1 := fun e ↦ hx1 (by simpa using congrArg h e)
        simp [Equiv.swap_apply_of_ne_of_ne, h0', h1', hx0, hx1]
  rw [hg, htrans]
  exact alternating_mul_zpowers_swap_eq_univ fun heq ↦ absurd (h.injective heq) (by decide)

end Witnesses

end MonoidAlgebra

end PaperLib
