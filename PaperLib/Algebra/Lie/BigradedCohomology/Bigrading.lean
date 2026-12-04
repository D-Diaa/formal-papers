/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.BigradedCohomology.TrivialWedge
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Hodge.Conjugation

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Bigraded Lie Algebras, Induced Cohomology Bigrading, and Conjugation Symmetry

This module defines `ℤ × ℤ`-bigraded Lie algebras (`IsBigradedLieAlgebra`) and
conjugation-compatible real bigraded complex Lie algebras (`IsRealBigradedLieAlgebra`), proves the
internal direct sum decompositions of scalar Chevalley–Eilenberg cochains and cohomology over
finite-dimensional bigraded Lie algebras over a field, establishes differential and wedge
compatibility, and develops induced conjugate-linear involutions equating conjugate Hodge
dimensions.

## Main declarations

* `LieAlgebra.TrivialCohomology.IsBigradedLieAlgebra`,
  `LieAlgebra.TrivialCohomology.IsRealBigradedLieAlgebra`: `ℤ × ℤ`-bigraded Lie algebras and
  conjugation-compatible real bigraded complex Lie algebras interfacing with
  `TauCeti.Hodge.Conjugation`.
* `LieAlgebra.TrivialCohomology.cochainBidegree`, `LieAlgebra.TrivialCohomology.bigradingProj`,
  `LieAlgebra.TrivialCohomology.cochainProj`,
  `LieAlgebra.TrivialCohomology.isInternal_cochainBidegree`: induced bigraded cochains, alternating
  bidegree projections, and internal direct sum decomposition.
* `LieAlgebra.TrivialCohomology.ceDiff_mem_cochainBidegree`,
  `LieAlgebra.TrivialCohomology.ceWedge_mem_cochainBidegree`,
  `LieAlgebra.TrivialCohomology.cochainProj_ceDiff`,
  `LieAlgebra.TrivialCohomology.cochainProj_ceWedge₁₁_of_mem_left`: compatibility of differentials
  and exterior products with bidegrees and projections.
* `LieAlgebra.TrivialCohomology.cocycle`, `LieAlgebra.TrivialCohomology.coboundary`,
  `LieAlgebra.TrivialCohomology.Cohomology`, `LieAlgebra.TrivialCohomology.cohomologySubspace`,
  `LieAlgebra.TrivialCohomology.isInternal_cohomologySubspace`,
  `LieAlgebra.TrivialCohomology.cohomologySubspace_succ_eq_bot_iff`,
  `LieAlgebra.TrivialCohomology.cohomologySubspace_one_eq_bot_iff`: bigraded cohomology and
  exactness criteria.
* `LieAlgebra.TrivialCohomology.cochainConj`, `LieAlgebra.TrivialCohomology.cochainConj_ceDiff`,
  `LieAlgebra.TrivialCohomology.cochainConj_ceWedge`,
  `LieAlgebra.TrivialCohomology.cochainProj_swap_of_cochainConj_eq`,
  `LieAlgebra.TrivialCohomology.cohomologyConj`,
  `LieAlgebra.TrivialCohomology.finrank_bigrading_swap`,
  `LieAlgebra.TrivialCohomology.finrank_cohomologySubspace_swap`: conjugation symmetry and equality
  of conjugate Hodge dimensions.
-/

public section

open AlternatingMap Fin

namespace LieAlgebra.TrivialCohomology

/-! ### Bigraded Lie algebras and induced bigradings on cochains -/

section Bigraded

variable (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- A `ℤ × ℤ`-bigrading on a Lie algebra `L` over `R`: an internal direct sum decomposition of `L`
whose Lie bracket adds bidegrees. -/
structure IsBigradedLieAlgebra (𝔤 : ℤ × ℤ → Submodule R L) : Prop where
  /-- The bidegree subspaces form an internal direct sum decomposition of `L`. -/
  isInternal : DirectSum.IsInternal 𝔤
  /-- The Lie bracket adds bidegrees. -/
  lie_mem : ∀ pq rs x y, x ∈ 𝔤 pq → y ∈ 𝔤 rs → ⁅x, y⁆ ∈ 𝔤 (pq + rs)

end Bigraded

section RealBigraded

/-- A `ℤ × ℤ`-bigraded complex Lie algebra equipped with a conjugate-linear Lie involution
`ω` exchanging bidegree `(p, q)` with `(q, p)`. -/
structure IsRealBigradedLieAlgebra {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (ω : TauCeti.Hodge.Conjugation L) (𝔤 : ℤ × ℤ → Submodule ℂ L) : Prop
    extends IsBigradedLieAlgebra ℂ 𝔤 where
  /-- The conjugation `ω` is a Lie conjugate-automorphism of `L`. -/
  map_lie : ∀ x y : L, ω.toEquiv ⁅x, y⁆ = ⁅ω.toEquiv x, ω.toEquiv y⁆
  /-- The conjugation `ω` maps bidegree `(p, q)` onto bidegree `(q, p)`. -/
  map_conj : ∀ pq : ℤ × ℤ, (𝔤 pq).map ω.toEquiv.toLinearMap = 𝔤 pq.swap

end RealBigraded

section BigradedCochains

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- The submodule of `n`-cochains of bidegree `pq : ℤ × ℤ` with respect to a bigrading `𝔤` on `L`:
those cochains vanishing on every homogeneous tuple whose total bidegree differs from `-pq`. -/
def cochainBidegree (𝔤 : ℤ × ℤ → Submodule R L) (n : ℕ) (pq : ℤ × ℤ) :
    Submodule R (Cochain R L n) where
  carrier := {φ | ∀ (d : Fin n → ℤ × ℤ) (v : Fin n → L),
    (∀ i, v i ∈ 𝔤 (d i)) → ∑ i, d i ≠ -pq → φ v = 0}
  zero_mem' := fun _ _ _ _ ↦ rfl
  add_mem' := fun {φ ψ} hφ hψ d v hv hd ↦ by
    simp [hφ d v hv hd, hψ d v hv hd]
  smul_mem' := fun c {φ} hφ d v hv hd ↦ by
    simp [hφ d v hv hd]

/-- Membership criterion for `cochainBidegree`. -/
@[simp]
theorem mem_cochainBidegree_iff {𝔤 : ℤ × ℤ → Submodule R L} {n : ℕ} {pq : ℤ × ℤ}
    {φ : Cochain R L n} :
    φ ∈ cochainBidegree 𝔤 n pq ↔
      ∀ (d : Fin n → ℤ × ℤ) (v : Fin n → L),
        (∀ i, v i ∈ 𝔤 (d i)) → ∑ i, d i ≠ -pq → φ v = 0 :=
  Iff.rfl

/-- The Chevalley–Eilenberg differential preserves cochain bidegrees. -/
theorem ceDiff_mem_cochainBidegree {𝔤 : ℤ × ℤ → Submodule R L}
    (h𝔤 : IsBigradedLieAlgebra R 𝔤) {n : ℕ} {pq : ℤ × ℤ} {φ : Cochain R L n}
    (hφ : φ ∈ cochainBidegree 𝔤 n pq) :
    ceDiff R L n φ ∈ cochainBidegree 𝔤 (n + 1) pq := by
  cases n with
  | zero =>
    rw [ceDiff_zero]
    exact zero_mem _
  | succ m =>
    intro d v hv hd
    rw [ceDiff_succ_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    set d' : Fin (m + 1) → ℤ × ℤ :=
      Matrix.vecCons (d i.castSucc + d j.succ) (j.removeNth (i.castSucc.removeNth d))
    have hv' : ∀ k : Fin (m + 1),
        Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v)) k ∈
          𝔤 (d' k) := by
      intro k
      refine Fin.cases ?_ ?_ k
      · exact h𝔤.lie_mem _ _ _ _ (hv i.castSucc) (hv j.succ)
      · intro k'
        simpa [d', Fin.removeNth] using hv _
    have hsum : ∑ k : Fin (m + 1), d' k = ∑ k : Fin (m + 2), d k := by
      have hrem1 : ∑ k : Fin (m + 1), i.castSucc.removeNth d k + d i.castSucc =
          ∑ k : Fin (m + 2), d k := by
        rw [add_comm]
        exact Fin.add_sum_removeNth i.castSucc d
      have hrem2 : ∑ k : Fin m, j.removeNth (i.castSucc.removeNth d) k +
          i.castSucc.removeNth d j = ∑ k : Fin (m + 1), i.castSucc.removeNth d k := by
        rw [add_comm]
        exact Fin.add_sum_removeNth j (i.castSucc.removeNth d)
      have hval : i.castSucc.removeNth d j = d j.succ := by
        simp only [Fin.removeNth, Fin.succAbove]
        have hlt : ¬ j.castSucc < i.castSucc := by
          simp only [Fin.castSucc_lt_castSucc_iff, not_lt]
          exact Finset.mem_Ici.mp hj
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
      rw [Fin.sum_univ_succ]
      change d i.castSucc + d j.succ + ∑ k : Fin m, j.removeNth (i.castSucc.removeNth d) k =
        ∑ k : Fin (m + 2), d k
      rw [← hrem1, ← hrem2, hval]
      abel
    have hzero : φ (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆
        (j.removeNth (i.castSucc.removeNth v))) = 0 :=
      hφ d' _ hv' (by rwa [hsum])
    rw [hzero, smul_zero]

/-- The exterior product `ceWedge` adds cochain bidegrees. -/
theorem ceWedge_mem_cochainBidegree {𝔤 : ℤ × ℤ → Submodule R L} {p q : ℕ}
    {pq₁ pq₂ : ℤ × ℤ} {α : Cochain R L p} {β : Cochain R L q}
    (hα : α ∈ cochainBidegree 𝔤 p pq₁) (hβ : β ∈ cochainBidegree 𝔤 q pq₂) :
    ceWedge (R := R) (L := L) p q α β ∈ cochainBidegree 𝔤 (p + q) (pq₁ + pq₂) := by
  intro d v hv hd
  rw [ceWedge_apply, AlternatingMap.domCoprod_apply, sum_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with
  | h σ =>
    rw [AlternatingMap.domCoprod.summand_mk'', smul_apply, MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply, AlternatingMap.coe_multilinearMap,
      AlternatingMap.coe_multilinearMap]
    set d₁ : Fin p → ℤ × ℤ := fun i ↦ d (finSumFinEquiv (σ (Sum.inl i)))
    set d₂ : Fin q → ℤ × ℤ := fun j ↦ d (finSumFinEquiv (σ (Sum.inr j)))
    have hsum : ∑ i, d₁ i + ∑ j, d₂ j = ∑ k, d k := by
      have h1 : ∑ i, d₁ i + ∑ j, d₂ j =
          ∑ x : Fin p ⊕ Fin q, d (finSumFinEquiv (σ x)) :=
        (Fintype.sum_sum_type (fun x : Fin p ⊕ Fin q ↦ d (finSumFinEquiv (σ x)))).symm
      rw [h1]
      exact Fintype.sum_equiv (σ.trans finSumFinEquiv) _ _ fun _ ↦ rfl
    have hcases : ∑ i, d₁ i ≠ -pq₁ ∨ ∑ j, d₂ j ≠ -pq₂ := by
      by_contra hboth
      push Not at hboth
      apply hd
      rw [← hsum, hboth.1, hboth.2, neg_add]
    rcases hcases with h1 | h2
    · have h0 := hα d₁ (fun i ↦ v (finSumFinEquiv (σ (Sum.inl i)))) (fun i ↦ hv _) h1
      simp only [Function.comp_apply, h0, TensorProduct.zero_tmul, smul_zero, _root_.map_zero]
    · have h0 := hβ d₂ (fun j ↦ v (finSumFinEquiv (σ (Sum.inr j)))) (fun j ↦ hv _) h2
      simp only [Function.comp_apply, h0, TensorProduct.tmul_zero, smul_zero, _root_.map_zero]

/-- The explicit `(1, 1)` wedge product adds cochain bidegrees. -/
theorem ceWedge₁₁_mem_cochainBidegree {𝔤 : ℤ × ℤ → Submodule R L}
    {pq₁ pq₂ : ℤ × ℤ} {α β : Cochain R L 1}
    (hα : α ∈ cochainBidegree 𝔤 1 pq₁) (hβ : β ∈ cochainBidegree 𝔤 1 pq₂) :
    ceWedge₁₁ (R := R) (L := L) α β ∈ cochainBidegree 𝔤 2 (pq₁ + pq₂) := by
  rw [← ceWedge_one_one_eq]
  exact ceWedge_mem_cochainBidegree hα hβ

/-- The explicit `(1, 2)` wedge product adds cochain bidegrees. -/
theorem ceWedge₁₂_mem_cochainBidegree {𝔤 : ℤ × ℤ → Submodule R L}
    {pq₁ pq₂ : ℤ × ℤ} {α : Cochain R L 1} {ω : Cochain R L 2}
    (hα : α ∈ cochainBidegree 𝔤 1 pq₁) (hω : ω ∈ cochainBidegree 𝔤 2 pq₂) :
    ceWedge₁₂ (R := R) (L := L) α ω ∈ cochainBidegree 𝔤 3 (pq₁ + pq₂) := by
  intro d v hv hd
  have hv' : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv', ceWedge₁₂_apply]
  have hsum : d 0 + d 1 + d 2 ≠ -(pq₁ + pq₂) := by
    simpa [Fin.sum_univ_three] using hd
  have hterm : ∀ (a b c : Fin 3), d a + d b + d c ≠ -(pq₁ + pq₂) →
      α ![v a] * ω ![v b, v c] = 0 := by
    intro a b c habc
    by_cases ha : d a = -pq₁
    · have hbc : ∑ i : Fin 2, (![d b, d c] : Fin 2 → ℤ × ℤ) i ≠ -pq₂ := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        intro heq
        apply habc
        rw [ha, add_assoc, heq, neg_add]
      have hω0 : ω ![v b, v c] = 0 := hω ![d b, d c] ![v b, v c]
        (fun i ↦ by fin_cases i <;> simpa using hv _) hbc
      rw [hω0, mul_zero]
    · have ha' : ∑ i : Fin 1, (![d a] : Fin 1 → ℤ × ℤ) i ≠ -pq₁ := by
        simpa [Fin.sum_univ_one] using ha
      have hα0 : α ![v a] = 0 := hα ![d a] ![v a]
        (fun i ↦ by fin_cases i; simpa using hv a) ha'
      rw [hα0, zero_mul]
  rw [hterm 0 1 2 hsum, hterm 1 0 2 (by convert hsum using 1; abel),
    hterm 2 0 1 (by convert hsum using 1; abel)]
  ring

end BigradedCochains

/-! ### Internal direct sum decomposition of bigraded cochains and cohomology -/

section BigradedDecomposition

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]

/-- In a finite-dimensional vector space over a field, any internal direct sum of subspaces has
only finitely many nonzero summands. -/
theorem finite_support_of_isInternal [FiniteDimensional K L] {ι : Type*} [DecidableEq ι]
    {A : ι → Submodule K L} (hA : DirectSum.IsInternal A) :
    Set.Finite {i : ι | A i ≠ ⊥} := by
  classical
  have hfin : Finite {i : ι // A i ≠ ⊥} := by
    let pick : {i : ι // A i ≠ ⊥} → L := fun i ↦
      Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot i.2)
    have hpick_mem (i : {i : ι // A i ≠ ⊥}) : pick i ∈ A i.1 :=
      (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot i.2)).1
    have hpick_ne (i : {i : ι // A i ≠ ⊥}) : pick i ≠ 0 :=
      (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot i.2)).2
    have hli : LinearIndependent K pick := by
      have hind := hA.submodule_iSupIndep
      have hind' : iSupIndep (fun i : {i : ι // A i ≠ ⊥} ↦ A i.1) :=
        hind.comp Subtype.val_injective
      exact hind'.linearIndependent _ (fun i ↦ hpick_mem i) hpick_ne
    exact hli.finite
  exact Set.finite_coe_iff.mp hfin

/-- Internal direct-sum criterion from a family of linear projections summing to the identity on a
finite set and acting as Kronecker deltas on the summands. -/
theorem isInternal_of_proj {M : Type*} [AddCommGroup M] [Module K M]
    {A : ℤ × ℤ → Submodule K M} (P : ℤ × ℤ → M →ₗ[K] M)
    (S : Finset (ℤ × ℤ))
    (hmem : ∀ pq x, P pq x ∈ A pq)
    (hsame : ∀ pq {x}, x ∈ A pq → P pq x = x)
    (hne : ∀ {pq rs}, rs ≠ pq → ∀ {x}, x ∈ A rs → P pq x = 0)
    (hsum : ∀ x, ∑ pq ∈ S, P pq x = x) :
    DirectSum.IsInternal A := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_iff_forall_dfinsupp]
    intro pq x v hv
    have hproj := congrArg (P pq) hv
    rw [hsame pq x.2] at hproj
    have hzero : P pq (DFinsupp.lsum ℕ (fun i ↦ (A i).subtype) (DFinsupp.erase pq v)) = 0 := by
      classical
      rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun rs hrs ↦ ?_
      have hrs_ne : rs ≠ pq := fun heq ↦ by
        rw [DFinsupp.mem_support_toFun, heq, DFinsupp.erase_same] at hrs
        exact hrs rfl
      exact hne hrs_ne (DFinsupp.erase pq v rs).2
    rw [hzero] at hproj
    exact Subtype.ext hproj.symm
  · rw [eq_top_iff]
    intro x _
    rw [← hsum x]
    exact Submodule.sum_mem _ fun pq _ ↦ Submodule.mem_iSup_of_mem pq (hmem pq x)

/-- The linear projection of `L` onto the `pq`-component of an internal direct sum `𝔤`. -/
noncomputable def bigradingProj {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) (pq : ℤ × ℤ) : L →ₗ[K] L :=
  (𝔤 pq).subtype ∘ₗ DirectSum.component K (ℤ × ℤ) (fun d ↦ 𝔤 d) pq ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔤) h𝔤).symm.toLinearMap

/-- Applying `bigradingProj` lands in `𝔤 pq`. -/
theorem bigradingProj_mem {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) (pq : ℤ × ℤ) (x : L) :
    bigradingProj h𝔤 pq x ∈ 𝔤 pq :=
  ((LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔤) h𝔤).symm x pq).2

/-- On `𝔤 pq`, the `pq`-projection acts as the identity. -/
@[simp]
theorem bigradingProj_of_mem {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {pq : ℤ × ℤ} {x : L} (hx : x ∈ 𝔤 pq) :
    bigradingProj h𝔤 pq x = x := by
  change (((LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔤) h𝔤).symm x pq : 𝔤 pq) : L) = x
  rw [DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem h𝔤 hx]

/-- On `𝔤 rs` with `rs ≠ pq`, the `pq`-projection vanishes. -/
theorem bigradingProj_of_mem_ne {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {pq rs : ℤ × ℤ} (hne : rs ≠ pq) {x : L} (hx : x ∈ 𝔤 rs) :
    bigradingProj h𝔤 pq x = 0 := by
  change (((LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔤) h𝔤).symm x pq : 𝔤 pq) : L) = 0
  rw [DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem_ne h𝔤 hne hx, ZeroMemClass.coe_zero]

/-- On a finite support set containing all nonzero summands of `𝔤`, the projections sum to the
identity on `L`. -/
theorem sum_bigradingProj_eq_self {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {S : Finset (ℤ × ℤ)} (hS : ∀ pq, 𝔤 pq ≠ ⊥ → pq ∈ S) (x : L) :
    ∑ pq ∈ S, bigradingProj h𝔤 pq x = x := by
  classical
  set y := (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔤) h𝔤).symm x
  have hxy : DirectSum.coeLinearMap 𝔤 y = x :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔤) h𝔤).apply_symm_apply x
  have hsupp : y.support ⊆ S := by
    intro pq hpq
    rw [DFinsupp.mem_support_toFun] at hpq
    apply hS
    intro hbot
    apply hpq
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    exact (Submodule.mem_bot K).mp (hbot ▸ (y pq).2)
  have hcoe : DirectSum.coeLinearMap 𝔤 y = ∑ pq ∈ y.support, ((y pq : 𝔤 pq) : L) := by
    rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  have hproj : ∀ pq : ℤ × ℤ, bigradingProj h𝔤 pq x = ((y pq : 𝔤 pq) : L) := fun _ ↦ rfl
  conv_rhs => rw [← hxy, hcoe]
  simp_rw [hproj]
  symm
  refine Finset.sum_subset hsupp fun pq _ hpq ↦ ?_
  have hy0 : y pq = 0 := DFinsupp.notMem_support_iff.mp hpq
  rw [hy0, ZeroMemClass.coe_zero]

/-- Summing a cochain evaluated on bidegree projections over a permutation-invariant finite set of
degree tuples yields an alternating map. -/
private noncomputable def sumProjAlternating {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {n : ℕ} (T : Finset (Fin n → ℤ × ℤ))
    (hT : ∀ (d : Fin n → ℤ × ℤ) (i j : Fin n), d ∈ T → d ∘ Equiv.swap i j ∈ T)
    (φ : Cochain K L n) : Cochain K L n where
  toMultilinearMap :=
    ∑ d ∈ T, φ.toMultilinearMap.compLinearMap (fun i ↦ bigradingProj h𝔤 (d i))
  map_eq_zero_of_eq' := fun v i j hv hij ↦ by
    classical
    change (∑ d ∈ T, φ.toMultilinearMap.compLinearMap (fun k ↦ bigradingProj h𝔤 (d k))) v = 0
    rw [sum_apply]
    simp only [MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap]
    refine Finset.sum_involution (fun d _ ↦ d ∘ Equiv.swap i j) ?_ ?_ ?_ ?_
    · intro d _
      set w : Fin n → L := fun k ↦ bigradingProj h𝔤 (d k) (v k)
      have hw : (fun k ↦ bigradingProj h𝔤 ((d ∘ Equiv.swap i j) k) (v k)) =
          w ∘ Equiv.swap i j := by
        ext k
        simp only [Function.comp_apply, w]
        rcases eq_or_ne k i with rfl | hki
        · simp [hv]
        rcases eq_or_ne k j with rfl | hkj
        · simp [hv]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [hw, add_comm]
      exact φ.map_swap_add w hij
    · intro d _ hzero hfixed
      apply hzero
      have hdij : d i = d j := by
        have := congrFun hfixed i
        simpa using this.symm
      exact φ.map_eq_zero_of_eq (fun k ↦ bigradingProj h𝔤 (d k) (v k))
        (by rw [hdij, hv]) hij
    · intro d hd
      exact hT d i j hd
    · intro d _
      funext k
      simp [Function.comp_apply]

private theorem sumProjAlternating_apply {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {n : ℕ} (T : Finset (Fin n → ℤ × ℤ))
    (hT : ∀ (d : Fin n → ℤ × ℤ) (i j : Fin n), d ∈ T → d ∘ Equiv.swap i j ∈ T)
    (φ : Cochain K L n) (v : Fin n → L) :
    sumProjAlternating h𝔤 T hT φ v =
      ∑ d ∈ T, φ (fun i ↦ bigradingProj h𝔤 (d i) (v i)) := by
  change (∑ d ∈ T, φ.toMultilinearMap.compLinearMap (fun i ↦ bigradingProj h𝔤 (d i))) v = _
  rw [sum_apply]
  rfl

/-- The finite support of a bigrading `𝔤` on a finite-dimensional space `L`. -/
noncomputable def bigradingSupport [FiniteDimensional K L]
    {𝔤 : ℤ × ℤ → Submodule K L} (h𝔤 : DirectSum.IsInternal 𝔤) : Finset (ℤ × ℤ) :=
  (finite_support_of_isInternal h𝔤).toFinset

/-- Any nonzero summand of `𝔤` belongs to `bigradingSupport h𝔤`. -/
theorem mem_bigradingSupport_iff [FiniteDimensional K L]
    {𝔤 : ℤ × ℤ → Submodule K L} (h𝔤 : DirectSum.IsInternal 𝔤) {pq : ℤ × ℤ} :
    pq ∈ bigradingSupport h𝔤 ↔ 𝔤 pq ≠ ⊥ :=
  (finite_support_of_isInternal h𝔤).mem_toFinset

/-- The projection of an `n`-cochain onto its `(p, q)`-bidegree component, defined over any
finite-dimensional bigraded Lie algebra. -/
noncomputable def cochainProj [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) (n : ℕ) (pq : ℤ × ℤ) :
    Cochain K L n →ₗ[K] Cochain K L n where
  toFun φ :=
    sumProjAlternating h𝔤
      ((Fintype.piFinset fun _ : Fin n ↦ bigradingSupport h𝔤).filter fun d ↦ ∑ i, d i = -pq)
      (fun d i j hd ↦ by
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd ⊢
        refine ⟨fun k ↦ hd.1 _, ?_⟩
        change ∑ k, d (Equiv.swap i j k) = -pq
        rw [Equiv.sum_comp (Equiv.swap i j) d, hd.2])
      φ
  map_add' φ ψ := by
    ext v
    simp [sumProjAlternating_apply, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext v
    simp only [sumProjAlternating_apply, smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]

/-- Evaluation of `cochainProj` on a homogeneous tuple `v` with `v i ∈ 𝔤 (d i)`: it equals `φ v`
when `∑ i, d i = -pq` and `0` otherwise. -/
theorem cochainProj_apply_of_mem [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {n : ℕ} (pq : ℤ × ℤ) (φ : Cochain K L n)
    {d : Fin n → ℤ × ℤ} {v : Fin n → L} (hv : ∀ i, v i ∈ 𝔤 (d i)) :
    cochainProj h𝔤 n pq φ v = if ∑ i, d i = -pq then φ v else 0 := by
  classical
  simp only [cochainProj, LinearMap.coe_mk, AddHom.coe_mk, sumProjAlternating_apply]
  by_cases hzero : ∃ i, v i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hφ0 : φ v = 0 := φ.map_coord_zero i₀ hi₀
    have hsum0 :
        ∑ e ∈ (Fintype.piFinset fun _ : Fin n ↦ bigradingSupport h𝔤).filter
          (fun e ↦ ∑ i, e i = -pq), φ (fun i ↦ bigradingProj h𝔤 (e i) (v i)) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      exact φ.map_coord_zero i₀ (by rw [hi₀, _root_.map_zero])
    rw [hsum0, hφ0, ite_self]
  · push Not at hzero
    have hd_mem : d ∈ Fintype.piFinset fun _ : Fin n ↦ bigradingSupport h𝔤 := by
      rw [Fintype.mem_piFinset]
      intro i
      refine (mem_bigradingSupport_iff h𝔤).mpr fun hbot ↦ hzero i ?_
      exact (Submodule.mem_bot K).mp (hbot ▸ hv i)
    have hterm_ne : ∀ e : Fin n → ℤ × ℤ, e ≠ d →
        φ (fun i ↦ bigradingProj h𝔤 (e i) (v i)) = 0 := by
      intro e he
      obtain ⟨i₀, hi₀⟩ : ∃ i, e i ≠ d i := Function.ne_iff.mp he
      exact φ.map_coord_zero i₀ (bigradingProj_of_mem_ne h𝔤 hi₀.symm (hv i₀))
    have hterm_eq : (fun i ↦ bigradingProj h𝔤 (d i) (v i)) = v := by
      ext i
      exact bigradingProj_of_mem h𝔤 (hv i)
    split_ifs with hsum
    · rw [Finset.sum_eq_single d (fun e _ he ↦ hterm_ne e he) (fun hd_not ↦ by
        exfalso
        exact hd_not (Finset.mem_filter.mpr ⟨hd_mem, hsum⟩))]
      rw [hterm_eq]
    · refine Finset.sum_eq_zero fun e he ↦ ?_
      apply hterm_ne e
      intro hed
      subst hed
      exact hsum (Finset.mem_filter.mp he).2

/-- The image of `cochainProj h𝔤 n pq` lies in `cochainBidegree 𝔤 n pq`. -/
theorem cochainProj_mem [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) (n : ℕ) (pq : ℤ × ℤ) (φ : Cochain K L n) :
    cochainProj h𝔤 n pq φ ∈ cochainBidegree 𝔤 n pq := by
  intro d v hv hd
  rw [cochainProj_apply_of_mem h𝔤 pq φ hv, ite_eq_right_iff.mpr fun h ↦ absurd h hd]

/-- On a cochain of bidegree `pq`, `cochainProj` for `pq` is the identity. -/
theorem cochainProj_of_mem [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {n : ℕ} {pq : ℤ × ℤ} {φ : Cochain K L n}
    (hφ : φ ∈ cochainBidegree 𝔤 n pq) :
    cochainProj h𝔤 n pq φ = φ := by
  classical
  ext v
  have hdecomp : ∀ i, v i = ∑ c ∈ bigradingSupport h𝔤, bigradingProj h𝔤 c (v i) := fun i ↦
    (sum_bigradingProj_eq_self h𝔤 (fun c hc ↦ (mem_bigradingSupport_iff h𝔤).mpr hc) (v i)).symm
  have expand (ψ : Cochain K L n) :
      ψ v = ∑ d ∈ Fintype.piFinset (fun _ : Fin n ↦ bigradingSupport h𝔤),
        ψ (fun i ↦ bigradingProj h𝔤 (d i) (v i)) := by
    conv_lhs => rw [show v = fun i ↦ ∑ c ∈ bigradingSupport h𝔤, bigradingProj h𝔤 c (v i) from
      funext hdecomp]
    exact ψ.toMultilinearMap.map_sum_finset (fun i c ↦ bigradingProj h𝔤 c (v i))
      (fun _ ↦ bigradingSupport h𝔤)
  rw [expand (cochainProj h𝔤 n pq φ), expand φ]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [cochainProj_apply_of_mem h𝔤 pq φ (fun i ↦ bigradingProj_mem h𝔤 (d i) (v i))]
  split_ifs with hd
  · rfl
  · exact (hφ d _ (fun i ↦ bigradingProj_mem h𝔤 (d i) (v i)) hd).symm

/-- On a cochain of bidegree `rs ≠ pq`, `cochainProj` for `pq` vanishes. -/
theorem cochainProj_of_mem_ne [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {n : ℕ} {pq rs : ℤ × ℤ} (hne : rs ≠ pq) {φ : Cochain K L n}
    (hφ : φ ∈ cochainBidegree 𝔤 n rs) :
    cochainProj h𝔤 n pq φ = 0 := by
  classical
  ext v
  have hdecomp : ∀ i, v i = ∑ c ∈ bigradingSupport h𝔤, bigradingProj h𝔤 c (v i) := fun i ↦
    (sum_bigradingProj_eq_self h𝔤 (fun c hc ↦ (mem_bigradingSupport_iff h𝔤).mpr hc) (v i)).symm
  change (cochainProj h𝔤 n pq φ).toMultilinearMap v = 0
  conv_lhs =>
    rw [show v = fun i ↦ ∑ c ∈ bigradingSupport h𝔤, bigradingProj h𝔤 c (v i) from funext hdecomp]
  rw [(cochainProj h𝔤 n pq φ).toMultilinearMap.map_sum_finset
    (fun i c ↦ bigradingProj h𝔤 c (v i)) (fun _ ↦ bigradingSupport h𝔤)]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  change cochainProj h𝔤 n pq φ (fun i ↦ bigradingProj h𝔤 (d i) (v i)) = 0
  rw [cochainProj_apply_of_mem h𝔤 pq φ (fun i ↦ bigradingProj_mem h𝔤 (d i) (v i))]
  split_ifs with hd
  · refine hφ d _ (fun i ↦ bigradingProj_mem h𝔤 (d i) (v i)) ?_
    rw [hd]
    exact neg_inj.not.mpr hne.symm
  · rfl

/-- The finite set of bidegrees that can support nonzero `n`-cochains. -/
noncomputable def cochainBidegreeSupport [FiniteDimensional K L]
    {𝔤 : ℤ × ℤ → Submodule K L} (h𝔤 : DirectSum.IsInternal 𝔤) (n : ℕ) : Finset (ℤ × ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ bigradingSupport h𝔤).image fun d ↦ -(∑ i, d i)

/-- Every `n`-cochain is the finite sum of its bidegree projections over the finite support. -/
theorem sum_cochainProj_eq_self [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) (n : ℕ) (φ : Cochain K L n) :
    ∑ pq ∈ cochainBidegreeSupport h𝔤 n, cochainProj h𝔤 n pq φ = φ := by
  classical
  ext v
  have hdecomp : ∀ i, v i = ∑ c ∈ bigradingSupport h𝔤, bigradingProj h𝔤 c (v i) := fun i ↦
    (sum_bigradingProj_eq_self h𝔤 (fun c hc ↦ (mem_bigradingSupport_iff h𝔤).mpr hc) (v i)).symm
  have hexp : φ v = ∑ d ∈ Fintype.piFinset (fun _ : Fin n ↦ bigradingSupport h𝔤),
      φ (fun i ↦ bigradingProj h𝔤 (d i) (v i)) := by
    conv_lhs => rw [show v = fun i ↦ ∑ c ∈ bigradingSupport h𝔤, bigradingProj h𝔤 c (v i) from
      funext hdecomp]
    exact φ.toMultilinearMap.map_sum_finset (fun i c ↦ bigradingProj h𝔤 c (v i))
      (fun _ ↦ bigradingSupport h𝔤)
  rw [sum_apply, hexp]
  simp only [cochainProj, LinearMap.coe_mk, AddHom.coe_mk, sumProjAlternating_apply]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := Fintype.piFinset fun _ : Fin n ↦ bigradingSupport h𝔤)
    (t := cochainBidegreeSupport h𝔤 n)
    (g := fun d : Fin n → ℤ × ℤ ↦ -(∑ i, d i))
    (f := fun d ↦ φ (fun i ↦ bigradingProj h𝔤 (d i) (v i)))
    (fun d hd ↦ Finset.mem_image_of_mem _ hd)
  rw [← hpart]
  refine Finset.sum_congr rfl fun pq _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp only [Finset.mem_filter, neg_eq_iff_eq_neg]

/-- **Internal direct sum decomposition of `n`-cochains**: for any finite-dimensional bigraded Lie
algebra over a field, `C^n(L, K) = ⨁_{p,q} C^n_{p,q}(L, K)`. -/
theorem isInternal_cochainBidegree [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) (n : ℕ) :
    DirectSum.IsInternal (cochainBidegree 𝔤 n) :=
  isInternal_of_proj (cochainProj h𝔤 n) (cochainBidegreeSupport h𝔤 n)
    (cochainProj_mem h𝔤 n) (fun _ _ h ↦ cochainProj_of_mem h𝔤 h)
    (fun hne _ h ↦ cochainProj_of_mem_ne h𝔤 hne h) (sum_cochainProj_eq_self h𝔤 n)

/-- The set of bidegrees with nonzero `n`-cochains is finite for finite-dimensional `L`. -/
theorem finite_support_cochainBidegree [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) (n : ℕ) :
    Set.Finite {pq : ℤ × ℤ | cochainBidegree 𝔤 n pq ≠ ⊥} := by
  refine (cochainBidegreeSupport h𝔤 n).finite_toSet.subset fun pq hpq ↦ ?_
  by_contra hnot
  apply hpq
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  have hsum := sum_cochainProj_eq_self h𝔤 n φ
  have hzero : ∑ rs ∈ cochainBidegreeSupport h𝔤 n, cochainProj h𝔤 n rs φ = 0 := by
    refine Finset.sum_eq_zero fun rs hrs ↦ ?_
    have hne : pq ≠ rs := fun heq ↦ hnot (heq ▸ hrs)
    exact cochainProj_of_mem_ne h𝔤 hne hφ
  rw [hzero] at hsum
  exact hsum.symm

/-- Every `cochainProj` outside `cochainBidegreeSupport` vanishes identically. -/
private theorem cochainProj_eq_zero_of_not_mem [FiniteDimensional K L]
    {𝔤 : ℤ × ℤ → Submodule K L} (h𝔤 : DirectSum.IsInternal 𝔤) {n : ℕ} {pq : ℤ × ℤ}
    (hpq : pq ∉ cochainBidegreeSupport h𝔤 n) (φ : Cochain K L n) :
    cochainProj h𝔤 n pq φ = 0 := by
  have hmem := cochainProj_mem h𝔤 n pq φ
  have hsum := sum_cochainProj_eq_self h𝔤 n (cochainProj h𝔤 n pq φ)
  have hzero : ∑ rs ∈ cochainBidegreeSupport h𝔤 n,
      cochainProj h𝔤 n rs (cochainProj h𝔤 n pq φ) = 0 := by
    refine Finset.sum_eq_zero fun rs hrs ↦ ?_
    have hne : pq ≠ rs := fun heq ↦ hpq (heq ▸ hrs)
    exact cochainProj_of_mem_ne h𝔤 hne hmem
  rw [hzero] at hsum
  exact hsum.symm

/-- The bidegree projections commute with the Chevalley–Eilenberg differential. -/
theorem cochainProj_ceDiff [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : IsBigradedLieAlgebra K 𝔤) (n : ℕ) (pq : ℤ × ℤ) (φ : Cochain K L n) :
    cochainProj h𝔤.isInternal (n + 1) pq (ceDiff K L n φ) =
      ceDiff K L n (cochainProj h𝔤.isInternal n pq φ) := by
  conv_lhs => rw [← sum_cochainProj_eq_self h𝔤.isInternal n φ]
  rw [map_sum, map_sum]
  by_cases hpq : pq ∈ cochainBidegreeSupport h𝔤.isInternal n
  · rw [Finset.sum_eq_single pq]
    · exact cochainProj_of_mem h𝔤.isInternal
        (ceDiff_mem_cochainBidegree h𝔤 (cochainProj_mem h𝔤.isInternal n pq φ))
    · intro rs _ hrs
      exact cochainProj_of_mem_ne h𝔤.isInternal hrs
        (ceDiff_mem_cochainBidegree h𝔤 (cochainProj_mem h𝔤.isInternal n rs φ))
    · intro hnot
      exact absurd hpq hnot
  · rw [cochainProj_eq_zero_of_not_mem h𝔤.isInternal hpq φ, _root_.map_zero]
    refine Finset.sum_eq_zero fun rs hrs ↦ ?_
    have hne : rs ≠ pq := fun heq ↦ hpq (heq ▸ hrs)
    exact cochainProj_of_mem_ne h𝔤.isInternal hne
      (ceDiff_mem_cochainBidegree h𝔤 (cochainProj_mem h𝔤.isInternal n rs φ))

/-- Projecting `x ∧ y` onto bidegree `(s, t)` when `x` is homogeneous of bidegree `(p, q)` extracts
`x ∧ P_{(s - p, t - q)} y`. -/
theorem cochainProj_ceWedge₁₁_of_mem_left [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {pq st : ℤ × ℤ} {x y : Cochain K L 1}
    (hx : x ∈ cochainBidegree 𝔤 1 pq) :
    cochainProj h𝔤 2 st (ceWedge₁₁ x y) =
      ceWedge₁₁ x (cochainProj h𝔤 1 (st - pq) y) := by
  conv_lhs => rw [← sum_cochainProj_eq_self h𝔤 1 y]
  rw [map_sum, map_sum]
  by_cases hmem : st - pq ∈ cochainBidegreeSupport h𝔤 1
  · rw [Finset.sum_eq_single (st - pq)]
    · have hbd : ceWedge₁₁ x (cochainProj h𝔤 1 (st - pq) y) ∈ cochainBidegree 𝔤 2 st := by
        simpa [add_sub_cancel] using
          ceWedge₁₁_mem_cochainBidegree hx (cochainProj_mem h𝔤 1 (st - pq) y)
      exact cochainProj_of_mem h𝔤 hbd
    · intro rs _ hrs
      have hne : pq + rs ≠ st := fun heq ↦ hrs (eq_sub_of_add_eq' heq)
      exact cochainProj_of_mem_ne h𝔤 hne
        (ceWedge₁₁_mem_cochainBidegree hx (cochainProj_mem h𝔤 1 rs y))
    · intro hnot
      exact absurd hmem hnot
  · rw [cochainProj_eq_zero_of_not_mem h𝔤 hmem y, _root_.map_zero]
    refine Finset.sum_eq_zero fun rs hrs ↦ ?_
    have hne : pq + rs ≠ st := fun heq ↦ hmem ((eq_sub_of_add_eq' heq) ▸ hrs)
    exact cochainProj_of_mem_ne h𝔤 hne
      (ceWedge₁₁_mem_cochainBidegree hx (cochainProj_mem h𝔤 1 rs y))

/-! ### Bigraded Chevalley–Eilenberg cohomology -/

variable (K L)

/-- The `n`-cocycles of `L` with trivial coefficients `K`. -/
def cocycle (n : ℕ) : Submodule K (Cochain K L n) :=
  LinearMap.ker (ceDiff K L n)

/-- The `n`-coboundaries of `L` with trivial coefficients `K`, viewed as a submodule of
`cocycle K L n`. -/
def coboundary : (n : ℕ) → Submodule K (cocycle K L n)
  | 0 => ⊥
  | m + 1 =>
    LinearMap.range ((ceDiff K L m).codRestrict (cocycle K L (m + 1)) fun ω ↦ by
      rw [cocycle, LinearMap.mem_ker, ceDiff_ceDiff])

/-- The `n`-th Chevalley–Eilenberg cohomology of `L` with trivial coefficients `K`. -/
abbrev Cohomology (n : ℕ) := cocycle K L n ⧸ coboundary K L n

/-- The canonical quotient map from `n`-cocycles to `Cohomology K L n`. -/
def cohomologyMk (n : ℕ) : cocycle K L n →ₗ[K] Cohomology K L n :=
  (coboundary K L n).mkQ

variable {K L}

/-- Membership characterization for `cocycle`. -/
@[simp]
theorem mem_cocycle_iff {n : ℕ} {φ : Cochain K L n} :
    φ ∈ cocycle K L n ↔ ceDiff K L n φ = 0 :=
  Iff.rfl

/-- Kernel characterization for `cohomologyMk`: a `(m + 1)`-cocycle maps to `0` in cohomology
iff it is the differential of an `m`-cochain. -/
theorem cohomologyMk_eq_zero_iff {m : ℕ} {z : cocycle K L (m + 1)} :
    cohomologyMk K L (m + 1) z = 0 ↔ ∃ η : Cochain K L m, ceDiff K L m η = z.1 := by
  rw [cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, coboundary,
    LinearMap.mem_range]
  constructor
  · rintro ⟨η, hη⟩
    exact ⟨η, congrArg Subtype.val hη⟩
  · rintro ⟨η, hη⟩
    exact ⟨η, Subtype.ext hη⟩

/-- In degree `1`, every coboundary is zero (`d₀ = 0` for trivial coefficients). -/
@[simp]
theorem coboundary_one_eq_bot : coboundary K L 1 = ⊥ :=
  eq_bot_iff.mpr fun z hz ↦ (Submodule.mem_bot K).mpr <| by
    rw [coboundary, LinearMap.mem_range] at hz
    obtain ⟨η, hη⟩ := hz
    exact Subtype.ext (by simpa [ceDiff_zero] using (congrArg Subtype.val hη).symm)

/-- The `n`-cocycles of bidegree `pq`. -/
def cocycleBidegree (𝔤 : ℤ × ℤ → Submodule K L) (n : ℕ) (pq : ℤ × ℤ) :
    Submodule K (Cochain K L n) :=
  cochainBidegree 𝔤 n pq ⊓ cocycle K L n

/-- Membership characterization for `cocycleBidegree`. -/
@[simp]
theorem mem_cocycleBidegree_iff {𝔤 : ℤ × ℤ → Submodule K L} {n : ℕ} {pq : ℤ × ℤ}
    {φ : Cochain K L n} :
    φ ∈ cocycleBidegree 𝔤 n pq ↔ φ ∈ cochainBidegree 𝔤 n pq ∧ ceDiff K L n φ = 0 :=
  Iff.rfl

/-- The `(p, q)`-bidegree subspace of `Cohomology K L n`, defined as the image of `n`-cocycles of
bidegree `(p, q)` under the cohomology quotient map. -/
def cohomologySubspace (𝔤 : ℤ × ℤ → Submodule K L) (n : ℕ) (pq : ℤ × ℤ) :
    Submodule K (Cohomology K L n) :=
  ((cocycleBidegree 𝔤 n pq).comap (cocycle K L n).subtype).map (cohomologyMk K L n)

/-- Membership in `cohomologySubspace 𝔤 n pq` means having a cocycle representative of bidegree
`pq`. -/
theorem mem_cohomologySubspace_iff {𝔤 : ℤ × ℤ → Submodule K L} {n : ℕ} {pq : ℤ × ℤ}
    {c : Cohomology K L n} :
    c ∈ cohomologySubspace 𝔤 n pq ↔
      ∃ z : cocycle K L n, z.1 ∈ cochainBidegree 𝔤 n pq ∧ cohomologyMk K L n z = c := by
  simp only [cohomologySubspace, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    mem_cocycleBidegree_iff]
  constructor
  · rintro ⟨z, ⟨hz, _⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz, z.2⟩, rfl⟩

/-- Exactness criterion in positive degree `m + 1`: `H^{m+1}_{p,q}(L) = 0` iff every
`(m + 1)`-cocycle of bidegree `(p, q)` is the differential of an `m`-cochain of bidegree
`(p, q)`. -/
theorem cohomologySubspace_succ_eq_bot_iff [FiniteDimensional K L]
    {𝔤 : ℤ × ℤ → Submodule K L} (h𝔤 : IsBigradedLieAlgebra K 𝔤) (m : ℕ) (pq : ℤ × ℤ) :
    cohomologySubspace 𝔤 (m + 1) pq = ⊥ ↔
      ∀ ω ∈ cocycleBidegree 𝔤 (m + 1) pq,
        ∃ η ∈ cochainBidegree 𝔤 m pq, ceDiff K L m η = ω := by
  constructor
  · intro h ω hω
    have hmk : cohomologyMk K L (m + 1) ⟨ω, hω.2⟩ = 0 := by
      have hmem : cohomologyMk K L (m + 1) ⟨ω, hω.2⟩ ∈ cohomologySubspace 𝔤 (m + 1) pq :=
        mem_cohomologySubspace_iff.mpr ⟨⟨ω, hω.2⟩, hω.1, rfl⟩
      rw [h] at hmem
      exact (Submodule.mem_bot K).mp hmem
    rw [cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
    obtain ⟨η₀, hη₀⟩ := hmk
    have hη₀' : ceDiff K L m η₀ = ω := congrArg Subtype.val hη₀
    refine ⟨cochainProj h𝔤.isInternal m pq η₀, cochainProj_mem h𝔤.isInternal m pq η₀, ?_⟩
    rw [← cochainProj_ceDiff h𝔤 m pq η₀, hη₀', cochainProj_of_mem h𝔤.isInternal hω.1]
  · intro h
    rw [Submodule.eq_bot_iff]
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_cohomologySubspace_iff.mp hc
    obtain ⟨η, _, hη⟩ := h z.1 ⟨hz, z.2⟩
    rw [cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨η, Subtype.ext hη⟩

/-- In degree `1`, since `d₀ = 0`, `cohomologySubspace 𝔤 1 pq` is canonically isomorphic to
`cocycleBidegree 𝔤 1 pq`. -/
noncomputable def cohomologySubspaceOneEquiv (𝔤 : ℤ × ℤ → Submodule K L) (pq : ℤ × ℤ) :
    cocycleBidegree 𝔤 1 pq ≃ₗ[K] cohomologySubspace 𝔤 1 pq :=
  LinearEquiv.ofBijective
    { toFun := fun z ↦
        ⟨cohomologyMk K L 1 ⟨z.1, z.2.2⟩,
          mem_cohomologySubspace_iff.mpr ⟨⟨z.1, z.2.2⟩, z.2.1, rfl⟩⟩
      map_add' := fun z₁ z₂ ↦ by
        apply Subtype.ext
        exact (cohomologyMk K L 1).map_add ⟨z₁.1, z₁.2.2⟩ ⟨z₂.1, z₂.2.2⟩
      map_smul' := fun c z ↦ by
        apply Subtype.ext
        exact (cohomologyMk K L 1).map_smul c ⟨z.1, z.2.2⟩ }
    ⟨by
      intro z₁ z₂ h
      have h' : cohomologyMk K L 1 ⟨z₁.1, z₁.2.2⟩ = cohomologyMk K L 1 ⟨z₂.1, z₂.2.2⟩ :=
        congrArg Subtype.val h
      rw [← sub_eq_zero, ← map_sub, cohomologyMk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at h'
      obtain ⟨η, hη⟩ := h'
      have h0 : z₁.1 - z₂.1 = 0 := by
        have hv := congrArg Subtype.val hη
        simpa [ceDiff_zero] using hv.symm
      exact Subtype.ext (sub_eq_zero.mp h0),
     by
      rintro ⟨c, hc⟩
      obtain ⟨z, hz, rfl⟩ := mem_cohomologySubspace_iff.mp hc
      exact ⟨⟨z.1, hz, z.2⟩, rfl⟩⟩

/-- In degree `1`, vanishing of `H^1_{p,q}(L)` is equivalent to vanishing of `Z^1_{p,q}(L)`. -/
theorem cohomologySubspace_one_eq_bot_iff (𝔤 : ℤ × ℤ → Submodule K L) (pq : ℤ × ℤ) :
    cohomologySubspace 𝔤 1 pq = ⊥ ↔ cocycleBidegree 𝔤 1 pq = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro z hz
    have h0 : cohomologySubspaceOneEquiv 𝔤 pq ⟨z, hz⟩ = 0 := by
      apply Subtype.ext
      have hm : (cohomologySubspaceOneEquiv 𝔤 pq ⟨z, hz⟩ : Cohomology K L 1) ∈
          (⊥ : Submodule K (Cohomology K L 1)) := h ▸ (cohomologySubspaceOneEquiv 𝔤 pq ⟨z, hz⟩).2
      exact (Submodule.mem_bot K).mp hm
    have hinj := (cohomologySubspaceOneEquiv 𝔤 pq).injective (h0.trans (_root_.map_zero _).symm)
    exact congrArg Subtype.val hinj
  · intro h
    rw [Submodule.eq_bot_iff]
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_cohomologySubspace_iff.mp hc
    have hz0 : z.1 = 0 := by
      have hm : z.1 ∈ cocycleBidegree 𝔤 1 pq := ⟨hz, z.2⟩
      rw [h] at hm
      exact (Submodule.mem_bot K).mp hm
    have hz' : z = 0 := Subtype.ext hz0
    rw [hz', _root_.map_zero]

/-- Applying `cochainProj` preserves the cocycle submodule. -/
theorem cochainProj_mem_cocycle [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : IsBigradedLieAlgebra K 𝔤) (n : ℕ) (pq : ℤ × ℤ) (z : cocycle K L n) :
    cochainProj h𝔤.isInternal n pq z.1 ∈ cocycle K L n := by
  rw [mem_cocycle_iff, ← cochainProj_ceDiff h𝔤 n pq z.1, mem_cocycle_iff.mp z.2, _root_.map_zero]

/-- Induced bidegree projection on cohomology classes. -/
noncomputable def cohomologyProj [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : IsBigradedLieAlgebra K 𝔤) (n : ℕ) (pq : ℤ × ℤ) :
    Cohomology K L n →ₗ[K] Cohomology K L n :=
  (coboundary K L n).liftQ
    (cohomologyMk K L n ∘ₗ
      ((cochainProj h𝔤.isInternal n pq ∘ₗ (cocycle K L n).subtype).codRestrict
        (cocycle K L n) (cochainProj_mem_cocycle h𝔤 n pq)))
    (by
      intro z hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      cases n with
      | zero =>
        rw [coboundary] at hz
        rw [(Submodule.mem_bot K).mp hz, _root_.map_zero, _root_.map_zero]
      | succ m =>
        obtain ⟨η, hη⟩ := hz
        have hη' : ceDiff K L m η = z.1 := congrArg Subtype.val hη
        rw [cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨cochainProj h𝔤.isInternal m pq η, Subtype.ext ?_⟩
        change ceDiff K L m (cochainProj h𝔤.isInternal m pq η) =
          cochainProj h𝔤.isInternal (m + 1) pq z.1
        rw [← cochainProj_ceDiff h𝔤 m pq η, hη'])

/-- Evaluating `cohomologyProj` on a cohomology class `[z]`. -/
@[simp]
theorem cohomologyProj_mk [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : IsBigradedLieAlgebra K 𝔤) (n : ℕ) (pq : ℤ × ℤ) (z : cocycle K L n) :
    cohomologyProj h𝔤 n pq (cohomologyMk K L n z) =
      cohomologyMk K L n ⟨cochainProj h𝔤.isInternal n pq z.1,
        cochainProj_mem_cocycle h𝔤 n pq z⟩ := by
  rfl

/-- `cohomologyProj h𝔤 n pq` lands in `cohomologySubspace 𝔤 n pq`. -/
theorem cohomologyProj_mem [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : IsBigradedLieAlgebra K 𝔤) (n : ℕ) (pq : ℤ × ℤ) (c : Cohomology K L n) :
    cohomologyProj h𝔤 n pq c ∈ cohomologySubspace 𝔤 n pq := by
  obtain ⟨z, rfl⟩ := (coboundary K L n).mkQ_surjective c
  change cohomologyProj h𝔤 n pq (cohomologyMk K L n z) ∈ cohomologySubspace 𝔤 n pq
  rw [cohomologyProj_mk]
  exact mem_cohomologySubspace_iff.mpr ⟨_, cochainProj_mem h𝔤.isInternal n pq z.1, rfl⟩

/-- `cohomologyProj h𝔤 n pq` fixes classes in `cohomologySubspace 𝔤 n pq`. -/
theorem cohomologyProj_of_mem [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : IsBigradedLieAlgebra K 𝔤) {n : ℕ} {pq : ℤ × ℤ} {c : Cohomology K L n}
    (hc : c ∈ cohomologySubspace 𝔤 n pq) :
    cohomologyProj h𝔤 n pq c = c := by
  obtain ⟨z, hz, rfl⟩ := mem_cohomologySubspace_iff.mp hc
  rw [cohomologyProj_mk]
  congr 1
  exact Subtype.ext (cochainProj_of_mem h𝔤.isInternal hz)

/-- `cohomologyProj h𝔤 n pq` annihilates classes in `cohomologySubspace 𝔤 n rs` for `rs ≠ pq`. -/
theorem cohomologyProj_of_mem_ne [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : IsBigradedLieAlgebra K 𝔤) {n : ℕ} {pq rs : ℤ × ℤ} (hne : rs ≠ pq)
    {c : Cohomology K L n} (hc : c ∈ cohomologySubspace 𝔤 n rs) :
    cohomologyProj h𝔤 n pq c = 0 := by
  obtain ⟨z, hz, rfl⟩ := mem_cohomologySubspace_iff.mp hc
  rw [cohomologyProj_mk]
  have h0 : (⟨cochainProj h𝔤.isInternal n pq z.1,
      cochainProj_mem_cocycle h𝔤 n pq z⟩ : cocycle K L n) = 0 :=
    Subtype.ext (cochainProj_of_mem_ne h𝔤.isInternal hne hz)
  rw [h0, _root_.map_zero]

/-- **Internal direct sum decomposition of bigraded cohomology**: for any finite-dimensional
bigraded Lie algebra over a field, `H^n(L, K) = ⨁_{p,q} H^n_{p,q}(L, K)`. -/
theorem isInternal_cohomologySubspace [FiniteDimensional K L] {𝔤 : ℤ × ℤ → Submodule K L}
    (h𝔤 : IsBigradedLieAlgebra K 𝔤) (n : ℕ) :
    DirectSum.IsInternal (cohomologySubspace 𝔤 n) := by
  refine isInternal_of_proj (cohomologyProj h𝔤 n) (cochainBidegreeSupport h𝔤.isInternal n)
    (cohomologyProj_mem h𝔤 n) (fun _ _ hc ↦ cohomologyProj_of_mem h𝔤 hc)
    (fun hne _ hc ↦ cohomologyProj_of_mem_ne h𝔤 hne hc) fun c ↦ ?_
  obtain ⟨z, rfl⟩ := (coboundary K L n).mkQ_surjective c
  change ∑ pq ∈ cochainBidegreeSupport h𝔤.isInternal n,
      cohomologyProj h𝔤 n pq (cohomologyMk K L n z) = cohomologyMk K L n z
  simp_rw [cohomologyProj_mk, ← map_sum]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact sum_cochainProj_eq_self h𝔤.isInternal n z.1

end BigradedDecomposition

/-! ### Conjugation symmetry for real bigraded complex Lie algebras -/

section ConjugationSymmetry

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The conjugate-linear map on `n`-cochains induced by a conjugation `ω` on `L`:
`(cochainConjFun ω n φ)(v) = conj (φ (ω ∘ v))`. -/
def cochainConjFun (ω : TauCeti.Hodge.Conjugation L) (n : ℕ) (φ : Cochain ℂ L n) :
    Cochain ℂ L n where
  toFun v := starRingEnd ℂ (φ (fun i ↦ ω.toEquiv (v i)))
  map_update_add' v i x y := by
    classical
    have hcomp : (fun j ↦ ω.toEquiv (Function.update v i (x + y) j)) =
        Function.update (fun j ↦ ω.toEquiv (v j)) i (ω.toEquiv x + ω.toEquiv y) := by
      ext j
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [Function.update_of_ne hji]
    have hx : (fun j ↦ ω.toEquiv (Function.update v i x j)) =
        Function.update (fun j ↦ ω.toEquiv (v j)) i (ω.toEquiv x) := by
      ext j
      rcases eq_or_ne j i with rfl | hji <;> simp [Function.update_of_ne, *]
    have hy : (fun j ↦ ω.toEquiv (Function.update v i y j)) =
        Function.update (fun j ↦ ω.toEquiv (v j)) i (ω.toEquiv y) := by
      ext j
      rcases eq_or_ne j i with rfl | hji <;> simp [Function.update_of_ne, *]
    rw [hcomp, hx, hy, φ.map_update_add, map_add]
  map_update_smul' v i c x := by
    classical
    have hcomp : (fun j ↦ ω.toEquiv (Function.update v i (c • x) j)) =
        Function.update (fun j ↦ ω.toEquiv (v j)) i ((starRingEnd ℂ c) • ω.toEquiv x) := by
      ext j
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self, map_smulₛₗ]
      · simp [Function.update_of_ne hji]
    have hx : (fun j ↦ ω.toEquiv (Function.update v i x j)) =
        Function.update (fun j ↦ ω.toEquiv (v j)) i (ω.toEquiv x) := by
      ext j
      rcases eq_or_ne j i with rfl | hji <;> simp [Function.update_of_ne, *]
    rw [hcomp, hx, φ.map_update_smul, smul_eq_mul, map_mul, smul_eq_mul]
    simp
  map_eq_zero_of_eq' v i j hv hij := by
    rw [φ.map_eq_zero_of_eq (fun k ↦ ω.toEquiv (v k)) (congrArg ω.toEquiv hv) hij, _root_.map_zero]

/-- The conjugate-linear involution on `n`-cochains induced by a conjugation `ω` on `L`. -/
def cochainConj (ω : TauCeti.Hodge.Conjugation L) (n : ℕ) :
    Cochain ℂ L n ≃ₛₗ[starRingEnd ℂ] Cochain ℂ L n where
  toFun := cochainConjFun ω n
  invFun := cochainConjFun ω n
  map_add' φ ψ := by ext v; simp [cochainConjFun]
  map_smul' c φ := by ext v; simp [cochainConjFun]
  left_inv φ := by ext v; simp [cochainConjFun]
  right_inv φ := by ext v; simp [cochainConjFun]

/-- Pointwise evaluation of `cochainConj`. -/
@[simp]
theorem cochainConj_apply (ω : TauCeti.Hodge.Conjugation L) (n : ℕ) (φ : Cochain ℂ L n)
    (v : Fin n → L) :
    cochainConj ω n φ v = starRingEnd ℂ (φ (fun i ↦ ω.toEquiv (v i))) := by
  rfl

/-- `cochainConj` is an involution. -/
@[simp]
theorem cochainConj_cochainConj (ω : TauCeti.Hodge.Conjugation L) (n : ℕ) (φ : Cochain ℂ L n) :
    cochainConj ω n (cochainConj ω n φ) = φ :=
  (cochainConj ω n).left_inv φ

/-- The inverse of `cochainConj` is itself. -/
@[simp]
theorem cochainConj_symm (ω : TauCeti.Hodge.Conjugation L) (n : ℕ) :
    (cochainConj ω n).symm = cochainConj ω n := by
  ext φ v
  rfl

/-- `cochainConj` commutes with the Chevalley–Eilenberg differential whenever `ω` preserves the
Lie bracket. -/
theorem cochainConj_ceDiff (ω : TauCeti.Hodge.Conjugation L)
    (hlie : ∀ x y : L, ω.toEquiv ⁅x, y⁆ = ⁅ω.toEquiv x, ω.toEquiv y⁆)
    (n : ℕ) (φ : Cochain ℂ L n) :
    ceDiff ℂ L n (cochainConj ω n φ) = cochainConj ω (n + 1) (ceDiff ℂ L n φ) := by
  cases n with
  | zero =>
    simp [ceDiff_zero]
  | succ m =>
    ext v
    rw [cochainConj_apply, ceDiff_succ_apply, ceDiff_succ_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, cochainConj_apply]
    congr 2
    refine congrArg φ (funext fun k ↦ ?_)
    refine Fin.cases ?_ ?_ k
    · exact hlie _ _
    · intro k'
      rfl

/-- `cochainConj` commutes with the general exterior product `ceWedge`. -/
theorem cochainConj_ceWedge (ω : TauCeti.Hodge.Conjugation L) {p q : ℕ}
    (α : Cochain ℂ L p) (β : Cochain ℂ L q) :
    cochainConj ω (p + q) (ceWedge (R := ℂ) (L := L) p q α β) =
      ceWedge p q (cochainConj ω p α) (cochainConj ω q β) := by
  ext v
  rw [cochainConj_apply, ceWedge_apply, ceWedge_apply, AlternatingMap.domCoprod_apply,
    AlternatingMap.domCoprod_apply, sum_apply, sum_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with
  | h σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, Function.comp_apply, cochainConj_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simp [hsign]

/-- `cochainConj` commutes with `ceWedge₁₁`. -/
theorem cochainConj_ceWedge₁₁ (ω : TauCeti.Hodge.Conjugation L) (α β : Cochain ℂ L 1) :
    cochainConj ω 2 (ceWedge₁₁ α β) = ceWedge₁₁ (cochainConj ω 1 α) (cochainConj ω 1 β) := by
  rw [← ceWedge_one_one_eq, ← ceWedge_one_one_eq]
  exact cochainConj_ceWedge ω α β

/-- `cochainConj` carries `cochainBidegree 𝔤 n pq` onto `cochainBidegree 𝔤 n pq.swap`. -/
theorem map_cochainBidegree_cochainConj {ω : TauCeti.Hodge.Conjugation L}
    {𝔤 : ℤ × ℤ → Submodule ℂ L} (h𝔤 : IsRealBigradedLieAlgebra ω 𝔤) (n : ℕ) (pq : ℤ × ℤ) :
    (cochainBidegree 𝔤 n pq).map (cochainConj ω n).toLinearMap =
      cochainBidegree 𝔤 n pq.swap := by
  have hmem_conj : ∀ {ab : ℤ × ℤ} {x : L}, x ∈ 𝔤 ab → ω.toEquiv x ∈ 𝔤 ab.swap := by
    intro ab x hx
    rw [← h𝔤.map_conj ab]
    exact ⟨x, hx, rfl⟩
  have hle : ∀ (rs : ℤ × ℤ),
      (cochainBidegree 𝔤 n rs).map (cochainConj ω n).toLinearMap ≤
        cochainBidegree 𝔤 n rs.swap := by
    rintro rs _ ⟨φ, hφ, rfl⟩ d v hv hd
    rw [LinearEquiv.coe_toLinearMap, cochainConj_apply]
    have hd' : ∑ i, (d i).swap ≠ -rs := by
      intro heq
      apply hd
      ext
      · have h2 := congrArg Prod.snd heq
        simpa [Prod.fst_sum, Prod.snd_sum] using h2
      · have h1 := congrArg Prod.fst heq
        simpa [Prod.fst_sum, Prod.snd_sum] using h1
    rw [hφ (fun i ↦ (d i).swap) (fun i ↦ ω.toEquiv (v i)) (fun i ↦ hmem_conj (hv i)) hd',
      _root_.map_zero]
  refine le_antisymm (hle pq) fun φ hφ ↦ ?_
  refine ⟨cochainConj ω n φ, ?_, by simp⟩
  have hback := hle pq.swap ⟨φ, hφ, rfl⟩
  simpa using hback

/-- On a finite-dimensional real bigraded complex Lie algebra, `cochainProj` for `pq.swap`
intertwines with `cochainConj`: `P_{q,p}(conj φ) = conj (P_{p,q} φ)`. -/
theorem cochainProj_swap_cochainConj [FiniteDimensional ℂ L]
    {ω : TauCeti.Hodge.Conjugation L} {𝔤 : ℤ × ℤ → Submodule ℂ L}
    (h𝔤 : IsRealBigradedLieAlgebra ω 𝔤) (n : ℕ) (pq : ℤ × ℤ) (φ : Cochain ℂ L n) :
    cochainProj h𝔤.isInternal n pq.swap (cochainConj ω n φ) =
      cochainConj ω n (cochainProj h𝔤.isInternal n pq φ) := by
  conv_lhs => rw [← sum_cochainProj_eq_self h𝔤.isInternal n φ]
  rw [map_sum, map_sum]
  by_cases hpq : pq ∈ cochainBidegreeSupport h𝔤.isInternal n
  · rw [Finset.sum_eq_single pq]
    · have hmem : cochainConj ω n (cochainProj h𝔤.isInternal n pq φ) ∈
          cochainBidegree 𝔤 n pq.swap := by
        rw [← map_cochainBidegree_cochainConj h𝔤 n pq]
        exact ⟨cochainProj h𝔤.isInternal n pq φ, cochainProj_mem h𝔤.isInternal n pq φ, rfl⟩
      exact cochainProj_of_mem h𝔤.isInternal hmem
    · intro rs _ hrs
      have hmem : cochainConj ω n (cochainProj h𝔤.isInternal n rs φ) ∈
          cochainBidegree 𝔤 n rs.swap := by
        rw [← map_cochainBidegree_cochainConj h𝔤 n rs]
        exact ⟨cochainProj h𝔤.isInternal n rs φ, cochainProj_mem h𝔤.isInternal n rs φ, rfl⟩
      exact cochainProj_of_mem_ne h𝔤.isInternal (fun heq ↦ hrs (Prod.swap_injective heq)) hmem
    · intro hnot
      exact absurd hpq hnot
  · rw [cochainProj_eq_zero_of_not_mem h𝔤.isInternal hpq φ, _root_.map_zero]
    refine Finset.sum_eq_zero fun rs hrs ↦ ?_
    have hmem : cochainConj ω n (cochainProj h𝔤.isInternal n rs φ) ∈
        cochainBidegree 𝔤 n rs.swap := by
      rw [← map_cochainBidegree_cochainConj h𝔤 n rs]
      exact ⟨cochainProj h𝔤.isInternal n rs φ, cochainProj_mem h𝔤.isInternal n rs φ, rfl⟩
    have hne : rs.swap ≠ pq.swap := fun heq ↦ hpq (Prod.swap_injective heq ▸ hrs)
    exact cochainProj_of_mem_ne h𝔤.isInternal hne hmem

/-- For a real cochain (`cochainConj ω n φ = φ`), its `(q, p)`-component is the conjugate of its
`(p, q)`-component. -/
theorem cochainProj_swap_of_cochainConj_eq [FiniteDimensional ℂ L]
    {ω : TauCeti.Hodge.Conjugation L} {𝔤 : ℤ × ℤ → Submodule ℂ L}
    (h𝔤 : IsRealBigradedLieAlgebra ω 𝔤) (n : ℕ) (pq : ℤ × ℤ) {φ : Cochain ℂ L n}
    (hreal : cochainConj ω n φ = φ) :
    cochainProj h𝔤.isInternal n pq.swap φ =
      cochainConj ω n (cochainProj h𝔤.isInternal n pq φ) := by
  simpa [hreal] using cochainProj_swap_cochainConj h𝔤 n pq φ

/-- `cochainConj` preserves the cocycle submodule when `ω` preserves the Lie bracket. -/
theorem cochainConj_mem_cocycle (ω : TauCeti.Hodge.Conjugation L)
    (hlie : ∀ x y : L, ω.toEquiv ⁅x, y⁆ = ⁅ω.toEquiv x, ω.toEquiv y⁆)
    (n : ℕ) (z : cocycle ℂ L n) :
    cochainConj ω n z.1 ∈ cocycle ℂ L n := by
  rw [mem_cocycle_iff, cochainConj_ceDiff ω hlie n z.1, mem_cocycle_iff.mp z.2, _root_.map_zero]

/-- The conjugate-linear involution on `Cohomology ℂ L n` induced by a Lie conjugation `ω`. -/
noncomputable def cohomologyConj (ω : TauCeti.Hodge.Conjugation L)
    (hlie : ∀ x y : L, ω.toEquiv ⁅x, y⁆ = ⁅ω.toEquiv x, ω.toEquiv y⁆) (n : ℕ) :
    Cohomology ℂ L n ≃ₛₗ[starRingEnd ℂ] Cohomology ℂ L n :=
  let fZ : cocycle ℂ L n →ₛₗ[starRingEnd ℂ] cocycle ℂ L n :=
    (cochainConj ω n).toLinearMap.restrict fun z hz ↦ cochainConj_mem_cocycle ω hlie n ⟨z, hz⟩
  have hcob : ∀ z ∈ coboundary ℂ L n, fZ z ∈ coboundary ℂ L n := by
    intro z hz
    cases n with
    | zero =>
      rw [coboundary] at hz ⊢
      rw [(Submodule.mem_bot ℂ).mp hz, _root_.map_zero]
      exact zero_mem _
    | succ m =>
      obtain ⟨η, hη⟩ := hz
      refine ⟨cochainConj ω m η, Subtype.ext ?_⟩
      change ceDiff ℂ L m (cochainConj ω m η) = cochainConj ω (m + 1) z.1
      rw [cochainConj_ceDiff ω hlie m η, ← hη]
      rfl
  let fH : Cohomology ℂ L n →ₛₗ[starRingEnd ℂ] Cohomology ℂ L n :=
    (coboundary ℂ L n).mapQ (coboundary ℂ L n) fZ hcob
  LinearEquiv.ofInvolutive fH fun c ↦
    Submodule.Quotient.induction_on _ c fun z ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (cochainConj_cochainConj ω n z.1))

/-- Action of `cohomologyConj` on a cohomology class `[z]`. -/
@[simp]
theorem cohomologyConj_mk (ω : TauCeti.Hodge.Conjugation L)
    (hlie : ∀ x y : L, ω.toEquiv ⁅x, y⁆ = ⁅ω.toEquiv x, ω.toEquiv y⁆)
    (n : ℕ) (z : cocycle ℂ L n) :
    cohomologyConj ω hlie n (cohomologyMk ℂ L n z) =
      cohomologyMk ℂ L n ⟨cochainConj ω n z.1, cochainConj_mem_cocycle ω hlie n z⟩ := by
  rfl

/-- `cohomologyConj` carries `cohomologySubspace 𝔤 n pq` onto `cohomologySubspace 𝔤 n pq.swap`. -/
theorem map_cohomologySubspace_cohomologyConj {ω : TauCeti.Hodge.Conjugation L}
    {𝔤 : ℤ × ℤ → Submodule ℂ L} (h𝔤 : IsRealBigradedLieAlgebra ω 𝔤) (n : ℕ) (pq : ℤ × ℤ) :
    (cohomologySubspace 𝔤 n pq).map (cohomologyConj ω h𝔤.map_lie n).toLinearMap =
      cohomologySubspace 𝔤 n pq.swap := by
  ext c
  constructor
  · rintro ⟨c₀, hc₀, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_cohomologySubspace_iff.mp hc₀
    rw [LinearEquiv.coe_toLinearMap, cohomologyConj_mk]
    refine mem_cohomologySubspace_iff.mpr ⟨_, ?_, rfl⟩
    rw [← map_cochainBidegree_cochainConj h𝔤 n pq]
    exact ⟨z.1, hz, rfl⟩
  · intro hc
    obtain ⟨z, hz, rfl⟩ := mem_cohomologySubspace_iff.mp hc
    refine ⟨cohomologyMk ℂ L n ⟨cochainConj ω n z.1,
        cochainConj_mem_cocycle ω h𝔤.map_lie n z⟩, ?_, ?_⟩
    · refine mem_cohomologySubspace_iff.mpr ⟨_, ?_, rfl⟩
      have hback := map_cochainBidegree_cochainConj h𝔤 n pq.swap
      simp only [Prod.swap_swap] at hback
      rw [← hback]
      exact ⟨z.1, hz, rfl⟩
    · rw [LinearEquiv.coe_toLinearMap, cohomologyConj_mk]
      congr 1
      exact Subtype.ext (cochainConj_cochainConj ω n z.1)

/-- Conjugate-symmetric Hodge dimensions on a real bigraded complex Lie algebra:
`dim_ℂ 𝔤^{p,q} = dim_ℂ 𝔤^{q,p}`. -/
theorem finrank_bigrading_swap {ω : TauCeti.Hodge.Conjugation L}
    {𝔤 : ℤ × ℤ → Submodule ℂ L} (h𝔤 : IsRealBigradedLieAlgebra ω 𝔤) (pq : ℤ × ℤ) :
    Module.finrank ℂ (𝔤 pq) = Module.finrank ℂ (𝔤 pq.swap) := by
  let e : 𝔤 pq ≃ₛₗ[starRingEnd ℂ] 𝔤 pq.swap :=
    (ω.toEquiv.submoduleMap (𝔤 pq)).trans (LinearEquiv.ofEq _ _ (h𝔤.map_conj pq))
  exact e.finrank_eqₛₗ

/-- Conjugate-symmetric cohomology Hodge dimensions on a real bigraded complex Lie algebra:
`dim_ℂ H^n_{p,q}(L) = dim_ℂ H^n_{q,p}(L)`. -/
theorem finrank_cohomologySubspace_swap {ω : TauCeti.Hodge.Conjugation L}
    {𝔤 : ℤ × ℤ → Submodule ℂ L} (h𝔤 : IsRealBigradedLieAlgebra ω 𝔤) (n : ℕ) (pq : ℤ × ℤ) :
    Module.finrank ℂ (cohomologySubspace 𝔤 n pq) =
      Module.finrank ℂ (cohomologySubspace 𝔤 n pq.swap) := by
  let e : cohomologySubspace 𝔤 n pq ≃ₛₗ[starRingEnd ℂ] cohomologySubspace 𝔤 n pq.swap :=
    ((cohomologyConj ω h𝔤.map_lie n).submoduleMap (cohomologySubspace 𝔤 n pq)).trans
      (LinearEquiv.ofEq _ _ (map_cohomologySubspace_cohomologyConj h𝔤 n pq))
  exact e.finrank_eqₛₗ

end ConjugationSymmetry

end LieAlgebra.TrivialCohomology
