module

public import PaperLib.NumberTheory.Automorphic.LocalRankinFactor
public import PaperLib.NumberTheory.Automorphic.ContragredientResidue
public import PaperLib.NumberTheory.Automorphic.SatakePowerSum
public import PaperLib.NumberTheory.Automorphic.PrimeDirichletPole
public import PaperLib.NumberTheory.Automorphic.CofiniteSatakeRigidity
public import PaperLib.NumberTheory.Automorphic.IsobaricGrothendieck

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eulerian Pole Cancellation, Isobaric Uniqueness, and Strong Multiplicity One

Unified all-rank ($\forall n \ge 1$) synthesis of local unramified Rankin–Selberg Euler factors,
unfolded Whittaker residue asymptotics, Newton–Girard Satake power-sum rigidity, real-axis pole
calculus at $\sigma = 1^+$, cofinite Satake families, and the virtual isobaric Grothendieck cone,
following Jacquet and Shalika (1981, Parts I & II, §2–§4, Theorem 4.4) and Bump (1997,
Chapter 3):

1. **Tuple-to-Multiset Satake Correspondence & All-Rank Tuple Rigidity**: `tupleSatakeMultiset`
   intertwines contragredients, `Fin.append` direct sums, `tuplePowerSum`, and `localRankinDenom`,
   giving local regularity at $\sigma = 1^+$ under $\theta < 1/2$, cross-rank tuple power-sum
   rigidity, and Weyl-orbit (`Equiv.Perm (Fin n)`) characterization.
2. **Cofinite Power-Sum Rigidity**: cofinite agreement of positive-degree Satake power sums (or
   bounded agreement up to the maximum total Euler degree outside a finite set) is equivalent to
   cofinite Satake multiset agreement and forces degree equality over `[Infinite Place]`.
3. **Analytic Eulerian Realization & Pole Cancellation**: `EulerianRankinRealization` yields
   `hasPoleOrder_isobaricPartialL`, the simple-pole irreducibility criterion
   `hasPoleOrder_self_isobaricPartialL_eq_one_iff`, `hasPoleOrder_isobaricRatio`, eventual
   cancellation of `commonPart P₁ P₂`, complete cancellation `↔ P₁ = P₂`, and `P₂ ≤ P₁`.
4. **Strong Multiplicity One, Concrete Realizations, & Sharpness**: proves the JPSS equivalence
   chain `AgreeCofinitely (isobaricSatake R.satake P₁) (isobaricSatake R.satake P₂) ↔ P₁ = P₂`,
   constructs three unconditional realizations under standard Lean axioms, and proves sharpness on
   `Fin 3` and at the Stein boundary $\theta = 1/2$.

## Main declarations

In `namespace PaperLib.NumberTheory.Automorphic.IsobaricPoleCancellation`:

- `tupleSatakeMultiset`, `multisetPowerSum_tupleSatakeMultiset`,
  `multisetRankinDenom_tupleSatakeMultiset`, `isRegularNonvanishingAtOne_of_hasJacquetShalikaBound`,
  `tupleSatakeMultiset_eq_and_rank_eq_of_tuplePowerSum_eq_max`,
  `tupleSatakeMultiset_eq_iff_exists_perm`
- `agreeCofinitely_if_powerSum_isobaricSatake_iff`,
  `isobaricTotalDegree_eq_of_agreeCofinitely_powerSum`
- `EulerianRankinRealization`, `isobaricPartialL`, `isobaricRatioL`,
  `hasPoleOrder_isobaricPartialL`, `hasPoleOrder_self_isobaricPartialL_eq_one_iff`,
  `hasPoleOrder_isobaricRatio`, `isobaricRatioL_eventuallyEq_reduced`,
  `forall_hasPoleOrder_zero_isobaricRatioL_iff_eq`,
  `forall_hasPoleOrder_nonneg_isobaricRatioL_iff_le`
- `agreeCofinitely_isobaricSatake_iff_eq_of_realization`,
  `agreeCofinitely_localSatake_iff_eq_of_realization`, `quadCharPrimeRealization`,
  `temperedMultiRankRealization`, `ramifiedConductorRealization`,
  `not_exists_realization_finitePlaceSatakeFamily`, `not_isRegularNonvanishingAtOne_steinBoundary`
-/

public section

open Filter Finset
open scoped Topology BigOperators
open Automorphic.LocalRankinFactor Automorphic.ContragredientResidue Automorphic.SatakePowerSum
open Automorphic.PrimeDirichletPole Automorphic.CofiniteSatakeRigidity
open Automorphic.IsobaricGrothendieck

namespace PaperLib.NumberTheory.Automorphic.IsobaricPoleCancellation

/-! ### 1. Tuple-to-Multiset Satake Correspondence and All-Rank Tuple Rigidity -/

section TupleSatakeCorrespondence
variable {n m n₁ n₂ : ℕ}

/-- Unordered Satake multiset `(Finset.univ.val).map α` of a rank-`n` tuple `α : Fin n → ℂ`. -/
@[expose] def tupleSatakeMultiset {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ :=
  (Finset.univ.val).map α
/-- Definitional unfolding of `tupleSatakeMultiset`. -/
theorem tupleSatakeMultiset_def (α : Fin n → ℂ) :
    tupleSatakeMultiset α = (Finset.univ.val).map α := rfl
private theorem map_val_eq_sum_singleton {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    s.val.map f = ∑ i ∈ s, ({f i} : Multiset ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.sum_insert ha, ih,
      Multiset.singleton_add]
private theorem tupleSatakeMultiset_eq_sum_singleton (α : Fin n → ℂ) :
    tupleSatakeMultiset α = ∑ i : Fin n, ({α i} : Multiset ℂ) :=
  map_val_eq_sum_singleton Finset.univ α
private theorem zero_not_mem_tupleSatakeMultiset_iff {α : Fin n → ℂ} :
    (0 : ℂ) ∉ tupleSatakeMultiset α ↔ ∀ i : Fin n, α i ≠ 0 := by
  simp [tupleSatakeMultiset]
/-- Cardinality of `tupleSatakeMultiset α` equals the ambient rank `n`. -/
@[scoped simp] theorem card_tupleSatakeMultiset (α : Fin n → ℂ) :
    (tupleSatakeMultiset α).card = n := by simp [tupleSatakeMultiset]
/-- Weyl-group (`Equiv.Perm (Fin n)`) invariance of `tupleSatakeMultiset`. -/
theorem tupleSatakeMultiset_perm (w : Equiv.Perm (Fin n)) (α : Fin n → ℂ) :
    tupleSatakeMultiset (α ∘ w) = tupleSatakeMultiset α := by
  rw [tupleSatakeMultiset_eq_sum_singleton, tupleSatakeMultiset_eq_sum_singleton]
  exact Equiv.sum_comp w fun i => ({α i} : Multiset ℂ)
/-- Contragredient equivariance of `tupleSatakeMultiset` with `Multiset.map (starRingEnd ℂ)`. -/
theorem tupleSatakeMultiset_contragredient (α : Fin n → ℂ) :
    tupleSatakeMultiset (contragredientTuple α) =
      (tupleSatakeMultiset α).map (starRingEnd ℂ) := by
  rw [tupleSatakeMultiset_def, tupleSatakeMultiset_def, Multiset.map_map]
  rfl
/-- Direct-sum compatibility `tupleSatakeMultiset (Fin.append α₁ α₂) = M(α₁) + M(α₂)`. -/
theorem tupleSatakeMultiset_append (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) :
    tupleSatakeMultiset (Fin.append α₁ α₂) =
      tupleSatakeMultiset α₁ + tupleSatakeMultiset α₂ := by
  rw [tupleSatakeMultiset_eq_sum_singleton, tupleSatakeMultiset_eq_sum_singleton,
    tupleSatakeMultiset_eq_sum_singleton, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_right]
/-- Exact power-sum agreement `multisetPowerSum (tupleSatakeMultiset α) k = tuplePowerSum α k`. -/
@[scoped simp] theorem multisetPowerSum_tupleSatakeMultiset (α : Fin n → ℂ) (k : ℕ) :
    multisetPowerSum (tupleSatakeMultiset α) k = tuplePowerSum α k := by
  rw [tupleSatakeMultiset_eq_sum_singleton, tuplePowerSum_def]
  have hsum : ∀ s : Finset (Fin n),
      multisetPowerSum (∑ i ∈ s, ({α i} : Multiset ℂ)) k = ∑ i ∈ s, (α i) ^ k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, multisetPowerSum_add, multisetPowerSum_singleton, ih,
        Finset.sum_insert ha]
  exact hsum Finset.univ
/-- Exact Rankin–Selberg denominator compatibility between `tupleSatakeMultiset` and tuples. -/
@[scoped simp] theorem multisetRankinDenom_tupleSatakeMultiset (α : Fin n → ℂ) (β : Fin m → ℂ)
    (X : ℂ) :
    multisetRankinDenom (tupleSatakeMultiset α) (tupleSatakeMultiset β) X =
      localRankinDenom α β X := by
  rw [tupleSatakeMultiset_eq_sum_singleton α, tupleSatakeMultiset_eq_sum_singleton β,
    localRankinDenom_def]
  have hinner : ∀ (i : Fin n) (t : Finset (Fin m)),
      multisetRankinDenom ({α i} : Multiset ℂ) (∑ j ∈ t, ({β j} : Multiset ℂ)) X =
        ∏ j ∈ t, (1 - α i * β j * X) := by
    intro i t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert b u hb ih =>
      rw [Finset.sum_insert hb, multisetRankinDenom_add_right,
        multisetRankinDenom_singleton_singleton, ih, Finset.prod_insert hb]
  have houter : ∀ s : Finset (Fin n),
      multisetRankinDenom (∑ i ∈ s, ({α i} : Multiset ℂ))
          (∑ j : Fin m, ({β j} : Multiset ℂ)) X =
        ∏ i ∈ s, ∏ j : Fin m, (1 - α i * β j * X) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, multisetRankinDenom_add_left, hinner a Finset.univ, ih,
        Finset.prod_insert ha]
  exact houter Finset.univ
private theorem satakeEulerPoly_eval_satakeTensor (A B : Multiset ℂ) (X : ℂ) :
    (satakeEulerPoly (satakeTensor A B)).eval X = multisetRankinDenom A B X := by
  rw [satakeEulerPoly_eval, satakeTensor_def, Multiset.map_map]
  rfl
/-- Local Satake cancellation through a test multiset `B` with nonvanishing positive power sums. -/
theorem multiset_eq_of_multisetRankinDenom_eq_of_powerSum_ne_zero {A₁ A₂ B : Multiset ℂ}
    (hA₁ : (0 : ℂ) ∉ A₁) (hA₂ : (0 : ℂ) ∉ A₂) (hB : (0 : ℂ) ∉ B)
    (hBpow : ∀ k : ℕ, 1 ≤ k → multisetPowerSum B k ≠ 0)
    (hden : ∀ X : ℂ, multisetRankinDenom A₁ B X = multisetRankinDenom A₂ B X) :
    A₁ = A₂ := by
  have hten : satakeTensor A₁ B = satakeTensor A₂ B := by
    refine (satakeEulerPoly_inj_of_zero_not_mem (zero_not_mem_satakeTensor hA₁ hB)
      (zero_not_mem_satakeTensor hA₂ hB)).mp fun X => ?_
    rw [satakeEulerPoly_eval_satakeTensor, satakeEulerPoly_eval_satakeTensor, hden X]
  refine (eq_iff_forall_multisetPowerSum_eq_of_zero_not_mem hA₁ hA₂).mpr fun k hk => ?_
  have hpk := congrArg (fun M => multisetPowerSum M k) hten
  rw [multisetPowerSum_satakeTensor, multisetPowerSum_satakeTensor] at hpk
  exact mul_right_cancel₀ (hBpow k hk) hpk
/-- Every Jacquet–Shalika bounded Satake tuple (`0 ≤ θ < 1/2`, `q > 1`) excludes `0`. -/
theorem zero_not_mem_tupleSatakeMultiset_of_hasJacquetShalikaBound {q θ : ℝ} {α : Fin n → ℂ}
    (hα : HasJacquetShalikaBound q θ α) : (0 : ℂ) ∉ tupleSatakeMultiset α :=
  zero_not_mem_tupleSatakeMultiset_iff.mpr hα.entry_ne_zero
/-- Every tempered Satake tuple (`‖α i‖ = 1`) excludes `0` from its Satake multiset. -/
theorem zero_not_mem_tupleSatakeMultiset_of_isTemperedTuple {α : Fin n → ℂ}
    (hα : IsTemperedTuple α) : (0 : ℂ) ∉ tupleSatakeMultiset α :=
  zero_not_mem_tupleSatakeMultiset_iff.mpr hα.entry_ne_zero
private theorem continuous_multisetRankinDenom_rpow {q : ℝ} (hq : 0 < q) (A B : Multiset ℂ) :
    Continuous (fun σ : ℝ => multisetRankinDenom A B (((q ^ (-σ) : ℝ) : ℂ))) := by
  have hexp : Continuous (fun σ : ℝ => Real.exp (Real.log q * (-σ))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id.neg)
  have hrpow : Continuous (fun σ : ℝ => (((q ^ (-σ) : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp (hexp.congr fun σ => (Real.rpow_def_of_pos hq (-σ)).symm)
  exact ((satakeEulerPoly (satakeTensor A B)).continuous.comp hrpow).congr fun _ =>
    satakeEulerPoly_eval_satakeTensor A B _
/-- **Jacquet–Shalika Local Regularity at `σ = 1⁺`**: under strict bounds `θ₁, θ₂ < 1/2` at `q > 1`,
`σ ↦ (multisetRankinDenom (M α) (M β) (q^{-σ}))⁻¹` satisfies `IsRegularNonvanishingAtOne`. -/
theorem isRegularNonvanishingAtOne_of_hasJacquetShalikaBound {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β) :
    IsRegularNonvanishingAtOne (fun σ : ℝ =>
      (multisetRankinDenom (tupleSatakeMultiset α) (tupleSatakeMultiset β)
        (((q ^ (-σ) : ℝ) : ℂ)))⁻¹) := by
  have hnorm1 : ‖(((q ^ (-(1 : ℝ)) : ℝ) : ℂ))‖ ≤ q ^ (-(1 : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hα.q_pos.le _)]
  have hden_ne :
      multisetRankinDenom (tupleSatakeMultiset α) (tupleSatakeMultiset β)
        (((q ^ (-(1 : ℝ)) : ℝ) : ℂ)) ≠ 0 := by
    rw [multisetRankinDenom_tupleSatakeMultiset]
    exact localRankinDenom_ne_zero_of_hasJacquetShalikaBound hα hβ le_rfl hnorm1
  have hcont := continuous_multisetRankinDenom_rpow hα.q_pos
    (tupleSatakeMultiset α) (tupleSatakeMultiset β)
  exact ⟨inv_ne_zero hden_ne,
    (tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 1)).inv₀ hden_ne⟩
/-- **All-Rank Tuple Power-Sum Rigidity**: nonzero-entry tuples `α : Fin n → ℂ` and `β : Fin m → ℂ`
matching on `tuplePowerSum` for `1 ≤ k ≤ max n m` satisfy `M(α) = M(β) ∧ n = m`. -/
theorem tupleSatakeMultiset_eq_and_rank_eq_of_tuplePowerSum_eq_max {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hα : ∀ i : Fin n, α i ≠ 0) (hβ : ∀ j : Fin m, β j ≠ 0)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ max n m → tuplePowerSum α k = tuplePowerSum β k) :
    tupleSatakeMultiset α = tupleSatakeMultiset β ∧ n = m := by
  have hA := zero_not_mem_tupleSatakeMultiset_iff.mpr hα
  have hB := zero_not_mem_tupleSatakeMultiset_iff.mpr hβ
  have hres := eq_and_card_eq_of_zero_not_mem_of_multisetPowerSum_eq_max hA hB fun k hk₁ hk₂ => by
    rw [card_tupleSatakeMultiset, card_tupleSatakeMultiset] at hk₂
    rw [multisetPowerSum_tupleSatakeMultiset, multisetPowerSum_tupleSatakeMultiset]
    exact hpow k hk₁ hk₂
  rw [card_tupleSatakeMultiset, card_tupleSatakeMultiset] at hres
  exact hres
private theorem tupleSatakeMultiset_fin_succ {d : ℕ} (α : Fin (d + 1) → ℂ) :
    tupleSatakeMultiset α = α 0 ::ₘ tupleSatakeMultiset (α ∘ Fin.succ) := by
  rw [tupleSatakeMultiset_eq_sum_singleton, Fin.sum_univ_succ,
    tupleSatakeMultiset_eq_sum_singleton, Multiset.singleton_add]
  rfl
private def liftPermSucc {d : ℕ} (w : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.cases 0 (fun i => Fin.succ (w i))
  invFun := Fin.cases 0 (fun i => Fin.succ (w.symm i))
  left_inv x := Fin.cases rfl (fun _ => by simp) x
  right_inv x := Fin.cases rfl (fun _ => by simp) x
/-- **Weyl-Orbit Characterization**: `tupleSatakeMultiset α = tupleSatakeMultiset β` iff `α` and
`β` lie in the same `Equiv.Perm (Fin n)` orbit. -/
theorem tupleSatakeMultiset_eq_iff_exists_perm {α β : Fin n → ℂ} :
    tupleSatakeMultiset α = tupleSatakeMultiset β ↔ ∃ w : Equiv.Perm (Fin n), α ∘ w = β := by
  constructor
  · induction n with
    | zero => exact fun _ => ⟨Equiv.refl (Fin 0), funext fun i => Fin.elim0 i⟩
    | succ d ih =>
      intro heq
      have hmem : α 0 ∈ tupleSatakeMultiset β := by
        rw [← heq, tupleSatakeMultiset_fin_succ]
        exact Multiset.mem_cons_self (α 0) _
      simp only [tupleSatakeMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
        true_and] at hmem
      obtain ⟨j, hj⟩ := hmem
      let τ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 j
      let β' : Fin (d + 1) → ℂ := β ∘ τ
      have hβ'0 : β' 0 = α 0 := by simp [β', τ, hj]
      have hmult' : tupleSatakeMultiset α = tupleSatakeMultiset β' :=
        heq.trans (tupleSatakeMultiset_perm τ β).symm
      rw [tupleSatakeMultiset_fin_succ α, tupleSatakeMultiset_fin_succ β', hβ'0] at hmult'
      obtain ⟨w₀, hw₀⟩ := ih ((Multiset.cons_inj_right (α 0)).mp hmult')
      let w₁ : Equiv.Perm (Fin (d + 1)) := liftPermSucc w₀
      have hw₁ : α ∘ w₁ = β' := funext fun x => Fin.cases hβ'0.symm (fun i => congrFun hw₀ i) x
      refine ⟨w₁ * τ.symm, funext fun x => ?_⟩
      change (α ∘ w₁) (τ.symm x) = β x
      rw [hw₁]
      simp [β']
  · rintro ⟨w, rfl⟩
    exact (tupleSatakeMultiset_perm w α).symm

end TupleSatakeCorrespondence

/-! ### 2. Cofinite Power-Sum / Hecke Trace Rigidity Across Arbitrary Ranks -/

section CofinitePowerSumRigidity
variable {Place ι : Type*} [DecidableEq Place] [DecidableEq ι]

/-- **Cofinite Power-Sum Rigidity**: cofinite agreement of positive-degree Satake power sums
`fun v k => if k = 0 then 0 else multisetPowerSum (isobaricSatake F P v) k` is equivalent to
cofinite Satake multiset agreement `AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂)`. -/
theorem agreeCofinitely_if_powerSum_isobaricSatake_iff (F : SatakeFamily Place ι)
    (P₁ P₂ : ι →₀ ℕ) :
    AgreeCofinitely
        (fun v : Place => fun k : ℕ =>
          if k = 0 then (0 : ℂ) else multisetPowerSum (isobaricSatake F P₁ v) k)
        (fun v : Place => fun k : ℕ =>
          if k = 0 then (0 : ℂ) else multisetPowerSum (isobaricSatake F P₂ v) k) ↔
      AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂) := by
  constructor
  · intro hpow
    obtain ⟨S₀, hS₀⟩ := hpow.exists_finset_eq
    refine AgreeCofinitely.of_eq_outside_finset
      (S₀ ∪ isobaricBadLocus F P₁ ∪ isobaricBadLocus F P₂) fun v hv => ?_
    have hv₀ : v ∉ S₀ := fun hm => hv (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hv₁ : v ∉ isobaricBadLocus F P₁ :=
      fun hm => hv (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hv₂ : v ∉ isobaricBadLocus F P₂ := fun hm => hv (Finset.mem_union_right _ hm)
    refine (eq_iff_forall_multisetPowerSum_eq_of_zero_not_mem
      (zero_not_mem_isobaricSatake F P₁ v hv₁)
      (zero_not_mem_isobaricSatake F P₂ v hv₂)).mpr fun k hk => ?_
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    simpa only [hk0, ↓reduceIte] using congrFun (hS₀ v hv₀) k
  · exact fun hsat => hsat.comp (fun A k => if k = 0 then (0 : ℂ) else multisetPowerSum A k)
/-- **Bounded Newton-Cutoff Cofinite Power-Sum Rigidity**: `isobaricSatake F P₁` and
`isobaricSatake F P₂` agree cofinitely iff their `k`-th power sums agree outside some finite set
for `1 ≤ k ≤ max (isobaricTotalDegree F P₁) (isobaricTotalDegree F P₂)`. -/
theorem agreeCofinitely_isobaricSatake_iff_exists_finset_powerSum_le_max
    (F : SatakeFamily Place ι) (P₁ P₂ : ι →₀ ℕ) :
    AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂) ↔
      ∃ S : Finset Place, ∀ v ∉ S, ∀ k : ℕ,
        1 ≤ k → k ≤ max (isobaricTotalDegree F P₁) (isobaricTotalDegree F P₂) →
          multisetPowerSum (isobaricSatake F P₁ v) k =
            multisetPowerSum (isobaricSatake F P₂ v) k := by
  constructor
  · intro hsat
    obtain ⟨S, hS⟩ := hsat.exists_finset_eq
    exact ⟨S, fun v hv k _ _ => by rw [hS v hv]⟩
  · rintro ⟨S₀, hS₀⟩
    refine AgreeCofinitely.of_eq_outside_finset
      (S₀ ∪ isobaricBadLocus F P₁ ∪ isobaricBadLocus F P₂) fun v hv => ?_
    have hv₀ : v ∉ S₀ := fun hm => hv (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hv₁ : v ∉ isobaricBadLocus F P₁ :=
      fun hm => hv (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hv₂ : v ∉ isobaricBadLocus F P₂ := fun hm => hv (Finset.mem_union_right _ hm)
    refine eq_of_zero_not_mem_of_multisetPowerSum_eq_max
      (zero_not_mem_isobaricSatake F P₁ v hv₁)
      (zero_not_mem_isobaricSatake F P₂ v hv₂) fun k hk₁ hk₂ => ?_
    rw [card_isobaricSatake F P₁ v hv₁, card_isobaricSatake F P₂ v hv₂] at hk₂
    exact hS₀ v hv₀ k hk₁ hk₂
/-- Over `[Infinite Place]`, cofinite positive power-sum agreement forces equality of total Euler
degrees `isobaricTotalDegree F P₁ = isobaricTotalDegree F P₂`. -/
theorem isobaricTotalDegree_eq_of_agreeCofinitely_powerSum [Infinite Place]
    (F : SatakeFamily Place ι) {P₁ P₂ : ι →₀ ℕ}
    (hpow : AgreeCofinitely
      (fun v : Place => fun k : ℕ =>
        if k = 0 then (0 : ℂ) else multisetPowerSum (isobaricSatake F P₁ v) k)
      (fun v : Place => fun k : ℕ =>
        if k = 0 then (0 : ℂ) else multisetPowerSum (isobaricSatake F P₂ v) k)) :
    isobaricTotalDegree F P₁ = isobaricTotalDegree F P₂ :=
  isobaricTotalDegree_eq_of_agreeCofinitely F
    ((agreeCofinitely_if_powerSum_isobaricSatake_iff F P₁ P₂).mp hpow)

end CofinitePowerSumRigidity

/-! ### 3. Unfolded Whittaker Correlation Pole-Order Dichotomy -/

section WhittakerPoleDichotomy

/-- Nonzero mean Whittaker correlation density `κ ≠ 0` under `HasBoundedMeanRemainder` yields
`HasPoleOrderAtOne (whittakerRankinReal W₁ W₂) 1 κ`. -/
theorem hasPoleOrderAtOne_whittakerRankinReal_of_ne_zero {W₁ W₂ : ℕ → ℂ} {κ : ℂ}
    (h : HasBoundedMeanRemainder (fun k => W₁ k * starRingEnd ℂ (W₂ k)) κ) (hκ : κ ≠ 0) :
    HasPoleOrderAtOne (whittakerRankinReal W₁ W₂) 1 κ := by
  refine ⟨hκ, (tendsto_sub_one_mul_whittakerRankinReal h).congr fun σ => ?_⟩
  simp only [zpow_one, Complex.ofReal_sub, Complex.ofReal_one]
/-- Orthogonal Whittaker pairs (`κ = 0`) with nonvanishing Abel value at `σ = 1` have pole order
`0` at `σ = 1⁺`. -/
theorem hasPoleOrderAtOne_whittakerRankinReal_orthog {W₁ W₂ : ℕ → ℂ}
    (h : HasBoundedMeanRemainder (fun k => W₁ k * starRingEnd ℂ (W₂ k)) 0)
    (hne : abelDirichletSeries (fun k => W₁ k * starRingEnd ℂ (W₂ k)) 1 ≠ 0) :
    HasPoleOrderAtOne (whittakerRankinReal W₁ W₂) 0
      (abelDirichletSeries (fun k => W₁ k * starRingEnd ℂ (W₂ k)) 1) :=
  (hasPoleOrderAtOne_zero_iff _ _).mpr ⟨hne, tendsto_whittakerRankinReal_orthog h⟩
/-- Ground self-correlation pole of `unitWhittaker` (`HasPoleOrderAtOne · 1 1`). -/
theorem hasPoleOrderAtOne_whittakerRankinReal_unitWhittaker :
    HasPoleOrderAtOne (whittakerRankinReal unitWhittaker unitWhittaker) 1 1 := by
  have hmean :
      HasBoundedMeanRemainder (fun k => unitWhittaker k * starRingEnd ℂ (unitWhittaker k)) 1 :=
    hasBoundedMeanRemainder_unitWhittaker.congr fun k => by simp [unitWhittaker_apply]
  exact hasPoleOrderAtOne_whittakerRankinReal_of_ne_zero hmean one_ne_zero

end WhittakerPoleDichotomy

/-! ### 4. Analytic Eulerian Rankin–Selberg Realization and Isobaric Partial `L`-Poles -/

/-- Analytic Eulerian realization of partial Rankin–Selberg `L`-functions over places `Place` and
cuspidal classes `ι`, coupling a `SatakeFamily Place ι` and norms `1 < normAt v` with partial
`L`-functions satisfying local regularity, Eulerian transition, cuspidal simple-pole dichotomy at
`σ = 1⁺`, and Eulerian determination on `(1, ∞)`. -/
structure EulerianRankinRealization (Place ι : Type*)
    [DecidableEq Place] [DecidableEq ι] where
  /-- Underlying family of local Satake multisets, degrees, contragredients, and bad loci. -/
  satake : SatakeFamily Place ι
  /-- Local place norm `q_v > 1` at each place `v : Place`. -/
  normAt : Place → ℝ
  /-- Strict norm inequality `1 < normAt v`. -/
  one_lt_normAt : ∀ v : Place, 1 < normAt v
  /-- Partial cuspidal Rankin–Selberg `L`-function `L^S(σ, π × τ)` omitting `S : Finset Place`. -/
  partialRankinL : Finset Place → ι → ι → ℝ → ℂ
  /-- Outside `badLocus π ∪ badLocus τ`, each local Euler factor is regular and nonvanishing. -/
  local_regular_outside :
    ∀ (π τ : ι) (v : Place), v ∉ satake.badLocus π ∪ satake.badLocus τ →
      IsRegularNonvanishingAtOne (fun σ : ℝ =>
        (multisetRankinDenom (satake.localSatake π v) (satake.localSatake τ v)
          (((normAt v) ^ (-σ) : ℝ) : ℂ))⁻¹)
  /-- Omitting unramified places `S₂ \ S₁` multiplies `partialRankinL` by local denominators. -/
  transition_law :
    ∀ (π τ : ι) (S₁ S₂ : Finset Place),
      satake.badLocus π ∪ satake.badLocus τ ⊆ S₁ → S₁ ⊆ S₂ → ∀ σ ∈ Set.Ioi (1 : ℝ),
        partialRankinL S₂ π τ σ = partialRankinL S₁ π τ σ *
          ∏ v ∈ S₂ \ S₁, multisetRankinDenom (satake.localSatake π v) (satake.localSatake τ v)
            (((normAt v) ^ (-σ) : ℝ) : ℂ)
  /-- Jacquet–Shalika cuspidal simple-pole dichotomy at `σ = 1⁺`. -/
  cuspidal_pole_dichotomy :
    ∀ (π τ : ι) (S : Finset Place), satake.badLocus π ∪ satake.badLocus τ ⊆ S →
      HasPoleOrder (partialRankinL S π τ) (if τ = satake.dualOf π then 1 else 0)
  /-- Eulerian determination on `(1, ∞)` from matching unramified local denominators outside `S`. -/
  euler_product_congr :
    ∀ (P₁ P₂ : ι →₀ ℕ) (τ : ι) (S : Finset Place),
      isobaricBadLocus satake P₁ ∪ isobaricBadLocus satake P₂ ∪ satake.badLocus τ ⊆ S →
      (∀ v : Place, v ∉ S → ∀ X : ℂ,
        multisetRankinDenom (isobaricSatake satake P₁ v)
          (satake.localSatake (satake.dualOf τ) v) X =
        multisetRankinDenom (isobaricSatake satake P₂ v)
          (satake.localSatake (satake.dualOf τ) v) X) →
      ∀ σ ∈ Set.Ioi (1 : ℝ),
        (∏ π ∈ P₁.support, (partialRankinL S π (satake.dualOf τ) σ) ^ (P₁ π)) =
          (∏ π ∈ P₂.support, (partialRankinL S π (satake.dualOf τ) σ) ^ (P₂ π))

section IsobaricPartialAndPoles
variable {Place ι : Type*} [DecidableEq Place] [DecidableEq ι]

/-- Partial Rankin–Selberg `L`-function `L^S(σ, P × Q^∨)` of two effective isobaric sums. -/
@[expose] noncomputable def isobaricPartialL (R : EulerianRankinRealization Place ι)
    (S : Finset Place) (P Q : ι →₀ ℕ) (σ : ℝ) : ℂ :=
  ∏ π ∈ P.support, ∏ τ ∈ Q.support,
    (R.partialRankinL S π (R.satake.dualOf τ) σ) ^ (P π * Q τ)
/-- Definitional unfolding of `isobaricPartialL`. -/
theorem isobaricPartialL_def (R : EulerianRankinRealization Place ι) (S : Finset Place)
    (P Q : ι →₀ ℕ) (σ : ℝ) :
    isobaricPartialL R S P Q σ =
      ∏ π ∈ P.support, ∏ τ ∈ Q.support,
        (R.partialRankinL S π (R.satake.dualOf τ) σ) ^ (P π * Q τ) := rfl
/-- Eulerian Rankin–Selberg `L`-ratio `L^S(σ, P₁ × τ^∨) / L^S(σ, P₂ × τ^∨)`. -/
@[expose] noncomputable def isobaricRatioL (R : EulerianRankinRealization Place ι)
    (S : Finset Place) (P₁ P₂ : ι →₀ ℕ) (τ : ι) (σ : ℝ) : ℂ :=
  isobaricPartialL R S P₁ (Finsupp.single τ 1) σ /
    isobaricPartialL R S P₂ (Finsupp.single τ 1) σ
/-- Definitional unfolding of `isobaricRatioL`. -/
theorem isobaricRatioL_def (R : EulerianRankinRealization Place ι) (S : Finset Place)
    (P₁ P₂ : ι →₀ ℕ) (τ : ι) (σ : ℝ) :
    isobaricRatioL R S P₁ P₂ τ σ =
      isobaricPartialL R S P₁ (Finsupp.single τ 1) σ /
        isobaricPartialL R S P₂ (Finsupp.single τ 1) σ := rfl
/-- Right specialization of `isobaricPartialL` to a unit constituent `Finsupp.single τ 1`. -/
@[scoped simp] theorem isobaricPartialL_single_one_right (R : EulerianRankinRealization Place ι)
    (S : Finset Place) (P : ι →₀ ℕ) (τ : ι) (σ : ℝ) :
    isobaricPartialL R S P (Finsupp.single τ 1) σ =
      ∏ π ∈ P.support, (R.partialRankinL S π (R.satake.dualOf τ) σ) ^ (P π) := by
  rw [isobaricPartialL_def, Finsupp.support_single τ one_ne_zero]
  refine Finset.prod_congr rfl fun π _ => ?_
  rw [Finset.prod_singleton, Finsupp.single_eq_same, mul_one]
private theorem isobaricPartialL_eq_prod_of_subset_left (R : EulerianRankinRealization Place ι)
    (S : Finset Place) {P : ι →₀ ℕ} (Q : ι →₀ ℕ) {U : Finset ι} (hU : P.support ⊆ U) (σ : ℝ) :
    isobaricPartialL R S P Q σ =
      ∏ π ∈ U, ∏ τ ∈ Q.support,
        (R.partialRankinL S π (R.satake.dualOf τ) σ) ^ (P π * Q τ) := by
  rw [isobaricPartialL_def]
  refine Finset.prod_subset hU fun π _ hnot => ?_
  rw [Finsupp.notMem_support_iff.mp hnot]
  simp
/-- Left multiplicative factorization of `isobaricPartialL` under `P₁ + P₂`. -/
theorem isobaricPartialL_add_left (R : EulerianRankinRealization Place ι) (S : Finset Place)
    (P₁ P₂ Q : ι →₀ ℕ) (σ : ℝ) :
    isobaricPartialL R S (P₁ + P₂) Q σ =
      isobaricPartialL R S P₁ Q σ * isobaricPartialL R S P₂ Q σ := by
  let U := P₁.support ∪ P₂.support
  rw [isobaricPartialL_eq_prod_of_subset_left R S Q Finsupp.support_add σ,
    isobaricPartialL_eq_prod_of_subset_left R S Q (Finset.subset_union_left : P₁.support ⊆ U) σ,
    isobaricPartialL_eq_prod_of_subset_left R S Q (Finset.subset_union_right : P₂.support ⊆ U) σ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun π _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Finsupp.coe_add, Pi.add_apply, add_mul, pow_add]
/-- Isobaric bad-place transition formula on `(1, ∞)` for `isobaricPartialL R S P (single τ 1)`. -/
theorem isobaricPartialL_transition (R : EulerianRankinRealization Place ι) (P : ι →₀ ℕ) (τ : ι)
    {S₁ S₂ : Finset Place} (hS₁ : isobaricBadLocus R.satake P ∪ R.satake.badLocus τ ⊆ S₁)
    (hsub : S₁ ⊆ S₂) {σ : ℝ} (hσ : σ ∈ Set.Ioi (1 : ℝ)) :
    isobaricPartialL R S₂ P (Finsupp.single τ 1) σ =
      isobaricPartialL R S₁ P (Finsupp.single τ 1) σ *
        ∏ v ∈ S₂ \ S₁,
          multisetRankinDenom (isobaricSatake R.satake P v)
            (R.satake.localSatake (R.satake.dualOf τ) v) (((R.normAt v) ^ (-σ) : ℝ) : ℂ) := by
  rw [isobaricPartialL_single_one_right, isobaricPartialL_single_one_right]
  trans (∏ π ∈ P.support,
      ((R.partialRankinL S₁ π (R.satake.dualOf τ) σ) ^ (P π) *
        (∏ v ∈ S₂ \ S₁, multisetRankinDenom (R.satake.localSatake π v)
          (R.satake.localSatake (R.satake.dualOf τ) v)
          (((R.normAt v) ^ (-σ) : ℝ) : ℂ)) ^ (P π)))
  · refine Finset.prod_congr rfl fun π hπ => ?_
    have hbad : R.satake.badLocus π ∪ R.satake.badLocus (R.satake.dualOf τ) ⊆ S₁ := by
      rw [R.satake.badLocus_dual]
      exact Finset.union_subset ((badLocus_subset_isobaricBadLocus R.satake P hπ).trans
        (Finset.subset_union_left.trans hS₁)) (Finset.subset_union_right.trans hS₁)
    rw [R.transition_law π (R.satake.dualOf τ) S₁ S₂ hbad hsub σ hσ, mul_pow]
  · rw [Finset.prod_mul_distrib]
    congr 1
    simp_rw [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [multisetRankinDenom_isobaricSatake_left, Finsupp.prod]
private theorem hasPoleOrder_finset_prod_nat_pow {α : Type*} (I : Finset α)
    (G : α → ℝ → ℂ) (m : α → ℤ) (e : α → ℕ)
    (hG : ∀ i ∈ I, HasPoleOrder (G i) (m i)) :
    HasPoleOrder (fun σ : ℝ => ∏ i ∈ I, (G i σ) ^ (e i))
      (∑ i ∈ I, (e i : ℤ) * m i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using
      (HasPoleOrderAtOne.const (one_ne_zero (α := ℂ))).hasPoleOrder
  | @insert a s ha ih =>
    obtain ⟨ca, hca⟩ := hG a (Finset.mem_insert_self a s)
    obtain ⟨cs, hcs⟩ := ih fun i hi => hG i (Finset.mem_insert_of_mem hi)
    have hpow : HasPoleOrderAtOne (fun σ : ℝ => (G a σ) ^ (e a)) ((e a : ℤ) * m a) (ca ^ e a) := by
      simpa only [nsmul_eq_mul] using hca.pow (e a)
    simpa only [Finset.prod_insert ha, Finset.sum_insert ha] using (hpow.mul hcs).hasPoleOrder
/-- **Twisted Multiplicity Extraction by Pole Order**: for `isobaricBadLocus P ∪ badLocus τ ⊆ S`,
`isobaricPartialL R S P (Finsupp.single τ 1)` has integer pole order `(P τ : ℤ)` at `σ = 1⁺`. -/
theorem hasPoleOrder_isobaricPartialL_single_right (R : EulerianRankinRealization Place ι)
    (P : ι →₀ ℕ) (τ : ι) {S : Finset Place}
    (hS : isobaricBadLocus R.satake P ∪ R.satake.badLocus τ ⊆ S) :
    HasPoleOrder (isobaricPartialL R S P (Finsupp.single τ 1)) (P τ : ℤ) := by
  have hprod := hasPoleOrder_finset_prod_nat_pow P.support
    (fun π => R.partialRankinL S π (R.satake.dualOf τ))
    (fun π => if R.satake.dualOf τ = R.satake.dualOf π then (1 : ℤ) else 0)
    (fun π => P π) fun π hπ => by
      refine R.cuspidal_pole_dichotomy π (R.satake.dualOf τ) S ?_
      rw [R.satake.badLocus_dual]
      exact Finset.union_subset ((badLocus_subset_isobaricBadLocus R.satake P hπ).trans
        (Finset.subset_union_left.trans hS)) (Finset.subset_union_right.trans hS)
  have hfun : (fun σ : ℝ => ∏ π ∈ P.support, (R.partialRankinL S π (R.satake.dualOf τ) σ) ^ (P π)) =
      isobaricPartialL R S P (Finsupp.single τ 1) :=
    funext fun σ => (isobaricPartialL_single_one_right R S P τ σ).symm
  have hsum : (∑ π ∈ P.support,
        (P π : ℤ) * (if R.satake.dualOf τ = R.satake.dualOf π then (1 : ℤ) else 0)) =
      (P τ : ℤ) := by
    rw [← finsupp_kronecker_pole_sum P τ, Finsupp.sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [R.satake.dualOf_eq_iff, eq_comm]
  rwa [hfun, hsum] at hprod
/-- **Flagship Isobaric Rankin–Selberg Pole-Order Theorem**: whenever
`isobaricBadLocus R.satake P ∪ isobaricBadLocus R.satake Q ⊆ S`, `isobaricPartialL R S P Q` has
integer pole order `virtualRankinPairing (effectiveEmbed P) (effectiveEmbed Q)` at `σ = 1⁺`. -/
theorem hasPoleOrder_isobaricPartialL (R : EulerianRankinRealization Place ι)
    (P Q : ι →₀ ℕ) {S : Finset Place}
    (hS : isobaricBadLocus R.satake P ∪ isobaricBadLocus R.satake Q ⊆ S) :
    HasPoleOrder (isobaricPartialL R S P Q)
      (virtualRankinPairing (effectiveEmbed P) (effectiveEmbed Q)) := by
  have houter := hasPoleOrder_finset_prod_nat_pow P.support
    (fun π σ => ∏ τ ∈ Q.support, (R.partialRankinL S π (R.satake.dualOf τ) σ) ^ (P π * Q τ))
    (fun π => ∑ τ ∈ Q.support,
      ((P π * Q τ : ℕ) : ℤ) * (if R.satake.dualOf τ = R.satake.dualOf π then 1 else 0))
    (fun _ => 1) fun π hπ => hasPoleOrder_finset_prod_nat_pow Q.support
      (fun τ => R.partialRankinL S π (R.satake.dualOf τ))
      (fun τ => if R.satake.dualOf τ = R.satake.dualOf π then 1 else 0)
      (fun τ => P π * Q τ) fun τ hτ => by
        refine R.cuspidal_pole_dichotomy π (R.satake.dualOf τ) S ?_
        rw [R.satake.badLocus_dual]
        exact Finset.union_subset
          ((badLocus_subset_isobaricBadLocus R.satake P hπ).trans
            (Finset.subset_union_left.trans hS))
          ((badLocus_subset_isobaricBadLocus R.satake Q hτ).trans
            (Finset.subset_union_right.trans hS))
  have hfun : (fun σ : ℝ => ∏ π ∈ P.support,
        (∏ τ ∈ Q.support, (R.partialRankinL S π (R.satake.dualOf τ) σ) ^ (P π * Q τ)) ^ 1) =
      isobaricPartialL R S P Q := funext fun _ => by simp [isobaricPartialL]
  have hord : (∑ π ∈ P.support, ((1 : ℕ) : ℤ) * ∑ τ ∈ Q.support,
        ((P π * Q τ : ℕ) : ℤ) * (if R.satake.dualOf τ = R.satake.dualOf π then 1 else 0)) =
      virtualRankinPairing (effectiveEmbed P) (effectiveEmbed Q) := by
    rw [virtualRankinPairing_eq_sum_support_left, support_effectiveEmbed]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Nat.cast_one, one_mul, effectiveEmbed_apply, effectiveEmbed_apply]
    simp only [Nat.cast_mul, R.satake.dualOf_injective.eq_iff, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with hq
    · rfl
    · rw [Finsupp.notMem_support_iff.mp hq, Nat.cast_zero, mul_zero]
  rwa [hfun, hord] at houter
private theorem virtualRankinPairing_effectiveEmbed_self_eq_one_iff {P : ι →₀ ℕ} :
    virtualRankinPairing (effectiveEmbed P) (effectiveEmbed P) = 1 ↔
      ∃ π : ι, P = Finsupp.single π 1 := by
  constructor
  · intro h
    rw [virtualRankinPairing_self_eq_sum_sq, support_effectiveEmbed] at h
    have hcard_le : (P.support.card : ℤ) ≤ 1 := by
      have hsum_le : (P.support.card : ℤ) ≤ ∑ π ∈ P.support, (effectiveEmbed P π) ^ 2 := by
        calc (P.support.card : ℤ) = ∑ _π ∈ P.support, (1 : ℤ) := by simp
          _ ≤ ∑ π ∈ P.support, (effectiveEmbed P π) ^ 2 := Finset.sum_le_sum fun π hπ => by
            have hp : 1 ≤ P π := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hπ)
            have hpi : (1 : ℤ) ≤ effectiveEmbed P π := by
              rw [effectiveEmbed_apply]
              exact_mod_cast hp
            nlinarith
      linarith
    have hcard_pos : 0 < P.support.card := by
      by_contra h0
      simp only [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at h0
      rw [h0] at h
      simp at h
    have hcard_eq : P.support.card = 1 := by omega
    obtain ⟨π, hπ⟩ := Finset.card_eq_one.mp hcard_eq
    rw [hπ, Finset.sum_singleton, effectiveEmbed_apply] at h
    have hp_sq : (P π : ℤ) ^ 2 = 1 := h
    have hp_one : P π = 1 := by nlinarith
    refine ⟨π, Finsupp.ext fun τ => ?_⟩
    by_cases hτ : τ = π
    · subst hτ
      simp [hp_one]
    · have hnot : τ ∉ P.support := by
        rw [hπ]
        simp [hτ]
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hτ]
  · rintro ⟨π, rfl⟩
    rw [effectiveEmbed_single, virtualRankinPairing_single_single]
    simp
/-- **Analytic Simple-Pole Irreducibility Criterion**: `isobaricPartialL R S P P` has pole order
`1` at `σ = 1⁺` if and only if `P = Finsupp.single π 1` for a single cuspidal class `π : ι`. -/
theorem hasPoleOrder_self_isobaricPartialL_eq_one_iff
    (R : EulerianRankinRealization Place ι) {P : ι →₀ ℕ} {S : Finset Place}
    (hS : isobaricBadLocus R.satake P ⊆ S) :
    HasPoleOrder (isobaricPartialL R S P P) 1 ↔ ∃ π : ι, P = Finsupp.single π 1 := by
  have hp := hasPoleOrder_isobaricPartialL R P P (Finset.union_subset hS hS)
  constructor
  · exact fun h1 => virtualRankinPairing_effectiveEmbed_self_eq_one_iff.mp (hp.unique h1)
  · intro hsingle
    have hord := virtualRankinPairing_effectiveEmbed_self_eq_one_iff.mpr hsingle
    rwa [hord] at hp

end IsobaricPartialAndPoles

/-! ### 5. Isobaric `L`-Ratios, Exact Common-Constituent Cancellation, and Divisibility -/

section IsobaricRatioCancellation
variable {Place ι : Type*} [DecidableEq Place] [DecidableEq ι]

/-- **Flagship Isobaric `L`-Ratio Pole-Order Formula**: for admissible `S`, `isobaricRatioL R S P₁
P₂ τ` has integer pole order `ratioPoleOrder P₁ P₂ τ = (P₁ τ : ℤ) - (P₂ τ : ℤ)` at `σ = 1⁺`. -/
theorem hasPoleOrder_isobaricRatio (R : EulerianRankinRealization Place ι) (P₁ P₂ : ι →₀ ℕ)
    (τ : ι) {S : Finset Place}
    (hS : isobaricBadLocus R.satake P₁ ∪ isobaricBadLocus R.satake P₂ ∪ R.satake.badLocus τ ⊆ S) :
    HasPoleOrder (isobaricRatioL R S P₁ P₂ τ) (ratioPoleOrder P₁ P₂ τ) := by
  have hS₁ : isobaricBadLocus R.satake P₁ ∪ R.satake.badLocus τ ⊆ S :=
    Finset.union_subset (Finset.subset_union_left.trans (Finset.subset_union_left.trans hS))
      (Finset.subset_union_right.trans hS)
  have hS₂ : isobaricBadLocus R.satake P₂ ∪ R.satake.badLocus τ ⊆ S :=
    Finset.union_subset (Finset.subset_union_right.trans (Finset.subset_union_left.trans hS))
      (Finset.subset_union_right.trans hS)
  obtain ⟨c₁, hc₁⟩ := hasPoleOrder_isobaricPartialL_single_right R P₁ τ hS₁
  obtain ⟨c₂, hc₂⟩ := hasPoleOrder_isobaricPartialL_single_right R P₂ τ hS₂
  rw [ratioPoleOrder_eq_sub]
  exact (hc₁.div hc₂).hasPoleOrder
private theorem isobaricBadLocus_mono_of_le (F : SatakeFamily Place ι) {A B : ι →₀ ℕ}
    (hle : A ≤ B) : isobaricBadLocus F A ⊆ isobaricBadLocus F B := by
  intro v hv
  obtain ⟨π, hπA, hvπ⟩ := (mem_isobaricBadLocus_iff F A v).mp hv
  have hpos : 0 < A π := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hπA)
  exact (mem_isobaricBadLocus_iff F B v).mpr
    ⟨π, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_lt_of_le hpos (hle π))), hvπ⟩
/-- **Exact Common-Constituent Analytic Cancellation**: on `nhdsWithin 1 (Set.Ioi 1)`,
`isobaricRatioL R S P₁ P₂ τ` cancels `commonPart P₁ P₂` to equal the disjoint-support ratio
`isobaricRatioL R S (reducedNum P₁ P₂) (reducedDen P₁ P₂) τ`. -/
theorem isobaricRatioL_eventuallyEq_reduced (R : EulerianRankinRealization Place ι)
    (P₁ P₂ : ι →₀ ℕ) (τ : ι) {S : Finset Place}
    (hS : isobaricBadLocus R.satake P₁ ∪ isobaricBadLocus R.satake P₂ ∪ R.satake.badLocus τ ⊆ S) :
    Disjoint (reducedNum P₁ P₂).support (reducedDen P₁ P₂).support ∧
      isobaricRatioL R S P₁ P₂ τ =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
        isobaricRatioL R S (reducedNum P₁ P₂) (reducedDen P₁ P₂) τ := by
  refine ⟨disjoint_support_reducedNum_reducedDen P₁ P₂, ?_⟩
  have hSC : isobaricBadLocus R.satake (commonPart P₁ P₂) ∪ R.satake.badLocus τ ⊆ S :=
    Finset.union_subset
      ((isobaricBadLocus_mono_of_le R.satake (inf_le_left : commonPart P₁ P₂ ≤ P₁)).trans
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans hS)))
      (Finset.subset_union_right.trans hS)
  obtain ⟨cC, hcC⟩ := hasPoleOrder_isobaricPartialL_single_right R (commonPart P₁ P₂) τ hSC
  filter_upwards [hcC.eventually_ne_zero] with σ hne
  have h₁ : isobaricPartialL R S P₁ (Finsupp.single τ 1) σ =
      isobaricPartialL R S (commonPart P₁ P₂) (Finsupp.single τ 1) σ *
        isobaricPartialL R S (reducedNum P₁ P₂) (Finsupp.single τ 1) σ := by
    conv_lhs => rw [eq_commonPart_add_reducedNum P₁ P₂]
    exact isobaricPartialL_add_left R S _ _ _ σ
  have h₂ : isobaricPartialL R S P₂ (Finsupp.single τ 1) σ =
      isobaricPartialL R S (commonPart P₁ P₂) (Finsupp.single τ 1) σ *
        isobaricPartialL R S (reducedDen P₁ P₂) (Finsupp.single τ 1) σ := by
    conv_lhs => rw [eq_commonPart_add_reducedDen P₁ P₂]
    exact isobaricPartialL_add_left R S _ _ _ σ
  rw [isobaricRatioL_def, isobaricRatioL_def, h₁, h₂]
  exact mul_div_mul_left _ _ hne
/-- Divergence `‖isobaricRatioL R S P₁ P₂ τ σ‖ → +∞` at any `τ ∈ (reducedNum P₁ P₂).support`. -/
theorem tendsto_norm_isobaricRatioL_atTop_of_mem_reducedNum
    (R : EulerianRankinRealization Place ι) {P₁ P₂ : ι →₀ ℕ} {τ : ι} {S : Finset Place}
    (hS : isobaricBadLocus R.satake P₁ ∪ isobaricBadLocus R.satake P₂ ∪ R.satake.badLocus τ ⊆ S)
    (hτ : τ ∈ (reducedNum P₁ P₂).support) :
    Filter.Tendsto (fun σ : ℝ => ‖isobaricRatioL R S P₁ P₂ τ σ‖)
      (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
  obtain ⟨c, hc⟩ := hasPoleOrder_isobaricRatio R P₁ P₂ τ hS
  exact hc.tendsto_norm_atTop_of_pos (ratioPoleOrder_pos_iff_mem_support_reducedNum.mpr hτ)
/-- Vanishing `isobaricRatioL R S P₁ P₂ τ σ → 0` at any `τ ∈ (reducedDen P₁ P₂).support`. -/
theorem tendsto_isobaricRatioL_zero_of_mem_reducedDen
    (R : EulerianRankinRealization Place ι) {P₁ P₂ : ι →₀ ℕ} {τ : ι} {S : Finset Place}
    (hS : isobaricBadLocus R.satake P₁ ∪ isobaricBadLocus R.satake P₂ ∪ R.satake.badLocus τ ⊆ S)
    (hτ : τ ∈ (reducedDen P₁ P₂).support) :
    Filter.Tendsto (isobaricRatioL R S P₁ P₂ τ) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  obtain ⟨c, hc⟩ := hasPoleOrder_isobaricRatio R P₁ P₂ τ hS
  exact hc.tendsto_zero_of_neg (ratioPoleOrder_neg_iff_mem_support_reducedDen.mpr hτ)
/-- **Complete Pole-Zero Cancellation Equivalence**: pole order `0` across all twists `τ : ι`
holds if and only if `P₁ = P₂`. -/
theorem forall_hasPoleOrder_zero_isobaricRatioL_iff_eq (R : EulerianRankinRealization Place ι)
    {P₁ P₂ : ι →₀ ℕ} {S_adm : ι → Finset Place}
    (hS : ∀ τ : ι,
      isobaricBadLocus R.satake P₁ ∪ isobaricBadLocus R.satake P₂ ∪ R.satake.badLocus τ ⊆
        S_adm τ) :
    (∀ τ : ι, HasPoleOrder (isobaricRatioL R (S_adm τ) P₁ P₂ τ) 0) ↔ P₁ = P₂ := by
  rw [← forall_ratioPoleOrder_eq_zero_iff]
  refine forall_congr' fun τ => ?_
  have hp := hasPoleOrder_isobaricRatio R P₁ P₂ τ (hS τ)
  exact ⟨fun h0 => hp.unique h0, fun hord => hord ▸ hp⟩
/-- **Jacquet–Shalika Analytic Divisibility Criterion**: nonnegative pole order across all twists
`τ : ι` holds if and only if `P₂ ≤ P₁`. -/
theorem forall_hasPoleOrder_nonneg_isobaricRatioL_iff_le (R : EulerianRankinRealization Place ι)
    {P₁ P₂ : ι →₀ ℕ} {S_adm : ι → Finset Place}
    (hS : ∀ τ : ι,
      isobaricBadLocus R.satake P₁ ∪ isobaricBadLocus R.satake P₂ ∪ R.satake.badLocus τ ⊆
        S_adm τ) :
    (∀ τ : ι, ∃ m : ℤ, 0 ≤ m ∧ HasPoleOrder (isobaricRatioL R (S_adm τ) P₁ P₂ τ) m) ↔
      P₂ ≤ P₁ := by
  rw [← forall_ratioPoleOrder_nonneg_iff]
  refine forall_congr' fun τ => ?_
  have hp := hasPoleOrder_isobaricRatio R P₁ P₂ τ (hS τ)
  exact ⟨fun ⟨m, hm, hpm⟩ => (hp.unique hpm) ▸ hm, fun hnn => ⟨ratioPoleOrder P₁ P₂ τ, hnn, hp⟩⟩

end IsobaricRatioCancellation

/-! ### 6. Jacquet–Piatetski-Shapiro–Shalika Isobaric Strong Multiplicity One -/

section StrongMultiplicityOne
variable {Place ι : Type*} [DecidableEq Place] [DecidableEq ι]

/-- **Multiplicity Extraction from Cofinite Satake Agreement**: cofinite agreement of
`isobaricSatake R.satake P₁` and `isobaricSatake R.satake P₂` forces `P₁ τ = P₂ τ`. -/
theorem multiplicity_eq_of_agreeCofinitely_realization (R : EulerianRankinRealization Place ι)
    {P₁ P₂ : ι →₀ ℕ}
    (h : AgreeCofinitely (isobaricSatake R.satake P₁) (isobaricSatake R.satake P₂)) (τ : ι) :
    P₁ τ = P₂ τ := by
  obtain ⟨S, hS₁, hS₂, hSτ, hden⟩ :=
    exists_finset_multisetRankinDenom_eq_of_agreeCofinitely R.satake h τ
  have hSad := Finset.union_subset (Finset.union_subset hS₁ hS₂) hSτ
  have hev : isobaricPartialL R S P₁ (Finsupp.single τ 1) =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      isobaricPartialL R S P₂ (Finsupp.single τ 1) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [isobaricPartialL_single_one_right, isobaricPartialL_single_one_right]
    exact R.euler_product_congr P₁ P₂ τ S hSad hden σ hσ
  have hp₁ := hasPoleOrder_isobaricPartialL_single_right R P₁ τ (Finset.union_subset hS₁ hSτ)
  have hp₂ := hasPoleOrder_isobaricPartialL_single_right R P₂ τ (Finset.union_subset hS₂ hSτ)
  exact Nat.cast_injective (((HasPoleOrder.congr_eventually hev).mp hp₁).unique hp₂)
/-- **Grand Jacquet–Piatetski-Shapiro–Shalika Isobaric Strong Multiplicity One Theorem**:
`AgreeCofinitely (isobaricSatake R.satake P₁) (isobaricSatake R.satake P₂) ↔ P₁ = P₂`. -/
theorem agreeCofinitely_isobaricSatake_iff_eq_of_realization
    (R : EulerianRankinRealization Place ι) (P₁ P₂ : ι →₀ ℕ) :
    AgreeCofinitely (isobaricSatake R.satake P₁) (isobaricSatake R.satake P₂) ↔ P₁ = P₂ :=
  ⟨fun h => Finsupp.ext fun τ => multiplicity_eq_of_agreeCofinitely_realization R h τ,
    fun h => h ▸ AgreeCofinitely.refl _⟩
/-- **Cofinite Hecke Power-Sum Strong Multiplicity One**: positive-degree Satake power sums of
`P₁` and `P₂` agree cofinitely if and only if `P₁ = P₂`. -/
theorem agreeCofinitely_powerSum_isobaricSatake_iff_eq_of_realization
    (R : EulerianRankinRealization Place ι) (P₁ P₂ : ι →₀ ℕ) :
    AgreeCofinitely
        (fun v : Place => fun k : ℕ =>
          if k = 0 then (0 : ℂ) else multisetPowerSum (isobaricSatake R.satake P₁ v) k)
        (fun v : Place => fun k : ℕ =>
          if k = 0 then (0 : ℂ) else multisetPowerSum (isobaricSatake R.satake P₂ v) k) ↔
      P₁ = P₂ :=
  (agreeCofinitely_if_powerSum_isobaricSatake_iff R.satake P₁ P₂).trans
    (agreeCofinitely_isobaricSatake_iff_eq_of_realization R P₁ P₂)
/-- **Bounded Newton-Cutoff Isobaric Strong Multiplicity One**: matching power sums up to
`max (isobaricTotalDegree R.satake P₁) (isobaricTotalDegree R.satake P₂)` outside a finite set
characterizes `P₁ = P₂`. -/
theorem exists_finset_powerSum_le_max_iff_eq_of_realization
    (R : EulerianRankinRealization Place ι) (P₁ P₂ : ι →₀ ℕ) :
    (∃ S : Finset Place, ∀ v ∉ S, ∀ k : ℕ,
        1 ≤ k → k ≤ max (isobaricTotalDegree R.satake P₁) (isobaricTotalDegree R.satake P₂) →
          multisetPowerSum (isobaricSatake R.satake P₁ v) k =
            multisetPowerSum (isobaricSatake R.satake P₂ v) k) ↔
      P₁ = P₂ :=
  (agreeCofinitely_isobaricSatake_iff_exists_finset_powerSum_le_max R.satake P₁ P₂).symm.trans
    (agreeCofinitely_isobaricSatake_iff_eq_of_realization R P₁ P₂)
/-- **Master JPSS Isobaric Equivalence Chain (`[Infinite Place]`)**: unifies cofinite Satake
agreement, cofinite power-sum agreement, `L`-ratio pole cancellation, and degree equality. -/
theorem jpss_isobaric_master_equivalence [Infinite Place]
    (R : EulerianRankinRealization Place ι) (P₁ P₂ : ι →₀ ℕ) :
    (AgreeCofinitely (isobaricSatake R.satake P₁) (isobaricSatake R.satake P₂) ↔ P₁ = P₂) ∧
      (AgreeCofinitely
          (fun v k =>
            if k = 0 then (0 : ℂ) else multisetPowerSum (isobaricSatake R.satake P₁ v) k)
          (fun v k =>
            if k = 0 then (0 : ℂ) else multisetPowerSum (isobaricSatake R.satake P₂ v) k) ↔
        P₁ = P₂) ∧
      ((∀ τ : ι, HasPoleOrder (isobaricRatioL R
          (isobaricBadLocus R.satake P₁ ∪ isobaricBadLocus R.satake P₂ ∪ R.satake.badLocus τ)
          P₁ P₂ τ) 0) ↔ P₁ = P₂) ∧
      (AgreeCofinitely (isobaricSatake R.satake P₁) (isobaricSatake R.satake P₂) →
        isobaricTotalDegree R.satake P₁ = isobaricTotalDegree R.satake P₂) :=
  ⟨agreeCofinitely_isobaricSatake_iff_eq_of_realization R P₁ P₂,
    agreeCofinitely_powerSum_isobaricSatake_iff_eq_of_realization R P₁ P₂,
    forall_hasPoleOrder_zero_isobaricRatioL_iff_eq R fun _ => Subset.rfl,
    fun h => isobaricTotalDegree_eq_of_agreeCofinitely R.satake h⟩
/-- **Single-Cuspidal Strong Multiplicity One**: `AgreeCofinitely (R.satake.localSatake π₁)
(R.satake.localSatake π₂) ↔ π₁ = π₂`. -/
theorem agreeCofinitely_localSatake_iff_eq_of_realization
    (R : EulerianRankinRealization Place ι) (π₁ π₂ : ι) :
    AgreeCofinitely (R.satake.localSatake π₁) (R.satake.localSatake π₂) ↔ π₁ = π₂ := by
  have h₁ : isobaricSatake R.satake (Finsupp.single π₁ 1) = R.satake.localSatake π₁ :=
    funext (isobaricSatake_single_one R.satake π₁)
  have h₂ : isobaricSatake R.satake (Finsupp.single π₂ 1) = R.satake.localSatake π₂ :=
    funext (isobaricSatake_single_one R.satake π₂)
  rw [← h₁, ← h₂, agreeCofinitely_isobaricSatake_iff_eq_of_realization]
  exact ⟨fun h => Finsupp.single_left_injective one_ne_zero h, fun h => h ▸ rfl⟩

end StrongMultiplicityOne

/-! ### 7. Concrete Ground Realizations and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

private theorem sdiff_union_sdiff_of_subset {Place : Type*} [DecidableEq Place]
    {B S₁ S₂ : Finset Place} (hB : B ⊆ S₁) (hsub : S₁ ⊆ S₂) :
    (S₁ \ B) ∪ (S₂ \ S₁) = S₂ \ B ∧ Disjoint (S₁ \ B) (S₂ \ S₁) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun _ hv₁ hv₂ =>
    (Finset.mem_sdiff.mp hv₂).2 (Finset.mem_sdiff.mp hv₁).1⟩
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun h => h.elim (fun ⟨hv₁, hvB⟩ => ⟨hsub hv₁, hvB⟩)
      (fun ⟨hv₂, hv₁⟩ => ⟨hv₂, fun hvB => hv₁ (hB hvB)⟩),
    fun ⟨hv₂, hvB⟩ => if hv₁ : v ∈ S₁ then Or.inl ⟨hv₁, hvB⟩ else Or.inr ⟨hv₂, hv₁⟩⟩
private theorem isRegularNonvanishingAtOne_of_norm_le_one {q : ℝ} (hq : 1 < q)
    {A B : Multiset ℂ} (hA : ∀ α ∈ A, ‖α‖ ≤ 1) (hB : ∀ β ∈ B, ‖β‖ ≤ 1) :
    IsRegularNonvanishingAtOne (fun σ : ℝ =>
      (multisetRankinDenom A B (((q ^ (-σ) : ℝ) : ℂ)))⁻¹) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hX_lt : ‖(((q ^ (-(1 : ℝ)) : ℝ) : ℂ))‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  have hden_ne := multisetRankinDenom_ne_zero_of_norm_le_one A B _ hA hB hX_lt
  have hcont := continuous_multisetRankinDenom_rpow hq_pos A B
  exact ⟨inv_ne_zero hden_ne,
    (tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 1)).inv₀ hden_ne⟩
/-- General Eulerian realization constructor from a `SatakeFamily` over `[Infinite Place]`
with unramified unit-disk bounds, a simple-pole baseline `basePoleL`, nonvanishing unramified
power sums, and single-place unramified isobaric separation. -/
@[expose] noncomputable def canonicalEulerianRealization {Place ι : Type*} [DecidableEq Place]
    [DecidableEq ι] [Infinite Place] (F : SatakeFamily Place ι) (normAt : Place → ℝ)
    (hone_lt : ∀ v : Place, 1 < normAt v) (basePoleL : ℝ → ℂ)
    (hbase : HasPoleOrder basePoleL 1)
    (hnorm : ∀ (π : ι) (v : Place), v ∉ F.badLocus π → ∀ α ∈ F.localSatake π v, ‖α‖ ≤ 1)
    (hpow_nz : ∀ (τ : ι) (v : Place), v ∉ F.badLocus τ →
      ∀ k : ℕ, 1 ≤ k → multisetPowerSum (F.localSatake τ v) k ≠ 0)
    (hsep : ∀ (P₁ P₂ : ι →₀ ℕ) (v : Place),
      v ∉ isobaricBadLocus F P₁ ∪ isobaricBadLocus F P₂ →
        isobaricSatake F P₁ v = isobaricSatake F P₂ v → P₁ = P₂) :
    EulerianRankinRealization Place ι where
  satake := F
  normAt := normAt
  one_lt_normAt := hone_lt
  partialRankinL S π τ σ :=
    (if τ = F.dualOf π then basePoleL σ else 1) *
      ∏ v ∈ S \ (F.badLocus π ∪ F.badLocus τ),
        multisetRankinDenom (F.localSatake π v) (F.localSatake τ v)
          (((normAt v) ^ (-σ) : ℝ) : ℂ)
  local_regular_outside π τ v hv := by
    exact isRegularNonvanishingAtOne_of_norm_le_one (hone_lt v)
      (hnorm π v fun hm => hv (Finset.mem_union_left _ hm))
      (hnorm τ v fun hm => hv (Finset.mem_union_right _ hm))
  transition_law π τ S₁ S₂ hB hsub _ _ := by
    obtain ⟨huni, hdisj⟩ := sdiff_union_sdiff_of_subset hB hsub
    rw [← huni, Finset.prod_union hdisj, mul_assoc]
  cuspidal_pole_dichotomy π τ S _ := by
    have hreg_prod :
        HasPoleOrder (fun σ : ℝ => ∏ v ∈ S \ (F.badLocus π ∪ F.badLocus τ),
          multisetRankinDenom (F.localSatake π v) (F.localSatake τ v)
            (((normAt v) ^ (-σ) : ℝ) : ℂ)) 0 := by
      refine (hasPoleOrderAtOne_prod_of_regular _ _ fun v hv => ?_).hasPoleOrder
      have hv_not := (Finset.mem_sdiff.mp hv).2
      simpa only [inv_inv] using (isRegularNonvanishingAtOne_of_norm_le_one (hone_lt v)
        (hnorm π v fun hm => hv_not (Finset.mem_union_left _ hm))
        (hnorm τ v fun hm => hv_not (Finset.mem_union_right _ hm))).inv
    by_cases hτ : τ = F.dualOf π
    · simp_rw [eq_true hτ, ite_true]
      have hm := hbase.mul hreg_prod
      rwa [add_zero] at hm
    · simp_rw [eq_false hτ, ite_false, one_mul]
      exact hreg_prod
  euler_product_congr P₁ P₂ τ S hS hden _ _ := by
    obtain ⟨v₀, hv₀⟩ := exists_notMem_of_infinite S
    have hv₁₂ : v₀ ∉ isobaricBadLocus F P₁ ∪ isobaricBadLocus F P₂ :=
      fun hm => hv₀ (hS (Finset.mem_union_left _ hm))
    have hvτ : v₀ ∉ F.badLocus (F.dualOf τ) := by
      rw [F.badLocus_dual]
      exact fun hm => hv₀ (hS (Finset.mem_union_right _ hm))
    have hsat_eq := multiset_eq_of_multisetRankinDenom_eq_of_powerSum_ne_zero
      (zero_not_mem_isobaricSatake F P₁ v₀ fun hm => hv₁₂ (Finset.mem_union_left _ hm))
      (zero_not_mem_isobaricSatake F P₂ v₀ fun hm => hv₁₂ (Finset.mem_union_right _ hm))
      (F.zero_not_mem_localSatake (F.dualOf τ) v₀ hvτ)
      (hpow_nz (F.dualOf τ) v₀ hvτ) (hden v₀ hv₀)
    rw [hsep P₁ P₂ v₀ hv₁₂ hsat_eq]
private theorem multiset_count_finset_sum {α : Type*} (z : ℂ) (s : Finset α)
    (f : α → Multiset ℂ) :
    Multiset.count z (∑ x ∈ s, f x) = ∑ x ∈ s, Multiset.count z (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]

/-! #### 7.1 Producer 1: Rank-1 Quadratic Satake Realization over `Nat.Primes` (`Bool`) -/

/-- Everywhere-unramified rank-`1` quadratic Satake family over `Nat.Primes` (`false ↦ {1}`,
`true ↦ {-1}`). -/
@[expose] def quadCharPrimeSatakeFamily : SatakeFamily Nat.Primes Bool where
  degreeOf _ := 1
  degreeOf_pos _ := Nat.zero_lt_one
  dualOf b := b
  dualOf_involutive _ := rfl
  badLocus _ := ∅
  localSatake b _ := if b then {-1} else {1}
  card_localSatake b _ _ := Bool.rec rfl rfl b
  zero_not_mem_localSatake b _ _ := Bool.rec (by simp) (by simp) b
  dual_localSatake b _ _ := Bool.rec (by simp) (by simp) b
  badLocus_dual _ := rfl
/-- Single-prime separation of isobaric sums in `quadCharPrimeSatakeFamily` via `(card, p₁)`. -/
theorem quadCharPrime_sep (P₁ P₂ : Bool →₀ ℕ) (p : Nat.Primes)
    (hsat : isobaricSatake quadCharPrimeSatakeFamily P₁ p =
      isobaricSatake quadCharPrimeSatakeFamily P₂ p) : P₁ = P₂ := by
  have hexp : ∀ P : Bool →₀ ℕ, isobaricSatake quadCharPrimeSatakeFamily P p =
      P false • ({1} : Multiset ℂ) + P true • ({-1} : Multiset ℂ) := fun P => by
    have hP : P = Finsupp.single false (P false) + Finsupp.single true (P true) :=
      Finsupp.ext fun b => Bool.rec (by simp) (by simp) b
    conv_lhs => rw [hP]
    rw [isobaricSatake_add, isobaricSatake_single, isobaricSatake_single]
    rfl
  have hcard : ∀ P : Bool →₀ ℕ,
      (isobaricSatake quadCharPrimeSatakeFamily P p).card = P false + P true := fun P => by
    rw [hexp P]
    simp
  have htr : ∀ P : Bool →₀ ℕ,
      (multisetPowerSum (isobaricSatake quadCharPrimeSatakeFamily P p) 1).re =
        (P false : ℝ) - (P true : ℝ) := fun P => by
    rw [hexp P]
    simp [Multiset.sum_nsmul]
    ring
  have eq0 : (P₁ false : ℝ) + (P₁ true : ℝ) = (P₂ false : ℝ) + (P₂ true : ℝ) := by
    exact_mod_cast (hcard P₁).symm.trans (hsat ▸ hcard P₂)
  have eq1 : (P₁ false : ℝ) - (P₁ true : ℝ) = (P₂ false : ℝ) - (P₂ true : ℝ) := by
    rw [← htr P₁, hsat, htr P₂]
  exact Finsupp.ext fun b => Bool.rec
    (Nat.cast_injective (R := ℝ) (by linarith))
    (Nat.cast_injective (R := ℝ) (by linarith)) b
/-- **Concrete Realization 1**: rank-`1` quadratic `EulerianRankinRealization` over `Nat.Primes`
indexed by `Bool` with baseline `riemannZeta`. -/
@[expose] noncomputable def quadCharPrimeRealization : EulerianRankinRealization Nat.Primes Bool :=
  canonicalEulerianRealization quadCharPrimeSatakeFamily
    (fun p : Nat.Primes => ((p : ℕ) : ℝ)) (fun p => by exact_mod_cast p.2.one_lt)
    (fun σ : ℝ => riemannZeta (σ : ℂ)) hasPoleOrder_riemannZeta
    (fun b _ _ α hα => by
      cases b
      · change α ∈ ({1} : Multiset ℂ) at hα
        rw [Multiset.mem_singleton.mp hα, norm_one]
      · change α ∈ ({-1} : Multiset ℂ) at hα
        rw [Multiset.mem_singleton.mp hα, norm_neg, norm_one])
    (fun b _ _ k _ => by
      cases b
      · change multisetPowerSum {1} k ≠ 0
        simp
      · change multisetPowerSum {-1} k ≠ 0
        rw [multisetPowerSum_singleton]
        exact pow_ne_zero k (by norm_num))
    (fun P₁ P₂ p _ hsat => quadCharPrime_sep P₁ P₂ p hsat)
/-- Unramified bad locus and unconditional Isobaric Uniqueness for `quadCharPrimeRealization`. -/
theorem quadCharPrime_isobaric_uniqueness (b : Bool) (P₁ P₂ : Bool →₀ ℕ) :
    quadCharPrimeRealization.satake.badLocus b = ∅ ∧
      (AgreeCofinitely (isobaricSatake quadCharPrimeRealization.satake P₁)
          (isobaricSatake quadCharPrimeRealization.satake P₂) ↔ P₁ = P₂) :=
  ⟨rfl, agreeCofinitely_isobaricSatake_iff_eq_of_realization quadCharPrimeRealization P₁ P₂⟩

/-! #### 7.2 Producer 2: Multi-Rank (`GL_1`, `GL_2`, `GL_3`) Tempered Realization -/

/-- Local tempered Satake multisets `{1}`, `{-1, -1}`, and `{1, i, -i}` indexed by `Fin 3`. -/
@[expose] noncomputable def temperedMultiRankMultiset (i : Fin 3) : Multiset ℂ :=
  match i.1 with
  | 0 => {1}
  | 1 => (-1 : ℂ) ::ₘ {-1}
  | _ => (1 : ℂ) ::ₘ Complex.I ::ₘ {-Complex.I}
/-- Everywhere-unramified multi-rank (`GL_1`, `GL_2`, `GL_3`) tempered `SatakeFamily` over
`Nat.Primes`. -/
@[expose] noncomputable def temperedMultiRankSatakeFamily : SatakeFamily Nat.Primes (Fin 3) where
  degreeOf i := i.1 + 1
  degreeOf_pos i := Nat.succ_pos i.1
  dualOf i := i
  dualOf_involutive _ := rfl
  badLocus _ := ∅
  localSatake i _ := temperedMultiRankMultiset i
  card_localSatake i _ _ := by
    fin_cases i
    · rfl
    · rfl
    · rfl
  zero_not_mem_localSatake i _ _ := by
    fin_cases i
    · simp [temperedMultiRankMultiset]
    · simp only [temperedMultiRankMultiset, Multiset.mem_cons, Multiset.mem_singleton, not_or]
      exact ⟨by norm_num, by norm_num⟩
    · simp only [temperedMultiRankMultiset, Multiset.mem_cons, Multiset.mem_singleton, not_or]
      exact ⟨zero_ne_one, Ne.symm Complex.I_ne_zero,
        fun h => Complex.I_ne_zero (neg_eq_zero.mp h.symm)⟩
  dual_localSatake i _ _ := by
    have hI : starRingEnd ℂ Complex.I = -Complex.I := Complex.ext (by simp) (by simp)
    fin_cases i
    · simp [temperedMultiRankMultiset]
    · simp [temperedMultiRankMultiset]
    · change _ = ((1 : ℂ) ::ₘ Complex.I ::ₘ {-Complex.I}).map (starRingEnd ℂ)
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton, map_one, map_neg, hI,
        neg_neg]
      exact congrArg ((1 : ℂ) ::ₘ ·) (Multiset.pair_comm Complex.I (-Complex.I))
  badLocus_dual _ := rfl
/-- Unit-circle bound `‖α‖ ≤ 1` on every eigenvalue of `temperedMultiRankMultiset`. -/
theorem temperedMultiRank_norm_le_one (i : Fin 3) {α : ℂ}
    (hα : α ∈ temperedMultiRankMultiset i) : ‖α‖ ≤ 1 := by
  fin_cases i
  · rw [Multiset.mem_singleton.mp hα, norm_one]
  · simp only [temperedMultiRankMultiset, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hα
    rw [hα, norm_neg, norm_one]
  · simp only [temperedMultiRankMultiset, Multiset.mem_cons, Multiset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl
    · rw [norm_one]
    · rw [Complex.norm_I]
    · rw [norm_neg, Complex.norm_I]
/-- Nonvanishing of `multisetPowerSum (temperedMultiRankMultiset i) k` for every `k : ℕ`. -/
theorem temperedMultiRank_powerSum_ne_zero (i : Fin 3) (k : ℕ) :
    multisetPowerSum (temperedMultiRankMultiset i) k ≠ 0 := by
  fin_cases i
  · change multisetPowerSum {1} k ≠ 0
    simp
  · change multisetPowerSum ((-1 : ℂ) ::ₘ {-1}) k ≠ 0
    rw [multisetPowerSum_cons, multisetPowerSum_singleton, ← two_mul]
    exact mul_ne_zero (by norm_num) (pow_ne_zero k (by norm_num))
  · change multisetPowerSum ((1 : ℂ) ::ₘ Complex.I ::ₘ {-Complex.I}) k ≠ 0
    rw [multisetPowerSum_cons, multisetPowerSum_cons, multisetPowerSum_singleton, one_pow,
      ← add_assoc]
    intro h0
    let a : ℂ := Complex.I ^ k
    let b : ℂ := (-Complex.I) ^ k
    let c : ℂ := (-1 : ℂ) ^ k
    have hab : a * b = 1 := by
      dsimp only [a, b]
      rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
    have ha2 : a ^ 2 = c := by
      dsimp only [a, c]
      rw [← pow_mul, mul_comm k 2, pow_mul, Complex.I_sq]
    have hb2 : b ^ 2 = c := by
      dsimp only [b, c]
      rw [← pow_mul, mul_comm k 2, pow_mul, neg_sq, Complex.I_sq]
    have hc2 : c ^ 2 = 1 := by
      dsimp only [c]
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    have h0' : 1 + a + b = 0 := h0
    have h2c : 2 * c + 1 = 0 := by linear_combination (a + b - 1) * h0' - ha2 - hb2 - 2 * hab
    have h3 : (3 : ℂ) = 0 := by linear_combination (2 * c - 1) * h2c - 4 * hc2
    norm_num at h3
/-- Single-prime separation of isobaric sums in `temperedMultiRankSatakeFamily` via
`(card, p₁, p₂)`. -/
theorem temperedMultiRank_sep (P₁ P₂ : Fin 3 →₀ ℕ) (p : Nat.Primes)
    (hsat : isobaricSatake temperedMultiRankSatakeFamily P₁ p =
      isobaricSatake temperedMultiRankSatakeFamily P₂ p) : P₁ = P₂ := by
  have hexp : ∀ P : Fin 3 →₀ ℕ, isobaricSatake temperedMultiRankSatakeFamily P p =
      P 0 • temperedMultiRankMultiset 0 + P 1 • temperedMultiRankMultiset 1 +
        P 2 • temperedMultiRankMultiset 2 := fun P => by
    have hP : P = Finsupp.single 0 (P 0) + Finsupp.single 1 (P 1) + Finsupp.single 2 (P 2) := by
      ext i
      fin_cases i
      · simp
      · simp
      · simp
    conv_lhs => rw [hP]
    rw [isobaricSatake_add, isobaricSatake_add, isobaricSatake_single, isobaricSatake_single,
      isobaricSatake_single]
    rfl
  have hcard : ∀ P : Fin 3 →₀ ℕ,
      (isobaricSatake temperedMultiRankSatakeFamily P p).card = P 0 + 2 * P 1 + 3 * P 2 :=
    fun P => by
      rw [hexp P]
      simp [temperedMultiRankMultiset]
      omega
  have htr1 : ∀ P : Fin 3 →₀ ℕ,
      (multisetPowerSum (isobaricSatake temperedMultiRankSatakeFamily P p) 1).re =
        (P 0 : ℝ) - 2 * (P 1 : ℝ) + (P 2 : ℝ) := fun P => by
    rw [hexp P]
    simp [temperedMultiRankMultiset, Multiset.sum_nsmul]
    ring
  have htr2 : ∀ P : Fin 3 →₀ ℕ,
      (multisetPowerSum (isobaricSatake temperedMultiRankSatakeFamily P p) 2).re =
        (P 0 : ℝ) + 2 * (P 1 : ℝ) - (P 2 : ℝ) := fun P => by
    rw [hexp P]
    simp [temperedMultiRankMultiset, Complex.I_sq]
    ring
  have eq0 : (P₁ 0 : ℝ) + 2 * (P₁ 1 : ℝ) + 3 * (P₁ 2 : ℝ) =
      (P₂ 0 : ℝ) + 2 * (P₂ 1 : ℝ) + 3 * (P₂ 2 : ℝ) := by
    exact_mod_cast (hcard P₁).symm.trans (hsat ▸ hcard P₂)
  have eq1 : (P₁ 0 : ℝ) - 2 * (P₁ 1 : ℝ) + (P₁ 2 : ℝ) =
      (P₂ 0 : ℝ) - 2 * (P₂ 1 : ℝ) + (P₂ 2 : ℝ) := by rw [← htr1 P₁, hsat, htr1 P₂]
  have eq2 : (P₁ 0 : ℝ) + 2 * (P₁ 1 : ℝ) - (P₁ 2 : ℝ) =
      (P₂ 0 : ℝ) + 2 * (P₂ 1 : ℝ) - (P₂ 2 : ℝ) := by rw [← htr2 P₁, hsat, htr2 P₂]
  have h0_r : (P₁ 0 : ℝ) = (P₂ 0 : ℝ) := by linarith
  have h1_r : (P₁ 1 : ℝ) = (P₂ 1 : ℝ) := by linarith
  have h2_r : (P₁ 2 : ℝ) = (P₂ 2 : ℝ) := by linarith
  ext i
  fin_cases i
  · exact Nat.cast_injective (R := ℝ) h0_r
  · exact Nat.cast_injective (R := ℝ) h1_r
  · exact Nat.cast_injective (R := ℝ) h2_r
/-- **Concrete Realization 2**: multi-rank (`GL_1`, `GL_2`, `GL_3`) tempered
`EulerianRankinRealization` over `Nat.Primes` with baseline `riemannZeta`. -/
@[expose] noncomputable def temperedMultiRankRealization :
    EulerianRankinRealization Nat.Primes (Fin 3) :=
  canonicalEulerianRealization temperedMultiRankSatakeFamily
    (fun p : Nat.Primes => ((p : ℕ) : ℝ)) (fun p => by exact_mod_cast p.2.one_lt)
    (fun σ : ℝ => riemannZeta (σ : ℂ)) hasPoleOrder_riemannZeta
    (fun i _ _ _ hα => temperedMultiRank_norm_le_one i hα)
    (fun i _ _ k _ => temperedMultiRank_powerSum_ne_zero i k)
    (fun P₁ P₂ p _ hsat => temperedMultiRank_sep P₁ P₂ p hsat)
/-- Analytic separation of irreducible `GL_3` (`single 2 1`) from reducible `GL_1 ⊞ GL_2`
(`single 0 1 + single 1 1`) in `temperedMultiRankRealization`: equal degree `3`, self-pole orders
`1` vs `2`, and failure of cofinite Satake agreement. -/
theorem temperedMultiRank_gl3_vs_gl1_add_gl2 :
    let P_irr : Fin 3 →₀ ℕ := Finsupp.single 2 1
    let P_red : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    isobaricTotalDegree temperedMultiRankRealization.satake P_irr = 3 ∧
      isobaricTotalDegree temperedMultiRankRealization.satake P_red = 3 ∧
      HasPoleOrder (isobaricPartialL temperedMultiRankRealization ∅ P_irr P_irr) 1 ∧
      HasPoleOrder (isobaricPartialL temperedMultiRankRealization ∅ P_red P_red) 2 ∧
      ¬ AgreeCofinitely (isobaricSatake temperedMultiRankRealization.satake P_irr)
        (isobaricSatake temperedMultiRankRealization.satake P_red) := by
  intro P_irr P_red
  have hbad_empty : ∀ P : Fin 3 →₀ ℕ,
      isobaricBadLocus temperedMultiRankRealization.satake P = ∅ := fun P => by
    ext v
    simp [isobaricBadLocus_def, temperedMultiRankRealization, canonicalEulerianRealization,
      temperedMultiRankSatakeFamily]
  have hadm_irr : isobaricBadLocus temperedMultiRankRealization.satake P_irr ⊆ ∅ := by
    rw [hbad_empty]
  have hadm_red : isobaricBadLocus temperedMultiRankRealization.satake P_red ∪
      isobaricBadLocus temperedMultiRankRealization.satake P_red ⊆ ∅ := by
    rw [hbad_empty]
    simp
  have hord_red :
      virtualRankinPairing (effectiveEmbed P_red) (effectiveEmbed P_red) = 2 := by
    dsimp only [P_red]
    rw [map_add, effectiveEmbed_single, effectiveEmbed_single,
      virtualRankinPairing_add_left, virtualRankinPairing_add_right,
      virtualRankinPairing_add_right, virtualRankinPairing_single_single,
      virtualRankinPairing_single_single, virtualRankinPairing_single_single,
      virtualRankinPairing_single_single]
    decide
  refine ⟨by simp [P_irr, temperedMultiRankRealization, canonicalEulerianRealization,
      temperedMultiRankSatakeFamily],
    by simp [P_red, temperedMultiRankRealization, canonicalEulerianRealization,
      temperedMultiRankSatakeFamily],
    (hasPoleOrder_self_isobaricPartialL_eq_one_iff temperedMultiRankRealization hadm_irr).mpr
      ⟨2, rfl⟩,
    hord_red ▸ hasPoleOrder_isobaricPartialL temperedMultiRankRealization P_red P_red hadm_red, ?_⟩
  rw [agreeCofinitely_isobaricSatake_iff_eq_of_realization]
  intro heq
  have hval := congrArg (fun P : Fin 3 →₀ ℕ => P 2) heq
  simp [P_irr, P_red] at hval

/-! #### 7.3 Producer 3: All-Rank Ramified-Conductor Realization over `ℕ` -/

/-- All-rank (`degreeOf π = π + 1`) ramified-conductor `SatakeFamily` over `(ℕ, ℕ)` with
`badLocus π = Finset.range π`, degenerate `{0}` at `v < π`, and `(π + 1)` copies of `(2⁻¹)^π` at
unramified places `v ≥ π`. -/
@[expose] noncomputable def ramifiedDyadicSatakeFamily : SatakeFamily ℕ ℕ where
  degreeOf π := π + 1
  degreeOf_pos π := Nat.succ_pos π
  dualOf π := π
  dualOf_involutive _ := rfl
  badLocus π := Finset.range π
  localSatake π v := if v < π then {0} else Multiset.replicate (π + 1) (((2 : ℂ)⁻¹) ^ π)
  card_localSatake π v hv := by
    have hnotlt : ¬ v < π := by simpa only [Finset.mem_range] using hv
    simp [hnotlt]
  zero_not_mem_localSatake π v hv hmem := by
    have hnotlt : ¬ v < π := by simpa only [Finset.mem_range] using hv
    simp only [hnotlt, ↓reduceIte, Multiset.mem_replicate] at hmem
    exact pow_ne_zero π (inv_ne_zero (by norm_num)) hmem.2.symm
  dual_localSatake π v hv := by
    have hnotlt : ¬ v < π := by simpa only [Finset.mem_range] using hv
    simp [hnotlt, Multiset.map_replicate, map_pow, map_inv₀, map_ofNat]
  badLocus_dual _ := rfl
private theorem two_inv_pow_injective : Function.Injective (fun π : ℕ => (((2 : ℂ)⁻¹) ^ π)) := by
  intro a b hab
  have hinv := congrArg Inv.inv hab
  rw [← inv_pow, ← inv_pow, inv_inv] at hinv
  have hnat : ((2 ^ a : ℕ) : ℂ) = ((2 ^ b : ℕ) : ℂ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hinv
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.cast_injective hnat)
private theorem ramifiedDyadic_count_unramified (P : ℕ →₀ ℕ) (v : ℕ)
    (hv : v ∉ isobaricBadLocus ramifiedDyadicSatakeFamily P) (π : ℕ) :
    Multiset.count (((2 : ℂ)⁻¹) ^ π) (isobaricSatake ramifiedDyadicSatakeFamily P v) =
      P π * (π + 1) := by
  rw [isobaricSatake_eq_sum_support, multiset_count_finset_sum]
  trans (∑ σ ∈ P.support, if σ = π then P π * (π + 1) else 0)
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    have hvσ : ¬ v < σ := by
      simpa only [ramifiedDyadicSatakeFamily, Finset.mem_range] using
        notMem_badLocus_of_notMem_isobaricBadLocus hv hσ
    change Multiset.count (((2 : ℂ)⁻¹) ^ π)
      (P σ • if v < σ then {0} else Multiset.replicate (σ + 1) (((2 : ℂ)⁻¹) ^ σ)) = _
    simp only [hvσ, ↓reduceIte, Multiset.count_nsmul, Multiset.count_replicate,
      two_inv_pow_injective.eq_iff, eq_comm]
    split_ifs with heq
    · subst heq
      rfl
    · exact Nat.mul_zero (P σ)
  · by_cases hπ : π ∈ P.support
    · rw [Finset.sum_ite_eq' P.support π]
      simp [hπ]
    · rw [Finset.sum_ite_eq' P.support π, Finsupp.notMem_support_iff.mp hπ, zero_mul]
      simp [hπ]
/-- Single-place unramified separation of isobaric sums in `ramifiedDyadicSatakeFamily`. -/
theorem ramifiedDyadic_sep (P₁ P₂ : ℕ →₀ ℕ) {v : ℕ}
    (hv : v ∉ isobaricBadLocus ramifiedDyadicSatakeFamily P₁ ∪
      isobaricBadLocus ramifiedDyadicSatakeFamily P₂)
    (hsat : isobaricSatake ramifiedDyadicSatakeFamily P₁ v =
      isobaricSatake ramifiedDyadicSatakeFamily P₂ v) : P₁ = P₂ := by
  ext π
  have hc : P₁ π * (π + 1) = P₂ π * (π + 1) := by
    rw [← ramifiedDyadic_count_unramified P₁ v (fun hm => hv (Finset.mem_union_left _ hm)) π, hsat,
      ramifiedDyadic_count_unramified P₂ v (fun hm => hv (Finset.mem_union_right _ hm)) π]
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos π) hc
/-- **Concrete Realization 3**: all-rank ramified-conductor `EulerianRankinRealization` over
`(ℕ, ℕ)` with `badLocus π = Finset.range π` and unfolded Whittaker baseline. -/
@[expose] noncomputable def ramifiedConductorRealization : EulerianRankinRealization ℕ ℕ :=
  canonicalEulerianRealization ramifiedDyadicSatakeFamily
    (fun v : ℕ => (v + 2 : ℝ)) (fun v => by linarith)
    (whittakerRankinReal unitWhittaker unitWhittaker)
    hasPoleOrderAtOne_whittakerRankinReal_unitWhittaker.hasPoleOrder
    (fun π v hv α hα => by
      have hnotlt : ¬ v < π := by simpa only [ramifiedDyadicSatakeFamily, Finset.mem_range] using hv
      simp only [ramifiedDyadicSatakeFamily, hnotlt, ↓reduceIte, Multiset.mem_replicate] at hα
      rw [hα.2, norm_pow, norm_inv, Complex.norm_ofNat]
      exact pow_le_one₀ (by positivity) (by norm_num))
    (fun τ v hv k _ => by
      have hnotlt : ¬ v < τ := by simpa only [ramifiedDyadicSatakeFamily, Finset.mem_range] using hv
      simp only [ramifiedDyadicSatakeFamily, hnotlt, ↓reduceIte, multisetPowerSum_replicate]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero τ))
        (pow_ne_zero k (pow_ne_zero τ (inv_ne_zero (by norm_num)))))
    (fun P₁ P₂ _ hv hsat => ramifiedDyadic_sep P₁ P₂ hv hsat)
/-- Verification of `badLocus π = Finset.range π`, degenerate `{0}` ramification on `v < π`, and
unconditional Isobaric Strong Multiplicity One for `ramifiedConductorRealization`. -/
theorem ramifiedConductor_badLocus_and_uniqueness (π : ℕ) (P₁ P₂ : ℕ →₀ ℕ) :
    ramifiedConductorRealization.satake.badLocus π = Finset.range π ∧
      (∀ v ∈ ramifiedConductorRealization.satake.badLocus π,
        (0 : ℂ) ∈ ramifiedConductorRealization.satake.localSatake π v) ∧
      (AgreeCofinitely (isobaricSatake ramifiedConductorRealization.satake P₁)
          (isobaricSatake ramifiedConductorRealization.satake P₂) ↔ P₁ = P₂) := by
  refine ⟨rfl, fun v hv => ?_,
    agreeCofinitely_isobaricSatake_iff_eq_of_realization ramifiedConductorRealization P₁ P₂⟩
  have hlt : v < π := Finset.mem_range.mp hv
  simp [ramifiedConductorRealization, canonicalEulerianRealization, ramifiedDyadicSatakeFamily, hlt]

/-! #### 7.4 Sharpness Counterexamples: Finite Place Set `Fin 3` & Stein Boundary `θ = 1/2` -/

/-- **Sharpness of `[Infinite Place]` for `EulerianRankinRealization`**: `finitePlaceSatakeFamily`
on `Place = Fin 3` cannot be upgraded to any `EulerianRankinRealization (Fin 3) Bool`. -/
theorem not_exists_realization_finitePlaceSatakeFamily :
    ¬ ∃ R : EulerianRankinRealization (Fin 3) Bool, R.satake = finitePlaceSatakeFamily := by
  rintro ⟨R, hR⟩
  have hfalse_true : AgreeCofinitely (R.satake.localSatake false) (R.satake.localSatake true) := by
    rw [hR]
    exact finitePlace_agreeCofinitely_false_true
  exact Bool.false_ne_true
    ((agreeCofinitely_localSatake_iff_eq_of_realization R false true).mp hfalse_true)
/-- On `Fin 3`, the rank-`1` and rank-`2` constituents of `finitePlaceSatakeFamily` agree
cofinitely across all positive-degree power sums despite `1 ≠ 2`. -/
theorem finitePlace_powerSum_agreeCofinitely_counterexample :
    finitePlaceSatakeFamily.degreeOf false ≠ finitePlaceSatakeFamily.degreeOf true ∧
      AgreeCofinitely
        (fun (v : Fin 3) (k : ℕ) =>
          if k = 0 then (0 : ℂ) else
            multisetPowerSum (finitePlaceSatakeFamily.localSatake false v) k)
        (fun (v : Fin 3) (k : ℕ) =>
          if k = 0 then (0 : ℂ) else
            multisetPowerSum (finitePlaceSatakeFamily.localSatake true v) k) :=
  ⟨by decide, agreeCofinitely_of_finite _ _⟩
/-- Rank-`2` Satake multiset `{2, 1/2}` at the forbidden Stein boundary `θ = 1/2` (`q = 4`). -/
@[expose] noncomputable def steinBoundaryMultiset : Multiset ℂ :=
  tupleSatakeMultiset steinBoundaryTuple
/-- `steinBoundaryMultiset` has cardinality `2`. -/
@[scoped simp] theorem card_steinBoundaryMultiset : steinBoundaryMultiset.card = 2 :=
  card_tupleSatakeMultiset steinBoundaryTuple
/-- `(0 : ℂ)` does not belong to `steinBoundaryMultiset`. -/
theorem zero_not_mem_steinBoundaryMultiset : (0 : ℂ) ∉ steinBoundaryMultiset := by
  rw [steinBoundaryMultiset, zero_not_mem_tupleSatakeMultiset_iff, Fin.forall_fin_two]
  simp [steinBoundaryTuple_def]
/-- At `σ = 1` (`q = 4`), `multisetRankinDenom` of `steinBoundaryMultiset` with itself vanishes. -/
theorem multisetRankinDenom_steinBoundaryMultiset_at_one :
    multisetRankinDenom steinBoundaryMultiset steinBoundaryMultiset
      ((((4 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ)) = 0 := by
  rw [steinBoundaryMultiset, multisetRankinDenom_tupleSatakeMultiset]
  have hquarter : ((((4 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ)) = (1 / 4 : ℂ) := by
    rw [Real.rpow_neg_one]
    push_cast
    ring
  rw [hquarter]
  exact localRankinDenom_steinBoundaryTuple_quarter
/-- **Sharpness of Strict Jacquet–Shalika Bound `θ < 1/2`**: at `θ = 1/2` (`q = 4`), the local
Euler factor of `steinBoundaryMultiset` violates `IsRegularNonvanishingAtOne`. -/
theorem not_isRegularNonvanishingAtOne_steinBoundary :
    ¬ IsRegularNonvanishingAtOne (fun σ : ℝ =>
      (multisetRankinDenom steinBoundaryMultiset steinBoundaryMultiset
        ((((4 : ℝ) ^ (-σ) : ℝ) : ℂ)))⁻¹) := by
  rintro ⟨h1, _⟩
  dsimp only at h1
  rw [multisetRankinDenom_steinBoundaryMultiset_at_one, inv_zero] at h1
  exact h1 rfl

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.IsobaricPoleCancellation
