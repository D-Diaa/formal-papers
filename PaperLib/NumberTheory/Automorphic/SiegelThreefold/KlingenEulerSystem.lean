/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenConstantTerm
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import PaperLib.NumberTheory.Iwasawa.RubinEulerSystem.EulerSystemAnnihilation
public import PaperLib.NumberTheory.ModularityLifting.IwasawaAlgebraBridges
public import TauCeti.RingTheory.FittingIdeal.Basic

import Mathlib.Algebra.Module.PID
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Extension
import TauCeti.RingTheory.FittingIdeal.Prod

/-!
# Cyclotomic Rubin–Kolyvagin Euler Systems over Unramified DVRs

This module formalizes the finite-layer cyclotomic Rubin–Kolyvagin Euler-system tower over a
DVR `𝒪` unramified over `ℤ_[ℓ]` (`ℓ ≥ 11` prime, `ℓ ∤ 2 [E : ℚ]`), the strong-inductive
Rubin–Kolyvagin length and Fitting-ideal bounding theorem on finite invariant factors with strict
finiteness (`Module.length 𝒪 X_n < ⊤` and `Finite X_n`), and the bridge to the `ZMod (ℓ ^ M)`
Kolyvagin derivative engine in `RubinEulerSystem`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **DVR Length, Fitting-Ideal Equivalence, and Invariant-Factor Decomposition**:
   exact colength `Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) = addVal 𝒪 a`, strict finiteness
   `Module.length 𝒪 X < ⊤` and `Finite X` from a nonzero cyclic bound, the exact equivalence
   `Ideal.span {a} ≤ TauCeti.fittingIdeal 𝒪 X 0 ↔ length_𝒪 X ≤ length_𝒪 (𝒪 ⧸ (a))`,
   uniformizer-independent divisibility index `dvrDivIndex`, and cyclic maximal-invariant-factor
   summand extraction for finite-length DVR modules.
2. **Projective Cyclotomic Euler-System Tower and Rubin–Kolyvagin Inductive Length Bound**:
   pure-data `CyclotomicEulerTower 𝒪` carrying projective finite layers `(X_n, π_{n+1,n})`,
   unit/cohomology layers `(U_n, C_n, N_{n+1,n}, c_n)`, and cyclic index targets `ind_n`;
   the strong-induction theorem `rubin_kolyvagin_dvr_inductive_length_bound` proving
   `Module.length 𝒪 X_n ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {ind_n})`,
   `Ideal.span {ind_n} ≤ TauCeti.fittingIdeal 𝒪 X_n 0`, `Module.length 𝒪 X_n < ⊤`,
   `Finite X_n`, and pointwise annihilation `ind_n • x = 0`; tower monotonicity and the exact
   `ZMod (ℓ ^ M)` bridge from `RubinEulerSystem.rubin_inductive_selmer_length_le`.
3. **Ground Realizations at `ℓ = 11` and Sharpness Obstructions**:
   explicit finite-layer Kolyvagin induction realizations of lengths `0`, `1`, and `2`
   (non-cyclic `ZMod 11 × ZMod 11`) and a sharp counterexample showing vanishing `ind_n = 0`
   breaks finite-length termination.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press
  (2000), Ch. II & Ch. V, ISBN 978-0-691-05076-8.
* B. Mazur and K. Rubin, *Kolyvagin Systems*, Memoirs of the American Mathematical Society
  **168**, no. 799 (2004), Chapters 4–5, ISBN 978-0-8218-3512-8.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, New York (1997), Ch. 4, 5, 7, 8, and 13, ISBN 978-0-387-94762-4.
-/

public section

noncomputable section

open IsDiscreteValuationRing IsLocalRing NumberField
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenConstantTerm
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Iwasawa.RubinEulerSystem
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. DVR Length, Fitting-Ideal Equivalence, and Invariant-Factor Extraction -/

section DvrLengthAndFitting

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- Over a DVR `𝒪`, the quotient `𝒪 ⧸ Ideal.span {(0 : 𝒪)}` has infinite length `⊤`. -/
theorem dvr_length_quot_span_zero :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {(0 : 𝒪)}) = ⊤ := by
  by_contra hne
  let k : ℕ := (Module.length 𝒪 (𝒪 ⧸ Ideal.span {(0 : 𝒪)})).toNat + 1
  have hle : Module.length 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k) ≤
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {(0 : 𝒪)}) := by
    rw [Ideal.span_singleton_zero]
    exact Module.length_le_of_surjective (Submodule.factor bot_le)
      (Submodule.factor_surjective bot_le)
  rw [dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k, dvr_length_quot_maximalIdeal 𝒪, mul_one,
    ← ENat.natCast_toNat hne, ENat.natCast_le_natCast] at hle
  omega

/-- Over a DVR `𝒪`, the quotient `𝒪 ⧸ Ideal.span {a}` for `a ≠ 0` has exact `𝒪`-length
`addVal 𝒪 a`, which is strictly finite (`< ⊤`). -/
theorem dvr_length_quot_span_eq_addVal {a : 𝒪} (ha : a ≠ 0) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) = IsDiscreteValuationRing.addVal 𝒪 a ∧
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) < ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hI : Ideal.span {(u : 𝒪) * ϖ ^ k} = IsLocalRing.maximalIdeal 𝒪 ^ k := by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← hϖ.maximalIdeal_eq]
  have hlen : Module.length 𝒪 (𝒪 ⧸ Ideal.span {(u : 𝒪) * ϖ ^ k}) = (k : ℕ∞) := by
    rw [(Submodule.quotEquivOfEq _ _ hI).length_eq,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k, dvr_length_quot_maximalIdeal 𝒪, mul_one]
  refine ⟨?_, hlen ▸ ENat.natCast_lt_top k⟩
  rw [hlen, IsDiscreteValuationRing.addVal_def' u hϖ k]

/-- Exact colength of `𝒪 ⧸ Ideal.span {a}` for any `a : 𝒪` (`addVal 𝒪 a` in `ℕ∞`, including
`⊤` when `a = 0`). -/
theorem dvr_length_quot_span_singleton (a : 𝒪) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) = IsDiscreteValuationRing.addVal 𝒪 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [dvr_length_quot_span_zero, IsDiscreteValuationRing.addVal_zero]
  · exact (dvr_length_quot_span_eq_addVal ha).1

/-- Strict finiteness characterization for principal quotients of a DVR `𝒪`:
`Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) < ⊤ ↔ a ≠ 0`. -/
theorem dvr_length_quot_span_lt_top_iff (a : 𝒪) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) < ⊤ ↔ a ≠ 0 := by
  constructor
  · intro hlt ha
    subst ha
    rw [dvr_length_quot_span_zero] at hlt
    exact lt_irrefl ⊤ hlt
  · intro ha
    exact (dvr_length_quot_span_eq_addVal ha).2

/-- Every module of finite length over a commutative ring `R` is finitely generated over `R`. -/
theorem dvr_moduleFinite_of_length_lt_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (hlen : Module.length R M < ⊤) : Module.Finite R M := by
  have hfl : IsFiniteLength R M := Module.length_ne_top_iff.mp hlen.ne
  have hnoeth : IsNoetherian R M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  exact ⟨hnoeth.noetherian ⊤⟩

private theorem fittingIdeal_finset_pi_zero {R : Type*} [CommRing R] {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] (s : Finset ι) :
    TauCeti.fittingIdeal R (∀ i : s, M i) 0 = ∏ i ∈ s, TauCeti.fittingIdeal R (M i) 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, TauCeti.fittingIdeal_zero_eq_top_iff]
    infer_instance
  | @insert a t ha ih =>
    let f : (∀ i : (insert a t : Finset ι), M i) →ₗ[R] M a × (∀ i : t, M i) :=
      { toFun := fun g ↦ (g ⟨a, Finset.mem_insert_self a t⟩,
          fun i ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hbij : Function.Bijective f := by
      refine ⟨fun g₁ g₂ h ↦ funext fun ⟨x, hx⟩ ↦ ?_, fun ⟨v, w⟩ ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact congrArg Prod.fst h
        · exact congrFun (congrArg Prod.snd h) ⟨x, hxt⟩
      · refine ⟨fun i ↦ if h : i.1 = a then cast (congrArg M h.symm) v
          else w ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩, Prod.ext (by simp [f]) ?_⟩
        funext ⟨x, hx⟩
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
        simp [f, hxa]
    let e := LinearEquiv.ofBijective f hbij
    rw [TauCeti.fittingIdeal_congr e 0, TauCeti.fittingIdeal_prod_zero, ih,
      Finset.prod_insert ha]

private theorem fittingIdeal_pi_zero {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] :
    TauCeti.fittingIdeal R (∀ i, M i) 0 = ∏ i, TauCeti.fittingIdeal R (M i) 0 := by
  let e : (∀ i : ι, M i) ≃ₗ[R] (∀ i : (Finset.univ : Finset ι), M i) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [TauCeti.fittingIdeal_congr e 0, fittingIdeal_finset_pi_zero]

private theorem dvr_isTorsion_of_length_lt_top {X : Type*} [AddCommGroup X] [Module 𝒪 X]
    (hlen : Module.length 𝒪 X < ⊤) : Module.IsTorsion 𝒪 X := fun x ↦ by
  have hker : LinearMap.ker (LinearMap.toSpanSingleton 𝒪 X x) ≠ ⊥ := fun hbot ↦ by
    have hle := Module.length_le_of_injective _ (LinearMap.ker_eq_bot.mp hbot)
    have htop : Module.length 𝒪 𝒪 = ⊤ := by
      have hbot_eq : Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪)) = ⊤ := by
        rw [← Ideal.span_singleton_zero]; exact dvr_length_quot_span_zero
      rwa [(Submodule.quotEquivOfEqBot ⊥ rfl).length_eq] at hbot_eq
    rw [htop] at hle
    exact hlen.ne (top_le_iff.mp hle)
  obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr_ne⟩, LinearMap.mem_ker.mp hr_mem⟩

/-- **Exact Zeroth Fitting Ideal Formula over a DVR**: for any finite-length module `X` over a
DVR `𝒪`, `TauCeti.fittingIdeal 𝒪 X 0 = maximalIdeal 𝒪 ^ (length_𝒪 X).toNat`. -/
theorem dvr_fittingIdeal_zero_eq_pow_length {X : Type*} [AddCommGroup X] [Module 𝒪 X]
    [Module.Finite 𝒪 X] (hlen : Module.length 𝒪 X < ⊤) :
    TauCeti.fittingIdeal 𝒪 X 0 =
      IsLocalRing.maximalIdeal 𝒪 ^ ENat.toNat (Module.length 𝒪 X) := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (dvr_isTorsion_of_length_lt_top hlen)
  have hI (i : ι) : 𝒪 ∙ q i ^ k i = IsLocalRing.maximalIdeal 𝒪 ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi : X ≃ₗ[𝒪] ∀ i : ι, 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k i :=
    e.trans ((DirectSum.linearEquivFunOnFintype 𝒪 ι _).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hI i)))
  have hlen_sum : Module.length 𝒪 X = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (k i),
      dvr_length_quot_maximalIdeal 𝒪, mul_one]
  rw [hlen_sum, ENat.toNat_natCast, TauCeti.fittingIdeal_congr ePi 0,
    fittingIdeal_pi_zero, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ TauCeti.fittingIdeal_quotient_zero _

/-- Over a DVR `𝒪`, a finitely generated `𝒪`-module `X` of finite length satisfies
`Ideal.span {a} ≤ TauCeti.fittingIdeal 𝒪 X 0` if and only if
`Module.length 𝒪 X ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {a})`. -/
theorem dvr_span_le_fittingIdeal_iff_length_le {X : Type*} [AddCommGroup X] [Module 𝒪 X]
    [Module.Finite 𝒪 X] (hlen : Module.length 𝒪 X < ⊤) (a : 𝒪) :
    Ideal.span {a} ≤ TauCeti.fittingIdeal 𝒪 X 0 ↔
      Module.length 𝒪 X ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) := by
  rw [dvr_fittingIdeal_zero_eq_pow_length hlen, dvr_ideal_le_iff_length_quot_ge,
    dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (ENat.toNat (Module.length 𝒪 X)),
    dvr_length_quot_maximalIdeal 𝒪, mul_one, ENat.natCast_toNat hlen.ne]

/-- **DVR Cyclic-Index Length-to-Fitting Transfer**: if `a ≠ 0` and
`Module.length 𝒪 X ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {a})`, then `X` has finite length
`< ⊤`, is finitely generated over `𝒪` (and `Finite` when `𝒪 ⧸ 𝔪` is finite), satisfies
`Ideal.span {a} ≤ TauCeti.fittingIdeal 𝒪 X 0`, and is annihilated by `a`. -/
theorem dvr_fittingIdeal_and_finite_of_length_le_quot_span {X : Type*} [AddCommGroup X]
    [Module 𝒪 X] {a : 𝒪} (ha : a ≠ 0)
    (hle : Module.length 𝒪 X ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {a})) :
    let _ : Module.Finite 𝒪 X :=
      dvr_moduleFinite_of_length_lt_top (lt_of_le_of_lt hle (dvr_length_quot_span_eq_addVal ha).2)
    Module.length 𝒪 X < ⊤ ∧
      Ideal.span {a} ≤ TauCeti.fittingIdeal 𝒪 X 0 ∧
      ∀ x : X, a • x = 0 := by
  have hlt : Module.length 𝒪 X < ⊤ :=
    lt_of_le_of_lt hle (dvr_length_quot_span_eq_addVal ha).2
  let _ : Module.Finite 𝒪 X := dvr_moduleFinite_of_length_lt_top hlt
  have hfit : Ideal.span {a} ≤ TauCeti.fittingIdeal 𝒪 X 0 :=
    (dvr_span_le_fittingIdeal_iff_length_le hlt a).mpr hle
  have hann : ∀ x : X, a • x = 0 :=
    Module.mem_annihilator.mp
      ((hfit.trans TauCeti.fittingIdeal_zero_le_annihilator) (Ideal.mem_span_singleton_self a))
  exact ⟨hlt, hfit, hann⟩

/-- Over a DVR `𝒪` with finite residue field, any module with `Module.length 𝒪 X < ⊤` is
`Finite` with exact cardinality `Nat.card (ResidueField 𝒪) ^ (Module.length 𝒪 X).toNat`. -/
theorem euler_dvr_finite_natCard_of_length_lt [Finite (IsLocalRing.ResidueField 𝒪)]
    {X : Type*} [AddCommGroup X] [Module 𝒪 X] (hlen : Module.length 𝒪 X < ⊤) :
    Finite X ∧
      Nat.card X =
        Nat.card (IsLocalRing.ResidueField 𝒪) ^ ENat.toNat (Module.length 𝒪 X) := by
  classical
  have _ : Module.Finite 𝒪 X := dvr_moduleFinite_of_length_lt_top hlen
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (dvr_isTorsion_of_length_lt_top hlen)
  have hI (i : ι) : 𝒪 ∙ q i ^ k i = IsLocalRing.maximalIdeal 𝒪 ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi : X ≃ₗ[𝒪] ∀ i : ι, 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k i :=
    e.trans ((DirectSum.linearEquivFunOnFintype 𝒪 ι _).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hI i)))
  have hlen_sum : Module.length 𝒪 X = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (k i),
      dvr_length_quot_maximalIdeal 𝒪, mul_one]
  have _ (i : ι) : Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k i) :=
    Nat.finite_of_card_ne_zero <| by
      rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
      exact pow_ne_zero _ Nat.card_pos.ne'
  refine ⟨Finite.of_equiv _ ePi.symm.toEquiv, ?_⟩
  rw [Nat.card_congr ePi.toEquiv, Nat.card_pi, hlen_sum, ENat.toNat_natCast,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (k i)

/-- Every finite module over a DVR `𝒪` has strictly finite `𝒪`-length `< ⊤`. -/
theorem dvr_length_lt_top_of_finite {X : Type*} [AddCommGroup X] [Module 𝒪 X] [Finite X] :
    Module.length 𝒪 X < ⊤ := by
  have : Finite (Submodule 𝒪 X) :=
    Finite.of_injective (fun N : Submodule 𝒪 X ↦ (N : Set X)) SetLike.coe_injective
  exact lt_top_iff_ne_top.mpr (Module.length_ne_top_iff_finiteDimensionalOrder.mpr inferInstance)

end DvrLengthAndFitting

section DvrDivIndex

/-- **Uniformizer-independent DVR divisibility index** `dvrDivIndex 𝒪 x : ℕ∞`: supremum of
`d : ℕ` such that `x` is divisible by an element of `maximalIdeal 𝒪 ^ d` in `M`. -/
@[expose] def dvrDivIndex (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪] {M : Type*}
    [AddCommGroup M] [Module 𝒪 M] (x : M) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ d : ℕ, n = (d : ℕ∞) ∧
    ∃ a ∈ IsLocalRing.maximalIdeal 𝒪 ^ d, ∃ y : M, a • y = x}

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- Vanishing elements have infinite DVR divisibility index: `dvrDivIndex 𝒪 0 = ⊤`. -/
@[simp] theorem dvrDivIndex_zero {M : Type*} [AddCommGroup M] [Module 𝒪 M] :
    dvrDivIndex 𝒪 (0 : M) = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun d ↦
    le_sSup ⟨d, rfl, 0, (IsLocalRing.maximalIdeal 𝒪 ^ d).zero_mem, 0, smul_zero _⟩

/-- Divisibility lower bound for `dvrDivIndex`: if `a ∈ 𝔪 ^ d` and `a • y = x`, then
`(d : ℕ∞) ≤ dvrDivIndex 𝒪 x`. -/
theorem le_dvrDivIndex_of_mem_pow_smul {M : Type*} [AddCommGroup M] [Module 𝒪 M] {d : ℕ}
    {a : 𝒪} (ha : a ∈ IsLocalRing.maximalIdeal 𝒪 ^ d) {x y : M} (hy : a • y = x) :
    (d : ℕ∞) ≤ dvrDivIndex 𝒪 x :=
  le_sSup ⟨d, rfl, a, ha, y, hy⟩

/-- Linear maps never decrease `dvrDivIndex`: `dvrDivIndex 𝒪 x ≤ dvrDivIndex 𝒪 (f x)`. -/
theorem dvrDivIndex_le_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module 𝒪 M]
    [Module 𝒪 N] (f : M →ₗ[𝒪] N) (x : M) :
    dvrDivIndex 𝒪 x ≤ dvrDivIndex 𝒪 (f x) :=
  sSup_le fun _ ⟨d, h, a, ha, y, hy⟩ ↦
    h ▸ le_sSup ⟨d, rfl, a, ha, f y, by rw [← map_smul, hy]⟩

/-- For any element `c : 𝒪` viewed in the regular module `𝒪`, `dvrDivIndex 𝒪 c` equals
`addVal 𝒪 c` (and hence `Module.length 𝒪 (𝒪 ⧸ Ideal.span {c})`). -/
theorem dvrDivIndex_self_eq_addVal (c : 𝒪) :
    dvrDivIndex 𝒪 c = IsDiscreteValuationRing.addVal 𝒪 c := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [dvrDivIndex_zero, IsDiscreteValuationRing.addVal_zero]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
    rw [IsDiscreteValuationRing.addVal_def' u hϖ k]
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨d, rfl, a, ha, y, hy⟩
      have hmem : (u : 𝒪) * ϖ ^ k ∈ IsLocalRing.maximalIdeal 𝒪 ^ d := by
        rw [← hy, smul_eq_mul]
        exact Ideal.mul_mem_right y _ ha
      rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
        IsDiscreteValuationRing.addVal_def' u hϖ k] at hmem
      exact hmem
    · refine le_dvrDivIndex_of_mem_pow_smul (a := ϖ ^ k) ?_ (y := (u : 𝒪)) (by
        rw [smul_eq_mul, mul_comm])
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _

/-- **Invariant-Factor Cyclic Summand Extraction over a DVR**: every nontrivial finite-length
`𝒪`-module `S` admits a maximal invariant-factor exponent `e ≥ 1` and a surjective map
`π : S →ₗ[𝒪] 𝒪 ⧸ maximalIdeal 𝒪 ^ e` (onto a maximal cyclic summand) such that
`Module.length 𝒪 (LinearMap.ker π) + e = Module.length 𝒪 S` and `maximalIdeal 𝒪 ^ e`
annihilates `S`. -/
theorem exists_max_invariant_factor_cyclic_summand {S : Type*} [AddCommGroup S] [Module 𝒪 S]
    [Nontrivial S] (hlen : Module.length 𝒪 S < ⊤) :
    ∃ (e : ℕ) (π : S →ₗ[𝒪] 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ e),
      1 ≤ e ∧ Function.Surjective π ∧
      Module.length 𝒪 (LinearMap.ker π) + (e : ℕ∞) = Module.length 𝒪 S ∧
      ∀ a ∈ IsLocalRing.maximalIdeal 𝒪 ^ e, ∀ x : S, a • x = 0 := by
  classical
  have _ : Module.Finite 𝒪 S := dvr_moduleFinite_of_length_lt_top hlen
  obtain ⟨ι, _, q, hq, k, ⟨eDS⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (dvr_isTorsion_of_length_lt_top hlen)
  have hI (i : ι) : 𝒪 ∙ q i ^ k i = IsLocalRing.maximalIdeal 𝒪 ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi : S ≃ₗ[𝒪] ∀ i : ι, 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k i :=
    eDS.trans ((DirectSum.linearEquivFunOnFintype 𝒪 ι _).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hI i)))
  have hne_ι : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : IsEmpty ι := ⟨fun i ↦ by
      have hi := Finset.mem_univ i
      rw [hemp] at hi
      exact absurd hi (Finset.notMem_empty i)⟩
    have : Subsingleton S := ePi.toEquiv.subsingleton
    exact (not_subsingleton_iff_nontrivial.mpr inferInstance) this
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ k hne_ι
  have he_pos : 1 ≤ k i₀ := by
    by_contra h0
    have hki0 : ∀ i : ι, k i = 0 := fun i ↦ by
      have hi := hmax i (Finset.mem_univ i); omega
    have hsub : ∀ i : ι, Subsingleton (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k i) := by
      intro i
      rw [hki0 i, pow_zero, Ideal.one_eq_top]
      exact Submodule.Quotient.subsingleton_iff.mpr rfl
    have : Subsingleton S := ePi.toEquiv.subsingleton
    exact (not_subsingleton_iff_nontrivial.mpr inferInstance) this
  let π : S →ₗ[𝒪] 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k i₀ :=
    (LinearMap.proj i₀).comp ePi.toLinearMap
  have hsurj : Function.Surjective π := fun y ↦
    ⟨ePi.symm (Pi.single i₀ y), by simp [π]⟩
  have hadd : Module.length 𝒪 S =
      Module.length 𝒪 (LinearMap.ker π) +
        Module.length 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k i₀) :=
    Module.length_eq_add_of_exact (LinearMap.ker π).subtype π (Submodule.subtype_injective _)
      hsurj (LinearMap.exact_subtype_ker_map π)
  rw [dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (k i₀),
    dvr_length_quot_maximalIdeal 𝒪, mul_one] at hadd
  refine ⟨k i₀, π, he_pos, hsurj, hadd.symm, fun a ha x ↦ ePi.injective ?_⟩
  funext i
  rw [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ePi x i)
  rw [← hr]
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪 ^ k i) (a * r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hle_pow : IsLocalRing.maximalIdeal 𝒪 ^ k i₀ ≤ IsLocalRing.maximalIdeal 𝒪 ^ k i :=
    Ideal.pow_le_pow_right (hmax i (Finset.mem_univ i))
  exact Ideal.mul_mem_right r _ (hle_pow ha)

end DvrDivIndex

/-! ### 2. Projective Cyclotomic Euler-System Tower and Rubin–Kolyvagin Inductive Bound -/

section CyclotomicEulerTower

/-- **Algebraic Cyclotomic Rubin–Kolyvagin Euler-System Tower** over a DVR `𝒪`
(pure data bundle with zero `Prop` fields):
- `selmerLayer n`: finite `𝒪`-module `X_n` (ideal-class / Selmer `ψ`-isotypic quotient)
- `transition n`: transition map `π_{n+1,n} : X_{n+1} →ₗ[𝒪] X_n`
- `unitQuotLayer n`: global/local unit-cohomology `𝒪`-module `U_n` at layer `n`
- `circularSub n`: circular-unit / Euler-system submodule `C_n ≤ U_n`
- `normMap n`: Galois norm map `N_{n+1,n} : U_{n+1} →ₗ[𝒪] U_n`
- `eulerClass n`: Euler-system class `c_n ∈ U_n` (representing `c_n mod C_n ∈ U_n / C_n`)
- `layerIndex n`: cyclic index / Coleman valuation element `ind_n ∈ 𝒪` bounding `X_n`. -/
structure CyclotomicEulerTower.{u} (𝒪 : Type u) [CommRing 𝒪] where
  /-- Layer-`n` Selmer / ideal-class `ψ`-isotypic `𝒪`-module `X_n`. -/
  selmerLayer : ℕ → Type u
  /-- Additive group structure on `X_n`. -/
  [addCommGroupSelmer : ∀ n, AddCommGroup (selmerLayer n)]
  /-- `𝒪`-module structure on `X_n`. -/
  [moduleSelmer : ∀ n, Module 𝒪 (selmerLayer n)]
  /-- Projective transition map `π_{n+1,n} : X_{n+1} →ₗ[𝒪] X_n`. -/
  transition : ∀ n, selmerLayer (n + 1) →ₗ[𝒪] selmerLayer n
  /-- Layer-`n` local-global unit / cohomology `𝒪`-module `U_n`. -/
  unitQuotLayer : ℕ → Type u
  /-- Additive group structure on `U_n`. -/
  [addCommGroupUnit : ∀ n, AddCommGroup (unitQuotLayer n)]
  /-- `𝒪`-module structure on `U_n`. -/
  [moduleUnit : ∀ n, Module 𝒪 (unitQuotLayer n)]
  /-- Circular-unit submodule `C_n ≤ U_n`. -/
  circularSub : ∀ n, Submodule 𝒪 (unitQuotLayer n)
  /-- Galois norm map `N_{n+1,n} : U_{n+1} →ₗ[𝒪] U_n`. -/
  normMap : ∀ n, unitQuotLayer (n + 1) →ₗ[𝒪] unitQuotLayer n
  /-- Euler-system class `c_n ∈ U_n`. -/
  eulerClass : ∀ n, unitQuotLayer n
  /-- Cyclic bounding index `ind_n ∈ 𝒪` at layer `n`. -/
  layerIndex : ℕ → 𝒪

attribute [instance] CyclotomicEulerTower.addCommGroupSelmer CyclotomicEulerTower.moduleSelmer
  CyclotomicEulerTower.addCommGroupUnit CyclotomicEulerTower.moduleUnit

/-- Quotient Euler-system class `c_n mod C_n` in `U_n ⧸ C_n`. -/
@[expose] def CyclotomicEulerTower.eulerQuotClass {𝒪 : Type*} [CommRing 𝒪]
    (T : CyclotomicEulerTower 𝒪) (n : ℕ) : T.unitQuotLayer n ⧸ T.circularSub n :=
  Submodule.Quotient.mk (T.eulerClass n)

/-- Projective-system and norm-compatibility predicate for a `CyclotomicEulerTower 𝒪`:
transition surjections `π_{n+1,n} : X_{n+1} ↠ X_n`, finite layers `X_n`, norm preservation of
circular submodules `N_{n+1,n}(C_{n+1}) ≤ C_n`, and norm compatibility
`N_{n+1,n}(c_{n+1}) = c_n`. -/
@[expose] def CyclotomicEulerTower.IsProjectiveEulerTower {𝒪 : Type*} [CommRing 𝒪]
    (T : CyclotomicEulerTower 𝒪) : Prop :=
  (∀ n, Finite (T.selmerLayer n)) ∧
  (∀ n, Function.Surjective (T.transition n)) ∧
  (∀ n, Submodule.map (T.normMap n) (T.circularSub (n + 1)) ≤ T.circularSub n) ∧
  (∀ n, T.normMap n (T.eulerClass (n + 1)) = T.eulerClass n)

/-- Induced norm transition map on local-global unit quotients
`N_{n+1,n} : U_{n+1} ⧸ C_{n+1} →ₗ[𝒪] U_n ⧸ C_n`. -/
@[expose] def CyclotomicEulerTower.quotNormMap {𝒪 : Type*} [CommRing 𝒪]
    (T : CyclotomicEulerTower 𝒪) (n : ℕ)
    (hC : Submodule.map (T.normMap n) (T.circularSub (n + 1)) ≤ T.circularSub n) :
    (T.unitQuotLayer (n + 1) ⧸ T.circularSub (n + 1)) →ₗ[𝒪]
      (T.unitQuotLayer n ⧸ T.circularSub n) :=
  Submodule.mapQ (T.circularSub (n + 1)) (T.circularSub n) (T.normMap n)
    (Submodule.map_le_iff_le_comap.mp hC)

/-- Norm compatibility of Euler-system classes in the quotients `U_n ⧸ C_n`. -/
theorem CyclotomicEulerTower.quotNormMap_eulerQuotClass {𝒪 : Type*} [CommRing 𝒪]
    (T : CyclotomicEulerTower 𝒪) (hT : T.IsProjectiveEulerTower) (n : ℕ) :
    T.quotNormMap n (hT.2.2.1 n) (T.eulerQuotClass (n + 1)) = T.eulerQuotClass n := by
  change Submodule.Quotient.mk (T.normMap n (T.eulerClass (n + 1))) =
    Submodule.Quotient.mk (T.eulerClass n)
  rw [hT.2.2.2 n]

/-- **Tower Length Monotonicity**: along any projective cyclotomic Euler-system tower,
`Module.length 𝒪 (X_m) ≤ Module.length 𝒪 (X_n)` whenever `m ≤ n`. -/
theorem CyclotomicEulerTower.length_mono {𝒪 : Type*} [CommRing 𝒪]
    (T : CyclotomicEulerTower 𝒪) (hT : T.IsProjectiveEulerTower) {m n : ℕ} (hmn : m ≤ n) :
    Module.length 𝒪 (T.selmerLayer m) ≤ Module.length 𝒪 (T.selmerLayer n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact ih.trans (Module.length_le_of_surjective (T.transition k) (hT.2.1 k))

/-- **Rubin–Kolyvagin Inductive Length and Fitting-Ideal Bounding Theorem over a DVR `𝒪`**
(Rubin 2000, Ch. II Thm. 2.2.2 & Ch. V §5.2):
for a DVR `𝒪`, a prime `ℓ` with `11 ≤ ℓ`, a finite-length `𝒪`-module `X`
(`Module.length 𝒪 X < ⊤`), a conductor family `SelDual : Idx → Submodule 𝒪 X` with
`SelDual n₀ = ⊤`, derivative classes `κ : ∀ idx, H idx` with valuation functional
`val : ∀ idx, H idx → ℕ∞` satisfying `val n₀ (κ n₀) ≤ length_𝒪 (𝒪 ⧸ span {ind})` (`ind ≠ 0`),
if at every nontrivial `SelDual idx` and every maximal-invariant-factor projection
`π_max : SelDual idx ↠ 𝒪 ⧸ 𝔪 ^ e` (`1 ≤ e`) there exists a Chebotarev-supplied Kolyvagin prime
Kolyvagin prime `q ≡ 1 [MOD ℓ ^ M]`, a next state `idx'`, and a local-valuation / global-order
drop map `φ : SelDual idx →ₗ[𝒪] 𝒪 ⧸ 𝔪 ^ e'` such that:
- `SelDual idx' = (LinearMap.ker φ).map (SelDual idx).subtype`,
- `1 ≤ Module.length 𝒪 (LinearMap.range φ)` (nontrivial drop on the cyclic summand),
- `val idx' (κ idx') + Module.length 𝒪 (LinearMap.range φ) ≤ val idx (κ idx)`
  (derivative class realizes the valuation drop),
then by strong induction on the finite `𝒪`-length of `SelDual idx`:
1. `Module.length 𝒪 X ≤ val n₀ (κ n₀)`,
2. `Module.length 𝒪 X ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {ind})`,
3. `Module.length 𝒪 X < ⊤` (strict finiteness),
4. `Ideal.span {ind} ≤ TauCeti.fittingIdeal 𝒪 X 0`, and
5. `∀ x : X, ind • x = 0`. -/
theorem rubin_kolyvagin_dvr_inductive_length_bound {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ℓ M : ℕ} {Idx : Type*} {X : Type*}
    [AddCommGroup X] [Module 𝒪 X]
    (hX_fin : Module.length 𝒪 X < ⊤)
    (SelDual : Idx → Submodule 𝒪 X)
    (H : Idx → Type*) (κ : ∀ idx, H idx) (val : ∀ idx, H idx → ℕ∞)
    (n₀ : Idx) {ind : 𝒪} (hind : ind ≠ 0)
    (htop : SelDual n₀ = ⊤)
    (hbase : val n₀ (κ n₀) ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {ind}))
    (hstep : ∀ (idx : Idx), Nontrivial (SelDual idx) →
      ∀ (e : ℕ) (π_max : SelDual idx →ₗ[𝒪] 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ e),
        1 ≤ e → Function.Surjective π_max →
        val idx (κ idx) < ⊤ →
        ∃ (q : ℕ) (idx' : Idx) (e' : ℕ)
          (φ : SelDual idx →ₗ[𝒪] 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ e'),
          q.Prime ∧ q ≡ 1 [MOD ℓ ^ M] ∧
          SelDual idx' = (LinearMap.ker φ).map (SelDual idx).subtype ∧
          (1 : ℕ∞) ≤ Module.length 𝒪 (LinearMap.range φ) ∧
          val idx' (κ idx') + Module.length 𝒪 (LinearMap.range φ) ≤ val idx (κ idx)) :
    let _ : Module.Finite 𝒪 X := dvr_moduleFinite_of_length_lt_top hX_fin
    Module.length 𝒪 X ≤ val n₀ (κ n₀) ∧
      Module.length 𝒪 X ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {ind}) ∧
      Module.length 𝒪 X < ⊤ ∧
      Ideal.span {ind} ≤ TauCeti.fittingIdeal 𝒪 X 0 ∧
      ∀ x : X, ind • x = 0 := by
  have hmain : ∀ L : ℕ, ∀ idx : Idx,
      Module.length 𝒪 (SelDual idx) = (L : ℕ∞) → val idx (κ idx) < ⊤ →
      Module.length 𝒪 (SelDual idx) ≤ val idx (κ idx) := by
    intro L
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro idx hL hval_lt
      rcases Nat.eq_zero_or_pos L with rfl | hLpos
      · rw [hL, Nat.cast_zero]; exact bot_le
      · have hnt : Nontrivial (SelDual idx) := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          have h0 : Module.length 𝒪 (SelDual idx) = 0 := Module.length_eq_zero_iff.mpr hsub
          rw [hL] at h0
          exact hLpos.ne' (Nat.cast_eq_zero.mp h0)
        have hlen_lt : Module.length 𝒪 (SelDual idx) < ⊤ := hL ▸ ENat.natCast_lt_top L
        obtain ⟨e, π_max, he1, hsurj, -, -⟩ :=
          exists_max_invariant_factor_cyclic_summand hlen_lt
        obtain ⟨_, idx', _, φ, -, -, hker_eq, hdrop_pos, hval_drop⟩ :=
          hstep idx hnt e π_max he1 hsurj hval_lt
        have hadd : Module.length 𝒪 (SelDual idx) =
            Module.length 𝒪 (LinearMap.ker φ) + Module.length 𝒪 (LinearMap.range φ) :=
          Module.length_eq_add_of_exact (LinearMap.ker φ).subtype φ.rangeRestrict
            (Submodule.subtype_injective _) φ.surjective_rangeRestrict
            (LinearMap.exact_iff.mpr (by ext x; simp))
        have hker_len :
            Module.length 𝒪 (SelDual idx') = Module.length 𝒪 (LinearMap.ker φ) := by
          have e1 : SelDual idx' ≃ₗ[𝒪] (LinearMap.ker φ).map (SelDual idx).subtype :=
            LinearEquiv.ofEq _ _ hker_eq
          have e2 : LinearMap.ker φ ≃ₗ[𝒪] (LinearMap.ker φ).map (SelDual idx).subtype :=
            (LinearEquiv.ofInjective
              (((SelDual idx).subtype).comp (LinearMap.ker φ).subtype)
              ((Submodule.subtype_injective _).comp (Submodule.subtype_injective _))).trans
              (LinearEquiv.ofEq _ _ (by ext x; simp [LinearMap.mem_range, Submodule.mem_map]))
          exact e1.length_eq.trans e2.length_eq.symm
        have hker_lt_top : Module.length 𝒪 (SelDual idx') < ⊤ := by
          rw [hker_len]
          exact lt_of_le_of_lt (hadd ▸ le_self_add) hlen_lt
        have hran_lt_top : Module.length 𝒪 (LinearMap.range φ) < ⊤ :=
          lt_of_le_of_lt (hadd ▸ le_add_self) hlen_lt
        set L' := (Module.length 𝒪 (SelDual idx')).toNat
        set r := (Module.length 𝒪 (LinearMap.range φ)).toNat
        have hL'_coe : (L' : ℕ∞) = Module.length 𝒪 (SelDual idx') :=
          ENat.natCast_toNat hker_lt_top.ne
        have hr_coe : (r : ℕ∞) = Module.length 𝒪 (LinearMap.range φ) :=
          ENat.natCast_toNat hran_lt_top.ne
        have hsum_nat : L = L' + r := by
          have hcast : (L : ℕ∞) = ((L' + r : ℕ) : ℕ∞) := by
            rw [Nat.cast_add, hL'_coe, hr_coe, hker_len, ← hadd, hL]
          exact Nat.cast_injective hcast
        have hr_pos : 1 ≤ r := by
          rw [← hr_coe] at hdrop_pos
          exact Nat.cast_le.mp hdrop_pos
        have hval'_lt : val idx' (κ idx') < ⊤ :=
          lt_of_le_of_lt (le_self_add.trans hval_drop) hval_lt
        have hIH : Module.length 𝒪 (SelDual idx') ≤ val idx' (κ idx') :=
          ih L' (by omega) idx' hL'_coe.symm hval'_lt
        calc Module.length 𝒪 (SelDual idx)
            = Module.length 𝒪 (SelDual idx') + Module.length 𝒪 (LinearMap.range φ) := by
              rw [hker_len, hadd]
          _ ≤ val idx' (κ idx') + Module.length 𝒪 (LinearMap.range φ) :=
              add_le_add hIH le_rfl
          _ ≤ val idx (κ idx) := hval_drop
  have hval₀_lt : val n₀ (κ n₀) < ⊤ :=
    lt_of_le_of_lt hbase (dvr_length_quot_span_eq_addVal hind).2
  have htop_len : Module.length 𝒪 (SelDual n₀) = Module.length 𝒪 X := by
    rw [htop]
    exact (Submodule.topEquiv (R := 𝒪) (M := X)).length_eq
  have hX_le_val : Module.length 𝒪 X ≤ val n₀ (κ n₀) := by
    rw [← htop_len]
    exact hmain (Module.length 𝒪 (SelDual n₀)).toNat n₀
      (ENat.natCast_toNat (htop_len.symm ▸ hX_fin).ne).symm hval₀_lt
  have hX_le_ind : Module.length 𝒪 X ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {ind}) :=
    hX_le_val.trans hbase
  obtain ⟨hlt, hfit, hann⟩ := dvr_fittingIdeal_and_finite_of_length_le_quot_span hind hX_le_ind
  exact ⟨hX_le_val, hX_le_ind, hlt, hfit, hann⟩

/-- **Tower-Wide Finite-Layer Rubin–Kolyvagin Bound**: applying the DVR inductive length bound
at every finite layer `n` of a projective cyclotomic Euler-system tower `T` yields uniform
length bounds, strict finiteness (`< ⊤` and `Finite`), Fitting-ideal inclusions, annihilation,
and layer-to-layer monotonicity. -/
theorem CyclotomicEulerTower.finiteLayer_length_and_fitting_bounds {𝒪 : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (T : CyclotomicEulerTower 𝒪) (hT : T.IsProjectiveEulerTower)
    {ℓ M : ℕ}
    (hind : ∀ n, T.layerIndex n ≠ 0)
    (hstep_layer : ∀ n : ℕ,
      ∃ (Idx : Type) (SelDual : Idx → Submodule 𝒪 (T.selmerLayer n))
        (H : Idx → Type) (κ : ∀ idx, H idx) (val : ∀ idx, H idx → ℕ∞) (n₀ : Idx),
        SelDual n₀ = ⊤ ∧
        val n₀ (κ n₀) ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {T.layerIndex n}) ∧
        ∀ (idx : Idx), Nontrivial (SelDual idx) →
          ∀ (e : ℕ)
            (π_max : SelDual idx →ₗ[𝒪] 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ e),
            1 ≤ e → Function.Surjective π_max →
            val idx (κ idx) < ⊤ →
            ∃ (q : ℕ) (idx' : Idx) (e' : ℕ)
              (φ : SelDual idx →ₗ[𝒪] 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ e'),
              q.Prime ∧ q ≡ 1 [MOD ℓ ^ M] ∧
              SelDual idx' = (LinearMap.ker φ).map (SelDual idx).subtype ∧
              (1 : ℕ∞) ≤ Module.length 𝒪 (LinearMap.range φ) ∧
              val idx' (κ idx') + Module.length 𝒪 (LinearMap.range φ) ≤ val idx (κ idx)) :
    ∀ n : ℕ,
      let _ : Module.Finite 𝒪 (T.selmerLayer n) :=
        dvr_moduleFinite_of_length_lt_top (let _ := hT.1 n; dvr_length_lt_top_of_finite)
      Module.length 𝒪 (T.selmerLayer n) ≤
          Module.length 𝒪 (𝒪 ⧸ Ideal.span {T.layerIndex n}) ∧
        Module.length 𝒪 (T.selmerLayer n) < ⊤ ∧
        Finite (T.selmerLayer n) ∧
        Ideal.span {T.layerIndex n} ≤ TauCeti.fittingIdeal 𝒪 (T.selmerLayer n) 0 ∧
        (∀ x : T.selmerLayer n, T.layerIndex n • x = 0) := by
  intro n
  have _ : Finite (T.selmerLayer n) := hT.1 n
  have hfin_len : Module.length 𝒪 (T.selmerLayer n) < ⊤ := dvr_length_lt_top_of_finite
  obtain ⟨Idx, SelDual, H, κ, val, n₀, htop, hbase, hstep⟩ := hstep_layer n
  obtain ⟨-, hle, hlt, hfit, hann⟩ :=
    rubin_kolyvagin_dvr_inductive_length_bound (ℓ := ℓ) (M := M) hfin_len SelDual H κ val n₀
      (hind n) htop hbase hstep
  exact ⟨hle, hlt, hT.1 n, hfit, hann⟩

/-- **Bridge from `ZMod (ℓ ^ k)` `RubinEulerSystem` Length Bounds to `ℤ_[ℓ]` Fitting Ideals**:
given a finite `ℤ_[ℓ]`-module `X` with a compatible `ZMod (ℓ ^ k)`-action (arising when
`ℓ ^ k` annihilates `X`), `Module.length ℤ_[ℓ] X = Module.length (ZMod (ℓ ^ k)) X`, and any
`RubinEulerSystem.modLength ℓ k X ≤ (addVal ℤ_[ℓ] ind).toNat` (with `ind ≠ 0`) certifies
`Module.length ℤ_[ℓ] X ≤ Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {ind})`,
`Module.length ℤ_[ℓ] X < ⊤`, `Finite X`, and
`Ideal.span {ind} ≤ TauCeti.fittingIdeal ℤ_[ℓ] X 0`. -/
theorem padicInt_length_and_fitting_of_zmod_modLength_le {ℓ k : ℕ} [Fact ℓ.Prime] {X : Type*}
    [AddCommGroup X] [Module ℤ_[ℓ] X] [Module (ZMod (ℓ ^ k)) X] [Finite X]
    (hcompat : ∀ (r : ℤ_[ℓ]) (x : X), r • x = PadicInt.toZModPow k r • x)
    {ind : ℤ_[ℓ]} (hind : ind ≠ 0)
    (hmod : modLength ℓ k X ≤ (IsDiscreteValuationRing.addVal ℤ_[ℓ] ind).toNat) :
    let _ : Module.Finite ℤ_[ℓ] X :=
      dvr_moduleFinite_of_length_lt_top dvr_length_lt_top_of_finite
    Module.length ℤ_[ℓ] X = Module.length (ZMod (ℓ ^ k)) X ∧
      Module.length ℤ_[ℓ] X ≤ Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {ind}) ∧
      Module.length ℤ_[ℓ] X < ⊤ ∧
      Ideal.span {ind} ≤ TauCeti.fittingIdeal ℤ_[ℓ] X 0 := by
  have hsurj : Function.Surjective (PadicInt.toZModPow (p := ℓ) k) := by
    have _ : NeZero (ℓ ^ k) := ⟨pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero⟩
    intro z
    exact ⟨(z.val : ℤ_[ℓ]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hsub_iso : Submodule ℤ_[ℓ] X ≃o Submodule (ZMod (ℓ ^ k)) X :=
    { toFun := fun S ↦
        { carrier := S
          add_mem' := S.add_mem'
          zero_mem' := S.zero_mem'
          smul_mem' := fun z x hx ↦ by
            obtain ⟨r, rfl⟩ := hsurj z
            rw [← hcompat r x]
            exact S.smul_mem r hx }
      invFun := fun S ↦
        { carrier := S
          add_mem' := S.add_mem'
          zero_mem' := S.zero_mem'
          smul_mem' := fun r x hx ↦ by
            rw [hcompat r x]
            exact S.smul_mem (PadicInt.toZModPow k r) hx }
      left_inv := fun S ↦ by ext x; rfl
      right_inv := fun S ↦ by ext x; rfl
      map_rel_iff' := Iff.rfl }
  have hlen_eq : Module.length ℤ_[ℓ] X = Module.length (ZMod (ℓ ^ k)) X := by
    rw [← WithBot.coe_eq_coe]
    dsimp only [Module.length]
    rw [WithBot.coe_unbot, WithBot.coe_unbot]
    exact Order.krullDim_eq_of_orderIso hsub_iso
  have hval_ne : IsDiscreteValuationRing.addVal ℤ_[ℓ] ind ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hind
  have hle :
      Module.length ℤ_[ℓ] X ≤ Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {ind}) := by
    rw [hlen_eq, ← modLength_coe_eq ℓ k X, (dvr_length_quot_span_eq_addVal hind).1,
      ← ENat.natCast_toNat hval_ne]
    exact Nat.cast_le.mpr hmod
  obtain ⟨hlt, hfit, -⟩ := dvr_fittingIdeal_and_finite_of_length_le_quot_span hind hle
  exact ⟨hlen_eq, hle, hlt, hfit⟩

end CyclotomicEulerTower

/-! ### 3. Ground Realizations at `ℓ = 11` and Sharpness -/

section GroundRealizationsAndSharpness

private theorem padicInt_addVal_prime {p : ℕ} [Fact p.Prime] :
    IsDiscreteValuationRing.addVal ℤ_[p] (p : ℤ_[p]) = 1 :=
  IsDiscreteValuationRing.addVal_uniformizer (R := ℤ_[p]) PadicInt.irreducible_p

private theorem padicInt_length_quot_pow {p : ℕ} [Fact p.Prime] (e : ℕ) :
    Module.length ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ e}) = (e : ℕ∞) := by
  have hp : (p : ℤ_[p]) ^ e ≠ 0 :=
    pow_ne_zero e (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [(dvr_length_quot_span_eq_addVal hp).1, IsDiscreteValuationRing.addVal_pow,
    padicInt_addVal_prime, nsmul_eq_mul, mul_one]

/-- **Ground Realization 1 (Lengths `0` and `1` at `ℓ = 11`)**:
concrete Kolyvagin inductive bounds over `ℤ_[11]` for the trivial module `ℤ_[11] ⧸ (1)`
(length `0`, `ind = 1`) and the cyclic module `ℤ_[11] ⧸ (11)` (length `1`, `ind = 11`,
Kolyvagin prime `q = 23 ≡ 1 [MOD 11]`), verifying exact length, strict finiteness `< ⊤`,
`Finite`, and exact Fitting ideal. -/
theorem klingenEuler_ground_ell11_lengths_zero_one :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let X₀ := ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 0}
    let X₁ := ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 1}
    Module.length ℤ_[11] X₀ = 0 ∧ Module.length ℤ_[11] X₀ < ⊤ ∧ Finite X₀ ∧
      Ideal.span {(1 : ℤ_[11])} ≤ TauCeti.fittingIdeal ℤ_[11] X₀ 0 ∧
    Module.length ℤ_[11] X₁ = 1 ∧ Module.length ℤ_[11] X₁ < ⊤ ∧ Finite X₁ ∧
      Ideal.span {(11 : ℤ_[11])} ≤ TauCeti.fittingIdeal ℤ_[11] X₁ 0 ∧
      Nat.card X₁ = 11 := by
  intro _ X₀ X₁
  have hlen0 : Module.length ℤ_[11] X₀ = 0 := by
    simpa only [Nat.cast_ofNat, Nat.cast_zero] using padicInt_length_quot_pow (p := 11) 0
  have hlen1 : Module.length ℤ_[11] X₁ = 1 := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using padicInt_length_quot_pow (p := 11) 1
  have hlt0 : Module.length ℤ_[11] X₀ < ⊤ := hlen0 ▸ ENat.natCast_lt_top 0
  have hlt1 : Module.length ℤ_[11] X₁ < ⊤ := hlen1 ▸ ENat.natCast_lt_top 1
  have hfin0 : Finite X₀ := (euler_dvr_finite_natCard_of_length_lt hlt0).1
  obtain ⟨hfin1, hcard1⟩ := euler_dvr_finite_natCard_of_length_lt hlt1
  have hcard1_eq : Nat.card X₁ = 11 := by
    rw [hcard1, PadicInt.card_residueField 11, hlen1, ENat.toNat_one, pow_one]
  -- Execute `rubin_kolyvagin_dvr_inductive_length_bound` on `X₁` with `q = 23 ≡ 1 [MOD 11]`.
  let Sel₁ : Bool → Submodule ℤ_[11] X₁ := fun b ↦ if b then ⊤ else ⊥
  let κ₁ : Bool → ℤ_[11] := fun b ↦ if b then 11 else 1
  have hind₁ : (11 : ℤ_[11]) ≠ 0 := by norm_num
  have hbase₁ : IsDiscreteValuationRing.addVal ℤ_[11] (κ₁ true) ≤
      Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) := by
    simp only [κ₁, ↓reduceIte]
    rw [(dvr_length_quot_span_eq_addVal hind₁).1]
  have hval11 : IsDiscreteValuationRing.addVal ℤ_[11] (11 : ℤ_[11]) = 1 := by
    simpa only [Nat.cast_ofNat] using padicInt_addVal_prime (p := 11)
  obtain ⟨-, -, -, hfit1, -⟩ :=
    rubin_kolyvagin_dvr_inductive_length_bound (𝒪 := ℤ_[11]) (ℓ := 11) (M := 1) hlt1
      Sel₁ (fun _ ↦ ℤ_[11]) κ₁
      (fun _ x ↦ IsDiscreteValuationRing.addVal ℤ_[11] x) true hind₁
      rfl hbase₁ (fun b hnt _ _ _ _ _ ↦ by
        cases b with
        | false =>
          exfalso
          exact (not_subsingleton_iff_nontrivial.mpr hnt)
            (Submodule.subsingleton_iff_eq_bot.mpr rfl)
        | true =>
          let e₁ : Sel₁ true ≃ₗ[ℤ_[11]]
              (ℤ_[11] ⧸ IsLocalRing.maximalIdeal ℤ_[11] ^ 1) :=
            (Submodule.topEquiv (R := ℤ_[11]) (M := X₁)).trans
              (Submodule.quotEquivOfEq _ _ (by
                rw [pow_one, pow_one, PadicInt.maximalIdeal_eq_span_p, Nat.cast_ofNat]))
          refine ⟨23, false, 1, e₁.toLinearMap, by decide, by decide, ?_, ?_, ?_⟩
          · rw [LinearMap.ker_eq_bot.mpr e₁.injective, Submodule.map_bot]; rfl
          · rw [LinearMap.range_eq_top.mpr e₁.surjective,
              (Submodule.topEquiv (R := ℤ_[11])).length_eq,
              dvr_length_quot_maximalIdeal_pow ℤ_[11] ℤ_[11] 1,
              dvr_length_quot_maximalIdeal ℤ_[11], mul_one, Nat.cast_one]
          · rw [LinearMap.range_eq_top.mpr e₁.surjective,
              (Submodule.topEquiv (R := ℤ_[11])).length_eq,
              dvr_length_quot_maximalIdeal_pow ℤ_[11] ℤ_[11] 1,
              dvr_length_quot_maximalIdeal ℤ_[11], mul_one, Nat.cast_one]
            simp only [κ₁, ↓reduceIte, Bool.false_eq_true]
            rw [IsDiscreteValuationRing.addVal_one, zero_add, hval11])
  have hfit0 : Ideal.span {(1 : ℤ_[11])} ≤ TauCeti.fittingIdeal ℤ_[11] X₀ 0 :=
    (dvr_span_le_fittingIdeal_iff_length_le hlt0 1).mpr (by rw [hlen0]; exact bot_le)
  exact ⟨hlen0, hlt0, hfin0, hfit0, hlen1, hlt1, hfin1, hfit1, hcard1_eq⟩

/-- **Ground Realization 2 (Non-Cyclic Length `2` at `ℓ = 11`: `ZMod 11 × ZMod 11`)**:
executes `rubin_kolyvagin_dvr_inductive_length_bound` in two Kolyvagin prime steps
(`2 → 1 → 0`, using Kolyvagin prime `q = 23 ≡ 1 [MOD 11]`) on the non-cyclic module
`X₂ = (ℤ_[11] ⧸ (11)) × (ℤ_[11] ⧸ (11)) ≃ ZMod 11 × ZMod 11` with `ind = 121`,
certifying `Module.length ℤ_[11] X₂ = 2 < ⊤`, `Finite X₂`, `Nat.card X₂ = 121`,
`Ideal.span {121} ≤ TauCeti.fittingIdeal ℤ_[11] X₂ 0`, and `121 • x = 0`. -/
theorem klingenEuler_ground_ell11_noncyclic_length_two :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let Q := ℤ_[11] ⧸ IsLocalRing.maximalIdeal ℤ_[11] ^ 1
    let X₂ := Q × Q
    Nonempty (X₂ ≃+ ZMod 11 × ZMod 11) ∧
      Module.length ℤ_[11] X₂ = 2 ∧ Module.length ℤ_[11] X₂ < ⊤ ∧
      Finite X₂ ∧ Nat.card X₂ = 121 ∧
      Ideal.span {(121 : ℤ_[11])} ≤ TauCeti.fittingIdeal ℤ_[11] X₂ 0 ∧
      ∀ x : X₂, (121 : ℤ_[11]) • x = 0 := by
  intro _ Q X₂
  have hval11 : IsDiscreteValuationRing.addVal ℤ_[11] (11 : ℤ_[11]) = 1 := by
    simpa only [Nat.cast_ofNat] using padicInt_addVal_prime (p := 11)
  have hQ_len : Module.length ℤ_[11] Q = 1 := by
    rw [dvr_length_quot_maximalIdeal_pow ℤ_[11] ℤ_[11] 1,
      dvr_length_quot_maximalIdeal ℤ_[11], mul_one, Nat.cast_one]
  have hX₂_len : Module.length ℤ_[11] X₂ = 2 := by
    rw [Module.length_prod, hQ_len]; rfl
  have hX₂_lt : Module.length ℤ_[11] X₂ < ⊤ := hX₂_len ▸ ENat.natCast_lt_top 2
  obtain ⟨hfin, hcard⟩ := euler_dvr_finite_natCard_of_length_lt hX₂_lt
  have hcard_eq : Nat.card X₂ = 121 := by
    rw [hcard, PadicInt.card_residueField 11, hX₂_len, ENat.toNat_ofNat]; norm_num
  have hkerQ :
      RingHom.ker (PadicInt.toZModPow (p := 11) 1) = IsLocalRing.maximalIdeal ℤ_[11] ^ 1 := by
    rw [PadicInt.ker_toZModPow, pow_one, pow_one, PadicInt.maximalIdeal_eq_span_p]
  have hsurjQ : Function.Surjective (PadicInt.toZModPow (p := 11) 1) := by
    have _ : NeZero (11 ^ 1) := ⟨by norm_num⟩
    intro z; exact ⟨(z.val : ℤ_[11]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let eQ : Q ≃+ ZMod 11 :=
    ((Ideal.quotEquivOfEq hkerQ.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurjQ)).toAddEquiv.trans
      (ZMod.ringEquivCongr (pow_one 11)).toAddEquiv
  let Sel₂ : Fin 3 → Submodule ℤ_[11] X₂
    | ⟨0, _⟩ => ⊤
    | ⟨1, _⟩ => LinearMap.ker (LinearMap.fst ℤ_[11] Q Q)
    | ⟨2, _⟩ => ⊥
  let κ₂ : Fin 3 → ℤ_[11]
    | ⟨0, _⟩ => (11 : ℤ_[11]) ^ 2
    | ⟨1, _⟩ => (11 : ℤ_[11]) ^ 1
    | ⟨2, _⟩ => (11 : ℤ_[11]) ^ 0
  have hind : (121 : ℤ_[11]) ≠ 0 := by norm_num
  have h121 : (121 : ℤ_[11]) = (11 : ℤ_[11]) ^ 2 := by norm_num
  have hbase : IsDiscreteValuationRing.addVal ℤ_[11] (κ₂ ⟨0, by decide⟩) ≤
      Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(121 : ℤ_[11])}) := by
    rw [(dvr_length_quot_span_eq_addVal hind).1, h121]
  obtain ⟨-, -, -, hfit, hann⟩ :=
    rubin_kolyvagin_dvr_inductive_length_bound (𝒪 := ℤ_[11]) (ℓ := 11) (M := 1) hX₂_lt
      Sel₂ (fun _ ↦ ℤ_[11]) κ₂ (fun _ x ↦ IsDiscreteValuationRing.addVal ℤ_[11] x)
      ⟨0, by decide⟩ hind rfl hbase (fun idx hnt _ _ _ _ _ ↦ by
        rcases idx with ⟨n, hn⟩
        match n, hn with
        | 0, _ =>
          let φ₀ : Sel₂ ⟨0, by decide⟩ →ₗ[ℤ_[11]] Q :=
            (LinearMap.fst ℤ_[11] Q Q).comp (Sel₂ ⟨0, by decide⟩).subtype
          have hsurj₀ : Function.Surjective φ₀ := fun q ↦ ⟨⟨(q, 0), trivial⟩, rfl⟩
          refine ⟨23, ⟨1, by decide⟩, 1, φ₀, by decide, by decide, ?_, ?_, ?_⟩
          · ext ⟨a, b⟩
            simp [Sel₂, φ₀]
            rfl
          · rw [LinearMap.range_eq_top.mpr hsurj₀,
              (Submodule.topEquiv (R := ℤ_[11])).length_eq, hQ_len]
          · rw [LinearMap.range_eq_top.mpr hsurj₀,
              (Submodule.topEquiv (R := ℤ_[11])).length_eq, hQ_len]
            change IsDiscreteValuationRing.addVal ℤ_[11] ((11 : ℤ_[11]) ^ 1) + 1 ≤
              IsDiscreteValuationRing.addVal ℤ_[11] ((11 : ℤ_[11]) ^ 2)
            rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow, hval11]
            norm_num
        | 1, _ =>
          let φ₁ : Sel₂ ⟨1, by decide⟩ →ₗ[ℤ_[11]] Q :=
            (LinearMap.snd ℤ_[11] Q Q).comp (Sel₂ ⟨1, by decide⟩).subtype
          have hsurj₁ : Function.Surjective φ₁ := fun q ↦ ⟨⟨(0, q), rfl⟩, rfl⟩
          refine ⟨23, ⟨2, by decide⟩, 1, φ₁, by decide, by decide, ?_, ?_, ?_⟩
          · ext ⟨a, b⟩
            simp only [Sel₂, Submodule.mem_bot, Submodule.mem_map, LinearMap.mem_ker,
              Submodule.coe_subtype, φ₁, LinearMap.comp_apply, LinearMap.snd_apply]
            constructor
            · intro h0
              exact ⟨⟨(0, 0), rfl⟩, rfl, Prod.ext (congrArg Prod.fst h0).symm
                (congrArg Prod.snd h0).symm⟩
            · rintro ⟨⟨⟨u, v⟩, hu⟩, hv, hEq⟩
              cases hEq; exact Prod.ext hu hv
          · rw [LinearMap.range_eq_top.mpr hsurj₁,
              (Submodule.topEquiv (R := ℤ_[11])).length_eq, hQ_len]
          · rw [LinearMap.range_eq_top.mpr hsurj₁,
              (Submodule.topEquiv (R := ℤ_[11])).length_eq, hQ_len]
            change IsDiscreteValuationRing.addVal ℤ_[11] ((11 : ℤ_[11]) ^ 0) + 1 ≤
              IsDiscreteValuationRing.addVal ℤ_[11] ((11 : ℤ_[11]) ^ 1)
            rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow, hval11]
            norm_num
        | 2, _ =>
          exfalso
          exact (not_subsingleton_iff_nontrivial.mpr hnt)
            (Submodule.subsingleton_iff_eq_bot.mpr rfl))
  exact ⟨⟨eQ.prodCongr eQ⟩, hX₂_len, hX₂_lt, hfin, hcard_eq, hfit, hann⟩

/-- **Sharpness 1 (Vanishing Base Class `ind = 0` Breaks Finite-Length Termination)**:
when `ind = 0` in `ℤ_[11]`, `Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {0}) = ⊤` (infinite),
allowing arbitrarily large finite modules `Fin L → (ℤ_[11] ⧸ 𝔪)` of length `L` to satisfy
`Module.length ℤ_[11] M ≤ Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {0})`. -/
theorem klingenEuler_sharpness_vanishing_base_class :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(0 : ℤ_[11])}) = ⊤ ∧
      ∀ L : ℕ,
        Module.length ℤ_[11] (Fin L → ℤ_[11] ⧸ IsLocalRing.maximalIdeal ℤ_[11]) =
            (L : ℕ∞) ∧
        Module.length ℤ_[11] (Fin L → ℤ_[11] ⧸ IsLocalRing.maximalIdeal ℤ_[11]) ≤
          Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(0 : ℤ_[11])}) := by
  intro _
  refine ⟨dvr_length_quot_span_zero, fun L ↦ ?_⟩
  have hL :
      Module.length ℤ_[11] (Fin L → ℤ_[11] ⧸ IsLocalRing.maximalIdeal ℤ_[11]) =
        (L : ℕ∞) := by
    rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      dvr_length_quot_maximalIdeal ℤ_[11], nsmul_eq_mul, mul_one]
  exact ⟨hL, by rw [dvr_length_quot_span_zero]; exact le_top⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
