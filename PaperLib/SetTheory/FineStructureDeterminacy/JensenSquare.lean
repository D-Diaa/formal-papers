module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareHigh

@[expose] public section

/-!
# Jensen's Square Principle $\Box_\kappa$ in $L$ (Pillar C8b)

This module assembles the three fine-structural branches for $\Box_\kappa$ under $V = L$:
- **Branch 2B** (`ρ_n = α`): `branch2BClub` (`JensenSquareLow`),
- **Branch 2A** (`α < ρ_n`, `IsSuccLimit ρ_n`): `branch2AClub` (`JensenSquareHigh`),
- **Branch 0** (`¬ IsSuccLimit ρ_n`): cofinal `ℕ`-sequence (`JensenSquareLevel`),

and applies the pure ordinal-arithmetic reduction
`Cardinal.hasSquare_of_multIndecLim_eventually_coherent` (`JensenSquareIndec`) to prove
`ZFSet.hasSquare_of_constructibleClass_eq_univ_aux`.
-/

namespace ZFSet

universe u

open scoped Cardinal
open Order Ordinal

/-- Canonical club `squareClub α ⊆ {η < α | IsMultIndec η}` dispatching across the three
exhaustive fine-structural branches at
`ρ = (reductTower (singLevel α) (singReductOf (singLevel α) α)).1`:
1. Branch 2B (`ρ = α`): `branch2BClub α`.
2. Branch 2A (`α < ρ ∧ IsSuccLimit ρ`): `branch2AClub α`.
3. Branch 0 (`¬ IsSuccLimit ρ`): a strictly monotone cofinal `ℕ`-sequence of `IsMultIndec`
   ordinals `< α`. -/
noncomputable def squareClub (α : Ordinal.{u}) : Set Ordinal.{u} := by
  classical
  let ρ := (reductTower (singLevel α) (singReductOf (singLevel α) α)).1
  exact if ρ = α then branch2BClub α
  else if α < ρ ∧ IsSuccLimit ρ then branch2AClub α
  else if h : ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
      (∀ m, f m < α ∧ IsMultIndec (f m)) ∧ ∀ ξ < α, ∃ m, ξ ≤ f m
    then Set.range (Classical.choose h)
    else ∅

/-- Complete verification of `squareClub α` for every `IsMultIndecLim α` singularized at some
successor Jensen level: club properties, `IsMultIndec` elements, `otp < α`, and eventual coherence
preserving the branch at every coherent limit point. -/
theorem squareClub_spec {α : Ordinal.{u}} (hML : IsMultIndecLim α)
    (hExReg : ∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α (β' + 1)) :
    squareClub α ⊆ Set.Iio α ∧
    (∀ η ∈ squareClub α, IsMultIndec η) ∧
    (∀ ξ < α, ∃ η ∈ squareClub α, ξ ≤ η) ∧
    (∀ α₀ < α, IsLimitPoint (squareClub α) α₀ → α₀ ∈ squareClub α) ∧
    Ordinal.type (· < · : squareClub α → squareClub α → Prop) < Ordinal.lift.{u + 1} α ∧
    ∃ τ < α, ∀ α₀ < α, τ < α₀ → IsLimitPoint (squareClub α) α₀ →
      squareClub α₀ = squareClub α ∩ Set.Iio α₀ := by
  classical
  set β := singLevel α
  have hSingLv := singLevel_spec hML.1 hExReg
  have hNotReg : ¬ IsRegularInJensen α (β + 1) := hSingLv.1
  have hReg : IsRegularInJensen α β := hSingLv.2.1
  have hβPos : 0 < β := hSingLv.2.2.2.1
  have hαωβ : α ≤ Ordinal.omega0 * β := hSingLv.2.2.2.2
  have hExSing : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α :=
    exists_isSigma1SingA_reductTower hML.1 hβPos hαωβ hNotReg
  set n := singReductOf β α
  set ρ := (reductTower β n).1
  have hSingN : IsSigma1SingA ρ (reductTower β n).2 α := (singReductOf_spec hExSing).1
  have hαleρ : α ≤ ρ := le_of_isMultIndec_isSigma1SingA hML.1 hSingN
  by_cases hEq : ρ = α
  · have hSq : squareClub α = branch2BClub α := by
      unfold squareClub; exact ite_eq_left hEq
    rw [hSq]
    obtain ⟨hSub, hInd, hUnb, hCl, hOtp, τ, hτα, hCoh⟩ := branch2BClub_spec hML hExReg hEq
    refine ⟨hSub, hInd, hUnb, hCl, hOtp, τ, hτα, fun α₀ hα₀ hτα₀ hLim ↦ ?_⟩
    obtain ⟨_, _, hρ₀Eq, hB2BEq⟩ := hCoh α₀ hα₀ hτα₀ hLim
    have hSq₀ : squareClub α₀ = branch2BClub α₀ := by
      unfold squareClub; exact ite_eq_left hρ₀Eq
    rw [hSq₀, hB2BEq]
  · have hαltρ : α < ρ := lt_of_le_of_ne hαleρ (Ne.symm hEq)
    by_cases hρLim : IsSuccLimit ρ
    · have hSq : squareClub α = branch2AClub α := by
        unfold squareClub; rw [ite_eq_right hEq, ite_eq_left ⟨hαltρ, hρLim⟩]
      rw [hSq]
      obtain ⟨hSub, hInd, hUnb, hCl, hOtp, τ, hτα, hCoh⟩ :=
        branch2AClub_spec hML hExReg hαltρ hρLim
      refine ⟨hSub, hInd, hUnb, hCl, hOtp, τ, hτα, fun α₀ hα₀ hτα₀ hLim ↦ ?_⟩
      obtain ⟨_, _, hα₀Ltρ₀, hρ₀Lim, hB2AEq⟩ := hCoh α₀ hα₀ hτα₀ hLim
      have hSq₀ : squareClub α₀ = branch2AClub α₀ := by
        unfold squareClub; rw [ite_eq_right hα₀Ltρ₀.ne', ite_eq_left ⟨hα₀Ltρ₀, hρ₀Lim⟩]
      rw [hSq₀, hB2AEq]
    · have hαωρ : α ≤ Ordinal.omega0 * ρ :=
        hαleρ.trans (by simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le ρ)
      have hEx : ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
          (∀ m, f m < α ∧ IsMultIndec (f m)) ∧ ∀ ξ < α, ∃ m, ξ ≤ f m :=
        exists_cofinal_multIndec_seq_of_not_isSuccLimit hML hβPos hReg n hαωρ hSingN hρLim
      have hNot2A : ¬ (α < ρ ∧ IsSuccLimit ρ) := fun h ↦ hρLim h.2
      have hSq : squareClub α = Set.range (Classical.choose hEx) := by
        unfold squareClub; rw [ite_eq_right hEq, ite_eq_right hNot2A, dite_eq_left hEx]
      rw [hSq]
      obtain ⟨hSub, hInd, hUnb, hNoLim, hOtp⟩ := natSeqClub_spec hML.1.1
        (Classical.choose_spec hEx).1 (Classical.choose_spec hEx).2.1
        (Classical.choose_spec hEx).2.2
      exact ⟨hSub, hInd, hUnb, fun α₀ hα₀ hLim ↦ (hNoLim α₀ hα₀ hLim).elim, hOtp,
        0, Ordinal.omega0_pos.trans hML.1.1,
        fun α₀ hα₀ _ hLim ↦ (hNoLim α₀ hα₀ hLim).elim⟩

/-- **Jensen's Square Principle $\Box_\kappa$ in $L$ (Pillar C8b)**: under $V = L$
(`constructibleClass = Set.univ`), $\Box_\kappa$ holds for every infinite cardinal `κ`. -/
theorem hasSquare_of_constructibleClass_eq_univ_aux
    (hVL : constructibleClass.{u} = Set.univ) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Cardinal.HasSquare κ := by
  have hJL : jensenClass.{u} = Set.univ := constructibleClass_eq_jensenClass_aux.symm.trans hVL
  have hExSing : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsMultIndecLim α →
      ∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α (β' + 1) :=
    fun α h1 h2 hML ↦ exists_not_isRegularInJensen_succ hJL rfl h1 h2 hML.1
  refine Cardinal.hasSquare_of_multIndecLim_eventually_coherent hκ squareClub
    (fun α h1 h2 hML ↦ (squareClub_spec hML (hExSing α h1 h2 hML)).1)
    (fun α h1 h2 hML ↦ (squareClub_spec hML (hExSing α h1 h2 hML)).2.1)
    (fun α h1 h2 hML ↦ (squareClub_spec hML (hExSing α h1 h2 hML)).2.2.1)
    (fun α h1 h2 hML ↦ (squareClub_spec hML (hExSing α h1 h2 hML)).2.2.2.1)
    (fun α h1 h2 hML ↦ (squareClub_spec hML (hExSing α h1 h2 hML)).2.2.2.2.1)
    (fun α h1 h2 hML ↦ ?_)
  obtain ⟨τ, hτα, hCoh⟩ := (squareClub_spec hML (hExSing α h1 h2 hML)).2.2.2.2.2
  exact ⟨τ, hτα, fun β hβα hgt hLim ↦ hCoh β hβα ((le_max_right _ _).trans_lt hgt) hLim⟩

end ZFSet
