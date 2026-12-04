module

public import PaperLib.RingTheory.Valuation.AlgebraicExtension
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Shifted Gauß Valuations and Uniqueness

This module constructs shifted Gauß valuations on `k[X]` and `RatFunc k` and characterizes
Gauß valuations on simple transcendental subextensions:

- `AddValuation.shiftedGaussPoly` and `AddValuation.shiftedGauss`: the shifted Gauß valuation
  centered at `α : k` of radius `γ : Γ` extending `v₀ : AddValuation k (WithTop Γ)` to `k[X]`
  and `RatFunc k`, with `supp = ⊥` and exact value group
  `v₀.valueGroup ⊔ AddSubgroup.zmultiples γ`.
- `AddValuation.IsGaussValuation`: predicate characterizing Gauß valuations on `k(X) ⊆ L`,
  satisfied by `shiftedGauss v₀ 0 γ` on `RatFunc k`, and satisfying uniqueness on `k⟮X⟯` (and on
  `L` when `k⟮X⟯ = ⊤`).
- `AddValuation.ratThreeVal` and `AddValuation.exists_gauss_and_nonGauss_shiftedGauss_ratFunc`:
  non-trivial witness over `(ℚ, v₃)` separating Gauß and non-Gauß shifted valuations.

## Main declarations

- `AddValuation.shiftedGaussPoly`, `AddValuation.shiftedGaussPoly_def`,
  `AddValuation.shiftedGaussPoly_C`, `AddValuation.shiftedGaussPoly_X_sub_C`,
  `AddValuation.shiftedGaussPoly_supp_eq_bot`: shifted Gauß valuation on `k[X]`.
- `AddValuation.shiftedGauss`, `AddValuation.shiftedGauss_def`,
  `AddValuation.shiftedGauss_algebraMap`, `AddValuation.shiftedGauss_C`,
  `AddValuation.comap_C_shiftedGauss`, `AddValuation.shiftedGauss_X_sub_C`,
  `AddValuation.valueGroup_shiftedGauss`: shifted Gauß valuation on `RatFunc k` and value group.
- `AddValuation.IsGaussValuation`, `AddValuation.isGaussValuation_def`,
  `AddValuation.isGaussValuation_iff`, `AddValuation.isGaussValuation_shiftedGauss_zero`,
  `AddValuation.eq_on_adjoin_of_isGaussValuation`,
  `AddValuation.eq_of_isGaussValuation_of_adjoin_eq_top`: Gauß valuation predicate and uniqueness.
- `AddValuation.ratThreeVal`, `AddValuation.ratThreeVal_apply`,
  `AddValuation.exists_gauss_and_nonGauss_shiftedGauss_ratFunc`: 3-adic valuation on `ℚ` and
  separating Gauß vs. non-Gauß witness over `ℚ`.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField

namespace AddValuation

section ShiftedGauss

variable {k Γ : Type*} [Field k] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private noncomputable def shiftedGaussValFun (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ)
    (f : k[X]) : WithTop Γ :=
  let pf := Polynomial.taylor α f
  pf.support.inf (fun i ↦ v₀ (pf.coeff i) + i • (γ : WithTop Γ))

private theorem shiftedGaussValFun_zero (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    shiftedGaussValFun v₀ α γ 0 = ⊤ := by
  simp [shiftedGaussValFun]

private theorem shiftedGaussValFun_one (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    shiftedGaussValFun v₀ α γ 1 = 0 := by
  rw [shiftedGaussValFun, Polynomial.taylor_one, Polynomial.support_C one_ne_zero,
    Finset.inf_singleton]
  simp

private theorem shiftedGaussValFun_le_term (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ)
    (f : k[X]) (i : ℕ) :
    shiftedGaussValFun v₀ α γ f ≤ v₀ ((Polynomial.taylor α f).coeff i) + i • (γ : WithTop Γ) := by
  by_cases hi : i ∈ (Polynomial.taylor α f).support
  · exact Finset.inf_le hi
  · rw [Polynomial.notMem_support_iff.mp hi, v₀.map_zero, WithTop.top_add]
    exact le_top

private theorem shiftedGaussValFun_add_ge (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ)
    (f g : k[X]) :
    min (shiftedGaussValFun v₀ α γ f) (shiftedGaussValFun v₀ α γ g) ≤
      shiftedGaussValFun v₀ α γ (f + g) := by
  refine Finset.le_inf fun i _ ↦ ?_
  rw [(Polynomial.taylor α).map_add, Polynomial.coeff_add]
  have h1 : min (v₀ ((Polynomial.taylor α f).coeff i)) (v₀ ((Polynomial.taylor α g).coeff i)) ≤
      v₀ ((Polynomial.taylor α f).coeff i + (Polynomial.taylor α g).coeff i) :=
    v₀.map_le_add (min_le_left _ _) (min_le_right _ _)
  have h2 : min (v₀ ((Polynomial.taylor α f).coeff i) + i • (γ : WithTop Γ))
      (v₀ ((Polynomial.taylor α g).coeff i) + i • (γ : WithTop Γ)) ≤
      v₀ ((Polynomial.taylor α f).coeff i + (Polynomial.taylor α g).coeff i) +
        i • (γ : WithTop Γ) := by
    rcases le_total (v₀ ((Polynomial.taylor α f).coeff i))
        (v₀ ((Polynomial.taylor α g).coeff i)) with hle | hle
    · rw [min_eq_left (add_le_add hle le_rfl)]
      exact add_le_add (by simpa [min_eq_left hle] using h1) le_rfl
    · rw [min_eq_right (add_le_add hle le_rfl)]
      exact add_le_add (by simpa [min_eq_right hle] using h1) le_rfl
  exact le_trans (min_le_min (shiftedGaussValFun_le_term v₀ α γ f i)
    (shiftedGaussValFun_le_term v₀ α γ g i)) h2

private theorem add_lt_add_of_le_of_lt_withTop {a₁ a₂ b₁ b₂ : WithTop Γ}
    (ha : a₁ ≠ ⊤) (hb : b₁ ≠ ⊤) (hla : a₁ ≤ a₂) (hlt : b₁ < b₂) :
    a₁ + b₁ < a₂ + b₂ := by
  lift a₁ to Γ using ha
  lift b₁ to Γ using hb
  cases a₂ with
  | top => simp [← WithTop.coe_add]
  | coe α₂ =>
    cases b₂ with
    | top => simp [← WithTop.coe_add]
    | coe β₂ =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_of_le_of_lt (WithTop.coe_le_coe.mp hla) (WithTop.coe_lt_coe.mp hlt)

private theorem add_lt_add_of_lt_of_le_withTop {a₁ a₂ b₁ b₂ : WithTop Γ}
    (ha : a₁ ≠ ⊤) (hb : b₁ ≠ ⊤) (hlt : a₁ < a₂) (hlb : b₁ ≤ b₂) :
    a₁ + b₁ < a₂ + b₂ := by
  rw [add_comm a₁ b₁, add_comm a₂ b₂]
  exact add_lt_add_of_le_of_lt_withTop hb ha hlb hlt

private theorem shiftedGaussValFun_mul (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ)
    (f g : k[X]) :
    shiftedGaussValFun v₀ α γ (f * g) =
      shiftedGaussValFun v₀ α γ f + shiftedGaussValFun v₀ α γ g := by
  classical
  by_cases hf : f = 0
  · subst hf; simp [shiftedGaussValFun_zero]
  by_cases hg : g = 0
  · subst hg; simp [shiftedGaussValFun_zero]
  let pf := Polynomial.taylor α f
  let pg := Polynomial.taylor α g
  have hpf0 : pf ≠ 0 := mt (Polynomial.taylor_eq_zero α f).mp hf
  have hpg0 : pg ≠ 0 := mt (Polynomial.taylor_eq_zero α g).mp hg
  let valF : ℕ → WithTop Γ := fun i ↦ v₀ (pf.coeff i) + i • (γ : WithTop Γ)
  let valG : ℕ → WithTop Γ := fun j ↦ v₀ (pg.coeff j) + j • (γ : WithTop Γ)
  let mF := shiftedGaussValFun v₀ α γ f
  let mG := shiftedGaussValFun v₀ α γ g
  have hmF_le : ∀ i : ℕ, mF ≤ valF i := fun i ↦ shiftedGaussValFun_le_term v₀ α γ f i
  have hmG_le : ∀ j : ℕ, mG ≤ valG j := fun j ↦ shiftedGaussValFun_le_term v₀ α γ g j
  have hmF_top : mF ≠ ⊤ := by
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hpf0
    have hlt : valF i < ⊤ := by
      rw [show valF i = v₀ (pf.coeff i) + (((i • γ : Γ) : WithTop Γ)) by
        simp [valF, ← WithTop.coe_nsmul]]
      exact WithTop.add_lt_top.mpr
        ⟨(v₀.ne_top_iff.mpr (Polynomial.mem_support_iff.mp hi)).lt_top, WithTop.coe_lt_top _⟩
    exact ne_top_of_lt ((Finset.inf_le hi).trans_lt hlt)
  have hmG_top : mG ≠ ⊤ := by
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hpg0
    have hlt : valG j < ⊤ := by
      rw [show valG j = v₀ (pg.coeff j) + (((j • γ : Γ) : WithTop Γ)) by
        simp [valG, ← WithTop.coe_nsmul]]
      exact WithTop.add_lt_top.mpr
        ⟨(v₀.ne_top_iff.mpr (Polynomial.mem_support_iff.mp hj)).lt_top, WithTop.coe_lt_top _⟩
    exact ne_top_of_lt ((Finset.inf_le hj).trans_lt hlt)
  have hge : mF + mG ≤ shiftedGaussValFun v₀ α γ (f * g) := by
    refine Finset.le_inf fun n _ ↦ ?_
    rw [Polynomial.taylor_mul, Polynomial.coeff_mul]
    by_cases hsum0 : ∑ p ∈ Finset.antidiagonal n, pf.coeff p.1 * pg.coeff p.2 = 0
    · rw [hsum0, v₀.map_zero, WithTop.top_add]; exact le_top
    · have hsne : (Finset.antidiagonal n).Nonempty :=
        ⟨(0, n), Finset.mem_antidiagonal.mpr (zero_add n)⟩
      obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image (Finset.antidiagonal n)
        (fun p ↦ v₀ (pf.coeff p.1 * pg.coeff p.2)) hsne
      have hv_sum := v₀.map_le_sum fun p hp ↦ hp₀_min p hp
      have hp₀_add : p₀.1 + p₀.2 = n := Finset.mem_antidiagonal.mp hp₀
      calc mF + mG ≤ valF p₀.1 + valG p₀.2 := add_le_add (hmF_le p₀.1) (hmG_le p₀.2)
        _ = v₀ (pf.coeff p₀.1 * pg.coeff p₀.2) + n • (γ : WithTop Γ) := by
            simp only [valF, valG, v₀.map_mul, ← hp₀_add, add_nsmul]; abel
        _ ≤ v₀ (∑ p ∈ Finset.antidiagonal n, pf.coeff p.1 * pg.coeff p.2) +
              n • (γ : WithTop Γ) := add_le_add hv_sum le_rfl
  obtain ⟨i₁, hi₁_supp, hi₁_eq⟩ := Finset.exists_mem_eq_inf pf.support
    (Polynomial.support_nonempty.mpr hpf0) valF
  obtain ⟨j₁, hj₁_supp, hj₁_eq⟩ := Finset.exists_mem_eq_inf pg.support
    (Polynomial.support_nonempty.mpr hpg0) valG
  let SF := pf.support.filter (fun i ↦ valF i = mF)
  let SG := pg.support.filter (fun j ↦ valG j = mG)
  have hSF : SF.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨hi₁_supp, hi₁_eq.symm⟩⟩
  have hSG : SG.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁_supp, hj₁_eq.symm⟩⟩
  let i₀ := SF.min' hSF
  let j₀ := SG.min' hSG
  have hi₀_mem : i₀ ∈ SF := SF.min'_mem hSF
  have hj₀_mem : j₀ ∈ SG := SG.min'_mem hSG
  have hi₀_val : valF i₀ = mF := (Finset.mem_filter.mp hi₀_mem).2
  have hj₀_val : valG j₀ = mG := (Finset.mem_filter.mp hj₀_mem).2
  have hi₀_supp : i₀ ∈ pf.support := (Finset.mem_filter.mp hi₀_mem).1
  have hj₀_supp : j₀ ∈ pg.support := (Finset.mem_filter.mp hj₀_mem).1
  have hlt_left : ∀ i < i₀, mF < valF i := fun i hi ↦ by
    refine lt_of_le_of_ne (hmF_le i) fun heq ↦ ?_
    by_cases his : i ∈ pf.support
    · exact absurd (SF.min'_le i (Finset.mem_filter.mpr ⟨his, heq.symm⟩)) (not_le_of_gt hi)
    · have hc0 : pf.coeff i = 0 := Polynomial.notMem_support_iff.mp his
      have htop : valF i = ⊤ := by simp [valF, hc0]
      rw [htop] at heq
      exact hmF_top heq
  have hlt_right : ∀ j < j₀, mG < valG j := fun j hj ↦ by
    refine lt_of_le_of_ne (hmG_le j) fun heq ↦ ?_
    by_cases hjs : j ∈ pg.support
    · exact absurd (SG.min'_le j (Finset.mem_filter.mpr ⟨hjs, heq.symm⟩)) (not_le_of_gt hj)
    · have hc0 : pg.coeff j = 0 := Polynomial.notMem_support_iff.mp hjs
      have htop : valG j = ⊤ := by simp [valG, hc0]
      rw [htop] at heq
      exact hmG_top heq
  have hterm_lt : ∀ p ∈ Finset.antidiagonal (i₀ + j₀), p ≠ (i₀, j₀) →
      v₀ (pf.coeff i₀ * pg.coeff j₀) < v₀ (pf.coeff p.1 * pg.coeff p.2) := by
    intro p hp hne
    have hp_sum : p.1 + p.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hp
    have hval_lt : valF i₀ + valG j₀ < valF p.1 + valG p.2 := by
      rw [hi₀_val, hj₀_val]
      rcases lt_or_ge p.1 i₀ with hlt | hge_i
      · exact add_lt_add_of_lt_of_le_withTop hmF_top hmG_top (hlt_left p.1 hlt) (hmG_le p.2)
      · have hlt_j : p.2 < j₀ := by
          rcases eq_or_lt_of_le hge_i with heq_i | _
          · have hne_j : p.2 ≠ j₀ := fun heq_j ↦ hne (Prod.ext heq_i.symm heq_j)
            omega
          · omega
        exact add_lt_add_of_le_of_lt_withTop hmF_top hmG_top (hmF_le p.1) (hlt_right p.2 hlt_j)
    have hshift :
        v₀ (pf.coeff i₀ * pg.coeff j₀) + (((i₀ + j₀) • γ : Γ) : WithTop Γ) <
          v₀ (pf.coeff p.1 * pg.coeff p.2) + (((i₀ + j₀) • γ : Γ) : WithTop Γ) := by
      calc v₀ (pf.coeff i₀ * pg.coeff j₀) + (((i₀ + j₀) • γ : Γ) : WithTop Γ)
          = valF i₀ + valG j₀ := by
            simp only [valF, valG, v₀.map_mul, ← WithTop.coe_nsmul]
            rw [add_nsmul, WithTop.coe_add]
            abel_nf
        _ < valF p.1 + valG p.2 := hval_lt
        _ = v₀ (pf.coeff p.1 * pg.coeff p.2) + (((i₀ + j₀) • γ : Γ) : WithTop Γ) := by
            simp only [valF, valG, v₀.map_mul, ← WithTop.coe_nsmul]
            rw [← hp_sum, add_nsmul, WithTop.coe_add]
            abel_nf
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
      (v₀.ne_top_iff.mpr (mul_ne_zero (Polynomial.mem_support_iff.mp hi₀_supp)
        (Polynomial.mem_support_iff.mp hj₀_supp)))
    rw [← ha] at hshift ⊢
    cases hpb : v₀ (pf.coeff p.1 * pg.coeff p.2) with
    | top => exact WithTop.coe_lt_top _
    | coe b =>
      rw [hpb, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hshift
      exact WithTop.coe_lt_coe.mpr (lt_of_add_lt_add_right hshift)
  have hcoeff_val : v₀ ((Polynomial.taylor α (f * g)).coeff (i₀ + j₀)) =
      v₀ (pf.coeff i₀ * pg.coeff j₀) := by
    rw [Polynomial.taylor_mul, Polynomial.coeff_mul]
    change v₀ (∑ p ∈ Finset.antidiagonal (i₀ + j₀), pf.coeff p.1 * pg.coeff p.2) =
      v₀ (pf.coeff i₀ * pg.coeff j₀)
    exact v₀.map_sum_eq_of_lt (s := Finset.antidiagonal (i₀ + j₀))
      (f := fun p ↦ pf.coeff p.1 * pg.coeff p.2) (i₀ := (i₀, j₀))
      (Finset.mem_antidiagonal.mpr rfl) hterm_lt
  have hcoeff_ne : (Polynomial.taylor α (f * g)).coeff (i₀ + j₀) ≠ 0 := by
    intro h0
    have hne : pf.coeff i₀ * pg.coeff j₀ ≠ 0 :=
      mul_ne_zero (Polynomial.mem_support_iff.mp hi₀_supp)
        (Polynomial.mem_support_iff.mp hj₀_supp)
    rw [h0, v₀.map_zero] at hcoeff_val
    exact v₀.ne_top_iff.mpr hne hcoeff_val.symm
  have hle : shiftedGaussValFun v₀ α γ (f * g) ≤ mF + mG := by
    calc shiftedGaussValFun v₀ α γ (f * g)
        ≤ v₀ ((Polynomial.taylor α (f * g)).coeff (i₀ + j₀)) + (i₀ + j₀) • (γ : WithTop Γ) :=
          Finset.inf_le (Polynomial.mem_support_iff.mpr hcoeff_ne)
      _ = valF i₀ + valG j₀ := by
          rw [hcoeff_val, v₀.map_mul, add_nsmul]
          change _ = v₀ (pf.coeff i₀) + i₀ • (γ : WithTop Γ) +
            (v₀ (pg.coeff j₀) + j₀ • (γ : WithTop Γ))
          abel
      _ = mF + mG := by rw [hi₀_val, hj₀_val]
  exact le_antisymm hle hge

/-- The *shifted Gauß valuation* on `k[X]` centered at `α : k` of radius `γ : Γ` extending
`v₀ : AddValuation k (WithTop Γ)`. -/
@[no_expose]
noncomputable def shiftedGaussPoly (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    AddValuation k[X] (WithTop Γ) :=
  AddValuation.of (shiftedGaussValFun v₀ α γ)
    (shiftedGaussValFun_zero v₀ α γ)
    (shiftedGaussValFun_one v₀ α γ)
    (fun f g ↦ shiftedGaussValFun_add_ge v₀ α γ f g)
    (shiftedGaussValFun_mul v₀ α γ)

theorem shiftedGaussPoly_def (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) (f : k[X]) :
    v₀.shiftedGaussPoly α γ f =
      (Polynomial.taylor α f).support.inf
        (fun i ↦ v₀ ((Polynomial.taylor α f).coeff i) + i • (γ : WithTop Γ)) := by rfl

@[simp]
theorem shiftedGaussPoly_C (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) (c : k) :
    v₀.shiftedGaussPoly α γ (Polynomial.C c) = v₀ c := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp [shiftedGaussPoly_def, Polynomial.taylor_C, Polynomial.support_C hc]

@[simp]
theorem shiftedGaussPoly_X_sub_C (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    v₀.shiftedGaussPoly α γ (Polynomial.X - Polynomial.C α) = (γ : WithTop Γ) := by
  have ht : Polynomial.taylor α (Polynomial.X - Polynomial.C α) = Polynomial.X := by
    rw [(Polynomial.taylor α).map_sub, Polynomial.taylor_X, Polynomial.taylor_C,
      add_sub_cancel_right]
  rw [shiftedGaussPoly_def, ht, Polynomial.support_X]
  simp

theorem shiftedGaussPoly_supp_eq_bot (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    (v₀.shiftedGaussPoly α γ).supp = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [mem_supp_iff] at hf
  rw [Ideal.mem_bot]
  by_contra hf0
  have hpf0 : Polynomial.taylor α f ≠ 0 := mt (Polynomial.taylor_eq_zero α f).mp hf0
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hpf0
  have hlt : v₀ ((Polynomial.taylor α f).coeff i) + i • (γ : WithTop Γ) < ⊤ := by
    rw [← WithTop.coe_nsmul]
    exact WithTop.add_lt_top.mpr
      ⟨(v₀.ne_top_iff.mpr (Polynomial.mem_support_iff.mp hi)).lt_top, WithTop.coe_lt_top _⟩
  have hle : v₀.shiftedGaussPoly α γ f ≤
      v₀ ((Polynomial.taylor α f).coeff i) + i • (γ : WithTop Γ) := by
    rw [shiftedGaussPoly_def]
    exact Finset.inf_le hi
  rw [hf] at hle
  exact not_top_lt (hle.trans_lt hlt)

/-- The *shifted Gauß valuation* on `RatFunc k` centered at `α : k` of radius `γ : Γ` extending
`v₀ : AddValuation k (WithTop Γ)`. -/
@[no_expose]
noncomputable def shiftedGauss (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    AddValuation (RatFunc k) (WithTop Γ) :=
  (v₀.shiftedGaussPoly α γ).extendToFractionRing (v₀.shiftedGaussPoly_supp_eq_bot α γ) (RatFunc k)

theorem shiftedGauss_def (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    v₀.shiftedGauss α γ =
      (v₀.shiftedGaussPoly α γ).extendToFractionRing
        (v₀.shiftedGaussPoly_supp_eq_bot α γ) (RatFunc k) := by rfl

@[simp]
theorem shiftedGauss_algebraMap (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) (f : k[X]) :
    v₀.shiftedGauss α γ (algebraMap k[X] (RatFunc k) f) = v₀.shiftedGaussPoly α γ f :=
  extendToFractionRing_algebraMap _ _ _ f

@[simp]
theorem shiftedGauss_C (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) (c : k) :
    v₀.shiftedGauss α γ (RatFunc.C c) = v₀ c := by
  change v₀.shiftedGauss α γ (algebraMap k[X] (RatFunc k) (Polynomial.C c)) = v₀ c
  rw [shiftedGauss_algebraMap, shiftedGaussPoly_C]

@[simp]
theorem comap_C_shiftedGauss (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    (v₀.shiftedGauss α γ).comap RatFunc.C = v₀ :=
  ext (v₀.shiftedGauss_C α γ)

@[simp]
theorem shiftedGauss_X_sub_C (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    v₀.shiftedGauss α γ (RatFunc.X - RatFunc.C α) = (γ : WithTop Γ) := by
  have h : (RatFunc.X - RatFunc.C α : RatFunc k) =
      algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C α) := by
    rw [_root_.map_sub, RatFunc.algebraMap_X]
    rfl
  rw [h, shiftedGauss_algebraMap, shiftedGaussPoly_X_sub_C]

theorem valueGroup_shiftedGauss (v₀ : AddValuation k (WithTop Γ)) (α : k) (γ : Γ) :
    (v₀.shiftedGauss α γ).valueGroup = v₀.valueGroup ⊔ AddSubgroup.zmultiples γ := by
  rw [shiftedGauss_def, valueGroup_extendToFractionRing]
  apply le_antisymm
  · rw [valueGroup_def, AddSubgroup.closure_le]
    intro δ hδ
    rw [mem_valueSet_iff] at hδ
    obtain ⟨f, hf⟩ := hδ
    by_cases hf0 : f = 0
    · subst hf0; simp at hf
    have hpf0 : Polynomial.taylor α f ≠ 0 := mt (Polynomial.taylor_eq_zero α f).mp hf0
    obtain ⟨i, hi, hi_eq⟩ := Finset.exists_mem_eq_inf (Polynomial.taylor α f).support
      (Polynomial.support_nonempty.mpr hpf0)
      (fun i ↦ v₀ ((Polynomial.taylor α f).coeff i) + i • (γ : WithTop Γ))
    have hc : (Polynomial.taylor α f).coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    obtain ⟨c_val, hc_val⟩ := WithTop.ne_top_iff_exists.mp (v₀.ne_top_iff.mpr hc)
    have hfg : (δ : WithTop Γ) = v₀.shiftedGaussPoly α γ f := hf.symm
    have heq : (δ : WithTop Γ) = ((c_val + (i : ℤ) • γ : Γ) : WithTop Γ) := by
      rw [hfg, shiftedGaussPoly_def, hi_eq, ← hc_val]
      simp [WithTop.coe_add, natCast_zsmul, WithTop.coe_nsmul]
    rw [WithTop.coe_inj] at heq
    rw [heq]
    refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left
      ((v₀.mem_valueGroup_field_iff c_val).mpr ⟨_, hc, hc_val.symm⟩)) ?_
    exact AddSubgroup.mem_sup_right ⟨(i : ℤ), rfl⟩
  · refine sup_le ?_ ?_
    · rw [← valueGroup_extendToFractionRing (v₀.shiftedGaussPoly α γ)
        (v₀.shiftedGaussPoly_supp_eq_bot α γ) (RatFunc k), ← v₀.shiftedGauss_def α γ]
      conv_lhs => rw [← v₀.comap_C_shiftedGauss α γ]
      exact valueGroup_comap_le _ _
    · rw [AddSubgroup.zmultiples_le, ← valueGroup_extendToFractionRing (v₀.shiftedGaussPoly α γ)
        (v₀.shiftedGaussPoly_supp_eq_bot α γ) (RatFunc k), ← v₀.shiftedGauss_def α γ]
      exact (v₀.shiftedGauss α γ).mem_valueGroup_of_eq_coe (a := RatFunc.X - RatFunc.C α)
        (v₀.shiftedGauss_X_sub_C α γ)

end ShiftedGauss

section IsGaussValuation

/-- An additive valuation `v : AddValuation L (WithTop Γ)` over `k` is a *Gauß valuation* on
`k(X)` (`X : L`) if `X ≠ 0` and for every `f : k[X]`,
`v (Polynomial.aeval X f) = f.support.inf (fun i ↦ v (algebraMap k L (f.coeff i)) + i • v X)`. -/
def IsGaussValuation (k : Type*) {L Γ : Type*} [Field k] [Field L] [Algebra k L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation L (WithTop Γ)) (X : L) : Prop :=
  X ≠ 0 ∧ ∀ f : k[X], v (Polynomial.aeval X f) =
    f.support.inf (fun i ↦ v (algebraMap k L (f.coeff i)) + i • v X)

theorem isGaussValuation_def (k : Type*) {L Γ : Type*} [Field k] [Field L] [Algebra k L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation L (WithTop Γ)) (X : L) :
    v.IsGaussValuation k X =
      (X ≠ 0 ∧ ∀ f : k[X], v (Polynomial.aeval X f) =
        f.support.inf (fun i ↦ v (algebraMap k L (f.coeff i)) + i • v X)) := by rfl

@[simp, grind =]
theorem isGaussValuation_iff (k : Type*) {L Γ : Type*} [Field k] [Field L] [Algebra k L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation L (WithTop Γ)) (X : L) :
    v.IsGaussValuation k X ↔
      X ≠ 0 ∧ ∀ f : k[X], v (Polynomial.aeval X f) =
        f.support.inf (fun i ↦ v (algebraMap k L (f.coeff i)) + i • v X) :=
  Iff.rfl

end IsGaussValuation

section GaussCriterion

variable {k Γ : Type*} [Field k] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem isGaussValuation_shiftedGauss_zero (v₀ : AddValuation k (WithTop Γ)) (γ : Γ) :
    (v₀.shiftedGauss 0 γ).IsGaussValuation k RatFunc.X := by
  refine ⟨RatFunc.X_ne_zero, fun f ↦ ?_⟩
  have h1 : Polynomial.aeval (RatFunc.X : RatFunc k) f = algebraMap k[X] (RatFunc k) f := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [_root_.map_add, _root_.map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_X, ← _root_.map_pow, ← _root_.map_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
  have hX : (v₀.shiftedGauss 0 γ) RatFunc.X = (γ : WithTop Γ) := by
    simpa [sub_zero, map_zero] using v₀.shiftedGauss_X_sub_C 0 γ
  rw [h1, shiftedGauss_algebraMap, shiftedGaussPoly_def, Polynomial.taylor_zero]
  refine Finset.inf_congr rfl fun i _ ↦ ?_
  rw [hX, RatFunc.algebraMap_eq_C, v₀.shiftedGauss_C 0 γ (f.coeff i)]

theorem eq_on_adjoin_of_isGaussValuation {L : Type*} [Field L] [Algebra k L]
    {X : L} (hX : Transcendental k X) {v₁ v₂ : AddValuation L (WithTop Γ)}
    (hv₁ : v₁.IsGaussValuation k X) (hv₂ : v₂.IsGaussValuation k X)
    (hcomap : v₁.comap (algebraMap k L) = v₂.comap (algebraMap k L))
    (hvalX : v₁ X = v₂ X) :
    ∀ z ∈ k⟮X⟯, v₁ z = v₂ z := by
  have hpoly : ∀ f : k[X], v₁ (Polynomial.aeval X f) = v₂ (Polynomial.aeval X f) := fun f ↦ by
    rw [hv₁.2 f, hv₂.2 f]
    refine Finset.inf_congr rfl fun i _ ↦ ?_
    rw [← comap_apply, hcomap, comap_apply, hvalX]
  intro z hz
  let e := RatFunc.algEquivOfTranscendental X hX
  let u : RatFunc k := e.symm ⟨z, hz⟩
  have hz_eq : z = Polynomial.aeval X u.num / Polynomial.aeval X u.denom := by
    have h1 : (e u : L) = z := congrArg (fun x : k⟮X⟯ ↦ (x : L)) (e.apply_symm_apply ⟨z, hz⟩)
    rw [← h1]
    have h2 := RatFunc.algEquivOfTranscendental_apply X hX u
    exact h2
  rw [hz_eq, v₁.map_div, v₂.map_div, hpoly u.num, hpoly u.denom]

theorem eq_of_isGaussValuation_of_adjoin_eq_top {L : Type*} [Field L] [Algebra k L]
    {X : L} (hX : Transcendental k X) (htop : k⟮X⟯ = ⊤) {v₁ v₂ : AddValuation L (WithTop Γ)}
    (hv₁ : v₁.IsGaussValuation k X) (hv₂ : v₂.IsGaussValuation k X)
    (hcomap : v₁.comap (algebraMap k L) = v₂.comap (algebraMap k L))
    (hvalX : v₁ X = v₂ X) :
    v₁ = v₂ :=
  ext fun z ↦ eq_on_adjoin_of_isGaussValuation hX hv₁ hv₂ hcomap hvalX z (htop ▸ trivial)

end GaussCriterion

section Witnesses

private noncomputable def ratThreeValFun (q : ℚ) : WithTop ℚ :=
  if q = 0 then ⊤ else (((padicValRat 3 q : ℤ) : ℚ) : WithTop ℚ)

private theorem ratThreeValFun_zero : ratThreeValFun 0 = ⊤ := by simp [ratThreeValFun]

private theorem ratThreeValFun_one : ratThreeValFun 1 = 0 := by
  simp [ratThreeValFun, padicValRat.one]

private theorem ratThreeValFun_add (x y : ℚ) :
    min (ratThreeValFun x) (ratThreeValFun y) ≤ ratThreeValFun (x + y) := by
  by_cases hx : x = 0; · subst hx; simp [ratThreeValFun_zero]
  by_cases hy : y = 0; · subst hy; simp [ratThreeValFun_zero]
  by_cases hxy : x + y = 0; · rw [hxy, ratThreeValFun_zero]; exact le_top
  simp only [ratThreeValFun, hx, hy, hxy, ↓reduceIte]
  have hmin := padicValRat.min_le_padicValRat_add (p := 3) hxy
  rcases le_total (padicValRat 3 x) (padicValRat 3 y) with hle | hle
  · have hq : (((padicValRat 3 x : ℤ) : ℚ) : WithTop ℚ) ≤
        (((padicValRat 3 y : ℤ) : ℚ) : WithTop ℚ) := by
      exact_mod_cast hle
    rw [min_eq_left hq]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast (min_eq_left hle ▸ hmin))
  · have hq : (((padicValRat 3 y : ℤ) : ℚ) : WithTop ℚ) ≤
        (((padicValRat 3 x : ℤ) : ℚ) : WithTop ℚ) := by
      exact_mod_cast hle
    rw [min_eq_right hq]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast (min_eq_right hle ▸ hmin))

private theorem ratThreeValFun_mul (x y : ℚ) :
    ratThreeValFun (x * y) = ratThreeValFun x + ratThreeValFun y := by
  by_cases hx : x = 0; · subst hx; simp [ratThreeValFun_zero]
  by_cases hy : y = 0; · subst hy; simp [ratThreeValFun_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [ratThreeValFun, hx, hy, hxy, ↓reduceIte, padicValRat.mul hx hy]
  rw [← WithTop.coe_add, WithTop.coe_inj]
  push_cast
  rfl

/-- The `3`-adic additive valuation `ℚ → WithTop ℚ`. -/
@[no_expose]
noncomputable def ratThreeVal : AddValuation ℚ (WithTop ℚ) :=
  AddValuation.of ratThreeValFun ratThreeValFun_zero ratThreeValFun_one
    ratThreeValFun_add ratThreeValFun_mul

@[simp, grind =]
theorem ratThreeVal_apply (q : ℚ) :
    ratThreeVal q = if q = 0 then ⊤ else (((padicValRat 3 q : ℤ) : ℚ) : WithTop ℚ) := by
  rfl

/-- Non-trivial witness separating Gauß and non-Gauß shifted valuations over `(ℚ, v₃)`:
`shiftedGauss ratThreeVal 0 (1 / 2)` is a Gauß valuation on `ℚ(X)` over `ℚ`, whereas
`shiftedGauss ratThreeVal 1 (1 / 2)` is not Gauß on `ℚ(X)` over `ℚ` and satisfies
`w₂ X < w₂ (X - 1)`. -/
theorem exists_gauss_and_nonGauss_shiftedGauss_ratFunc :
    ∃ (w₁ w₂ : AddValuation (RatFunc ℚ) (WithTop ℚ)),
      w₁.IsGaussValuation ℚ (RatFunc.X : RatFunc ℚ) ∧
      ¬ w₂.IsGaussValuation ℚ (RatFunc.X : RatFunc ℚ) ∧
      (w₁.comap (algebraMap ℚ (RatFunc ℚ)) = ratThreeVal ∧
        w₂.comap (algebraMap ℚ (RatFunc ℚ)) = ratThreeVal) ∧
        w₂ (RatFunc.X : RatFunc ℚ) < w₂ ((RatFunc.X : RatFunc ℚ) - 1) := by
  let w₁ := ratThreeVal.shiftedGauss 0 (1 / 2 : ℚ)
  let w₂ := ratThreeVal.shiftedGauss 1 (1 / 2 : ℚ)
  have hwX : w₂ (RatFunc.X : RatFunc ℚ) = 0 := by
    have hX : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X :=
      RatFunc.algebraMap_X
    rw [hX]
    change (ratThreeVal.shiftedGauss 1 (1 / 2 : ℚ)) (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) = 0
    rw [shiftedGauss_algebraMap, shiftedGaussPoly_def]
    have ht : Polynomial.taylor (1 : ℚ) (Polynomial.X : ℚ[X]) = Polynomial.X + 1 := by
      rw [Polynomial.taylor_X, Polynomial.C_1]
    rw [ht]
    have hsupp : (Polynomial.X + 1 : ℚ[X]).support = {0, 1} := by
      ext i
      rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      rcases i with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
    rw [hsupp, Finset.inf_insert, Finset.inf_singleton]
    have h0 : ((Polynomial.X + 1 : ℚ[X]).coeff 0) = 1 := by simp
    have h1 : ((Polynomial.X + 1 : ℚ[X]).coeff 1) = 1 := by simp [Polynomial.coeff_one]
    rw [h0, h1, ratThreeVal.map_one, zero_nsmul, zero_add, one_nsmul, zero_add]
    exact min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))
  have hw_sub : w₂ ((RatFunc.X : RatFunc ℚ) - 1) = ((1 / 2 : ℚ) : WithTop ℚ) := by
    have h1 : (RatFunc.C (1 : ℚ) : RatFunc ℚ) = 1 := RatFunc.C.map_one
    rw [← h1]
    exact ratThreeVal.shiftedGauss_X_sub_C 1 (1 / 2)
  have hnot_gauss : ¬ w₂.IsGaussValuation ℚ (RatFunc.X : RatFunc ℚ) := by
    intro hg
    have hf := hg.2 (Polynomial.X - 1 : ℚ[X])
    have haev : Polynomial.aeval (RatFunc.X : RatFunc ℚ) (Polynomial.X - 1 : ℚ[X]) =
        (RatFunc.X : RatFunc ℚ) - 1 := by simp
    rw [haev, hw_sub] at hf
    have hsupp : (Polynomial.X - 1 : ℚ[X]).support = {0, 1} := by
      ext i
      rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      rcases i with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
    rw [hsupp, Finset.inf_insert, Finset.inf_singleton, hwX] at hf
    have halg_rat : ∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q = RatFunc.C q := fun q ↦ by
      rw [_root_.eq_ratCast, ← _root_.map_ratCast (RatFunc.C (K := ℚ)) q, Rat.cast_id]
    have h0 : ((Polynomial.X - 1 : ℚ[X]).coeff 0) = -1 := by simp
    have h1 : ((Polynomial.X - 1 : ℚ[X]).coeff 1) = 1 := by simp [Polynomial.coeff_one]
    have hc0 : w₂ (algebraMap ℚ (RatFunc ℚ) ((Polynomial.X - 1 : ℚ[X]).coeff 0)) = 0 := by
      rw [h0, halg_rat]
      change (ratThreeVal.shiftedGauss 1 (1 / 2)) (RatFunc.C (-1)) = 0
      rw [shiftedGauss_C, ratThreeVal.map_neg, ratThreeVal.map_one]
    have hc1 : w₂ (algebraMap ℚ (RatFunc ℚ) ((Polynomial.X - 1 : ℚ[X]).coeff 1)) = 0 := by
      rw [h1, halg_rat]
      change (ratThreeVal.shiftedGauss 1 (1 / 2)) (RatFunc.C 1) = 0
      rw [shiftedGauss_C, ratThreeVal.map_one]
    simp only [hc0, hc1, zero_nsmul, one_nsmul, add_zero, min_self] at hf
    have hfalse : (1 / 2 : ℚ) = 0 := WithTop.coe_inj.mp hf
    norm_num at hfalse
  have hcomap₁ : w₁.comap (algebraMap ℚ (RatFunc ℚ)) = ratThreeVal := by
    ext q
    rw [comap_apply, _root_.eq_ratCast]
    have hC : (q : RatFunc ℚ) = RatFunc.C q := by
      rw [← _root_.map_ratCast (RatFunc.C (K := ℚ)) q, Rat.cast_id]
    rw [hC]
    exact ratThreeVal.shiftedGauss_C 0 (1 / 2) q
  have hcomap₂ : w₂.comap (algebraMap ℚ (RatFunc ℚ)) = ratThreeVal := by
    ext q
    rw [comap_apply, _root_.eq_ratCast]
    have hC : (q : RatFunc ℚ) = RatFunc.C q := by
      rw [← _root_.map_ratCast (RatFunc.C (K := ℚ)) q, Rat.cast_id]
    rw [hC]
    exact ratThreeVal.shiftedGauss_C 1 (1 / 2) q
  have hg₁ : w₁.IsGaussValuation ℚ (RatFunc.X : RatFunc ℚ) := by
    have hAlg : (RatFunc.instAlgebraOfPolynomial ℚ ℚ : Algebra ℚ (RatFunc ℚ)) =
        DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    have hg0 := ratThreeVal.isGaussValuation_shiftedGauss_zero (1 / 2 : ℚ)
    change @IsGaussValuation ℚ (RatFunc ℚ) ℚ _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _ _ _
      w₁ (RatFunc.X : RatFunc ℚ) at hg0
    exact hAlg ▸ hg0
  refine ⟨w₁, w₂, hg₁, hnot_gauss, ⟨hcomap₁, hcomap₂⟩, ?_⟩
  rw [hwX, hw_sub]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

end Witnesses

end AddValuation
