module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.PrimitiveFrameCount

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Inert Residue-Field Primitive Hermitian Frame Counting

This module computes exact Hermitian unit-sphere, isotropic-cone, and arbitrary-rank
primitive Hermitian frame cardinalities and densities over the residue field of an inert
unramified quadratic extension $E/F$.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

section InertFrameCount

section FinQuadHerm

variable {kF kE : Type*} [Field kF] [Field kE]

private def hform (σ : kE →+* kE) {k : ℕ} (u v : Fin k → kE) : kE :=
  ∑ i, σ (u i) * v i

private theorem hform_symm (σ : kE →+* kE) (hσ : ∀ x, σ (σ x) = x) {k : ℕ} (u v : Fin k → kE) :
    σ (hform σ u v) = hform σ v u := by
  simp only [hform, map_sum, map_mul, hσ, mul_comm]

private theorem hform_add_right (σ : kE →+* kE) {k : ℕ} (u v w : Fin k → kE) :
    hform σ u (v + w) = hform σ u v + hform σ u w := by
  simp only [hform, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem hform_smul_right (σ : kE →+* kE) {k : ℕ} (c : kE) (u v : Fin k → kE) :
    hform σ u (c • v) = c * hform σ u v := by
  simp only [hform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring

private theorem hform_add_left (σ : kE →+* kE) {k : ℕ} (u v w : Fin k → kE) :
    hform σ (u + v) w = hform σ u w + hform σ v w := by
  simp only [hform, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private theorem hform_smul_left (σ : kE →+* kE) {k : ℕ} (c : kE) (u v : Fin k → kE) :
    hform σ (c • u) v = σ c * hform σ u v := by
  simp only [hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

private theorem hform_zero_right (σ : kE →+* kE) {k : ℕ} (u : Fin k → kE) :
    hform σ u 0 = 0 := by simp [hform]

private theorem hform_zero_left (σ : kE →+* kE) {k : ℕ} (v : Fin k → kE) :
    hform σ 0 v = 0 := by simp [hform]

private theorem hform_sub_right (σ : kE →+* kE) {k : ℕ} (u v w : Fin k → kE) :
    hform σ u (v - w) = hform σ u v - hform σ u w := by
  simp only [hform, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem hform_eq_zero_of_forall (σ : kE →+* kE) {k : ℕ}
    {v : Fin k → kE} (h : ∀ u : Fin k → kE, hform σ u v = 0) : v = 0 := by
  funext i
  have hi := h (Pi.single i 1)
  have h1 : hform σ (Pi.single i 1) v = v i := by
    simp only [hform]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  simpa [h1] using hi

variable [Finite kF] [Finite kE]

private theorem hform_N0_N1 (ι : kF →+* kE) (σ : kE →+* kE)
    (hι_inj : Function.Injective ι) (hσ : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x = x ↔ x ∈ Set.range ι)
    (hnorm : ∀ a : kF, a ≠ 0 → Nat.card { x : kE // σ x * x = ι a } = Nat.card kF + 1)
    (hcardE : Nat.card kE = Nat.card kF ^ 2) (m : ℕ) :
    (Nat.card { v : Fin m → kE // hform σ v v = 0 } : ℤ) * (Nat.card kF : ℤ) =
      (Nat.card kF : ℤ) ^ (2 * m) + ((Nat.card kF : ℤ) - 1) * (-(Nat.card kF : ℤ)) ^ m ∧
    (Nat.card { v : Fin m → kE // hform σ v v = 1 } : ℤ) * (Nat.card kF : ℤ) =
      (Nat.card kF : ℤ) ^ (2 * m) - (-(Nat.card kF : ℤ)) ^ m := by
  classical
  let _ : Fintype kF := Fintype.ofFinite kF
  let _ : Fintype kE := Fintype.ofFinite kE
  set q : ℕ := Nat.card kF
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hnorm_ex : ∀ a : kF, a ≠ 0 → ∃ c : kE, σ c * c = ι a := fun a ha ↦ by
    have hpos : 0 < Nat.card { x : kE // σ x * x = ι a } := by rw [hnorm a ha]; omega
    rcases Nat.card_pos_iff.mp hpos |>.1 with ⟨c, hc⟩; exact ⟨c, hc⟩
  have hfiber_eq : ∀ (n : ℕ) (a : kF), a ≠ 0 →
      Nat.card { v : Fin n → kE // hform σ v v = ι a } =
        Nat.card { v : Fin n → kE // hform σ v v = 1 } := fun n a ha ↦ by
    rcases hnorm_ex a ha with ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h ↦ ha (hι_inj (by rw [← hc, h, mul_zero, map_zero]))
    have hσc0 : σ c ≠ 0 := fun h ↦ hc0 (by have := congrArg σ h; rwa [hσ, map_zero] at this)
    refine Nat.card_congr
      { toFun := fun ⟨v, hv⟩ ↦ ⟨c⁻¹ • v, by
          rw [hform_smul_left, hform_smul_right, hv, ← hc, map_inv₀]
          field_simp [hc0, hσc0]⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨c • v, by
          rw [hform_smul_left, hform_smul_right, hv, mul_one, hc]⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (smul_inv_smul₀ hc0 v)
        right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (inv_smul_smul₀ hc0 v) }
  have hsum_all : ∀ n : ℕ,
      Nat.card { v : Fin n → kE // hform σ v v = 0 } +
        (q - 1) * Nat.card { v : Fin n → kE // hform σ v v = 1 } = q ^ (2 * n) := fun n ↦ by
    let φ : (Fin n → kE) → kF := fun v ↦ ((hfix (hform σ v v)).1 (hform_symm σ hσ v v)).choose
    have hφ : ∀ v, ι (φ v) = hform σ v v :=
      fun v ↦ ((hfix (hform σ v v)).1 (hform_symm σ hσ v v)).choose_spec
    let e : (Fin n → kE) ≃ Σ a : kF, { v : Fin n → kE // hform σ v v = ι a } :=
      { toFun := fun v ↦ ⟨φ v, ⟨v, (hφ v).symm⟩⟩
        invFun := fun ⟨_, ⟨v, _⟩⟩ ↦ v
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨a, ⟨v, hv⟩⟩ ↦ by
          have ha : φ v = a := hι_inj ((hφ v).trans hv)
          subst ha; rfl }
    have htot : Nat.card (Fin n → kE) = q ^ (2 * n) := by
      rw [Nat.card_fun, hcardE, Nat.card_fin, ← pow_mul]
    symm
    rw [← htot, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : kF))]
    have h0 : Fintype.card { v : Fin n → kE // hform σ v v = ι 0 } =
        Nat.card { v : Fin n → kE // hform σ v v = 0 } := by
      rw [← Nat.card_eq_fintype_card, map_zero]
    have hne : ∀ a ∈ Finset.univ.erase (0 : kF),
        Fintype.card { v : Fin n → kE // hform σ v v = ι a } =
          Nat.card { v : Fin n → kE // hform σ v v = 1 } := fun a ha ↦ by
      rw [← Nat.card_eq_fintype_card]; exact hfiber_eq n a (Finset.ne_of_mem_erase ha)
    rw [h0, Finset.sum_congr rfl hne, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hrec : ∀ n : ℕ,
      (Nat.card { v : Fin (n + 1) → kE // hform σ v v = 0 } : ℤ) =
        ((q : ℤ) + 1) * (q : ℤ) ^ (2 * n) -
          (q : ℤ) * (Nat.card { v : Fin n → kE // hform σ v v = 0 } : ℤ) := fun n ↦ by
    let e : { v : Fin (n + 1) → kE // hform σ v v = 0 } ≃
        Σ w : Fin n → kE, { x : kE // σ x * x = -hform σ w w } :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v ∘ Fin.succ, ⟨v 0, by
          have h1 : hform σ v v = σ (v 0) * v 0 + hform σ (v ∘ Fin.succ) (v ∘ Fin.succ) :=
            Fin.sum_univ_succ _
          rw [h1] at hv; exact eq_neg_of_add_eq_zero_left hv⟩⟩
        invFun := fun ⟨w, ⟨x, hx⟩⟩ ↦ ⟨Fin.cons x w, by
          have h1 : hform σ (Fin.cons x w) (Fin.cons x w) = σ x * x + hform σ w w := by
            simp only [hform, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          rw [h1, hx, neg_add_cancel]⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by
          funext i; cases i using Fin.cases <;> simp)
        right_inv := fun ⟨w, ⟨x, _⟩⟩ ↦ Sigma.ext (by funext i; simp)
          (by
            have h1 : (Fin.cons (α := fun _ ↦ kE) x w ∘ Fin.succ) = w := by funext i; simp
            exact (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [h1])).2 (by simp)) }
    have hcard_eq : Nat.card { v : Fin (n + 1) → kE // hform σ v v = 0 } =
        Nat.card { w : Fin n → kE // hform σ w w = 0 } +
          (q + 1) * (q ^ (2 * n) - Nat.card { w : Fin n → kE // hform σ w w = 0 }) := by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      let P : (Fin n → kE) → Prop := fun w ↦ hform σ w w = 0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      have h1 : ∑ w ∈ Finset.univ.filter P,
            Fintype.card { x : kE // σ x * x = -hform σ w w } =
          Nat.card { w : Fin n → kE // hform σ w w = 0 } := by
        have hterm : ∀ w ∈ Finset.univ.filter P,
            Fintype.card { x : kE // σ x * x = -hform σ w w } = 1 := fun w hw ↦ by
          have h0 : hform σ w w = 0 := (Finset.mem_filter.mp hw).2
          rw [h0, neg_zero]
          have : Unique { x : kE // σ x * x = 0 } :=
            ⟨⟨⟨0, by simp⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (by
              rcases mul_eq_zero.mp hx with h | h
              · have := congrArg σ h; rwa [hσ, map_zero] at this
              · exact h)⟩
          exact Fintype.card_unique
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
          ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have h2 : ∑ w ∈ Finset.univ.filter (fun w ↦ ¬P w),
            Fintype.card { x : kE // σ x * x = -hform σ w w } =
          (q + 1) * (q ^ (2 * n) - Nat.card { w : Fin n → kE // hform σ w w = 0 }) := by
        have hterm : ∀ w ∈ Finset.univ.filter (fun w ↦ ¬P w),
            Fintype.card { x : kE // σ x * x = -hform σ w w } = q + 1 := fun w hw ↦ by
          have hne : hform σ w w ≠ 0 := (Finset.mem_filter.mp hw).2
          rcases (hfix (hform σ w w)).1 (hform_symm σ hσ w w) with ⟨a, ha⟩
          have ha0 : -a ≠ 0 := fun h ↦ hne (by rw [← ha, neg_eq_zero.mp h, map_zero])
          rw [← Nat.card_eq_fintype_card, ← ha, ← map_neg]
          exact hnorm (-a) ha0
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 1
        have htot : Fintype.card (Fin n → kE) = q ^ (2 * n) := by
          rw [← Nat.card_eq_fintype_card, Nat.card_fun, hcardE, Nat.card_fin, ← pow_mul]
        rw [← Fintype.card_subtype, Fintype.card_subtype_compl, htot, ← Nat.card_eq_fintype_card]
      rw [h1, h2]
    have hle : Nat.card { w : Fin n → kE // hform σ w w = 0 } ≤ q ^ (2 * n) := by
      have := hsum_all n; omega
    have hcast : (Nat.card { v : Fin (n + 1) → kE // hform σ v v = 0 } : ℤ) =
        (Nat.card { w : Fin n → kE // hform σ w w = 0 } : ℤ) +
          ((q : ℤ) + 1) * ((q : ℤ) ^ (2 * n) -
            (Nat.card { w : Fin n → kE // hform σ w w = 0 } : ℤ)) := by
      have := congrArg (Nat.cast (R := ℤ)) hcard_eq; push_cast [hle] at this; exact this
    linarith
  have hN0 : ∀ n : ℕ, (Nat.card { v : Fin n → kE // hform σ v v = 0 } : ℤ) * (q : ℤ) =
      (q : ℤ) ^ (2 * n) + ((q : ℤ) - 1) * (-(q : ℤ)) ^ n := by
    intro n; induction n with
    | zero =>
      have : Unique { v : Fin 0 → kE // hform σ v v = 0 } :=
        ⟨⟨⟨Fin.elim0, by simp [hform]⟩⟩, fun ⟨_, _⟩ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)⟩
      simp
    | succ n ih =>
      have hr := congrArg (· * (q : ℤ)) (hrec n)
      have hpow : (q : ℤ) ^ (2 * (n + 1)) = (q : ℤ) ^ 2 * (q : ℤ) ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
      rw [hpow, pow_succ]
      linear_combination hr - (q : ℤ) * ih
  refine ⟨hN0 m, ?_⟩
  have hsum_z : (Nat.card { v : Fin m → kE // hform σ v v = 0 } : ℤ) +
      ((q : ℤ) - 1) * (Nat.card { v : Fin m → kE // hform σ v v = 1 } : ℤ) =
        (q : ℤ) ^ (2 * m) := by
    have := congrArg (Nat.cast (R := ℤ)) (hsum_all m)
    push_cast [show 1 ≤ q by omega] at this; exact this
  have hq1 : (q : ℤ) - 1 ≠ 0 := by omega
  apply mul_left_cancel₀ hq1
  linear_combination (q : ℤ) * hsum_z - hN0 m

omit [Finite kF] [Finite kE] in
private theorem hform_orthonormal (ι : kF →+* kE) (σ : kE →+* kE)
    (hσ : ∀ x, σ (σ x) = x) (hfix : ∀ x, σ x = x ↔ x ∈ Set.range ι)
    (hnorm : ∀ a : kF, a ≠ 0 → Nat.card { x : kE // σ x * x = ι a } = Nat.card kF + 1)
    (htrace : ∃ t : kE, t + σ t = 1) {k : ℕ} :
    ∀ (m : ℕ) (W : Submodule kE (Fin k → kE)),
      Module.finrank kE W = m →
      (∀ w ∈ W, (∀ u ∈ W, hform σ u w = 0) → w = 0) →
      ∃ e : (Fin m → kE) ≃ₗ[kE] W, ∀ x y, hform σ (e x).1 (e y).1 = hform σ x y := by
  intro m; induction m with
  | zero =>
    intro W hfin _
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hfin
    refine ⟨
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ Fin.elim0
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun _ ↦ funext fun x ↦ Fin.elim0 x
        right_inv := fun w ↦ Subtype.ext (by
          have hw : w.1 ∈ (⊥ : Submodule kE (Fin k → kE)) := hbot ▸ w.2
          exact hw.symm) },
      fun _ _ ↦ by simp [hform]⟩
  | succ m ih =>
    intro W hfin hnd
    have hne_bot : W ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hfin; omega
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hex_aniso : ∃ v ∈ W, hform σ v v ≠ 0 := by
      by_cases hww : hform σ w w ≠ 0
      · exact ⟨w, hwW, hww⟩
      · push Not at hww
        have hnot : ¬ ∀ u ∈ W, hform σ u w = 0 := fun hall ↦ hw0 (hnd w hwW hall)
        push Not at hnot; rcases hnot with ⟨u, huW, huw⟩
        by_cases huu : hform σ u u ≠ 0
        · exact ⟨u, huW, huu⟩
        · push Not at huu
          have hwu : hform σ w u ≠ 0 := fun h ↦ huw (by rw [← hform_symm σ hσ, h, map_zero])
          let u' := (hform σ w u)⁻¹ • u
          have hu'W : u' ∈ W := W.smul_mem _ huW
          have hwu' : hform σ w u' = 1 := by rw [hform_smul_right, inv_mul_cancel₀ hwu]
          have hu'w : hform σ u' w = 1 := by rw [← hform_symm σ hσ, hwu', map_one]
          have hu'u' : hform σ u' u' = 0 := by
            rw [hform_smul_left, hform_smul_right, huu, mul_zero, mul_zero]
          rcases htrace with ⟨t, ht⟩
          refine ⟨w + t • u', W.add_mem hwW (W.smul_mem t hu'W), ?_⟩
          rw [hform_add_left, hform_add_right, hform_add_right, hww, hform_smul_right, hwu',
            hform_smul_left, hu'w, hform_smul_left, hform_smul_right, hu'u', mul_zero, mul_zero,
            zero_add, mul_one, mul_one, add_zero, ht]
          exact one_ne_zero
    rcases hex_aniso with ⟨v, hvW, hvv⟩
    rcases (hfix (hform σ v v)).1 (hform_symm σ hσ v v) with ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h ↦ hvv (by rw [← ha, h, map_zero])
    have hpos : 0 < Nat.card { x : kE // σ x * x = ι a } := by rw [hnorm a ha0]; omega
    rcases (Nat.card_pos_iff.mp hpos).1 with ⟨α, hα⟩
    have hα0 : α ≠ 0 := fun h ↦ ha0 (by
      have := hα; rw [h, mul_zero] at this; exact (ι.injective) (by rw [← this, map_zero]))
    let e₀ : Fin k → kE := α⁻¹ • v
    have he₀W : e₀ ∈ W := W.smul_mem _ hvW
    have he₀_norm : hform σ e₀ e₀ = 1 := by
      have hσα0 : σ α ≠ 0 := fun h ↦ hα0 (by have := congrArg σ h; rwa [hσ, map_zero] at this)
      rw [hform_smul_left, hform_smul_right, ← ha, ← hα, map_inv₀]
      field_simp [hα0, hσα0]
    let W' : Submodule kE (Fin k → kE) :=
      { carrier := { x | x ∈ W ∧ hform σ e₀ x = 0 }
        add_mem' := fun hx hy ↦ ⟨W.add_mem hx.1 hy.1, by rw [hform_add_right, hx.2, hy.2, add_zero]⟩
        zero_mem' := ⟨W.zero_mem, hform_zero_right σ e₀⟩
        smul_mem' := fun c _ hx ↦ ⟨W.smul_mem c hx.1, by rw [hform_smul_right, hx.2, mul_zero]⟩ }
    let eSplit : W ≃ₗ[kE] kE × W' :=
      { toFun := fun y ↦ (hform σ e₀ y.1, ⟨y.1 - hform σ e₀ y.1 • e₀,
          ⟨W.sub_mem y.2 (W.smul_mem _ he₀W), by
            rw [hform_sub_right, hform_smul_right, he₀_norm, mul_one, sub_self]⟩⟩)
        invFun := fun ⟨c, x⟩ ↦ ⟨c • e₀ + x.1, W.add_mem (W.smul_mem c he₀W) x.2.1⟩
        map_add' := fun y₁ y₂ ↦ Prod.ext (hform_add_right σ e₀ y₁.1 y₂.1) (Subtype.ext (by
          change (y₁.1 + y₂.1) - hform σ e₀ (y₁.1 + y₂.1) • e₀ =
            (y₁.1 - hform σ e₀ y₁.1 • e₀) + (y₂.1 - hform σ e₀ y₂.1 • e₀)
          rw [hform_add_right, add_smul]; abel))
        map_smul' := fun c y ↦ Prod.ext (hform_smul_right σ c e₀ y.1) (Subtype.ext (by
          change c • y.1 - hform σ e₀ (c • y.1) • e₀ = c • (y.1 - hform σ e₀ y.1 • e₀)
          rw [hform_smul_right, mul_smul, smul_sub]))
        left_inv := fun y ↦ Subtype.ext (by simp)
        right_inv := fun ⟨c, x⟩ ↦ Prod.ext (by
          change hform σ e₀ (c • e₀ + x.1) = c
          rw [hform_add_right, hform_smul_right, he₀_norm, x.2.2, mul_one, add_zero])
          (Subtype.ext (by
            change c • e₀ + x.1 - hform σ e₀ (c • e₀ + x.1) • e₀ = x.1
            rw [hform_add_right, hform_smul_right, he₀_norm, x.2.2, mul_one, add_zero,
              add_sub_cancel_left])) }
    have hfin' : Module.finrank kE W' = m := by
      have h1 := eSplit.finrank_eq
      rw [hfin, Module.finrank_prod, Module.finrank_self] at h1; omega
    have hnd' : ∀ w ∈ W', (∀ u ∈ W', hform σ u w = 0) → w = 0 := fun w hw hall ↦ by
      apply hnd w hw.1; intro u huW
      have hu' : u - hform σ e₀ u • e₀ ∈ W' :=
        ⟨W.sub_mem huW (W.smul_mem _ he₀W), by
          rw [hform_sub_right, hform_smul_right, he₀_norm, mul_one, sub_self]⟩
      have h0 := hall _ hu'
      have hsub : hform σ (u - hform σ e₀ u • e₀) w =
          hform σ u w - σ (hform σ e₀ u) * hform σ e₀ w := by
        rw [sub_eq_add_neg, hform_add_left, ← neg_one_smul kE, hform_smul_left, hform_smul_left,
          map_neg, map_one]; ring
      rw [hsub, hw.2, mul_zero, sub_zero] at h0; exact h0
    rcases ih W' hfin' hnd' with ⟨e', he'⟩
    let eCons : (Fin (m + 1) → kE) ≃ₗ[kE] kE × (Fin m → kE) :=
      { toFun := fun v ↦ (v 0, v ∘ Fin.succ)
        invFun := fun ⟨c, v⟩ ↦ Fin.cons c v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by funext i; cases i using Fin.cases <;> simp
        right_inv := fun ⟨c, v⟩ ↦ Prod.ext rfl (by funext i; simp) }
    refine ⟨(eCons.trans ((LinearEquiv.refl kE kE).prodCongr e')).trans eSplit.symm, fun x y ↦ ?_⟩
    change hform σ (x 0 • e₀ + (e' (x ∘ Fin.succ)).1) (y 0 • e₀ + (e' (y ∘ Fin.succ)).1) =
      hform σ x y
    have hx_o : hform σ e₀ (e' (x ∘ Fin.succ)).1 = 0 := (e' (x ∘ Fin.succ)).2.2
    have hy_o : hform σ e₀ (e' (y ∘ Fin.succ)).1 = 0 := (e' (y ∘ Fin.succ)).2.2
    have hx_o' : hform σ (e' (x ∘ Fin.succ)).1 e₀ = 0 := by
      rw [← hform_symm σ hσ, hx_o, map_zero]
    rw [hform_add_left, hform_add_right, hform_add_right, hform_smul_left, hform_smul_right,
      he₀_norm, hform_smul_left, hy_o, hform_smul_right, hx_o', he', mul_one, mul_zero, mul_zero,
      add_zero, zero_add]
    exact (Fin.sum_univ_succ fun i ↦ σ (x i) * y i).symm

private theorem hform_card_iso_frames (ι : kF →+* kE) (σ : kE →+* kE)
    (hι_inj : Function.Injective ι) (hσ : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x = x ↔ x ∈ Set.range ι)
    (hnorm : ∀ a : kF, a ≠ 0 → Nat.card { x : kE // σ x * x = ι a } = Nat.card kF + 1)
    (htrace : ∃ t : kE, t + σ t = 1) (hcardE : Nat.card kE = Nat.card kF ^ 2) :
    ∀ (s k : ℕ),
      (Nat.card { f : Fin s → (Fin k → kE) //
        LinearIndependent kE f ∧ ∀ i j, hform σ (f i) (f j) = 0 } : ℂ) *
          (Nat.card kF : ℂ) ^ (s ^ 2) =
        (Nat.card kF : ℂ) ^ (2 * s * k) *
          ∏ j ∈ Finset.range (2 * s),
            (1 - (-(Nat.card kF : ℂ)) ^ j * ((-(Nat.card kF : ℂ))⁻¹) ^ k) := by
  classical
  let _ : Fintype kE := Fintype.ofFinite kE
  set q : ℕ := Nat.card kF
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmqC : (-(q : ℂ)) ≠ 0 := neg_ne_zero.mpr hqC
  intro s; induction s with
  | zero =>
    intro k
    have : Unique { f : Fin 0 → (Fin k → kE) //
        LinearIndependent kE f ∧ ∀ i j, hform σ (f i) (f j) = 0 } :=
      ⟨⟨⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ Fin.elim0 i⟩⟩,
       fun ⟨_, _⟩ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)⟩
    simp
  | succ s ih =>
    intro k
    cases k with
    | zero =>
      have hempty : IsEmpty { f : Fin (s + 1) → (Fin 0 → kE) //
          LinearIndependent kE f ∧ ∀ i j, hform σ (f i) (f j) = 0 } :=
        ⟨fun ⟨f, hf, _⟩ ↦ hf.ne_zero 0 (funext fun x ↦ Fin.elim0 x)⟩
      have h0 : 0 ∈ Finset.range (2 * (s + 1)) := Finset.mem_range.mpr (by omega)
      rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero, zero_mul,
        Finset.prod_eq_zero h0 (by simp), mul_zero]
    | succ k' =>
      cases k' with
      | zero =>
        have hempty : IsEmpty { f : Fin (s + 1) → (Fin 1 → kE) //
            LinearIndependent kE f ∧ ∀ i j, hform σ (f i) (f j) = 0 } :=
          ⟨fun ⟨f, hf, hiso⟩ ↦ by
            have h0 : σ (f 0 0) * f 0 0 = 0 := by simpa [hform] using hiso 0 0
            have hf0 : f 0 0 = 0 := by
              rcases mul_eq_zero.mp h0 with h | h
              · have := congrArg σ h; rwa [hσ, map_zero] at this
              · exact h
            exact hf.ne_zero 0 (funext fun i ↦ by fin_cases i; exact hf0)⟩
        have h1 : 1 ∈ Finset.range (2 * (s + 1)) := Finset.mem_range.mpr (by omega)
        rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero, zero_mul,
          Finset.prod_eq_zero h1 (by simp), mul_zero]
      | succ k'' =>
        let k := k'' + 2
        let Wiso := { w : Fin k → kE // w ≠ 0 ∧ hform σ w w = 0 }
        let T := { f : Fin (s + 1) → (Fin k → kE) //
          LinearIndependent kE f ∧ ∀ i j, hform σ (f i) (f j) = 0 }
        let Ts := { g : Fin s → (Fin k'' → kE) //
          LinearIndependent kE g ∧ ∀ i j, hform σ (g i) (g j) = 0 }
        let _ : Fintype Wiso := Fintype.ofFinite Wiso
        have hfib : ∀ w : Wiso,
            Nat.card { f : T // f.1 0 = w.1 } = q ^ (2 * s) * Nat.card Ts := fun w ↦ by
          have hex_i : ∃ i : Fin k, w.1 i ≠ 0 := by
            by_contra hall; push Not at hall; exact w.2.1 (funext hall)
          rcases hex_i with ⟨i₀, hi₀⟩
          have hσi₀ : σ (w.1 i₀) ≠ 0 := fun h ↦ hi₀ (by
            have := congrArg σ h; rwa [hσ, map_zero] at this)
          let x₀ : Fin k → kE := (σ (w.1 i₀))⁻¹ • Pi.single i₀ 1
          have hwx₀ : hform σ w.1 x₀ = 1 := by
            rw [hform_smul_right]
            have h1 : hform σ w.1 (Pi.single i₀ 1) = σ (w.1 i₀) := by
              simp only [hform]; rw [Finset.sum_eq_single i₀]
              · simp
              · intro j _ hj; simp [Pi.single_eq_of_ne hj]
              · intro hi'; exact absurd (Finset.mem_univ i₀) hi'
            rw [h1, inv_mul_cancel₀ hσi₀]
          have hx₀w : hform σ x₀ w.1 = 1 := by rw [← hform_symm σ hσ, hwx₀, map_one]
          let W₀ : Submodule kE (Fin k → kE) :=
            { carrier := { v | hform σ w.1 v = 0 }
              add_mem' := fun ha hb ↦ by
                change hform σ w.1 _ = 0; rw [hform_add_right, ha, hb, add_zero]
              zero_mem' := hform_zero_right σ w.1
              smul_mem' := fun c _ ha ↦ by
                change hform σ w.1 _ = 0; rw [hform_smul_right, ha, mul_zero] }
          let U_sub : Submodule kE (Fin k → kE) :=
            { carrier := { v | hform σ w.1 v = 0 ∧ hform σ x₀ v = 0 }
              add_mem' := fun ha hb ↦
                ⟨by rw [hform_add_right, ha.1, hb.1, add_zero],
                 by rw [hform_add_right, ha.2, hb.2, add_zero]⟩
              zero_mem' := ⟨hform_zero_right σ w.1, hform_zero_right σ x₀⟩
              smul_mem' := fun c _ ha ↦
                ⟨by rw [hform_smul_right, ha.1, mul_zero],
                 by rw [hform_smul_right, ha.2, mul_zero]⟩ }
          let eW₀ : (Fin k → kE) ≃ₗ[kE] kE × W₀ :=
            { toFun := fun v ↦ (hform σ w.1 v, ⟨v - hform σ w.1 v • x₀, by
                change hform σ w.1 (v - hform σ w.1 v • x₀) = 0
                rw [hform_sub_right, hform_smul_right, hwx₀, mul_one, sub_self]⟩)
              invFun := fun ⟨c, u⟩ ↦ c • x₀ + u.1
              map_add' := fun u v ↦ Prod.ext (hform_add_right σ w.1 u v) (Subtype.ext (by
                change (u + v) - hform σ w.1 (u + v) • x₀ =
                  (u - hform σ w.1 u • x₀) + (v - hform σ w.1 v • x₀)
                rw [hform_add_right, add_smul]; abel))
              map_smul' := fun c u ↦ Prod.ext (hform_smul_right σ c w.1 u) (Subtype.ext (by
                change c • u - hform σ w.1 (c • u) • x₀ = c • (u - hform σ w.1 u • x₀)
                rw [hform_smul_right, mul_smul, smul_sub]))
              left_inv := fun v ↦ by simp
              right_inv := fun ⟨c, u⟩ ↦ Prod.ext (by
                change hform σ w.1 (c • x₀ + u.1) = c
                rw [hform_add_right, hform_smul_right, hwx₀, u.2, mul_one, add_zero])
                (Subtype.ext (by
                  change c • x₀ + u.1 - hform σ w.1 (c • x₀ + u.1) • x₀ = u.1
                  rw [hform_add_right, hform_smul_right, hwx₀, u.2, mul_one, add_zero,
                    add_sub_cancel_left])) }
          let eU : W₀ ≃ₗ[kE] kE × U_sub :=
            { toFun := fun v ↦ (hform σ x₀ v.1, ⟨v.1 - hform σ x₀ v.1 • w.1,
                ⟨by rw [hform_sub_right, hform_smul_right, v.2, w.2.2, mul_zero, sub_zero],
                 by rw [hform_sub_right, hform_smul_right, hx₀w, mul_one, sub_self]⟩⟩)
              invFun := fun ⟨c, u⟩ ↦ ⟨c • w.1 + u.1, by
                change hform σ w.1 (c • w.1 + u.1) = 0
                rw [hform_add_right, hform_smul_right, w.2.2, u.2.1, mul_zero, add_zero]⟩
              map_add' := fun u v ↦ Prod.ext (hform_add_right σ x₀ u.1 v.1) (Subtype.ext (by
                change (u.1 + v.1) - hform σ x₀ (u.1 + v.1) • w.1 =
                  (u.1 - hform σ x₀ u.1 • w.1) + (v.1 - hform σ x₀ v.1 • w.1)
                rw [hform_add_right, add_smul]; abel))
              map_smul' := fun c u ↦ Prod.ext (hform_smul_right σ c x₀ u.1) (Subtype.ext (by
                change c • u.1 - hform σ x₀ (c • u.1) • w.1 = c • (u.1 - hform σ x₀ u.1 • w.1)
                rw [hform_smul_right, mul_smul, smul_sub]))
              left_inv := fun v ↦ Subtype.ext (by simp)
              right_inv := fun ⟨c, u⟩ ↦ Prod.ext (by
                change hform σ x₀ (c • w.1 + u.1) = c
                rw [hform_add_right, hform_smul_right, hx₀w, u.2.2, mul_one, add_zero])
                (Subtype.ext (by
                  change c • w.1 + u.1 - hform σ x₀ (c • w.1 + u.1) • w.1 = u.1
                  rw [hform_add_right, hform_smul_right, hx₀w, u.2.2, mul_one, add_zero,
                    add_sub_cancel_left])) }
          have hfinU : Module.finrank kE U_sub = k'' := by
            have h1 := eW₀.finrank_eq
            have h2 := eU.finrank_eq
            rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self] at h1
            rw [Module.finrank_prod, Module.finrank_self] at h2
            omega
          have hndU : ∀ u ∈ U_sub, (∀ y ∈ U_sub, hform σ y u = 0) → u = 0 := fun u hu hall ↦ by
            apply hform_eq_zero_of_forall σ; intro v
            have hv : v = (eW₀ v).1 • x₀ + (eW₀ v).2.1 := (eW₀.left_inv v).symm
            have hv' : (eW₀ v).2.1 = (eU (eW₀ v).2).1 • w.1 + (eU (eW₀ v).2).2.1 :=
              congrArg Subtype.val (eU.left_inv (eW₀ v).2).symm
            have hdecomp : v = (eW₀ v).1 • x₀ + ((eU (eW₀ v).2).1 • w.1 + (eU (eW₀ v).2).2.1) :=
              hv.trans (congrArg ((eW₀ v).1 • x₀ + ·) hv')
            rw [hdecomp, hform_add_left, hform_add_left,
              hform_smul_left σ (eW₀ v).1 x₀ u, hform_smul_left σ (eU (eW₀ v).2).1 w.1 u,
              hu.2, hu.1, hall _ (eU (eW₀ v).2).2.2, mul_zero, mul_zero, add_zero, add_zero]
          rcases hform_orthonormal ι σ hσ hfix hnorm htrace k'' U_sub hfinU hndU with ⟨eO, heO⟩
          let eFib : { f : T // f.1 0 = w.1 } ≃ (Fin s → kE) × Ts :=
            { toFun := fun ⟨⟨f, hf, hiso⟩, hf0⟩ ↦
                have hf0' : f 0 = w.1 := hf0
                have hmem : ∀ j : Fin s, f j.succ ∈ W₀ := fun j ↦ by
                  change hform σ w.1 (f j.succ) = 0; rw [← hf0']; exact hiso 0 j.succ
                let c : Fin s → kE := fun j ↦ (eU ⟨f j.succ, hmem j⟩).1
                let g : Fin s → (Fin k'' → kE) :=
                  fun j ↦ eO.symm (eU ⟨f j.succ, hmem j⟩).2
                have hf_eq : ∀ j : Fin s, f j.succ = c j • w.1 + (eO (g j)).1 := fun j ↦ by
                  change f j.succ =
                    (eU ⟨f j.succ, hmem j⟩).1 • w.1 + (eO (eO.symm (eU ⟨f j.succ, hmem j⟩).2)).1
                  rw [eO.apply_symm_apply]
                  exact (congrArg Subtype.val (eU.left_inv ⟨f j.succ, hmem j⟩)).symm
                (c, ⟨g, by
                  rw [Fintype.linearIndependent_iff]; intro a ha j
                  have hsum : ∑ i : Fin (s + 1),
                      Fin.cons (α := fun _ ↦ kE) (-∑ l : Fin s, a l * c l) a i • f i = 0 := by
                    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hf0']
                    have htail : ∑ l : Fin s, a l • f l.succ =
                        (∑ l : Fin s, a l * c l) • w.1 +
                          (eO (∑ l : Fin s, a l • g l)).1 := by
                      simp_rw [hf_eq, smul_add, Finset.sum_add_distrib, smul_smul,
                        Finset.sum_smul, map_sum, map_smul, Submodule.coe_sum,
                        SetLike.val_smul]
                    rw [htail, ha, map_zero]; simp
                  exact by
                    simpa using Fintype.linearIndependent_iff.mp hf _ hsum j.succ,
                  fun i j ↦ by
                    have h1 := hiso i.succ j.succ
                    rw [hf_eq i, hf_eq j, hform_add_left, hform_add_right, hform_add_right,
                      hform_smul_left, hform_smul_right, hform_smul_left, hform_smul_right,
                      w.2.2, (eO (g j)).2.1,
                      show hform σ (eO (g i)).1 w.1 = 0 by
                        rw [← hform_symm σ hσ, (eO (g i)).2.1, map_zero],
                      heO] at h1
                    simpa only [mul_zero, add_zero, zero_add] using h1⟩)
              invFun := fun ⟨c, ⟨g, hg, hgi⟩⟩ ↦
                let f : Fin (s + 1) → (Fin k → kE) :=
                  Fin.cons w.1 (fun j ↦ c j • w.1 + (eO (g j)).1)
                ⟨⟨f, by
                  rw [Fintype.linearIndependent_iff]; intro a hsum i
                  rw [Fin.sum_univ_succ] at hsum
                  simp only [f, Fin.cons_zero, Fin.cons_succ] at hsum
                  have hpart : (a 0 + ∑ j : Fin s, a j.succ * c j) • w.1 +
                      (eO (∑ j : Fin s, a j.succ • g j)).1 = 0 := by
                    have htail : ∑ j : Fin s, a j.succ • (c j • w.1 + (eO (g j)).1) =
                        (∑ j : Fin s, a j.succ * c j) • w.1 +
                          (eO (∑ j : Fin s, a j.succ • g j)).1 := by
                      simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul,
                        map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul]
                    rw [htail] at hsum; rw [add_smul, add_assoc]; exact hsum
                  have hcoeff0 : a 0 + ∑ j : Fin s, a j.succ * c j = 0 := by
                    have := congrArg (hform σ x₀) hpart
                    rw [hform_zero_right, hform_add_right, hform_smul_right, hx₀w, mul_one,
                      (eO _).2.2, add_zero] at this
                    exact this
                  rw [hcoeff0, zero_smul, zero_add] at hpart
                  have hsumg : ∑ j : Fin s, a j.succ • g j = 0 :=
                    eO.injective (by rw [map_zero]; exact Subtype.ext hpart)
                  have hsucc : ∀ j : Fin s, a j.succ = 0 :=
                    Fintype.linearIndependent_iff.mp hg _ hsumg
                  cases i using Fin.cases with
                  | zero => simpa [hsucc] using hcoeff0
                  | succ j => exact hsucc j,
                  fun i j ↦ by
                    cases i using Fin.cases with
                    | zero =>
                      cases j using Fin.cases with
                      | zero => exact w.2.2
                      | succ j =>
                        simp only [f, Fin.cons_zero, Fin.cons_succ, hform_add_right,
                          hform_smul_right, w.2.2, (eO (g j)).2.1, mul_zero, add_zero]
                    | succ i =>
                      cases j using Fin.cases with
                      | zero =>
                        simp only [f, Fin.cons_zero, Fin.cons_succ, hform_add_left,
                          hform_smul_left, w.2.2, mul_zero, zero_add]
                        rw [← hform_symm σ hσ, (eO (g i)).2.1, map_zero]
                      | succ j =>
                        simp only [f, Fin.cons_succ, hform_add_left, hform_add_right,
                          hform_smul_left, hform_smul_right, w.2.2, (eO (g j)).2.1, heO, hgi,
                          mul_zero, add_zero, zero_add]
                        rw [← hform_symm σ hσ, (eO (g i)).2.1, map_zero, mul_zero]⟩, rfl⟩
              left_inv := fun ⟨⟨f, _, hiso⟩, hf0⟩ ↦ Subtype.ext (Subtype.ext (by
                have hf0' : f 0 = w.1 := hf0
                funext i; cases i using Fin.cases with
                | zero => exact hf0'.symm
                | succ j =>
                  have hmem : f j.succ ∈ W₀ := by
                    change hform σ w.1 (f j.succ) = 0; rw [← hf0']; exact hiso 0 j.succ
                  change (eU ⟨f j.succ, hmem⟩).1 • w.1 +
                    (eO (eO.symm (eU ⟨f j.succ, hmem⟩).2)).1 = f j.succ
                  rw [eO.apply_symm_apply]
                  exact congrArg Subtype.val (eU.left_inv ⟨f j.succ, hmem⟩)))
              right_inv := fun ⟨c, ⟨g, _, _⟩⟩ ↦ Prod.ext
                (funext fun j ↦ by
                  change hform σ x₀ (c j • w.1 + (eO (g j)).1) = c j
                  rw [hform_add_right, hform_smul_right, hx₀w, (eO (g j)).2.2, mul_one, add_zero])
                (Subtype.ext (funext fun j ↦ eO.injective (Subtype.ext (by
                  change (eO (eO.symm _)).1 = (eO (g j)).1
                  rw [eO.apply_symm_apply]
                  change c j • w.1 + (eO (g j)).1 -
                    hform σ x₀ (c j • w.1 + (eO (g j)).1) • w.1 = (eO (g j)).1
                  rw [hform_add_right, hform_smul_right, hx₀w, (eO (g j)).2.2, mul_one, add_zero,
                    add_sub_cancel_left])))) }
          rw [Nat.card_congr eFib, Nat.card_prod, Nat.card_fun, hcardE, Nat.card_fin, ← pow_mul]
        let eSig : T ≃ Σ w : Wiso, { f : T // f.1 0 = w.1 } :=
          { toFun := fun f ↦ ⟨⟨f.1 0, f.2.1.ne_zero 0, f.2.2 0 0⟩, ⟨f, rfl⟩⟩
            invFun := fun ⟨_, ⟨f, _⟩⟩ ↦ f
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨w, ⟨f, hf⟩⟩ ↦ by
              have hw : (⟨f.1 0, f.2.1.ne_zero 0, f.2.2 0 0⟩ : Wiso) = w := Subtype.ext hf
              cases hw; rfl }
        have hcount : Nat.card T = Nat.card Wiso * (q ^ (2 * s) * Nat.card Ts) := by
          rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
          have hterm : ∀ w : Wiso,
              Fintype.card { f : T // f.1 0 = w.1 } = q ^ (2 * s) * Nat.card Ts := fun w ↦ by
            rw [← Nat.card_eq_fintype_card]; exact hfib w
          simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Nat.card_eq_fintype_card]
        have hWiso : (Nat.card Wiso : ℂ) = (q : ℂ) ^ (2 * k - 1) *
            (1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) *
            (1 - (-(q : ℂ)) ^ 1 * ((-(q : ℂ))⁻¹) ^ k) := by
          have hN0 := (hform_N0_N1 ι σ hι_inj hσ hfix hnorm hcardE k).1
          have hcardW : Nat.card Wiso + 1 = Nat.card { v : Fin k → kE // hform σ v v = 0 } := by
            let P : { v : Fin k → kE // hform σ v v = 0 } → Prop := fun v ↦ v.1 ≠ 0
            have htot := Fintype.card_subtype_compl P
            have h1 : Fintype.card { v : { v : Fin k → kE // hform σ v v = 0 } // P v } =
                Nat.card Wiso := by
              rw [← Nat.card_eq_fintype_card]
              exact Nat.card_congr
                { toFun := fun ⟨⟨v, hv⟩, hv0⟩ ↦ ⟨v, hv0, hv⟩
                  invFun := fun ⟨v, hv0, hv⟩ ↦ ⟨⟨v, hv⟩, hv0⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                  right_inv := fun ⟨_, _, _⟩ ↦ rfl }
            have h2 : Fintype.card { v : { v : Fin k → kE // hform σ v v = 0 } // ¬P v } = 1 := by
              have : Unique { v : { v : Fin k → kE // hform σ v v = 0 } // ¬P v } :=
                ⟨⟨⟨⟨0, hform_zero_right σ 0⟩, by simp [P]⟩⟩,
                 fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Subtype.ext (by simpa [P] using h))⟩
              exact Fintype.card_unique
            rw [h1, h2, ← Nat.card_eq_fintype_card] at htot; omega
          have hN0C : ((Nat.card Wiso : ℂ) + 1) * (q : ℂ) =
              (q : ℂ) ^ (2 * k) + ((q : ℂ) - 1) * (-(q : ℂ)) ^ k := by
            have hcast : (Nat.card { v : Fin k → kE // hform σ v v = 0 } : ℂ) =
                (Nat.card Wiso : ℂ) + 1 := by exact_mod_cast hcardW.symm
            have := congrArg (Int.cast (R := ℂ)) hN0
            push_cast at this; rw [hcast] at this; exact this
          apply mul_right_cancel₀ hqC
          have hk1 : 2 * k = (2 * k - 1) + 1 := by omega
          have hqk : (q : ℂ) ^ (2 * k) = (q : ℂ) ^ (2 * k - 1) * (q : ℂ) := by
            rw [← pow_succ, ← hk1]
          have hinv_k : (-(q : ℂ)) ^ k * ((-(q : ℂ))⁻¹) ^ k = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hmqC, one_pow]
          have hq2k : (q : ℂ) ^ (2 * k) = (-(q : ℂ)) ^ k * (-(q : ℂ)) ^ k := by
            rw [← pow_add, ← two_mul, pow_mul, pow_mul, neg_sq]
          have hprod_id : (q : ℂ) ^ (2 * k) * (1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) *
              (1 - (-(q : ℂ)) ^ 1 * ((-(q : ℂ))⁻¹) ^ k) =
              (q : ℂ) ^ (2 * k) + ((q : ℂ) - 1) * (-(q : ℂ)) ^ k - (q : ℂ) := by
            have hstep1 : (q : ℂ) ^ (2 * k) * (1 - ((-(q : ℂ))⁻¹) ^ k) =
                (q : ℂ) ^ (2 * k) - (-(q : ℂ)) ^ k := by
              rw [mul_sub, mul_one, hq2k, mul_assoc, hinv_k, mul_one]
            rw [pow_zero, one_mul, pow_one, hstep1, mul_sub, mul_one, sub_mul, hq2k]
            calc (-(q : ℂ)) ^ k * (-(q : ℂ)) ^ k - (-(q : ℂ)) ^ k -
                  ((-(q : ℂ)) ^ k * (-(q : ℂ)) ^ k * (-(q : ℂ) * ((-(q : ℂ))⁻¹) ^ k) -
                    (-(q : ℂ)) ^ k * (-(q : ℂ) * ((-(q : ℂ))⁻¹) ^ k))
                = (-(q : ℂ)) ^ k * (-(q : ℂ)) ^ k - (-(q : ℂ)) ^ k -
                  ((-(q : ℂ)) ^ k * (-(q : ℂ)) * ((-(q : ℂ)) ^ k * ((-(q : ℂ))⁻¹) ^ k) -
                    (-(q : ℂ)) * ((-(q : ℂ)) ^ k * ((-(q : ℂ))⁻¹) ^ k)) := by ring
              _ = (-(q : ℂ)) ^ k * (-(q : ℂ)) ^ k + ((q : ℂ) - 1) * (-(q : ℂ)) ^ k - (q : ℂ) := by
                  rw [hinv_k]; ring
          calc (Nat.card Wiso : ℂ) * (q : ℂ)
              = (q : ℂ) ^ (2 * k) + ((q : ℂ) - 1) * (-(q : ℂ)) ^ k - (q : ℂ) := by
                linear_combination hN0C
            _ = (q : ℂ) ^ (2 * k) * (1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) *
                  (1 - (-(q : ℂ)) ^ 1 * ((-(q : ℂ))⁻¹) ^ k) := hprod_id.symm
            _ = _ := by rw [hqk]; ring
        have hih := ih k''
        have hshift : ∏ j ∈ Finset.range (2 * (s + 1)),
              (1 - (-(q : ℂ)) ^ j * ((-(q : ℂ))⁻¹) ^ k) =
            (1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) *
            (1 - (-(q : ℂ)) ^ 1 * ((-(q : ℂ))⁻¹) ^ k) *
            ∏ j ∈ Finset.range (2 * s),
              (1 - (-(q : ℂ)) ^ j * ((-(q : ℂ))⁻¹) ^ k'') := by
          rw [show 2 * (s + 1) = 2 * s + 2 by omega, Finset.prod_range_succ',
            Finset.prod_range_succ']
          have hterm : ∀ j : ℕ, (-(q : ℂ)) ^ (j + 2) * ((-(q : ℂ))⁻¹) ^ k =
              (-(q : ℂ)) ^ j * ((-(q : ℂ))⁻¹) ^ k'' := fun j ↦ by
            have hkdef : k = k'' + 2 := rfl
            rw [hkdef, pow_add, pow_add, mul_assoc, mul_left_comm ((-(q : ℂ)) ^ 2), ← mul_pow,
              mul_inv_cancel₀ hmqC, one_pow, mul_one]
          simp only [Nat.add_assoc, hterm]; ring
        have hqpow : (q : ℂ) ^ ((s + 1) ^ 2) = (q : ℂ) ^ (s ^ 2) * (q : ℂ) ^ (2 * s + 1) := by
          rw [← pow_add]; congr 1; ring
        have hqpow2 : (q : ℂ) ^ (2 * k - 1) * (q : ℂ) ^ (2 * s) * (q : ℂ) ^ (2 * s * k'') *
            (q : ℂ) ^ (2 * s + 1) = (q : ℂ) ^ (2 * (s + 1) * k) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1
          have hkdef : k = k'' + 2 := rfl
          rw [hkdef, show 2 * (k'' + 2) - 1 = 2 * k'' + 3 by omega]; ring
        rw [hcount]; push_cast
        rw [hWiso, hqpow, hshift]
        calc (q : ℂ) ^ (2 * k - 1) * (1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) *
              (1 - (-(q : ℂ)) ^ 1 * ((-(q : ℂ))⁻¹) ^ k) *
              ((q : ℂ) ^ (2 * s) * (Nat.card Ts : ℂ)) *
              ((q : ℂ) ^ (s ^ 2) * (q : ℂ) ^ (2 * s + 1))
            = ((q : ℂ) ^ (2 * k - 1) * (q : ℂ) ^ (2 * s) * (q : ℂ) ^ (2 * s + 1)) *
              ((Nat.card Ts : ℂ) * (q : ℂ) ^ (s ^ 2)) *
              ((1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) *
                (1 - (-(q : ℂ)) ^ 1 * ((-(q : ℂ))⁻¹) ^ k)) := by ring
          _ = ((q : ℂ) ^ (2 * k - 1) * (q : ℂ) ^ (2 * s) * (q : ℂ) ^ (2 * s * k'') *
                (q : ℂ) ^ (2 * s + 1)) *
              ((1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) *
                (1 - (-(q : ℂ)) ^ 1 * ((-(q : ℂ))⁻¹) ^ k) *
                ∏ j ∈ Finset.range (2 * s), (1 - (-(q : ℂ)) ^ j * ((-(q : ℂ))⁻¹) ^ k'')) := by
              rw [hih]; ring
          _ = _ := by rw [hqpow2]

private theorem hform_card_diag_frames (ι : kF →+* kE) (σ : kE →+* kE)
    (hι_inj : Function.Injective ι) (hσ : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x = x ↔ x ∈ Set.range ι)
    (hnorm : ∀ a : kF, a ≠ 0 → Nat.card { x : kE // σ x * x = ι a } = Nat.card kF + 1)
    (htrace : ∃ t : kE, t + σ t = 1) (hcardE : Nat.card kE = Nat.card kF ^ 2) :
    ∀ (r s k : ℕ),
      (Nat.card { f : Fin (r + s) → (Fin k → kE) //
        LinearIndependent kE f ∧
          ∀ i j, hform σ (f i) (f j) = if i = j ∧ (i : ℕ) < r then 1 else 0 } : ℂ) *
          (Nat.card kF : ℂ) ^ ((r + s) ^ 2) =
        (Nat.card kF : ℂ) ^ (2 * (r + s) * k) *
          ∏ j ∈ Finset.range (r + 2 * s),
            (1 - (-(Nat.card kF : ℂ)) ^ j * ((-(Nat.card kF : ℂ))⁻¹) ^ k) := by
  classical
  let _ : Fintype kE := Fintype.ofFinite kE
  set q : ℕ := Nat.card kF
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmqC : (-(q : ℂ)) ≠ 0 := neg_ne_zero.mpr hqC
  intro r; induction r with
  | zero =>
    intro s k
    have hEq : { f : Fin (0 + s) → (Fin k → kE) //
        LinearIndependent kE f ∧
          ∀ i j, hform σ (f i) (f j) = if i = j ∧ (i : ℕ) < 0 then 1 else 0 } ≃
        { f : Fin s → (Fin k → kE) //
          LinearIndependent kE f ∧ ∀ i j, hform σ (f i) (f j) = 0 } :=
      { toFun := fun ⟨f, hf, h⟩ ↦ ⟨fun i ↦ f (Fin.cast (Nat.zero_add s).symm i),
          hf.comp _ (Fin.cast_injective _), fun i j ↦ by simpa using h _ _⟩
        invFun := fun ⟨f, hf, h⟩ ↦ ⟨fun i ↦ f (Fin.cast (Nat.zero_add s) i),
          hf.comp _ (Fin.cast_injective _), fun i j ↦ by simpa using h _ _⟩
        left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
        right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl) }
    rw [Nat.card_congr hEq, Nat.zero_add, Nat.zero_add]
    exact hform_card_iso_frames ι σ hι_inj hσ hfix hnorm htrace hcardE s k
  | succ r ih =>
    intro s k
    cases k with
    | zero =>
      have hempty : IsEmpty { f : Fin (r + 1 + s) → (Fin 0 → kE) //
          LinearIndependent kE f ∧
            ∀ i j, hform σ (f i) (f j) = if i = j ∧ (i : ℕ) < r + 1 then 1 else 0 } :=
        ⟨fun ⟨f, _, h⟩ ↦ by
          have h0 := h ⟨0, by omega⟩ ⟨0, by omega⟩
          simp [hform] at h0⟩
      have h0 : 0 ∈ Finset.range (r + 1 + 2 * s) := Finset.mem_range.mpr (by omega)
      rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero, zero_mul,
        Finset.prod_eq_zero h0 (by simp), mul_zero]
    | succ k' =>
      let k := k' + 1
      let Sph := { v : Fin k → kE // hform σ v v = 1 }
      let T := { f : Fin (r + 1 + s) → (Fin k → kE) //
        LinearIndependent kE f ∧
          ∀ i j, hform σ (f i) (f j) = if i = j ∧ (i : ℕ) < r + 1 then 1 else 0 }
      let T' := { g : Fin (r + s) → (Fin k' → kE) //
        LinearIndependent kE g ∧
          ∀ i j, hform σ (g i) (g j) = if i = j ∧ (i : ℕ) < r then 1 else 0 }
      let _ : Fintype Sph := Fintype.ofFinite Sph
      let eIdx : Fin (r + 1 + s) ≃ Fin ((r + s) + 1) := finCongr (by omega)
      have hfib : ∀ v : Sph, Nat.card { f : T // f.1 ⟨0, by omega⟩ = v.1 } = Nat.card T' :=
        fun v ↦ by
        let W : Submodule kE (Fin k → kE) :=
          { carrier := { x | hform σ v.1 x = 0 }
            add_mem' := fun ha hb ↦ by
              change hform σ v.1 _ = 0; rw [hform_add_right, ha, hb, add_zero]
            zero_mem' := hform_zero_right σ v.1
            smul_mem' := fun c _ ha ↦ by
              change hform σ v.1 _ = 0; rw [hform_smul_right, ha, mul_zero] }
        let eW : (Fin k → kE) ≃ₗ[kE] kE × W :=
          { toFun := fun x ↦ (hform σ v.1 x, ⟨x - hform σ v.1 x • v.1, by
              change hform σ v.1 (x - hform σ v.1 x • v.1) = 0
              rw [hform_sub_right, hform_smul_right, v.2, mul_one, sub_self]⟩)
            invFun := fun ⟨c, u⟩ ↦ c • v.1 + u.1
            map_add' := fun a b ↦ Prod.ext (hform_add_right σ v.1 a b) (Subtype.ext (by
              change (a + b) - hform σ v.1 (a + b) • v.1 =
                (a - hform σ v.1 a • v.1) + (b - hform σ v.1 b • v.1)
              rw [hform_add_right, add_smul]; abel))
            map_smul' := fun c a ↦ Prod.ext (hform_smul_right σ c v.1 a) (Subtype.ext (by
              change c • a - hform σ v.1 (c • a) • v.1 = c • (a - hform σ v.1 a • v.1)
              rw [hform_smul_right, mul_smul, smul_sub]))
            left_inv := fun _ ↦ by simp
            right_inv := fun ⟨c, u⟩ ↦ Prod.ext (by
              change hform σ v.1 (c • v.1 + u.1) = c
              rw [hform_add_right, hform_smul_right, v.2, u.2, mul_one, add_zero])
              (Subtype.ext (by
                change c • v.1 + u.1 - hform σ v.1 (c • v.1 + u.1) • v.1 = u.1
                rw [hform_add_right, hform_smul_right, v.2, u.2, mul_one, add_zero,
                  add_sub_cancel_left])) }
        have hfinW : Module.finrank kE W = k' := by
          have h1 := eW.finrank_eq
          rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self] at h1; omega
        have hndW : ∀ u ∈ W, (∀ y ∈ W, hform σ y u = 0) → u = 0 := fun u hu hall ↦ by
          apply hform_eq_zero_of_forall σ; intro y
          have hy : y = (eW y).1 • v.1 + (eW y).2.1 := (eW.left_inv y).symm
          rw [hy, hform_add_left, hform_smul_left, hu, hall _ (eW y).2.2, mul_zero, add_zero]
        rcases hform_orthonormal ι σ hσ hfix hnorm htrace k' W hfinW hndW with ⟨eO, heO⟩
        let eFib : { f : T // f.1 ⟨0, by omega⟩ = v.1 } ≃ T' :=
          { toFun := fun ⟨⟨f, hf, hgram⟩, hf0⟩ ↦
              have hf0' : f ⟨0, by omega⟩ = v.1 := hf0
              have hmem : ∀ j : Fin (r + s), f (eIdx.symm j.succ) ∈ W := fun j ↦ by
                have h0 := hgram ⟨0, by omega⟩ (eIdx.symm j.succ)
                have hne : (⟨0, by omega⟩ : Fin (r + 1 + s)) ≠ eIdx.symm j.succ := fun h ↦ by
                  have := congrArg Fin.val h; simp [eIdx] at this
                rw [hf0', ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 hne)] at h0; exact h0
              ⟨fun j ↦ eO.symm ⟨f (eIdx.symm j.succ), hmem j⟩,
               by
                 rw [Fintype.linearIndependent_iff]; intro a ha j
                 have hsum : ∑ i : Fin (r + 1 + s),
                     (Fin.cons (α := fun _ ↦ kE) 0 a (eIdx i)) • f i = 0 := by
                   rw [← Equiv.sum_comp eIdx.symm, Fin.sum_univ_succ]
                   simp only [Equiv.apply_symm_apply, Fin.cons_zero, Fin.cons_succ, zero_smul,
                     zero_add]
                   have : ∑ l : Fin (r + s), a l • f (eIdx.symm l.succ) =
                       (eO (∑ l : Fin (r + s), a l •
                         eO.symm ⟨f (eIdx.symm l.succ), hmem l⟩)).1 := by
                     simp only [map_sum, map_smul, eO.apply_symm_apply,
                       Submodule.coe_sum, SetLike.val_smul]
                   rw [this, ha, map_zero]; rfl
                 simpa [eIdx] using Fintype.linearIndependent_iff.mp hf _ hsum (eIdx.symm j.succ),
               fun i j ↦ by
                 have h1 := hgram (eIdx.symm i.succ) (eIdx.symm j.succ)
                 dsimp only
                 have heq := heO (eO.symm ⟨f (eIdx.symm i.succ), hmem i⟩)
                   (eO.symm ⟨f (eIdx.symm j.succ), hmem j⟩)
                 simp only [eO.apply_symm_apply] at heq
                 rw [← heq, h1]
                 have hval : ∀ l : Fin (r + s), (eIdx.symm l.succ : ℕ) = l.1 + 1 :=
                   fun _ ↦ rfl
                 simp only [hval, Nat.add_lt_add_iff_right, Equiv.apply_eq_iff_eq, Fin.succ_inj]⟩
            invFun := fun ⟨g, hg, hgram⟩ ↦
              let f : Fin (r + 1 + s) → (Fin k → kE) :=
                fun i ↦ Fin.cons (α := fun _ ↦ Fin k → kE) v.1 (fun j ↦ (eO (g j)).1) (eIdx i)
              ⟨⟨f, by
                rw [Fintype.linearIndependent_iff]; intro a hsum i
                rw [← Equiv.sum_comp eIdx.symm, Fin.sum_univ_succ] at hsum
                simp only [f, Equiv.apply_symm_apply, Fin.cons_zero, Fin.cons_succ] at hsum
                have ha0 : a (eIdx.symm 0) = 0 := by
                  have h1 := congrArg (hform σ v.1) hsum
                  rw [hform_zero_right, hform_add_right, hform_smul_right, v.2, mul_one] at h1
                  have h2 : hform σ v.1 (∑ l : Fin (r + s), a (eIdx.symm l.succ) • (eO (g l)).1) =
                      0 := by
                    have hmem : (∑ l : Fin (r + s), a (eIdx.symm l.succ) • (eO (g l)).1) ∈ W :=
                      W.sum_mem fun l _ ↦ W.smul_mem _ (eO (g l)).2
                    exact hmem
                  rwa [h2, add_zero] at h1
                rw [ha0, zero_smul, zero_add] at hsum
                have hsumg : ∑ l : Fin (r + s), a (eIdx.symm l.succ) • g l = 0 :=
                  eO.injective (Subtype.ext (by
                    simpa [map_sum, map_smul] using hsum))
                have hsucc : ∀ l : Fin (r + s), a (eIdx.symm l.succ) = 0 :=
                  Fintype.linearIndependent_iff.mp hg _ hsumg
                have hi := eIdx.symm_apply_apply i
                rw [← hi]
                cases h : eIdx i using Fin.cases with
                | zero => exact ha0
                | succ j => exact hsucc j,
                fun i j ↦ by
                  have hval : ∀ l : Fin (r + 1 + s), (eIdx l : ℕ) = (l : ℕ) := fun _ ↦ rfl
                  cases hi : eIdx i using Fin.cases with
                  | zero =>
                    cases hj : eIdx j using Fin.cases with
                    | zero =>
                      have hij : i = j := eIdx.injective (hi.trans hj.symm)
                      have hilt : (i : ℕ) < r + 1 := by rw [← hval, hi]; simp
                      subst hij; simp [f, hi, v.2, hilt]
                    | succ j' =>
                      have hij : i ≠ j := fun h ↦ by rw [h, hj] at hi; exact Fin.succ_ne_zero j' hi
                      simp only [f, hi, hj, Fin.cons_zero, Fin.cons_succ, hij, false_and,
                        ↓reduceIte]
                      exact (eO (g j')).2
                  | succ i' =>
                    cases hj : eIdx j using Fin.cases with
                    | zero =>
                      have hij : i ≠ j := fun h ↦ by
                        rw [h, hj] at hi; exact Fin.succ_ne_zero i' hi.symm
                      simp only [f, hi, hj, Fin.cons_zero, Fin.cons_succ, hij, false_and,
                        ↓reduceIte]
                      rw [← hform_symm σ hσ, (eO (g i')).2, map_zero]
                    | succ j' =>
                      simp only [f, hi, hj, Fin.cons_succ, heO, hgram]
                      have hij : i = j ↔ i' = j' := by
                        constructor
                        · intro h; rw [h, hj] at hi; exact (Fin.succ_injective _ hi).symm
                        · intro h; apply eIdx.injective; rw [hi, hj, h]
                      have hilt : (i : ℕ) < r + 1 ↔ (i' : ℕ) < r := by
                        rw [← hval, hi, Fin.val_succ]; omega
                      simp only [hij, hilt]⟩, by simp [f, eIdx]⟩
            left_inv := fun ⟨⟨f, _, _⟩, hf0⟩ ↦ Subtype.ext (Subtype.ext (by
              have hf0' : f ⟨0, by omega⟩ = v.1 := hf0
              funext i; dsimp only
              cases hi : eIdx i using Fin.cases with
              | zero =>
                have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by
                  have := congrArg Fin.val hi; simpa [eIdx] using this)
                rw [Fin.cons_zero, hi0, hf0']
              | succ j =>
                simp only [Fin.cons_succ, eO.apply_symm_apply]
                have h1 : eIdx.symm j.succ = i := by rw [← hi, eIdx.symm_apply_apply]
                rw [h1]))
            right_inv := fun ⟨g, _, _⟩ ↦ Subtype.ext (funext fun j ↦ by
              dsimp only; simp [Equiv.apply_symm_apply]) }
        exact Nat.card_congr eFib
      let eSig : T ≃ Σ v : Sph, { f : T // f.1 ⟨0, by omega⟩ = v.1 } :=
        { toFun := fun f ↦ ⟨⟨f.1 ⟨0, by omega⟩, by simpa using f.2.2 ⟨0, by omega⟩ ⟨0, by omega⟩⟩,
            ⟨f, rfl⟩⟩
          invFun := fun ⟨_, ⟨f, _⟩⟩ ↦ f
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨v, ⟨f, hf⟩⟩ ↦ by
            have hv : (⟨f.1 ⟨0, by omega⟩, by simpa using f.2.2 ⟨0, by omega⟩ ⟨0,
              by omega⟩⟩ : Sph) =
                v := Subtype.ext hf
            cases hv; rfl }
      have hcount : Nat.card T = Nat.card Sph * Nat.card T' := by
        rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hterm : ∀ v : Sph, Fintype.card { f : T // f.1 ⟨0, by omega⟩ = v.1 } = Nat.card T' :=
          fun v ↦ by rw [← Nat.card_eq_fintype_card]; exact hfib v
        simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Nat.card_eq_fintype_card]
      have hSph : (Nat.card Sph : ℂ) = (q : ℂ) ^ (2 * k - 1) *
          (1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) := by
        have hN1 := (hform_N0_N1 ι σ hι_inj hσ hfix hnorm hcardE k).2
        have hN1C : (Nat.card Sph : ℂ) * (q : ℂ) = (q : ℂ) ^ (2 * k) - (-(q : ℂ)) ^ k := by
          have := congrArg (Int.cast (R := ℂ)) hN1; push_cast at this; exact this
        apply mul_right_cancel₀ hqC
        have hk1 : 2 * k = (2 * k - 1) + 1 := by omega
        have hqk : (q : ℂ) ^ (2 * k) = (q : ℂ) ^ (2 * k - 1) * (q : ℂ) := by
          rw [← pow_succ, ← hk1]
        have hq2k : (q : ℂ) ^ (2 * k) = (-(q : ℂ)) ^ k * (-(q : ℂ)) ^ k := by
          rw [← pow_add, ← two_mul, pow_mul, pow_mul, neg_sq]
        have hinv_k : (-(q : ℂ)) ^ k * ((-(q : ℂ))⁻¹) ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hmqC, one_pow]
        calc (Nat.card Sph : ℂ) * (q : ℂ)
            = (q : ℂ) ^ (2 * k) - (-(q : ℂ)) ^ k := hN1C
          _ = (q : ℂ) ^ (2 * k) * (1 - ((-(q : ℂ))⁻¹) ^ k) := by
              rw [mul_sub, mul_one, hq2k, mul_assoc, hinv_k, mul_one]
          _ = _ := by rw [pow_zero, one_mul, hqk]; ring
      have hih := ih s k'
      have hshift : ∏ j ∈ Finset.range (r + 1 + 2 * s),
            (1 - (-(q : ℂ)) ^ j * ((-(q : ℂ))⁻¹) ^ k) =
          (1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) *
          ∏ j ∈ Finset.range (r + 2 * s),
            (1 - (-(q : ℂ)) ^ j * ((-(q : ℂ))⁻¹) ^ k') := by
        rw [show r + 1 + 2 * s = (r + 2 * s) + 1 by omega, Finset.prod_range_succ']
        have hterm : ∀ j : ℕ, (-(q : ℂ)) ^ (j + 1) * ((-(q : ℂ))⁻¹) ^ k =
            (-(q : ℂ)) ^ j * ((-(q : ℂ))⁻¹) ^ k' := fun j ↦ by
          have hkdef : k = k' + 1 := rfl
          rw [hkdef, pow_succ, pow_succ, mul_assoc, mul_left_comm (-(q : ℂ)), mul_inv_cancel₀ hmqC,
            mul_one]
        simp only [hterm]; ring
      have hqpow : (q : ℂ) ^ ((r + 1 + s) ^ 2) =
          (q : ℂ) ^ ((r + s) ^ 2) * (q : ℂ) ^ (2 * (r + s) + 1) := by
        rw [← pow_add]; congr 1; ring
      have hqpow2 : (q : ℂ) ^ (2 * k - 1) * (q : ℂ) ^ (2 * (r + s) * k') *
          (q : ℂ) ^ (2 * (r + s) + 1) = (q : ℂ) ^ (2 * (r + 1 + s) * k) := by
        rw [← pow_add, ← pow_add]; congr 1
        have hkdef : k = k' + 1 := rfl
        rw [hkdef, show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega]; ring
      rw [hcount]; push_cast
      rw [hSph, hqpow, hshift]
      calc (q : ℂ) ^ (2 * k - 1) * (1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) * (Nat.card T' : ℂ) *
            ((q : ℂ) ^ ((r + s) ^ 2) * (q : ℂ) ^ (2 * (r + s) + 1))
          = (q : ℂ) ^ (2 * k - 1) * (q : ℂ) ^ (2 * (r + s) + 1) *
            ((Nat.card T' : ℂ) * (q : ℂ) ^ ((r + s) ^ 2)) *
            (1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) := by ring
        _ = ((q : ℂ) ^ (2 * k - 1) * (q : ℂ) ^ (2 * (r + s) * k') * (q : ℂ) ^ (2 * (r + s) + 1)) *
            ((1 - (-(q : ℂ)) ^ 0 * ((-(q : ℂ))⁻¹) ^ k) *
              ∏ j ∈ Finset.range (r + 2 * s), (1 - (-(q : ℂ)) ^ j * ((-(q : ℂ))⁻¹) ^ k')) := by
            rw [hih]; ring
        _ = _ := by rw [hqpow2]

end FinQuadHerm

section InertPublic

universe uO uF uOE uE

variable {O : Type uO} {F : Type uF} {O_E : Type uOE} {E : Type uE}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

private theorem inert_residue_setup (U : UnramifiedQuadEtale O F O_E E) (hinert : U.quadSign = -1) :
    let _ : IsDomain O_E := U.inert_isDomain hinert
    let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
    ∃ (kF : Type uO) (kE : Type uOE) (_ : Field kF) (_ : Finite kF) (_ : Field kE) (_ : Finite kE)
      (ι : kF →+* kE) (σ : kE →+* kE) (eOE : QuotOE U 1 ≃+* kE),
      Nat.card kF = U.resCard ∧
      Nat.card kE = Nat.card kF ^ 2 ∧
      Function.Injective ι ∧
      (∀ x, σ (σ x) = x) ∧
      (∀ x, σ x = x ↔ x ∈ Set.range ι) ∧
      (∀ a : kF, a ≠ 0 → Nat.card { x : kE // σ x * x = ι a } = Nat.card kF + 1) ∧
      (∃ t : kE, t + σ t = 1) ∧
      (∀ x : QuotOE U 1, eOE (star x) = σ (eOE x)) := by
  classical
  dsimp only
  let _ : IsDomain O_E := U.inert_isDomain hinert
  let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
  have : (Ideal.span {U.ϖ}).IsMaximal := U.hϖ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have : (Ideal.span {algebraMap O O_E U.ϖ}).IsMaximal :=
    (U.inert_irr hinert).maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O_E
  let kF := O ⧸ Ideal.span {U.ϖ}
  let kE := O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ}
  let _ : Field kF := Ideal.Quotient.field _
  let _ : Field kE := Ideal.Quotient.field _
  have _ : Finite kF := U.finiteRes
  have _ : Finite kE := by simpa [pow_one] using U.finite_quot_OE_pow 1
  let eO : QuotO U 1 ≃+* kF := Ideal.quotEquivOfEq (by rw [pow_one])
  let eOE : QuotOE U 1 ≃+* kE := Ideal.quotEquivOfEq (by rw [pow_one])
  let ι : kF →+* kE := (eOE.toRingHom.comp (QuotOE.ofQuotO U 1)).comp eO.symm.toRingHom
  let σ : kE →+* kE :=
    { toFun := fun x ↦ eOE (star (eOE.symm x))
      map_one' := by rw [map_one, star_one, map_one]
      map_mul' := fun x y ↦ by rw [map_mul, star_mul, mul_comm, map_mul]
      map_zero' := by rw [map_zero, star_zero, map_zero]
      map_add' := fun x y ↦ by rw [map_add, star_add, map_add] }
  have hσ_star : ∀ x : QuotOE U 1, eOE (star x) = σ (eOE x) := fun x ↦ by
    change eOE (star x) = eOE (star (eOE.symm (eOE x))); rw [eOE.symm_apply_apply]
  have hσ_inv : ∀ x : kE, σ (σ x) = x := fun x ↦ by
    change eOE (star (eOE.symm (eOE (star (eOE.symm x))))) = x
    rw [eOE.symm_apply_apply, star_star, eOE.apply_symm_apply]
  have hι_inj : Function.Injective ι :=
    eOE.injective.comp ((QuotOE.ofQuotO_injective U 1).comp eO.symm.injective)
  have hfix : ∀ x : kE, σ x = x ↔ x ∈ Set.range ι := fun x ↦ by
    constructor
    · intro h
      have h1 : star (eOE.symm x) = eOE.symm x := eOE.injective (by simpa [σ] using h)
      rcases (QuotOE.star_eq_self_iff U 1 (eOE.symm x)).1 h1 with ⟨a, ha⟩
      refine ⟨eO a, ?_⟩
      change eOE (QuotOE.ofQuotO U 1 (eO.symm (eO a))) = x
      rw [eO.symm_apply_apply, ha, eOE.apply_symm_apply]
    · rintro ⟨a, rfl⟩
      change eOE (star (eOE.symm (eOE (QuotOE.ofQuotO U 1 (eO.symm a))))) =
        eOE (QuotOE.ofQuotO U 1 (eO.symm a))
      rw [eOE.symm_apply_apply, (QuotOE.star_eq_self_iff U 1 _).2 ⟨eO.symm a, rfl⟩]
  rcases U.inert_card_resNorm_fiber hinert with ⟨f, hf_mk, _, hf_fib⟩
  have hnorm : ∀ a : kF, a ≠ 0 → Nat.card { x : kE // σ x * x = ι a } = Nat.card kF + 1 :=
    fun a ha ↦ by
    have hf_val : ∀ x : kEˣ, ι (f x : kF) = σ (x : kE) * (x : kE) := fun x ↦ by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x : kE)
      have hb_unit : IsUnit b := by
        by_contra hnu; exact x.ne_zero (by
          rw [← hb, Ideal.Quotient.eq_zero_iff_mem, ← (U.inert_irr hinert).maximalIdeal_eq]
          exact (IsLocalRing.mem_maximalIdeal _).2 hnu)
      rcases hb_unit with ⟨ub, hub⟩
      have hx : x = Units.map (Ideal.Quotient.mk _).toMonoidHom ub := Units.ext (by
        simpa [hub] using hb.symm)
      rw [hx, hf_mk ub]
      have hmkE : eOE (QuotOE.mk U 1 (ub : O_E)) = Ideal.Quotient.mk _ (ub : O_E) := rfl
      have hmkO : eO (QuotO.mk U 1 (U.quadNormInt (ub : O_E))) =
          Ideal.Quotient.mk _ (U.quadNormInt (ub : O_E)) := rfl
      change eOE (QuotOE.ofQuotO U 1 (eO.symm (Ideal.Quotient.mk _ (U.quadNormInt (ub : O_E))))) =
        σ (Ideal.Quotient.mk _ (ub : O_E)) * Ideal.Quotient.mk _ (ub : O_E)
      rw [← hmkO, eO.symm_apply_apply, QuotOE.ofQuotO_mk, U.algebraMap_O_OE_quadNormInt,
        map_mul, ← QuotOE.mk_star, map_mul, hσ_star, hmkE, mul_comm]
    let eU : { x : kE // σ x * x = ι a } ≃ { y : kEˣ // f y = Units.mk0 a ha } :=
      { toFun := fun ⟨x, hx⟩ ↦
          have hx0 : x ≠ 0 := fun h ↦ ha (hι_inj (by rw [← hx, h, mul_zero, map_zero]))
          ⟨Units.mk0 x hx0, Units.ext (hι_inj (by rw [hf_val, Units.val_mk0, hx]; rfl))⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨(y : kE), by rw [← hf_val, hy]; rfl⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
    rw [Nat.card_congr eU]; exact hf_fib (Units.mk0 a ha)
  have htrace : ∃ t : kE, t + σ t = 1 := by
    rcases U.exists_quadTraceInt_eq_one with ⟨τ, hτ⟩
    refine ⟨eOE (QuotOE.mk U 1 τ), ?_⟩
    rw [← hσ_star, ← map_add, QuotOE.mk_star, ← map_add, ← U.algebraMap_O_OE_quadTraceInt, hτ,
      map_one, map_one, map_one]
  refine ⟨kF, kE, inferInstance, inferInstance, inferInstance, inferInstance, ι, σ, eOE,
    rfl, by have h := U.card_quot_OE_pow 1; rw [pow_one, mul_one] at h; exact h,
    hι_inj, hσ_inv, hfix, hnorm, htrace, hσ_star⟩

/-- In the inert case, there are no unit-norm vectors in dimension `0`. -/
theorem inert_card_herm_unit_sphere_zero (U : UnramifiedQuadEtale O F O_E E)
    (_hinert : U.quadSign = -1) :
    Nat.card { v : Fin 0 → QuotOE U 1 // dotProduct (star v) v = 1 } = 0 := by
  have hne : (0 : QuotOE U 1) ≠ 1 := by
    have hcard := QuotOE.card U 1; have hq := U.two_le_resCard
    have : Nontrivial (QuotOE U 1) :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; simp only [mul_one, sq]; nlinarith)
    exact zero_ne_one
  have : IsEmpty { v : Fin 0 → QuotOE U 1 // dotProduct (star v) v = 1 } :=
    ⟨fun ⟨v, hv⟩ ↦ hne (by simpa [dotProduct] using hv)⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- In the inert case (`U.quadSign = -1`), for `m ≥ 1` the Hermitian unit sphere in `(QuotOE U 1)^m`
has cardinality `q^(2m - 1) * (1 - (-q)⁻¹^m)`. -/
theorem inert_card_herm_unit_sphere (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.card { v : Fin m → QuotOE U 1 // dotProduct (star v) v = 1 } : ℂ) =
      (U.resCard : ℂ) ^ (2 * m - 1) * (1 - (-(U.resCard : ℂ))⁻¹ ^ m) := by
  rcases inert_residue_setup U hinert with
    ⟨kF, kE, _, _, _, _, ι, σ, eOE, hcardF, hcardE, hι_inj, hσ, hfix, hnorm, _, hσ_star⟩
  let e : { v : Fin m → QuotOE U 1 // dotProduct (star v) v = 1 } ≃
      { v : Fin m → kE // hform σ v v = 1 } :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨fun i ↦ eOE (v i), by
        have h1 := congrArg eOE hv
        simpa [dotProduct, hform, map_sum, map_mul, hσ_star] using h1⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨fun i ↦ eOE.symm (v i), eOE.injective (by
        simpa [dotProduct, hform, map_sum, map_mul, hσ_star] using hv)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ eOE.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ eOE.apply_symm_apply _) }
  rw [Nat.card_congr e]
  have hN1 := (hform_N0_N1 ι σ hι_inj hσ hfix hnorm hcardE m).2
  rw [hcardF] at hN1
  have hN1C : (Nat.card { v : Fin m → kE // hform σ v v = 1 } : ℂ) * (U.resCard : ℂ) =
      (U.resCard : ℂ) ^ (2 * m) - (-(U.resCard : ℂ)) ^ m := by
    have := congrArg (Int.cast (R := ℂ)) hN1; push_cast at this; exact this
  have hqC : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  have hmqC : (-(U.resCard : ℂ)) ≠ 0 := neg_ne_zero.mpr hqC
  apply mul_right_cancel₀ hqC
  have hm1 : 2 * m = (2 * m - 1) + 1 := by omega
  have hqm : (U.resCard : ℂ) ^ (2 * m) = (U.resCard : ℂ) ^ (2 * m - 1) * (U.resCard : ℂ) := by
    rw [← pow_succ, ← hm1]
  have hq2m : (U.resCard : ℂ) ^ (2 * m) = (-(U.resCard : ℂ)) ^ m * (-(U.resCard : ℂ)) ^ m := by
    rw [← pow_add, ← two_mul, pow_mul, pow_mul, neg_sq]
  have hinv_m : (-(U.resCard : ℂ)) ^ m * ((-(U.resCard : ℂ))⁻¹) ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hmqC, one_pow]
  calc (Nat.card { v : Fin m → kE // hform σ v v = 1 } : ℂ) * (U.resCard : ℂ)
      = (U.resCard : ℂ) ^ (2 * m) - (-(U.resCard : ℂ)) ^ m := hN1C
    _ = (U.resCard : ℂ) ^ (2 * m) * (1 - ((-(U.resCard : ℂ))⁻¹) ^ m) := by
        rw [mul_sub, mul_one, hq2m, mul_assoc, hinv_m, mul_one]
    _ = _ := by rw [hqm]; ring

/-- In the inert case (`U.quadSign = -1`), for `m ≥ 1` the number of nonzero isotropic vectors in
`(QuotOE U 1)^m` is `(q^m - (-1)^m) * (q^(m-1) + (-1)^m)`. -/
theorem inert_card_herm_isotropic_nonzero (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.card { v : Fin m → QuotOE U 1 // v ≠ 0 ∧ dotProduct (star v) v = 0 } : ℂ) =
      ((U.resCard : ℂ) ^ m - (-1 : ℂ) ^ m) * ((U.resCard : ℂ) ^ (m - 1) + (-1 : ℂ) ^ m) := by
  classical
  rcases inert_residue_setup U hinert with
    ⟨kF, kE, _, _, _, _, ι, σ, eOE, hcardF, hcardE, hι_inj, hσ, hfix, hnorm, _, hσ_star⟩
  let _ : Fintype kE := Fintype.ofFinite kE
  let e : { v : Fin m → QuotOE U 1 // v ≠ 0 ∧ dotProduct (star v) v = 0 } ≃
      { v : Fin m → kE // v ≠ 0 ∧ hform σ v v = 0 } :=
    { toFun := fun ⟨v, hv0, hv⟩ ↦ ⟨fun i ↦ eOE (v i),
        fun h ↦ hv0 (funext fun i ↦ eOE.injective (by simpa using congrFun h i)),
        by have h1 := congrArg eOE hv
           simpa [dotProduct, hform, map_sum, map_mul, hσ_star] using h1⟩
      invFun := fun ⟨v, hv0, hv⟩ ↦ ⟨fun i ↦ eOE.symm (v i),
        fun h ↦ hv0 (funext fun i ↦ eOE.symm.injective (by simpa using congrFun h i)),
        eOE.injective (by simpa [dotProduct, hform, map_sum, map_mul, hσ_star] using hv)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ eOE.symm_apply_apply _)
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ eOE.apply_symm_apply _) }
  rw [Nat.card_congr e]
  have hcardW : Nat.card { v : Fin m → kE // v ≠ 0 ∧ hform σ v v = 0 } + 1 =
      Nat.card { v : Fin m → kE // hform σ v v = 0 } := by
    let P : { v : Fin m → kE // hform σ v v = 0 } → Prop := fun v ↦ v.1 ≠ 0
    have htot := Fintype.card_subtype_compl P
    have h1 : Fintype.card { v : { v : Fin m → kE // hform σ v v = 0 } // P v } =
        Nat.card { v : Fin m → kE // v ≠ 0 ∧ hform σ v v = 0 } := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun ⟨⟨v, hv⟩, hv0⟩ ↦ ⟨v, hv0, hv⟩
          invFun := fun ⟨v, hv0, hv⟩ ↦ ⟨⟨v, hv⟩, hv0⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have h2 : Fintype.card { v : { v : Fin m → kE // hform σ v v = 0 } // ¬P v } = 1 := by
      have : Unique { v : { v : Fin m → kE // hform σ v v = 0 } // ¬P v } :=
        ⟨⟨⟨⟨0, hform_zero_right σ 0⟩, by simp [P]⟩⟩,
         fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Subtype.ext (by simpa [P] using h))⟩
      exact Fintype.card_unique
    rw [h1, h2, ← Nat.card_eq_fintype_card] at htot; omega
  have hN0 := (hform_N0_N1 ι σ hι_inj hσ hfix hnorm hcardE m).1
  rw [hcardF] at hN0
  have hN0C :
      ((Nat.card { v : Fin m → kE // v ≠ 0 ∧ hform σ v v = 0 } : ℂ) + 1) * (U.resCard : ℂ) =
      (U.resCard : ℂ) ^ (2 * m) + ((U.resCard : ℂ) - 1) * (-(U.resCard : ℂ)) ^ m := by
    have hcast : (Nat.card { v : Fin m → kE // hform σ v v = 0 } : ℂ) =
        (Nat.card { v : Fin m → kE // v ≠ 0 ∧ hform σ v v = 0 } : ℂ) + 1 := by
      exact_mod_cast hcardW.symm
    have := congrArg (Int.cast (R := ℂ)) hN0
    push_cast at this; rw [hcast] at this; exact this
  have hqC : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  apply mul_right_cancel₀ hqC
  have hm1 : (U.resCard : ℂ) ^ (m - 1) * (U.resCard : ℂ) = (U.resCard : ℂ) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hneg : (-(U.resCard : ℂ)) ^ m = (-1 : ℂ) ^ m * (U.resCard : ℂ) ^ m := by
    rw [← mul_pow, neg_one_mul]
  have h2m : (U.resCard : ℂ) ^ (2 * m) = (U.resCard : ℂ) ^ m * (U.resCard : ℂ) ^ m := by
    rw [← pow_add, two_mul]
  have h1sq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination hN0C + h2m + ((U.resCard : ℂ) - 1) * hneg -
    ((U.resCard : ℂ) ^ m - (-1 : ℂ) ^ m) * hm1 + (U.resCard : ℂ) * h1sq

/-- **Inert residue-field primitive representation density for all ranks `0 ≤ r ≤ n ≤ k`**:
for `U.quadSign = -1` and `B mod ϖ = diag(1, …, 1, 0, …, 0)` with `r` ones and `n - r` zeros,
`primRepDensity U 1 k B = ∏_{j=0}^{2n - r - 1} (1 - (-q)^j (-q)^{-k})`. -/
theorem inert_primRepDensity_diag (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) {r n k : ℕ} (hrn : r ≤ n) (_hnk : n ≤ k)
    {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.map (QuotOE.mk U 1) =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < r then (1 : QuotOE U 1) else 0)) :
    primRepDensity U 1 k B =
      ∏ j ∈ Finset.range (2 * n - r),
        (1 - (-(U.resCard : ℂ)) ^ j * ((-(U.resCard : ℂ))⁻¹) ^ k) := by
  rcases inert_residue_setup U hinert with
    ⟨kF, kE, _, _, _, _, ι, σ, eOE, hcardF, hcardE, hι_inj, hσ, hfix, hnorm, htrace, hσ_star⟩
  set s := n - r
  have hns : r + s = n := Nat.add_sub_of_le hrn
  let eFin : Fin (r + s) ≃ Fin n := finCongr hns
  let eSol : { Y : Matrix (Fin k) (Fin n) (QuotOE U 1) //
      IsPrimitiveMat U Y ∧ Yᴴ * Y = B.map (QuotOE.mk U 1) } ≃
      { f : Fin (r + s) → (Fin k → kE) //
        LinearIndependent kE f ∧
          ∀ i j, hform σ (f i) (f j) = if i = j ∧ (i : ℕ) < r then 1 else 0 } :=
    { toFun := fun ⟨Y, hYp, hYe⟩ ↦
        let Y' : Matrix (Fin k) (Fin (r + s)) kE := Matrix.of fun a b ↦ eOE (Y a (eFin b))
        have hY'li : LinearIndependent kE (fun j : Fin (r + s) ↦ fun i : Fin k ↦ Y' i j) := by
          rw [← exists_leftInv_iff_linearIndependent_cols]
          rcases (isPrimitiveMat_one_iff U Y).1 hYp with ⟨L, hL⟩
          refine ⟨Matrix.of fun a b ↦ eOE (L (eFin a) b), Matrix.ext fun a b ↦ ?_⟩
          have h1 := congrArg eOE (congrFun (congrFun hL (eFin a)) (eFin b))
          simp only [Y', Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, map_sum, map_mul,
            Equiv.apply_eq_iff_eq, apply_ite eOE, map_one, map_zero] at h1 ⊢
          exact h1
        ⟨fun j i ↦ Y' i j, hY'li, fun i j ↦ by
          have h1 := congrArg eOE (congrFun (congrFun (hYe.trans hB) (eFin i)) (eFin j))
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            map_sum, map_mul, hσ_star, Equiv.apply_eq_iff_eq] at h1
          have hval : (eFin i : ℕ) = (i : ℕ) := rfl
          simpa only [hform, Y', Matrix.of_apply, hval, apply_ite eOE, map_one, map_zero,
            ite_and] using h1⟩
      invFun := fun ⟨f, hf, hgram⟩ ↦
        let Y : Matrix (Fin k) (Fin n) (QuotOE U 1) :=
          Matrix.of fun a b ↦ eOE.symm (f (eFin.symm b) a)
        have hYp : IsPrimitiveMat U Y := by
          rw [isPrimitiveMat_one_iff]
          let Y' : Matrix (Fin k) (Fin (r + s)) kE := Matrix.of fun a b ↦ f b a
          rcases (exists_leftInv_iff_linearIndependent_cols Y').2 hf with ⟨L', hL'⟩
          refine ⟨Matrix.of fun a b ↦ eOE.symm (L' (eFin.symm a) b), Matrix.ext fun a b ↦
            eOE.injective ?_⟩
          have h1 := congrFun (congrFun hL' (eFin.symm a)) (eFin.symm b)
          simp only [Y, Y', Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, map_sum, map_mul,
            eOE.apply_symm_apply, Equiv.apply_eq_iff_eq, apply_ite eOE, map_one, map_zero] at h1 ⊢
          exact h1
        have hYe : Yᴴ * Y = B.map (QuotOE.mk U 1) := by
          rw [hB]; ext a b; apply eOE.injective
          have h1 := hgram (eFin.symm a) (eFin.symm b)
          have hval : (eFin.symm a : ℕ) = (a : ℕ) := rfl
          simp only [Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
            Matrix.diagonal_apply, map_sum, map_mul, hσ_star, eOE.apply_symm_apply]
          simpa only [hform, hval, Equiv.apply_eq_iff_eq, apply_ite eOE, map_one, map_zero,
            ite_and] using h1
        ⟨Y, hYp, hYe⟩
      left_inv := fun ⟨Y, _, _⟩ ↦ Subtype.ext (Matrix.ext fun a b ↦ by
        simp [eOE.symm_apply_apply])
      right_inv := fun ⟨f, _, _⟩ ↦ Subtype.ext (funext fun j ↦ funext fun i ↦ by
        simp [eOE.apply_symm_apply]) }
  have hmain := hform_card_diag_frames ι σ hι_inj hσ hfix hnorm htrace hcardE r s k
  rw [← Nat.card_congr eSol, hcardF, hns, show r + 2 * s = 2 * n - r by omega] at hmain
  have hq : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  have hden : (U.resCard : ℂ) ^ (2 * n * k) ≠ 0 := pow_ne_zero _ hq
  rw [primRepDensity_def, primRepCount_def, mul_one, mul_one, div_mul_eq_mul_div,
    div_eq_iff hden, mul_comm ((U.resCard : ℂ) ^ (n ^ 2)), hmain, mul_comm]

/-- **Unified residue-field primitive representation density for diagonal forms** (`0 ≤ r ≤ n ≤ k`):
in both the split (`U.quadSign = 1`) and inert (`U.quadSign = -1`) cases, for
`B mod ϖ = diag(1, …, 1, 0, …, 0)` with `r` ones and `n - r` zeros,
`primRepDensity U 1 k B = ∏_{j=0}^{2n - r - 1} (1 - (ε q)^j (ε q)^{-k})`. -/
theorem primRepDensity_diag (U : UnramifiedQuadEtale O F O_E E)
    {r n k : ℕ} (hrn : r ≤ n) (hnk : n ≤ k)
    {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.map (QuotOE.mk U 1) =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < r then (1 : QuotOE U 1) else 0)) :
    primRepDensity U 1 k B =
      ∏ j ∈ Finset.range (2 * n - r),
        (1 - ((U.quadSign : ℂ) * (U.resCard : ℂ)) ^ j *
          (((U.quadSign : ℂ) * (U.resCard : ℂ))⁻¹) ^ k) := by
  rcases U.quadSign_eq with hsplit | hinert
  · rw [split_primRepDensity_diag U hsplit hrn hnk hB, hsplit]
    simp only [Int.cast_one, one_mul]
  · rw [inert_primRepDensity_diag U hinert hrn hnk hB, hinert]
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul]

end InertPublic

end InertFrameCount

end UnitarySiegel
