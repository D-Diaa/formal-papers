module

public import PaperLib.Probability.Concentration.MultilinearChaos.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Decoupling Inequalities and Kwapień–Woyczyński Multilinear Chaos Moment Comparison

Two-sided decoupling inequalities for homogeneous squarefree multilinear chaos of mutually
independent symmetric random variables, decoupled multilinear moment tensorization on product
spaces, the Kwapień–Woyczyński multilinear moment comparison theorem, and explicit witness and
sharpness constructions:

- `PaperLib.ProbabilityTheory.kwapienChaosConst`: explicit degree-$s$ chaos constant
  $\max(1, s^{2s} / s!)$ with positivity and lower bound `one_le_kwapienChaosConst`.
- `PaperLib.ProbabilityTheory.eLpNorm_strictMonoChaos_le_decoupledChaos` and
  `PaperLib.ProbabilityTheory.eLpNorm_decoupledChaos_le_strictMonoChaos`: Kwapień–de la Peña upper
  and lower decoupling inequalities ($q \ge 1, s \ge 1$) comparing `strictMonoChaos` on
  $(\Omega, \mu)$ with `decoupledChaos` on $(\Omega^s, \mu^{\otimes s})$ via coordinate colorings
  and Rademacher polarization.
- `PaperLib.ProbabilityTheory.eLpNorm_strictMonoChaos_le_of_linear`,
  `PaperLib.ProbabilityTheory.rpow_integral_strictMonoChaos_le_of_linear`, and
  `PaperLib.ProbabilityTheory.rpow_integral_strictMonoChaos_le_subgaussian`: Kwapień–Woyczyński
  homogeneous multilinear chaos moment comparison theorem (Theorem 6.5.1) in both extended `eLpNorm`
  and real Bochner moment-integral forms, plus its specialization to bounded-$L^2$-ratio symmetric
  chaos.
- `PaperLib.ProbabilityTheory.exists_symmetric_uncorrelated_quadChaos_gt` (together with a private
  nontrivial quadratic Rademacher witness on $\mathrm{Fin}\,2 \to \mathrm{Bool}$): a family of
  symmetric, uncorrelated, $[-1, 1]$-valued random variables refuting every uniform quadratic chaos
  bound when mutual independence is omitted.

## Main declarations

* `PaperLib.ProbabilityTheory.kwapienChaosConst`,
  `PaperLib.ProbabilityTheory.one_le_kwapienChaosConst`,
  `PaperLib.ProbabilityTheory.kwapienChaosConst_pos`
* `PaperLib.ProbabilityTheory.eLpNorm_strictMonoChaos_le_decoupledChaos`
* `PaperLib.ProbabilityTheory.eLpNorm_decoupledChaos_le_strictMonoChaos`
* `PaperLib.ProbabilityTheory.eLpNorm_strictMonoChaos_le_of_linear`
* `PaperLib.ProbabilityTheory.rpow_integral_strictMonoChaos_le_of_linear`
* `PaperLib.ProbabilityTheory.rpow_integral_strictMonoChaos_le_subgaussian`
* `PaperLib.ProbabilityTheory.exists_symmetric_uncorrelated_quadChaos_gt`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-- Explicit degree-$s$ multilinear chaos moment comparison constant
`max 1 ((s : ℝ) ^ (2 * s) / (s! : ℝ))` from Kwapień–Woyczyński decoupling. -/
@[expose]
noncomputable def kwapienChaosConst (s : ℕ) : ℝ :=
  max 1 ((s : ℝ) ^ (2 * s) / (Nat.factorial s : ℝ))

/-- Defining formula for `kwapienChaosConst`. -/
theorem kwapienChaosConst_def (s : ℕ) :
    kwapienChaosConst s = max 1 ((s : ℝ) ^ (2 * s) / (Nat.factorial s : ℝ)) :=
  rfl

/-- `kwapienChaosConst s` is at least `1` for every degree `s`. -/
theorem one_le_kwapienChaosConst (s : ℕ) : 1 ≤ kwapienChaosConst s :=
  le_max_left _ _

/-- `kwapienChaosConst s` is strictly positive for every degree `s`. -/
theorem kwapienChaosConst_pos (s : ℕ) : 0 < kwapienChaosConst s :=
  zero_lt_one.trans_le (one_le_kwapienChaosConst s)

section ColoringAlgebra

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] private lemma boolSign_true : boolSign true = 1 := rfl

@[simp] private lemma boolSign_false : boolSign false = -1 := rfl

private lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign]

@[simp] private lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

@[simp] private lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

private lemma boolSign_eq_one_or_neg_one (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

private lemma card_colorings_mul_pow {n s : ℕ} {i : Fin s → Fin n} (hi : Function.Injective i) :
    (Finset.univ.filter (fun γ : Fin n → Fin s ↦ ∀ r : Fin s, γ (i r) = r)).card * s ^ s =
      s ^ n := by
  classical
  let S := Finset.univ.filter (fun γ : Fin n → Fin s ↦ ∀ r : Fin s, γ (i r) = r)
  let φ : S × (Fin s → Fin s) → (Fin n → Fin s) := fun p j ↦
    if h : ∃ r : Fin s, i r = j then p.2 h.choose else p.1.1 j
  let ψ : (Fin n → Fin s) → S × (Fin s → Fin s) := fun β ↦
    (⟨fun j ↦ if h : ∃ r : Fin s, i r = j then h.choose else β j, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun r ↦ ?_⟩
      have hex : ∃ r' : Fin s, i r' = i r := ⟨r, rfl⟩
      dsimp only
      rw [dite_eq_left hex]
      exact hi hex.choose_spec⟩,
     fun r ↦ β (i r))
  have hbij : Function.Bijective φ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ψ, ?_, ?_⟩
    · rintro ⟨⟨γ, hγ⟩, δ⟩
      rw [Finset.mem_filter] at hγ
      refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (funext fun r ↦ ?_)
      · dsimp only [φ, ψ]
        by_cases hex : ∃ r : Fin s, i r = j
        · rw [dite_eq_left hex]
          exact (hγ.2 hex.choose).symm.trans (congrArg γ hex.choose_spec)
        · simp [hex]
      · dsimp only [φ, ψ]
        have hex : ∃ r' : Fin s, i r' = i r := ⟨r, rfl⟩
        rw [dite_eq_left hex]
        exact congrArg δ (hi hex.choose_spec)
    · intro β
      ext j
      dsimp only [φ, ψ]
      by_cases hex : ∃ r : Fin s, i r = j
      · rw [dite_eq_left hex, hex.choose_spec]
      · simp [hex]
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

private lemma sum_symmChaosCoeff_eq_coloring_sum {n s : ℕ} (hs : 1 ≤ s)
    (a : (Fin s → Fin n) → ℝ) (M : Fin s → Fin n → ℝ) :
    (∑ i : Fin s → Fin n, symmChaosCoeff a i * ∏ r : Fin s, M r (i r)) =
      ((s : ℝ) ^ s / (s : ℝ) ^ n) *
        ∑ γ : Fin n → Fin s,
          ∑ i ∈ Finset.univ.filter (fun i : Fin s → Fin n ↦ ∀ r : Fin s, γ (i r) = r),
            symmChaosCoeff a i * ∏ r : Fin s, M r (i r) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn_ne : (s : ℝ) ^ n ≠ 0 := pow_ne_zero n hs_pos.ne'
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : Function.Injective i
  · have h_inner :
        (∑ γ : Fin n → Fin s,
          if ∀ r : Fin s, γ (i r) = r then symmChaosCoeff a i * ∏ r : Fin s, M r (i r) else 0) =
        ((Finset.univ.filter (fun γ : Fin n → Fin s ↦ ∀ r : Fin s, γ (i r) = r)).card : ℝ) *
          (symmChaosCoeff a i * ∏ r : Fin s, M r (i r)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h_inner, ← mul_assoc]
    have hcard_real :
        ((Finset.univ.filter (fun γ : Fin n → Fin s ↦ ∀ r : Fin s, γ (i r) = r)).card : ℝ) *
          (s : ℝ) ^ s = (s : ℝ) ^ n := by exact_mod_cast card_colorings_mul_pow hi
    have hcoeff_one :
        (s : ℝ) ^ s / (s : ℝ) ^ n *
          ((Finset.univ.filter (fun γ : Fin n → Fin s ↦ ∀ r : Fin s, γ (i r) = r)).card : ℝ) =
        1 := by
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hsn_ne, mul_comm]
      exact hcard_real
    rw [hcoeff_one, one_mul]
  · simp [symmChaosCoeff_eq_zero_of_not_injective a hi]

private lemma sum_bool_cube_eq_zero_of_sign_coord {s : ℕ} (r₀ : Fin s)
    (c : Fin s → Bool → ℝ) (hc : ∀ b, c r₀ b = boolSign b) :
    (∑ ε : Fin s → Bool, ∏ r : Fin s, c r (ε r)) = 0 := by
  classical
  let τ : (Fin s → Bool) ≃ (Fin s → Bool) :=
    { toFun := fun ε ↦ Function.update ε r₀ (!(ε r₀))
      invFun := fun ε ↦ Function.update ε r₀ (!(ε r₀))
      left_inv := fun ε ↦ by ext r; by_cases h : r = r₀ <;> simp [h]
      right_inv := fun ε ↦ by ext r; by_cases h : r = r₀ <;> simp [h] }
  have hneg : ∀ ε : Fin s → Bool, (∏ r : Fin s, c r (τ ε r)) = -∏ r : Fin s, c r (ε r) := by
    intro ε
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ c r (τ ε r)) (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase Finset.univ (fun r ↦ c r (ε r)) (Finset.mem_univ r₀)]
    have h_head : c r₀ (τ ε r₀) = -c r₀ (ε r₀) := by simp [τ, hc, boolSign_not]
    have h_tail : (∏ r ∈ Finset.univ.erase r₀, c r (τ ε r)) =
        ∏ r ∈ Finset.univ.erase r₀, c r (ε r) :=
      Finset.prod_congr rfl fun r hr ↦ by simp [τ, Finset.ne_of_mem_erase hr]
    rw [h_head, h_tail, neg_mul]
  have hsum_eq := Equiv.sum_comp τ (fun ε ↦ ∏ r : Fin s, c r (ε r))
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
  linarith

private lemma coloring_block_eq_sign_filter {n s : ℕ} (a : (Fin s → Fin n) → ℝ)
    (γ : Fin n → Fin s) (M : Fin s → Fin n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin s → Fin n ↦ ∀ r : Fin s, γ (i r) = r),
      symmChaosCoeff a i * ∏ r : Fin s, M r (i r)) =
      ((2 : ℝ) ^ s)⁻¹ *
        ∑ ε : Fin s → Bool,
          ∑ i : Fin s → Fin n,
            symmChaosCoeff a i *
              ∏ r : Fin s, (if γ (i r) = r then 1 else boolSign (ε r)) * M r (i r) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_factor : ∀ ε : Fin s → Bool,
      symmChaosCoeff a i *
        (∏ r : Fin s, (if γ (i r) = r then 1 else boolSign (ε r)) * M r (i r)) =
      (symmChaosCoeff a i * ∏ r : Fin s, M r (i r)) *
        ∏ r : Fin s, (if γ (i r) = r then 1 else boolSign (ε r)) := fun ε ↦ by
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [h_factor, ← Finset.mul_sum]
  by_cases h_rainbow : ∀ r : Fin s, γ (i r) = r
  · rw [ite_eq_left h_rainbow]
    have h_ones : (∑ ε : Fin s → Bool,
        ∏ r : Fin s, (if γ (i r) = r then (1 : ℝ) else boolSign (ε r))) = (2 : ℝ) ^ s := by
      have h_pt : ∀ ε : Fin s → Bool,
          (∏ r : Fin s, (if γ (i r) = r then (1 : ℝ) else boolSign (ε r))) = 1 := fun ε ↦
        Finset.prod_eq_one fun r _ ↦ ite_eq_left (h_rainbow r)
      simp_rw [h_pt]
      simp
    rw [h_ones]
    field_simp [pow_ne_zero s (two_ne_zero : (2 : ℝ) ≠ 0)]
  · rw [ite_eq_right h_rainbow]
    push Not at h_rainbow
    obtain ⟨r₀, hr₀⟩ := h_rainbow
    have h_zero := sum_bool_cube_eq_zero_of_sign_coord r₀
      (fun r b ↦ if γ (i r) = r then 1 else boolSign b)
      (fun b ↦ ite_eq_right hr₀)
    rw [h_zero, mul_zero, mul_zero]

private lemma factorial_mul_coloring_block_eq_polarization {n s : ℕ} {Ω : Type*}
    (a : (Fin s → Fin n) → ℝ) (ξ : Fin n → Ω → ℝ) (γ : Fin n → Fin s) (ω : Fin s → Ω) :
    (Nat.factorial s : ℝ) *
      (∑ i ∈ Finset.univ.filter (fun i : Fin s → Fin n ↦ ∀ r : Fin s, γ (i r) = r),
        symmChaosCoeff a i * ∏ r : Fin s, ξ (i r) (ω r)) =
      ((2 : ℝ) ^ s)⁻¹ *
        ∑ ε : Fin s → Bool,
          (∏ r : Fin s, boolSign (ε r)) *
            strictMonoChaos a (fun j (w : Fin s → Ω) ↦ boolSign (ε (γ j)) * ξ j (w (γ j))) ω := by
  classical
  have h2s : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
  have h_rhs :
      ((2 : ℝ) ^ s)⁻¹ *
        (∑ ε : Fin s → Bool,
          (∏ r : Fin s, boolSign (ε r)) *
            strictMonoChaos a (fun j (w : Fin s → Ω) ↦ boolSign (ε (γ j)) * ξ j (w (γ j))) ω) =
      ∑ k ∈ Finset.univ.filter StrictMono,
        if Function.Bijective (γ ∘ k) then a k * ∏ u : Fin s, ξ (k u) (ω (γ (k u))) else 0 := by
    simp_rw [strictMonoChaos_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    have h_term : ∀ ε : Fin s → Bool,
        (∏ r : Fin s, boolSign (ε r)) *
          (a k * ∏ u : Fin s, (boolSign (ε (γ (k u))) * ξ (k u) (ω (γ (k u))))) =
        (a k * ∏ u : Fin s, ξ (k u) (ω (γ (k u)))) *
          (∏ r : Fin s, boolSign (ε r) *
            ∏ u ∈ Finset.univ.filter (fun u ↦ γ (k u) = r), boolSign (ε r)) := fun ε ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have h_fib :
          (∏ r : Fin s, ∏ u ∈ Finset.univ.filter (fun u ↦ γ (k u) = r), boolSign (ε r)) =
            ∏ u : Fin s, boolSign (ε (γ (k u))) := by
        have h1 := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin s)))
          (t := (Finset.univ : Finset (Fin s))) (g := fun u ↦ γ (k u))
          (fun u _ ↦ Finset.mem_univ _) (fun u ↦ boolSign (ε (γ (k u))))
        refine (Finset.prod_congr rfl fun r _ ↦ ?_).trans h1
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_filter] at hu
        rw [hu.2]
      rw [h_fib]
      ring
    simp_rw [h_term, ← Finset.mul_sum]
    by_cases hbij : Function.Bijective (γ ∘ k)
    · rw [ite_eq_left hbij]
      have h_ones : ∀ ε : Fin s → Bool,
          (∏ r : Fin s, boolSign (ε r) *
            ∏ u ∈ Finset.univ.filter (fun u ↦ γ (k u) = r), boolSign (ε r)) = 1 := fun ε ↦ by
        refine Finset.prod_eq_one fun r _ ↦ ?_
        obtain ⟨u₀, hu₀, hu₀_uniq⟩ := hbij.existsUnique r
        have h_sng : Finset.univ.filter (fun u ↦ γ (k u) = r) = {u₀} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hu ↦ hu₀_uniq u hu, fun hu ↦ hu ▸ hu₀⟩
        rw [h_sng, Finset.prod_singleton, boolSign_mul_self]
      have h_sum_ones :
          (∑ ε : Fin s → Bool,
            ∏ r : Fin s, boolSign (ε r) *
              ∏ u ∈ Finset.univ.filter (fun u ↦ γ (k u) = r), boolSign (ε r)) = (2 : ℝ) ^ s := by
        simp_rw [h_ones]
        simp
      rw [h_sum_ones]
      field_simp [h2s]
    · rw [ite_eq_right hbij]
      have h_not_surj : ¬ Function.Surjective (γ ∘ k) :=
        fun hsurj ↦ hbij (Finite.surjective_iff_bijective.mp hsurj)
      have hex_r₀ : ∃ r₀ : Fin s, ∀ u : Fin s, γ (k u) ≠ r₀ := by
        by_contra hall
        push Not at hall
        exact h_not_surj hall
      obtain ⟨r₀, hr₀⟩ := hex_r₀
      have h_zero := sum_bool_cube_eq_zero_of_sign_coord r₀
        (fun r b ↦ boolSign b * ∏ u ∈ Finset.univ.filter (fun u ↦ γ (k u) = r), boolSign b)
        (fun b ↦ by
          have hemp : Finset.univ.filter (fun u ↦ γ (k u) = r₀) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            exact hr₀ u
          rw [hemp, Finset.prod_empty, mul_one])
      rw [h_zero, mul_zero, mul_zero]
  have hfac : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have h_lhs :
      (Nat.factorial s : ℝ) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin s → Fin n ↦ ∀ r : Fin s, γ (i r) = r),
          symmChaosCoeff a i * ∏ r : Fin s, ξ (i r) (ω r)) =
      ∑ k ∈ Finset.univ.filter StrictMono,
        if Function.Bijective (γ ∘ k) then a k * ∏ u : Fin s, ξ (k u) (ω (γ (k u))) else 0 := by
    rw [Finset.mul_sum]
    have h_cancel : ∀ i : Fin s → Fin n,
        (Nat.factorial s : ℝ) * (symmChaosCoeff a i * ∏ r : Fin s, ξ (i r) (ω r)) =
        ∑ σ : Equiv.Perm (Fin s),
          (if StrictMono (i ∘ σ) then a (i ∘ σ) else 0) * ∏ r : Fin s, ξ (i r) (ω r) := fun i ↦ by
      rw [symmChaosCoeff_def, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul,
        Finset.sum_mul]
    simp_rw [h_cancel, Finset.sum_filter]
    have h_ite_sum : ∀ i : Fin s → Fin n,
        (if ∀ r : Fin s, γ (i r) = r then
          ∑ σ : Equiv.Perm (Fin s),
            (if StrictMono (i ∘ σ) then a (i ∘ σ) else 0) * ∏ r : Fin s, ξ (i r) (ω r)
        else 0) =
        ∑ σ : Equiv.Perm (Fin s),
          if ∀ r : Fin s, γ (i r) = r then
            (if StrictMono (i ∘ σ) then a (i ∘ σ) else 0) * ∏ r : Fin s, ξ (i r) (ω r)
          else 0 := fun i ↦ by
      by_cases h : ∀ r : Fin s, γ (i r) = r <;> simp [h]
    simp_rw [h_ite_sum]
    rw [Finset.sum_comm]
    have h_reindex : ∀ σ : Equiv.Perm (Fin s),
        (∑ i : Fin s → Fin n,
          if ∀ r : Fin s, γ (i r) = r then
            (if StrictMono (i ∘ σ) then a (i ∘ σ) else 0) * ∏ r : Fin s, ξ (i r) (ω r)
          else 0) =
        ∑ k : Fin s → Fin n,
          if (∀ u : Fin s, γ (k u) = σ u) ∧ StrictMono k then
            a k * ∏ u : Fin s, ξ (k u) (ω (γ (k u)))
          else 0 := fun σ ↦ by
      let e : (Fin s → Fin n) ≃ (Fin s → Fin n) := Equiv.arrowCongr σ (Equiv.refl (Fin n))
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkσ : e k ∘ σ = k := by ext u; simp [e, Equiv.arrowCongr]
      have hcond : (∀ r : Fin s, γ (e k r) = r) ↔ ∀ u : Fin s, γ (k u) = σ u := by
        refine ⟨fun h u ↦ ?_, fun h r ↦ ?_⟩
        · simpa [e, Equiv.arrowCongr] using h (σ u)
        · simpa [e, Equiv.arrowCongr] using h (σ.symm r)
      rw [hkσ]
      by_cases h1 : ∀ u : Fin s, γ (k u) = σ u
      · have h1' : ∀ r : Fin s, γ (e k r) = r := hcond.mpr h1
        rw [ite_eq_left h1']
        by_cases h2 : StrictMono k
        · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
          congr 1
          have he_app : (∏ r : Fin s, ξ (e k r) (ω r)) =
              ∏ r : Fin s, ξ (k (σ.symm r)) (ω (σ (σ.symm r))) :=
            Finset.prod_congr rfl fun r _ ↦ by simp [e, Equiv.arrowCongr]
          rw [he_app, Equiv.prod_comp σ.symm (fun u ↦ ξ (k u) (ω (σ u)))]
          exact Finset.prod_congr rfl fun u _ ↦ by rw [h1 u]
        · rw [ite_eq_right h2, zero_mul, ite_eq_right (fun h ↦ h2 h.2)]
      · have h1' : ¬ ∀ r : Fin s, γ (e k r) = r := fun h ↦ h1 (hcond.mp h)
        rw [ite_eq_right h1', ite_eq_right (fun h ↦ h1 h.1)]
    simp_rw [h_reindex]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : StrictMono k
    · rw [ite_eq_left hk]
      by_cases hbij : Function.Bijective (γ ∘ k)
      · rw [ite_eq_left hbij]
        let σ₀ : Equiv.Perm (Fin s) := Equiv.ofBijective (γ ∘ k) hbij
        rw [Finset.sum_eq_single σ₀]
        · have h_cond₀ : (∀ u : Fin s, γ (k u) = σ₀ u) ∧ StrictMono k := ⟨fun _ ↦ rfl, hk⟩
          rw [ite_eq_left h_cond₀]
        · intro σ _ hσ
          refine ite_eq_right fun ⟨h1, _⟩ ↦ hσ ?_
          ext u
          exact congrArg Fin.val (h1 u).symm
        · intro hnot
          exact absurd (Finset.mem_univ σ₀) hnot
      · rw [ite_eq_right hbij]
        refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun ⟨h1, _⟩ ↦ ?_
        have h_eq : γ ∘ k = σ := funext h1
        exact hbij (h_eq ▸ σ.bijective)
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun h ↦ hk h.2
  rw [h_lhs, h_rhs]

end ColoringAlgebra

section JointLaws

private lemma identDistrib_comp_measurePreserving {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → γ}
    (hf : MeasurePreserving f μ ν) (hg : AEMeasurable g ν) :
    IdentDistrib (g ∘ f) g μ ν where
  aemeasurable_fst := (hf.map_eq ▸ hg).comp_measurable hf.measurable
  aemeasurable_snd := hg
  map_eq := by
    rw [← AEMeasurable.map_map_of_aemeasurable (hf.map_eq ▸ hg) hf.measurable.aemeasurable,
      hf.map_eq]

private lemma identDistrib_sign_mul_of_symm {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Fin n → Ω → ℝ}
    (h_meas : ∀ j, Measurable (ξ j)) (h_indep : iIndepFun ξ μ)
    (h_symm : ∀ j, IdentDistrib (ξ j) (-ξ j) μ μ)
    {η : Fin n → ℝ} (hη : ∀ j, η j = 1 ∨ η j = -1) :
    IdentDistrib (fun ω (j : Fin n) ↦ η j * ξ j ω) (fun ω (j : Fin n) ↦ ξ j ω) μ μ := by
  have h_coord : ∀ j : Fin n, IdentDistrib (fun ω ↦ η j * ξ j ω) (ξ j) μ μ := fun j ↦ by
    rcases hη j with h1 | hneg1
    · simp [h1, IdentDistrib.refl (h_meas j).aemeasurable]
    · have h_eq : (fun ω ↦ η j * ξ j ω) = -ξ j := by ext ω; simp [hneg1]
      rw [h_eq]
      exact (h_symm j).symm
  have h_ind_signed : iIndepFun (fun j ω ↦ η j * ξ j ω) μ :=
    h_indep.comp (fun j x ↦ η j * x) (fun j ↦ measurable_const.mul measurable_id)
  exact IdentDistrib.pi h_coord h_ind_signed h_indep

private lemma identDistrib_colored_sign_pi {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → ℝ}
    (h_meas : ∀ j, Measurable (ξ j)) (h_indep : iIndepFun ξ μ)
    (h_symm : ∀ j, IdentDistrib (ξ j) (-ξ j) μ μ)
    (γ : Fin n → Fin s) {η : Fin n → ℝ} (hη : ∀ j, η j = 1 ∨ η j = -1) :
    IdentDistrib
      (fun (ω : Fin s → Ω) (j : Fin n) ↦ η j * ξ j (ω (γ j)))
      (fun (x : Ω) (j : Fin n) ↦ ξ j x)
      (Measure.pi fun _ : Fin s ↦ μ) μ := by
  let Z : Fin n → Ω → ℝ := fun j x ↦ η j * ξ j x
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ measurable_const.mul (h_meas j)
  have hZ_indep : iIndepFun Z μ :=
    h_indep.comp (fun j x ↦ η j * x) (fun j ↦ measurable_const.mul measurable_id)
  have hZ_law : IdentDistrib (fun x j ↦ Z j x) (fun x j ↦ ξ j x) μ μ :=
    identDistrib_sign_mul_of_symm h_meas h_indep h_symm hη
  let W : (Fin s → Ω) → (Fin n → ℝ) := fun ω j ↦ Z j (ω (γ j))
  have hW_meas : Measurable W :=
    measurable_pi_iff.mpr fun j ↦ (hZ_meas j).comp (measurable_pi_apply (γ j))
  have h_map_eq :
      (Measure.pi fun _ : Fin s ↦ μ).map W = Measure.pi (fun j : Fin n ↦ μ.map (Z j)) := by
    refine (Measure.pi_eq fun A hA ↦ ?_).symm
    rw [Measure.map_apply hW_meas (MeasurableSet.univ_pi hA)]
    have h_preimage :
        W ⁻¹' (Set.univ.pi A) =
          Set.univ.pi (fun r : Fin s ↦
            ⋂ j ∈ Finset.univ.filter (fun j ↦ γ j = r), Z j ⁻¹' A j) := by
      ext ω
      simp only [W, Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h r j hj ↦ hj ▸ h j, fun h j ↦ h (γ j) j rfl⟩
    rw [h_preimage, Measure.pi_pi]
    have h_fiber : ∀ r : Fin s,
        μ (⋂ j ∈ Finset.univ.filter (fun j ↦ γ j = r), Z j ⁻¹' A j) =
          ∏ j ∈ Finset.univ.filter (fun j ↦ γ j = r), μ.map (Z j) (A j) := fun r ↦ by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hZ_indep
        (Finset.univ.filter (fun j ↦ γ j = r)) (sets := A) (fun j _ ↦ hA j)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Measure.map_apply (hZ_meas j) (hA j)]
    simp_rw [h_fiber]
    rw [Finset.prod_fiberwise_of_maps_to (g := γ) (fun j _ ↦ Finset.mem_univ (γ j))]
  have hZ_pi : μ.map (fun x j ↦ Z j x) = Measure.pi (fun j : Fin n ↦ μ.map (Z j)) :=
    hZ_indep.map_fun_eq_pi_map fun j ↦ (hZ_meas j).aemeasurable
  refine IdentDistrib.trans ?_ hZ_law
  exact
    { aemeasurable_fst := hW_meas.aemeasurable
      aemeasurable_snd := (measurable_pi_iff.mpr hZ_meas).aemeasurable
      map_eq := h_map_eq.trans hZ_pi.symm }

end JointLaws

section DecouplingInequalities

private lemma decoupledChaos_congr_ae {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (a : (Fin s → Fin n) → ℝ)
    {ξ η : Fin n → Ω → ℝ} (h : ∀ k, ξ k =ᵐ[μ] η k) :
    decoupledChaos a ξ =ᵐ[Measure.pi fun _ : Fin s ↦ μ] decoupledChaos a η := by
  have h_all : ∀ᵐ ω : Fin s → Ω ∂(Measure.pi fun _ : Fin s ↦ μ),
      ∀ (r : Fin s) (k : Fin n), ξ k (ω r) = η k (ω r) := by
    rw [ae_all_iff]
    exact fun r ↦ ae_all_iff.mpr fun k ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin s ↦ μ) r).ae (h k)
  filter_upwards [h_all] with ω hω
  simp only [decoupledChaos_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (symmChaosCoeff a i * ·) ?_
  exact Finset.prod_congr rfl fun r _ ↦ hω r (i r)

/-- **Upper decoupling inequality** (Kwapień–de la Peña): for `1 ≤ s`, `1 ≤ q`, and mutually
independent symmetric random variables `ξ : Fin n → Ω → ℝ` in $\mathcal{L}^q(\mu)$,
`‖strictMonoChaos a ξ‖_{L^q(μ)} ≤ s^s * ‖decoupledChaos a ξ‖_{L^q(μ^⊗s)}`. -/
theorem eLpNorm_strictMonoChaos_le_decoupledChaos {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (a : (Fin s → Fin n) → ℝ) {ξ : Fin n → Ω → ℝ}
    (h_indep : iIndepFun ξ μ) (h_symm : ∀ k, IdentDistrib (ξ k) (-ξ k) μ μ)
    (h_lp : ∀ k, MemLp (ξ k) (ENNReal.ofReal q) μ) :
    eLpNorm (strictMonoChaos a ξ) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((s : ℝ) ^ s) *
        eLpNorm (decoupledChaos a ξ) (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) := by
  let ξ' : Fin n → Ω → ℝ := fun k ↦ (h_lp k).aestronglyMeasurable.aemeasurable.mk (ξ k)
  have hξ'_meas : ∀ k, Measurable (ξ' k) :=
    fun k ↦ (h_lp k).aestronglyMeasurable.aemeasurable.measurable_mk
  have hξ'_ae : ∀ k, ξ k =ᵐ[μ] ξ' k :=
    fun k ↦ (h_lp k).aestronglyMeasurable.aemeasurable.ae_eq_mk
  have h_indep' : iIndepFun ξ' μ := h_indep.congr hξ'_ae
  have h_symm' : ∀ k, IdentDistrib (ξ' k) (-ξ' k) μ μ := fun k ↦ by
    have h1 : IdentDistrib (ξ' k) (ξ k) μ μ :=
      IdentDistrib.of_ae_eq (hξ'_meas k).aemeasurable (hξ'_ae k).symm
    have h2 : IdentDistrib (-ξ k) (-ξ' k) μ μ :=
      IdentDistrib.of_ae_eq (h_symm k).aemeasurable_snd (Filter.EventuallyEq.neg (hξ'_ae k))
    exact (h1.trans (h_symm k)).trans h2
  rw [eLpNorm_congr_ae (strictMonoChaos_congr_ae a hξ'_ae),
    eLpNorm_congr_ae (decoupledChaos_congr_ae a hξ'_ae)]
  have hq_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn_pos : (0 : ℝ) < (s : ℝ) ^ n := pow_pos hs_pos n
  let B_diag : (Fin n → Fin s) → Ω → ℝ := fun γ x ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin s → Fin n ↦ ∀ r : Fin s, γ (i r) = r),
      symmChaosCoeff a i * ∏ r : Fin s, ξ' (i r) x
  let B_pi : (Fin n → Fin s) → (Fin s → Ω) → ℝ := fun γ ω ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin s → Fin n ↦ ∀ r : Fin s, γ (i r) = r),
      symmChaosCoeff a i * ∏ r : Fin s, ξ' (i r) (ω r)
  have h_diag_eq : strictMonoChaos a ξ' =
      fun x ↦ ((s : ℝ) ^ s / (s : ℝ) ^ n) * ∑ γ : Fin n → Fin s, B_diag γ x := by
    ext x
    rw [← decoupledChaos_const a ξ' x, decoupledChaos_apply]
    exact sum_symmChaosCoeff_eq_coloring_sum hs a (fun _ j ↦ ξ' j x)
  have h_B_law : ∀ γ : Fin n → Fin s,
      eLpNorm (B_diag γ) (ENNReal.ofReal q) μ =
        eLpNorm (B_pi γ) (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) := fun γ ↦ by
    have h_vec := identDistrib_colored_sign_pi hξ'_meas h_indep' h_symm' γ
      (η := fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
    let P_γ : (Fin n → ℝ) → ℝ := fun v ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin s → Fin n ↦ ∀ r : Fin s, γ (i r) = r),
        symmChaosCoeff a i * ∏ r : Fin s, v (i r)
    have hP_meas : Measurable P_γ :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
        (Finset.measurable_prod _ fun r _ ↦ measurable_pi_apply (i r))
    have h_comp := h_vec.comp hP_meas
    have h_fst_eq : (P_γ ∘ fun (ω : Fin s → Ω) (j : Fin n) ↦ (1 : ℝ) * ξ' j (ω (γ j))) =
        B_pi γ := by
      ext ω
      simp only [Function.comp_apply, one_mul, P_γ, B_pi]
      refine Finset.sum_congr rfl fun i hi ↦ congrArg (symmChaosCoeff a i * ·) ?_
      rw [Finset.mem_filter] at hi
      exact Finset.prod_congr rfl fun r _ ↦ by rw [hi.2 r]
    have h_snd_eq : (P_γ ∘ fun (x : Ω) (j : Fin n) ↦ ξ' j x) = B_diag γ := rfl
    rw [h_fst_eq, h_snd_eq] at h_comp
    exact h_comp.symm.eLpNorm_eq (ENNReal.ofReal q)
  have h_B_le : ∀ γ : Fin n → Fin s,
      eLpNorm (B_pi γ) (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) ≤
        eLpNorm (decoupledChaos a ξ') (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) :=
    fun γ ↦ by
      let F_γε : (Fin s → Bool) → (Fin s → Ω) → ℝ := fun ε ω ↦
        ∑ i : Fin s → Fin n,
          symmChaosCoeff a i *
            ∏ r : Fin s, (if γ (i r) = r then 1 else boolSign (ε r)) * ξ' (i r) (ω r)
      have h_filter_eq : B_pi γ = (((2 : ℝ) ^ s)⁻¹ : ℝ) • ∑ ε : Fin s → Bool, F_γε ε := by
        ext ω
        rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact coloring_block_eq_sign_filter a γ (fun r j ↦ ξ' j (ω r))
      have h_F_ident : ∀ ε : Fin s → Bool,
          IdentDistrib (F_γε ε) (decoupledChaos a ξ')
            (Measure.pi fun _ : Fin s ↦ μ) (Measure.pi fun _ : Fin s ↦ μ) := fun ε ↦ by
        let V_ε : Fin s → Ω → (Fin n → ℝ) := fun r x j ↦
          (if γ j = r then 1 else boolSign (ε r)) * ξ' j x
        let V_0 : Fin s → Ω → (Fin n → ℝ) := fun _ x j ↦ ξ' j x
        have h_slice : ∀ r : Fin s, IdentDistrib (V_ε r) (V_0 r) μ μ := fun r ↦
          identDistrib_sign_mul_of_symm hξ'_meas h_indep' h_symm' fun j ↦ by
            by_cases h : γ j = r <;> simp [h, boolSign_eq_one_or_neg_one (ε r)]
        have h_slice_pi : ∀ r : Fin s,
            IdentDistrib (fun ω : Fin s → Ω ↦ V_ε r (ω r)) (fun ω : Fin s → Ω ↦ V_0 r (ω r))
              (Measure.pi fun _ : Fin s ↦ μ) (Measure.pi fun _ : Fin s ↦ μ) := fun r ↦ by
          have hmp := measurePreserving_eval (fun _ : Fin s ↦ μ) r
          exact ((identDistrib_comp_measurePreserving hmp (h_slice r).aemeasurable_fst).trans
            (h_slice r)).trans
            (identDistrib_comp_measurePreserving hmp (h_slice r).aemeasurable_snd).symm
        have h_mat_law : IdentDistrib
            (fun (ω : Fin s → Ω) (r : Fin s) ↦ V_ε r (ω r))
            (fun (ω : Fin s → Ω) (r : Fin s) ↦ V_0 r (ω r))
            (Measure.pi fun _ : Fin s ↦ μ) (Measure.pi fun _ : Fin s ↦ μ) :=
          IdentDistrib.pi h_slice_pi
            (iIndepFun_pi fun r ↦ (h_slice r).aemeasurable_fst)
            (iIndepFun_pi fun r ↦ (h_slice r).aemeasurable_snd)
        let G_dec : (Fin s → Fin n → ℝ) → ℝ := fun M ↦
          ∑ i : Fin s → Fin n, symmChaosCoeff a i * ∏ r : Fin s, M r (i r)
        have hG_meas : Measurable G_dec :=
          Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
            (Finset.measurable_prod _ fun r _ ↦
              (measurable_pi_apply (i r)).comp (measurable_pi_apply r))
        exact h_mat_law.comp hG_meas
      rw [h_filter_eq, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
      calc
        ENNReal.ofReal (((2 : ℝ) ^ s)⁻¹) *
            eLpNorm (∑ ε : Fin s → Bool, F_γε ε) (ENNReal.ofReal q)
              (Measure.pi fun _ : Fin s ↦ μ)
            ≤ ENNReal.ofReal (((2 : ℝ) ^ s)⁻¹) *
                ∑ ε : Fin s → Bool,
                  eLpNorm (F_γε ε) (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) := by
          gcongr
          exact eLpNorm_sum_le hq_one
        _ = eLpNorm (decoupledChaos a ξ') (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) := by
          simp_rw [fun ε ↦ (h_F_ident ε).eLpNorm_eq (ENNReal.ofReal q), Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          have h_cast : ((2 ^ s : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ s) := by
            simp [ENNReal.ofReal_pow]
          rw [h_cast, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (pow_ne_zero s two_ne_zero), ENNReal.ofReal_one, one_mul]
  rw [h_diag_eq]
  have h_smul_diag : (fun x ↦ ((s : ℝ) ^ s / (s : ℝ) ^ n) * ∑ γ : Fin n → Fin s, B_diag γ x) =
      (((s : ℝ) ^ s / (s : ℝ) ^ n) : ℝ) • ∑ γ : Fin n → Fin s, B_diag γ := by
    ext x; simp [Pi.smul_apply, Finset.sum_apply]
  rw [h_smul_diag, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
  calc
    ENNReal.ofReal ((s : ℝ) ^ s / (s : ℝ) ^ n) *
        eLpNorm (∑ γ : Fin n → Fin s, B_diag γ) (ENNReal.ofReal q) μ
        ≤ ENNReal.ofReal ((s : ℝ) ^ s / (s : ℝ) ^ n) *
            ∑ γ : Fin n → Fin s, eLpNorm (B_diag γ) (ENNReal.ofReal q) μ := by
      gcongr
      exact eLpNorm_sum_le hq_one
    _ ≤ ENNReal.ofReal ((s : ℝ) ^ s / (s : ℝ) ^ n) *
          ∑ _γ : Fin n → Fin s,
            eLpNorm (decoupledChaos a ξ') (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) := by
      gcongr with γ _
      rw [h_B_law γ]
      exact h_B_le γ
    _ = ENNReal.ofReal ((s : ℝ) ^ s) *
          eLpNorm (decoupledChaos a ξ') (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      have h_cast : ((s ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((s : ℝ) ^ n) := by
        simp [ENNReal.ofReal_pow]
      rw [h_cast, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        div_mul_cancel₀ _ hsn_pos.ne']

/-- **Lower decoupling inequality** (Kwapień–de la Peña): for `1 ≤ s`, `1 ≤ q`, and mutually
independent symmetric random variables `ξ : Fin n → Ω → ℝ` in $\mathcal{L}^q(\mu)$,
`‖decoupledChaos a ξ‖_{L^q(μ^⊗s)} ≤ (s^s / s!) * ‖strictMonoChaos a ξ‖_{L^q(μ)}`. -/
theorem eLpNorm_decoupledChaos_le_strictMonoChaos {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (a : (Fin s → Fin n) → ℝ) {ξ : Fin n → Ω → ℝ}
    (h_indep : iIndepFun ξ μ) (h_symm : ∀ k, IdentDistrib (ξ k) (-ξ k) μ μ)
    (h_lp : ∀ k, MemLp (ξ k) (ENNReal.ofReal q) μ) :
    eLpNorm (decoupledChaos a ξ) (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) ≤
      ENNReal.ofReal ((s : ℝ) ^ s / (Nat.factorial s : ℝ)) *
        eLpNorm (strictMonoChaos a ξ) (ENNReal.ofReal q) μ := by
  let ξ' : Fin n → Ω → ℝ := fun k ↦ (h_lp k).aestronglyMeasurable.aemeasurable.mk (ξ k)
  have hξ'_meas : ∀ k, Measurable (ξ' k) :=
    fun k ↦ (h_lp k).aestronglyMeasurable.aemeasurable.measurable_mk
  have hξ'_ae : ∀ k, ξ k =ᵐ[μ] ξ' k :=
    fun k ↦ (h_lp k).aestronglyMeasurable.aemeasurable.ae_eq_mk
  have h_indep' : iIndepFun ξ' μ := h_indep.congr hξ'_ae
  have h_symm' : ∀ k, IdentDistrib (ξ' k) (-ξ' k) μ μ := fun k ↦ by
    have h1 : IdentDistrib (ξ' k) (ξ k) μ μ :=
      IdentDistrib.of_ae_eq (hξ'_meas k).aemeasurable (hξ'_ae k).symm
    have h2 : IdentDistrib (-ξ k) (-ξ' k) μ μ :=
      IdentDistrib.of_ae_eq (h_symm k).aemeasurable_snd (Filter.EventuallyEq.neg (hξ'_ae k))
    exact (h1.trans (h_symm k)).trans h2
  rw [eLpNorm_congr_ae (decoupledChaos_congr_ae a hξ'_ae),
    eLpNorm_congr_ae (strictMonoChaos_congr_ae a hξ'_ae)]
  have hq_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn_pos : (0 : ℝ) < (s : ℝ) ^ n := pow_pos hs_pos n
  have hfac_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  let T : (Fin n → Fin s) × (Fin s → Bool) → (Fin s → Ω) → ℝ := fun ⟨γ, ε⟩ ω ↦
    (∏ r : Fin s, boolSign (ε r)) *
      strictMonoChaos a (fun j (w : Fin s → Ω) ↦ boolSign (ε (γ j)) * ξ' j (w (γ j))) ω
  have h_dec_eq :
      decoupledChaos a ξ' =
        (((s : ℝ) ^ s / ((Nat.factorial s : ℝ) * (s : ℝ) ^ n * (2 : ℝ) ^ s)) : ℝ) •
          ∑ p : (Fin n → Fin s) × (Fin s → Bool), T p := by
    ext ω
    rw [decoupledChaos_apply, sum_symmChaosCoeff_eq_coloring_sum hs a (fun r j ↦ ξ' j (ω r))]
    have h_block : ∀ γ : Fin n → Fin s,
        (∑ i ∈ Finset.univ.filter (fun i : Fin s → Fin n ↦ ∀ r : Fin s, γ (i r) = r),
          symmChaosCoeff a i * ∏ r : Fin s, ξ' (i r) (ω r)) =
        ((Nat.factorial s : ℝ))⁻¹ * (((2 : ℝ) ^ s)⁻¹ * ∑ ε : Fin s → Bool, T (γ, ε) ω) :=
      fun γ ↦ by
        rw [← factorial_mul_coloring_block_eq_polarization a ξ' γ ω, ← mul_assoc,
          inv_mul_cancel₀ hfac_pos.ne', one_mul]
    simp_rw [h_block, ← Finset.mul_sum]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Fintype.sum_prod_type]
    field_simp [hfac_pos.ne', hsn_pos.ne', (pow_ne_zero s two_ne_zero)]
  have hT_norm : ∀ p : (Fin n → Fin s) × (Fin s → Bool),
      eLpNorm (T p) (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) =
        eLpNorm (strictMonoChaos a ξ') (ENNReal.ofReal q) μ := fun ⟨γ, ε⟩ ↦ by
    have h_unit : ‖(∏ r : Fin s, boolSign (ε r) : ℝ)‖ₑ = 1 := by
      rw [← ofReal_norm, Real.norm_eq_abs, Finset.abs_prod]
      simp
    have h_smul_T : T (γ, ε) =
        (∏ r : Fin s, boolSign (ε r)) •
          strictMonoChaos a (fun j (w : Fin s → Ω) ↦ boolSign (ε (γ j)) * ξ' j (w (γ j))) := rfl
    rw [h_smul_T, eLpNorm_const_smul, h_unit, one_mul]
    have h_vec := identDistrib_colored_sign_pi hξ'_meas h_indep' h_symm' γ
      (η := fun j ↦ boolSign (ε (γ j)))
      (fun j ↦ boolSign_eq_one_or_neg_one (ε (γ j)))
    let P_chaos : (Fin n → ℝ) → ℝ := fun v ↦
      ∑ k ∈ Finset.univ.filter StrictMono, a k * ∏ r : Fin s, v (k r)
    have hP_meas : Measurable P_chaos :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        (Finset.measurable_prod _ fun r _ ↦ measurable_pi_apply (k r))
    have h_comp := h_vec.comp hP_meas
    change eLpNorm (P_chaos ∘ fun ω j ↦ boolSign (ε (γ j)) * ξ' j (ω (γ j)))
        (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) =
      eLpNorm (P_chaos ∘ fun x j ↦ ξ' j x) (ENNReal.ofReal q) μ
    exact h_comp.eLpNorm_eq (ENNReal.ofReal q)
  rw [h_dec_eq, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
  calc
    ENNReal.ofReal ((s : ℝ) ^ s / ((Nat.factorial s : ℝ) * (s : ℝ) ^ n * (2 : ℝ) ^ s)) *
        eLpNorm (∑ p : (Fin n → Fin s) × (Fin s → Bool), T p) (ENNReal.ofReal q)
          (Measure.pi fun _ : Fin s ↦ μ)
        ≤ ENNReal.ofReal ((s : ℝ) ^ s / ((Nat.factorial s : ℝ) * (s : ℝ) ^ n * (2 : ℝ) ^ s)) *
            ∑ p : (Fin n → Fin s) × (Fin s → Bool),
              eLpNorm (T p) (ENNReal.ofReal q) (Measure.pi fun _ : Fin s ↦ μ) := by
      gcongr
      exact eLpNorm_sum_le hq_one
    _ = ENNReal.ofReal ((s : ℝ) ^ s / (Nat.factorial s : ℝ)) *
          eLpNorm (strictMonoChaos a ξ') (ENNReal.ofReal q) μ := by
      simp_rw [hT_norm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      have h_card_cast : ((s ^ n * 2 ^ s : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal ((s : ℝ) ^ n * (2 : ℝ) ^ s) := by
        push_cast
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow zero_le_two]
        simp
      rw [h_card_cast, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp [hfac_pos.ne', hsn_pos.ne', (pow_ne_zero s two_ne_zero)]

end DecouplingInequalities

section KwapienWoyczynski

/-- **Kwapień–Woyczyński homogeneous multilinear chaos moment comparison** (`eLpNorm` form,
Theorem 6.5.1): for `1 ≤ s`, `1 ≤ q₂ ≤ q₁`, and mutually independent symmetric random variables
`ξ : Fin n → Ω → ℝ` in $\mathcal{L}^{q_2}(\mu)$, a linear $L^{q_2} \to L^{q_1}$ norm comparison with
constant `κ` lifts to degree-$s$ homogeneous chaos with constant `kwapienChaosConst s * κ ^ s`. -/
theorem eLpNorm_strictMonoChaos_le_of_linear {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q₁ q₂ κ : ℝ}
    (hs : 1 ≤ s) (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁)
    {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ)
    (h_symm : ∀ k, IdentDistrib (ξ k) (-ξ k) μ μ)
    (h_lp₂ : ∀ k, MemLp (ξ k) (ENNReal.ofReal q₂) μ)
    (h_lin : ∀ b : Fin n → ℝ,
      eLpNorm (fun ω ↦ ∑ k : Fin n, b k * ξ k ω) (ENNReal.ofReal q₁) μ ≤
        ENNReal.ofReal κ *
          eLpNorm (fun ω ↦ ∑ k : Fin n, b k * ξ k ω) (ENNReal.ofReal q₂) μ)
    (a : (Fin s → Fin n) → ℝ) :
    eLpNorm (strictMonoChaos a ξ) (ENNReal.ofReal q₁) μ ≤
      ENNReal.ofReal (kwapienChaosConst s * κ ^ s) *
        eLpNorm (strictMonoChaos a ξ) (ENNReal.ofReal q₂) μ := by
  classical
  by_cases h_all_zero : ∀ k : Fin n, ξ k =ᵐ[μ] 0
  · have h_chaos_zero : strictMonoChaos a ξ =ᵐ[μ] 0 := by
      have hr0 : Fin s := ⟨0, hs⟩
      filter_upwards [ae_all_iff.mpr h_all_zero] with ω hω
      rw [strictMonoChaos_apply]
      refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
      exact Finset.prod_eq_zero (Finset.mem_univ hr0) (hω (k hr0))
    rw [eLpNorm_congr_ae h_chaos_zero, eLpNorm_zero]
    exact zero_le
  · push Not at h_all_zero
    obtain ⟨k₀, hk₀⟩ := h_all_zero
    have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
    have hq₁_ge_one : 1 ≤ q₁ := hq₂.trans hq
    have h_single_fn : ∀ j : Fin n,
        (fun ω ↦ ∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * ξ k ω) = ξ j := fun j ↦ by
      ext ω
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hk₀_pos : 0 < eLpNorm (ξ k₀) (ENNReal.ofReal q₂) μ := by
      rw [pos_iff_ne_zero]
      intro h0
      exact hk₀ ((eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr hq₂_pos)).mp h0)
    have hk₀_le :
        eLpNorm (ξ k₀) (ENNReal.ofReal q₂) μ ≤
          ENNReal.ofReal κ * eLpNorm (ξ k₀) (ENNReal.ofReal q₂) μ := by
      calc
        eLpNorm (ξ k₀) (ENNReal.ofReal q₂) μ
            ≤ eLpNorm (ξ k₀) (ENNReal.ofReal q₁) μ :=
          eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq)
        _ ≤ ENNReal.ofReal κ * eLpNorm (ξ k₀) (ENNReal.ofReal q₂) μ := by
          simpa [h_single_fn k₀] using h_lin (Pi.single k₀ 1)
    have hκ_pos : 0 < κ := by
      by_contra hκ_le
      push Not at hκ_le
      rw [ENNReal.ofReal_eq_zero.mpr hκ_le, zero_mul] at hk₀_le
      exact (not_lt_of_ge hk₀_le) hk₀_pos
    have h_lp₁ : ∀ k : Fin n, MemLp (ξ k) (ENNReal.ofReal q₁) μ := fun k ↦ by
      rw [memLp_iff]
      have h_bound : eLpNorm (ξ k) (ENNReal.ofReal q₁) μ ≤
          ENNReal.ofReal κ * eLpNorm (ξ k) (ENNReal.ofReal q₂) μ := by
        simpa [h_single_fn k] using h_lin (Pi.single k 1)
      exact h_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h_lp₂ k).eLpNorm_lt_top)
    have h_upper := eLpNorm_strictMonoChaos_le_decoupledChaos hq₁_ge_one hs a h_indep h_symm h_lp₁
    have h_tensor := eLpNorm_decoupledChaos_le_of_linear hq₂ hq hκ_pos.le a
      (fun k ↦ (h_lp₂ k).aestronglyMeasurable) h_lin
    have h_lower := eLpNorm_decoupledChaos_le_strictMonoChaos hq₂ hs a h_indep h_symm h_lp₂
    calc
      eLpNorm (strictMonoChaos a ξ) (ENNReal.ofReal q₁) μ
          ≤ ENNReal.ofReal ((s : ℝ) ^ s) *
              eLpNorm (decoupledChaos a ξ) (ENNReal.ofReal q₁) (Measure.pi fun _ : Fin s ↦ μ) :=
        h_upper
      _ ≤ ENNReal.ofReal ((s : ℝ) ^ s) *
            (ENNReal.ofReal (κ ^ s) *
              eLpNorm (decoupledChaos a ξ) (ENNReal.ofReal q₂) (Measure.pi fun _ : Fin s ↦ μ)) := by
        gcongr
      _ ≤ ENNReal.ofReal ((s : ℝ) ^ s) *
            (ENNReal.ofReal (κ ^ s) *
              (ENNReal.ofReal ((s : ℝ) ^ s / (Nat.factorial s : ℝ)) *
                eLpNorm (strictMonoChaos a ξ) (ENNReal.ofReal q₂) μ)) := by
        gcongr
      _ = ENNReal.ofReal (((s : ℝ) ^ (2 * s) / (Nat.factorial s : ℝ)) * κ ^ s) *
            eLpNorm (strictMonoChaos a ξ) (ENNReal.ofReal q₂) μ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [two_mul, pow_add]; ring
      _ ≤ ENNReal.ofReal (kwapienChaosConst s * κ ^ s) *
            eLpNorm (strictMonoChaos a ξ) (ENNReal.ofReal q₂) μ := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hκ_pos.le s)

/-- **Kwapień–Woyczyński homogeneous multilinear chaos moment comparison** (real Bochner integral
form, Theorem 6.5.1): for `1 ≤ s`, `1 ≤ q₂ ≤ q₁`, and mutually independent symmetric random
variables `ξ : Fin n → Ω → ℝ` in $\mathcal{L}^{q_1}(\mu)$, a linear $L^{q_2} \to L^{q_1}$ moment
comparison with constant `κ` lifts to degree-$s$ homogeneous chaos with constant
`kwapienChaosConst s * κ ^ s`. -/
theorem rpow_integral_strictMonoChaos_le_of_linear {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q₁ q₂ κ : ℝ}
    (hs : 1 ≤ s) (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁)
    {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ)
    (h_symm : ∀ k, IdentDistrib (ξ k) (-ξ k) μ μ)
    (h_lp₁ : ∀ k, MemLp (ξ k) (ENNReal.ofReal q₁) μ)
    (h_lin : ∀ b : Fin n → ℝ,
      (∫ ω, |∑ k : Fin n, b k * ξ k ω| ^ q₁ ∂μ) ^ (1 / q₁) ≤
        κ * (∫ ω, |∑ k : Fin n, b k * ξ k ω| ^ q₂ ∂μ) ^ (1 / q₂))
    (a : (Fin s → Fin n) → ℝ) :
    (∫ ω, |strictMonoChaos a ξ ω| ^ q₁ ∂μ) ^ (1 / q₁) ≤
      kwapienChaosConst s * κ ^ s *
        (∫ ω, |strictMonoChaos a ξ ω| ^ q₂ ∂μ) ^ (1 / q₂) := by
  classical
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  have hq₁_pos : 0 < q₁ := hq₂_pos.trans_le hq
  have h_lp₂ : ∀ k, MemLp (ξ k) (ENNReal.ofReal q₂) μ :=
    fun k ↦ (h_lp₁ k).mono_exponent (ENNReal.ofReal_le_ofReal hq)
  by_cases h_all_zero : ∀ k : Fin n, ξ k =ᵐ[μ] 0
  · have h_chaos_zero : ∀ᵐ ω ∂μ, strictMonoChaos a ξ ω = 0 := by
      have hr0 : Fin s := ⟨0, hs⟩
      filter_upwards [ae_all_iff.mpr h_all_zero] with ω hω
      rw [strictMonoChaos_apply]
      refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
      exact Finset.prod_eq_zero (Finset.mem_univ hr0) (hω (k hr0))
    have h_int1 : (∫ ω, |strictMonoChaos a ξ ω| ^ q₁ ∂μ) = 0 :=
      integral_eq_zero_of_ae (h_chaos_zero.mono fun ω hω ↦ by
        change |strictMonoChaos a ξ ω| ^ q₁ = 0
        rw [hω, abs_zero, Real.zero_rpow hq₁_pos.ne'])
    have h_int2 : (∫ ω, |strictMonoChaos a ξ ω| ^ q₂ ∂μ) = 0 :=
      integral_eq_zero_of_ae (h_chaos_zero.mono fun ω hω ↦ by
        change |strictMonoChaos a ξ ω| ^ q₂ = 0
        rw [hω, abs_zero, Real.zero_rpow hq₂_pos.ne'])
    rw [h_int1, h_int2, Real.zero_rpow (one_div_ne_zero hq₁_pos.ne'),
      Real.zero_rpow (one_div_ne_zero hq₂_pos.ne'), mul_zero]
  · push Not at h_all_zero
    obtain ⟨k₀, hk₀⟩ := h_all_zero
    have h_single_fn : ∀ j : Fin n,
        (fun ω ↦ ∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * ξ k ω) = ξ j := fun j ↦ by
      ext ω
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hk₀_int2_pos : 0 < (∫ ω, |ξ k₀ ω| ^ q₂ ∂μ) ^ (1 / q₂) := by
      have h_eq := (h_lp₂ k₀).eLpNorm_eq_integral_rpow_norm
        (ENNReal.ofReal_ne_zero_iff.mpr hq₂_pos) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hq₂_pos.le] at h_eq
      simp only [Real.norm_eq_abs, ← one_div] at h_eq
      have h_pos : 0 < eLpNorm (ξ k₀) (ENNReal.ofReal q₂) μ := by
        rw [pos_iff_ne_zero]
        intro h0
        exact hk₀ ((eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr hq₂_pos)).mp h0)
      rw [h_eq] at h_pos
      exact ENNReal.ofReal_pos.mp h_pos
    have hκ_nonneg : 0 ≤ κ := by
      have h_test := h_lin (Pi.single k₀ 1)
      have h_lhs_eq : (∫ ω, |∑ k : Fin n, (Pi.single k₀ (1 : ℝ) : Fin n → ℝ) k * ξ k ω| ^ q₁ ∂μ) =
          ∫ ω, |ξ k₀ ω| ^ q₁ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        change |∑ k : Fin n, (Pi.single k₀ (1 : ℝ) : Fin n → ℝ) k * ξ k ω| ^ q₁ = |ξ k₀ ω| ^ q₁
        rw [congrFun (h_single_fn k₀) ω]
      have h_rhs_eq : (∫ ω, |∑ k : Fin n, (Pi.single k₀ (1 : ℝ) : Fin n → ℝ) k * ξ k ω| ^ q₂ ∂μ) =
          ∫ ω, |ξ k₀ ω| ^ q₂ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        change |∑ k : Fin n, (Pi.single k₀ (1 : ℝ) : Fin n → ℝ) k * ξ k ω| ^ q₂ = |ξ k₀ ω| ^ q₂
        rw [congrFun (h_single_fn k₀) ω]
      rw [h_lhs_eq, h_rhs_eq] at h_test
      have h_lhs_nn : 0 ≤ (∫ ω, |ξ k₀ ω| ^ q₁ ∂μ) ^ (1 / q₁) :=
        Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
      exact nonneg_of_mul_nonneg_left (h_lhs_nn.trans h_test) hk₀_int2_pos
    have h_lin_eLp : ∀ b : Fin n → ℝ,
        eLpNorm (fun ω ↦ ∑ k : Fin n, b k * ξ k ω) (ENNReal.ofReal q₁) μ ≤
          ENNReal.ofReal κ *
            eLpNorm (fun ω ↦ ∑ k : Fin n, b k * ξ k ω) (ENNReal.ofReal q₂) μ := fun b ↦ by
      have hS1 : MemLp (fun ω ↦ ∑ k : Fin n, b k * ξ k ω) (ENNReal.ofReal q₁) μ :=
        memLp_finsetSum _ fun k _ ↦ (h_lp₁ k).const_mul (b k)
      have hS2 : MemLp (fun ω ↦ ∑ k : Fin n, b k * ξ k ω) (ENNReal.ofReal q₂) μ :=
        memLp_finsetSum _ fun k _ ↦ (h_lp₂ k).const_mul (b k)
      rw [hS1.eLpNorm_eq_integral_rpow_norm
          (ENNReal.ofReal_ne_zero_iff.mpr hq₁_pos) ENNReal.ofReal_ne_top,
        hS2.eLpNorm_eq_integral_rpow_norm
          (ENNReal.ofReal_ne_zero_iff.mpr hq₂_pos) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq₁_pos.le, ENNReal.toReal_ofReal hq₂_pos.le,
        ← ENNReal.ofReal_mul hκ_nonneg]
      simp only [Real.norm_eq_abs, ← one_div]
      exact ENNReal.ofReal_le_ofReal (h_lin b)
    have h_chaos_eLp :=
      eLpNorm_strictMonoChaos_le_of_linear hs hq₂ hq h_indep h_symm h_lp₂ h_lin_eLp a
    have hC1 : MemLp (strictMonoChaos a ξ) (ENNReal.ofReal q₁) μ :=
      memLp_strictMonoChaos a h_indep h_lp₁
    have hC2 : MemLp (strictMonoChaos a ξ) (ENNReal.ofReal q₂) μ :=
      memLp_strictMonoChaos a h_indep h_lp₂
    rw [hC1.eLpNorm_eq_integral_rpow_norm
        (ENNReal.ofReal_ne_zero_iff.mpr hq₁_pos) ENNReal.ofReal_ne_top,
      hC2.eLpNorm_eq_integral_rpow_norm
        (ENNReal.ofReal_ne_zero_iff.mpr hq₂_pos) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq₁_pos.le, ENNReal.toReal_ofReal hq₂_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg (kwapienChaosConst_pos s).le (pow_nonneg hκ_nonneg s))]
      at h_chaos_eLp
    simp only [Real.norm_eq_abs, ← one_div] at h_chaos_eLp
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (kwapienChaosConst_pos s).le (pow_nonneg hκ_nonneg s))
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))).mp
      h_chaos_eLp

/-- Hypercontractive $L^2 \to L^q$ ($q \ge 2$) moment bound for homogeneous degree-$s$ chaos of
mutually independent symmetric random variables satisfying $|\xi_k| \le M \|\xi_k\|_{L^2}$ a.e. -/
theorem rpow_integral_strictMonoChaos_le_subgaussian {n s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q M : ℝ}
    (hs : 1 ≤ s) (hq : 2 ≤ q) (hM : 0 ≤ M)
    {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ μ)
    (h_symm : ∀ k, IdentDistrib (ξ k) (-ξ k) μ μ)
    (h_l2 : ∀ k, MemLp (ξ k) 2 μ)
    (h_bdd : ∀ k, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M * Real.sqrt (∫ x, (ξ k x) ^ 2 ∂μ))
    (a : (Fin s → Fin n) → ℝ) :
    (∫ ω, |strictMonoChaos a ξ ω| ^ q ∂μ) ^ (1 / q) ≤
      kwapienChaosConst s * (subgaussianLinearConst q M) ^ s *
        (∫ ω, |strictMonoChaos a ξ ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  have h_zero : ∀ k, ∫ ω, ξ k ω ∂μ = 0 := fun k ↦ by
    have h_eq := (h_symm k).integral_eq
    simp only [Pi.neg_apply, integral_neg] at h_eq
    linarith
  have h_lp_q : ∀ k : Fin n, MemLp (ξ k) (ENNReal.ofReal q) μ := fun k ↦ by
    have h_top : MemLp (ξ k) ∞ μ :=
      memLp_top_of_bound (h_l2 k).aestronglyMeasurable (M * Real.sqrt (∫ x, (ξ k x) ^ 2 ∂μ))
        (by simpa [Real.norm_eq_abs] using h_bdd k)
    exact h_top.mono_exponent le_top
  refine rpow_integral_strictMonoChaos_le_of_linear hs (by norm_num) hq h_indep h_symm h_lp_q
    (fun b ↦ ?_) a
  exact rpow_integral_sum_mul_le_subgaussianLinearConst hq hM h_indep h_l2 h_zero h_bdd b

end KwapienWoyczynski

section BenchmarksAndSharpness

private noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2 : ℝ)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def uniformBoolMeasure : Measure Bool := uniformBoolPMF.toMeasure

private instance : IsProbabilityMeasure uniformBoolMeasure := by
  dsimp [uniformBoolMeasure]; infer_instance

private lemma identDistrib_boolSign_neg :
    IdentDistrib boolSign (-boolSign) uniformBoolMeasure uniformBoolMeasure := by
  refine ⟨(measurable_of_countable _).aemeasurable, (measurable_of_countable _).aemeasurable, ?_⟩
  have hnot_mp : MeasurePreserving Bool.not uniformBoolMeasure uniformBoolMeasure := by
    refine ⟨measurable_of_countable _, ?_⟩
    ext S hS
    rw [Measure.map_apply (measurable_of_countable _) hS, uniformBoolMeasure,
      PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have h1 : (Bool.not ⁻¹' S).indicator uniformBoolPMF true =
        S.indicator uniformBoolPMF false := by
      by_cases hf : false ∈ S <;> simp [hf, uniformBoolPMF]
    have h2 : (Bool.not ⁻¹' S).indicator uniformBoolPMF false =
        S.indicator uniformBoolPMF true := by
      by_cases ht : true ∈ S <;> simp [ht, uniformBoolPMF]
    rw [h1, h2, add_comm]
  have hcomp : (-boolSign) = boolSign ∘ Bool.not := by ext b; cases b <;> simp [boolSign]
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    hnot_mp.map_eq]

private lemma strictMonoChaos_fin2_eq {Ω : Type*} (ξ : Fin 2 → Ω → ℝ) (ω : Ω) :
    strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω = ξ 0 ω * ξ 1 ω := by
  rw [strictMonoChaos_apply]
  have h_filter : (Finset.univ.filter (StrictMono : (Fin 2 → Fin 2) → Prop)) = {id} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk.symm ▸ strictMono_id⟩
    have h01 : (k 0 : ℕ) < (k 1 : ℕ) := hk (by decide : (0 : Fin 2) < 1)
    have hk0_lt : (k 0 : ℕ) < 2 := (k 0).isLt
    have hk1_lt : (k 1 : ℕ) < 2 := (k 1).isLt
    ext r
    fin_cases r <;> simp <;> omega
  rw [h_filter, Finset.sum_singleton, one_mul, Fin.prod_univ_two]
  rfl

/-- **Positive nontrivial benchmark**: on `Fin 2 → Bool` equipped with its uniform product
probability measure, the two Rademacher coordinate signs `ξ k ω = if ω k then 1 else -1` are
mutually independent, symmetric, satisfy the sharp linear Khintchine bound
`‖b₀ ξ₀ + b₁ ξ₁‖₄ ≤ 3^(1/4) ‖b₀ ξ₀ + b₁ ξ₁‖₂`, and their degree-`2` chaos `strictMonoChaos 1 ξ`
has strictly positive unit `L²` and `L⁴` norms (`‖ξ₀ ξ₁‖₄ = ‖ξ₀ ξ₁‖₂ = 1 > 0`) strictly below the
Kwapień–Woyczyński upper bound `kwapienChaosConst 2 * (3^(1/4))^2`. -/
private theorem quadratic_rademacher_chaos_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (ξ : Fin 2 → (Fin 2 → Bool) → ℝ),
      iIndepFun ξ μ ∧
      (∀ k, IdentDistrib (ξ k) (-ξ k) μ μ) ∧
      (∀ k, MemLp (ξ k) (ENNReal.ofReal 4) μ) ∧
      (∀ b : Fin 2 → ℝ,
        (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) ≤
          (3 : ℝ) ^ (1 / (4 : ℝ)) *
            (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ∧
      (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (2 : ℝ) ∂μ) ^
          (1 / (2 : ℝ)) = 1 ∧
      (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (4 : ℝ) ∂μ) ^
          (1 / (4 : ℝ)) = 1 ∧
      (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (4 : ℝ) ∂μ) ^
          (1 / (4 : ℝ)) <
        kwapienChaosConst 2 * ((3 : ℝ) ^ (1 / (4 : ℝ))) ^ 2 *
          (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (2 : ℝ) ∂μ) ^
            (1 / (2 : ℝ)) := by
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ uniformBoolMeasure)
  let ξ : Fin 2 → (Fin 2 → Bool) → ℝ := fun k ω ↦ boolSign (ω k)
  have hξ_meas : ∀ k : Fin 2, Measurable (ξ k) :=
    fun k ↦ (measurable_of_countable boolSign).comp (measurable_pi_apply k)
  have h_indep : iIndepFun ξ μ :=
    iIndepFun_pi fun _ ↦ (measurable_of_countable boolSign).aemeasurable
  have h_symm : ∀ k : Fin 2, IdentDistrib (ξ k) (-ξ k) μ μ := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ uniformBoolMeasure) k
    exact ((identDistrib_comp_measurePreserving hmp
        (measurable_of_countable boolSign).aemeasurable).trans
      identDistrib_boolSign_neg).trans
      (identDistrib_comp_measurePreserving hmp
        (measurable_of_countable (-boolSign)).aemeasurable).symm
  have h_lp4 : ∀ k : Fin 2, MemLp (ξ k) (ENNReal.ofReal 4) μ := fun k ↦
    (memLp_top_of_bound (hξ_meas k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by simp [ξ, Real.norm_eq_abs])).mono_exponent le_top
  have h_mean0 : ∀ k : Fin 2, ∫ ω, ξ k ω ∂μ = 0 := fun k ↦ by
    have heq := (h_symm k).integral_eq
    simp only [Pi.neg_apply, integral_neg] at heq; linarith
  have h_sq1 : ∀ (k : Fin 2) (ω : Fin 2 → Bool), (ξ k ω) ^ 2 = 1 := fun k ω ↦ by
    simp [sq, ξ]
  have h_prod_zero : ∫ ω, ξ 0 ω * ξ 1 ω ∂μ = 0 := by
    have hind01 : IndepFun (ξ 0) (ξ 1) μ := h_indep.indepFun (by decide : (0 : Fin 2) ≠ 1)
    rw [hind01.integral_fun_mul_eq_mul_integral
      (hξ_meas 0).aestronglyMeasurable (hξ_meas 1).aestronglyMeasurable, h_mean0 0, zero_mul]
  have h_chaos_abs : ∀ ω : Fin 2 → Bool,
      |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| = 1 := fun ω ↦ by
    rw [strictMonoChaos_fin2_eq, abs_mul]; simp [ξ]
  have h_norm2 :
      (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (2 : ℝ) ∂μ) ^
        (1 / (2 : ℝ)) = 1 := by simp_rw [h_chaos_abs]; simp
  have h_norm4 :
      (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (4 : ℝ) ∂μ) ^
        (1 / (4 : ℝ)) = 1 := by simp_rw [h_chaos_abs]; simp
  refine ⟨μ, inferInstance, ξ, h_indep, h_symm, h_lp4, ?_, h_norm2, h_norm4, ?_⟩
  · intro b
    have h_int2 : (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) ∂μ) = (b 0) ^ 2 + (b 1) ^ 2 := by
      have h_pt : ∀ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) =
          ((b 0) ^ 2 + (b 1) ^ 2) + (2 * b 0 * b 1) * (ξ 0 ω * ξ 1 ω) := fun ω ↦ by
        rw [Real.rpow_two, sq_abs, Fin.sum_univ_two]
        have hs0 := h_sq1 0 ω; have hs1 := h_sq1 1 ω
        linear_combination (b 0) ^ 2 * hs0 + (b 1) ^ 2 * hs1
      simp_rw [h_pt]
      rw [integral_add (integrable_const _) (.of_finite), integral_const_mul, h_prod_zero]; simp
    have h_int4 : (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) ∂μ) ≤
        3 * ((b 0) ^ 2 + (b 1) ^ 2) ^ 2 := by
      have h_pt : ∀ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) =
          ((b 0) ^ 4 + 6 * (b 0) ^ 2 * (b 1) ^ 2 + (b 1) ^ 4) +
            (4 * (b 0) ^ 3 * b 1 + 4 * b 0 * (b 1) ^ 3) * (ξ 0 ω * ξ 1 ω) := fun ω ↦ by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Fin.sum_univ_two]
        have hsq := sq_abs (b 0 * ξ 0 ω + b 1 * ξ 1 ω)
        have h4 : |b 0 * ξ 0 ω + b 1 * ξ 1 ω| ^ 4 = (b 0 * ξ 0 ω + b 1 * ξ 1 ω) ^ 4 := by
          linear_combination (|b 0 * ξ 0 ω + b 1 * ξ 1 ω| ^ 2 + (b 0 * ξ 0 ω + b 1 * ξ 1 ω) ^ 2) *
            hsq
        rw [h4]
        have hs0 := h_sq1 0 ω; have hs1 := h_sq1 1 ω
        linear_combination
          ((b 0) ^ 4 * ((ξ 0 ω) ^ 2 + 1) + 6 * (b 0) ^ 2 * (b 1) ^ 2 * (ξ 1 ω) ^ 2 +
            4 * (b 0) ^ 3 * b 1 * ξ 0 ω * ξ 1 ω) * hs0 +
          ((b 1) ^ 4 * ((ξ 1 ω) ^ 2 + 1) + 6 * (b 0) ^ 2 * (b 1) ^ 2 +
            4 * b 0 * (b 1) ^ 3 * ξ 0 ω * ξ 1 ω) * hs1
      simp_rw [h_pt]
      rw [integral_add (integrable_const _) (.of_finite), integral_const_mul, h_prod_zero]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
      nlinarith [sq_nonneg ((b 0) ^ 2), sq_nonneg ((b 1) ^ 2)]
    have h_nn4 : 0 ≤ ∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have h_sum_sq_nn : 0 ≤ (b 0) ^ 2 + (b 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ))
          ≤ (3 * ((b 0) ^ 2 + (b 1) ^ 2) ^ 2) ^ (1 / (4 : ℝ)) :=
        Real.rpow_le_rpow h_nn4 h_int4 (by positivity)
      _ = (3 : ℝ) ^ (1 / (4 : ℝ)) * (((b 0) ^ 2 + (b 1) ^ 2) ^ 2) ^ (1 / (4 : ℝ)) :=
        Real.mul_rpow (by norm_num) (sq_nonneg _)
      _ = (3 : ℝ) ^ (1 / (4 : ℝ)) * ((b 0) ^ 2 + (b 1) ^ 2) ^ (1 / (2 : ℝ)) := by
        congr 1
        rw [← Real.rpow_natCast ((b 0) ^ 2 + (b 1) ^ 2) 2, ← Real.rpow_mul h_sum_sq_nn]
        norm_num
      _ = (3 : ℝ) ^ (1 / (4 : ℝ)) *
            (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by rw [h_int2]
  · rw [h_norm4, h_norm2, mul_one]
    have h_kw2 : kwapienChaosConst 2 = 8 := by
      rw [kwapienChaosConst_def]; norm_num [Nat.factorial]
    have h_rpow_gt_one : (1 : ℝ) < ((3 : ℝ) ^ (1 / (4 : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have h12 : (1 / (4 : ℝ)) * ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [h12]
      exact Real.one_lt_rpow (by norm_num) (by positivity)
    rw [h_kw2]
    linarith

private def triVal (u : Fin 3) : ℝ :=
  if u = 0 then -1 else if u = 2 then 1 else 0

private def triNeg (u : Fin 3) : Fin 3 :=
  if u = 0 then 2 else if u = 2 then 0 else 1

private lemma triNeg_involutive : Function.Involutive triNeg := by
  intro u; fin_cases u <;> decide

private lemma triVal_triNeg (u : Fin 3) : triVal (triNeg u) = -triVal u := by
  fin_cases u <;> norm_num [triVal, triNeg]

private lemma triVal_mem_Icc (u : Fin 3) : triVal u ∈ Set.Icc (-1 : ℝ) 1 := by
  fin_cases u <;> norm_num [triVal]

private noncomputable def depQuadWeight (δ : ℝ) (ω : Fin 3 × Fin 3) : ℝ :=
  if ω.1 = 1 ∧ ω.2 = 1 then δ
  else if ω.1 = 1 ∨ ω.2 = 1 then (1 / 2 - δ) / 2
  else δ / 4

private lemma depQuadWeight_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ω : Fin 3 × Fin 3) :
    0 ≤ depQuadWeight δ ω := by
  dsimp [depQuadWeight]
  split_ifs <;> linarith

private lemma sum_depQuadWeight {δ : ℝ} :
    (∑ ω : Fin 3 × Fin 3, depQuadWeight δ ω) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, depQuadWeight]
  norm_num
  ring

private lemma sum_ennreal_depQuadWeight {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∑ ω : Fin 3 × Fin 3, ENNReal.ofReal (depQuadWeight δ ω)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ depQuadWeight_nonneg hδ0 hδ1 ω,
    sum_depQuadWeight, ENNReal.ofReal_one]

/-- **Sharpness of mutual independence**: for every constant `C > 0`, there exist a finite
probability space (concretely `Fin 3 × Fin 3`) and two real random variables `ξ₀, ξ₁` taking values
in `[-1, 1]` that are individually symmetric (`ξ_k ≍ -ξ_k`), centered (`𝔼[ξ_k] = 0`), uncorrelated
(`𝔼[ξ₀ ξ₁] = 0`), and satisfy the uniform linear hypercontractive bound
`‖b₀ ξ₀ + b₁ ξ₁‖₄ ≤ 2 ‖b₀ ξ₀ + b₁ ξ₁‖₂` for all `b₀, b₁ ∈ ℝ`, yet violate the quadratic chaos
bound with constant `C * 2 ^ 2`:
`‖strictMonoChaos 1 ξ‖₄ > C * 2 ^ 2 * ‖strictMonoChaos 1 ξ‖₂`. -/
theorem exists_symmetric_uncorrelated_quadChaos_gt (C : ℝ) (hC : 0 < C) :
    ∃ (μ : Measure (Fin 3 × Fin 3)) (_ : IsProbabilityMeasure μ)
      (ξ : Fin 2 → (Fin 3 × Fin 3) → ℝ),
      (∀ k ω, ξ k ω ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k, IdentDistrib (ξ k) (-ξ k) μ μ) ∧
      (∀ k, ∫ ω, ξ k ω ∂μ = 0) ∧
      (∫ ω, ξ 0 ω * ξ 1 ω ∂μ = 0) ∧
      (∀ b : Fin 2 → ℝ,
        (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) ≤
          2 * (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ∧
      C * (2 : ℝ) ^ 2 *
        (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (2 : ℝ) ∂μ) ^
          (1 / (2 : ℝ)) <
      (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (4 : ℝ) ∂μ) ^
        (1 / (4 : ℝ)) := by
  set δ : ℝ := min (1 / 4) (((4 * C + 1)⁻¹) ^ 4)
  have h4C1_pos : 0 < 4 * C + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (pow_pos (inv_pos.mpr h4C1_pos) 4)
  have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  let p_pmf : PMF (Fin 3 × Fin 3) :=
    PMF.ofFintype (fun ω ↦ ENNReal.ofReal (depQuadWeight δ ω))
      (sum_ennreal_depQuadWeight hδ_pos hδ_lt_half)
  let ξ : Fin 2 → (Fin 3 × Fin 3) → ℝ := fun k ω ↦ if k = 0 then triVal ω.1 else triVal ω.2
  have h_int_formula : ∀ f : (Fin 3 × Fin 3) → ℝ,
      (∫ ω, f ω ∂p_pmf.toMeasure) = ∑ ω : Fin 3 × Fin 3, depQuadWeight δ ω * f ω := fun f ↦ by
    rw [PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [p_pmf, PMF.ofFintype_apply, smul_eq_mul,
      ENNReal.toReal_ofReal (depQuadWeight_nonneg hδ_pos hδ_lt_half ω)]
  let flip₀ : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun ω ↦ (triNeg ω.1, ω.2)
  let flip₁ : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun ω ↦ (ω.1, triNeg ω.2)
  have h_flip₀_inv : Function.Involutive flip₀ := fun ⟨u, v⟩ ↦ by simp [flip₀, triNeg_involutive u]
  have h_flip₁_inv : Function.Involutive flip₁ := fun ⟨u, v⟩ ↦ by simp [flip₁, triNeg_involutive v]
  have h_w_flip₀ : ∀ ω, depQuadWeight δ (flip₀ ω) = depQuadWeight δ ω := by
    rintro ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [flip₀, triNeg, depQuadWeight]
  have h_w_flip₁ : ∀ ω, depQuadWeight δ (flip₁ ω) = depQuadWeight δ ω := by
    rintro ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [flip₁, triNeg, depQuadWeight]
  have hmp_flip₀ : MeasurePreserving flip₀ p_pmf.toMeasure p_pmf.toMeasure := by
    refine ⟨measurable_of_countable _, ?_⟩
    ext S hS
    rw [Measure.map_apply (measurable_of_countable _) hS, PMF.toMeasure_apply_fintype,
      PMF.toMeasure_apply_fintype, ← Equiv.sum_comp (h_flip₀_inv.toPerm flip₀)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Function.Involutive.coe_toPerm]
    by_cases hmem : ω ∈ S
    · have hmem' : flip₀ ω ∈ flip₀ ⁻¹' S := by simp [Set.mem_preimage, h_flip₀_inv ω, hmem]
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      simp [p_pmf, h_w_flip₀ ω]
    · have hmem' : flip₀ ω ∉ flip₀ ⁻¹' S := by simp [Set.mem_preimage, h_flip₀_inv ω, hmem]
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  have hmp_flip₁ : MeasurePreserving flip₁ p_pmf.toMeasure p_pmf.toMeasure := by
    refine ⟨measurable_of_countable _, ?_⟩
    ext S hS
    rw [Measure.map_apply (measurable_of_countable _) hS, PMF.toMeasure_apply_fintype,
      PMF.toMeasure_apply_fintype, ← Equiv.sum_comp (h_flip₁_inv.toPerm flip₁)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Function.Involutive.coe_toPerm]
    by_cases hmem : ω ∈ S
    · have hmem' : flip₁ ω ∈ flip₁ ⁻¹' S := by simp [Set.mem_preimage, h_flip₁_inv ω, hmem]
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      simp [p_pmf, h_w_flip₁ ω]
    · have hmem' : flip₁ ω ∉ flip₁ ⁻¹' S := by simp [Set.mem_preimage, h_flip₁_inv ω, hmem]
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  refine ⟨p_pmf.toMeasure, inferInstance, ξ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k ω
    dsimp [ξ]
    split_ifs
    · exact triVal_mem_Icc ω.1
    · exact triVal_mem_Icc ω.2
  · intro k
    refine ⟨(measurable_of_countable _).aemeasurable,
      (measurable_of_countable _).aemeasurable, ?_⟩
    fin_cases k
    · have h_eq : (-(ξ 0)) = ξ 0 ∘ flip₀ := by ext ⟨u, v⟩; simp [ξ, flip₀, triVal_triNeg]
      change Measure.map (ξ 0) p_pmf.toMeasure = Measure.map (-(ξ 0)) p_pmf.toMeasure
      rw [h_eq, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        hmp_flip₀.map_eq]
    · have h_eq : (-(ξ 1)) = ξ 1 ∘ flip₁ := by ext ⟨u, v⟩; simp [ξ, flip₁, triVal_triNeg]
      change Measure.map (ξ 1) p_pmf.toMeasure = Measure.map (-(ξ 1)) p_pmf.toMeasure
      rw [h_eq, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        hmp_flip₁.map_eq]
  · intro k
    rw [h_int_formula, Fintype.sum_prod_type]
    fin_cases k
    · simp only [Fin.sum_univ_three, depQuadWeight, ξ, triVal]; norm_num; ring
    · simp only [Fin.sum_univ_three, depQuadWeight, ξ, triVal]; norm_num
  · rw [h_int_formula, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, depQuadWeight, ξ, triVal]; norm_num
  · intro b
    have h_l2_val :
        (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) ∂p_pmf.toMeasure) =
          (1 / 2 : ℝ) * ((b 0) ^ 2 + (b 1) ^ 2) := by
      have h_pt : ∀ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) =
          (b 0 * ξ 0 ω + b 1 * ξ 1 ω) ^ 2 := fun ω ↦ by
        rw [Real.rpow_two, sq_abs, Fin.sum_univ_two]
      simp_rw [h_pt, h_int_formula, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, depQuadWeight, ξ, triVal]; norm_num; ring
    have h_l4_val :
        (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) ∂p_pmf.toMeasure) =
          (1 / 2 : ℝ) * ((b 0) ^ 4 + (b 1) ^ 4) + 6 * δ * (b 0) ^ 2 * (b 1) ^ 2 := by
      have h_pt : ∀ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) =
          (b 0 * ξ 0 ω + b 1 * ξ 1 ω) ^ 4 := fun ω ↦ by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Fin.sum_univ_two]
        have hsq := sq_abs (b 0 * ξ 0 ω + b 1 * ξ 1 ω)
        linear_combination (|b 0 * ξ 0 ω + b 1 * ξ 1 ω| ^ 2 + (b 0 * ξ 0 ω + b 1 * ξ 1 ω) ^ 2) * hsq
      simp_rw [h_pt, h_int_formula, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, depQuadWeight, ξ, triVal]; norm_num; ring
    have h_l4_le :
        (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) ∂p_pmf.toMeasure) ≤
          (2 : ℝ) ^ 4 * ((∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) ∂p_pmf.toMeasure)) ^ 2 := by
      rw [h_l4_val, h_l2_val]
      nlinarith [sq_nonneg ((b 0) ^ 2), sq_nonneg ((b 1) ^ 2),
        mul_nonneg (sq_nonneg (b 0)) (sq_nonneg (b 1))]
    have h_nn4 : 0 ≤ ∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) ∂p_pmf.toMeasure :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have h_nn2 : 0 ≤ ∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) ∂p_pmf.toMeasure :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc
      (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (4 : ℝ) ∂p_pmf.toMeasure) ^ (1 / (4 : ℝ))
          ≤ ((2 : ℝ) ^ 4 *
              ((∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) ∂p_pmf.toMeasure)) ^ 2) ^
              (1 / (4 : ℝ)) :=
        Real.rpow_le_rpow h_nn4 h_l4_le (by positivity)
      _ = 2 * (∫ ω, |∑ k : Fin 2, b k * ξ k ω| ^ (2 : ℝ) ∂p_pmf.toMeasure) ^ (1 / (2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h_nn2]
        norm_num
  · have h_chaos_2 :
        (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (2 : ℝ)
          ∂p_pmf.toMeasure) = δ := by
      have h_pt : ∀ ω,
          |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (2 : ℝ) =
            (ξ 0 ω * ξ 1 ω) ^ 2 := fun ω ↦ by rw [strictMonoChaos_fin2_eq, Real.rpow_two, sq_abs]
      simp_rw [h_pt, h_int_formula, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, depQuadWeight, ξ, triVal]; norm_num; ring
    have h_chaos_4 :
        (∫ ω, |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (4 : ℝ)
          ∂p_pmf.toMeasure) = δ := by
      have h_pt : ∀ ω,
          |strictMonoChaos (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) ξ ω| ^ (4 : ℝ) =
            (ξ 0 ω * ξ 1 ω) ^ 4 := fun ω ↦ by
        rw [strictMonoChaos_fin2_eq, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        have hsq := sq_abs (ξ 0 ω * ξ 1 ω)
        linear_combination (|ξ 0 ω * ξ 1 ω| ^ 2 + (ξ 0 ω * ξ 1 ω) ^ 2) * hsq
      simp_rw [h_pt, h_int_formula, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, depQuadWeight, ξ, triVal]; norm_num; ring
    rw [h_chaos_2, h_chaos_4]
    have hδ_quarter_pos : 0 < δ ^ (1 / (4 : ℝ)) := Real.rpow_pos_of_pos hδ_pos _
    have hδ_quarter_le : δ ^ (1 / (4 : ℝ)) ≤ (4 * C + 1)⁻¹ := by
      calc
        δ ^ (1 / (4 : ℝ)) ≤ (((4 * C + 1)⁻¹) ^ 4) ^ (1 / (4 : ℝ)) :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by positivity)
        _ = (4 * C + 1)⁻¹ := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (inv_nonneg.mpr h4C1_pos.le)]; norm_num
    have h_prod_lt_one : (4 * C) * δ ^ (1 / (4 : ℝ)) < 1 := by
      refine (mul_le_mul_of_nonneg_left hδ_quarter_le (by positivity)).trans_lt ?_
      rw [← div_eq_mul_inv, div_lt_one h4C1_pos]; linarith
    have h_half_eq : δ ^ (1 / (2 : ℝ)) = δ ^ (1 / (4 : ℝ)) * δ ^ (1 / (4 : ℝ)) := by
      rw [← Real.rpow_add hδ_pos]; norm_num
    rw [h_half_eq]
    have h_mul := mul_lt_mul_of_pos_right h_prod_lt_one hδ_quarter_pos
    linarith

end BenchmarksAndSharpness

end PaperLib.ProbabilityTheory
