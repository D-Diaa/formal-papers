module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Cauchy--Pexider Equations and Multiplicative Factorization

Discrete theory of the Cauchy--Pexider functional equations on `ℕ` and multiplicative rectangle
factorization on `ℕ × ℕ`:

1. **Discrete Cauchy--Pexider equations on `ℕ`**: a single discrete Pexider relation
   `n₁ (θ + s) - n₃ θ = f s` on an additive commutative group forces `n₁`, `n₃`, and `f` to be
   affine arithmetic progressions with common step `n₁ 1 - n₁ 0` (`Function.cauchyPexider_single`,
   `Function.cauchyPexider_single_commRing`, `Function.cauchyPexider_single_real`), and a coupled
   pair `n₁ (θ + s) - n₃ θ = f s` and `n₄ (σ + s) - n₂ σ = f s` over a commutative ring forces a
   common slope `q` together with the boundary balance `n₁ 0 + n₂ 0 = n₃ 0 + n₄ 0`
   (`Function.cauchyPexider_affine_system`, `Function.cauchyPexider_affine_system_iff`).
2. **Additive separation and multiplicative rectangle factorization on `ℕ × ℕ`**: a bivariate
   function `H : ℕ → ℕ → G` separates additively as `a θ + b σ` with `a 0 = 0` if and only if
   it satisfies the discrete mixed-difference / rectangle identity
   `H θ σ + H (θ + 1) (σ + 1) = H (θ + 1) σ + H θ (σ + 1)` (`Function.add_separation_iff`). For
   nowhere-vanishing `h : ℕ → ℕ → K` over a field `K`, a normalized product factorization
   `h θ σ = A θ * B σ` with `A 0 = 1` exists (and is unique) if and only if the multiplicative
   cross-ratio identity `h θ σ * h (θ + 1) (σ + 1) = h (θ + 1) σ * h θ (σ + 1)` holds everywhere
   (`Function.prod_factorization_iff`, `Function.prod_factorization_unique`), with strictly
   positive versions over strictly ordered fields and `ℝ` (`Function.prod_factorization_pos_iff`,
   `Function.exists_pos_prod_factorization_iff`).
3. **Positive and negative benchmark witnesses**: explicit affine and product witnesses together
   with quadratic, boundary-mismatch, and additive counterexamples demonstrating sharpness
   (`Function.cauchyPexider_affine_witness`, `Function.not_cauchyPexider_single_sq`,
   `Function.not_cauchyPexider_affine_system_mismatch`, `Function.prod_factorization_pos_witness`,
   `Function.not_crossRatio_add_witness`, `Function.not_exists_prod_factorization_add_witness`).

## Main declarations

- `Function.cauchyPexider_single`, `Function.cauchyPexider_single_iff`,
  `Function.cauchyPexider_single_commRing`, `Function.cauchyPexider_single_real`,
  `Function.cauchyPexider_affine_system`, `Function.cauchyPexider_affine_system_iff`:
  affine rigidity for single and coupled discrete Cauchy--Pexider functional equations on `ℕ`.
- `Function.add_separation_iff`, `Function.prod_factorization_iff`,
  `Function.prod_factorization_unique`, `Function.prod_factorization_pos_iff`,
  `Function.exists_pos_prod_factorization_iff`:
  discrete rectangle separation and multiplicative factorization criteria on `ℕ × ℕ`.
- `Function.cauchyPexider_affine_witness`, `Function.not_cauchyPexider_single_sq`,
  `Function.not_cauchyPexider_affine_system_mismatch`, `Function.prod_factorization_pos_witness`,
  `Function.not_crossRatio_add_witness`, `Function.not_exists_prod_factorization_add_witness`:
  positive and negative benchmark witnesses.
-/

@[expose] public section

namespace Function

section CauchyPexider

/-- **Single discrete Cauchy--Pexider equation on `ℕ`** in an additive commutative group `G`:
if `n₁ (θ + s) - n₃ θ = f s` for all `s, θ : ℕ`, then `n₁`, `n₃`, and `f` are arithmetic
progressions with common step `n₁ 1 - n₁ 0`. -/
theorem cauchyPexider_single {G : Type*} [AddCommGroup G] {n₁ n₃ f : ℕ → G}
    (h : ∀ s θ : ℕ, n₁ (θ + s) - n₃ θ = f s) :
    (∀ k : ℕ, n₁ k = n₁ 0 + k • (n₁ 1 - n₁ 0)) ∧
      (∀ k : ℕ, n₃ k = n₃ 0 + k • (n₁ 1 - n₁ 0)) ∧
      (∀ k : ℕ, f k = f 0 + k • (n₁ 1 - n₁ 0)) := by
  have hf0 : f 0 = n₁ 0 - n₃ 0 := by
    simpa only [add_zero] using (h 0 0).symm
  have hdiff : ∀ θ : ℕ, n₁ θ - n₃ θ = f 0 := by
    intro θ
    simpa only [add_zero] using h 0 θ
  have hstep : ∀ k : ℕ, n₁ (k + 1) - n₁ k = n₁ 1 - n₁ 0 := by
    intro k
    have hk1 : n₁ (k + 1) - n₃ k = f 1 := h 1 k
    have hk0 : n₁ k - n₃ k = f 0 := hdiff k
    have h01 : n₁ 1 - n₃ 0 = f 1 := by simpa only [zero_add] using h 1 0
    have h00 : n₁ 0 - n₃ 0 = f 0 := hdiff 0
    have hlhs : n₁ (k + 1) - n₁ k = f 1 - f 0 := by
      rw [← hk1, ← hk0]
      abel
    have hrhs : n₁ 1 - n₁ 0 = f 1 - f 0 := by
      rw [← h01, ← h00]
      abel
    exact hlhs.trans hrhs.symm
  have hn₁ : ∀ k : ℕ, n₁ k = n₁ 0 + k • (n₁ 1 - n₁ 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub := hstep k
      calc
        n₁ (k + 1) = n₁ k + (n₁ (k + 1) - n₁ k) := by abel
        _ = (n₁ 0 + k • (n₁ 1 - n₁ 0)) + (n₁ 1 - n₁ 0) := by rw [hsub, ih]
        _ = n₁ 0 + (k + 1) • (n₁ 1 - n₁ 0) := by rw [succ_nsmul, add_assoc]
  have hn₃ : ∀ k : ℕ, n₃ k = n₃ 0 + k • (n₁ 1 - n₁ 0) := by
    intro k
    have hk0 := hdiff k
    have hn1k := hn₁ k
    calc
      n₃ k = n₁ k - f 0 := by
        rw [← hk0]
        abel
      _ = (n₁ 0 + k • (n₁ 1 - n₁ 0)) - (n₁ 0 - n₃ 0) := by rw [hn1k, hf0]
      _ = n₃ 0 + k • (n₁ 1 - n₁ 0) := by abel
  have hf : ∀ k : ℕ, f k = f 0 + k • (n₁ 1 - n₁ 0) := by
    intro k
    have hk0 : n₁ k - n₃ 0 = f k := by
      simpa only [zero_add] using h k 0
    rw [← hk0, hn₁ k, hf0]
    abel
  exact ⟨hn₁, hn₃, hf⟩

/-- Characterization of solutions to a single discrete Cauchy--Pexider equation
`n₁ (θ + s) - n₃ θ = f s` on `ℕ` in an additive commutative group `G`. -/
theorem cauchyPexider_single_iff {G : Type*} [AddCommGroup G] (n₁ n₃ f : ℕ → G) :
    (∀ s θ : ℕ, n₁ (θ + s) - n₃ θ = f s) ↔
      ∃ q : G,
        (∀ k : ℕ, n₁ k = n₁ 0 + k • q) ∧
        (∀ k : ℕ, n₃ k = n₃ 0 + k • q) ∧
        (∀ k : ℕ, f k = (n₁ 0 - n₃ 0) + k • q) := by
  constructor
  · intro h
    obtain ⟨hn₁, hn₃, hf⟩ := cauchyPexider_single h
    have hf0 : f 0 = n₁ 0 - n₃ 0 := by
      simpa only [add_zero] using (h 0 0).symm
    refine ⟨n₁ 1 - n₁ 0, hn₁, hn₃, ?_⟩
    intro k
    rw [hf k, hf0]
  · rintro ⟨q, hn₁, hn₃, hf⟩ s θ
    rw [hn₁ (θ + s), hn₃ θ, hf s, add_nsmul]
    abel

/-- Commutative-ring specialization of `Function.cauchyPexider_single`, expressing the arithmetic
progressions as affine functions `q * (k : R) + c` with `q = n₁ 1 - n₁ 0`. -/
theorem cauchyPexider_single_commRing {R : Type*} [CommRing R] {n₁ n₃ f : ℕ → R}
    (h : ∀ s θ : ℕ, n₁ (θ + s) - n₃ θ = f s) :
    (∀ k : ℕ, n₁ k = (n₁ 1 - n₁ 0) * (k : R) + n₁ 0) ∧
      (∀ k : ℕ, n₃ k = (n₁ 1 - n₁ 0) * (k : R) + n₃ 0) ∧
      (∀ k : ℕ, f k = (n₁ 1 - n₁ 0) * (k : R) + (n₁ 0 - n₃ 0)) := by
  obtain ⟨hn₁, hn₃, hf⟩ := cauchyPexider_single h
  have hf0 : f 0 = n₁ 0 - n₃ 0 := by
    simpa only [add_zero] using (h 0 0).symm
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [hn₁ k, nsmul_eq_mul]
    ring
  · intro k
    rw [hn₃ k, nsmul_eq_mul]
    ring
  · intro k
    rw [hf k, hf0, nsmul_eq_mul]
    ring

/-- Real specialization of `Function.cauchyPexider_single`: any solution `(n₁, n₃, f)` on `ℕ → ℝ`
of `n₁ (θ + s) - n₃ θ = f s` is affine with a common slope `q : ℝ`. -/
theorem cauchyPexider_single_real {n₁ n₃ f : ℕ → ℝ}
    (h : ∀ s θ : ℕ, n₁ (θ + s) - n₃ θ = f s) :
    ∃ q : ℝ,
      (∀ k : ℕ, n₁ k = q * (k : ℝ) + n₁ 0) ∧
      (∀ k : ℕ, n₃ k = q * (k : ℝ) + n₃ 0) ∧
      (∀ k : ℕ, f k = q * (k : ℝ) + (n₁ 0 - n₃ 0)) :=
  ⟨n₁ 1 - n₁ 0, cauchyPexider_single_commRing h⟩

/-- **Coupled discrete Cauchy--Pexider system on `ℕ`** over a commutative ring `R`: if
`n₁ (θ + s) - n₃ θ = f s` and `n₄ (σ + s) - n₂ σ = f s` for all `s, θ, σ : ℕ`, then all five
sequences are affine with a common slope `q : R` and satisfy `n₁ 0 + n₂ 0 = n₃ 0 + n₄ 0`. -/
theorem cauchyPexider_affine_system {R : Type*} [CommRing R] {n₁ n₂ n₃ n₄ f : ℕ → R}
    (h₁₃ : ∀ s θ : ℕ, n₁ (θ + s) - n₃ θ = f s)
    (h₄₂ : ∀ s σ : ℕ, n₄ (σ + s) - n₂ σ = f s) :
    ∃ q : R,
      (∀ z : ℕ, n₁ z = q * (z : R) + n₁ 0) ∧
      (∀ z : ℕ, n₂ z = q * (z : R) + n₂ 0) ∧
      (∀ z : ℕ, n₃ z = q * (z : R) + n₃ 0) ∧
      (∀ z : ℕ, n₄ z = q * (z : R) + n₄ 0) ∧
      (∀ z : ℕ, f z = q * (z : R) + (n₁ 0 - n₃ 0)) ∧
      n₁ 0 + n₂ 0 = n₃ 0 + n₄ 0 := by
  obtain ⟨hn₁, hn₃, hf₁⟩ := cauchyPexider_single_commRing h₁₃
  obtain ⟨hn₄, hn₂, hf₂⟩ := cauchyPexider_single_commRing h₄₂
  have hf0_1 : f 0 = n₁ 0 - n₃ 0 := by simpa only [add_zero] using (h₁₃ 0 0).symm
  have hf0_2 : f 0 = n₄ 0 - n₂ 0 := by simpa only [add_zero] using (h₄₂ 0 0).symm
  have hbal : n₁ 0 + n₂ 0 = n₃ 0 + n₄ 0 := by
    have hdiff0 : n₁ 0 - n₃ 0 = n₄ 0 - n₂ 0 := hf0_1.symm.trans hf0_2
    calc
      n₁ 0 + n₂ 0 = (n₁ 0 - n₃ 0) + (n₃ 0 + n₂ 0) := by ring
      _ = (n₄ 0 - n₂ 0) + (n₃ 0 + n₂ 0) := by rw [hdiff0]
      _ = n₃ 0 + n₄ 0 := by ring
  have hq : n₄ 1 - n₄ 0 = n₁ 1 - n₁ 0 := by
    have h1 := hf₁ 1
    have h2 := hf₂ 1
    simp only [Nat.cast_one, mul_one] at h1 h2
    have hdiff0 : n₁ 0 - n₃ 0 = n₄ 0 - n₂ 0 := hf0_1.symm.trans hf0_2
    rw [h1, hdiff0] at h2
    exact add_right_cancel h2.symm
  refine ⟨n₁ 1 - n₁ 0, hn₁, ?_, hn₃, ?_, hf₁, hbal⟩
  · intro z
    rw [hn₂ z, hq]
  · intro z
    rw [hn₄ z, hq]

/-- Full equivalence characterizing solutions of the coupled discrete Cauchy--Pexider system
on `ℕ` over a commutative ring `R`. -/
theorem cauchyPexider_affine_system_iff {R : Type*} [CommRing R] (n₁ n₂ n₃ n₄ f : ℕ → R) :
    ((∀ s θ : ℕ, n₁ (θ + s) - n₃ θ = f s) ∧ (∀ s σ : ℕ, n₄ (σ + s) - n₂ σ = f s)) ↔
      ∃ q : R,
        (∀ z : ℕ, n₁ z = q * (z : R) + n₁ 0) ∧
        (∀ z : ℕ, n₂ z = q * (z : R) + n₂ 0) ∧
        (∀ z : ℕ, n₃ z = q * (z : R) + n₃ 0) ∧
        (∀ z : ℕ, n₄ z = q * (z : R) + n₄ 0) ∧
        (∀ z : ℕ, f z = q * (z : R) + (n₁ 0 - n₃ 0)) ∧
        n₁ 0 + n₂ 0 = n₃ 0 + n₄ 0 := by
  constructor
  · rintro ⟨h₁₃, h₄₂⟩
    exact cauchyPexider_affine_system h₁₃ h₄₂
  · rintro ⟨q, hn₁, hn₂, hn₃, hn₄, hf, hbal⟩
    refine ⟨?_, ?_⟩
    · intro s θ
      rw [hn₁ (θ + s), hn₃ θ, hf s]
      push_cast
      ring
    · intro s σ
      rw [hn₄ (σ + s), hn₂ σ, hf s]
      have hdiff0 : n₄ 0 - n₂ 0 = n₁ 0 - n₃ 0 := by
        calc
          n₄ 0 - n₂ 0 = (n₃ 0 + n₄ 0) - n₃ 0 - n₂ 0 := by ring
          _ = (n₁ 0 + n₂ 0) - n₃ 0 - n₂ 0 := by rw [← hbal]
          _ = n₁ 0 - n₃ 0 := by ring
      push_cast
      calc
        q * ((σ : R) + (s : R)) + n₄ 0 - (q * (σ : R) + n₂ 0)
            = q * (s : R) + (n₄ 0 - n₂ 0) := by ring
        _ = q * (s : R) + (n₁ 0 - n₃ 0) := by rw [hdiff0]

end CauchyPexider

section ProdFactorization

/-- **Additive rectangle separation on `ℕ × ℕ`**: a bivariate sequence `H : ℕ → ℕ → G` in an
additive commutative group separates as `H θ σ = a θ + b σ` with `a 0 = 0` if and only if it
satisfies the discrete mixed-difference relation
`H θ σ + H (θ + 1) (σ + 1) = H (θ + 1) σ + H θ (σ + 1)` for all `θ, σ : ℕ`. -/
theorem add_separation_iff {G : Type*} [AddCommGroup G] (H : ℕ → ℕ → G) :
    (∃ a b : ℕ → G, a 0 = 0 ∧ ∀ θ σ : ℕ, H θ σ = a θ + b σ) ↔
      ∀ θ σ : ℕ, H θ σ + H (θ + 1) (σ + 1) = H (θ + 1) σ + H θ (σ + 1) := by
  constructor
  · rintro ⟨a, b, _, hH⟩ θ σ
    rw [hH θ σ, hH (θ + 1) (σ + 1), hH (θ + 1) σ, hH θ (σ + 1)]
    abel
  · intro hrect
    have hstep : ∀ θ σ : ℕ, H (θ + 1) σ - H θ σ = H (θ + 1) 0 - H θ 0 := by
      intro θ σ
      induction σ with
      | zero => rfl
      | succ σ ih =>
        have h := hrect θ σ
        have hnext : H (θ + 1) (σ + 1) - H θ (σ + 1) = H (θ + 1) σ - H θ σ := by
          calc
            H (θ + 1) (σ + 1) - H θ (σ + 1)
                = (H θ σ + H (θ + 1) (σ + 1)) - H θ σ - H θ (σ + 1) := by abel
            _ = (H (θ + 1) σ + H θ (σ + 1)) - H θ σ - H θ (σ + 1) := by rw [h]
            _ = H (θ + 1) σ - H θ σ := by abel
        exact hnext.trans ih
    have hcol : ∀ θ σ : ℕ, H θ σ - H 0 σ = H θ 0 - H 0 0 := by
      intro θ σ
      induction θ with
      | zero => simp
      | succ θ ih =>
        have hs := hstep θ σ
        calc
          H (θ + 1) σ - H 0 σ = (H (θ + 1) σ - H θ σ) + (H θ σ - H 0 σ) := by abel
          _ = (H (θ + 1) 0 - H θ 0) + (H θ 0 - H 0 0) := by rw [hs, ih]
          _ = H (θ + 1) 0 - H 0 0 := by abel
    refine ⟨fun θ ↦ H θ 0 - H 0 0, fun σ ↦ H 0 σ, sub_self _, ?_⟩
    intro θ σ
    have hc := hcol θ σ
    calc
      H θ σ = (H θ σ - H 0 σ) + H 0 σ := by abel
      _ = (H θ 0 - H 0 0) + H 0 σ := by rw [hc]

/-- Inductive rectangle cross-ratio lemma over a field `K`: if `h : ℕ → ℕ → K` is nowhere
vanishing and satisfies the local `2 × 2` cross-ratio identity, then
`h 0 0 * h θ σ = h θ 0 * h 0 σ` for all `θ, σ : ℕ`. -/
private theorem mul_zero_corner_eq_of_crossRatio {K : Type*} [Field K] {h : ℕ → ℕ → K}
    (hh : ∀ θ σ : ℕ, h θ σ ≠ 0)
    (hrect : ∀ θ σ : ℕ, h θ σ * h (θ + 1) (σ + 1) = h (θ + 1) σ * h θ (σ + 1))
    (θ σ : ℕ) : h 0 0 * h θ σ = h θ 0 * h 0 σ := by
  have hrow : ∀ a b : ℕ, h a 0 * h (a + 1) b = h (a + 1) 0 * h a b := by
    intro a b
    induction b with
    | zero => exact mul_comm _ _
    | succ b ih =>
      have hr := hrect a b
      have hmul : h a b * (h a 0 * h (a + 1) (b + 1)) =
          h a b * (h (a + 1) 0 * h a (b + 1)) := by
        calc
          h a b * (h a 0 * h (a + 1) (b + 1))
              = h a 0 * (h a b * h (a + 1) (b + 1)) := by ring
          _ = h a 0 * (h (a + 1) b * h a (b + 1)) := by rw [hr]
          _ = (h a 0 * h (a + 1) b) * h a (b + 1) := by ring
          _ = (h (a + 1) 0 * h a b) * h a (b + 1) := by rw [ih]
          _ = h a b * (h (a + 1) 0 * h a (b + 1)) := by ring
      exact mul_left_cancel₀ (hh a b) hmul
  induction θ with
  | zero => rfl
  | succ θ ih =>
    have hr := hrow θ σ
    have hmul : h θ 0 * (h 0 0 * h (θ + 1) σ) = h θ 0 * (h (θ + 1) 0 * h 0 σ) := by
      calc
        h θ 0 * (h 0 0 * h (θ + 1) σ)
            = h 0 0 * (h θ 0 * h (θ + 1) σ) := by ring
        _ = h 0 0 * (h (θ + 1) 0 * h θ σ) := by rw [hr]
        _ = h (θ + 1) 0 * (h 0 0 * h θ σ) := by ring
        _ = h (θ + 1) 0 * (h θ 0 * h 0 σ) := by rw [ih]
        _ = h θ 0 * (h (θ + 1) 0 * h 0 σ) := by ring
    exact mul_left_cancel₀ (hh θ 0) hmul

/-- **Multiplicative rectangle factorization on `ℕ × ℕ`** over a field `K`: a nowhere-vanishing
bivariate function `h : ℕ → ℕ → K` admits a normalized product factorization `h θ σ = A θ * B σ`
with `A 0 = 1` and nowhere-vanishing `A, B` if and only if
`h θ σ * h (θ + 1) (σ + 1) = h (θ + 1) σ * h θ (σ + 1)` for all `θ, σ : ℕ`. -/
theorem prod_factorization_iff {K : Type*} [Field K] {h : ℕ → ℕ → K}
    (hh : ∀ θ σ : ℕ, h θ σ ≠ 0) :
    (∃ A B : ℕ → K, (∀ k : ℕ, A k ≠ 0) ∧ (∀ k : ℕ, B k ≠ 0) ∧ A 0 = 1 ∧
        ∀ θ σ : ℕ, h θ σ = A θ * B σ) ↔
      ∀ θ σ : ℕ, h θ σ * h (θ + 1) (σ + 1) = h (θ + 1) σ * h θ (σ + 1) := by
  constructor
  · rintro ⟨A, B, _, _, _, hAB⟩ θ σ
    rw [hAB θ σ, hAB (θ + 1) (σ + 1), hAB (θ + 1) σ, hAB θ (σ + 1)]
    ring
  · intro hrect
    refine ⟨fun θ ↦ h θ 0 / h 0 0, fun σ ↦ h 0 σ, ?_, ?_, ?_, ?_⟩
    · intro k
      exact div_ne_zero (hh k 0) (hh 0 0)
    · intro k
      exact hh 0 k
    · exact div_self (hh 0 0)
    · intro θ σ
      have hcorner := mul_zero_corner_eq_of_crossRatio hh hrect θ σ
      have h00 : h 0 0 ≠ 0 := hh 0 0
      field_simp [h00]
      rw [mul_comm (h θ σ)]
      exact hcorner

/-- Uniqueness of the normalized multiplicative factorization `h θ σ = A θ * B σ` with `A 0 = 1`
when `h 0 0 ≠ 0`. -/
theorem prod_factorization_unique {K : Type*} [Field K] {h : ℕ → ℕ → K} {A B A' B' : ℕ → K}
    (hAB : ∀ θ σ : ℕ, h θ σ = A θ * B σ) (hAB' : ∀ θ σ : ℕ, h θ σ = A' θ * B' σ)
    (hA0 : A 0 = 1) (hA'0 : A' 0 = 1) (h00 : h 0 0 ≠ 0) :
    (∀ θ : ℕ, A θ = A' θ) ∧ (∀ σ : ℕ, B σ = B' σ) := by
  have hB : ∀ σ : ℕ, B σ = B' σ := by
    intro σ
    calc
      B σ = 1 * B σ := (one_mul _).symm
      _ = A 0 * B σ := by rw [hA0]
      _ = h 0 σ := (hAB 0 σ).symm
      _ = A' 0 * B' σ := hAB' 0 σ
      _ = 1 * B' σ := by rw [hA'0]
      _ = B' σ := one_mul _
  have hB0 : B' 0 ≠ 0 := by
    intro hb
    apply h00
    rw [hAB' 0 0, hb, mul_zero]
  have hA : ∀ θ : ℕ, A θ = A' θ := by
    intro θ
    have heq : A θ * B' 0 = A' θ * B' 0 := by
      calc
        A θ * B' 0 = A θ * B 0 := by rw [hB 0]
        _ = h θ 0 := (hAB θ 0).symm
        _ = A' θ * B' 0 := hAB' θ 0
    exact mul_right_cancel₀ hB0 heq
  exact ⟨hA, hB⟩

/-- Strictly positive multiplicative rectangle factorization criterion over a strictly ordered
field `K`. -/
theorem prod_factorization_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {h : ℕ → ℕ → K} (hh : ∀ θ σ : ℕ, 0 < h θ σ) :
    (∃ A B : ℕ → K, (∀ k : ℕ, 0 < A k) ∧ (∀ k : ℕ, 0 < B k) ∧ A 0 = 1 ∧
        ∀ θ σ : ℕ, h θ σ = A θ * B σ) ↔
      ∀ θ σ : ℕ, h θ σ * h (θ + 1) (σ + 1) = h (θ + 1) σ * h θ (σ + 1) := by
  constructor
  · rintro ⟨A, B, _, _, _, hAB⟩ θ σ
    rw [hAB θ σ, hAB (θ + 1) (σ + 1), hAB (θ + 1) σ, hAB θ (σ + 1)]
    ring
  · intro hrect
    have hne : ∀ θ σ : ℕ, h θ σ ≠ 0 := fun θ σ ↦ (hh θ σ).ne'
    refine ⟨fun θ ↦ h θ 0 / h 0 0, fun σ ↦ h 0 σ, ?_, ?_, ?_, ?_⟩
    · intro k
      exact div_pos (hh k 0) (hh 0 0)
    · intro k
      exact hh 0 k
    · exact div_self (hh 0 0).ne'
    · intro θ σ
      have hcorner := mul_zero_corner_eq_of_crossRatio hne hrect θ σ
      have h00 : h 0 0 ≠ 0 := (hh 0 0).ne'
      field_simp [h00]
      rw [mul_comm (h θ σ)]
      exact hcorner

/-- **Positive multiplicative rectangle factorization on `ℕ × ℕ`** over `ℝ`: a strictly positive
bivariate function `h : ℕ → ℕ → ℝ` factors as `h θ σ = A θ * B σ` with `0 < A`, `0 < B`, and
`A 0 = 1` if and only if `h θ σ * h (θ + 1) (σ + 1) = h (θ + 1) σ * h θ (σ + 1)` for all
`θ, σ : ℕ`. -/
theorem exists_pos_prod_factorization_iff {h : ℕ → ℕ → ℝ} (hh : ∀ θ σ : ℕ, 0 < h θ σ) :
    (∃ A B : ℕ → ℝ, (∀ k : ℕ, 0 < A k) ∧ (∀ k : ℕ, 0 < B k) ∧ A 0 = 1 ∧
        ∀ θ σ : ℕ, h θ σ = A θ * B σ) ↔
      ∀ θ σ : ℕ, h θ σ * h (θ + 1) (σ + 1) = h (θ + 1) σ * h θ (σ + 1) :=
  prod_factorization_pos_iff hh

end ProdFactorization

section Witnesses

/-- Positive affine witness solving the coupled discrete Cauchy--Pexider system on `ℕ → ℝ`
with slope `2`, `n₁ k = 2 * k + 3`, `n₂ k = 2 * k + 4`, `n₃ k = 2 * k + 1`, `n₄ k = 2 * k + 6`,
and `f k = 2 * k + 2`, together with the recovered slope `q = 2` from
`Function.cauchyPexider_affine_system`. -/
theorem cauchyPexider_affine_witness :
    let n₁ : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 3
    let n₂ : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 4
    let n₃ : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 1
    let n₄ : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 6
    let f : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 2
    (∀ s θ : ℕ, n₁ (θ + s) - n₃ θ = f s) ∧
      (∀ s σ : ℕ, n₄ (σ + s) - n₂ σ = f s) ∧
      (∃ q : ℝ, q = 2 ∧
        (∀ z : ℕ, n₁ z = q * (z : ℝ) + n₁ 0) ∧
        (∀ z : ℕ, n₂ z = q * (z : ℝ) + n₂ 0) ∧
        (∀ z : ℕ, n₃ z = q * (z : ℝ) + n₃ 0) ∧
        (∀ z : ℕ, n₄ z = q * (z : ℝ) + n₄ 0) ∧
        (∀ z : ℕ, f z = q * (z : ℝ) + (n₁ 0 - n₃ 0)) ∧
        n₁ 0 + n₂ 0 = n₃ 0 + n₄ 0) := by
  dsimp only
  let n₁ : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 3
  let n₂ : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 4
  let n₃ : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 1
  let n₄ : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 6
  let f : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 2
  have h₁₃ : ∀ s θ : ℕ, n₁ (θ + s) - n₃ θ = f s := by
    intro s θ
    dsimp only [n₁, n₃, f]
    push_cast
    ring
  have h₄₂ : ∀ s σ : ℕ, n₄ (σ + s) - n₂ σ = f s := by
    intro s σ
    dsimp only [n₄, n₂, f]
    push_cast
    ring
  obtain ⟨q, hq1, hq2, hq3, hq4, hqf, hbal⟩ := cauchyPexider_affine_system h₁₃ h₄₂
  have hq_val : q = 2 := by
    have h1 := hq1 1
    dsimp only [n₁] at h1
    norm_num at h1
    linarith
  exact ⟨h₁₃, h₄₂, q, hq_val, hq1, hq2, hq3, hq4, hqf, hbal⟩

/-- Negative Cauchy--Pexider witness: the quadratic sequence `k ↦ (k : ℝ) ^ 2` cannot appear as
`n₁` in any solution `(n₁, n₃, f)` of `n₁ (θ + s) - n₃ θ = f s` on `ℕ`. -/
theorem not_cauchyPexider_single_sq :
    ¬ ∃ n₃ f : ℕ → ℝ, ∀ s θ : ℕ, ((θ + s : ℕ) : ℝ) ^ 2 - n₃ θ = f s := by
  rintro ⟨n₃, f, h⟩
  obtain ⟨hn₁, _, _⟩ := cauchyPexider_single_commRing (n₁ := fun k : ℕ ↦ (k : ℝ) ^ 2) h
  have h2 := hn₁ 2
  norm_num at h2

/-- Negative coupled-system witness: incompatible boundary intercepts `n₁ 0 + n₂ 0 ≠ n₃ 0 + n₄ 0`
prevent a shared sequence `f` in `Function.cauchyPexider_affine_system`. -/
theorem not_cauchyPexider_affine_system_mismatch :
    ¬ ∃ f : ℕ → ℝ,
      (∀ s θ : ℕ, (((θ + s : ℕ) : ℝ) + 1) - (θ : ℝ) = f s) ∧
      (∀ s σ : ℕ, (((σ + s : ℕ) : ℝ) + 2) - (σ : ℝ) = f s) := by
  rintro ⟨f, h₁₃, h₄₂⟩
  obtain ⟨_, _, _, _, _, _, hbal⟩ := cauchyPexider_affine_system
    (n₁ := fun k : ℕ ↦ (k : ℝ) + 1) (n₂ := fun k : ℕ ↦ (k : ℝ))
    (n₃ := fun k : ℕ ↦ (k : ℝ)) (n₄ := fun k : ℕ ↦ (k : ℝ) + 2) h₁₃ h₄₂
  norm_num at hbal

/-- Positive multiplicative benchmark witness: `h θ σ = ((θ : ℝ) + 1) * ((σ : ℝ) + 2)` is
strictly positive, satisfies the rectangle cross-ratio identity, and admits a positive normalized
factorization `A θ = (θ : ℝ) + 1`, `B σ = (σ : ℝ) + 2`. -/
theorem prod_factorization_pos_witness :
    (∀ θ σ : ℕ, 0 < ((θ : ℝ) + 1) * ((σ : ℝ) + 2)) ∧
      (∀ θ σ : ℕ,
        (((θ : ℝ) + 1) * ((σ : ℝ) + 2)) *
          ((((θ + 1 : ℕ) : ℝ) + 1) * (((σ + 1 : ℕ) : ℝ) + 2)) =
        ((((θ + 1 : ℕ) : ℝ) + 1) * ((σ : ℝ) + 2)) *
          (((θ : ℝ) + 1) * (((σ + 1 : ℕ) : ℝ) + 2))) ∧
      (∃ A B : ℕ → ℝ, (∀ k : ℕ, 0 < A k) ∧ (∀ k : ℕ, 0 < B k) ∧ A 0 = 1 ∧
        ∀ θ σ : ℕ, ((θ : ℝ) + 1) * ((σ : ℝ) + 2) = A θ * B σ) := by
  have hpos : ∀ θ σ : ℕ, 0 < ((θ : ℝ) + 1) * ((σ : ℝ) + 2) := by
    intro θ σ
    positivity
  have hrect : ∀ θ σ : ℕ,
      (((θ : ℝ) + 1) * ((σ : ℝ) + 2)) *
        ((((θ + 1 : ℕ) : ℝ) + 1) * (((σ + 1 : ℕ) : ℝ) + 2)) =
      ((((θ + 1 : ℕ) : ℝ) + 1) * ((σ : ℝ) + 2)) *
        (((θ : ℝ) + 1) * (((σ + 1 : ℕ) : ℝ) + 2)) := by
    intro θ σ
    push_cast
    ring
  exact ⟨hpos, hrect, (exists_pos_prod_factorization_iff hpos).mpr hrect⟩

/-- Negative cross-ratio witness: `h θ σ = (θ : ℝ) + (σ : ℝ) + 1` is strictly positive on
`ℕ × ℕ` yet fails the cross-ratio identity at `(0, 0)` (and hence universally). -/
theorem not_crossRatio_add_witness :
    (∀ θ σ : ℕ, 0 < (θ : ℝ) + (σ : ℝ) + 1) ∧
      ((0 : ℝ) + (0 : ℝ) + 1) * (((0 + 1 : ℕ) : ℝ) + ((0 + 1 : ℕ) : ℝ) + 1) ≠
        (((0 + 1 : ℕ) : ℝ) + (0 : ℝ) + 1) * ((0 : ℝ) + ((0 + 1 : ℕ) : ℝ) + 1) ∧
      ¬ ∀ θ σ : ℕ,
        ((θ : ℝ) + (σ : ℝ) + 1) * (((θ + 1 : ℕ) : ℝ) + ((σ + 1 : ℕ) : ℝ) + 1) =
          (((θ + 1 : ℕ) : ℝ) + (σ : ℝ) + 1) * ((θ : ℝ) + ((σ + 1 : ℕ) : ℝ) + 1) := by
  have hpos : ∀ θ σ : ℕ, 0 < (θ : ℝ) + (σ : ℝ) + 1 := by
    intro θ σ
    positivity
  have h00 :
      ((0 : ℝ) + (0 : ℝ) + 1) * (((0 + 1 : ℕ) : ℝ) + ((0 + 1 : ℕ) : ℝ) + 1) ≠
        (((0 + 1 : ℕ) : ℝ) + (0 : ℝ) + 1) * ((0 : ℝ) + ((0 + 1 : ℕ) : ℝ) + 1) := by
    norm_num
  have hnot : ¬ ∀ θ σ : ℕ,
      ((θ : ℝ) + (σ : ℝ) + 1) * (((θ + 1 : ℕ) : ℝ) + ((σ + 1 : ℕ) : ℝ) + 1) =
        (((θ + 1 : ℕ) : ℝ) + (σ : ℝ) + 1) * ((θ : ℝ) + ((σ + 1 : ℕ) : ℝ) + 1) := by
    intro hrect
    exact h00 (by simpa using hrect 0 0)
  exact ⟨hpos, h00, hnot⟩

/-- Negative factorization witness: `h θ σ = (θ : ℝ) + (σ : ℝ) + 1` admits no product
factorization `A θ * B σ` on `ℕ × ℕ`. -/
theorem not_exists_prod_factorization_add_witness :
    ¬ ∃ A B : ℕ → ℝ, ∀ θ σ : ℕ, (θ : ℝ) + (σ : ℝ) + 1 = A θ * B σ := by
  rintro ⟨A, B, hAB⟩
  have h00 : (1 : ℝ) = A 0 * B 0 := by simpa using hAB 0 0
  have h11 : (3 : ℝ) = A 1 * B 1 := by
    have h := hAB 1 1
    norm_num at h
    exact h
  have h10 : (2 : ℝ) = A 1 * B 0 := by
    have h := hAB 1 0
    norm_num at h
    exact h
  have h01 : (2 : ℝ) = A 0 * B 1 := by
    have h := hAB 0 1
    norm_num at h
    exact h
  nlinarith

end Witnesses

end Function
