module

public import Mathlib.Algebra.Ring.Int.Defs

import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Euler–Legendre Cubic Descent on $a^3 + b^3 = 3c^3$

Proof under standard Lean axioms of the Euler–Legendre theorem that $a^3 + b^3 = 3 c^3$ has no
integer solutions with $c \ne 0$, proved via infinite descent on the $\lambda$-adic multiplicity in
$\mathbb{Z}[\zeta_3]$ ($\lambda = \zeta_3 - 1$, where $3 = -\zeta_3^2 \lambda^2$).

## Main declarations

- `Int.cube_add_cube_eq_three_mul_cube_imp`, `Int.cube_add_cube_eq_three_mul_cube_iff`
-/

public section

section ThreeMulCubeDescent

open NumberField IsCyclotomicExtension.Rat.Three

private structure ThreeMulSolution' {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 3) where
  a : 𝓞 K
  b : 𝓞 K
  c : 𝓞 K
  u : (𝓞 K)ˣ
  ha : ¬ (hζ.toInteger - 1) ∣ a
  hb : ¬ (hζ.toInteger - 1) ∣ b
  hc : c ≠ 0
  coprime : IsCoprime a b
  H : a ^ 3 + b ^ 3 = u * (hζ.toInteger - 1) ^ 2 * c ^ 3

private structure ThreeMulSolution {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 3) extends ThreeMulSolution' hζ where
  hab : (hζ.toInteger - 1) ^ 2 ∣ a + b

private noncomputable def ThreeMulSolution.multiplicity {K : Type*} [Field K] {ζ : K}
    {hζ : IsPrimitiveRoot ζ 3} (S : ThreeMulSolution hζ) : ℕ :=
  _root_.multiplicity (hζ.toInteger - 1) S.c

private lemma ThreeMulSolution.exists_minimal {K : Type*} [Field K] {ζ : K}
    {hζ : IsPrimitiveRoot ζ 3} (S : ThreeMulSolution hζ) :
    ∃ S₁ : ThreeMulSolution hζ,
      ∀ S₂ : ThreeMulSolution hζ, S₁.multiplicity ≤ S₂.multiplicity := by
  classical
  let T : Set ℕ := {n | ∃ S' : ThreeMulSolution hζ, S'.multiplicity = n}
  have hne : T.Nonempty := ⟨S.multiplicity, ⟨S, rfl⟩⟩
  obtain ⟨S₁, hS₁⟩ := Nat.find_spec hne
  exact ⟨S₁, fun S₂ ↦ hS₁ ▸ Nat.find_min' hne ⟨S₂, rfl⟩⟩

private lemma three_mul_a_cube_b_cube_congr {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} {hζ : IsPrimitiveRoot ζ 3}
    (S' : ThreeMulSolution' hζ) :
    (hζ.toInteger - 1) ^ 4 ∣ S'.a ^ 3 - 1 ∧ (hζ.toInteger - 1) ^ 4 ∣ S'.b ^ 3 + 1 ∨
      (hζ.toInteger - 1) ^ 4 ∣ S'.a ^ 3 + 1 ∧ (hζ.toInteger - 1) ^ 4 ∣ S'.b ^ 3 - 1 := by
  rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ S'.ha with
    ⟨x, hx⟩ | ⟨x, hx⟩ <;>
  rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ S'.hb with
    ⟨y, hy⟩ | ⟨y, hy⟩
  · exfalso
    replace hζ : IsPrimitiveRoot ζ (3 ^ 1) := by rwa [pow_one]
    refine hζ.toInteger_sub_one_not_dvd_two (by decide)
      ⟨(hζ.toInteger - 1) * (S'.u * S'.c ^ 3 - (hζ.toInteger - 1) ^ 2 * (x + y)), ?_⟩
    symm
    calc
      (hζ.toInteger - 1) * ((hζ.toInteger - 1) *
          (S'.u * S'.c ^ 3 - (hζ.toInteger - 1) ^ 2 * (x + y))) =
          S'.u * (hζ.toInteger - 1) ^ 2 * S'.c ^ 3 -
            (hζ.toInteger - 1) ^ 4 * x - (hζ.toInteger - 1) ^ 4 * y := by ring
      _ = (S'.a ^ 3 + S'.b ^ 3) - (S'.a ^ 3 - 1) - (S'.b ^ 3 - 1) := by rw [← hx, ← hy, ← S'.H]
      _ = 2 := by ring
  · exact Or.inl ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · exact Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · exfalso
    replace hζ : IsPrimitiveRoot ζ (3 ^ 1) := by rwa [pow_one]
    refine hζ.toInteger_sub_one_not_dvd_two (by decide)
      ⟨(hζ.toInteger - 1) * ((hζ.toInteger - 1) ^ 2 * (x + y) - S'.u * S'.c ^ 3), ?_⟩
    symm
    calc
      (hζ.toInteger - 1) * ((hζ.toInteger - 1) *
          ((hζ.toInteger - 1) ^ 2 * (x + y) - S'.u * S'.c ^ 3)) =
          (hζ.toInteger - 1) ^ 4 * x + (hζ.toInteger - 1) ^ 4 * y -
            S'.u * (hζ.toInteger - 1) ^ 2 * S'.c ^ 3 := by ring
      _ = (S'.a ^ 3 + 1) + (S'.b ^ 3 + 1) - (S'.a ^ 3 + S'.b ^ 3) := by rw [← hx, ← hy, ← S'.H]
      _ = 2 := by ring

private lemma three_mul_lambda_pow_four_dvd {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} {hζ : IsPrimitiveRoot ζ 3}
    (S' : ThreeMulSolution' hζ) : (hζ.toInteger - 1) ^ 4 ∣ S'.a ^ 3 + S'.b ^ 3 := by
  rcases three_mul_a_cube_b_cube_congr S' with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ | ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ <;>
  · refine ⟨x + y, ?_⟩
    calc
      S'.a ^ 3 + S'.b ^ 3 = (hζ.toInteger - 1) ^ 4 * x + (hζ.toInteger - 1) ^ 4 * y := by
        linear_combination hx + hy
      _ = (hζ.toInteger - 1) ^ 4 * (x + y) := by ring

private lemma three_mul_lambda_dvd_c {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} {hζ : IsPrimitiveRoot ζ 3}
    (S' : ThreeMulSolution' hζ) : (hζ.toInteger - 1) ∣ S'.c := by
  have hdvd : (hζ.toInteger - 1) ^ 4 ∣ (S'.u : 𝓞 K) * (hζ.toInteger - 1) ^ 2 * S'.c ^ 3 := by
    rw [← S'.H]
    exact three_mul_lambda_pow_four_dvd S'
  have hdvd2 : (hζ.toInteger - 1) ^ 2 ∣ S'.c ^ 3 := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨S'.u⁻¹ * k, ?_⟩
    have hlam0 : (hζ.toInteger - 1) ≠ 0 := hζ.zeta_sub_one_prime'.ne_zero
    have hlam2 : (hζ.toInteger - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hlam0
    apply mul_left_cancel₀ hlam2
    calc
      (hζ.toInteger - 1) ^ 2 * S'.c ^ 3 =
          S'.u⁻¹ * (S'.u * (hζ.toInteger - 1) ^ 2 * S'.c ^ 3) := by
        simp [mul_left_comm, mul_assoc]
      _ = S'.u⁻¹ * ((hζ.toInteger - 1) ^ 4 * k) := by rw [hk]
      _ = (hζ.toInteger - 1) ^ 2 * ((hζ.toInteger - 1) ^ 2 * (S'.u⁻¹ * k)) := by ring
  have hdvd1 : (hζ.toInteger - 1) ∣ S'.c ^ 3 :=
    dvd_trans ⟨hζ.toInteger - 1, by ring⟩ hdvd2
  exact hζ.zeta_sub_one_prime'.dvd_of_dvd_pow hdvd1

private lemma three_mul_one_le_multiplicity {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} {hζ : IsPrimitiveRoot ζ 3}
    (S : ThreeMulSolution hζ) : 1 ≤ S.multiplicity :=
  (FiniteMultiplicity.of_not_isUnit hζ.zeta_sub_one_prime'.not_isUnit
    S.hc).le_multiplicity_of_pow_dvd
    (by simpa using three_mul_lambda_dvd_c S.toThreeMulSolution')

private lemma three_mul_cube_add_cube_factor {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 3) (a b : 𝓞 K) :
    let η : (𝓞 K)ˣ := (IsPrimitiveRoot.isUnit hζ.toInteger_isPrimitiveRoot (by decide)).unit
    a ^ 3 + b ^ 3 = (a + b) * (a + (η : 𝓞 K) * b) * (a + (η : 𝓞 K) ^ 2 * b) := by
  intro η
  have hη3 : (η : 𝓞 K) ^ 3 = 1 := by rw [coe_eta hζ]; exact hζ.toInteger_cube_eq_one
  have hη2 : (η : 𝓞 K) ^ 2 + η + 1 = 0 := by rw [eta_sq_add_eta_add_one hζ]
  symm
  calc
    (a + b) * (a + (η : 𝓞 K) * b) * (a + (η : 𝓞 K) ^ 2 * b) =
        a ^ 3 + a ^ 2 * b * ((η : 𝓞 K) ^ 2 + η + 1) +
          a * b ^ 2 * ((η : 𝓞 K) ^ 2 + η + (η : 𝓞 K) ^ 3) + (η : 𝓞 K) ^ 3 * b ^ 3 := by ring
    _ = a ^ 3 + b ^ 3 := by rw [hη3, hη2]; ring

private lemma three_mul_exists_solution {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} {hζ : IsPrimitiveRoot ζ 3}
    (S' : ThreeMulSolution' hζ) :
    ∃ S : ThreeMulSolution hζ,
      S.multiplicity = _root_.multiplicity (hζ.toInteger - 1) S'.c := by
  let η : (𝓞 K)ˣ := (IsPrimitiveRoot.isUnit hζ.toInteger_isPrimitiveRoot (by decide)).unit
  let lam : 𝓞 K := hζ.toInteger - 1
  have hlam_sq_dvd :
      lam ^ 2 ∣ S'.a + S'.b ∨ lam ^ 2 ∣ S'.a + (η : 𝓞 K) * S'.b ∨
        lam ^ 2 ∣ S'.a + (η : 𝓞 K) ^ 2 * S'.b := by
    by_contra! ⟨h1, h2, h3⟩
    rw [← emultiplicity_lt_iff_not_dvd] at h1 h2 h3
    have hf1 : FiniteMultiplicity lam (S'.a + S'.b) :=
      finiteMultiplicity_iff_emultiplicity_ne_top.2 fun ht ↦ by simp [ht] at h1
    have hf2 : FiniteMultiplicity lam (S'.a + (η : 𝓞 K) * S'.b) :=
      finiteMultiplicity_iff_emultiplicity_ne_top.2 fun ht ↦ by simp [ht] at h2
    have hf3 : FiniteMultiplicity lam (S'.a + (η : 𝓞 K) ^ 2 * S'.b) :=
      finiteMultiplicity_iff_emultiplicity_ne_top.2 fun ht ↦ by simp [ht] at h3
    rw [hf1.emultiplicity_eq_multiplicity, Nat.cast_lt] at h1
    rw [hf2.emultiplicity_eq_multiplicity, Nat.cast_lt] at h2
    rw [hf3.emultiplicity_eq_multiplicity, Nat.cast_lt] at h3
    have h4 := three_mul_lambda_pow_four_dvd S'
    rw [three_mul_cube_add_cube_factor hζ, pow_dvd_iff_le_emultiplicity,
      emultiplicity_mul hζ.zeta_sub_one_prime', emultiplicity_mul hζ.zeta_sub_one_prime',
      hf1.emultiplicity_eq_multiplicity, hf2.emultiplicity_eq_multiplicity,
      hf3.emultiplicity_eq_multiplicity, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le] at h4
    omega
  have hη3 : (η : 𝓞 K) ^ 3 = 1 := by rw [coe_eta hζ]; exact hζ.toInteger_cube_eq_one
  rcases hlam_sq_dvd with h | h | h
  · exact ⟨{ S' with hab := h }, rfl⟩
  · refine ⟨
      { a := S'.a
        b := (η : 𝓞 K) * S'.b
        c := S'.c
        u := S'.u
        ha := S'.ha
        hb := fun ⟨x, hx⟩ ↦ S'.hb ⟨(η : 𝓞 K) ^ 2 * x, by
          calc
            S'.b = (η : 𝓞 K) ^ 3 * S'.b := by rw [hη3, one_mul]
            _ = (η : 𝓞 K) ^ 2 * ((η : 𝓞 K) * S'.b) := by ring
            _ = (η : 𝓞 K) ^ 2 * (lam * x) := by rw [hx]
            _ = lam * ((η : 𝓞 K) ^ 2 * x) := by ring⟩
        hc := S'.hc
        coprime := (isCoprime_mul_unit_left_right (Units.isUnit η) _ _).2 S'.coprime
        H := by
          calc
            S'.a ^ 3 + ((η : 𝓞 K) * S'.b) ^ 3 = S'.a ^ 3 + (η : 𝓞 K) ^ 3 * S'.b ^ 3 := by ring
            _ = S'.a ^ 3 + S'.b ^ 3 := by rw [hη3, one_mul]
            _ = S'.u * lam ^ 2 * S'.c ^ 3 := S'.H
        hab := h }, rfl⟩
  · refine ⟨
      { a := S'.a
        b := (η : 𝓞 K) ^ 2 * S'.b
        c := S'.c
        u := S'.u
        ha := S'.ha
        hb := fun ⟨x, hx⟩ ↦ S'.hb ⟨(η : 𝓞 K) * x, by
          calc
            S'.b = (η : 𝓞 K) ^ 3 * S'.b := by rw [hη3, one_mul]
            _ = (η : 𝓞 K) * ((η : 𝓞 K) ^ 2 * S'.b) := by ring
            _ = (η : 𝓞 K) * (lam * x) := by rw [hx]
            _ = lam * ((η : 𝓞 K) * x) := by ring⟩
        hc := S'.hc
        coprime := (isCoprime_mul_unit_left_right ((Units.isUnit η).pow _) _ _).2 S'.coprime
        H := by
          calc
            S'.a ^ 3 + ((η : 𝓞 K) ^ 2 * S'.b) ^ 3 =
                S'.a ^ 3 + ((η : 𝓞 K) ^ 3) ^ 2 * S'.b ^ 3 := by ring
            _ = S'.a ^ 3 + S'.b ^ 3 := by rw [hη3, one_pow, one_mul]
            _ = S'.u * lam ^ 2 * S'.c ^ 3 := S'.H
        hab := h }, rfl⟩

private lemma three_mul_descent {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} {hζ : IsPrimitiveRoot ζ 3}
    (S : ThreeMulSolution hζ) :
    ∃ S₁ : ThreeMulSolution hζ, S₁.multiplicity < S.multiplicity := by
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let η : (𝓞 K)ˣ := (IsPrimitiveRoot.isUnit hζ.toInteger_isPrimitiveRoot (by decide)).unit
  let lam : 𝓞 K := hζ.toInteger - 1
  have hη_coe : (η : 𝓞 K) = hζ.toInteger := coe_eta hζ
  have hη2 : (η : 𝓞 K) ^ 2 = -(η : 𝓞 K) - 1 := by rw [eta_sq hζ]
  have hη3 : (η : 𝓞 K) ^ 3 = 1 := by rw [hη_coe]; exact hζ.toInteger_cube_eq_one
  have hlam_prime : Prime lam := hζ.zeta_sub_one_prime'
  have hlam0 : lam ≠ 0 := hlam_prime.ne_zero
  have hm_ge : 1 ≤ S.multiplicity := three_mul_one_le_multiplicity S
  have hm_fin : FiniteMultiplicity lam S.c :=
    .of_not_isUnit hlam_prime.not_isUnit S.hc
  have haηb_eq : S.a + (η : 𝓞 K) * S.b = S.a + S.b + lam * S.b := by rw [hη_coe]; ring
  have hdvd_y : lam ∣ S.a + (η : 𝓞 K) * S.b := by
    rw [haηb_eq]
    exact dvd_add (dvd_trans (dvd_pow_self _ (by decide)) S.hab) ⟨S.b, by ring⟩
  have hdvd_z : lam ∣ S.a + (η : 𝓞 K) ^ 2 * S.b := by
    rw [show S.a + (η : 𝓞 K) ^ 2 * S.b = S.a + S.b + lam ^ 2 * S.b + 2 * lam * S.b by
      rw [hη_coe]; ring]
    exact dvd_add (dvd_add (dvd_trans (dvd_pow_self _ (by decide)) S.hab) ⟨lam * S.b, by ring⟩)
      ⟨2 * S.b, by ring⟩
  obtain ⟨y, hy⟩ := hdvd_y
  obtain ⟨z, hz⟩ := hdvd_z
  have hlam_not_y : ¬ lam ∣ y := by
    rintro ⟨k, rfl⟩
    have : lam ^ 2 ∣ S.a + (η : 𝓞 K) * S.b := ⟨k, by rw [hy]; ring⟩
    rw [haηb_eq, dvd_add_right S.hab, pow_two, mul_dvd_mul_iff_left hlam0] at this
    exact S.hb this
  have hlam_not_z : ¬ lam ∣ z := by
    rintro ⟨k, rfl⟩
    have hk : lam ^ 2 ∣ S.a + (η : 𝓞 K) ^ 2 * S.b := ⟨k, by rw [hz]; ring⟩
    rcases S.hab with ⟨k', hk'⟩
    obtain ⟨t, ht⟩ := hk
    refine S.hb ⟨(t - k') * -(η : 𝓞 K), ?_⟩
    have hmul_eq : lam * (S.b * ((η : 𝓞 K) + 1) + lam * k') = lam * (lam * t) := by
      calc
        lam * (S.b * ((η : 𝓞 K) + 1) + lam * k') =
            S.b * lam * ((η : 𝓞 K) + 1) + lam ^ 2 * k' := by ring
        _ = lam ^ 2 * k' - S.b + (η : 𝓞 K) ^ 2 * S.b := by rw [hη_coe]; ring
        _ = S.a + (η : 𝓞 K) ^ 2 * S.b := by rw [← hk']; ring
        _ = lam * (lam * t) := by rw [ht]; ring
    have hlin : S.b * ((η : 𝓞 K) + 1) + lam * k' = lam * t :=
      mul_left_cancel₀ hlam0 hmul_eq
    calc
      S.b = -(S.b * ((η : 𝓞 K) ^ 2 + (η : 𝓞 K))) := by rw [hη2]; ring
      _ = (S.b * ((η : 𝓞 K) + 1) + lam * k') * -(η : 𝓞 K) - lam * k' * -(η : 𝓞 K) := by
        rw [hη_coe]; ring
      _ = (lam * t) * -(η : 𝓞 K) - lam * k' * -(η : 𝓞 K) := by rw [hlin]
      _ = lam * ((t - k') * -(η : 𝓞 K)) := by ring
  obtain ⟨w, hw⟩ := pow_multiplicity_dvd lam S.c
  change S.c = lam ^ S.multiplicity * w at hw
  have hlam_not_w : ¬ lam ∣ w := by
    intro ⟨k, hk⟩
    refine hm_fin.not_pow_dvd_of_multiplicity_lt (lt_add_one S.multiplicity) ?_
    exact ⟨k, by rw [hw, hk]; ring⟩
  have hfac : S.a ^ 3 + S.b ^ 3 =
      (S.a + S.b) * (S.a + (η : 𝓞 K) * S.b) * (S.a + (η : 𝓞 K) ^ 2 * S.b) :=
    three_mul_cube_add_cube_factor hζ S.a S.b
  have hc_pow : lam ^ (3 * S.multiplicity) ∣ S.a + S.b := by
    have hc_mul : lam ^ (3 * S.multiplicity + 2) ∣ S.u * lam ^ 2 * S.c ^ 3 := by
      refine ⟨S.u * w ^ 3, ?_⟩
      calc
        (S.u : 𝓞 K) * lam ^ 2 * S.c ^ 3 =
            S.u * lam ^ 2 * (lam ^ S.multiplicity * w) ^ 3 := by rw [hw]
        _ = lam ^ (3 * S.multiplicity + 2) * (S.u * w ^ 3) := by ring
    rw [← S.H, hfac, hy, hz] at hc_mul
    have h1 : lam ^ (3 * S.multiplicity + 1) ∣ (S.a + S.b) * y * (lam * z) := by
      obtain ⟨k, hk⟩ := hc_mul
      refine ⟨k, mul_left_cancel₀ hlam0 ?_⟩
      calc
        lam * ((S.a + S.b) * y * (lam * z)) = (S.a + S.b) * (lam * y) * (lam * z) := by ring
        _ = lam ^ (3 * S.multiplicity + 2) * k := hk
        _ = lam * (lam ^ (3 * S.multiplicity + 1) * k) := by rw [pow_succ', mul_assoc]
    have h2 : lam ^ (3 * S.multiplicity) ∣ (S.a + S.b) * y * z := by
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, mul_left_cancel₀ hlam0 ?_⟩
      calc
        lam * ((S.a + S.b) * y * z) = (S.a + S.b) * y * (lam * z) := by ring
        _ = lam ^ (3 * S.multiplicity + 1) * k := hk
        _ = lam * (lam ^ (3 * S.multiplicity) * k) := by rw [pow_succ', mul_assoc]
    have h2' : lam ^ (3 * S.multiplicity) ∣ (y * z) * (S.a + S.b) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using h2
    have hlam_not_yz : ¬ lam ∣ y * z := fun h ↦
      (hlam_prime.dvd_or_dvd h).elim hlam_not_y hlam_not_z
    exact hlam_prime.pow_dvd_of_dvd_mul_left _ hlam_not_yz h2'
  obtain ⟨x, hx⟩ := hc_pow
  have hlam_not_x : ¬ lam ∣ x := by
    rintro ⟨k, hk⟩
    have hc_extra : lam ^ (3 * S.multiplicity + 3) ∣ S.u * lam ^ 2 * S.c ^ 3 := by
      rw [← S.H, hfac, hx, hy, hz, hk]
      exact ⟨k * y * z, by ring⟩
    have hdvd_w3 : lam ^ (3 * S.multiplicity + 3) ∣
        (S.u : 𝓞 K) * lam ^ (3 * S.multiplicity + 2) * w ^ 3 := by
      convert hc_extra using 1
      calc
        (S.u : 𝓞 K) * lam ^ (3 * S.multiplicity + 2) * w ^ 3 =
            S.u * lam ^ 2 * (lam ^ S.multiplicity * w) ^ 3 := by ring
        _ = S.u * lam ^ 2 * S.c ^ 3 := by rw [← hw]
    obtain ⟨t, ht⟩ := hdvd_w3
    have hlam_w3 : lam ∣ w ^ 3 := by
      refine ⟨(S.u⁻¹ : (𝓞 K)ˣ) * t, ?_⟩
      have hpow0 : lam ^ (3 * S.multiplicity + 2) ≠ 0 := pow_ne_zero _ hlam0
      apply mul_left_cancel₀ hpow0
      calc
        lam ^ (3 * S.multiplicity + 2) * w ^ 3 =
            (S.u⁻¹ : (𝓞 K)ˣ) * ((S.u : 𝓞 K) * lam ^ (3 * S.multiplicity + 2) * w ^ 3) := by
          simp [mul_left_comm, mul_assoc]
        _ = (S.u⁻¹ : (𝓞 K)ˣ) * (lam ^ (3 * S.multiplicity + 3) * t) := by rw [ht]
        _ = lam ^ (3 * S.multiplicity + 2) * (lam * ((S.u⁻¹ : (𝓞 K)ˣ) * t)) := by
          rw [pow_succ]; ring
    exact hlam_not_w (hlam_prime.dvd_of_dvd_pow hlam_w3)
  have h_assoc_ab_aηb : ∀ {p : 𝓞 K}, Prime p → p ∣ S.a + S.b → p ∣ S.a + (η : 𝓞 K) * S.b →
      Associated p lam := by
    intro p hp hpab hpaηb
    suffices p_lam : p ∣ lam from hp.associated_of_dvd hlam_prime p_lam
    by_contra hpnlam
    have hplamb : p ∣ lam * S.b := by
      have hdiff : lam * S.b = (S.a + (η : 𝓞 K) * S.b) - (S.a + S.b) := by rw [hη_coe]; ring
      exact hdiff ▸ dvd_sub hpaηb hpab
    have hpb : p ∣ S.b := (hp.dvd_or_dvd hplamb).resolve_left hpnlam
    have hpa : p ∣ S.a := by
      have ha_eq : S.a = (S.a + S.b) - S.b := by ring
      exact ha_eq ▸ dvd_sub hpab hpb
    exact hp.not_isUnit (S.coprime.isUnit_of_dvd' hpa hpb)
  have h_assoc_ab_aη2b : ∀ {p : 𝓞 K}, Prime p →
      p ∣ S.a + S.b → p ∣ S.a + (η : 𝓞 K) ^ 2 * S.b → Associated p lam := by
    intro p hp hpab hpaη2b
    suffices p_lam : p ∣ lam from hp.associated_of_dvd hlam_prime p_lam
    by_contra hpnlam
    have hplamb : p ∣ (-(η ^ 2 : (𝓞 K)ˣ) : 𝓞 K) * (lam * S.b) := by
      have hdiff : (-(η ^ 2 : (𝓞 K)ˣ) : 𝓞 K) * (lam * S.b) =
          (S.a + (η : 𝓞 K) ^ 2 * S.b) - (S.a + S.b) := by
        push_cast
        calc
          -(η : 𝓞 K) ^ 2 * (lam * S.b) =
              -((η : 𝓞 K) ^ 3) * S.b + (η : 𝓞 K) ^ 2 * S.b := by rw [hη_coe]; ring
          _ = (S.a + (η : 𝓞 K) ^ 2 * S.b) - (S.a + S.b) := by rw [hη3]; ring
      exact hdiff ▸ dvd_sub hpaη2b hpab
    have hplamb' : p ∣ lam * S.b := (-(η ^ 2 : (𝓞 K)ˣ)).isUnit.dvd_mul_left.mp hplamb
    have hpb : p ∣ S.b := (hp.dvd_or_dvd hplamb').resolve_left hpnlam
    have hpa : p ∣ S.a := by
      have ha_eq : S.a = (S.a + S.b) - S.b := by ring
      exact ha_eq ▸ dvd_sub hpab hpb
    exact hp.not_isUnit (S.coprime.isUnit_of_dvd' hpa hpb)
  have h_assoc_aηb_aη2b : ∀ {p : 𝓞 K}, Prime p →
      p ∣ S.a + (η : 𝓞 K) * S.b → p ∣ S.a + (η : 𝓞 K) ^ 2 * S.b → Associated p lam := by
    intro p hp hpaηb hpaη2b
    suffices p_lam : p ∣ lam from hp.associated_of_dvd hlam_prime p_lam
    by_contra hpnlam
    have hplamb : p ∣ (η : 𝓞 K) * (lam * S.b) := by
      have hdiff : (η : 𝓞 K) * (lam * S.b) =
          (S.a + (η : 𝓞 K) ^ 2 * S.b) - (S.a + (η : 𝓞 K) * S.b) := by rw [hη_coe]; ring
      exact hdiff ▸ dvd_sub hpaη2b hpaηb
    have hplamb' : p ∣ lam * S.b := η.isUnit.dvd_mul_left.mp hplamb
    have hpb : p ∣ S.b := (hp.dvd_or_dvd hplamb').resolve_left hpnlam
    have hpa : p ∣ S.a := by
      have ha_eq : S.a = (S.a + (η : 𝓞 K) * S.b) - (η : 𝓞 K) * S.b := by ring
      exact ha_eq ▸ dvd_sub hpaηb (dvd_mul_of_dvd_right hpb _)
    exact hp.not_isUnit (S.coprime.isUnit_of_dvd' hpa hpb)
  have hcop_fn : ∀ {r s t w0 : 𝓞 K}, ¬ lam ∣ r → ¬ lam ∣ s →
      (∀ {p : 𝓞 K}, Prime p → p ∣ t → p ∣ w0 → Associated p lam) →
      (∀ {q : 𝓞 K}, q ∣ r → q ∣ t) → (∀ {q : 𝓞 K}, q ∣ s → q ∣ w0) → IsCoprime r s := by
    intro r s t w0 hr hs Hp H₁ H₂
    refine isCoprime_of_prime_dvd (not_and.2 fun _ hz ↦ hs (by simp [hz]))
      fun p hp p_dvd_r p_dvd_s ↦ hr ?_
    rwa [← Associated.dvd_iff_dvd_left (Hp hp (H₁ p_dvd_r) (H₂ p_dvd_s))]
  have hcop_xy : IsCoprime x y := hcop_fn hlam_not_x hlam_not_y h_assoc_ab_aηb
    (fun hq ↦ hx ▸ hq.mul_left _) (fun hq ↦ hy ▸ hq.mul_left _)
  have hcop_xz : IsCoprime x z := hcop_fn hlam_not_x hlam_not_z h_assoc_ab_aη2b
    (fun hq ↦ hx ▸ hq.mul_left _) (fun hq ↦ hz ▸ hq.mul_left _)
  have hcop_yz : IsCoprime y z := hcop_fn hlam_not_y hlam_not_z h_assoc_aηb_aη2b
    (fun hq ↦ hy ▸ hq.mul_left _) (fun hq ↦ hz ▸ hq.mul_left _)
  have hxyz_eq : x * y * z = S.u * w ^ 3 := by
    have hpow0 : lam ^ (3 * S.multiplicity + 2) ≠ 0 := pow_ne_zero _ hlam0
    apply mul_left_cancel₀ hpow0
    calc
      lam ^ (3 * S.multiplicity + 2) * (x * y * z) =
          (lam ^ (3 * S.multiplicity) * x) * (lam * y) * (lam * z) := by ring
      _ = (S.a + S.b) * (S.a + (η : 𝓞 K) * S.b) * (S.a + (η : 𝓞 K) ^ 2 * S.b) := by
        rw [← hx, ← hy, ← hz]
      _ = S.a ^ 3 + S.b ^ 3 := hfac.symm
      _ = S.u * lam ^ 2 * S.c ^ 3 := S.H
      _ = S.u * lam ^ 2 * (lam ^ S.multiplicity * w) ^ 3 := by rw [hw]
      _ = lam ^ (3 * S.multiplicity + 2) * (S.u * w ^ 3) := by ring
  have hcop_xyz : IsCoprime (x * y) z := hcop_xz.mul_left hcop_yz
  have hassoc_w3 : Associated (w ^ 3) (x * y * z) := ⟨S.u, by rw [hxyz_eq, mul_comm]⟩
  obtain ⟨T, hT⟩ := exists_associated_pow_of_associated_pow_mul hcop_xyz hassoc_w3
  obtain ⟨X, u₁, hu1⟩ := exists_associated_pow_of_associated_pow_mul hcop_xy hT
  obtain ⟨Y, u₂, hu2⟩ :=
    exists_associated_pow_of_associated_pow_mul hcop_xy.symm (mul_comm y x ▸ hT)
  obtain ⟨Z, u₃, hu3⟩ := exists_associated_pow_of_associated_pow_mul hcop_xyz.symm
    (mul_comm (x * y) z ▸ hassoc_w3)
  have hX0 : X ≠ 0 := fun h ↦ hlam_not_x (by simp [← hu1, h])
  have hlam_not_X : ¬ lam ∣ X :=
    fun h ↦ hlam_not_x (hu1 ▸ dvd_mul_of_dvd_left (dvd_pow h (by decide)) _)
  have hlam_not_Y : ¬ lam ∣ Y :=
    fun h ↦ hlam_not_y (hu2 ▸ dvd_mul_of_dvd_left (dvd_pow h (by decide)) _)
  have hlam_not_Z : ¬ lam ∣ Z :=
    fun h ↦ hlam_not_z (hu3 ▸ dvd_mul_of_dvd_left (dvd_pow h (by decide)) _)
  have hcop_YZ : IsCoprime Y Z := by
    rw [← IsCoprime.pow_iff (m := 3) (n := 3) (by decide) (by decide),
      ← isCoprime_mul_unit_right_left u₂.isUnit, ← isCoprime_mul_unit_right_right u₃.isUnit,
      hu2, hu3]
    exact hcop_yz
  have hform1 : X ^ 3 * (u₁ : 𝓞 K) * lam ^ (3 * S.multiplicity) +
      Y ^ 3 * (u₂ : 𝓞 K) * lam * (η : 𝓞 K) +
      Z ^ 3 * (u₃ : 𝓞 K) * lam * (η : 𝓞 K) ^ 2 = 0 := by
    calc
      X ^ 3 * (u₁ : 𝓞 K) * lam ^ (3 * S.multiplicity) +
          Y ^ 3 * (u₂ : 𝓞 K) * lam * (η : 𝓞 K) +
          Z ^ 3 * (u₃ : 𝓞 K) * lam * (η : 𝓞 K) ^ 2 =
          (lam ^ (3 * S.multiplicity) * x) + (lam * y) * (η : 𝓞 K) + (lam * z) * (η : 𝓞 K) ^ 2 := by
        rw [hu1, hu2, hu3]; ring
      _ = (S.a + S.b) + (S.a + (η : 𝓞 K) * S.b) * (η : 𝓞 K) +
            (S.a + (η : 𝓞 K) ^ 2 * S.b) * (η : 𝓞 K) ^ 2 := by rw [← hx, ← hy, ← hz]
      _ = S.a * (1 + (η : 𝓞 K) + (η : 𝓞 K) ^ 2) + S.b * (1 + (η : 𝓞 K) ^ 2 + (η : 𝓞 K) ^ 4) := by
        ring
      _ = 0 := by
        have h1 : (1 : 𝓞 K) + (η : 𝓞 K) + (η : 𝓞 K) ^ 2 = 0 := by rw [hη2]; ring
        have h2 : (1 : 𝓞 K) + (η : 𝓞 K) ^ 2 + (η : 𝓞 K) ^ 4 = 0 := by
          calc
            (1 : 𝓞 K) + (η : 𝓞 K) ^ 2 + (η : 𝓞 K) ^ 4 =
                1 + (η : 𝓞 K) ^ 2 + (η : 𝓞 K) ^ 3 * (η : 𝓞 K) := by ring
            _ = 1 + (η : 𝓞 K) ^ 2 + (η : 𝓞 K) := by rw [hη3, one_mul]
            _ = 0 := by rw [hη2]; ring
        rw [h1, h2, mul_zero, mul_zero, add_zero]
  let u₄ : (𝓞 K)ˣ := η * u₃ * u₂⁻¹
  let u₅ : (𝓞 K)ˣ := -η ^ 2 * u₁ * u₂⁻¹
  have hform2 : Y ^ 3 + (u₄ : 𝓞 K) * Z ^ 3 =
      (u₅ : 𝓞 K) * lam ^ 2 * (lam ^ (S.multiplicity - 1) * X) ^ 3 := by
    have hmul_c : lam * (u₂ : 𝓞 K) * (η : 𝓞 K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hlam0 u₂.isUnit.ne_zero) (Units.isUnit η).ne_zero
    apply eq_of_sub_eq_zero
    apply mul_left_cancel₀ hmul_c
    rw [mul_zero]
    have hexp : 2 + 3 * (S.multiplicity - 1) = 3 * S.multiplicity - 1 := by omega
    have hadd1 : (3 * S.multiplicity - 1) + 1 = 3 * S.multiplicity := by omega
    calc
      lam * (u₂ : 𝓞 K) * (η : 𝓞 K) *
          (Y ^ 3 + (u₄ : 𝓞 K) * Z ^ 3 -
            (u₅ : 𝓞 K) * lam ^ 2 * (lam ^ (S.multiplicity - 1) * X) ^ 3) =
          Y ^ 3 * (u₂ : 𝓞 K) * lam * (η : 𝓞 K) +
            Z ^ 3 * (u₃ : 𝓞 K) * lam * (η : 𝓞 K) ^ 2 * ((u₂ : 𝓞 K) * (u₂⁻¹ : (𝓞 K)ˣ)) +
            X ^ 3 * (u₁ : 𝓞 K) * (lam * lam ^ (2 + 3 * (S.multiplicity - 1))) *
              ((u₂ : 𝓞 K) * (u₂⁻¹ : (𝓞 K)ˣ)) * (η : 𝓞 K) ^ 3 := by
        dsimp [u₄, u₅]
        ring
      _ = Y ^ 3 * (u₂ : 𝓞 K) * lam * (η : 𝓞 K) +
            Z ^ 3 * (u₃ : 𝓞 K) * lam * (η : 𝓞 K) ^ 2 +
            X ^ 3 * (u₁ : 𝓞 K) * lam ^ (3 * S.multiplicity) := by
        rw [Units.mul_inv, mul_one, mul_one, hη3, mul_one, hexp, ← pow_succ', hadd1]
      _ = X ^ 3 * (u₁ : 𝓞 K) * lam ^ (3 * S.multiplicity) +
            Y ^ 3 * (u₂ : 𝓞 K) * lam * (η : 𝓞 K) +
            Z ^ 3 * (u₃ : 𝓞 K) * lam * (η : 𝓞 K) ^ 2 := by ring
      _ = 0 := hform1
  have hu4_eq : u₄ = 1 ∨ u₄ = -1 := by
    apply eq_one_or_neg_one_of_unit_of_congruent hζ
    have hlam_eq : hζ.toInteger - 1 = lam := rfl
    have hlam2_4 : lam ^ 2 ∣ lam ^ 4 := ⟨lam ^ 2, by ring⟩
    obtain ⟨X0, hX0⟩ : lam ^ 2 ∣ (u₅ : 𝓞 K) * lam ^ 2 * (lam ^ (S.multiplicity - 1) * X) ^ 3 :=
      ⟨(u₅ : 𝓞 K) * (lam ^ (S.multiplicity - 1) * X) ^ 3, by ring⟩
    rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ hlam_not_Y with
      HY | HY <;>
    rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ hlam_not_Z with
      HZ | HZ <;>
    have HY2 := hlam2_4.trans (hlam_eq ▸ HY) <;>
    have HZ2 := hlam2_4.trans (hlam_eq ▸ HZ) <;>
    rcases HY2 with ⟨Y0, hY0⟩ <;> rcases HZ2 with ⟨Z0, hZ0⟩
    · refine ⟨-1, X0 - Y0 - u₄ * Z0, ?_⟩
      change (u₄ : 𝓞 K) - (-1 : ℤ) = lam ^ 2 * (X0 - Y0 - (u₄ : 𝓞 K) * Z0)
      push_cast
      linear_combination hform2 + hX0 - hY0 - (u₄ : 𝓞 K) * hZ0
    · refine ⟨1, -X0 + Y0 + u₄ * Z0, ?_⟩
      change (u₄ : 𝓞 K) - (1 : ℤ) = lam ^ 2 * (-X0 + Y0 + (u₄ : 𝓞 K) * Z0)
      push_cast
      linear_combination -hform2 - hX0 + hY0 + (u₄ : 𝓞 K) * hZ0
    · refine ⟨1, X0 - Y0 - u₄ * Z0, ?_⟩
      change (u₄ : 𝓞 K) - (1 : ℤ) = lam ^ 2 * (X0 - Y0 - (u₄ : 𝓞 K) * Z0)
      push_cast
      linear_combination hform2 + hX0 - hY0 - (u₄ : 𝓞 K) * hZ0
    · refine ⟨-1, -X0 + Y0 + u₄ * Z0, ?_⟩
      change (u₄ : 𝓞 K) - (-1 : ℤ) = lam ^ 2 * (-X0 + Y0 + (u₄ : 𝓞 K) * Z0)
      push_cast
      linear_combination -hform2 - hX0 + hY0 + (u₄ : 𝓞 K) * hZ0
  have hu4_sq : (u₄ : 𝓞 K) ^ 2 = 1 := by
    rcases hu4_eq with h | h <;> simp [h]
  let c' : 𝓞 K := lam ^ (S.multiplicity - 1) * X
  let S'new : ThreeMulSolution' hζ :=
    { a := Y
      b := (u₄ : 𝓞 K) * Z
      c := c'
      u := u₅
      ha := hlam_not_Y
      hb := fun h ↦ hlam_not_Z (Units.dvd_mul_left.1 h)
      hc := mul_ne_zero (pow_ne_zero _ hlam0) hX0
      coprime := (isCoprime_mul_unit_left_right u₄.isUnit _ _).2 hcop_YZ
      H := by
        calc
          Y ^ 3 + ((u₄ : 𝓞 K) * Z) ^ 3 = Y ^ 3 + (u₄ : 𝓞 K) ^ 2 * (u₄ : 𝓞 K) * Z ^ 3 := by ring
          _ = Y ^ 3 + (u₄ : 𝓞 K) * Z ^ 3 := by rw [hu4_sq, one_mul]
          _ = (u₅ : 𝓞 K) * lam ^ 2 * c' ^ 3 := hform2 }
  obtain ⟨S₁, hS₁⟩ := three_mul_exists_solution S'new
  refine ⟨S₁, ?_⟩
  rw [hS₁]
  have hmult_c' : _root_.multiplicity lam c' = S.multiplicity - 1 := by
    refine multiplicity_eq_of_dvd_of_not_dvd (by simp [c']) fun h ↦ hlam_not_X ?_
    obtain ⟨k, hk⟩ := h
    change lam ^ (S.multiplicity - 1) * X = lam ^ (S.multiplicity - 1 + 1) * k at hk
    rw [pow_succ, mul_assoc] at hk
    exact ⟨k, mul_left_cancel₀ (pow_ne_zero (S.multiplicity - 1) hlam0) hk⟩
  rw [hmult_c']
  omega

private lemma three_mul_int_absurd (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {a₁ b₁ c₁ : ℤ} (hc1_ne : c₁ ≠ 0)
    (heq1 : a₁ ^ 3 + b₁ ^ 3 = 3 * c₁ ^ 3) (hcop_ab : IsCoprime a₁ b₁)
    (h3a : ¬ (3 : ℤ) ∣ a₁) (h3b : ¬ (3 : ℤ) ∣ b₁) : False := by
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  let η : (𝓞 K)ˣ := (IsPrimitiveRoot.isUnit hζ.toInteger_isPrimitiveRoot (by decide)).unit
  have hη_coe : (η : 𝓞 K) = hζ.toInteger := coe_eta hζ
  have hη2 : (η : 𝓞 K) ^ 2 = -(η : 𝓞 K) - 1 := eta_sq hζ
  have hη3 : (η : 𝓞 K) ^ 3 = 1 := by rw [hη_coe]; exact hζ.toInteger_cube_eq_one
  have hthree : (3 : 𝓞 K) = -((η : 𝓞 K) ^ 2) * (hζ.toInteger - 1) ^ 2 := by
    symm
    calc
      -((η : 𝓞 K) ^ 2) * (hζ.toInteger - 1) ^ 2 =
          -((η : 𝓞 K) ^ 2) * ((η : 𝓞 K) ^ 2 - 2 * (η : 𝓞 K) + 1) := by rw [hη_coe]; ring
      _ = -((η : 𝓞 K) ^ 2) * (-3 * (η : 𝓞 K)) := by rw [hη2]; ring
      _ = 3 * (η : 𝓞 K) ^ 3 := by ring
      _ = 3 := by rw [hη3, mul_one]
  have ha1_lam : ¬ (hζ.toInteger - 1) ∣ (a₁ : 𝓞 K) := fun hdvd ↦ h3a <| by
    rwa [← Ideal.norm_dvd_iff (hζ.prime_norm_toInteger_sub_one_of_prime_ne_two' (by decide)),
      hζ.norm_toInteger_sub_one_of_prime_ne_two' (by decide)] at hdvd
  have hb1_lam : ¬ (hζ.toInteger - 1) ∣ (b₁ : 𝓞 K) := fun hdvd ↦ h3b <| by
    rwa [← Ideal.norm_dvd_iff (hζ.prime_norm_toInteger_sub_one_of_prime_ne_two' (by decide)),
      hζ.norm_toInteger_sub_one_of_prime_ne_two' (by decide)] at hdvd
  let S' : ThreeMulSolution' hζ :=
    { a := a₁
      b := b₁
      c := c₁
      u := -(η ^ 2)
      ha := ha1_lam
      hb := hb1_lam
      hc := by simpa using hc1_ne
      coprime := IsCoprime.intCast hcop_ab
      H := by
        have heq_ok : (a₁ : 𝓞 K) ^ 3 + (b₁ : 𝓞 K) ^ 3 = (3 : 𝓞 K) * (c₁ : 𝓞 K) ^ 3 := by
          exact_mod_cast heq1
        rw [heq_ok, hthree]
        push_cast
        ring }
  obtain ⟨S, -⟩ := three_mul_exists_solution S'
  obtain ⟨Smin, hSmin⟩ := S.exists_minimal
  obtain ⟨Snext, hSnext⟩ := three_mul_descent Smin
  exact absurd (hSmin Snext) (not_le_of_gt hSnext)

end ThreeMulCubeDescent

/-- **Euler–Legendre theorem** on $a^3 + b^3 = 3 c^3$: the only integer solutions satisfy $c = 0$
and $a = -b$. -/
theorem Int.cube_add_cube_eq_three_mul_cube_imp {a b c : ℤ} (h : a ^ 3 + b ^ 3 = 3 * c ^ 3) :
    c = 0 ∧ a = -b := by
  have hc0 : c = 0 := by
    by_contra hc_ne
    let g : ℕ := Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hc_ne)
    obtain ⟨a₁, ha1⟩ := (Int.natCast_dvd.mpr
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) : (g : ℤ) ∣ a)
    obtain ⟨b₁, hb1⟩ := (Int.natCast_dvd.mpr
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) : (g : ℤ) ∣ b)
    obtain ⟨c₁, hc1⟩ := (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _) : (g : ℤ) ∣ c)
    have hc1_ne : c₁ ≠ 0 := fun h0 ↦ hc_ne (by rw [hc1, h0, mul_zero])
    have heq1 : a₁ ^ 3 + b₁ ^ 3 = 3 * c₁ ^ 3 := by
      have hg3 : (g : ℤ) ^ 3 ≠ 0 := by positivity
      apply mul_left_cancel₀ hg3
      calc
        (g : ℤ) ^ 3 * (a₁ ^ 3 + b₁ ^ 3) = a ^ 3 + b ^ 3 := by rw [ha1, hb1]; ring
        _ = 3 * c ^ 3 := h
        _ = (g : ℤ) ^ 3 * (3 * c₁ ^ 3) := by rw [hc1]; ring
    have hgcd1 : Nat.gcd (Nat.gcd a₁.natAbs b₁.natAbs) c₁.natAbs = 1 := by
      have ha' : a.natAbs = g * a₁.natAbs := by rw [ha1, Int.natAbs_mul]; rfl
      have hb' : b.natAbs = g * b₁.natAbs := by rw [hb1, Int.natAbs_mul]; rfl
      have hc' : c.natAbs = g * c₁.natAbs := by rw [hc1, Int.natAbs_mul]; rfl
      have hmul : g * Nat.gcd (Nat.gcd a₁.natAbs b₁.natAbs) c₁.natAbs = g := by
        calc
          g * Nat.gcd (Nat.gcd a₁.natAbs b₁.natAbs) c₁.natAbs =
              Nat.gcd (g * Nat.gcd a₁.natAbs b₁.natAbs) (g * c₁.natAbs) :=
            (Nat.gcd_mul_left g _ _).symm
          _ = Nat.gcd (Nat.gcd (g * a₁.natAbs) (g * b₁.natAbs)) (g * c₁.natAbs) := by
            rw [← Nat.gcd_mul_left]
          _ = Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs := by rw [← ha', ← hb', ← hc']
          _ = g := rfl
      exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (mul_one g).symm)
    have hcop_ab : IsCoprime a₁ b₁ := by
      rw [Int.isCoprime_iff_nat_coprime]
      by_contra hnc
      obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpa_z : (p : ℤ) ∣ a₁ := Int.natCast_dvd.mpr hpa
      have hpb_z : (p : ℤ) ∣ b₁ := Int.natCast_dvd.mpr hpb
      have hp_dvd_3c3 : (p : ℤ) ^ 3 ∣ 3 * c₁ ^ 3 := by
        rw [← heq1]
        exact dvd_add (pow_dvd_pow_of_dvd hpa_z 3) (pow_dvd_pow_of_dvd hpb_z 3)
      by_cases hpc : p ∣ c₁.natAbs
      · exact hp.ne_one (Nat.dvd_one.mp (hgcd1 ▸ Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpc))
      · have hpc_z : ¬ (p : ℤ) ∣ c₁ := fun h ↦ hpc (Int.natCast_dvd.mp h)
        have hp_dvd_3 : (p : ℤ) ^ 3 ∣ 3 :=
          ((hp_int.coprime_iff_not_dvd.mpr hpc_z).pow_left.pow_right).dvd_of_dvd_mul_right
            hp_dvd_3c3
        have hp3_nat : p ^ 3 ∣ 3 := Int.natCast_dvd_natCast.mp hp_dvd_3
        have hp2 : 2 ≤ p := hp.two_le
        have : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
        have : p ^ 3 ≤ 3 := Nat.le_of_dvd (by decide) hp3_nat
        omega
    have h3a : ¬ (3 : ℤ) ∣ a₁ := by
      intro ⟨k, hk⟩
      have h3b3 : (3 : ℤ) ∣ b₁ ^ 3 := by
        refine ⟨c₁ ^ 3 - 9 * k ^ 3, ?_⟩
        linear_combination heq1 - (a₁ ^ 2 + 3 * a₁ * k + 9 * k ^ 2) * hk
      have h3b : (3 : ℤ) ∣ b₁ := Int.prime_three.dvd_of_dvd_pow h3b3
      exact Int.prime_three.not_isUnit (hcop_ab.isUnit_of_dvd' ⟨k, hk⟩ h3b)
    have h3b : ¬ (3 : ℤ) ∣ b₁ := by
      intro ⟨k, hk⟩
      have h3a3 : (3 : ℤ) ∣ a₁ ^ 3 := by
        refine ⟨c₁ ^ 3 - 9 * k ^ 3, ?_⟩
        linear_combination heq1 - (b₁ ^ 2 + 3 * b₁ * k + 9 * k ^ 2) * hk
      have h3a' : (3 : ℤ) ∣ a₁ := Int.prime_three.dvd_of_dvd_pow h3a3
      exact Int.prime_three.not_isUnit (hcop_ab.isUnit_of_dvd' h3a' ⟨k, hk⟩)
    have : NeZero ((3 : ℕ) : ℚ) := ⟨by decide⟩
    have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
      CyclotomicField.isCyclotomicExtension (n := 3) (K := ℚ)
    have : NumberField (CyclotomicField 3 ℚ) := IsCyclotomicExtension.numberField {3} ℚ _
    exact three_mul_int_absurd (CyclotomicField 3 ℚ) hc1_ne heq1 hcop_ab h3a h3b
  subst hc0
  have hab : (a + b) * (a ^ 2 - a * b + b ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hab with hab0 | hq0
  · exact ⟨rfl, add_eq_zero_iff_eq_neg.mp hab0⟩
  · have hsum_sq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * hq0
    have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a - b)]
    have ha0 : a = 0 := by nlinarith
    exact ⟨rfl, by rw [ha0, hb0, neg_zero]⟩

/-- Characterization of integer solutions to $a^3 + b^3 = 3 c^3$. -/
theorem Int.cube_add_cube_eq_three_mul_cube_iff {a b c : ℤ} :
    a ^ 3 + b ^ 3 = 3 * c ^ 3 ↔ a = -b ∧ c = 0 := by
  refine ⟨fun h ↦ (Int.cube_add_cube_eq_three_mul_cube_imp h).symm, ?_⟩
  rintro ⟨rfl, rfl⟩
  ring
