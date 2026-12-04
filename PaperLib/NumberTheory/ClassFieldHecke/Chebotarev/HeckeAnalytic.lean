/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeMellin
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.NumberTheory.LSeries.Conjugate
public import TauCeti.NumberTheory.LSeries.Landau

/-!
# Nonvanishing of primitive Hecke L-functions on `Re s ≥ 1` and `Re s ≤ 0`

Building on the analytic continuation, functional equation, and Mellin identity in
`HeckeCompletion` and `HeckeMellin`, this module proves that every primitive Hecke L-function
`heckeL ψ` is nonzero on `Re s ≥ 1` (combining the Euler product for `Re s > 1`, the `3-4-1`
method for `s = 1 + it` with `t ≠ 0` or `ψ^2 ≠ 1`, and Landau's theorem for real quadratic
characters at `s = 1`), and deduces that every zero of `entireHeckeL ψ` lies in the open
critical strip `0 < Re ρ < 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  Set TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate ComplexOrder ENNReal nonZeroDivisors NumberField Topology

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 5. Nonvanishing on `Re s ≥ 1` and `Re s ≤ 0` -/

/-- Nonnegativity and square-ideal lower bound for `1 * ψ` when `ψ^2 = 1`. -/
private theorem convolution_one_quadratic_nonneg_and_sq_ge_one
    (ψ : PrimitiveRayClassCharacter K) (hsq : ψ.character ^ 2 = 1) :
    (∀ I : (Ideal (𝓞 K))⁰,
      0 ≤ (IdealArithmeticFunction.convolution 1
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) I) ∧
    (∀ I : (Ideal (𝓞 K))⁰,
      1 ≤ ((IdealArithmeticFunction.convolution 1
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) (I * I)).re) := by
  classical
  set χ : IdealArithmeticFunction K := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  set f : IdealArithmeticFunction K := IdealArithmeticFunction.convolution 1 χ
  have hχ_mult : χ.IsMultiplicative := by
    refine ⟨?_, fun {A B} _ ↦ ?_⟩
    · simp only [χ, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
        RayClassCharacter.val_toUnitaryIdealWeight, Submonoid.coe_one, map_one]
    · simp only [χ, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
        RayClassCharacter.val_toUnitaryIdealWeight, Submonoid.coe_mul, map_mul]
  have h1_mult : (1 : IdealArithmeticFunction K).IsMultiplicative :=
    ⟨rfl, fun _ ↦ (mul_one 1).symm⟩
  have hf_mult : f.IsMultiplicative := h1_mult.convolution hχ_mult
  have hχ_val (I : (Ideal (𝓞 K))⁰) : χ I = 0 ∨ χ I = 1 ∨ χ I = -1 := by
    simp only [χ, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      RayClassCharacter.val_toUnitaryIdealWeight]
    by_cases hp : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) ψ.conductor.support
    · rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hp,
        RayClassCharacter.onIdeals_apply]
      set z : ℂ := (ψ.character (idealClass ψ.conductor
        ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
          (Ideal.isPrimeTo_iff.mp hp)⟩) : ℂ)
      have hz2 : z ^ 2 = 1 := by
        have h := congrArg (fun c : RayClassCharacter ψ.conductor ↦
          (c (idealClass ψ.conductor ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
            (Ideal.isPrimeTo_iff.mp hp)⟩) : ℂ)) hsq
        simpa only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.one_apply,
          Units.val_one, z] using h
      rcases sq_eq_one_iff.mp hz2 with h1 | hm1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr hm1)
    · exact Or.inl (RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hp)
  have hχ_pow (P : (Ideal (𝓞 K))⁰) (j : ℕ) : χ (P ^ j) = (χ P) ^ j := by
    induction j with
    | zero =>
      simp only [pow_zero]
      exact hχ_mult.map_one
    | succ j ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [χ, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
        RayClassCharacter.val_toUnitaryIdealWeight, Submonoid.coe_mul, map_mul]
  -- Evaluate `f (P ^ k)` for a prime ideal `P`!
  have hf_prime_pow (P : (Ideal (𝓞 K))⁰) (hP : Prime (P : Ideal (𝓞 K))) (k : ℕ) :
      0 ≤ f (P ^ k) ∧ (Even k → 1 ≤ (f (P ^ k)).re) := by
    have hdiv_eq : f (P ^ k) = ∑ j ∈ Finset.range (k + 1), (χ P) ^ j := by
      simp only [f, IdealArithmeticFunction.convolution_apply]
      symm
      refine Finset.sum_nbij (fun j ↦ (P ^ (k - j), P ^ j)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [TauCeti.Ideal.mem_divisorsAntidiagonal, ← pow_add,
          Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      · intro i _ j _ hij
        have hp2 : ((P : Ideal (𝓞 K)) ^ i) = (P : Ideal (𝓞 K)) ^ j := by
          simpa only [SubmonoidClass.coe_pow] using
            congrArg (fun p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ ↦ (p.2 : Ideal (𝓞 K))) hij
        have hP_gt : 1 < Ideal.absNorm (P : Ideal (𝓞 K)) := by
          refine lt_of_le_of_ne (Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors P)) ?_
          intro h1
          exact hP.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h1.symm))
        have hnorm : (Ideal.absNorm (P : Ideal (𝓞 K))) ^ i =
            (Ideal.absNorm (P : Ideal (𝓞 K))) ^ j := by
          simpa only [map_pow] using congrArg Ideal.absNorm hp2
        exact Nat.pow_right_injective hP_gt hnorm
      · intro p hp
        have hp' : (p.1 : Ideal (𝓞 K)) * (p.2 : Ideal (𝓞 K)) = (P : Ideal (𝓞 K)) ^ k := by
          simpa only [Submonoid.coe_mul, SubmonoidClass.coe_pow] using
            congrArg Subtype.val (TauCeti.Ideal.mem_divisorsAntidiagonal.mp hp)
        have hdvd : (p.2 : Ideal (𝓞 K)) ∣ (P : Ideal (𝓞 K)) ^ k :=
          ⟨(p.1 : Ideal (𝓞 K)), by rw [mul_comm, hp']⟩
        obtain ⟨j, hjk, hassoc⟩ := (dvd_prime_pow hP k).mp hdvd
        obtain ⟨u, hu⟩ := hassoc
        have hp2_val : (p.2 : Ideal (𝓞 K)) = (P : Ideal (𝓞 K)) ^ j := by
          have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
          simpa only [hu1, Ideal.mul_top] using hu
        have hp2 : p.2 = P ^ j :=
          Subtype.ext (by simpa only [SubmonoidClass.coe_pow] using hp2_val)
        have hp1 : p.1 = P ^ (k - j) := by
          apply Subtype.ext
          apply mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero (P ^ j))
          rw [← hp2, hp', hp2_val]
          simp only [SubmonoidClass.coe_pow, ← pow_add, Nat.sub_add_cancel hjk]
        exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjk), Prod.ext hp1.symm hp2.symm⟩
      · intro j _
        simp only [Pi.one_apply, one_mul, hχ_pow]
    rcases hχ_val P with h0 | h1 | hm1
    · rw [hdiv_eq]
      have hsum : ∑ j ∈ Finset.range (k + 1), (0 : ℂ) ^ j = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [zero_pow hj]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
      rw [h0, hsum]
      exact ⟨zero_le_one, fun _ ↦ le_refl 1⟩
    · rw [hdiv_eq, h1]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      refine ⟨by exact_mod_cast Nat.zero_le _, fun _ ↦ ?_⟩
      simp only [Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · rw [hdiv_eq, hm1]
      have hsum : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j = if Even k then 1 else 0 := by
        clear hdiv_eq
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hm : Even m
          · have hnot : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
            simp only [hm, ↓reduceIte, hnot, hm.neg_one_pow, pow_succ]
            ring
          · have hev : Even (m + 1) := by rwa [Nat.even_add_one]
            have hodd : Odd m := Nat.not_even_iff_odd.mp hm
            simp only [hm, ↓reduceIte, hev, hodd.neg_one_pow, pow_succ]
            ring
      rw [hsum]
      by_cases hk : Even k
      · simp [hk]
      · simp [hk]
  have h_assoc_eq {A B : Ideal (𝓞 K)} (h : Associated A B) : A = B := by
    obtain ⟨u, rfl⟩ := h
    rw [Ideal.isUnit_iff.mp u.isUnit, Ideal.mul_top]
  have h_norm_self (A : Ideal (𝓞 K)) : normalize A = A :=
    h_assoc_eq (normalize_associated A)
  -- Strong induction on `Ideal.absNorm I`!
  have hmain : ∀ n : ℕ, ∀ I : (Ideal (𝓞 K))⁰, Ideal.absNorm (I : Ideal (𝓞 K)) = n →
      0 ≤ f I ∧ (∀ J : (Ideal (𝓞 K))⁰, I = J * J → 1 ≤ (f I).re) := by
    intro n
    refine Nat.strongRecOn n fun n ih I hn ↦ ?_
    by_cases hI1 : I = 1
    · subst hI1
      rw [hf_mult.map_one]
      exact ⟨zero_le_one, fun _ _ ↦ by simp⟩
    · have hIne_top : (I : Ideal (𝓞 K)) ≠ ⊤ :=
        fun ht ↦ hI1 (Subtype.ext (ht.trans Ideal.one_eq_top.symm))
      obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal (I : Ideal (𝓞 K)) hIne_top
      have hPprime : Prime P := Ideal.prime_of_isPrime
        (fun hbot ↦ nonZeroDivisors.coe_ne_zero I (le_bot_iff.mp (hbot ▸ hIP))) hPmax.isPrime
      let P₀ : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hPprime.ne_zero⟩
      set k := (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).count P
      have hP_nf : UniqueFactorizationMonoid.normalizedFactors P = {P} := by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible,
          h_norm_self]
      have hPpow_nf (j : ℕ) :
          UniqueFactorizationMonoid.normalizedFactors (P ^ j) = Multiset.replicate j P := by
        rw [UniqueFactorizationMonoid.normalizedFactors_pow, hP_nf, Multiset.nsmul_singleton]
      have hpow_dvd_iff {A : Ideal (𝓞 K)} (hA : A ≠ 0) (j : ℕ) :
          P ^ j ∣ A ↔ j ≤ (UniqueFactorizationMonoid.normalizedFactors A).count P := by
        rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero j hPprime.ne_zero) hA, hPpow_nf, Multiset.le_iff_count]
        constructor
        · intro h; simpa [Multiset.count_replicate_self] using h P
        · intro h Q
          by_cases hQ : Q = P
          · subst hQ; simpa [Multiset.count_replicate_self] using h
          · simp [Multiset.count_replicate, Ne.symm hQ]
      have hk_pos : 0 < k := by
        have h1 : P ^ 1 ∣ (I : Ideal (𝓞 K)) := by simpa using Ideal.dvd_iff_le.mpr hIP
        exact (hpow_dvd_iff (nonZeroDivisors.coe_ne_zero I) 1).mp h1
      have hPk_dvd : P ^ k ∣ (I : Ideal (𝓞 K)) :=
        (hpow_dvd_iff (nonZeroDivisors.coe_ne_zero I) k).mpr le_rfl
      obtain ⟨J_raw, hJ_eq⟩ := hPk_dvd
      have hJ_ne : J_raw ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero I (by rw [hJ_eq, h0, mul_zero])
      let J : (Ideal (𝓞 K))⁰ := ⟨J_raw, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩
      have hIJ : I = P₀ ^ k * J := Subtype.ext (by simpa [SubmonoidClass.coe_pow] using hJ_eq)
      have hP_ndvd_J : ¬ P ∣ J_raw := by
        intro hPJ
        have h1 : P ^ (k + 1) ∣ (I : Ideal (𝓞 K)) := by
          obtain ⟨R, hR⟩ := hPJ
          refine ⟨R, ?_⟩
          rw [hJ_eq, hR, pow_succ]
          ring
        have h2 := (hpow_dvd_iff (nonZeroDivisors.coe_ne_zero I) (k + 1)).mp h1
        omega
      have hrel : IsRelPrime ((P₀ ^ k : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) (J : Ideal (𝓞 K)) := by
        have hcoe : ((P₀ ^ k : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = P ^ k := by simp [P₀]
        rw [hcoe]
        exact (hPprime.irreducible.isRelPrime_iff_not_dvd.mpr hP_ndvd_J).pow_left
      have hN_lt : Ideal.absNorm (J : Ideal (𝓞 K)) < n := by
        rw [← hn, hIJ, Submonoid.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
        have hPN : 1 < Ideal.absNorm P := by
          refine lt_of_le_of_ne (Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors P₀)) ?_
          intro h1
          exact hPprime.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h1.symm))
        have hPkN : 1 < Ideal.absNorm P ^ k := one_lt_pow₀ hPN hk_pos.ne'
        have hJN : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) := Ideal.absNorm_pos_of_nonZeroDivisors J
        exact lt_mul_of_one_lt_left hJN hPkN
      have hJ_ih := ih (Ideal.absNorm (J : Ideal (𝓞 K))) hN_lt J rfl
      have hPk_ih := hf_prime_pow P₀ hPprime k
      rw [hIJ, hf_mult.map_mul_of_isRelPrime hrel]
      refine ⟨mul_nonneg hPk_ih.1 hJ_ih.1, fun L hL ↦ ?_⟩
      -- If `P₀^k * J = L * L`, then `k` is even and `J = M * M`!
      have hfact_L :
          (UniqueFactorizationMonoid.normalizedFactors
              ((L * L : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))).count P =
            2 * (UniqueFactorizationMonoid.normalizedFactors (L : Ideal (𝓞 K))).count P := by
        rw [Submonoid.coe_mul, UniqueFactorizationMonoid.normalizedFactors_mul
          (nonZeroDivisors.coe_ne_zero L) (nonZeroDivisors.coe_ne_zero L), Multiset.count_add,
          two_mul]
      have hk_even : Even k := by
        have hkeq : k =
            2 * (UniqueFactorizationMonoid.normalizedFactors (L : Ideal (𝓞 K))).count P := by
          simp only [k]
          rw [hIJ, hL, hfact_L]
        exact ⟨(UniqueFactorizationMonoid.normalizedFactors (L : Ideal (𝓞 K))).count P, by omega⟩
      obtain ⟨m, hm⟩ := hk_even
      have hm_eq :
          (UniqueFactorizationMonoid.normalizedFactors (L : Ideal (𝓞 K))).count P = m := by
        have hkeq : k =
            2 * (UniqueFactorizationMonoid.normalizedFactors (L : Ideal (𝓞 K))).count P := by
          simp only [k]; rw [hIJ, hL, hfact_L]
        omega
      have hPm_dvd_L : P ^ m ∣ (L : Ideal (𝓞 K)) :=
        (hpow_dvd_iff (nonZeroDivisors.coe_ne_zero L) m).mpr (le_of_eq hm_eq.symm)
      obtain ⟨M_raw, hM_eq⟩ := hPm_dvd_L
      have hM_ne : M_raw ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero L (by rw [hM_eq, h0, mul_zero])
      let M : (Ideal (𝓞 K))⁰ := ⟨M_raw, mem_nonZeroDivisors_of_ne_zero hM_ne⟩
      have hJ_sq : J = M * M := by
        apply Subtype.ext
        apply mul_left_cancel₀ (pow_ne_zero k hPprime.ne_zero)
        have h1 : P ^ k * (J : Ideal (𝓞 K)) = (L : Ideal (𝓞 K)) * (L : Ideal (𝓞 K)) := by
          simpa [SubmonoidClass.coe_pow, Submonoid.coe_mul, P₀] using congrArg Subtype.val hL
        rw [h1, hM_eq, hm, Submonoid.coe_mul, pow_add]
        ring
      have hre_mul : (f (P₀ ^ k) * f J).re = (f (P₀ ^ k)).re * (f J).re := by
        rw [Complex.mul_re, ← (Complex.le_def.mp hPk_ih.1).2, ← (Complex.le_def.mp hJ_ih.1).2]
        simp
      rw [hre_mul]
      exact one_le_mul_of_one_le_of_one_le (hPk_ih.2 ⟨m, hm⟩) (hJ_ih.2 M hJ_sq)
  exact ⟨fun I ↦ (hmain _ I rfl).1, fun I ↦ (hmain _ (I * I) rfl).2 I rfl⟩

/-- Nonvanishing at `s = 1` for a real primitive character `ψ ≠ 1` (`ψ.character ^ 2 = 1`),
via Landau's theorem (`TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn`). -/
private theorem heckeL_one_ne_zero_of_sq_eq_one {ψ : PrimitiveRayClassCharacter K}
    (hψ : ψ ≠ 1) (hsq : ψ.character ^ 2 = 1) : heckeL ψ 1 ≠ 0 := by
  intro hzero
  set χ : IdealArithmeticFunction K := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  set f : IdealArithmeticFunction K := IdealArithmeticFunction.convolution 1 χ
  set a : ℕ → ℂ := ⇑(normCoeff K f)
  obtain ⟨hf_nn, hf_sq⟩ := convolution_one_quadratic_nonneg_and_sq_ge_one ψ hsq
  have ha_nn : 0 ≤ a := fun n ↦ by
    simp only [a, normCoeff_eq_sum_normFiber]
    exact Finset.sum_nonneg fun I _ ↦ hf_nn I
  have hsum_f {z : ℂ} (hz : 1 < z.re) : Summable (idealTerm K f z) :=
    summable_idealTerm_convolution
      (UnitaryIdealWeight.toIdealArithmeticFunction_one (K := K) ▸
        summable_idealTerm_of_unitary_of_one_lt_re (1 : UnitaryIdealWeight K) hz)
      (summable_idealTerm_of_unitary_of_one_lt_re ψ.character.toUnitaryIdealWeight hz)
  have hLa {z : ℂ} (hz : 1 < z.re) :
      LSeries a z = dedekindZeta K z * heckeLSeries ψ z := by
    rw [LSeries_normCoeff K (hsum_f hz)]
    have hconv := tsum_idealTerm_convolution
      (UnitaryIdealWeight.toIdealArithmeticFunction_one (K := K) ▸
        summable_idealTerm_of_unitary_of_one_lt_re (1 : UnitaryIdealWeight K) hz)
      (summable_idealTerm_of_unitary_of_one_lt_re ψ.character.toUnitaryIdealWeight hz)
    rw [show f = IdealArithmeticFunction.convolution 1 χ from rfl, hconv,
      ← UnitaryIdealWeight.toIdealArithmeticFunction_one (K := K),
      ← LSeries_normCoeff K (summable_idealTerm_of_unitary_of_one_lt_re
        (1 : UnitaryIdealWeight K) hz),
      ← LSeries_normCoeff K (summable_idealTerm_of_unitary_of_one_lt_re
        ψ.character.toUnitaryIdealWeight hz),
      UnitaryIdealWeight.toIdealArithmeticFunction_one, dedekindZeta_eq_LSeries_normCoeff_one,
      heckeLSeries_def]
  have habs_le_one : LSeries.abscissaOfAbsConv a ≤ 1 := by
    refine EReal.le_of_forall_lt_iff_le.mp fun x hx ↦ ?_
    have hx1 : (1 : ℝ) < x := by exact_mod_cast hx
    have hs := (LSeriesSummable_normCoeff K
      (hsum_f (z := (x : ℂ)) (by simpa using hx1))).abscissaOfAbsConv_le
    simpa using hs
  have hfin : LSeries.abscissaOfAbsConv a ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top 1) habs_le_one
  -- Define analytic continuation `F(z) = heckeLReg1 K z * dslope (heckeL ψ) 1 z` on `Re z > 0`.
  set F : ℂ → ℂ := fun z ↦ heckeLReg1 K z * dslope (heckeL ψ) 1 z
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hd1 := differentiableAt_heckeLReg1 (K := K) hz0
    have hd2 : DifferentiableAt ℂ (dslope (heckeL ψ) 1) z :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (differentiable_heckeL_of_ne_one hψ).differentiableOn).differentiableAt Filter.univ_mem
    exact (hd1.mul hd2).differentiableWithinAt
  have hF_eq : ∀ z : ℂ, 0 < z.re → LSeries.abscissaOfAbsConv a < z.re → F z = LSeries a z := by
    -- By the identity theorem on `{w | abscissaOfAbsConv a < w.re ∧ 0 < w.re}`.
    intro z hz habsz
    have hU_open : IsOpen {w : ℂ | LSeries.abscissaOfAbsConv a < w.re ∧ 0 < w.re} :=
      (isOpen_lt continuous_const (EReal.continuous_coe_iff.mpr Complex.continuous_re)).inter
        (isOpen_lt continuous_const Complex.continuous_re)
    have hU_conn : IsPreconnected {w : ℂ | LSeries.abscissaOfAbsConv a < w.re ∧ 0 < w.re} := by
      refine Convex.isPreconnected ?_
      intro u hu v hv a' b' ha' hb' hab
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_ofPred_eq] at hu hv ⊢
        have hre : (a' • u + b' • v).re = a' * u.re + b' * v.re := by simp
        rw [hre]
        rcases le_total u.re v.re with huv | huv
        · exact hu.1.trans_le (by exact_mod_cast (by nlinarith : u.re ≤ a' * u.re + b' * v.re))
        · exact hv.1.trans_le (by exact_mod_cast (by nlinarith : v.re ≤ a' * u.re + b' * v.re))
      · simp only [Set.mem_ofPred_eq] at hu hv ⊢
        have hre : (a' • u + b' • v).re = a' * u.re + b' * v.re := by simp
        rw [hre]
        rcases le_total u.re v.re with huv | huv
        · nlinarith [hu.2]
        · nlinarith [hv.2]
    have hF_an : AnalyticOnNhd ℂ F {w : ℂ | LSeries.abscissaOfAbsConv a < w.re ∧ 0 < w.re} :=
      (hF_diff.mono (fun _ hw ↦ hw.2 :
        {w : ℂ | LSeries.abscissaOfAbsConv a < w.re ∧ 0 < w.re} ⊆ {w : ℂ | 0 < w.re})).analyticOnNhd
        hU_open
    have hL_an : AnalyticOnNhd ℂ (LSeries a)
        {w : ℂ | LSeries.abscissaOfAbsConv a < w.re ∧ 0 < w.re} :=
      ((LSeries_differentiableOn a).mono (fun _ hw ↦ hw.1 :
        {w : ℂ | LSeries.abscissaOfAbsConv a < w.re ∧ 0 < w.re} ⊆
          {w : ℂ | LSeries.abscissaOfAbsConv a < w.re})).analyticOnNhd hU_open
    have h2mem : (2 : ℂ) ∈ {w : ℂ | LSeries.abscissaOfAbsConv a < w.re ∧ 0 < w.re} :=
      ⟨habs_le_one.trans_lt (by norm_cast), by norm_num⟩
    have hev2 : F =ᶠ[𝓝 (2 : ℂ)] LSeries a := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w (hw : 1 < w.re)
      have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw; linarith
      have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
      simp only [F, heckeLReg1_eq_sub_one_mul_heckeL hw0 hw1, dslope_of_ne _ hw1, slope_def_field,
        hzero, sub_zero, heckeL_eq_heckeLSeries 1 hw, heckeLSeries_one,
        heckeL_eq_heckeLSeries ψ hw, hLa hw]
      field_simp [sub_ne_zero.mpr hw1]
    exact hF_an.eqOn_of_preconnected_of_eventuallyEq hL_an hU_conn h2mem hev2 ⟨habsz, hz⟩
  have habs_le_zero : LSeries.abscissaOfAbsConv a ≤ 0 :=
    TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn ha_nn hfin hF_diff hF_eq
  -- Evaluate at `1 / 2`: `LSeriesSummable a (1 / 2)`!
  have hsum_half : LSeriesSummable a ((1 / 2 : ℝ) : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs_le_zero.trans_lt (by norm_cast; norm_num))
  -- Extract summability of `I ↦ (Ideal.absNorm I : ℝ)^(-1)` over `(Ideal (𝓞 K))⁰`!
  have hsum_re : Summable (fun n : ℕ ↦ (LSeries.term a ((1 / 2 : ℝ) : ℂ) n).re) :=
    (Complex.hasSum_re hsum_half.hasSum).summable
  have hsum_ideals_inv : Summable (fun I : (Ideal (𝓞 K))⁰ ↦
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ))) := by
    have hnn (I : (Ideal (𝓞 K))⁰) : 0 ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine summable_of_sum_le hnn (c := ∑' n : ℕ, (LSeries.term a ((1 / 2 : ℝ) : ℂ) n).re)
      fun s ↦ ?_
    set Nset : Finset ℕ := s.image (fun I ↦ Ideal.absNorm ((I * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
    have hstep1 : ∑ I ∈ s, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ)) ≤
        ∑ n ∈ Nset, (LSeries.term a ((1 / 2 : ℝ) : ℂ) n).re := by
      have hgrp : ∑ I ∈ s, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ)) =
          ∑ n ∈ Nset, ∑ I ∈ s.filter (fun I ↦
            Ideal.absNorm ((I * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = n),
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ)) :=
        (Finset.sum_fiberwise_of_maps_to (fun I hI ↦ Finset.mem_image_of_mem _ hI) _).symm
      rw [hgrp]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      obtain ⟨I0, _, hI0n⟩ := Finset.mem_image.mp hn
      have hn0 : n ≠ 0 := hI0n ▸ (Ideal.absNorm_pos_of_nonZeroDivisors (I0 * I0)).ne'
      rw [TauCeti.LSeries.re_term_of_ne_zero a (1 / 2) hn0]
      simp only [a, normCoeff_eq_sum_normFiber, Complex.re_sum, Finset.sum_div]
      -- Embed `s.filter (N(I*I) = n)` injectively into `normFiber K n` via `I ↦ I * I`!
      have hsq_inj : Function.Injective (fun I : (Ideal (𝓞 K))⁰ ↦ I * I) := by
        intro I J hIJ
        apply Subtype.ext
        have hnf : UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K)) =
            UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 K)) := by
          have h := congrArg (fun X : (Ideal (𝓞 K))⁰ ↦
            UniqueFactorizationMonoid.normalizedFactors (X : Ideal (𝓞 K))) hIJ
          simp only [Submonoid.coe_mul, UniqueFactorizationMonoid.normalizedFactors_mul
            (nonZeroDivisors.coe_ne_zero I) (nonZeroDivisors.coe_ne_zero I),
            UniqueFactorizationMonoid.normalizedFactors_mul
            (nonZeroDivisors.coe_ne_zero J) (nonZeroDivisors.coe_ne_zero J)] at h
          ext P
          have hc := congrArg (Multiset.count P) h
          simp only [Multiset.count_add] at hc
          omega
        have h_assoc_eq {A B : Ideal (𝓞 K)} (h : Associated A B) : A = B := by
          obtain ⟨u, rfl⟩ := h
          rw [Ideal.isUnit_iff.mp u.isUnit, Ideal.mul_top]
        rw [← h_assoc_eq (UniqueFactorizationMonoid.prod_normalizedFactors
              (nonZeroDivisors.coe_ne_zero I)),
            ← h_assoc_eq (UniqueFactorizationMonoid.prod_normalizedFactors
              (nonZeroDivisors.coe_ne_zero J)), hnf]
      calc ∑ I ∈ s.filter (fun I ↦ Ideal.absNorm ((I * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = n),
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ))
          ≤ ∑ I ∈ s.filter (fun I ↦ Ideal.absNorm ((I * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = n),
              (f (I * I)).re / (n : ℝ) ^ (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hIn : Ideal.absNorm ((I * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = n :=
              (Finset.mem_filter.mp hI).2
            have hnsqrt : (n : ℝ) ^ (1 / 2 : ℝ) = (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
              rw [← hIn, Submonoid.coe_mul, map_mul, Nat.cast_mul, ← sq, ← Real.sqrt_eq_rpow,
                Real.sqrt_sq (Nat.cast_nonneg _)]
            rw [hnsqrt, Real.rpow_neg_one, ← one_div]
            exact div_le_div_of_nonneg_right (hf_sq I) (Nat.cast_nonneg _)
        _ = ∑ J ∈ (s.filter fun I ↦
                Ideal.absNorm ((I * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = n).image
              (fun I ↦ I * I), (f J).re / (n : ℝ) ^ (1 / 2 : ℝ) :=
            (Finset.sum_image (f := fun J ↦ (f J).re / (n : ℝ) ^ (1 / 2 : ℝ))
              fun _ _ _ _ h ↦ hsq_inj h).symm
        _ ≤ ∑ J ∈ normFiber K n, (f J).re / (n : ℝ) ^ (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun J _ _ ↦
              div_nonneg (Complex.le_def.mp (hf_nn J)).1 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            intro J hJ
            obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
            simpa only [mem_normFiber] using (Finset.mem_filter.mp hI).2
    refine hstep1.trans (sum_le_hasSum Nset (fun n _ ↦ ?_) hsum_re.hasSum)
    exact (Complex.le_def.mp (LSeries.term_nonneg (ha_nn n) (1 / 2))).1
  have hlt : (1 : ℝ) < 1 := (summable_absNorm_rpow_ideal_iff (K := K)).mp hsum_ideals_inv
  exact lt_irrefl 1 hlt

/-- **Nonvanishing of `heckeL ψ` on `Re s ≥ 1`** (away from the pole `s = 1` when `ψ = 1`). -/
theorem heckeL_ne_zero_of_one_le_re (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 1 ≤ s.re) (hpole : ψ ≠ 1 ∨ s ≠ 1) : heckeL ψ s ≠ 0 := by
  rcases hs.lt_or_eq with hlt | heq
  · rw [heckeL_eq_heckeLSeries ψ hlt, heckeLSeries_def,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    refine ψ.character.toUnitaryIdealWeight.1.LSeries_ne_zero_of_summable_idealTerm ?_
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re ψ.character.toUnitaryIdealWeight hlt
  · by_cases hψ1 : ψ = 1
    · subst hψ1
      have hs1 : s ≠ 1 := hpole.resolve_left (not_not.mpr rfl)
      have hs0 : s ≠ 0 := fun h ↦ by simp [h] at heq
      exact TauCeti.ne_zero_of_eqOn_dedekindZeta heq.symm hs1
        (differentiableAt_heckeL_one hs0 hs1) fun z hz ↦ by
          rw [heckeL_eq_heckeLSeries 1 hz, heckeLSeries_one]
    · by_cases hreal : s = 1 ∧ ψ.character ^ 2 = 1
      · rw [hreal.1]
        exact heckeL_one_ne_zero_of_sq_eq_one hψ1 hreal.2
      · -- Apply `3-4-1` (`UnitaryIdealWeight.ne_zero_of_eqOn_LSeries`)!
        set ψ₂ := PrimitiveRayClassCharacter.of (ψ.character ^ 2)
        set f₂ : ℂ → ℂ := fun z ↦ heckeL ψ₂ z * ψ₂.character.eulerCorrection ψ.conductor z
        have hf₂_eq : Set.EqOn f₂
            (LSeries (normCoeff K (ψ.character.toUnitaryIdealWeight ^ 2).toIdealArithmeticFunction))
            {z | 1 < z.re} := by
          intro z (hz : 1 < z.re)
          have hsq_wt : (ψ.character.toUnitaryIdealWeight ^ 2).toIdealArithmeticFunction =
              (ψ.character ^ 2).toUnitaryIdealWeight.toIdealArithmeticFunction := by
            funext I
            simp only [UnitaryIdealWeight.toIdealArithmeticFunction_apply,
              UnitaryIdealWeight.val_pow, MultiplicativeIdealWeight.pow_apply _ two_ne_zero,
              RayClassCharacter.val_toUnitaryIdealWeight]
            by_cases hp : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) ψ.conductor.support
            · rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hp,
                RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hp]
              simp
            · rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hp,
                RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hp,
                zero_pow two_ne_zero]
          rw [hsq_wt, show f₂ z = heckeLSeries ψ₂ z * ψ₂.character.eulerCorrection ψ.conductor z by
            simp only [f₂, heckeL_eq_heckeLSeries ψ₂ hz], heckeLSeries_def]
          have hind := PrimitiveRayClassCharacter.induced_character_of (ψ.character ^ 2)
          have hL := RayClassCharacter.LSeries_induced
            (PrimitiveRayClassCharacter.conductor_of_dvd (ψ.character ^ 2)) ψ₂.character hz
          rw [hind] at hL
          exact hL.symm
        have hf₂_cont : ContinuousAt f₂ (2 * s - 1) := by
          have heul : ContinuousAt (ψ₂.character.eulerCorrection ψ.conductor) (2 * s - 1) :=
            (ψ₂.character.differentiable_eulerCorrection ψ.conductor).continuous.continuousAt
          by_cases hψ₂ : ψ₂ = 1
          · have hsq1 : ψ.character ^ 2 = 1 := by
              obtain ⟨hdiv, hind⟩ := PrimitiveRayClassCharacter.of_eq_iff.mp hψ₂
              rw [← hind]
              ext x
              simp
            have hs1 : s ≠ 1 := fun hs1 ↦ hreal ⟨hs1, hsq1⟩
            have h2s1 : 2 * s - 1 ≠ 1 := fun h ↦ hs1 (by linear_combination h / 2)
            have h2s0 : 2 * s - 1 ≠ 0 := fun h ↦ by
              have hre := congrArg Complex.re h
              norm_num [← heq] at hre
            have hf₂_1 : f₂ = fun z ↦
                heckeL (1 : PrimitiveRayClassCharacter K) z *
                  ψ₂.character.eulerCorrection ψ.conductor z := by
              funext z
              dsimp only [f₂]
              rw [hψ₂]
            rw [hf₂_1]
            exact (differentiableAt_heckeL_one h2s0 h2s1).continuousAt.mul heul
          · exact ((differentiable_heckeL_of_ne_one hψ₂).continuous.continuousAt).mul heul
        exact ψ.character.toUnitaryIdealWeight.ne_zero_of_eqOn_LSeries heq.symm
          (differentiable_heckeL_of_ne_one hψ1 s)
          (fun z hz ↦ by rw [heckeL_eq_heckeLSeries ψ hz, heckeLSeries_def])
          hf₂_cont hf₂_eq

/-- **Nonvanishing of `entireHeckeL ψ` on `Re s ≥ 1`**. -/
theorem entireHeckeL_ne_zero_of_one_le_re (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 1 ≤ s.re) : entireHeckeL ψ s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hD : (analyticConductor ψ : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ Nat.cast_ne_zero.mpr (analyticConductor_pos ψ).ne' h.1
  have hΓ : (heckeGammaFactor ψ s)⁻¹ ≠ 0 :=
    inv_ne_zero (heckeGammaFactor_ne_zero_of_re_pos ψ (lt_of_lt_of_le zero_lt_one hs))
  by_cases h1 : ψ = 1
  · subst h1
    by_cases hs1 : s = 1
    · rw [hs1]; exact entireHeckeL_one_at_one_ne_zero
    · rw [entireHeckeL_one_eq_mul_completedHeckeL hs0 hs1]
      have hL := heckeL_ne_zero_of_one_le_re (1 : PrimitiveRayClassCharacter K) hs (Or.inr hs1)
      have hΛ : completedHeckeL (1 : PrimitiveRayClassCharacter K) s ≠ 0 := fun h ↦ by
        simp [heckeL_def, h] at hL
      exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hΛ
  · rw [entireHeckeL_of_ne_one h1]
    have hL := heckeL_ne_zero_of_one_le_re ψ hs (Or.inl h1)
    exact fun h ↦ by simp [heckeL_def, h] at hL

/-- **Nonvanishing of `entireHeckeL ψ` on `Re s ≤ 0`** (via the functional equation). -/
theorem entireHeckeL_ne_zero_of_re_nonpos (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : s.re ≤ 0) : entireHeckeL ψ s ≠ 0 := by
  have h1s : 1 ≤ (1 - s).re := by simp; linarith
  have hfe := entireHeckeL_one_sub ψ (1 - s)
  rw [sub_sub_cancel] at hfe
  rw [hfe]
  exact mul_ne_zero
    (norm_ne_zero_iff.mp (by rw [norm_rootNumber]; norm_num))
    (entireHeckeL_ne_zero_of_one_le_re ψ⁻¹ h1s)

/-- Every zero of `entireHeckeL ψ` lies in the open critical strip `0 < Re ρ < 1`. -/
theorem re_mem_Ioo_of_entireHeckeL_eq_zero (ψ : PrimitiveRayClassCharacter K) {ρ : ℂ}
    (hρ : entireHeckeL ψ ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 :=
  ⟨lt_of_not_ge fun h ↦ entireHeckeL_ne_zero_of_re_nonpos ψ h hρ,
   lt_of_not_ge fun h ↦ entireHeckeL_ne_zero_of_one_le_re ψ h hρ⟩

/-- `entireHeckeL ψ 0 ≠ 0` for every primitive ray class character `ψ`. -/
theorem entireHeckeL_zero_ne_zero (ψ : PrimitiveRayClassCharacter K) :
    entireHeckeL ψ 0 ≠ 0 :=
  entireHeckeL_ne_zero_of_re_nonpos ψ (by simp)

/-- `entireHeckeL ψ 1 ≠ 0` for every primitive ray class character `ψ`. -/
theorem entireHeckeL_one_ne_zero (ψ : PrimitiveRayClassCharacter K) :
    entireHeckeL ψ 1 ≠ 0 :=
  entireHeckeL_ne_zero_of_one_le_re ψ (by simp)

end TauCeti.LFunctions
