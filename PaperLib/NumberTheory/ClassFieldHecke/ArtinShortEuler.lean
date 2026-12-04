module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinConductor
public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import PaperLib.NumberTheory.ClassFieldHecke.DirichletHeckeBridge
public import PaperLib.NumberTheory.LSeries.DirichletZeroDensity
public import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Dirichlet

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Branch
import TauCeti.NumberTheory.LSeries.DirichletEulerLog

/-!
# Short Euler Product Approximations for Primitive Dirichlet and Abelian Artin L-Functions

This module proves unconditional (under standard Lean axioms) short Euler product approximations at
`s = 1` for
primitive Dirichlet `L`-functions `L(1, χ)` and abelian Artin–Hecke `L`-functions over `ℚ`, off a
small `O_{ε, A}(Q^ε)` exceptional family of primitive Dirichlet characters:

1. **Zero-free box `⇒` short Euler product at `s = 1`**:
   integrating the smoothed von Mangoldt Mellin shift
   (`DirichletCharacter.exists_norm_tsum_vonMangoldt_smooth_add_logDeriv_le`) over `σ ∈ [1, 2]`,
   comparing with the unweighted prime sum via dominated convergence, and shifting the prime cutoff
   from `(log q)^{4 / η}` to `(log q)^A` via Mertens' second theorem
   (`Nat.abs_sum_primesLE_one_div_sub_log_log_le`) yields
   `χ.LFunction 1 = exp (∑_{p ≤ (log q)^A} χ(p) / p + O_{η, A}(1))` for every `A > 0` whenever
   `HasNoZeroInBox χ (1 - η) ((log q)^2 + 10)`.
2. **Unconditional short Euler product off `O_{ε, A}(Q^ε)` exceptions**:
   combining the zero-free-box theorem with the varying-modulus zero-density bound
   (`PaperLib.DirichletCharacter.exists_card_exceptionalPrimChars_polylog_height_le`) yields both
   the primitive Dirichlet theorem (`DirichletCharacter.exists_shortEuler_primChars`) and the
   real-part logarithmic-modulus corollary
   (`DirichletCharacter.exists_abs_log_norm_LFunction_one_sub_shortEuler_le`).
3. **Abelian Artin–Hecke short Euler product over `ℚ`**:
   using the primitive ray-class / Dirichlet bridge over `ℚ`, every nontrivial Galois character
   `χ : Gal(K/ℚ) →* ℂˣ` of a finite abelian extension `K/ℚ` with `artinConductor ≤ Q` outside `Exc`
   admits a short Euler product for `heckeLFunctionC (primitiveArtinCharacter ℚ K χ).character 1`
   at cutoff `(log (artinConductor ℚ K (fun g ↦ (χ g : ℂ))))^A`.

## Main declarations

- `DirichletCharacter.exists_shortEuler_of_hasNoZeroInBox`: zero-free box `⇒` short Euler product
  at `s = 1` with cutoff `(log q)^A` for any `A > 0`.
- `DirichletCharacter.exists_shortEuler_primChars`,
  `DirichletCharacter.exists_abs_log_norm_LFunction_one_sub_shortEuler_le`: unconditional short
  Euler product for primitive Dirichlet characters of modulus `2 ≤ q ≤ Q` off `≤ C * Q^ε`
  exceptions.
- `TauCeti.LFunctions.primitiveRayClassToDirichlet`,
  `TauCeti.LFunctions.heckeLFunctionC_eq_primitiveRayClassToDirichlet_LFunction`,
  `TauCeti.LFunctions.artinConductor_eq_primitiveRayClassToDirichlet_fst`,
  `TauCeti.LFunctions.exists_shortEuler_abelianArtin_rat`: abelian Artin–Hecke short Euler
  product over `ℚ` at cutoff `(log (artinConductor ℚ K (fun g ↦ (χ g : ℂ))))^A`.
- `TauCeti.LFunctions.exists_nontrivial_cyclotomicFour_dirichlet_bridge`: concrete nontrivial
  witness on `CyclotomicField 4 ℚ / ℚ`.
-/

public noncomputable section

open Complex Real Filter MeasureTheory Finset TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped Topology ArithmeticFunction DirichletCharacter NumberField nonZeroDivisors

namespace DirichletCharacter

open PaperLib.DirichletCharacter

/-! ### 1. Fundamental Theorem of Calculus for `L(1, χ)` and Smoothed Prime Sum -/

/-- Exact integral identity relating `L(1, χ)` and `L(2, χ)` via
`∫_1^2 (-logDeriv χ.LFunction t)`. -/
private lemma LFunction_one_eq_LFunction_two_mul_exp_integral {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    χ.LFunction 1 =
      χ.LFunction 2 * Complex.exp (∫ t in (1 : ℝ)..2, -logDeriv χ.LFunction (t : ℂ)) := by
  obtain ⟨Ω, hΩ, hcover, F, hFd, hFexp, _⟩ :=
    DirichletCharacter.exists_differentiableOn_exp_eq_LFunction χ hχ
  have hderiv_F : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ ↦ F (x : ℂ)) (logDeriv χ.LFunction (t : ℂ)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have htΩ : (t : ℂ) ∈ Ω := hcover (by simpa using ht.1)
    have hFt : DifferentiableAt ℂ F (t : ℂ) := hFd.differentiableAt (hΩ.mem_nhds htΩ)
    have hcomp := (hFt.hasDerivAt).comp_ofReal
    have hder_eq : deriv F (t : ℂ) = logDeriv χ.LFunction (t : ℂ) :=
      TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hΩ hFd (fun z hz ↦ hFexp z hz) htΩ
    simpa [hder_eq] using hcomp
  have hcont : ContinuousOn (fun t : ℝ ↦ logDeriv χ.LFunction (t : ℂ)) (Set.Icc 1 2) := by
    refine ContinuousOn.div ?_ ?_ fun t ht ↦
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simpa using ht.1)
    · exact ((DirichletCharacter.differentiable_LFunction hχ).contDiff.continuous_deriv
        le_rfl).comp Complex.continuous_ofReal |>.continuousOn
    · exact ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
        Complex.continuous_ofReal).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F
    (hcont.intervalIntegrable_of_Icc (by norm_num))
  have hneg : ∫ t in (1 : ℝ)..2, -logDeriv χ.LFunction (t : ℂ) = F 1 - F 2 := by
    rw [intervalIntegral.integral_neg, hftc]; norm_num
  rw [hneg, Complex.exp_sub, hFexp 1 (hcover (by simp)), hFexp 2 (hcover (by simp)),
    mul_div_cancel₀ _ (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp))]

/-- Uniform bound on `L(2, χ)`: `∃ w : ℂ, ‖w‖ ≤ 2 ∧ χ.LFunction 2 = Complex.exp w`. -/
private lemma exists_exp_eq_LFunction_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ w : ℂ, ‖w‖ ≤ 2 ∧ χ.LFunction 2 = Complex.exp w := by
  refine ⟨LSeries χ.eulerLogCoeff 2, ?_, (χ.exp_LSeries_eulerLogCoeff (by simp)).symm⟩
  rw [LSeries]
  have hdom : Summable fun n : ℕ ↦
      (if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0) := by
    have h1 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
      simp [one_div]
    refine (h1.mul_left 2).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun n ↦ ?_
    split_ifs with hn
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
          ≤ 1 / ((n : ℝ) * ((n : ℝ) / 2)) :=
            one_div_le_one_div_of_le (by positivity) (by gcongr)
        _ = 2 * (1 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']
    · positivity
  have hpt : ∀ n : ℕ, ‖LSeries.term χ.eulerLogCoeff 2 n‖ ≤
      if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0 := fun n ↦ by
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [LSeries.term]
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [ite_eq_left hn, LSeries.norm_term_eq, ite_eq_right hn0]
      calc ‖χ.eulerLogCoeff n‖ / (n : ℝ) ^ (2 : ℂ).re
          ≤ 1 / ((n : ℝ) ^ 2) := by
            rw [show (2 : ℂ).re = (2 : ℝ) by simp, Real.rpow_two]
            gcongr; exact χ.norm_eulerLogCoeff_le_one n
        _ ≤ 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
            refine one_div_le_one_div_of_le (by
              have : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega); positivity) ?_
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            nlinarith
  have hsum_norm : Summable fun n : ℕ ↦ ‖LSeries.term χ.eulerLogCoeff 2 n‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  have htel : ∑' n : ℕ, (if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0) ≤ 1 := by
    refine hdom.tsum_le_of_sum_range_le fun N ↦ ?_
    have hstep : ∀ n : ℕ, 2 ≤ n →
        (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) =
          1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      field_simp [hn_pos.ne', hn1_pos.ne']; linarith
    have hsum_Icc : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
      rcases lt_or_ge N 2 with hN | hN
      · simp [Finset.Icc_eq_empty_of_lt hN]
      · have heq : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) =
            1 - 1 / (N : ℝ) := by
          induction N, hN using Nat.le_induction with
          | base => norm_num
          | succ m hm ihm =>
            rw [Finset.sum_Icc_succ_top (by omega), ihm, hstep (m + 1) (by omega),
              Nat.add_sub_cancel]; ring
        rw [heq]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    have hsub : (Finset.range N).filter (2 ≤ ·) ⊆ Finset.Icc 2 N := fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨hn.2, hn.1.le⟩
    calc ∑ n ∈ Finset.range N, (if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0)
        = ∑ n ∈ (Finset.range N).filter (2 ≤ ·), (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 1 := hsum_Icc
  exact ((norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hdom).trans htel)).trans (by norm_num)

/-- Summability of the non-prime prime-power contributions `∑_{n not prime} 1 / n`. -/
private lemma summable_nonprime_eulerLogCoeff_div :
    Summable fun n : ℕ ↦
      if n.Prime then (0 : ℝ) else if IsPrimePow n then (1 : ℝ) / (n : ℝ) else 0 := by
  have hminFac_pow : ∀ {p k : ℕ}, p.Prime → 0 < k → (p ^ k).minFac = p := by
    intro p k hp hk
    have hpr : (p ^ k).minFac.Prime := Nat.minFac_prime (by
      have := hp.two_le; have : 2 ≤ p ^ k := le_trans this (Nat.le_self_pow hk.ne' p); omega)
    exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))
  have hsum_pair : Summable fun pk : ℕ × ℕ ↦
      if 2 ≤ pk.1 then ((pk.1 : ℝ) ^ (pk.2 + 2))⁻¹ else 0 := by
    have hrow : ∀ p : ℕ, Summable fun k : ℕ ↦
        if 2 ≤ p then ((p : ℝ) ^ (k + 2))⁻¹ else 0 := fun p ↦ by
      by_cases hp : 2 ≤ p
      · simp only [hp, ↓reduceIte]
        have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
        have hgeom : Summable fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k :=
          summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
        refine (hgeom.mul_left (((p : ℝ) ^ 2)⁻¹)).congr fun k ↦ ?_
        rw [pow_add, mul_inv, inv_pow, mul_comm]
      · simp [hp]
    have hrow_sum : Summable fun p : ℕ ↦
        ∑' k : ℕ, if 2 ≤ p then ((p : ℝ) ^ (k + 2))⁻¹ else 0 := by
      have hsq : Summable fun p : ℕ ↦ (2 : ℝ) / (p : ℝ) ^ 2 := by
        simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
      refine hsq.of_nonneg_of_le (fun p ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
        fun p ↦ ?_
      by_cases hp : 2 ≤ p
      · simp only [hp, ↓reduceIte]
        have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
        have heq : (fun k : ℕ ↦ ((p : ℝ) ^ (k + 2))⁻¹) =
            fun k : ℕ ↦ ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ)⁻¹) ^ k := by
          ext k; rw [pow_add, mul_inv, inv_pow, mul_comm]
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hp_gt1)]
        have hinv : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
          have hhalf : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
            have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
              rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast hp)
            linarith
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
          simpa using this
        calc ((p : ℝ) ^ 2)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ * 2 := by gcongr
          _ = 2 / (p : ℝ) ^ 2 := by ring
      · simp only [hp, ↓reduceIte, tsum_zero]; positivity
    exact (summable_prod_of_nonneg (f := fun pk : ℕ × ℕ ↦
      if 2 ≤ pk.1 then ((pk.1 : ℝ) ^ (pk.2 + 2))⁻¹ else 0)
      (fun pk ↦ by dsimp only; split_ifs <;> positivity)).mpr ⟨hrow, hrow_sum⟩
  let g : ℕ → ℕ × ℕ := fun n ↦ (n.minFac, Nat.log n.minFac n - 2)
  have hinj : Set.InjOn g {n : ℕ | ¬n.Prime ∧ IsPrimePow n} := by
    intro a ha b hb hab
    obtain ⟨ha_np, p, k, hp, hk0, rfl⟩ := ha
    obtain ⟨hb_np, q, l, hq, hl0, rfl⟩ := hb
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hq' : q.Prime := Nat.prime_iff.mpr hq
    have hmin_a : (p ^ k).minFac = p := hminFac_pow hp' hk0
    have hmin_b : (q ^ l).minFac = q := hminFac_pow hq' hl0
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; exact ha_np (by simpa using hp')
    have hl2 : 2 ≤ l := by
      by_contra hlt
      have hl1 : l = 1 := by omega
      subst hl1; exact hb_np (by simpa using hq')
    have h1 : p = q := by
      have := congrArg Prod.fst hab
      simpa [g, hmin_a, hmin_b] using this
    subst h1
    have h2 : k - 2 = l - 2 := by
      have := congrArg Prod.snd hab
      simpa [g, hmin_a, hmin_b, Nat.log_pow hp'.one_lt] using this
    have hkl : k = l := by omega
    rw [hkl]
  refine summable_of_sum_le (c := ∑' pk : ℕ × ℕ,
      if 2 ≤ pk.1 then ((pk.1 : ℝ) ^ (pk.2 + 2))⁻¹ else 0)
    (fun _ ↦ by split_ifs <;> positivity) fun s ↦ ?_
  classical
  let s' := s.filter fun n ↦ ¬n.Prime ∧ IsPrimePow n
  have hsum_eq : ∑ n ∈ s, (if n.Prime then (0 : ℝ) else if IsPrimePow n then 1 / (n : ℝ) else 0) =
      ∑ n ∈ s', (if 2 ≤ (g n).1 then (((g n).1 : ℝ) ^ ((g n).2 + 2))⁻¹ else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hpr : n.Prime
    · simp [hpr]
    · by_cases hpp : IsPrimePow n
      · obtain ⟨p, k, hp, hk0, hpk⟩ := hpp
        have hp' : p.Prime := Nat.prime_iff.mpr hp
        have hpr_pk : ¬(p ^ k).Prime := hpk ▸ hpr
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          subst hk1; exact hpr_pk (by simpa using hp')
        have hmin : n.minFac = p := by rw [← hpk, hminFac_pow hp' hk0]
        have hlog : Nat.log p n = k := by rw [← hpk, Nat.log_pow hp'.one_lt k]
        have hpp_n : IsPrimePow n := ⟨p, k, hp, hk0, hpk⟩
        simp only [hpr, hpp_n, not_false_eq_true, and_self, ↓reduceIte, g, hmin, hlog,
          Nat.sub_add_cancel hk2, hp'.two_le, one_div]
        rw [← hpk, Nat.cast_pow]
      · simp [hpr, hpp]
  have himg : ∑ pk ∈ s'.image g, (if 2 ≤ pk.1 then ((pk.1 : ℝ) ^ (pk.2 + 2))⁻¹ else 0) =
      ∑ n ∈ s', (if 2 ≤ (g n).1 then (((g n).1 : ℝ) ^ ((g n).2 + 2))⁻¹ else 0) :=
    Finset.sum_image fun a ha b hb hab ↦
      hinj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
  rw [hsum_eq, ← himg]
  exact hsum_pair.sum_le_tsum (s'.image g) fun _ _ ↦ by split_ifs <;> positivity

/-- Comparison between the integrated smoothed von Mangoldt sum and the unweighted prime sum
`∑_{p ≤ ⌊X⌋₊} χ(p) / p`, with an absolute constant error independent of `q`, `χ`, and `X ≥ 2`. -/
private lemma exists_norm_integral_vonMangoldt_smooth_sub_primesLE_le :
    ∃ C_int : ℝ, 0 < C_int ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℝ}, 2 ≤ X →
      ‖(∫ σ in (1 : ℝ)..2,
          ∑' n : ℕ, χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)) -
          ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p / (p : ℂ)‖ ≤ C_int := by
  set C_np : ℝ := ∑' n : ℕ,
    if n.Prime then (0 : ℝ) else if IsPrimePow n then (1 : ℝ) / (n : ℝ) else 0
  have hC_np_nn : 0 ≤ C_np := tsum_nonneg fun n ↦ by split_ifs <;> positivity
  refine ⟨C_np + 10, by linarith, fun {q} χ {X} hX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hterm_int : ∀ n : ℕ,
      (∫ σ in (1 : ℝ)..2,
          χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)) =
        χ.eulerLogCoeff n * (((n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          (Real.exp (-(n : ℝ) / X) : ℂ) := fun n ↦ by
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hpull : (∫ σ in (1 : ℝ)..2,
          χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)) =
          χ n * (Λ n : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ) *
            ∫ σ in (1 : ℝ)..2, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun σ _ ↦ ?_
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          Complex.ofReal_cpow hn_pos.le]; ring
      have hreal_int : (∫ σ in (1 : ℝ)..2, ((n : ℝ) ^ (-σ) : ℝ)) =
          ((n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹) / Real.log (n : ℝ) := by
        have hderiv : ∀ σ ∈ Set.uIcc (1 : ℝ) 2,
            HasDerivAt (fun t : ℝ ↦ -((n : ℝ) ^ (-t)) / Real.log (n : ℝ)) ((n : ℝ) ^ (-σ)) σ := by
          intro σ _
          have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) ^ (-t))
              (-(n : ℝ) ^ (-σ) * Real.log (n : ℝ)) σ := by
            have heq : (fun t : ℝ ↦ (n : ℝ) ^ (-t)) =
                fun t : ℝ ↦ Real.exp (-t * Real.log (n : ℝ)) := by
              ext t; rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
            rw [heq]
            have hd := ((hasDerivAt_neg σ).mul_const (Real.log (n : ℝ))).exp
            have hval : Real.exp (-σ * Real.log (n : ℝ)) * (-1 * Real.log (n : ℝ)) =
                -(n : ℝ) ^ (-σ) * Real.log (n : ℝ) := by
              rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-σ)]; ring
            rwa [hval] at hd
          have h2 := (h1.neg).div_const (Real.log (n : ℝ))
          convert h2 using 1; field_simp [hlog_pos.ne']
        have hcont : Continuous fun t : ℝ ↦ (n : ℝ) ^ (-t) :=
          continuous_const.rpow continuous_neg (fun _ ↦ Or.inl hn_pos.ne')
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 1 2),
          Real.rpow_neg hn_pos.le, Real.rpow_two, Real.rpow_neg_one]
        ring
      rw [hpull, intervalIntegral.integral_ofReal, hreal_int, χ.eulerLogCoeff_apply,
        Complex.ofReal_div]
      ring
  have hF_int : ∀ n : ℕ, IntegrableOn
      (fun σ : ℝ ↦ χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ))
      (Set.Ioc (1 : ℝ) 2) volume := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn; · simp
    have hcont : Continuous fun σ : ℝ ↦
        χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ) := by
      refine ((continuous_const.mul continuous_const).mul ?_).mul continuous_const
      exact Continuous.cpow continuous_const Complex.continuous_ofReal.neg
        (fun _ ↦ Or.inl (by simp [Nat.pos_of_ne_zero hn]))
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsum_norm_int : Summable fun n : ℕ ↦
      ∫ σ in Set.Ioc (1 : ℝ) 2,
        ‖χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)‖ := by
    have hdom : Summable fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ) / X) := by
      set r : ℝ := Real.exp (-1 / (2 * X))
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr
        (by rw [neg_div]; linarith [div_pos one_pos (by linarith : 0 < 2 * X)])
      refine ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * X)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun n ↦ ?_
      have h1 : (n : ℝ) ≤ 2 * X * Real.exp ((n : ℝ) / (2 * X)) := by
        have := Real.add_one_le_exp ((n : ℝ) / (2 * X))
        have h2 : (n : ℝ) / (2 * X) ≤ Real.exp ((n : ℝ) / (2 * X)) := by linarith
        exact (div_le_iff₀ (by positivity)).mp h2 |>.trans_eq (mul_comm _ _)
      have hrn : r ^ n = Real.exp (-(n : ℝ) / (2 * X)) := by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hsp : Real.exp (-(n : ℝ) / X) =
          Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)) := by
        rw [← Real.exp_add]; congr 1; field_simp [hX_pos.ne']; ring
      rw [hrn, hsp]
      calc (n : ℝ) * (Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)))
          ≤ (2 * X * Real.exp ((n : ℝ) / (2 * X))) *
              (Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X))) := by gcongr
        _ = 2 * X * (Real.exp ((n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X))) *
              Real.exp (-(n : ℝ) / (2 * X)) := by ring
        _ = 2 * X * Real.exp (-(n : ℝ) / (2 * X)) := by
            rw [← Real.exp_add, show (n : ℝ) / (2 * X) + -(n : ℝ) / (2 * X) = 0 by ring,
              Real.exp_zero, mul_one]
    refine hdom.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hpt : ∀ σ ∈ Set.Ioc (1 : ℝ) 2,
          ‖χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)‖ ≤
            (n : ℝ) * Real.exp (-(n : ℝ) / X) := fun σ hσ ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg (Real.exp_pos _).le, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re, ofReal_re]
        have hΛ : Λ n ≤ (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log.trans (by
          linarith [Real.log_le_sub_one_of_pos hn_pos])
        have hpow : (n : ℝ) ^ (-σ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero hn)
            (by linarith [hσ.1])
        calc ‖χ n‖ * Λ n * (n : ℝ) ^ (-σ) * Real.exp (-(n : ℝ) / X)
            ≤ 1 * (n : ℝ) * 1 * Real.exp (-(n : ℝ) / X) := by gcongr; exact χ.norm_le_one n
          _ = (n : ℝ) * Real.exp (-(n : ℝ) / X) := by ring
      have hle := setIntegral_mono_on (hF_int n).norm
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at hle
      exact hle
  have hinterchange :
      (∫ σ in (1 : ℝ)..2,
          ∑' n : ℕ, χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)) =
        ∑' n : ℕ, χ.eulerLogCoeff n * (((n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          (Real.exp (-(n : ℝ) / X) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← integral_tsum_of_summable_integral_norm hF_int hsum_norm_int]
    refine tsum_congr fun n ↦ ?_
    rw [← intervalIntegral.integral_of_le (by norm_num), hterm_int n]
  rw [hinterchange]
  set T : ℕ → ℂ := fun n ↦
    χ.eulerLogCoeff n * (((n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ)
  have hT_sum : Summable T := by
    have h := (hasSum_integral_of_summable_integral_norm hF_int hsum_norm_int).summable
    exact h.congr fun n ↦ by rw [← intervalIntegral.integral_of_le (by norm_num), hterm_int n]
  have hT_split : (∑' n : ℕ, T n) - ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p / (p : ℂ) =
      (∑ p ∈ Nat.primesLE ⌊X⌋₊, (T p - χ p / (p : ℂ))) +
      ∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), T n.1 := by
    have hsp := hT_sum.sum_add_tsum_compl (s := Nat.primesLE ⌊X⌋₊)
    rw [← hsp, Finset.sum_sub_distrib]; ring
  rw [hT_split]
  have hhead_bd : ‖∑ p ∈ Nat.primesLE ⌊X⌋₊, (T p - χ p / (p : ℂ))‖ ≤ 2 := by
    have hpt : ∀ p ∈ Nat.primesLE ⌊X⌋₊,
        ‖T p - χ p / (p : ℂ)‖ ≤ 1 / X + 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
      intro p hp
      obtain ⟨_, hpr⟩ := Nat.mem_primesLE.mp hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := Nat.cast_pos.mpr (by have := hpr.two_le; omega)
      have hdiff_eq : T p - χ p / (p : ℂ) =
          χ p * ((((p : ℝ)⁻¹ * (Real.exp (-(p : ℝ) / X) - 1) : ℝ) : ℂ) -
            (((p : ℝ) ^ 2)⁻¹ * Real.exp (-(p : ℝ) / X) : ℝ)) := by
        dsimp [T]; rw [χ.eulerLogCoeff_prime hpr]; push_cast; rw [div_eq_mul_inv]; ring
      rw [hdiff_eq, norm_mul]
      have hneg_div : -(p : ℝ) / X ≤ 0 := by rw [neg_div]; linarith [div_pos hp_pos hX_pos]
      have h1 : |Real.exp (-(p : ℝ) / X) - 1| ≤ (p : ℝ) / X := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hneg_div)), neg_sub]
        have hadd := Real.add_one_le_exp (-(p : ℝ) / X)
        have hneg_eq : -(p : ℝ) / X = -((p : ℝ) / X) := neg_div _ _
        linarith
      have h2 : |(p : ℝ)⁻¹ * (Real.exp (-(p : ℝ) / X) - 1)| ≤ 1 / X := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
        calc (p : ℝ)⁻¹ * |Real.exp (-(p : ℝ) / X) - 1| ≤ (p : ℝ)⁻¹ * ((p : ℝ) / X) := by gcongr
          _ = 1 / X := by field_simp [hp_pos.ne']
      have h3 : ((p : ℝ) ^ 2)⁻¹ * Real.exp (-(p : ℝ) / X) ≤
          1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
        calc ((p : ℝ) ^ 2)⁻¹ * Real.exp (-(p : ℝ) / X) ≤ ((p : ℝ) ^ 2)⁻¹ * 1 := by
              gcongr; exact Real.exp_le_one_iff.mpr hneg_div
          _ = 1 / (p : ℝ) ^ 2 := by rw [mul_one, one_div]
          _ ≤ 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
              nlinarith
      calc ‖χ p‖ * ‖((((p : ℝ)⁻¹ * (Real.exp (-(p : ℝ) / X) - 1) : ℝ) : ℂ) -
              (((p : ℝ) ^ 2)⁻¹ * Real.exp (-(p : ℝ) / X) : ℝ))‖
          ≤ 1 * (‖(((p : ℝ)⁻¹ * (Real.exp (-(p : ℝ) / X) - 1) : ℝ) : ℂ)‖ +
              ‖((((p : ℝ) ^ 2)⁻¹ * Real.exp (-(p : ℝ) / X) : ℝ) : ℂ)‖) := by
            gcongr
            · exact χ.norm_le_one p
            · exact norm_sub_le _ _
        _ ≤ 1 / X + 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
            rw [one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg (by positivity)]
            linarith
    have hcard_le : ((Nat.primesLE ⌊X⌋₊).card : ℝ) ≤ X := by
      have hsub : Nat.primesLE ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊X⌋₊ := fun p hp ↦
        Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
      exact ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by simp)).trans
        (Nat.floor_le hX_pos.le)
    have hsum_inv : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤ 1 := by
      have hsub : Nat.primesLE ⌊X⌋₊ ⊆ Finset.Icc 2 ⌊X⌋₊ := fun p hp ↦
        Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩
      have htel : ∀ N : ℕ, 2 ≤ N →
          ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
        intro N hN2
        have hstep : ∀ n : ℕ, 2 ≤ n →
            (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) = 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
          intro n hn
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
          field_simp [hn_pos.ne', hn1_pos.ne']; linarith
        have heq : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) =
            1 - 1 / (N : ℝ) := by
          induction N, hN2 using Nat.le_induction with
          | base => norm_num
          | succ m hm ihm =>
            rw [Finset.sum_Icc_succ_top (by omega), ihm, hstep (m + 1) (by omega),
              Nat.add_sub_cancel]; ring
        rw [heq]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (htel ⌊X⌋₊ (Nat.le_floor hX))
    calc ‖∑ p ∈ Nat.primesLE ⌊X⌋₊, (T p - χ p / (p : ℂ))‖
        ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, ‖T p - χ p / (p : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 / X + 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hpt
      _ = ((Nat.primesLE ⌊X⌋₊).card : ℝ) * (1 / X) +
            ∑ p ∈ Nat.primesLE ⌊X⌋₊, 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * (1 / X) + 1 := by gcongr
      _ = 2 := by field_simp [hX_pos.ne']; ring
  have hcompl_bd : ‖∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), T n.1‖ ≤ C_np + 8 := by
    let f_np : ℕ → ℝ := fun n ↦
      if n.Prime then (0 : ℝ) else if IsPrimePow n then (1 : ℝ) / (n : ℝ) else 0
    let f_gm : ℕ → ℝ := fun n ↦ (1 / X) * Real.exp (-(n : ℝ) / X)
    have hpt_T : ∀ n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ),
        ‖T n.1‖ ≤ f_np n.1 + f_gm n.1 := by
      intro ⟨n, hn⟩
      have hn_not : n ∉ Nat.primesLE ⌊X⌋₊ := by simpa using hn
      rcases lt_or_ge n 2 with hn2 | hn2
      · interval_cases n
        · simp only [T, DirichletCharacter.eulerLogCoeff_zero, zero_mul, norm_zero,
            f_np, f_gm]; split_ifs <;> positivity
        · simp only [T, DirichletCharacter.eulerLogCoeff_one, zero_mul, norm_zero,
            f_np, f_gm]; split_ifs <;> positivity
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hdiff_nn : 0 ≤ (n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹ := by
          have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          exact sub_nonneg.mpr (inv_anti₀ hn_pos this)
        have hdiff_le : (n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ :=
          sub_le_self _ (by positivity)
        have hneg_div : -(n : ℝ) / X ≤ 0 := by rw [neg_div]; linarith [div_pos hn_pos hX_pos]
        dsimp only [T]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg (Real.exp_pos _).le]
        by_cases hpr : n.Prime
        · have hgt : ⌊X⌋₊ < n := by
            by_contra hle; push Not at hle
            exact hn_not (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
          have hn_gtX : X < (n : ℝ) := (Nat.lt_floor_add_one X).trans_le (by exact_mod_cast hgt)
          have hinv_le : (n : ℝ)⁻¹ ≤ 1 / X := by
            rw [one_div]; exact inv_anti₀ hX_pos hn_gtX.le
          simp only [f_np, hpr, ↓reduceIte, zero_add, f_gm]
          calc ‖χ.eulerLogCoeff n‖ * ((n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹) * Real.exp (-(n : ℝ) / X)
              ≤ 1 * (n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / X) := by
                gcongr; exact χ.norm_eulerLogCoeff_le_one n
            _ ≤ 1 * (1 / X) * Real.exp (-(n : ℝ) / X) := by gcongr
            _ = (1 / X) * Real.exp (-(n : ℝ) / X) := by ring
        · by_cases hpp : IsPrimePow n
          · simp only [f_np, hpr, hpp, ↓reduceIte]
            calc ‖χ.eulerLogCoeff n‖ * ((n : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹) * Real.exp (-(n : ℝ) / X)
                ≤ 1 * (n : ℝ)⁻¹ * 1 := by
                  gcongr
                  · exact χ.norm_eulerLogCoeff_le_one n
                  · exact Real.exp_le_one_iff.mpr hneg_div
              _ = 1 / (n : ℝ) := by rw [one_mul, mul_one, one_div]
              _ ≤ 1 / (n : ℝ) + f_gm n := le_add_of_nonneg_right (by dsimp [f_gm]; positivity)
          · rw [χ.eulerLogCoeff_eq_zero_of_not_isPrimePow hpp]
            simp only [norm_zero, zero_mul, f_np, hpr, hpp, ↓reduceIte, zero_add, f_gm]
            positivity
    set r : ℝ := Real.exp (-1 / X)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith [div_pos one_pos hX_pos])
    have hsum_geom : Summable f_gm := by
      refine ((summable_geometric_of_lt_one hr0 hr1).mul_left (1 / X)).congr fun n ↦ ?_
      dsimp [r, f_gm]; rw [← Real.exp_nat_mul]; congr 2; ring
    have hsum_np : Summable f_np := summable_nonprime_eulerLogCoeff_div
    have hsum_dom : Summable fun n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ) ↦ f_np n.1 + f_gm n.1 :=
      (hsum_np.comp_injective Subtype.val_injective).add
        (hsum_geom.comp_injective Subtype.val_injective)
    have hsum_Tn : Summable fun n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ) ↦ ‖T n.1‖ :=
      hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_T
    have hgeom_le : ∑' n : ℕ, f_gm n ≤ 8 := by
      have heq : f_gm = fun n : ℕ ↦ (1 / X) * r ^ n := by
        ext n; dsimp [r, f_gm]; rw [← Real.exp_nat_mul]; congr 2; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
      have h1_sub : 1 / (2 * X) ≤ 1 - r := by
        have hinv : r = (Real.exp (1 / X))⁻¹ := by dsimp [r]; rw [← Real.exp_neg]; congr 1; ring
        have hle : r ≤ (1 + 1 / X)⁻¹ :=
          hinv ▸ inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / X)])
        have h2 : 1 - (1 + 1 / X)⁻¹ = 1 / (X + 1) := by
          have : (X + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hX_pos.ne', this]; ring
        have h3 : 1 / (2 * X) ≤ 1 / (X + 1) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        linarith
      have hinv_le : (1 - r)⁻¹ ≤ 2 * X := by
        simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / (2 * X)) h1_sub
      calc (1 / X) * (1 - r)⁻¹ ≤ (1 / X) * (2 * X) := by gcongr
        _ = 2 := by field_simp [hX_pos.ne']
        _ ≤ 8 := by norm_num
    calc ‖∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), T n.1‖
        ≤ ∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), ‖T n.1‖ := norm_tsum_le_tsum_norm hsum_Tn
      _ ≤ ∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), (f_np n.1 + f_gm n.1) :=
            hsum_Tn.tsum_le_tsum hpt_T hsum_dom
      _ = (∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), f_np n.1) +
            ∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), f_gm n.1 :=
            (hsum_np.comp_injective Subtype.val_injective).tsum_add
              (hsum_geom.comp_injective Subtype.val_injective)
      _ ≤ C_np + ∑' n : ℕ, f_gm n := by
            gcongr
            · exact (hsum_np.comp_injective Subtype.val_injective).tsum_le_tsum_of_inj
                Subtype.val Subtype.val_injective
                (fun _ _ ↦ by split_ifs <;> positivity)
                (fun _ ↦ le_rfl) hsum_np
            · exact (hsum_geom.comp_injective Subtype.val_injective).tsum_le_tsum_of_inj
                Subtype.val Subtype.val_injective (fun _ _ ↦ by positivity)
                (fun _ ↦ le_rfl) hsum_geom
      _ ≤ C_np + 8 := by linarith
  exact (norm_add_le _ _).trans (by linarith)

/-! ### 2. Short Euler Product from a Zero-Free Box -/

/-- Prime cutoff comparison via Mertens' second theorem: for any `q`, `χ`, and `2 ≤ X, Y`,
`‖∑_{p ≤ ⌊X⌋₊} χ(p)/p - ∑_{p ≤ ⌊Y⌋₊} χ(p)/p‖ ≤ |log (log X) - log (log Y)| + 46`. -/
private lemma norm_sum_primesLE_sub_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X Y : ℝ}
    (hX : 2 ≤ X) (hY : 2 ≤ Y) :
    ‖(∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p / (p : ℂ)) - ∑ p ∈ Nat.primesLE ⌊Y⌋₊, χ p / (p : ℂ)‖ ≤
      |Real.log (Real.log X) - Real.log (Real.log Y)| + 46 := by
  have hmono : ∀ {a b : ℕ}, a ≤ b →
      ‖(∑ p ∈ Nat.primesLE b, χ p / (p : ℂ)) - ∑ p ∈ Nat.primesLE a, χ p / (p : ℂ)‖ ≤
        (∑ p ∈ Nat.primesLE b, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ Nat.primesLE a, (1 : ℝ) / (p : ℝ) := by
    intro a b hab
    have hsub : Nat.primesLE a ⊆ Nat.primesLE b := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hab, (Nat.mem_primesLE.mp hp).2⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, ← Finset.sum_sdiff hsub,
      add_sub_cancel_right]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (χ.norm_le_one p) (Nat.cast_nonneg p)
  have hdiff : ‖(∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p / (p : ℂ)) -
        ∑ p ∈ Nat.primesLE ⌊Y⌋₊, χ p / (p : ℂ)‖ ≤
      |(∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) -
        ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p : ℝ)| := by
    rcases le_total ⌊X⌋₊ ⌊Y⌋₊ with hXY | hYX
    · rw [norm_sub_rev, abs_sub_comm]
      exact (hmono hXY).trans (le_abs_self _)
    · exact (hmono hYX).trans (le_abs_self _)
  have hMX := Nat.abs_sum_primesLE_one_div_sub_log_log_le hX
  have hMY := Nat.abs_sum_primesLE_one_div_sub_log_log_le hY
  have htri : |(∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) -
        ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p : ℝ)| ≤
      |(∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X)| +
      |Real.log (Real.log X) - Real.log (Real.log Y)| +
      |Real.log (Real.log Y) - ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p : ℝ)| := by
    have h1 := abs_add_le
      (((∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X)) +
        (Real.log (Real.log X) - Real.log (Real.log Y)))
      (Real.log (Real.log Y) - ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p : ℝ))
    have h2 := abs_add_le
      ((∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X))
      (Real.log (Real.log X) - Real.log (Real.log Y))
    have heq : ((∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X)) +
        (Real.log (Real.log X) - Real.log (Real.log Y)) +
        (Real.log (Real.log Y) - ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) -
          ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p : ℝ) := by ring
    rw [heq] at h1; linarith
  rw [abs_sub_comm (Real.log (Real.log Y))] at htri
  linarith

/-- **Zero-free box implies short Euler product at `s = 1`**: for any `η ∈ (0, 1 / 4]` and any
`A > 0`, there exists `C > 0` such that every primitive Dirichlet character `χ` of modulus `q ≥ 2`
satisfying `HasNoZeroInBox χ (1 - η) ((Real.log q) ^ 2 + 10)` admits `z : ℂ` with `‖z‖ ≤ C` and
`χ.LFunction 1 = Complex.exp ((∑ p ∈ Nat.primesLE ⌊(Real.log q) ^ A⌋₊, χ p / (p : ℂ)) + z)`. -/
theorem exists_shortEuler_of_hasNoZeroInBox {η A : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      2 ≤ q → χ.IsPrimitive → HasNoZeroInBox χ (1 - η) ((Real.log (q : ℝ)) ^ 2 + 10) →
      ∃ z : ℂ, ‖z‖ ≤ C ∧
        χ.LFunction 1 = Complex.exp
          ((∑ p ∈ Nat.primesLE ⌊(Real.log (q : ℝ)) ^ A⌋₊, χ p / (p : ℂ)) + z) := by
  obtain ⟨C_sm, hC_sm, hsm⟩ := exists_norm_tsum_vonMangoldt_smooth_add_logDeriv_le
  obtain ⟨C_int, hC_int, hint⟩ := exists_norm_integral_vonMangoldt_smooth_sub_primesLE_le
  set k : ℕ := ⌈4 / η⌉₊ + 2
  have hk_ge : 4 / η + 1 ≤ (k : ℝ) := by
    dsimp [k]; push_cast; linarith [Nat.le_ceil (4 / η)]
  set L₀ : ℝ := max 12 (max (2 ^ (1 / A)) (4 * (2 : ℝ) ^ k * (Nat.factorial k : ℝ)))
  have hL₀_ge12 : 12 ≤ L₀ := le_max_left _ _
  set Q₀ : ℕ := ⌈Real.exp L₀⌉₊ + 2
  let smallFinset : Finset (Σ m : ℕ, DirichletCharacter ℂ m) :=
    (Finset.Icc 2 Q₀).sigma fun m ↦ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter
      DirichletCharacter.IsPrimitive
  let zSmall : (Σ m : ℕ, DirichletCharacter ℂ m) → ℂ := fun p ↦
    if hm : p.1 ≠ 0 then
      let _ : NeZero p.1 := ⟨hm⟩
      Complex.log (p.2.LFunction 1) -
        ∑ r ∈ Nat.primesLE ⌊(Real.log (p.1 : ℝ)) ^ A⌋₊, p.2 r / (r : ℂ)
    else 0
  set C_small : ℝ := ∑ p ∈ smallFinset, ‖zSmall p‖
  set C_large : ℝ :=
    2 + C_sm * (1 / η ^ 3) + C_int + |Real.log (4 / η) - Real.log A| + 46
  refine ⟨max C_small C_large + 1, by
    have h1 : 0 ≤ C_small := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [le_max_left C_small C_large],
    fun {q} _ {χ} hq2 hprim hZF ↦ ?_⟩
  by_cases hq_lt : q ≤ Q₀
  · have hχne1 : χ ≠ 1 := fun h1 ↦ by
      have hc := (isPrimitive_def χ).mp hprim; rw [h1, conductor_one] at hc; omega
    have hLne0 : χ.LFunction 1 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχne1) (by simp)
    have hmem : (⟨q, χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ∈ smallFinset :=
      Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, hq_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim⟩⟩
    refine ⟨zSmall ⟨q, χ⟩, ?_, ?_⟩
    · have hle : ‖zSmall ⟨q, χ⟩‖ ≤ C_small :=
        Finset.single_le_sum (f := fun p ↦ ‖zSmall p‖) (fun _ _ ↦ norm_nonneg _) hmem
      linarith [le_max_left C_small C_large]
    · have hq0 : q ≠ 0 := by omega
      have hz_eq : zSmall ⟨q, χ⟩ = Complex.log (χ.LFunction 1) -
          ∑ r ∈ Nat.primesLE ⌊(Real.log (q : ℝ)) ^ A⌋₊, χ r / (r : ℂ) := by
        dsimp only [zSmall]; rw [dite_eq_left hq0]
      rw [hz_eq, add_sub_cancel, Complex.exp_log hLne0]
  · push Not at hq_lt
    set L : ℝ := Real.log (q : ℝ)
    have hL_ge : L₀ ≤ L := by
      have hexp_le : Real.exp L₀ ≤ (q : ℝ) := by
        have h1 : Real.exp L₀ ≤ (⌈Real.exp L₀⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈Real.exp L₀⌉₊ : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (by omega : ⌈Real.exp L₀⌉₊ ≤ q)
        exact h1.trans h2
      simpa [L] using Real.log_le_log (Real.exp_pos L₀) hexp_le
    have hL_ge12 : 12 ≤ L := hL₀_ge12.trans hL_ge
    have hL_pos : 0 < L := by linarith
    set X : ℝ := L ^ (4 / η)
    set Y : ℝ := L ^ A
    set H : ℝ := L ^ 2 + 10
    have h4η_ge16 : 16 ≤ 4 / η := by rw [le_div_iff₀ hη0]; linarith
    have hX_ge2 : 2 ≤ X := by
      have h1 : (2 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hY_ge2 : 2 ≤ Y := by
      have hL_ge2A : (2 : ℝ) ^ (1 / A) ≤ L :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / A)) ^ A := by
            rw [← Real.rpow_mul two_pos.le, one_div_mul_cancel hA.ne', Real.rpow_one]
        _ ≤ L ^ A := Real.rpow_le_rpow (by positivity) hL_ge2A hA.le
    have hH_ge8 : 8 ≤ H := by dsimp [H]; nlinarith
    have hχne1 : χ ≠ 1 := fun h1 ↦ by
      have hc := (isPrimitive_def χ).mp hprim; rw [h1, conductor_one] at hc; omega
    have hdecay : (L + Real.log (H + 4)) *
        (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2)) ≤ 1 := by
      have hlogH : Real.log (H + 4) ≤ L := by
        have hH4 : H + 4 ≤ 2 * L ^ 2 := by dsimp [H]; nlinarith
        have hexpL : 2 * L ^ 2 ≤ Real.exp L := by
          have h3 := Real.pow_div_factorial_le_exp L hL_pos.le 3
          norm_num [Nat.factorial] at h3
          have hL3 : 2 * L ^ 2 ≤ L ^ 3 / 6 := by nlinarith [sq_nonneg L]
          linarith
        simpa using Real.log_le_log (by dsimp [H]; positivity) (hH4.trans hexpL)
      have hX_neg : X ^ (-(η / 2)) = L ^ (-2 : ℝ) := by
        dsimp only [X]
        rw [← Real.rpow_mul hL_pos.le]
        congr 1; field_simp [hη0.ne']; ring
      have hterm1 : (L + Real.log (H + 4)) * X ^ (-(η / 2)) ≤ 1 / 2 := by
        rw [hX_neg, Real.rpow_neg hL_pos.le, Real.rpow_two, ← div_eq_mul_inv,
          div_le_iff₀ (by positivity)]
        nlinarith
      have hterm2 : (L + Real.log (H + 4)) * (X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2)) ≤ 1 / 2 := by
        have hX2 : X ^ (2 : ℝ) = L ^ (8 / η) := by
          dsimp only [X]; rw [← Real.rpow_mul hL_pos.le]; congr 1; ring
        have hexp_split : Real.exp (-(H - 2) / 2) ≤ Real.exp (-(L ^ 2 / 2)) :=
          Real.exp_le_exp.mpr (by dsimp [H]; linarith)
        have hfact := Real.pow_div_factorial_le_exp (L ^ 2 / 2) (by positivity) k
        have hpow_le : L ^ (8 / η + 1) ≤ (L ^ 2) ^ k / L := by
          have h8_eq : 2 * (4 / η) = 8 / η := by ring
          have h1 : L ^ (8 / η + 2) ≤ L ^ (2 * (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [show (L ^ 2) ^ k = L ^ (2 * (k : ℝ)) by
            rw [← Real.rpow_natCast (L ^ 2) k, ← Real.rpow_two, ← Real.rpow_mul hL_pos.le]]
          rw [le_div_iff₀ hL_pos, ← Real.rpow_add_one hL_pos.ne']
          simpa [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using h1
        have hexp_inv : Real.exp (-(L ^ 2 / 2)) ≤
            (2 : ℝ) ^ k * (Nat.factorial k : ℝ) / (L ^ 2) ^ k := by
          rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
          rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hfact
          linarith
        have hL_ge_big : 4 * (2 : ℝ) ^ k * (Nat.factorial k : ℝ) ≤ L :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
        calc (L + Real.log (H + 4)) * (X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2))
            ≤ (2 * L) * (L ^ (8 / η) * Real.exp (-(L ^ 2 / 2))) := by
              rw [hX2]; gcongr; linarith
          _ = 2 * L ^ (8 / η + 1) * Real.exp (-(L ^ 2 / 2)) := by
              rw [Real.rpow_add_one hL_pos.ne']; ring
          _ ≤ 2 * ((L ^ 2) ^ k / L) *
                ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) / (L ^ 2) ^ k) := by gcongr
          _ = (2 * (2 : ℝ) ^ k * (Nat.factorial k : ℝ)) / L := by
              have hne : (L ^ 2) ^ k ≠ 0 := by positivity
              field_simp [hne, hL_pos.ne']
          _ ≤ 1 / 2 := by
              rw [div_le_iff₀ hL_pos]; linarith
      linarith
    let S_sm : ℝ → ℂ := fun σ ↦
      ∑' n : ℕ, χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)
    have hS_cont : ContinuousOn S_sm (Set.Icc 1 2) := by
      have hX_pos : 0 < X := by linarith
      have hdom : Summable fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ) / X) := by
        set r : ℝ := Real.exp (-1 / (2 * X))
        have hr0 : 0 ≤ r := (Real.exp_pos _).le
        have hr1 : r < 1 := Real.exp_lt_one_iff.mpr
          (by rw [neg_div]; linarith [div_pos one_pos (by linarith : 0 < 2 * X)])
        refine ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * X)).of_nonneg_of_le
          (fun _ ↦ by positivity) fun n ↦ ?_
        have h1 : (n : ℝ) ≤ 2 * X * Real.exp ((n : ℝ) / (2 * X)) := by
          have := Real.add_one_le_exp ((n : ℝ) / (2 * X))
          exact ((div_le_iff₀ (by positivity)).mp (by linarith)).trans_eq (mul_comm _ _)
        have hrn : r ^ n = Real.exp (-(n : ℝ) / (2 * X)) := by
          dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
        have hsp : Real.exp (-(n : ℝ) / X) =
            Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)) := by
          rw [← Real.exp_add]; congr 1; field_simp [hX_pos.ne']; ring
        rw [hrn, hsp]
        calc (n : ℝ) * (Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)))
            ≤ (2 * X * Real.exp ((n : ℝ) / (2 * X))) *
                (Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X))) := by gcongr
          _ = 2 * X * (Real.exp ((n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X))) *
                Real.exp (-(n : ℝ) / (2 * X)) := by ring
          _ = 2 * X * Real.exp (-(n : ℝ) / (2 * X)) := by
              rw [← Real.exp_add, show (n : ℝ) / (2 * X) + -(n : ℝ) / (2 * X) = 0 by ring,
                Real.exp_zero, mul_one]
      have hcont_sub : Continuous fun σ : Set.Icc (1 : ℝ) 2 ↦ S_sm σ.1 := by
        refine continuous_tsum (u := fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ) / X)) ?_ hdom ?_
        · intro n
          rcases eq_or_ne n 0 with rfl | hn
          · simpa using continuous_const
          · refine (((continuous_const.mul continuous_const).mul ?_).mul continuous_const)
            exact Continuous.cpow continuous_const
              (Complex.continuous_ofReal.comp continuous_subtype_val).neg
              (fun _ ↦ Or.inl (by simp [Nat.pos_of_ne_zero hn]))
        · intro n σ
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              Real.norm_of_nonneg (Real.exp_pos _).le, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re, ofReal_re]
            have hΛ : Λ n ≤ (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log.trans (by
              linarith [Real.log_le_sub_one_of_pos hn_pos])
            have hpow : (n : ℝ) ^ (-σ.1) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero hn)
                (by linarith [σ.2.1])
            calc ‖χ n‖ * Λ n * (n : ℝ) ^ (-σ.1) * Real.exp (-(n : ℝ) / X)
                ≤ 1 * (n : ℝ) * 1 * Real.exp (-(n : ℝ) / X) := by gcongr; exact χ.norm_le_one n
              _ = (n : ℝ) * Real.exp (-(n : ℝ) / X) := by ring
      exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
    have hld_cont : ContinuousOn (fun σ : ℝ ↦ logDeriv χ.LFunction (σ : ℂ)) (Set.Icc 1 2) := by
      refine ContinuousOn.div ?_ ?_ fun t ht ↦
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχne1) (by simpa using ht.1)
      · exact ((DirichletCharacter.differentiable_LFunction hχne1).contDiff.continuous_deriv
          le_rfl).comp Complex.continuous_ofReal |>.continuousOn
      · exact ((DirichletCharacter.differentiable_LFunction hχne1).continuous.comp
          Complex.continuous_ofReal).continuousOn
    have hint_diff : ‖(∫ σ in (1 : ℝ)..2, -logDeriv χ.LFunction (σ : ℂ)) -
        ∫ σ in (1 : ℝ)..2, S_sm σ‖ ≤ C_sm * (1 / η ^ 3) := by
      have heq : (∫ σ in (1 : ℝ)..2, -logDeriv χ.LFunction (σ : ℂ)) -
          (∫ σ in (1 : ℝ)..2, S_sm σ) =
          -(∫ σ in (1 : ℝ)..2, (S_sm σ + logDeriv χ.LFunction (σ : ℂ))) := by
        have hsub_int := intervalIntegral.integral_sub (μ := volume)
          (f := fun σ : ℝ ↦ -logDeriv χ.LFunction (σ : ℂ)) (g := S_sm)
          (hld_cont.neg.intervalIntegrable_of_Icc (by norm_num))
          (hS_cont.intervalIntegrable_of_Icc (by norm_num))
        rw [← intervalIntegral.integral_neg, ← hsub_int]
        refine intervalIntegral.integral_congr fun σ _ ↦ by ring
      rw [heq, norm_neg]
      have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_sm * (1 / η ^ 3))
        (a := (1 : ℝ)) (b := 2) fun σ hσ ↦ by
          rw [Set.uIoc_of_le (by norm_num)] at hσ
          have h1 := hsm hq2 hprim hη0 hη1 hH_ge8 hX_ge2 hσ.1.le hσ.2 hZF
          calc ‖S_sm σ + logDeriv χ.LFunction (σ : ℂ)‖
              ≤ C_sm * (1 / η ^ 3) * ((L + Real.log (H + 4)) *
                  (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2))) := by
                simpa [S_sm, L, H, mul_assoc] using h1
            _ ≤ C_sm * (1 / η ^ 3) * 1 := by gcongr
            _ = C_sm * (1 / η ^ 3) := mul_one _
      have habs : |(2 : ℝ) - 1| = 1 := by norm_num
      rw [habs, mul_one] at hbd_int
      exact hbd_int
    obtain ⟨w, hw_bd, hw_exp⟩ := exists_exp_eq_LFunction_two χ
    have hL1 := LFunction_one_eq_LFunction_two_mul_exp_integral hχne1
    have hsm_int := hint χ hX_ge2
    have hcut := norm_sum_primesLE_sub_le χ hX_ge2 hY_ge2
    have hloglog : |Real.log (Real.log X) - Real.log (Real.log Y)| =
        |Real.log (4 / η) - Real.log A| := by
      have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
      have h1 : Real.log X = (4 / η) * Real.log L := Real.log_rpow hL_pos _
      have h2 : Real.log Y = A * Real.log L := Real.log_rpow hL_pos _
      rw [h1, h2, Real.log_mul (by positivity) hlogL_pos.ne',
        Real.log_mul hA.ne' hlogL_pos.ne']
      congr 1; ring
    rw [hloglog] at hcut
    set z : ℂ := w + ((∫ σ in (1 : ℝ)..2, -logDeriv χ.LFunction (σ : ℂ)) -
        ∫ σ in (1 : ℝ)..2, S_sm σ) +
      ((∫ σ in (1 : ℝ)..2, S_sm σ) - ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p / (p : ℂ)) +
      ((∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p / (p : ℂ)) - ∑ p ∈ Nat.primesLE ⌊Y⌋₊, χ p / (p : ℂ))
    refine ⟨z, ?_, ?_⟩
    · have hz_bd : ‖z‖ ≤ C_large := by
        dsimp only [z, C_large]
        calc ‖_ + _ + _ + _‖
            ≤ ‖w‖ + ‖(∫ σ in (1 : ℝ)..2, -logDeriv χ.LFunction (σ : ℂ)) -
                ∫ σ in (1 : ℝ)..2, S_sm σ‖ +
              ‖(∫ σ in (1 : ℝ)..2, S_sm σ) - ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p / (p : ℂ)‖ +
              ‖(∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p / (p : ℂ)) -
                ∑ p ∈ Nat.primesLE ⌊Y⌋₊, χ p / (p : ℂ)‖ :=
              (norm_add_le _ _).trans (by
                gcongr
                exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _))
          _ ≤ 2 + C_sm * (1 / η ^ 3) + C_int + (|Real.log (4 / η) - Real.log A| + 46) := by
              gcongr
          _ = 2 + C_sm * (1 / η ^ 3) + C_int + |Real.log (4 / η) - Real.log A| + 46 := by ring
      linarith [le_max_right C_small C_large]
    · rw [hL1, hw_exp, ← Complex.exp_add]
      congr 1; dsimp only [z, Y, L]; ring

/-! ### 3. Unconditional Short Euler Product off `O_{ε, A}(Q^ε)` Exceptions -/

/-- **Unconditional short Euler product for primitive Dirichlet characters** (Lemke Oliver–Smith /
Granville–Soundararajan): for every `ε > 0` and `A > 0`, there exists `C > 0` such that for every
`Q ≥ 2`, there is an exceptional finset `Exc` of primitive Dirichlet characters of modulus
`2 ≤ q ≤ Q` with `(Exc.card : ℝ) ≤ C * (Q : ℝ) ^ ε` outside which
`L(1, χ) = exp (∑_{p ≤ (log q)^A} χ(p) / p + O_{ε, A}(1))`. -/
theorem exists_shortEuler_primChars {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 2 ≤ Q →
      ∃ Exc : Finset (Σ q : ℕ, DirichletCharacter ℂ q),
        (Exc.card : ℝ) ≤ C * (Q : ℝ) ^ ε ∧
        ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
          2 ≤ q → q ≤ Q → χ.IsPrimitive → (⟨q, χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ∉ Exc →
          ∃ z : ℂ, ‖z‖ ≤ C ∧
            χ.LFunction 1 = Complex.exp
              ((∑ p ∈ Nat.primesLE ⌊(Real.log (q : ℝ)) ^ A⌋₊, χ p / (p : ℂ)) + z) := by
  obtain ⟨η, hη0, hη8, C₁, hC₁, hcard⟩ :=
    exists_card_exceptionalPrimChars_polylog_height_le hε
      (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨C₂, hC₂, hshort⟩ := exists_shortEuler_of_hasNoZeroInBox hη0 (by linarith) hA
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun Q hQ ↦ ?_⟩
  refine ⟨exceptionalPrimChars Q (1 - η) ((Real.log (Q : ℝ)) ^ 2 + 10), ?_, ?_⟩
  · have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q by omega))
    have hH_le : (Real.log (Q : ℝ)) ^ 2 + 10 ≤ 10 * (1 + Real.log (Q : ℝ)) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    exact (hcard Q _ hQ (by positivity) hH_le).trans (by gcongr; exact le_max_left _ _)
  · intro q _ χ hq2 hqQ hprim hnot
    have hZF_Q : HasNoZeroInBox χ (1 - η) ((Real.log (Q : ℝ)) ^ 2 + 10) := by
      by_contra hno
      exact hnot (mk_mem_exceptionalPrimChars.mpr ⟨hq2, hqQ, hprim, hno⟩)
    have hlog_le : (Real.log (q : ℝ)) ^ 2 + 10 ≤ (Real.log (Q : ℝ)) ^ 2 + 10 := by
      have h1 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      have h2 : Real.log (q : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hqQ)
      nlinarith
    obtain ⟨z, hz, hexp⟩ := hshort hq2 hprim (hZF_Q.mono le_rfl hlog_le)
    exact ⟨z, hz.trans (le_max_right _ _), hexp⟩

/-- Real-part logarithmic-modulus corollary of `exists_shortEuler_primChars`:
`|Real.log ‖χ.LFunction 1‖ - ∑_{p ≤ (log q)^A} (χ p).re / p| ≤ C` outside `Exc`. -/
theorem exists_abs_log_norm_LFunction_one_sub_shortEuler_le {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 2 ≤ Q →
      ∃ Exc : Finset (Σ q : ℕ, DirichletCharacter ℂ q),
        (Exc.card : ℝ) ≤ C * (Q : ℝ) ^ ε ∧
        ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
          2 ≤ q → q ≤ Q → χ.IsPrimitive → (⟨q, χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ∉ Exc →
          |Real.log ‖χ.LFunction 1‖ -
              ∑ p ∈ Nat.primesLE ⌊(Real.log (q : ℝ)) ^ A⌋₊, (χ p).re / (p : ℝ)| ≤ C := by
  obtain ⟨C, hC, hmain⟩ := exists_shortEuler_primChars hε hA
  refine ⟨C, hC, fun Q hQ ↦ ?_⟩
  obtain ⟨Exc, hcard, hExc⟩ := hmain Q hQ
  refine ⟨Exc, hcard, fun {q} _ χ hq2 hqQ hprim hnot ↦ ?_⟩
  obtain ⟨z, hz, hexp⟩ := hExc χ hq2 hqQ hprim hnot
  rw [hexp, Complex.norm_exp, Real.log_exp, Complex.add_re, Complex.re_sum]
  have hsum_re : ∑ p ∈ Nat.primesLE ⌊(Real.log (q : ℝ)) ^ A⌋₊, (χ p / (p : ℂ)).re =
      ∑ p ∈ Nat.primesLE ⌊(Real.log (q : ℝ)) ^ A⌋₊, (χ p).re / (p : ℝ) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  rw [hsum_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm z).trans hz

end DirichletCharacter

/-! ### 4. Abelian Galois Character Short Euler Product Corollary over `ℚ` -/

namespace TauCeti.LFunctions

/-- The primitive Dirichlet character of modulus `q = Ideal.absNorm ψ.conductor.finitePart`
attached to any `ψ : PrimitiveRayClassCharacter ℚ`. -/
@[expose] def primitiveRayClassToDirichlet (ψ : PrimitiveRayClassCharacter ℚ) :
    Σ q : ℕ, DirichletCharacter ℂ q :=
  let q := Ideal.absNorm ψ.conductor.finitePart
  let hq : q ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot
  ⟨q, ratDirichletEquiv q hq (ψ.character.induced (dvd_ratModulus_absNorm ψ.conductor))⟩

/-- The modulus of `primitiveRayClassToDirichlet ψ` is `Ideal.absNorm ψ.conductor.finitePart`. -/
@[simp]
theorem primitiveRayClassToDirichlet_fst (ψ : PrimitiveRayClassCharacter ℚ) :
    (primitiveRayClassToDirichlet ψ).1 = Ideal.absNorm ψ.conductor.finitePart := rfl

/-- The Dirichlet character attached to `ψ : PrimitiveRayClassCharacter ℚ` is primitive. -/
theorem primitiveRayClassToDirichlet_isPrimitive (ψ : PrimitiveRayClassCharacter ℚ) :
    (primitiveRayClassToDirichlet ψ).2.IsPrimitive := by
  set q := Ideal.absNorm ψ.conductor.finitePart
  have hq : q ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot
  let _ : NeZero q := ⟨hq⟩
  rw [DirichletCharacter.isPrimitive_def]
  change (ratDirichletEquiv q hq
    (ψ.character.induced (dvd_ratModulus_absNorm ψ.conductor))).conductor = q
  rw [← RayClassCharacter.absNorm_conductor_finitePart, RayClassCharacter.conductor_induced,
    ψ.conductor_character]

/-- Round-trip identity: `toPrimitiveRayClassRat` of `primitiveRayClassToDirichlet ψ` equals `ψ`. -/
theorem toPrimitiveRayClassRat_primitiveRayClassToDirichlet (ψ : PrimitiveRayClassCharacter ℚ) :
    let hnz : NeZero (primitiveRayClassToDirichlet ψ).1 :=
      ⟨Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot⟩
    @DirichletCharacter.toPrimitiveRayClassRat _ hnz (primitiveRayClassToDirichlet ψ).2 = ψ := by
  intro hnz
  set q := Ideal.absNorm ψ.conductor.finitePart
  have hq : q ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot
  rw [DirichletCharacter.toPrimitiveRayClassRat_def]
  change PrimitiveRayClassCharacter.of
    ((ratDirichletEquiv q hq).symm
      (ratDirichletEquiv q hq (ψ.character.induced (dvd_ratModulus_absNorm ψ.conductor)))) = ψ
  rw [MulEquiv.symm_apply_apply, PrimitiveRayClassCharacter.of_induced,
    PrimitiveRayClassCharacter.of_character]

/-- For any nontrivial `ψ : PrimitiveRayClassCharacter ℚ`, `2 ≤ (primitiveRayClassToDirichlet ψ).1`
and `heckeLFunctionC ψ.character s = (primitiveRayClassToDirichlet ψ).2.LFunction s` for all
`s : ℂ`. -/
theorem heckeLFunctionC_eq_primitiveRayClassToDirichlet_LFunction
    {ψ : PrimitiveRayClassCharacter ℚ} (hψ : ψ ≠ 1) :
    2 ≤ (primitiveRayClassToDirichlet ψ).1 ∧
    ∀ s : ℂ, heckeLFunctionC ψ.character s =
      @DirichletCharacter.LFunction _
        ⟨Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot⟩
        (primitiveRayClassToDirichlet ψ).2 s := by
  have hq_ne0 : (primitiveRayClassToDirichlet ψ).1 ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot
  let _ : NeZero (primitiveRayClassToDirichlet ψ).1 := ⟨hq_ne0⟩
  have hq_ge2 : 2 ≤ (primitiveRayClassToDirichlet ψ).1 := by
    by_contra hlt
    have hq1 : Ideal.absNorm ψ.conductor.finitePart = 1 := by
      have : (primitiveRayClassToDirichlet ψ).1 = 1 := by omega
      exact this
    have hχ1 : (primitiveRayClassToDirichlet ψ).2 = 1 := by
      have h1 : (primitiveRayClassToDirichlet ψ).1 = 1 := hq1
      set p := primitiveRayClassToDirichlet ψ
      rcases p with ⟨m, χ⟩
      dsimp only at h1 ⊢; subst h1
      exact Subsingleton.elim χ 1
    have hrt := toPrimitiveRayClassRat_primitiveRayClassToDirichlet ψ
    have hψ1 : ψ = 1 := by
      rw [← hrt, DirichletCharacter.toPrimitiveRayClassRat_def, hχ1, map_one,
        PrimitiveRayClassCharacter.of_one]
    exact hψ hψ1
  refine ⟨hq_ge2, fun s ↦ ?_⟩
  have h := DirichletCharacter.heckeLFunctionC_toPrimitiveRayClassRat hq_ge2
    (primitiveRayClassToDirichlet_isPrimitive ψ) s
  rw [toPrimitiveRayClassRat_primitiveRayClassToDirichlet ψ] at h
  exact h

/-- For a finite abelian Galois extension `K / ℚ` and character `χ : (K ≃ₐ[ℚ] K) →* ℂˣ`,
the primitive Dirichlet character attached to `primitiveArtinCharacter ℚ K χ` has modulus equal to
`artinConductor ℚ K (fun g ↦ (χ g : ℂ))`. -/
theorem artinConductor_eq_primitiveRayClassToDirichlet_fst
    {K : Type} [Field K] [NumberField K] [IsAbelianGalois ℚ K] (χ : (K ≃ₐ[ℚ] K) →* ℂˣ) :
    artinConductor ℚ K (fun g ↦ (χ g : ℂ)) =
      ((primitiveRayClassToDirichlet (ClassFieldTheory.primitiveArtinCharacter ℚ K χ)).1 : ℝ) := by
  rw [artinConductor_eq_absNorm_abelianConductor, primitiveRayClassToDirichlet_fst,
    ClassFieldTheory.conductor_primitiveArtinCharacter]

/-- **Abelian Artin–Hecke short Euler product corollary over `ℚ`**: for every `ε > 0` and `A > 0`,
there exists `C > 0` such that for every `Q ≥ 2`, there is a finite exceptional set `Exc` of
primitive Dirichlet characters of modulus `2 ≤ q ≤ Q` with `(Exc.card : ℝ) ≤ C * (Q : ℝ) ^ ε`
such that for EVERY finite abelian Galois extension `K / ℚ` and nontrivial character
`χ : (K ≃ₐ[ℚ] K) →* ℂˣ` with `artinConductor ℚ K (fun g ↦ (χ g : ℂ)) ≤ Q` whose primitive
Dirichlet character lies outside `Exc`,
`heckeLFunctionC (primitiveArtinCharacter ℚ K χ).character 1 =
  exp (∑_{p ≤ (log q(χ))^A} χ_D(p) / p + z)` with `‖z‖ ≤ C`. -/
theorem exists_shortEuler_abelianArtin_rat {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 2 ≤ Q →
      ∃ Exc : Finset (Σ q : ℕ, DirichletCharacter ℂ q),
        (Exc.card : ℝ) ≤ C * (Q : ℝ) ^ ε ∧
        ∀ {K : Type} [Field K] [NumberField K] [IsAbelianGalois ℚ K]
          (χ : (K ≃ₐ[ℚ] K) →* ℂˣ), χ ≠ 1 →
          artinConductor ℚ K (fun g ↦ (χ g : ℂ)) ≤ (Q : ℝ) →
          primitiveRayClassToDirichlet (ClassFieldTheory.primitiveArtinCharacter ℚ K χ) ∉ Exc →
          ∃ z : ℂ, ‖z‖ ≤ C ∧
            heckeLFunctionC (ClassFieldTheory.primitiveArtinCharacter ℚ K χ).character 1 =
              Complex.exp
                ((∑ p ∈ Nat.primesLE ⌊(Real.log (artinConductor ℚ K (fun g ↦ (χ g : ℂ)))) ^ A⌋₊,
                    (primitiveRayClassToDirichlet
                      (ClassFieldTheory.primitiveArtinCharacter ℚ K χ)).2 p / (p : ℂ)) + z) := by
  obtain ⟨C, hC, hmain⟩ := DirichletCharacter.exists_shortEuler_primChars hε hA
  refine ⟨C, hC, fun Q hQ ↦ ?_⟩
  obtain ⟨Exc, hcard, hExc⟩ := hmain Q hQ
  refine ⟨Exc, hcard, fun {K} _ _ _ χ hχ hcond hnot ↦ ?_⟩
  set ψ := ClassFieldTheory.primitiveArtinCharacter ℚ K χ
  have hψne1 : ψ ≠ 1 :=
    mt (ClassFieldTheory.primitiveArtinCharacter_eq_one_iff (K := ℚ) (L := K)).mp hχ
  obtain ⟨hq2, hL⟩ := heckeLFunctionC_eq_primitiveRayClassToDirichlet_LFunction hψne1
  have hq_eq : artinConductor ℚ K (fun g ↦ (χ g : ℂ)) =
      ((primitiveRayClassToDirichlet ψ).1 : ℝ) :=
    artinConductor_eq_primitiveRayClassToDirichlet_fst χ
  have hqQ : (primitiveRayClassToDirichlet ψ).1 ≤ Q := by
    exact_mod_cast hq_eq ▸ hcond
  let _ : NeZero (primitiveRayClassToDirichlet ψ).1 :=
    ⟨Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot⟩
  obtain ⟨z, hz, hexp⟩ := hExc (primitiveRayClassToDirichlet ψ).2
    hq2 hqQ (primitiveRayClassToDirichlet_isPrimitive ψ) hnot
  refine ⟨z, hz, ?_⟩
  rw [hL 1, hq_eq]
  exact hexp

/-- **Concrete nontrivial witness on `CyclotomicField 4 ℚ / ℚ`**: exhibits a faithful nontrivial
Galois character `χ : Gal(ℚ(ζ₄) / ℚ) →* ℂˣ` whose attached primitive Dirichlet character has
conductor `4` and the same `L`-function as
`heckeLFunctionC (primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) χ).character`. -/
theorem exists_nontrivial_cyclotomicFour_dirichlet_bridge :
    have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    have : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
      IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
    ∃ χ : (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) →* ℂˣ,
      χ ≠ 1 ∧
      (primitiveRayClassToDirichlet
        (ClassFieldTheory.primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) χ)).1 = 4 ∧
      (primitiveRayClassToDirichlet
        (ClassFieldTheory.primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) χ)).2.IsPrimitive ∧
      artinConductor ℚ (CyclotomicField 4 ℚ) (fun g ↦ (χ g : ℂ)) = 4 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
  obtain ⟨χ, hχ, _, hcond4⟩ := exists_nontrivial_artinConductor_cyclotomicFour_eq_four
  have hq4 : (primitiveRayClassToDirichlet
      (ClassFieldTheory.primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) χ)).1 = 4 := by
    have h1 := artinConductor_eq_primitiveRayClassToDirichlet_fst χ
    rw [hcond4] at h1
    exact_mod_cast h1.symm
  exact ⟨χ, hχ, hq4, primitiveRayClassToDirichlet_isPrimitive _, hcond4⟩

end TauCeti.LFunctions
