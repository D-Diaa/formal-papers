module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Primitive

import PaperLib.NumberTheory.ClassFieldHecke.BrauerSiegel
import PaperLib.NumberTheory.DirichletCharacter.OddSquareSum
import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.Decay
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LFunction

/-!
# Poisson Summation for Primitive Characters, Discrete Large Sieve, and Siegel's Lower Bound

This module develops three core analytic tools for Dirichlet characters under standard Lean
axioms:

1. **Poisson summation for primitive complex Dirichlet characters and Fourier tail decay**:
   - `Real.exists_one_add_abs_pow_mul_norm_fourier_le`: rapid polynomial decay
     $(1 + \lvert x \rvert)^k \lVert \mathcal{F} f(x) \rVert \le C$ for smooth compactly supported
     functions $f : \mathbb{R} \to E$.
   - `DirichletCharacter.tsum_mul_schwartz_eq_gaussSum_mul_tsum`: for a primitive character
     $\chi \pmod{q}$ ($q \ge 1$), smooth compactly supported $W : \mathbb{R} \to \mathbb{C}$, and
     $N > 0$,
     $\sum_{n \in \mathbb{Z}} \chi(n)\,W(n / N) =
       \frac{N\,\tau(\chi)}{q} \sum_{m \in \mathbb{Z}} \overline{\chi(m)}\,\mathcal{F} W(m N / q)$,
     together with its real-valued test function specialization
     `DirichletCharacter.tsum_mul_ofReal_schwartz_eq_gaussSum_mul_tsum`.
   - `DirichletCharacter.exists_norm_tsum_fourier_tail_le`: quantitative Fourier tail bound
     $\sum_{\lvert m \rvert > M} \lVert \mathcal{F} W(m r) \rVert \le
     C\,r^{-A}\,\max(1, M)^{1 - A}$ for $A \ge 2$, $r > 0$, and $M \ge 0$.
2. **All-characters discrete large sieve inequality and divisor power bound**:
   - `DirichletCharacter.sum_norm_sum_Icc_sq_le` and
     `DirichletCharacter.sum_norm_sum_subset_Icc_sq_le`:
     $\sum_{\chi \pmod{q}} \bigl\lvert \sum_{n \in s} a_n \chi(n) \bigr\rvert^2
       \le (N + q) \sum_{\substack{n \in s \\ \gcd(n, q) = 1}} \lvert a_n \rvert^2$
     for $s \subseteq [1, N]$.
   - `Nat.exists_card_divisors_le_mul_rpow`: sub-polynomial divisor bound
     $\tau(n) \le C\,n^\sigma$ for every $\sigma > 0$ and $n \ge 1$.
3. **Siegel's lower bound on $L(1, \chi)$**:
   - `DirichletCharacter.exists_pos_mul_rpow_le_LFunction_one_of_isQuadratic` and
     `DirichletCharacter.exists_pos_mul_rpow_le_LFunction_one_of_real`: for every $\varepsilon > 0$,
     there exists $C > 0$ such that every primitive quadratic (equivalently real-valued) complex
     Dirichlet character $\chi$ of modulus $q > 1$ satisfies
     $C\,q^{-\varepsilon} \le \mathrm{Re}\,L(1, \chi) \le \lVert L(1, \chi) \rVert$ and
     $\mathrm{Im}\,L(1, \chi) = 0$.
4. **Non-vacuity and sharpness witnesses**:
   - Concrete witnesses at $q = 3$ and $q = 4$, divisor-bound sharpness at $\sigma = 0$, and
     sharpness of $1 < q$ in Siegel's lower bound at $q = 1$ (where $L(1, 1) = \zeta(1) < 0$).

## Main declarations

- `Real.exists_one_add_abs_pow_mul_norm_fourier_le`
- `DirichletCharacter.tsum_mul_schwartz_eq_gaussSum_mul_tsum`
- `DirichletCharacter.tsum_mul_ofReal_schwartz_eq_gaussSum_mul_tsum`
- `DirichletCharacter.exists_norm_tsum_fourier_tail_le`
- `DirichletCharacter.sum_norm_sum_Icc_sq_le`
- `DirichletCharacter.sum_norm_sum_subset_Icc_sq_le`
- `Nat.exists_card_divisors_le_mul_rpow`
- `DirichletCharacter.exists_pos_mul_rpow_le_LFunction_one_of_isQuadratic`
- `DirichletCharacter.exists_pos_mul_rpow_le_LFunction_one_of_real`
-/

public section

open Complex Finset MeasureTheory
open scoped ContDiff FourierTransform Real SchwartzMap

/-! ### 1. Rapid Fourier Decay, Twisted Poisson Summation, and Fourier Tail Bounds -/

section PoissonSummation

/-- For any smooth compactly supported function `f : ℝ → E` and any exponent `k : ℕ`, there
exists `C > 0` such that `(1 + |x|) ^ k * ‖𝓕 f x‖ ≤ C` for all `x : ℝ`. -/
theorem Real.exists_one_add_abs_pow_mul_norm_fourier_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (k : ℕ) :
    ∃ C > 0, ∀ x : ℝ, (1 + |x|) ^ k * ‖𝓕 f x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hf hsupp k
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1), fun x ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using (hC₀ x).trans (le_max_left C₀ 1)

namespace DirichletCharacter

open PaperLib.DirichletCharacter

private lemma fourier_comp_mul_add (W : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (d w : ℝ) :
    𝓕 (fun x : ℝ ↦ W (c * x + d)) w =
      ((c⁻¹ : ℝ) : ℂ) * Complex.exp (2 * π * I * ((d * w / c : ℝ) : ℂ)) * 𝓕 W (w / c) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let g : ℝ → ℂ := fun y ↦ Complex.exp (↑(-2 * π * ((y - d) / c) * w) * I) * W y
  have hgx : ∀ x : ℝ, Complex.exp (↑(-2 * π * x * w) * I) * W (c * x + d) = g (c * x + d) := by
    intro x
    have hx : (c * x + d - d) / c = x := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hc.ne']
    simp only [g, hx]
  simp_rw [hgx]
  have hshift : (∫ x : ℝ, g (c * x + d)) = ∫ u : ℝ, g (c * u) := by
    have hrew : (fun x : ℝ ↦ g (c * x + d)) = fun x : ℝ ↦ g (c * (x + d / c)) := by
      ext x
      have hx : c * (x + d / c) = c * x + d := by field_simp [hc.ne']
      rw [hx]
    rw [hrew]
    exact integral_add_right_eq_self (fun u : ℝ ↦ g (c * u)) (d / c)
  rw [hshift, Measure.integral_comp_mul_left g c, abs_of_pos (inv_pos.mpr hc), Complex.real_smul]
  have hgy : ∀ y : ℝ, g y = Complex.exp (2 * π * I * ((d * w / c : ℝ) : ℂ)) *
      (Complex.exp (↑(-2 * π * y * (w / c)) * I) * W y) := by
    intro y
    dsimp only [g]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    field_simp [hc_ne]
    ring
  have hint : (∫ y : ℝ, g y) = Complex.exp (2 * π * I * ((d * w / c : ℝ) : ℂ)) *
      ∫ y : ℝ, Complex.exp (↑(-2 * π * y * (w / c)) * I) * W y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hgy)
  rw [hint, ← mul_assoc]

private noncomputable def schwartzMapCosetRescale {W : ℝ → ℂ} (hW : ContDiff ℝ ∞ W)
    (hsupp : HasCompactSupport W) (q : ℕ) [NeZero q] (a : ZMod q) {N : ℝ} (hN : 0 < N) :
    𝓢(ℝ, ℂ) :=
  let c : ℝ := (q : ℝ) / N
  let d : ℝ := (a.val : ℝ) / N
  have hc : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q)) hN.ne'
  let φ : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addRight d)
  have heq : (fun x : ℝ ↦ W (c * x + d)) = W ∘ φ := rfl
  have hsupp' : HasCompactSupport (fun x : ℝ ↦ W (c * x + d)) :=
    heq ▸ hsupp.comp_homeomorph φ
  have hcd' : ContDiff ℝ ∞ (fun x : ℝ ↦ W (c * x + d)) :=
    hW.comp (by fun_prop)
  hsupp'.toSchwartzMap hcd'

private lemma schwartzMapCosetRescale_apply {W : ℝ → ℂ} (hW : ContDiff ℝ ∞ W)
    (hsupp : HasCompactSupport W) (q : ℕ) [NeZero q] (a : ZMod q) {N : ℝ} (hN : 0 < N) (x : ℝ) :
    schwartzMapCosetRescale hW hsupp q a hN x =
      W (((a.val : ℝ) + (q : ℝ) * x) / N) := by
  dsimp only [schwartzMapCosetRescale]
  rw [HasCompactSupport.toSchwartzMap_toFun]
  congr 1
  ring

private lemma fourier_schwartzMapCosetRescale {W : ℝ → ℂ} (hW : ContDiff ℝ ∞ W)
    (hsupp : HasCompactSupport W) (q : ℕ) [NeZero q] (a : ZMod q) {N : ℝ} (hN : 0 < N) (m : ℤ) :
    𝓕 (schwartzMapCosetRescale hW hsupp q a hN) (m : ℝ) =
      ((N : ℂ) / (q : ℂ)) * ZMod.stdAddChar ((m : ZMod q) * a) *
        𝓕 W ((m : ℝ) * N / q) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : (0 : ℝ) < (q : ℝ) / N := div_pos hq_pos hN
  have hcoe : (schwartzMapCosetRescale hW hsupp q a hN : ℝ → ℂ) =
      fun x : ℝ ↦ W (((q : ℝ) / N) * x + (a.val : ℝ) / N) := by
    ext x
    rw [schwartzMapCosetRescale_apply]
    congr 1
    ring
  rw [SchwartzMap.fourier_coe, hcoe, fourier_comp_mul_add W hc ((a.val : ℝ) / N) (m : ℝ)]
  have hinv : ((((q : ℝ) / N)⁻¹ : ℝ) : ℂ) = (N : ℂ) / (q : ℂ) := by
    push_cast
    rw [inv_div]
  have harg : (m : ℝ) / ((q : ℝ) / N) = (m : ℝ) * N / q := by
    field_simp [hq_pos.ne', hN.ne']
  have hchar : Complex.exp (2 * π * I * (((a.val : ℝ) / N * (m : ℝ) / ((q : ℝ) / N) : ℝ) : ℂ)) =
      ZMod.stdAddChar ((m : ZMod q) * a) := by
    have hzmod : (m : ZMod q) * a = (((m * (a.val : ℤ) : ℤ) : ZMod q)) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hzmod, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    field_simp [hq_pos.ne', hN.ne']
  rw [hinv, harg, hchar]

private lemma summable_schwartz_int (f : 𝓢(ℝ, ℂ)) : Summable (fun m : ℤ ↦ f m) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

/-- **Poisson summation formula for primitive complex Dirichlet characters**: for any modulus
`q ≥ 1`, any primitive `χ : DirichletCharacter ℂ q`, any smooth compactly supported
`W : ℝ → ℂ`, and any `N > 0`,
`∑' n : ℤ, χ n * W (n / N) =
  ((N * gaussSum χ ZMod.stdAddChar) / q) * ∑' m : ℤ, conj (χ m) * 𝓕 W (m * N / q)`. -/
theorem tsum_mul_schwartz_eq_gaussSum_mul_tsum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {W : ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hsupp : HasCompactSupport W) {N : ℝ} (hN : 0 < N) :
    ∑' n : ℤ, χ n * W ((n : ℝ) / N) =
      ((N : ℂ) * gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
        ∑' m : ℤ, starRingEnd ℂ (χ m) * 𝓕 W ((m : ℝ) * N / q) := by
  classical
  have hq_ne : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne q)
  let g : ZMod q → ℤ → ℂ := fun a n ↦
    if a = (n : ZMod q) then χ n * W ((n : ℝ) / N) else 0
  have hg_sum : ∀ a : ZMod q, Summable (g a) := by
    intro a
    let fa : 𝓢(ℝ, ℂ) := schwartzMapCosetRescale hW hsupp q a hN
    let emb : ℤ ↪ ℤ := ⟨fun k ↦ (a.val : ℤ) + (q : ℤ) * k,
      fun k₁ k₂ h ↦ mul_left_cancel₀ hq_ne (add_left_cancel h)⟩
    have hemb_apply : ∀ k : ℤ, emb k = (a.val : ℤ) + (q : ℤ) * k := fun _ ↦ rfl
    have hfa_sum : Summable (fun k : ℤ ↦ χ a * fa k) :=
      (summable_schwartz_int fa).mul_left (χ a)
    have hcomp : (fun k : ℤ ↦ g a (emb k)) = fun k : ℤ ↦ χ a * fa k := by
      ext k
      have hmod : a = (((a.val : ℤ) + (q : ℤ) * k : ℤ) : ZMod q) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
      dsimp only [g, fa]
      rw [hemb_apply, ite_eq_left hmod, ← hmod, schwartzMapCosetRescale_apply]
      congr 2
      push_cast
      ring
    have hout : ∀ n : ℤ, n ∉ Set.range emb → g a n = 0 := by
      intro n hn
      dsimp only [g]
      refine ite_eq_right fun hna ↦ hn ?_
      refine ⟨(n - (a.val : ℤ)) / (q : ℤ), ?_⟩
      have hdvd : (q : ℤ) ∣ (n - (a.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← hna, ZMod.natCast_zmod_val, sub_self]
      rw [hemb_apply, Int.mul_ediv_cancel' hdvd, add_sub_cancel]
    have hga_comp : Summable (g a ∘ ⇑emb) :=
      hfa_sum.congr (g := g a ∘ ⇑emb) fun k ↦ (congrFun hcomp k).symm
    exact (Function.Injective.summable_iff emb.injective hout).mp hga_comp
  have hsplit : ∑' n : ℤ, χ n * W ((n : ℝ) / N) =
      ∑ a : ZMod q, χ a * ∑' m : ℤ, 𝓕 (schwartzMapCosetRescale hW hsupp q a hN) (m : ℝ) := by
    have hpt : (fun n : ℤ ↦ χ n * W ((n : ℝ) / N)) = fun n : ℤ ↦ ∑ a : ZMod q, g a n := by
      ext n
      symm
      simpa only [g, Finset.mem_univ, ↓reduceIte] using
        Finset.sum_ite_eq' Finset.univ (n : ZMod q) (fun _ ↦ χ n * W ((n : ℝ) / N))
    rw [hpt, Summable.tsum_finsetSum (fun a _ ↦ hg_sum a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let fa : 𝓢(ℝ, ℂ) := schwartzMapCosetRescale hW hsupp q a hN
    let emb : ℤ ↪ ℤ := ⟨fun k ↦ (a.val : ℤ) + (q : ℤ) * k,
      fun k₁ k₂ h ↦ mul_left_cancel₀ hq_ne (add_left_cancel h)⟩
    have hemb_apply : ∀ k : ℤ, emb k = (a.val : ℤ) + (q : ℤ) * k := fun _ ↦ rfl
    have hcomp : (fun k : ℤ ↦ g a (emb k)) = fun k : ℤ ↦ χ a * fa k := by
      ext k
      have hmod : a = (((a.val : ℤ) + (q : ℤ) * k : ℤ) : ZMod q) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
      dsimp only [g, fa]
      rw [hemb_apply, ite_eq_left hmod, ← hmod, schwartzMapCosetRescale_apply]
      congr 2
      push_cast
      ring
    have hout : ∀ n : ℤ, n ∉ Set.range emb → g a n = 0 := by
      intro n hn
      dsimp only [g]
      refine ite_eq_right fun hna ↦ hn ?_
      refine ⟨(n - (a.val : ℤ)) / (q : ℤ), ?_⟩
      have hdvd : (q : ℤ) ∣ (n - (a.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← hna, ZMod.natCast_zmod_val, sub_self]
      rw [hemb_apply, Int.mul_ediv_cancel' hdvd, add_sub_cancel]
    rw [← Function.Injective.tsum_eq emb.injective (Function.support_subset_iff'.mpr hout),
      hcomp, tsum_mul_left]
    congr 1
    have hpois := SchwartzMap.tsum_eq_tsum_fourier fa 0
    simpa only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] using hpois
  have hfourier_sum : ∀ a : ZMod q,
      Summable (fun m : ℤ ↦ χ a * 𝓕 (schwartzMapCosetRescale hW hsupp q a hN) (m : ℝ)) := by
    intro a
    exact (summable_schwartz_int (𝓕 (schwartzMapCosetRescale hW hsupp q a hN))).mul_left (χ a)
  rw [hsplit]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun a _ ↦ hfourier_sum a)]
  have hterm : (fun m : ℤ ↦ ∑ a : ZMod q,
      χ a * 𝓕 (schwartzMapCosetRescale hW hsupp q a hN) (m : ℝ)) =
      fun m : ℤ ↦ ((N : ℂ) * gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
        (starRingEnd ℂ (χ m) * 𝓕 W ((m : ℝ) * N / q)) := by
    ext m
    have hrew : ∀ a : ZMod q,
        χ a * 𝓕 (schwartzMapCosetRescale hW hsupp q a hN) (m : ℝ) =
          ((N : ℂ) / (q : ℂ)) * 𝓕 W ((m : ℝ) * N / q) *
            (χ a * (ZMod.stdAddChar.mulShift (m : ZMod q)) a) := by
      intro a
      rw [fourier_schwartzMapCosetRescale hW hsupp q a hN m, AddChar.mulShift_apply]
      ring
    simp_rw [hrew, ← Finset.mul_sum]
    change ((N : ℂ) / (q : ℂ)) * 𝓕 W ((m : ℝ) * N / q) *
        gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) = _
    rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (m : ZMod q),
      ← MulChar.star_apply', RCLike.star_def]
    ring
  rw [hterm, tsum_mul_left]

/-- Real-valued test function specialization of
`DirichletCharacter.tsum_mul_schwartz_eq_gaussSum_mul_tsum`. -/
theorem tsum_mul_ofReal_schwartz_eq_gaussSum_mul_tsum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {W : ℝ → ℝ}
    (hW : ContDiff ℝ ∞ W) (hsupp : HasCompactSupport W) {N : ℝ} (hN : 0 < N) :
    ∑' n : ℤ, χ n * (W ((n : ℝ) / N) : ℂ) =
      ((N : ℂ) * gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
        ∑' m : ℤ, starRingEnd ℂ (χ m) * 𝓕 (fun x : ℝ ↦ (W x : ℂ)) ((m : ℝ) * N / q) :=
  tsum_mul_schwartz_eq_gaussSum_mul_tsum hχ (Complex.ofRealCLM.contDiff.comp hW)
    (hsupp.comp_left Complex.ofReal_zero) hN

private lemma tsum_pnat_inv_pow_le {A : ℕ} (hA : 2 ≤ A) {M : ℝ} (hM : 0 ≤ M) :
    (∑' k : ℕ+, if M < (k : ℝ) then ((k : ℝ) ^ A)⁻¹ else 0) ≤
      (2 : ℝ) ^ (A - 1) * (max 1 M) ^ (1 - (A : ℝ)) := by
  let K : ℕ := ⌊M⌋₊
  have hiff : ∀ k : ℕ+, M < (k : ℝ) ↔ K < (k : ℕ) := fun k ↦ by
    constructor
    · intro hk
      exact Nat.cast_lt.mp ((Nat.floor_le hM).trans_lt hk)
    · intro hk
      have hk1 : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      exact (Nat.lt_floor_add_one M).trans_le hk1
  have hnat_sum : Summable (fun n : ℕ ↦
      if K < n + 1 then (((n + 1 : ℕ) : ℝ) ^ A)⁻¹ else 0) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable)
    split_ifs
    · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      simpa [one_div, add_comm] using
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 hA)
    · positivity
  have hpnat_eq : (∑' k : ℕ+, if M < (k : ℝ) then ((k : ℝ) ^ A)⁻¹ else 0) =
      ∑' j : ℕ, (((K + 1 + j : ℕ) : ℝ) ^ A)⁻¹ := by
    have h1 : (∑' k : ℕ+, if M < (k : ℝ) then ((k : ℝ) ^ A)⁻¹ else 0) =
        ∑' n : ℕ, if K < n + 1 then (((n + 1 : ℕ) : ℝ) ^ A)⁻¹ else 0 := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      refine tsum_congr fun n ↦ if_congr (hiff (Equiv.pnatEquivNat.symm n)) rfl rfl
    rw [h1, ← hnat_sum.sum_add_tsum_nat_add K]
    have hhead : (∑ n ∈ Finset.range K,
        if K < n + 1 then (((n + 1 : ℕ) : ℝ) ^ A)⁻¹ else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      exact ite_eq_right (by omega)
    rw [hhead, zero_add]
    refine tsum_congr fun j ↦ ?_
    rw [ite_eq_left (by omega : K < j + K + 1), show j + K + 1 = K + 1 + j by omega]
  rw [hpnat_eq]
  rcases eq_or_ne K 0 with hK0 | hK0
  · have hM_lt : M < 1 := by
      have h := Nat.lt_floor_add_one M
      simpa [K, hK0] using h
    rw [max_eq_left hM_lt.le, Real.one_rpow, mul_one]
    have hs_tail : Summable (fun j : ℕ ↦ (((K + 1 + j : ℕ) : ℝ) ^ A)⁻¹) :=
      (summable_nat_add_iff K).mpr hnat_sum |>.congr fun j ↦ by
        rw [ite_eq_left (by omega : K < j + K + 1), show j + K + 1 = K + 1 + j by omega]
    have hs_zeta : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
    have hle_zeta : (∑' j : ℕ, (((K + 1 + j : ℕ) : ℝ) ^ A)⁻¹) ≤
        ∑' j : ℕ, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_) hs_tail hs_zeta
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      rw [hK0, zero_add, one_div, show (1 + j : ℕ) = j + 1 by omega]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hj1 hA)
    have hzeta_eq : (∑' j : ℕ, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) = π ^ 2 / 6 := by
      have h0 := hasSum_zeta_two.tsum_eq
      rw [← hasSum_zeta_two.summable.sum_add_tsum_nat_add 1] at h0
      simpa [add_comm] using h0
    have hpi_le : π ^ 2 / 6 ≤ 2 := by
      have hpi4 : π < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (A - 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ A - 1)
    linarith
  · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have h1M : 1 ≤ M := by
      have h := Nat.floor_le hM
      have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    rw [max_eq_right h1M]
    have hs_tail : Summable (fun j : ℕ ↦ (((K + 1 + j : ℕ) : ℝ) ^ A)⁻¹) :=
      (summable_nat_add_iff K).mpr hnat_sum |>.congr fun j ↦ by
        rw [ite_eq_left (by omega : K < j + K + 1), show j + K + 1 = K + 1 + j by omega]
    have hs_sq : Summable (fun j : ℕ ↦
        ((K : ℝ) ^ (A - 2))⁻¹ * ((1 : ℝ) / ((K + 1 + j : ℕ) : ℝ) ^ 2)) :=
      (((summable_nat_add_iff (K + 1)).mpr hasSum_zeta_two.summable).congr
        fun j ↦ by simp [add_comm]).mul_left _
    have hle_sq : (∑' j : ℕ, (((K + 1 + j : ℕ) : ℝ) ^ A)⁻¹) ≤
        ((K : ℝ) ^ (A - 2))⁻¹ * ∑' j : ℕ, (1 : ℝ) / ((K + 1 + j : ℕ) : ℝ) ^ 2 := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun j ↦ ?_) hs_tail hs_sq
      have hKj : (K : ℝ) ≤ ((K + 1 + j : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ K + 1 + j)
      have hpowA : (K : ℝ) ^ (A - 2) * ((K + 1 + j : ℕ) : ℝ) ^ 2 ≤
          ((K + 1 + j : ℕ) : ℝ) ^ A := by
        have h1 : (K : ℝ) ^ (A - 2) * ((K + 1 + j : ℕ) : ℝ) ^ 2 ≤
            ((K + 1 + j : ℕ) : ℝ) ^ (A - 2) * ((K + 1 + j : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hKj _) (by positivity)
        have h2 : ((K + 1 + j : ℕ) : ℝ) ^ (A - 2) * ((K + 1 + j : ℕ) : ℝ) ^ 2 =
            ((K + 1 + j : ℕ) : ℝ) ^ A := by
          rw [← pow_add]
          congr 1
          omega
        exact h1.trans_eq h2
      rw [one_div, ← mul_inv]
      exact inv_anti₀ (by positivity) hpowA
    have hA1 : 1 ≤ A := by omega
    have hA_cast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
      rw [Nat.cast_sub hA1, Nat.cast_one]
    have hK_rpow : ((K : ℝ) ^ (A - 2))⁻¹ * (1 / (K : ℝ)) = (K : ℝ) ^ (1 - (A : ℝ)) := by
      have hexp : (1 - (A : ℝ)) = -((A - 1 : ℕ) : ℝ) := by linarith
      rw [hexp, Real.rpow_neg hK_pos.le, Real.rpow_natCast, one_div, ← mul_inv, ← pow_succ]
      congr 2
      omega
    have hMK : M / 2 ≤ (K : ℝ) := by
      have hlt : M < (K : ℝ) + 1 := Nat.lt_floor_add_one M
      have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    have hpow_MK : (K : ℝ) ^ (1 - (A : ℝ)) ≤ (M / 2) ^ (1 - (A : ℝ)) := by
      have hexp_neg : 1 - (A : ℝ) ≤ 0 := by
        have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hMK hexp_neg
    have hM2_eq : (M / 2) ^ (1 - (A : ℝ)) = (2 : ℝ) ^ (A - 1) * M ^ (1 - (A : ℝ)) := by
      have hM_pos : 0 < M := by linarith
      rw [div_eq_mul_inv, Real.mul_rpow hM_pos.le (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        show -(1 - (A : ℝ)) = ((A - 1 : ℕ) : ℝ) by linarith,
        Real.rpow_natCast, mul_comm]
    calc
      (∑' j : ℕ, (((K + 1 + j : ℕ) : ℝ) ^ A)⁻¹)
        ≤ ((K : ℝ) ^ (A - 2))⁻¹ * ∑' j : ℕ, (1 : ℝ) / ((K + 1 + j : ℕ) : ℝ) ^ 2 := hle_sq
      _ ≤ ((K : ℝ) ^ (A - 2))⁻¹ * (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_add_sq_le hK1) (by positivity)
      _ = (K : ℝ) ^ (1 - (A : ℝ)) := hK_rpow
      _ ≤ (M / 2) ^ (1 - (A : ℝ)) := hpow_MK
      _ = (2 : ℝ) ^ (A - 1) * M ^ (1 - (A : ℝ)) := hM2_eq

/-- **Fourier tail decay bound**: for any smooth compactly supported function `W : ℝ → ℂ` and any
integer exponent `A ≥ 2`, there exists `C > 0` such that for all `r > 0` and `M ≥ 0`,
`∑' m : ℤ, (if M < |m| then ‖𝓕 W (m * r)‖ else 0) ≤ C * r ^ (-A) * (max 1 M) ^ (1 - A)`. -/
theorem exists_norm_tsum_fourier_tail_le {W : ℝ → ℂ} (hW : ContDiff ℝ ∞ W)
    (hsupp : HasCompactSupport W) {A : ℕ} (hA : 2 ≤ A) :
    ∃ C > 0, ∀ (r M : ℝ), 0 < r → 0 ≤ M →
      (∑' m : ℤ, if M < |(m : ℝ)| then ‖𝓕 W ((m : ℝ) * r)‖ else 0) ≤
        C * r ^ (-(A : ℝ)) * (max 1 M) ^ (1 - (A : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Real.exists_one_add_abs_pow_mul_norm_fourier_le hW hsupp A
  refine ⟨(2 : ℝ) ^ A * C₀, by positivity, fun r M hr hM ↦ ?_⟩
  have hpt : ∀ m : ℤ,
      (if M < |(m : ℝ)| then ‖𝓕 W ((m : ℝ) * r)‖ else 0) ≤
        if M < |(m : ℝ)| then C₀ * r ^ (-(A : ℝ)) * (|(m : ℝ)| ^ A)⁻¹ else 0 := by
    intro m
    split_ifs with hm
    · have hm_pos : 0 < |(m : ℝ)| := hM.trans_lt hm
      have hmr_pos : 0 < |(m : ℝ) * r| := by rw [abs_mul, abs_of_pos hr]; exact mul_pos hm_pos hr
      have hle1 : ‖𝓕 W ((m : ℝ) * r)‖ * |(m : ℝ)| ^ A * r ^ A ≤ C₀ := by
        have h1 : |(m : ℝ)| * r ≤ 1 + |(m : ℝ) * r| := by
          rw [abs_mul, abs_of_pos hr]
          linarith
        have hpow : (|(m : ℝ)| * r) ^ A ≤ (1 + |(m : ℝ) * r|) ^ A :=
          pow_le_pow_left₀ (by positivity) h1 A
        have hmul_eq : ‖𝓕 W ((m : ℝ) * r)‖ * |(m : ℝ)| ^ A * r ^ A =
            (|(m : ℝ)| * r) ^ A * ‖𝓕 W ((m : ℝ) * r)‖ := by ring
        rw [hmul_eq]
        exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hC₀ ((m : ℝ) * r))
      have hle2 : ‖𝓕 W ((m : ℝ) * r)‖ ≤ C₀ * (r ^ A)⁻¹ * (|(m : ℝ)| ^ A)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity), le_mul_inv_iff₀ (by positivity)]
        exact hle1
      have hr_pow : (r ^ A)⁻¹ = r ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg hr.le, Real.rpow_natCast]
      rw [hr_pow] at hle2
      exact hle2
    · exact le_rfl
  have hf_sum : Summable (fun m : ℤ ↦ if M < |(m : ℝ)| then ‖𝓕 W ((m : ℝ) * r)‖ else 0) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun m ↦ ?_)
      ((Real.summable_abs_int_rpow one_lt_two).mul_left (C₀ * r ^ (-(A : ℝ))))
    refine (hpt m).trans ?_
    split_ifs with hm
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have hm0 : m ≠ 0 := fun h0 ↦ by simp [h0] at hm; linarith
        exact_mod_cast Int.one_le_abs hm0
      have hinv_le : (|(m : ℝ)| ^ A)⁻¹ ≤ |(m : ℝ)| ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast |(m : ℝ)| A, ← Real.rpow_neg (abs_nonneg _)]
        have hexp : -(A : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast (by omega : -(A : ℤ) ≤ -2)
        exact Real.rpow_le_rpow_of_exponent_le hm1 hexp
      exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    · positivity
  rw [tsum_int_eq_zero_add_tsum_pnat hf_sum]
  have h0 : (if M < |((0 : ℤ) : ℝ)| then ‖𝓕 W (((0 : ℤ) : ℝ) * r)‖ else 0) = 0 := by
    simp [not_lt.mpr hM]
  have hpnat_sum : Summable (fun k : ℕ+ ↦ if M < (k : ℝ) then ((k : ℝ) ^ A)⁻¹ else 0) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
      ((Real.summable_abs_int_rpow one_lt_two).comp_injective
        (fun a b h ↦ PNat.coe_injective (Int.ofNat.inj h)))
    have hnn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_abs : |((Int.ofNat (k : ℕ) : ℤ) : ℝ)| = (k : ℝ) := abs_of_nonneg hnn
    rw [Function.comp_apply, hk_abs]
    split_ifs
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
      rw [← Real.rpow_natCast (k : ℝ) A, ← Real.rpow_neg hnn]
      have hexp : -(A : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast (by omega : -(A : ℤ) ≤ -2)
      exact Real.rpow_le_rpow_of_exponent_le hk1 hexp
    · positivity
  have hpos_le : (∑' n : ℕ+, if M < |((n : ℤ) : ℝ)| then ‖𝓕 W (((n : ℤ) : ℝ) * r)‖ else 0) ≤
      C₀ * r ^ (-(A : ℝ)) * ((2 : ℝ) ^ (A - 1) * (max 1 M) ^ (1 - (A : ℝ))) := by
    have h1 : (∑' n : ℕ+, if M < |((n : ℤ) : ℝ)| then ‖𝓕 W (((n : ℤ) : ℝ) * r)‖ else 0) ≤
        ∑' n : ℕ+, C₀ * r ^ (-(A : ℝ)) * (if M < (n : ℝ) then ((n : ℝ) ^ A)⁻¹ else 0) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        (hf_sum.comp_injective (fun a b h ↦ PNat.coe_injective (Int.ofNat.inj h)))
        (hpnat_sum.mul_left _)
      have hn_abs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
      simpa only [hn_abs, mul_ite, mul_zero] using hpt (n : ℤ)
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (tsum_pnat_inv_pow_le hA hM) (by positivity))
  have hneg_le : (∑' n : ℕ+, if M < |((-n : ℤ) : ℝ)| then ‖𝓕 W (((-n : ℤ) : ℝ) * r)‖ else 0) ≤
      C₀ * r ^ (-(A : ℝ)) * ((2 : ℝ) ^ (A - 1) * (max 1 M) ^ (1 - (A : ℝ))) := by
    have h1 : (∑' n : ℕ+, if M < |((-n : ℤ) : ℝ)| then ‖𝓕 W (((-n : ℤ) : ℝ) * r)‖ else 0) ≤
        ∑' n : ℕ+, C₀ * r ^ (-(A : ℝ)) * (if M < (n : ℝ) then ((n : ℝ) ^ A)⁻¹ else 0) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        (hf_sum.comp_injective (fun a b h ↦ PNat.coe_injective (Int.ofNat.inj (neg_inj.mp h))))
        (hpnat_sum.mul_left _)
      have hn_abs : |((-n : ℤ) : ℝ)| = (n : ℝ) := by simp
      simpa only [hn_abs, mul_ite, mul_zero] using hpt (-n : ℤ)
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (tsum_pnat_inv_pow_le hA hM) (by positivity))
  have h2A : (2 : ℝ) * (2 : ℝ) ^ (A - 1) = (2 : ℝ) ^ A := by
    rw [← pow_succ']
    congr 1
    omega
  calc
    (if M < |((0 : ℤ) : ℝ)| then ‖𝓕 W (((0 : ℤ) : ℝ) * r)‖ else 0) +
        (∑' n : ℕ+, if M < |((n : ℤ) : ℝ)| then ‖𝓕 W (((n : ℤ) : ℝ) * r)‖ else 0) +
        (∑' n : ℕ+, if M < |((-n : ℤ) : ℝ)| then ‖𝓕 W (((-n : ℤ) : ℝ) * r)‖ else 0)
      ≤ 0 + C₀ * r ^ (-(A : ℝ)) * ((2 : ℝ) ^ (A - 1) * (max 1 M) ^ (1 - (A : ℝ))) +
          C₀ * r ^ (-(A : ℝ)) * ((2 : ℝ) ^ (A - 1) * (max 1 M) ^ (1 - (A : ℝ))) := by
          rw [h0]
          exact add_le_add (add_le_add le_rfl hpos_le) hneg_le
    _ = ((2 : ℝ) * (2 : ℝ) ^ (A - 1)) * C₀ * r ^ (-(A : ℝ)) * (max 1 M) ^ (1 - (A : ℝ)) := by
          ring
    _ = (2 : ℝ) ^ A * C₀ * r ^ (-(A : ℝ)) * (max 1 M) ^ (1 - (A : ℝ)) := by rw [h2A]

end DirichletCharacter

end PoissonSummation

/-! ### 2. All-Characters Discrete Large Sieve Inequality and Divisor Power Bound -/

section LargeSieveAndDivisors

namespace DirichletCharacter

private lemma card_filter_Icc_zmod_eq_le {q N : ℕ} [NeZero q] (hN : 1 ≤ N) (m : ℕ) :
    ((Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = (m : ZMod q))).card ≤
      (N - 1) / q + 1 := by
  have hq_pos : 0 < q := NeZero.pos q
  rw [← Finset.card_range ((N - 1) / q + 1)]
  refine Finset.card_le_card_of_injOn (fun n ↦ (n - 1) / q) (fun n hn ↦ ?_)
    (fun n₁ hn₁ n₂ hn₂ hdiv ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right hn.1.2 1)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    dsimp only at hdiv
    have hmod_eq : (n₁ - 1) % q = (n₂ - 1) % q := by
      rw [← ZMod.natCast_eq_natCast_iff']
      have h1 : ((n₁ - 1 : ℕ) : ZMod q) = (n₁ : ZMod q) - 1 := by
        rw [Nat.cast_sub hn₁.1.1, Nat.cast_one]
      have h2 : ((n₂ - 1 : ℕ) : ZMod q) = (n₂ : ZMod q) - 1 := by
        rw [Nat.cast_sub hn₂.1.1, Nat.cast_one]
      rw [h1, h2, hn₁.2, hn₂.2]
    have hsub_eq : n₁ - 1 = n₂ - 1 := by
      rw [← Nat.div_add_mod (n₁ - 1) q, ← Nat.div_add_mod (n₂ - 1) q, hdiv, hmod_eq]
    have hN1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    omega

/-- **All-characters discrete large sieve inequality**: for any modulus `q ≥ 1`, any `N ≥ 1`, and
any sequence `a : ℕ → ℂ`,
`∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2 ≤`
`(N + q) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n q), ‖a n‖ ^ 2`. -/
theorem sum_norm_sum_Icc_sq_le {q : ℕ} [NeZero q] {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2 ≤
      ((N + q : ℕ) : ℝ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n q), ‖a n‖ ^ 2 := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n q)
  have hsum_filter : ∀ χ : DirichletCharacter ℂ q,
      ∑ n ∈ Finset.Icc 1 N, a n * χ n = ∑ n ∈ S, a n * χ n := by
    intro χ
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hcop
    · rfl
    · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [χ.map_nonunit hnu, mul_zero]
  simp_rw [hsum_filter]
  have hnonneg : 0 ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcomplex : ((∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ n‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S,
        if (n : ZMod q) = (m : ZMod q) then a m * starRingEnd ℂ (a n) * (q.totient : ℂ) else 0 := by
    have hsq : ∀ χ : DirichletCharacter ℂ q,
        ((‖∑ n ∈ S, a n * χ n‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ S, ∑ n ∈ S, a m * starRingEnd ℂ (a n) * (χ m * starRingEnd ℂ (χ n)) := by
      intro χ
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul]
      ring
    rw [Complex.ofReal_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← Finset.mul_sum]
    have hn_cop : Nat.Coprime n q := (Finset.mem_filter.mp hn).2
    have hn_unit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn_cop
    have horth : ∑ χ : DirichletCharacter ℂ q, χ m * starRingEnd ℂ (χ n) =
        if (n : ZMod q) = (m : ZMod q) then (q.totient : ℂ) else 0 := by
      have hrew : ∀ χ : DirichletCharacter ℂ q,
          χ m * starRingEnd ℂ (χ n) = χ (n : ZMod q)⁻¹ * χ (m : ZMod q) := by
        intro χ
        have hmul : χ (n : ZMod q) * χ (n : ZMod q)⁻¹ = 1 := by
          rw [← map_mul, ZMod.coe_mul_inv_eq_one n hn_cop, map_one]
        rw [← RCLike.star_def, MulChar.star_apply', MulChar.inv_apply_eq_inv',
          inv_eq_of_mul_eq_one_right hmul, mul_comm]
      simp_rw [hrew]
      exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hn_unit (m : ZMod q)
    rw [horth]
    split_ifs <;> simp
  have htri : ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ n‖ ^ 2 ≤
      ∑ m ∈ S, ∑ n ∈ S,
        if (n : ZMod q) = (m : ZMod q) then
          (q.totient : ℝ) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2)
        else 0 := by
    rw [← Complex.norm_of_nonneg hnonneg, hcomplex]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      have hab : ‖a m‖ * ‖a n‖ ≤ (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 := by
        linarith [sq_nonneg (‖a m‖ - ‖a n‖)]
      calc
        ‖a m‖ * ‖a n‖ * (q.totient : ℝ)
          ≤ ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * (q.totient : ℝ) :=
            mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)
        _ = (q.totient : ℝ) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) := by ring
    · simp
  have hsymm : (∑ m ∈ S, ∑ n ∈ S,
      if (n : ZMod q) = (m : ZMod q) then
        (q.totient : ℝ) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2)
      else 0) =
      ∑ m ∈ S, (q.totient : ℝ) * (S.filter (fun n : ℕ ↦ (n : ZMod q) = (m : ZMod q))).card *
        ‖a m‖ ^ 2 := by
    have hsplit_add : (∑ m ∈ S, ∑ n ∈ S,
        if (n : ZMod q) = (m : ZMod q) then
          (q.totient : ℝ) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2)
        else 0) =
        (∑ m ∈ S, ∑ n ∈ S,
          if (n : ZMod q) = (m : ZMod q) then (q.totient : ℝ) * (‖a m‖ ^ 2 / 2) else 0) +
        (∑ m ∈ S, ∑ n ∈ S,
          if (n : ZMod q) = (m : ZMod q) then (q.totient : ℝ) * (‖a n‖ ^ 2 / 2) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> ring
    have hswap : (∑ m ∈ S, ∑ n ∈ S,
        if (n : ZMod q) = (m : ZMod q) then (q.totient : ℝ) * (‖a n‖ ^ 2 / 2) else 0) =
        ∑ m ∈ S, ∑ n ∈ S,
          if (n : ZMod q) = (m : ZMod q) then (q.totient : ℝ) * (‖a m‖ ^ 2 / 2) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hnm : (n : ZMod q) = (m : ZMod q)
      · rw [ite_eq_left hnm, ite_eq_left hnm.symm]
      · rw [ite_eq_right hnm, ite_eq_right (fun h ↦ hnm h.symm)]
    rw [hsplit_add, hswap, ← two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hconst_le : ∀ m : ℕ,
      (q.totient : ℝ) * (S.filter (fun n : ℕ ↦ (n : ZMod q) = (m : ZMod q))).card ≤
        ((N + q : ℕ) : ℝ) := by
    intro m
    have hcard_sub : (S.filter (fun n : ℕ ↦ (n : ZMod q) = (m : ZMod q))).card ≤
        ((Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = (m : ZMod q))).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hcard_le : (S.filter (fun n : ℕ ↦ (n : ZMod q) = (m : ZMod q))).card ≤
        (N - 1) / q + 1 :=
      hcard_sub.trans (card_filter_Icc_zmod_eq_le hN m)
    have hnat : q.totient * (S.filter (fun n : ℕ ↦ (n : ZMod q) = (m : ZMod q))).card ≤
        N + q := by
      calc
        q.totient * (S.filter (fun n : ℕ ↦ (n : ZMod q) = (m : ZMod q))).card
          ≤ q * ((N - 1) / q + 1) := Nat.mul_le_mul (Nat.totient_le q) hcard_le
        _ = q * ((N - 1) / q) + q := by ring
        _ ≤ (N - 1) + q := Nat.add_le_add_right (Nat.mul_div_le (N - 1) q) q
        _ ≤ N + q := Nat.add_le_add_right (Nat.sub_le N 1) q
    exact_mod_cast hnat
  calc
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ n‖ ^ 2
      ≤ ∑ m ∈ S, (q.totient : ℝ) *
          (S.filter (fun n : ℕ ↦ (n : ZMod q) = (m : ZMod q))).card * ‖a m‖ ^ 2 :=
        htri.trans_eq hsymm
    _ ≤ ∑ m ∈ S, ((N + q : ℕ) : ℝ) * ‖a m‖ ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hconst_le m) (sq_nonneg _)
    _ = ((N + q : ℕ) : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Subset variant of `DirichletCharacter.sum_norm_sum_Icc_sq_le` for any finite set
`s ⊆ Finset.Icc 1 N`. -/
theorem sum_norm_sum_subset_Icc_sq_le {q : ℕ} [NeZero q] {N : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 N) (a : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ s, a n * χ n‖ ^ 2 ≤
      ((N + q : ℕ) : ℝ) *
        ∑ n ∈ s.filter (fun n ↦ Nat.Coprime n q), ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hs_empty : s = ∅ := Finset.subset_empty.mp hs
    simp [hs_empty]
  · let b : ℕ → ℂ := fun n ↦ if n ∈ s then a n else 0
    have hmain := sum_norm_sum_Icc_sq_le (q := q) hN b
    have hlhs : ∀ χ : DirichletCharacter ℂ q,
        ∑ n ∈ Finset.Icc 1 N, b n * χ n = ∑ n ∈ s, a n * χ n := by
      intro χ
      rw [← Finset.sum_subset hs (fun n _ hns ↦ by simp [b, hns])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [b, hn]
    have hrhs : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n q), ‖b n‖ ^ 2 =
        ∑ n ∈ s.filter (fun n ↦ Nat.Coprime n q), ‖a n‖ ^ 2 := by
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_subset hs (fun n _ hns ↦ by simp [b, hns])]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      split_ifs <;> simp [b, hn]
    simp_rw [hlhs] at hmain
    rwa [hrhs] at hmain

end DirichletCharacter

/-- **Sub-polynomial divisor bound**: for every `σ > 0`, there exists `C > 0` such that
`(n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ σ` for all `n ≥ 1`. -/
theorem Nat.exists_card_divisors_le_mul_rpow {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ σ := by
  refine ⟨Nat.divisorRpowBoundConst σ, Nat.divisorRpowBoundConst_pos hσ, fun n hn ↦ ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) σ
  exact (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hσ n).trans
    (mul_le_mul_of_nonneg_right le_rfl hpos.le)

end LargeSieveAndDivisors

/-! ### 3. Siegel's Lower Bound on $L(1, \chi)$ -/

section SiegelLowerBound

namespace DirichletCharacter

/-- **Siegel's lower bound on $L(1, \chi)$ (quadratic form)**: for every `ε > 0`, there exists
`C > 0` such that every primitive quadratic complex Dirichlet character `χ` modulo `q > 1`
satisfies `C * (q : ℝ) ^ (-ε) ≤ (χ.LFunction 1).re`, `C * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖`,
and `(χ.LFunction 1).im = 0`. -/
theorem exists_pos_mul_rpow_le_LFunction_one_of_isQuadratic {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      1 < q → χ.IsPrimitive → χ.IsQuadratic →
      C * (q : ℝ) ^ (-ε) ≤ (χ.LFunction 1).re ∧
        C * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ ∧ (χ.LFunction 1).im = 0 := by
  obtain ⟨C, hC, hSiegel⟩ :=
    TauCeti.Multiquadratic.exists_pos_mul_rpow_le_LFunction_one_fundamentalDiscriminantChar hε
  refine ⟨C, hC, fun {q} _ χ hq hprim hquad ↦ ?_⟩
  set D : ℤ := χ.associatedFundamentalDiscr
  have hD : D.IsFundamentalDiscr := isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
  have habs : D.natAbs = q := natAbs_associatedFundamentalDiscr χ
  have : NeZero D.natAbs := hD.neZero_natAbs
  have hD1 : D ≠ 1 := fun h1 ↦ by
    have hq1 : q = 1 := by rw [← habs, h1]; rfl
    omega
  have hL_eq : χ.LFunction 1 =
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 1 := by
    have haux : ∀ (m : ℕ) [NeZero m] (_ : m = q) (ψ : DirichletCharacter ℂ m),
        (∀ n : ℤ, χ (n : ZMod q) = ψ (n : ZMod m)) →
        χ.LFunction 1 = ψ.LFunction 1 := by
      rintro m _ rfl ψ hψ
      rw [show χ = ψ from MulChar.ext' fun x ↦ by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
        exact hψ n]
    refine haux D.natAbs habs _ fun n ↦ ?_
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]
    exact apply_intCast_eq_kroneckerSym hprim hquad n
  have hre_le : C * (q : ℝ) ^ (-ε) ≤ (χ.LFunction 1).re := by
    rw [hL_eq, ← habs]
    exact hSiegel D hD hD1
  have hLpos := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_LFunction_pos hD hD1 le_rfl
  have him : (χ.LFunction 1).im = 0 := by
    rw [hL_eq]
    exact (Complex.lt_def.mp hLpos).2.symm
  exact ⟨hre_le, hre_le.trans (Complex.re_le_norm _), him⟩

/-- **Siegel's lower bound on $L(1, \chi)$ (real-valued form)**: for every `ε > 0`, there exists
`C > 0` such that every primitive complex Dirichlet character `χ` modulo `q > 1` with real values
(`∀ a : ZMod q, (χ a).im = 0`) satisfies `C * (q : ℝ) ^ (-ε) ≤ (χ.LFunction 1).re`,
`C * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖`, and `(χ.LFunction 1).im = 0`. -/
theorem exists_pos_mul_rpow_le_LFunction_one_of_real {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      1 < q → χ.IsPrimitive → (∀ a : ZMod q, (χ a).im = 0) →
      C * (q : ℝ) ^ (-ε) ≤ (χ.LFunction 1).re ∧
        C * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ ∧ (χ.LFunction 1).im = 0 := by
  obtain ⟨C, hC, h⟩ := exists_pos_mul_rpow_le_LFunction_one_of_isQuadratic hε
  exact ⟨C, hC, fun χ hq hprim him ↦
    h χ hq hprim ((isQuadratic_iff_forall_im_eq_zero χ).mpr him)⟩

end DirichletCharacter

end SiegelLowerBound

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace DirichletCharacter

private noncomputable def witnessBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Positive witness at `q = 3` (`D = -3`) for primitive Poisson summation and Gauss sum norm. -/
theorem witness_poissonSummation_mod_three :
    ∃ (χ : DirichletCharacter ℂ 3) (W : ℝ → ℝ),
      χ.IsPrimitive ∧ ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ W 0 = 1 ∧
      ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt 3 ∧
      (∑' n : ℤ, χ n * (W ((n : ℝ) / 5) : ℂ) =
        ((5 : ℂ) * gaussSum χ ZMod.stdAddChar / (3 : ℂ)) *
          ∑' m : ℤ, starRingEnd ℂ (χ m) *
            𝓕 (fun x : ℝ ↦ (W x : ℂ)) ((m : ℝ) * 5 / 3)) := by
  have hD : (-3 : ℤ).IsFundamentalDiscr :=
    Int.isFundamentalDiscr_iff_squarefree.mpr <|
      Or.inl ⟨by norm_num, Int.squarefree_natAbs.mp (by simpa using Nat.prime_three.squarefree)⟩
  let χ : DirichletCharacter ℂ 3 := TauCeti.kroneckerChar ℂ (-3) hD.modEq_four hD.ne_zero
  have hprim : χ.IsPrimitive := isPrimitive_kroneckerChar_of_neZero_two hD
  refine ⟨χ, witnessBump, hprim, witnessBump.contDiff, witnessBump.hasCompactSupport,
    witnessBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), ?_,
    tsum_mul_ofReal_schwartz_eq_gaussSum_mul_tsum hprim
      witnessBump.contDiff witnessBump.hasCompactSupport (N := 5) (by norm_num)⟩
  simpa using hprim.norm_gaussSum (ZMod.isPrimitive_stdAddChar 3)

/-- Sharpness witness at `q = 4`: the principal character modulo `4` is imprimitive and has
`gaussSum 1 ZMod.stdAddChar = 0`, showing primitivity cannot be dropped in `‖gaussSum‖ = √q`. -/
theorem witness_imprimitive_four_gaussSum_zero :
    let χ : DirichletCharacter ℂ 4 := 1
    ¬ χ.IsPrimitive ∧ gaussSum χ ZMod.stdAddChar = 0 := by
  intro χ
  refine ⟨fun hp ↦ by rw [isPrimitive_def, conductor_one] at hp; omega, ?_⟩
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [gaussSum, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [MulChar.map_nonunit χ (by decide : ¬ IsUnit (0 : ZMod 4)),
    MulChar.map_nonunit χ (by decide : ¬ IsUnit (2 : ZMod 4)),
    map_one, MulChar.one_apply (by decide : IsUnit (3 : ZMod 4)),
    zero_mul, zero_mul, one_mul, one_mul, zero_add, zero_add,
    show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by decide,
    show (3 : ZMod 4) = ((3 : ℤ) : ZMod 4) by decide,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
    show (2 * π * I * (1 : ℤ) / (4 : ℕ) : ℂ) = (π / 2 : ℂ) * I by push_cast; ring,
    show (2 * π * I * (3 : ℤ) / (4 : ℕ) : ℂ) = (π / 2 : ℂ) * I + π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Concrete non-vacuity witness for the discrete large sieve at `q = 3`, `N = 4`:
`0 < ∑ χ, ‖∑ n ∈ Icc 1 4, (n : ℂ) * χ n‖ ^ 2` and bounded by
`7 * ∑ n ∈ (Icc 1 4).filter (Coprime · 3), ‖(n : ℂ)‖ ^ 2`. -/
theorem witness_largeSieve_mod_three :
    0 < (∑ χ : DirichletCharacter ℂ 3,
        ‖∑ n ∈ (Finset.Icc 1 4 : Finset ℕ), (n : ℂ) * χ n‖ ^ 2) ∧
      (∑ χ : DirichletCharacter ℂ 3,
        ‖∑ n ∈ (Finset.Icc 1 4 : Finset ℕ), (n : ℂ) * χ n‖ ^ 2) ≤
        ((4 + 3 : ℕ) : ℝ) *
          ∑ n ∈ (Finset.Icc 1 4).filter (fun n ↦ Nat.Coprime n 3), ‖(n : ℂ)‖ ^ 2 := by
  refine ⟨?_, sum_norm_sum_Icc_sq_le (q := 3) (by omega) (fun n ↦ (n : ℂ))⟩
  have h1 : (1 : DirichletCharacter ℂ 3) ∈ (Finset.univ : Finset (DirichletCharacter ℂ 3)) :=
    Finset.mem_univ _
  have hterm : 0 < ‖∑ n ∈ (Finset.Icc 1 4 : Finset ℕ),
      (n : ℂ) * (1 : DirichletCharacter ℂ 3) n‖ ^ 2 := by
    have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
    have hsum : (∑ n ∈ (Finset.Icc 1 4 : Finset ℕ),
        (n : ℂ) * (1 : DirichletCharacter ℂ 3) n) = 7 := by
      have h1u : IsUnit (1 : ZMod 3) := by decide
      have h2u : IsUnit (2 : ZMod 3) := by decide
      have h3nu : ¬ IsUnit (3 : ZMod 3) := by decide
      have h4u : IsUnit (4 : ZMod 3) := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_one, Nat.cast_ofNat, MulChar.one_apply h1u, MulChar.one_apply h2u,
        MulChar.map_nonunit _ h3nu, MulChar.one_apply h4u, mul_one, mul_zero]
      norm_num
    rw [hsum]
    norm_num
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun χ : DirichletCharacter ℂ 3 ↦
    ‖∑ n ∈ (Finset.Icc 1 4 : Finset ℕ), (n : ℂ) * χ n‖ ^ 2) (fun _ _ ↦ sq_nonneg _) h1)

/-- Sharpness witness for `Nat.exists_card_divisors_le_mul_rpow`: the exponent `σ > 0` cannot
be relaxed to `σ = 0`, since `(2 ^ k).divisors.card = k + 1` grows without bound. -/
theorem witness_not_card_divisors_le_mul_rpow_zero (C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ C * (n : ℝ) ^ (0 : ℝ) < (n.divisors.card : ℝ) := by
  let k : ℕ := ⌈max C 0⌉₊ + 1
  refine ⟨2 ^ k, Nat.one_le_pow k 2 (by decide), ?_⟩
  rw [Real.rpow_zero, mul_one, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map,
    Finset.card_range]
  have hC : C ≤ (⌈max C 0⌉₊ : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
  dsimp only [k]
  push_cast
  linarith

/-- Positive witness for Siegel's lower bound at `q = 3` (`D = -3`): `1 < 3`, `χ.IsPrimitive`,
`χ.IsQuadratic`, `(χ.LFunction 1).im = 0`, `0 < (χ.LFunction 1).re`, and
`0 < ‖χ.LFunction 1‖`. -/
theorem witness_LFunction_one_mod_three :
    ∃ χ : DirichletCharacter ℂ 3,
      χ.IsPrimitive ∧ χ.IsQuadratic ∧ (∀ a : ZMod 3, (χ a).im = 0) ∧
      0 < (χ.LFunction 1).re ∧ 0 < ‖χ.LFunction 1‖ ∧ (χ.LFunction 1).im = 0 := by
  have hD : (-3 : ℤ).IsFundamentalDiscr :=
    Int.isFundamentalDiscr_iff_squarefree.mpr <|
      Or.inl ⟨by norm_num, Int.squarefree_natAbs.mp (by simpa using Nat.prime_three.squarefree)⟩
  let χ : DirichletCharacter ℂ 3 := TauCeti.kroneckerChar ℂ (-3) hD.modEq_four hD.ne_zero
  have hprim : χ.IsPrimitive := isPrimitive_kroneckerChar_of_neZero_two hD
  have hquad : χ.IsQuadratic := TauCeti.kroneckerChar_isQuadratic _ _
  have hχ1 : χ ≠ 1 := fun h1 ↦ by
    have hc := congrArg conductor h1
    rw [(isPrimitive_def χ).mp hprim, conductor_one] at hc
    omega
  have hpos := Complex.lt_def.mp (LFunction_apply_one_pos hquad hχ1)
  exact ⟨χ, hprim, hquad, im_apply_eq_zero_of_isQuadratic hquad, hpos.1,
    hpos.1.trans_le (Complex.re_le_norm _), hpos.2.symm⟩

/-- Sharpness witness for Siegel's lower bound at `q = 1`: the trivial character modulo `1` is
primitive and quadratic, yet `(χ.LFunction 1).re = (γ - log (4 * π)) / 2 < 0`, so `1 < q`
cannot be relaxed to `0 < q`. -/
theorem witness_LFunction_one_mod_one_sharpness :
    let χ : DirichletCharacter ℂ 1 := 1
    χ.IsPrimitive ∧ χ.IsQuadratic ∧ (χ.LFunction 1).im = 0 ∧
      (χ.LFunction 1).re < 0 ∧
      ∀ C > 0, ∀ ε : ℝ, ¬ (C * ((1 : ℕ) : ℝ) ^ (-ε) ≤ (χ.LFunction 1).re) := by
  intro χ
  have hzeta : χ.LFunction 1 =
      (((Real.eulerMascheroniConstant - Real.log (4 * π)) / 2 : ℝ) : ℂ) := by
    rw [LFunction_modOne_eq, riemannZeta_one]
    push_cast
    rw [Complex.ofReal_log (by positivity), Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hre : (χ.LFunction 1).re = (Real.eulerMascheroniConstant - Real.log (4 * π)) / 2 := by
    rw [hzeta, Complex.ofReal_re]
  have him : (χ.LFunction 1).im = 0 := by
    rw [hzeta, Complex.ofReal_im]
  have hneg : (χ.LFunction 1).re < 0 := by
    rw [hre]
    have h1 : Real.eulerMascheroniConstant < 1 :=
      Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
    have h2 : 1 < Real.log (4 * π) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      exact (lt_trans Real.exp_one_lt_d9 (by norm_num)).trans_le
        (mul_le_mul_of_nonneg_left Real.two_le_pi (by norm_num))
    linarith
  refine ⟨isPrimitive_one_level_one, MulChar.isQuadratic_one, him, hneg, fun C hC ε hle ↦ ?_⟩
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
  linarith

end DirichletCharacter

end Witnesses

end
