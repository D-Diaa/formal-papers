module

public import PaperLib.NumberTheory.Analytic.LargeSieve.MontgomeryVaughan
public import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
public import PaperLib.NumberTheory.Sieve.GallagherMeanValue
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Primitive
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

/-!
# Bombieri–Montgomery Character Sieve and Gallagher's Hybrid Large Sieve

Develops the sharp $(N + Q^2)$ Bombieri–Montgomery multiplicative large sieve, its rank-$r$
product-modulus extension on $\mathbb{Z}^r$, Gallagher's continuous and discrete hybrid
character-and-frequency large sieve inequalities (Gallagher 1970, Theorem 2, and Iwaniec–Kowalski
2004, Theorem 7.13), finite-abelian and number-field ray-class hybrid bounds, and quadratic
primitive-character optimality witnesses in both the $Q^2 T$ and $N$ regimes.
-/

@[expose] public section

open Finset MeasureTheory intervalIntegral DirichletCharacter
open TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField

namespace LargeSieve

/-! ### Character-twisted Dirichlet polynomials and vertical frequency shifts -/

/-- Character-twisted Dirichlet polynomial $\sum_{n=1}^N a_n \chi(n) \exp(-i t \log n)$. -/
noncomputable def twistedDirichletPoly (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  dirichletPoly (Icc 1 N) (fun n ↦ a n * χ (n : ZMod q)) t

/-- Definitional equality for `LargeSieve.twistedDirichletPoly`. -/
theorem twistedDirichletPoly_def (N : ℕ) (a : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    twistedDirichletPoly N a χ t = dirichletPoly (Icc 1 N) (fun n ↦ a n * χ (n : ZMod q)) t := rfl

/-- At length $N = 0$, `LargeSieve.twistedDirichletPoly` vanishes. -/
@[scoped simp]
theorem twistedDirichletPoly_zero_len (a : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    twistedDirichletPoly 0 a χ t = 0 := by simp [twistedDirichletPoly_def]

/-- For the zero coefficient sequence, `LargeSieve.twistedDirichletPoly` vanishes. -/
@[scoped simp]
theorem twistedDirichletPoly_zero_coeff (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    twistedDirichletPoly N 0 χ t = 0 := by
  rw [twistedDirichletPoly_def, show (fun n : ℕ ↦ (0 : ℕ → ℂ) n * χ (n : ZMod q)) = 0 from
    funext fun _ ↦ by simp, dirichletPoly_zero_left]

/-- Complex-plane evaluation $\sum_{n=1}^N a_n \chi(n) n^{-s}$ on $1 \le n \le N$. -/
noncomputable def twistedDirichletEval (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 N, a n * χ (n : ZMod q) * (n : ℂ) ^ (-s)

/-- Definitional equality for `LargeSieve.twistedDirichletEval`. -/
theorem twistedDirichletEval_def (N : ℕ) (a : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    twistedDirichletEval N a χ s = ∑ n ∈ Icc 1 N, a n * χ (n : ZMod q) * (n : ℂ) ^ (-s) := rfl

/-- At length $N = 0$, `LargeSieve.twistedDirichletEval` vanishes. -/
@[scoped simp]
theorem twistedDirichletEval_zero_len (a : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    twistedDirichletEval 0 a χ s = 0 := by simp [twistedDirichletEval_def]

/-- For the zero coefficient sequence, `LargeSieve.twistedDirichletEval` vanishes. -/
@[scoped simp]
theorem twistedDirichletEval_zero_coeff (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    twistedDirichletEval N 0 χ s = 0 := by simp [twistedDirichletEval_def]

/-- Along $s = i t$, `LargeSieve.twistedDirichletPoly` equals `LargeSieve.twistedDirichletEval`. -/
theorem twistedDirichletPoly_eq_twistedDirichletEval (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    twistedDirichletPoly N a χ t = twistedDirichletEval N a χ (Complex.I * t) := by
  rw [twistedDirichletPoly_def, dirichletPoly_eq_sum_cpow (fun n hn ↦ (mem_Icc.mp hn).1),
    twistedDirichletEval_def]
  exact sum_congr rfl fun _ _ ↦ by rw [neg_mul]

/-- Continuity of `LargeSieve.twistedDirichletPoly` in $t \in \mathbb{R}$. -/
theorem continuous_twistedDirichletPoly (N : ℕ) (a : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Continuous (twistedDirichletPoly N a χ) :=
  continuous_dirichletPoly (Icc 1 N) (fun n ↦ a n * χ (n : ZMod q))

/-- Vertical derivative of `LargeSieve.twistedDirichletPoly` at $t \in \mathbb{R}$. -/
theorem hasDerivAt_twistedDirichletPoly (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    HasDerivAt (twistedDirichletPoly N a χ)
      (dirichletPolyDeriv (Icc 1 N) (fun n ↦ a n * χ (n : ZMod q)) t) t :=
  hasDerivAt_dirichletPoly (Icc 1 N) (fun n ↦ a n * χ (n : ZMod q)) t

/-- Phase-shifted Dirichlet coefficient $a_n \exp(-i t_0 \log n)$ for $n \ge 1$ ($0$ at $n = 0$). -/
noncomputable def freqShiftCoeff (t₀ : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if 1 ≤ n then a n * Complex.exp (-Complex.I * Real.log n * t₀) else 0

/-- Definitional equality for `LargeSieve.freqShiftCoeff`. -/
theorem freqShiftCoeff_def (t₀ : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    freqShiftCoeff t₀ a n =
      if 1 ≤ n then a n * Complex.exp (-Complex.I * Real.log n * t₀) else 0 := rfl

/-- At $n = 0$, `LargeSieve.freqShiftCoeff` vanishes. -/
@[scoped simp]
theorem freqShiftCoeff_zero_right (t₀ : ℝ) (a : ℕ → ℂ) : freqShiftCoeff t₀ a 0 = 0 := by
  simp [freqShiftCoeff_def]

/-- Norm preservation `‖freqShiftCoeff t₀ a n‖ = ‖a n‖` for $n \ge 1$. -/
theorem norm_freqShiftCoeff (t₀ : ℝ) (a : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖freqShiftCoeff t₀ a n‖ = ‖a n‖ := by
  rw [freqShiftCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h, norm_mul,
    show -Complex.I * (Real.log n : ℂ) * (t₀ : ℂ) = (((-Real.log n * t₀ : ℝ) : ℂ) * Complex.I) by
      push_cast
      ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Vertical translation identity $D(i(t_0 + t), \chi, a) = D(i t, \chi, \mathrm{freqShiftCoeff}\,
t_0\,a)$. -/
theorem twistedDirichletPoly_add_eq (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t₀ t : ℝ) :
    twistedDirichletPoly N a χ (t₀ + t) = twistedDirichletPoly N (freqShiftCoeff t₀ a) χ t := by
  have hS : ∀ n ∈ Icc 1 N, 1 ≤ n := fun n hn ↦ (mem_Icc.mp hn).1
  rw [twistedDirichletPoly_def, twistedDirichletPoly_def, dirichletPoly_apply hS,
    dirichletPoly_apply hS]
  refine sum_congr rfl fun n hn ↦ ?_
  have hexp : Complex.exp (-Complex.I * (Real.log n : ℂ) * ((t₀ + t : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (Real.log n : ℂ) * t₀) *
        Complex.exp (-Complex.I * (Real.log n : ℂ) * t) := by
    rw [← Complex.exp_add, Complex.ofReal_add]
    congr 1
    ring
  rw [freqShiftCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd (hS n hn) h, hexp]
  ring

/-! ### Gauss-sum orthogonality and the sharp $(N + Q^2)$ Bombieri–Montgomery sieve -/

private lemma sum_coprime_Icc_eq_sum_units_bm {q : ℕ} [NeZero q] (hq1 : 1 ≤ q)
    {M : Type*} [AddCommMonoid M] {f : ℝ → M} (hf : Function.Periodic f 1) :
    ∑ a ∈ (Icc 1 q).filter (Nat.Coprime · q), f ((a : ℝ) / q) =
      ∑ u : (ZMod q)ˣ, f (((u : ZMod q).val : ℝ) / q) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq2
  · rw [show (Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide, sum_singleton,
      Fintype.sum_unique, Nat.lt_one_iff.mp (ZMod.val_lt ((default : (ZMod 1)ˣ) : ZMod 1))]
    simpa using hf 0
  · have hlt : ∀ {a}, a ∈ (Icc 1 q).filter (Nat.Coprime · q) → a < q := fun ha ↦
      lt_of_le_of_ne (mem_Icc.mp (mem_filter.mp ha).1).2
        fun h ↦ hq2.ne' <| (Nat.coprime_self q).mp (h ▸ (mem_filter.mp ha).2)
    refine sum_bij (fun a ha ↦ IsUnit.unit ((ZMod.isUnit_iff_coprime a q).mpr
        (mem_filter.mp ha).2)) (fun _ _ ↦ mem_univ _) ?_ ?_ fun a ha ↦ by
      simp [IsUnit.unit_spec, ZMod.val_natCast_of_lt (hlt ha)]
    · intro a₁ ha₁ a₂ ha₂ heq
      have hv : (a₁ : ZMod q) = (a₂ : ZMod q) := by
        simpa [IsUnit.unit_spec] using congrArg (Units.val : (ZMod q)ˣ → ZMod q) heq
      rw [← ZMod.val_natCast_of_lt (hlt ha₁), ← ZMod.val_natCast_of_lt (hlt ha₂), hv]
    · intro u _
      have hu_eq : (((u : ZMod q).val : ℕ) : ZMod q) = (u : ZMod q) := ZMod.natCast_zmod_val _
      have hcop := (ZMod.isUnit_iff_coprime _ q).mp (hu_eq.symm ▸ u.isUnit)
      have hpos : 1 ≤ (u : ZMod q).val := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hcop
        omega
      exact ⟨(u : ZMod q).val, mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, (ZMod.val_lt _).le⟩, hcop⟩,
        Units.ext (by simp)⟩

private lemma gaussSum_shift_eq_units_sum_bm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℤ) :
    gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) =
      ∑ u : (ZMod q)ˣ, χ⁻¹ u * CircleMethod.stdExp ((n : ℝ) * (((u : ZMod q).val : ℝ) / q)) := by
  have hfilt : (∑ x : ZMod q, χ⁻¹ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x) =
      ∑ x ∈ univ.filter (fun x : ZMod q ↦ IsUnit x),
        χ⁻¹ x * ZMod.stdAddChar ((n : ZMod q) * x) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · rw [MulChar.map_nonunit _ hx, zero_mul]
  rw [gaussSum, hfilt]
  symm
  refine sum_bij (fun (u : (ZMod q)ˣ) _ ↦ (u : ZMod q))
    (fun u _ ↦ mem_filter.mpr ⟨mem_univ _, u.isUnit⟩) (fun _ _ _ _ ↦ Units.ext)
    (fun x hx ↦ ⟨(mem_filter.mp hx).2.unit, mem_univ _, IsUnit.unit_spec _⟩) fun u _ ↦ ?_
  rw [show (n : ℝ) * (((u : ZMod q).val : ℝ) / q) =
      ((n * ((u : ZMod q).val : ℤ) : ℤ) : ℝ) / q by
        push_cast
        ring,
    CircleMethod.stdExp_div_eq_stdAddChar]
  push_cast
  rw [ZMod.natCast_zmod_val]

private lemma norm_dirichletChar_unit_bm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod q)ˣ) ?_ Fintype.card_ne_zero
  rw [← map_pow, ← hx.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
    map_one]

private lemma star_inv_dirichletChar_unit_bm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) : star (χ⁻¹ x) = χ x := by
  have hnorm : ‖χ⁻¹ x‖ = 1 := norm_dirichletChar_unit_bm χ⁻¹ hx
  have hne : χ⁻¹ x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  refine mul_right_cancel₀ hne ((?h1 : star (χ⁻¹ x) * χ⁻¹ x = 1).trans ?_)
  · rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  · rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hx]

private lemma orthogonal_norm_sq_sum_bm {ι α : Type*} [Fintype α] [DecidableEq ι]
    (S : Finset ι) (w : ι → ℂ) (K : α → ι → ℂ) {C : ℝ}
    (hK : ∀ a ∈ S, ∀ b ∈ S, ∑ x : α, K x a * star (K x b) = if a = b then (C : ℂ) else 0) :
    ∑ x : α, ‖∑ a ∈ S, K x a * w a‖ ^ 2 = C * ∑ a ∈ S, ‖w a‖ ^ 2 := by
  have hC : (∑ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ)) =
      (C : ℂ) * ∑ a ∈ S, ((‖w a‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S, (w a * star (w b)) * (K x a * star (K x b)) := fun x ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [star_mul]
      ring
    simp_rw [hexp]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [sum_comm]
    trans ∑ b ∈ S, (w a * star (w b)) * (if a = b then (C : ℂ) else 0)
    · exact sum_congr rfl fun b hb ↦ by rw [← mul_sum, hK a ha b hb]
    · rw [sum_eq_single a (fun _ _ hba ↦ by simp [Ne.symm hba]) (fun h ↦ absurd ha h)]
      simp [Complex.mul_conj', mul_comm]
  exact_mod_cast hC

/-- **Parseval identity for Dirichlet characters on unit groups**: for $q \ge 1$ (`[NeZero q]`)
and $w : (\mathbb{Z}/q\mathbb{Z})^\times \to \mathbb{C}$,
$\sum_{\chi \bmod q} \|\sum_u \chi^{-1}(u) w(u)\|^2 = \varphi(q) \sum_u \|w(u)\|^2$. -/
theorem dirichletChar_units_parseval {q : ℕ} [NeZero q] (w : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖w u‖ ^ 2 := by
  refine orthogonal_norm_sq_sum_bm univ w
    (fun (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) ↦ χ⁻¹ u) fun u _ v _ ↦ ?_
  have hterm : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ u * star (χ⁻¹ v) = χ (u : ZMod q)⁻¹ * χ v :=
    fun χ ↦ by
      have hu_ne : χ u ≠ 0 := fun h0 ↦ by
        have hn := norm_dirichletChar_unit_bm χ u.isUnit
        rw [h0, norm_zero] at hn
        norm_num at hn
      have hinv : χ⁻¹ u = χ (u : ZMod q)⁻¹ := mul_right_cancel₀ hu_ne <| by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit, ← map_mul,
          ZMod.inv_mul_of_unit _ u.isUnit, map_one]
      rw [star_inv_dirichletChar_unit_bm χ v.isUnit, hinv]
  simp_rw [hterm]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q)]
  simp [Units.val_inj]

/-- **Primitive Gauss-sum reduction identity**: for primitive $\chi \bmod q$,
$q \|\sum_{n=M+1}^{M+N} c_n \chi(n)\|^2 = \|\sum_{u \in (\mathbb{Z}/q\mathbb{Z})^\times}
\chi^{-1}(u) S_c(M, N, u/q)\|^2$. -/
theorem gaussSum_norm_sq_mul_charSum_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (q : ℝ) * ‖∑ n ∈ Ioc M (M + N), c n * χ n‖ ^ 2 =
      ‖∑ u : (ZMod q)ˣ,
        χ⁻¹ u * CircleMethod.trigPoly c M N (((u : ZMod q).val : ℝ) / q)‖ ^ 2 := by
  have hg_sq : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
    rw [hχ.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar q), Real.sq_sqrt (Nat.cast_nonneg q)]
  have hsum_eq : (∑ n ∈ Ioc M (M + N), c n * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ u : (ZMod q)ˣ, χ⁻¹ u * CircleMethod.trigPoly c M N (((u : ZMod q).val : ℝ) / q) := by
    rw [sum_mul]
    trans ∑ n ∈ Ioc M (M + N), c n * ∑ u : (ZMod q)ˣ,
        χ⁻¹ u * CircleMethod.stdExp ((n : ℝ) * (((u : ZMod q).val : ℝ) / q))
    · refine sum_congr rfl fun n _ ↦ ?_
      have hshift := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod q)
      rw [inv_inv] at hshift
      rw [mul_assoc, ← hshift, gaussSum_shift_eq_units_sum_bm χ n]
    · simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [CircleMethod.trigPoly_def, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
  rw [← hsum_eq, norm_mul, mul_pow, hg_sq, mul_comm]

/-- **Local primitive-character to Farey exponential-sum inequality**: at any modulus $q \ge 1$,
$\frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* |\sum_{n=M+1}^{M+N} c_n \chi(n)|^2 \le
\sum_{\gcd(a, q) = 1} |S_c(M, N, a/q)|^2$. -/
theorem local_primitive_charSum_le_farey {q : ℕ} (hq : 1 ≤ q) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q, ‖∑ n ∈ Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ∑ a ∈ (Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 := by
  classical
  have hnez : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  rw [sum_coprime_Icc_eq_sum_units_bm hq (f := fun α ↦ ‖CircleMethod.trigPoly c M N α‖ ^ 2)
    (fun α ↦ by simp only [CircleMethod.trigPoly_periodic c M N α])]
  let w : (ZMod q)ˣ → ℂ := fun u ↦ CircleMethod.trigPoly c M N (((u : ZMod q).val : ℝ) / q)
  rw [div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)),
    mul_sum, ← dirichletChar_units_parseval w, primitiveFinset_def]
  exact (sum_congr rfl fun χ hχ ↦
    gaussSum_norm_sq_mul_charSum_eq (mem_filter.mp hχ).2 c M N).le.trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)

/-- **Sharp Bombieri–Montgomery multiplicative large sieve (weighted integer-interval form)**:
for $Q \ge 1$, $M \in \mathbb{Z}$, $N \in \mathbb{N}$, and $c : \mathbb{Z} \to \mathbb{C}$,
$\sum_{q=1}^Q \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* |\sum_{n=M+1}^{M+N} c_n \chi(n)|^2
\le (N + Q^2) \sum_{n=M+1}^{M+N} |c_n|^2$. -/
theorem bombieri_montgomery_large_sieve_int {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q, ‖∑ n ∈ Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖c n‖ ^ 2 :=
  (sum_le_sum fun _ hq ↦ local_primitive_charSum_le_farey (mem_Icc.mp hq).1 c M N).trans
    (farey_large_sieve_mv hQ c M N)

/-- **Unweighted Bombieri–Montgomery multiplicative large sieve**: dropping the weight
$q / \varphi(q) \ge 1$ preserves the sharp $(N + Q^2)$ upper bound. -/
theorem bombieri_montgomery_large_sieve_unweighted_int {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ)
    (M : ℤ) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q, ‖∑ n ∈ Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖c n‖ ^ 2 := by
  refine (sum_le_sum fun q hq ↦ ?_).trans (bombieri_montgomery_large_sieve_int hQ c M N)
  have h1_le : (1 : ℝ) ≤ (q : ℝ) / q.totient :=
    (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1))).mpr
      (Nat.cast_le.mpr (Nat.totient_le q))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Sharp Bombieri–Montgomery multiplicative large sieve on $(K, K'] \subseteq \mathbb{N}$**. -/
theorem bombieri_montgomery_large_sieve_Ioc {Q : ℕ} (hQ : 1 ≤ Q) (K K' : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q, ‖∑ n ∈ Ioc K K', a n * χ (n : ZMod q)‖ ^ 2 ≤
      (((K' - K : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc K K', ‖a n‖ ^ 2 := by
  by_cases hK : K < K'
  · let aZ : ℤ → ℂ := fun m ↦ if 0 ≤ m then a m.toNat else 0
    have hbij : ∀ {M₀ : Type} [AddCommMonoid M₀] (f : ℕ → M₀) (g : ℤ → M₀),
        (∀ n ∈ Ioc K K', f n = g (n : ℤ)) →
        ∑ n ∈ Ioc K K', f n = ∑ m ∈ Ioc (K : ℤ) ((K : ℤ) + (K' - K : ℕ)), g m := by
      intro M₀ _ f g hfg
      rw [show (K : ℤ) + (K' - K : ℕ) = (K' : ℤ) by omega]
      refine sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
        (fun n hn ↦ mem_Ioc.mpr ⟨by exact_mod_cast (mem_Ioc.mp hn).1,
          by exact_mod_cast (mem_Ioc.mp hn).2⟩)
        (fun _ _ _ _ h ↦ Int.ofNat.inj h) ?_ hfg
      intro m hm
      rcases mem_Ioc.mp hm with ⟨hm1, hm2⟩
      exact ⟨m.toNat, mem_Ioc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    have haZ_nat : ∀ n : ℕ, aZ (n : ℤ) = a n := fun _ ↦ by simp [aZ]
    have h1 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        (∑ n ∈ Ioc K K', a n * χ (n : ZMod q)) =
          ∑ m ∈ Ioc (K : ℤ) ((K : ℤ) + (K' - K : ℕ)), aZ m * χ (m : ZMod q) := fun q χ ↦
      hbij (fun n ↦ a n * χ (n : ZMod q)) (fun m ↦ aZ m * χ (m : ZMod q)) fun _ _ ↦ by
        rw [haZ_nat, Int.cast_natCast]
    have h2 : (∑ n ∈ Ioc K K', ‖a n‖ ^ 2) =
        ∑ m ∈ Ioc (K : ℤ) ((K : ℤ) + (K' - K : ℕ)), ‖aZ m‖ ^ 2 :=
      hbij (fun n ↦ ‖a n‖ ^ 2) (fun m ↦ ‖aZ m‖ ^ 2) fun _ _ ↦ by rw [haZ_nat]
    simp_rw [h1, h2]
    exact bombieri_montgomery_large_sieve_int hQ aZ (K : ℤ) (K' - K)
  · rw [Ioc_eq_empty hK]
    simp

/-- **Pointwise Bombieri–Montgomery bound for `twistedDirichletPoly`**. -/
theorem bombieri_montgomery_twistedDirichletPoly_le {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (a : ℕ → ℂ) (t : ℝ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q, ‖twistedDirichletPoly N a χ t‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  have hIoc : Ioc 0 N = Icc 1 N := ext fun _ ↦ by
    simp only [mem_Ioc, mem_Icc]
    omega
  have h := bombieri_montgomery_large_sieve_Ioc hQ 0 N (freqShiftCoeff t a)
  rw [hIoc, Nat.sub_zero] at h
  have hlhs : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      (∑ n ∈ Icc 1 N, freqShiftCoeff t a n * χ (n : ZMod q)) = twistedDirichletPoly N a χ t :=
    fun χ ↦ by
      rw [twistedDirichletPoly_def, dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp hn).1)]
      refine sum_congr rfl fun n hn ↦ ?_
      rw [freqShiftCoeff_def, ite_eq_left_iff.mpr fun h0 ↦ absurd (mem_Icc.mp hn).1 h0]
      ring
  have hrhs : (∑ n ∈ Icc 1 N, ‖freqShiftCoeff t a n‖ ^ 2) = ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 :=
    sum_congr rfl fun n hn ↦ by rw [norm_freqShiftCoeff t a (mem_Icc.mp hn).1]
  simpa only [hlhs, hrhs] using h

/-! ### Higher-rank product-modulus Bombieri–Montgomery large sieve on $\mathbb{Z}^r$ -/

/-- Rank-$r$ integer Cartesian box $\prod_{j \in \mathrm{Fin}\,r} (M_j, M_j + N_j]$. -/
def multiIntBox {r : ℕ} (M : Fin r → ℤ) (N : Fin r → ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun j ↦ Ioc (M j) (M j + N j)

/-- Definitional equality for `LargeSieve.multiIntBox`. -/
theorem multiIntBox_def {r : ℕ} (M : Fin r → ℤ) (N : Fin r → ℕ) :
    multiIntBox M N = Fintype.piFinset fun j ↦ Ioc (M j) (M j + N j) := rfl

/-- Rank-$r$ modulus Cartesian box $\prod_{j \in \mathrm{Fin}\,r} [1, Q_j]$. -/
def multiModuliBox {r : ℕ} (Q : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun j ↦ Icc 1 (Q j)

/-- Definitional equality for `LargeSieve.multiModuliBox`. -/
theorem multiModuliBox_def {r : ℕ} (Q : Fin r → ℕ) :
    multiModuliBox Q = Fintype.piFinset fun j ↦ Icc 1 (Q j) := rfl

/-- Finite set of primitive Dirichlet character tuples on `Fin r`. -/
noncomputable def multiPrimCharBox {r : ℕ} (q : Fin r → ℕ) :
    Finset (∀ j : Fin r, DirichletCharacter ℂ (q j)) :=
  Fintype.piFinset fun j ↦ primitiveFinset ℂ (q j)

/-- Definitional equality for `LargeSieve.multiPrimCharBox`. -/
theorem multiPrimCharBox_def {r : ℕ} (q : Fin r → ℕ) :
    multiPrimCharBox q = Fintype.piFinset fun j ↦ primitiveFinset ℂ (q j) := rfl

private lemma sum_piFinset_cons {r : ℕ} {α : Fin (r + 1) → Type*}
    (s : ∀ j, Finset (α j)) {β : Type*} [AddCommMonoid β] (f : (∀ j, α j) → β) :
    ∑ x ∈ Fintype.piFinset s, f x =
      ∑ x₀ ∈ s 0, ∑ xs ∈ Fintype.piFinset (fun i : Fin r ↦ s i.succ),
        f (Fin.cons x₀ xs) := by
  classical
  rw [← sum_product']
  symm
  refine sum_bij (fun (p : α 0 × (∀ i : Fin r, α i.succ)) _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_
    fun _ _ ↦ rfl
  · intro p hp
    rcases mem_product.mp hp with ⟨hp0, hps⟩
    exact Fintype.mem_piFinset.mpr fun j ↦ Fin.cases (by simpa using hp0)
      (fun i ↦ by simpa using Fintype.mem_piFinset.mp hps i) j
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (by simpa using congrFun heq 0)
      (funext fun i ↦ by simpa using congrFun heq i.succ)
  · intro x hx
    exact ⟨(x 0, fun i ↦ x i.succ), mem_product.mpr ⟨Fintype.mem_piFinset.mp hx 0,
      Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hx i.succ⟩, Fin.cons_self_tail x⟩

/-- **Higher-rank Bombieri–Montgomery multiplicative large sieve**: for any rank $r \in \mathbb{N}$,
moduli bounds $Q_j \ge 1$, box $\prod_{j=1}^r (M_j, M_j + N_j] \subseteq \mathbb{Z}^r$, and tensor
$c : (\mathrm{Fin}\,r \to \mathbb{Z}) \to \mathbb{C}$, the weighted primitive product-character
variance is bounded by $\bigl(\prod_{j=1}^r (N_j + Q_j^2)\bigr) \sum_{n} \|c(n)\|^2$. -/
theorem higherRank_bombieri_montgomery_large_sieve {r : ℕ} {Q : Fin r → ℕ}
    (hQ : ∀ j, 1 ≤ Q j) (M : Fin r → ℤ) (N : Fin r → ℕ) (c : (Fin r → ℤ) → ℂ) :
    ∑ q ∈ multiModuliBox Q, (∏ j : Fin r, ((q j : ℝ) / (q j).totient)) *
      ∑ χ ∈ multiPrimCharBox q,
        ‖∑ n ∈ multiIntBox M N, c n * ∏ j : Fin r, χ j (n j)‖ ^ 2 ≤
      (∏ j : Fin r, ((N j : ℝ) + (Q j : ℝ) ^ 2)) * ∑ n ∈ multiIntBox M N, ‖c n‖ ^ 2 := by
  induction r with
  | zero =>
    have hbox_M : multiIntBox M N = {Fin.elim0} := ext fun _ ↦
      ⟨fun _ ↦ mem_singleton.mpr (Subsingleton.elim _ _),
        fun _ ↦ Fintype.mem_piFinset.mpr fun j ↦ Fin.elim0 j⟩
    have hbox_Q : multiModuliBox Q = {Fin.elim0} := ext fun _ ↦
      ⟨fun _ ↦ mem_singleton.mpr (Subsingleton.elim _ _),
        fun _ ↦ Fintype.mem_piFinset.mpr fun j ↦ Fin.elim0 j⟩
    have hbox_X : ∀ q : Fin 0 → ℕ, multiPrimCharBox q = {fun j ↦ Fin.elim0 j} := fun _ ↦
      ext fun _ ↦ ⟨fun _ ↦ mem_singleton.mpr (funext fun j ↦ Fin.elim0 j),
        fun _ ↦ Fintype.mem_piFinset.mpr fun j ↦ Fin.elim0 j⟩
    rw [hbox_Q, hbox_M, sum_singleton, hbox_X]
    simp
  | succ r ih =>
    let Ms : Fin r → ℤ := fun i ↦ M i.succ
    let Ns : Fin r → ℕ := fun i ↦ N i.succ
    let Qs : Fin r → ℕ := fun i ↦ Q i.succ
    let F : ∀ {qs : Fin r → ℕ}, (∀ i : Fin r, DirichletCharacter ℂ (qs i)) → ℤ → ℂ :=
      fun χs n₀ ↦ ∑ ns ∈ multiIntBox Ms Ns, c (Fin.cons n₀ ns) * ∏ i : Fin r, χs i (ns i)
    rw [multiModuliBox_def, sum_piFinset_cons, ← multiModuliBox_def Qs, sum_comm]
    have hdecomp : ∀ qs ∈ multiModuliBox Qs,
        (∑ q₀ ∈ Icc 1 (Q 0),
          (∏ j : Fin (r + 1), (((@Fin.cons r (fun _ ↦ ℕ) q₀ qs j : ℕ) : ℝ) /
              Nat.totient (@Fin.cons r (fun _ ↦ ℕ) q₀ qs j))) *
            ∑ χ ∈ multiPrimCharBox (@Fin.cons r (fun _ ↦ ℕ) q₀ qs),
              ‖∑ n ∈ multiIntBox M N, c n * ∏ j : Fin (r + 1), χ j (n j)‖ ^ 2) =
        (∏ i : Fin r, ((qs i : ℝ) / (qs i).totient)) *
          ∑ χs ∈ multiPrimCharBox qs, ∑ q₀ ∈ Icc 1 (Q 0), ((q₀ : ℝ) / q₀.totient) *
            ∑ χ₀ ∈ primitiveFinset ℂ q₀,
              ‖∑ n₀ ∈ Ioc (M 0) (M 0 + N 0), F χs n₀ * χ₀ n₀‖ ^ 2 := by
      intro qs _
      trans ∑ q₀ ∈ Icc 1 (Q 0), ((q₀ : ℝ) / q₀.totient) *
          ∑ χ₀ ∈ primitiveFinset ℂ q₀, (∏ i : Fin r, ((qs i : ℝ) / (qs i).totient)) *
            ∑ χs ∈ multiPrimCharBox qs, ‖∑ n₀ ∈ Ioc (M 0) (M 0 + N 0), F χs n₀ * χ₀ n₀‖ ^ 2
      · refine sum_congr rfl fun q₀ _ ↦ ?_
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [multiPrimCharBox_def (@Fin.cons r (fun _ ↦ ℕ) q₀ qs), sum_piFinset_cons (β := ℝ)
          (fun j ↦ primitiveFinset ℂ (@Fin.cons r (fun _ ↦ ℕ) q₀ qs j))
          (fun χ ↦ ‖∑ n ∈ multiIntBox M N, c n * ∏ j : Fin (r + 1), χ j (n j)‖ ^ 2),
          mul_assoc, mul_sum]
        congr 1
        refine sum_congr rfl fun χ₀ _ ↦ ?_
        congr 1
        change (∑ χs ∈ multiPrimCharBox qs, _) = _
        refine sum_congr rfl fun χs _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
        rw [multiIntBox_def M N, sum_piFinset_cons (β := ℂ)]
        change (∑ n₀ ∈ Ioc (M 0) (M 0 + N 0), _) = _
        refine sum_congr rfl fun n₀ _ ↦ ?_
        rw [sum_mul]
        change (∑ ns ∈ multiIntBox Ms Ns, _) = _
        refine sum_congr rfl fun ns _ ↦ ?_
        rw [Fin.prod_univ_succ]
        change c (Fin.cons n₀ ns) * (χ₀ (n₀ : ZMod q₀) * ∏ i, χs i (ns i : ZMod (qs i))) =
          (c (Fin.cons n₀ ns) * ∏ i, χs i (ns i : ZMod (qs i))) * χ₀ (n₀ : ZMod q₀)
        ring
      · simp_rw [← mul_sum]
        have hpull : ∀ q₀ : ℕ,
            ((q₀ : ℝ) / q₀.totient) * ((∏ i : Fin r, ((qs i : ℝ) / (qs i).totient)) *
              ∑ χ₀ ∈ primitiveFinset ℂ q₀, ∑ χs ∈ multiPrimCharBox qs,
                ‖∑ n₀ ∈ Ioc (M 0) (M 0 + N 0), F χs n₀ * χ₀ n₀‖ ^ 2) =
            (∏ i : Fin r, ((qs i : ℝ) / (qs i).totient)) * (((q₀ : ℝ) / q₀.totient) *
              ∑ χ₀ ∈ primitiveFinset ℂ q₀, ∑ χs ∈ multiPrimCharBox qs,
                ‖∑ n₀ ∈ Ioc (M 0) (M 0 + N 0), F χs n₀ * χ₀ n₀‖ ^ 2) := fun _ ↦ mul_left_comm _ _ _
        simp_rw [hpull]
        rw [← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_comm
    rw [sum_congr rfl hdecomp]
    calc _ ≤ ∑ qs ∈ multiModuliBox Qs, (∏ i : Fin r, ((qs i : ℝ) / (qs i).totient)) *
            ∑ χs ∈ multiPrimCharBox qs, ((N 0 : ℝ) + (Q 0 : ℝ) ^ 2) *
              ∑ n₀ ∈ Ioc (M 0) (M 0 + N 0), ‖F χs n₀‖ ^ 2 :=
          sum_le_sum fun qs _ ↦ mul_le_mul_of_nonneg_left
            (sum_le_sum fun χs _ ↦ bombieri_montgomery_large_sieve_int (hQ 0) (F χs) (M 0) (N 0))
            (prod_nonneg fun _ _ ↦ by positivity)
      _ = ((N 0 : ℝ) + (Q 0 : ℝ) ^ 2) * ∑ n₀ ∈ Ioc (M 0) (M 0 + N 0),
            ∑ qs ∈ multiModuliBox Qs, (∏ i : Fin r, ((qs i : ℝ) / (qs i).totient)) *
              ∑ χs ∈ multiPrimCharBox qs, ‖F χs n₀‖ ^ 2 := by
          simp_rw [← mul_sum, mul_left_comm _ ((N 0 : ℝ) + (Q 0 : ℝ) ^ 2)]
          rw [← mul_sum]
          congr 1
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ sum_comm
      _ ≤ ((N 0 : ℝ) + (Q 0 : ℝ) ^ 2) * ((∏ i : Fin r, ((Ns i : ℝ) + (Qs i : ℝ) ^ 2)) *
            ∑ n₀ ∈ Ioc (M 0) (M 0 + N 0), ∑ ns ∈ multiIntBox Ms Ns, ‖c (Fin.cons n₀ ns)‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_sum]
          exact sum_le_sum fun n₀ _ ↦ ih (fun i ↦ hQ i.succ) Ms Ns (fun ns ↦ c (Fin.cons n₀ ns))
      _ = _ := by
          rw [← mul_assoc,
            ← Fin.prod_univ_succ (f := fun j : Fin (r + 1) ↦ (N j : ℝ) + (Q j : ℝ) ^ 2),
            multiIntBox_def M N, sum_piFinset_cons]
          rfl

/-! ### Gallagher's continuous and discrete hybrid character-and-frequency large sieve -/

private lemma exp_inv_sub_one_le_two_div {T : ℝ} (hT : 2 ≤ T) :
    Real.exp (1 / T) - 1 ≤ 2 / T := by
  let x : ℝ := 1 / T
  have hx_pos : 0 < x := div_pos one_pos (by linarith)
  have hx_half : x ≤ 1 / 2 := (div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hmul1 : (1 - x) * Real.exp x ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x))
      (Real.exp_pos x).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  have hexp_le : Real.exp x ≤ 1 + 2 * x :=
    le_of_mul_le_mul_left (hmul1.trans (by nlinarith : (1 : ℝ) ≤ (1 - x) * (1 + 2 * x))) h1mx_pos
  linarith [show 2 * x = 2 / T by ring]

private lemma filter_Icc_window_eq_Ioc {N : ℕ} {x δ : ℝ} (hx : 0 < x) :
    (Icc 1 N).filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ) =
      Ioc ⌊x⌋₊ (min N ⌊x * Real.exp δ⌋₊) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_Ioc, le_min_iff, Nat.floor_lt hx.le,
    Nat.le_floor_iff (by positivity : 0 ≤ x * Real.exp δ)]
  exact ⟨fun ⟨⟨_, hnN⟩, hlt, hle⟩ ↦ ⟨hlt, hnN, hle⟩, fun ⟨hlt, hnN, hle⟩ ↦
    ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp (hx.trans hlt).ne'), hnN⟩, hlt, hle⟩⟩

private lemma sub_window_endpoints_le {N : ℕ} {x δ : ℝ} (hxN : x ≤ N) (hδ : 0 ≤ δ) :
    ((min N ⌊x * Real.exp δ⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * (Real.exp δ - 1) + 1 := by
  have hexp_ge1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  by_cases hle : min N ⌊x * Real.exp δ⌋₊ ≤ ⌊x⌋₊
  · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · rw [Nat.cast_sub (not_le.mp hle).le]
    have hhi : ((min N ⌊x * Real.exp δ⌋₊ : ℕ) : ℝ) ≤ x * Real.exp δ := by
      refine (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le ?_)
      by_cases hx0 : 0 ≤ x
      · positivity
      · have hfl0 : ⌊x * Real.exp δ⌋₊ = 0 := Nat.floor_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hx0)) (Real.exp_pos δ).le)
        omega
    nlinarith [(Nat.sub_one_lt_floor x).le]

private lemma integrableOn_window_single_div {n : ℕ} (hn : 1 ≤ n) (δ c : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ (Set.Ico ((n : ℝ) * Real.exp (-δ)) (n : ℝ)).indicator (fun x ↦ c / x) x)
      (Set.Ioi (0 : ℝ)) volume := by
  have ha_pos : 0 < (n : ℝ) * Real.exp (-δ) := mul_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _)
  have hcont_on : ContinuousOn (fun x : ℝ ↦ c / x) (Set.Icc ((n : ℝ) * Real.exp (-δ)) n) :=
    continuousOn_const.div continuousOn_id fun _ hx ↦ (ha_pos.trans_le (Set.mem_Icc.mp hx).1).ne'
  exact (hcont_on.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator
    measurableSet_Ico |>.integrableOn

private lemma setIntegral_Ioi_window_single_div {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (c : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ),
      (Set.Ico ((n : ℝ) * Real.exp (-δ)) (n : ℝ)).indicator (fun x ↦ c / x) x) = δ * c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℝ := (n : ℝ) * Real.exp (-δ)
  have ha_pos : 0 < a := mul_pos hn_pos (Real.exp_pos _)
  have ha_le : a ≤ n := mul_le_of_le_one_right hn_pos.le (Real.exp_le_one_iff.mpr (by linarith))
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr (fun _ hx ↦ ha_pos.trans_le (Set.mem_Ico.mp hx).1),
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha_le]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha_pos hn_pos,
    show (n : ℝ) / a = Real.exp δ by
      dsimp [a]
      rw [Real.exp_neg]
      field_simp [hn_pos.ne', (Real.exp_pos δ).ne'],
    Real.log_exp]
  ring

/-- **Gallagher's continuous hybrid character-and-frequency large sieve (weighted form)**:
for all $Q \ge 1$, $N \in \mathbb{N}$, $T \ge 0$, and $a : \mathbb{N} \to \mathbb{C}$,
$\sum_{q=1}^Q \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* \int_{-T}^T \|D(it, \chi, a)\|^2\,dt
\le 2\pi^2 (Q^2 T + N) \sum_{n=1}^N \|a_n\|^2$. -/
theorem gallagher_hybrid_large_sieve_weighted {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a : ℕ → ℂ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q, (∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) ≤
      2 * Real.pi ^ 2 * ((Q : ℝ) ^ 2 * T + N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp
  rcases le_or_gt T 2 with hT_small | hT_large
  · have h_comm : ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ primitiveFinset ℂ q, (∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) =
        ∫ t in (-T)..T, ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ primitiveFinset ℂ q, ‖twistedDirichletPoly N a χ t‖ ^ 2 := by
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun _ _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        exact fun χ _ ↦ ((continuous_twistedDirichletPoly N a χ).norm.pow 2).intervalIntegrable
          (-T) T
      · exact fun _ _ ↦ (continuous_const.mul (continuous_finsetSum _ fun χ _ ↦
          (continuous_twistedDirichletPoly N a χ).norm.pow 2)).intervalIntegrable (-T) T
    rw [h_comm]
    let B₀ : ℝ := ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
      ((continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_finsetSum _ fun χ _ ↦
        (continuous_twistedDirichletPoly N a χ).norm.pow 2)).intervalIntegrable (-T) T)
      (intervalIntegrable_const (μ := volume) (c := B₀))
      fun t _ ↦ bombieri_montgomery_twistedDirichletPoly_le hQ N a t
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at hmono
    refine hmono.trans ?_
    dsimp [B₀]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1 : 2 * T * ((N : ℝ) + (Q : ℝ) ^ 2) ≤ 4 * ((Q : ℝ) ^ 2 * T + N) := by
      nlinarith [sq_nonneg (Q : ℝ), Nat.cast_nonneg (α := ℝ) N]
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) (by positivity))
  · have hT_pos : 0 < T := by linarith
    have h1T_pos : 0 < 1 / T := by positivity
    have hS : ∀ n ∈ Icc 1 N, 1 ≤ n := fun n hn ↦ (mem_Icc.mp hn).1
    let winSet : ℝ → Finset ℕ := fun x ↦
      (Icc 1 N).filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T))
    have h_mvt : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        (∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) ≤ Real.pi ^ 2 * T ^ 2 *
          ∫ x in Set.Ioi (0 : ℝ), ‖∑ n ∈ winSet x, a n * χ (n : ZMod q)‖ ^ 2 / x :=
      fun q χ ↦ integral_dirichletPoly_norm_sq_le hS (fun n ↦ a n * χ (n : ZMod q)) hT_pos
    have h_int_char : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        IntegrableOn (fun x : ℝ ↦ ‖∑ n ∈ winSet x, a n * χ (n : ZMod q)‖ ^ 2 / x)
          (Set.Ioi (0 : ℝ)) volume := fun q χ ↦ by
      simpa [winSet] using integrableOn_norm_sum_cpow_window_sq_div (Icc 1 N)
        (ω := fun m : ℕ ↦ (m : ℝ)) (fun n hn ↦ Nat.cast_pos.mpr (hS n hn))
        (fun n ↦ a n * χ (n : ZMod q)) T
    let g_lhs : ℝ → ℝ := fun x ↦ ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q, ‖∑ n ∈ winSet x, a n * χ (n : ZMod q)‖ ^ 2 / x
    have hg_lhs_eq : (∫ x in Set.Ioi (0 : ℝ), g_lhs x) =
        ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) * ∑ χ ∈ primitiveFinset ℂ q,
          ∫ x in Set.Ioi (0 : ℝ), ‖∑ n ∈ winSet x, a n * χ (n : ZMod q)‖ ^ 2 / x := by
      dsimp [g_lhs]
      rw [MeasureTheory.integral_finsetSum _ fun q _ ↦
        (integrable_finsetSum _ fun χ _ ↦ h_int_char q χ).const_mul _]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ fun χ _ ↦ h_int_char q χ]
    have hstep1 : ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ primitiveFinset ℂ q, (∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) ≤
        Real.pi ^ 2 * T ^ 2 * ∫ x in Set.Ioi (0 : ℝ), g_lhs x := by
      rw [hg_lhs_eq, mul_sum]
      refine sum_le_sum fun q _ ↦ ?_
      rw [← mul_assoc, mul_comm (Real.pi ^ 2 * T ^ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg q.totient))
      rw [mul_sum]
      exact sum_le_sum fun χ _ ↦ h_mvt q χ
    let C_T : ℝ := 2 * (N : ℝ) / T + 2 * (Q : ℝ) ^ 2
    let g_rhs : ℝ → ℝ := fun x ↦ C_T * ∑ n ∈ Icc 1 N,
      (Set.Ico ((n : ℝ) * Real.exp (-(1 / T))) (n : ℝ)).indicator (fun x ↦ ‖a n‖ ^ 2 / x) x
    have hg_rhs_int : IntegrableOn g_rhs (Set.Ioi (0 : ℝ)) volume :=
      (integrable_finsetSum (Icc 1 N) fun n hn ↦
        integrableOn_window_single_div (hS n hn) (1 / T) (‖a n‖ ^ 2)).const_mul C_T
    have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), g_lhs x ≤ g_rhs x := by
      intro x hx
      have hx_pos : 0 < x := hx
      dsimp [g_lhs, g_rhs]
      have hdiv_pull : ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
            ∑ χ ∈ primitiveFinset ℂ q, ‖∑ n ∈ winSet x, a n * χ (n : ZMod q)‖ ^ 2 / x =
          (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
            ∑ χ ∈ primitiveFinset ℂ q, ‖∑ n ∈ winSet x, a n * χ (n : ZMod q)‖ ^ 2) / x := by
        rw [sum_div]
        exact sum_congr rfl fun _ _ ↦ by rw [mul_div_assoc, sum_div]
      have hsum_ind : C_T * ∑ n ∈ Icc 1 N,
            (Set.Ico ((n : ℝ) * Real.exp (-(1 / T))) (n : ℝ)).indicator
              (fun y ↦ ‖a n‖ ^ 2 / y) x = (C_T * ∑ n ∈ winSet x, ‖a n‖ ^ 2) / x := by
        rw [mul_div_assoc, sum_div]
        congr 1
        dsimp [winSet]
        rw [sum_filter]
        refine sum_congr rfl fun n _ ↦ ?_
        have hmem_iff : x ∈ Set.Ico ((n : ℝ) * Real.exp (-(1 / T))) (n : ℝ) ↔
            x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T) := by
          simp only [Set.mem_Ico]
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos (1 / T))]
          exact and_comm
        by_cases hm : x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T)
        · rw [Set.indicator_of_mem (hmem_iff.mpr hm), ite_eq_left_iff.mpr fun h ↦ absurd hm h]
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp hm), ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      rw [hdiv_pull, hsum_ind]
      refine div_le_div_of_nonneg_right ?_ hx_pos.le
      by_cases hxN : (N : ℝ) ≤ x
      · have hemp : winSet x = ∅ := filter_eq_empty_iff.mpr fun m hm hmx ↦ by
          linarith [show (m : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hm).2, hmx.1]
        rw [hemp]
        simp
      · dsimp [winSet]
        rw [filter_Icc_window_eq_Ioc hx_pos]
        refine (bombieri_montgomery_large_sieve_Ioc hQ ⌊x⌋₊
          (min N ⌊x * Real.exp (1 / T)⌋₊) a).trans
          (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hw_le := sub_window_endpoints_le (le_of_lt (not_le.mp hxN)) h1T_pos.le
        have h1_le_Q2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
          nlinarith [show (1 : ℝ) ≤ Q by exact_mod_cast hQ]
        have hNw : (N : ℝ) * (Real.exp (1 / T) - 1) ≤ 2 * (N : ℝ) / T :=
          (mul_le_mul_of_nonneg_left (exp_inv_sub_one_le_two_div hT_large.le)
            (Nat.cast_nonneg N)).trans_eq (by ring)
        dsimp [C_T]
        linarith
    have hg_lhs_int : IntegrableOn g_lhs (Set.Ioi (0 : ℝ)) volume :=
      integrable_finsetSum _ fun q _ ↦
        (integrable_finsetSum _ fun χ _ ↦ h_int_char q χ).const_mul _
    have hint_le := MeasureTheory.setIntegral_mono_on hg_lhs_int hg_rhs_int measurableSet_Ioi hpt
    have hg_rhs_eval : (∫ x in Set.Ioi (0 : ℝ), g_rhs x) =
        C_T * ((1 / T) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2) := by
      dsimp [g_rhs]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum (Icc 1 N)
        fun n hn ↦ integrableOn_window_single_div (hS n hn) (1 / T) (‖a n‖ ^ 2)]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun n hn ↦ setIntegral_Ioi_window_single_div (hS n hn) h1T_pos _
    refine (hstep1.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))).trans_eq ?_
    rw [hg_rhs_eval]
    dsimp [C_T]
    field_simp [hT_pos.ne']
    ring

/-- **Gallagher's continuous hybrid character-and-frequency large sieve (unweighted form)**. -/
theorem gallagher_hybrid_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a : ℕ → ℂ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
        (∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) ≤
      2 * Real.pi ^ 2 * ((Q : ℝ) ^ 2 * T + N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  refine (sum_le_sum fun q hq ↦ ?_).trans (gallagher_hybrid_large_sieve_weighted hQ N a hT)
  have h1_le : (1 : ℝ) ≤ (q : ℝ) / q.totient :=
    (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1))).mpr
      (Nat.cast_le.mpr (Nat.totient_le q))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le
    (sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)

/-- **Single-polynomial specialization of Gallagher's hybrid large sieve** ($Q = 1$). -/
theorem integral_dirichletPoly_Icc_le (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (-T)..T, ‖dirichletPoly (Icc 1 N) a t‖ ^ 2) ≤
      2 * Real.pi ^ 2 * (T + N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  have h1 := gallagher_hybrid_large_sieve le_rfl N a hT
  have hpoly : ∀ t : ℝ, twistedDirichletPoly N a (1 : DirichletCharacter ℂ 1) t =
      dirichletPoly (Icc 1 N) a t := fun t ↦ by
    rw [twistedDirichletPoly_def]
    congr 1
    ext n
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one, mul_one]
  have hdrop : (∫ t in (-T)..T, ‖dirichletPoly (Icc 1 N) a t‖ ^ 2) ≤
      ∑ q ∈ Icc 1 1, ∑ χ ∈ primitiveFinset ℂ q,
        (∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) := by
    simp_rw [← hpoly]
    refine (single_le_sum (f := fun χ : DirichletCharacter ℂ 1 ↦
        ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2)
      (fun _ _ ↦ intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      (mem_primitiveFinset_iff.mpr isPrimitive_one_level_one)).trans
      (single_le_sum (f := fun q : ℕ ↦ ∑ χ ∈ primitiveFinset ℂ q,
          ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
        (mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
  exact hdrop.trans (by simpa using h1)

/-- **Shifted-center Gallagher hybrid large sieve** on $[T_0 - T, T_0 + T]$. -/
theorem gallagher_hybrid_large_sieve_shifted {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a : ℕ → ℂ)
    (T₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q, (∫ t in (T₀ - T)..(T₀ + T), ‖twistedDirichletPoly N a χ t‖ ^ 2) ≤
      2 * Real.pi ^ 2 * ((Q : ℝ) ^ 2 * T + N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  have hshift : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      (∫ t in (T₀ - T)..(T₀ + T), ‖twistedDirichletPoly N a χ t‖ ^ 2) =
        ∫ u in (-T)..T, ‖twistedDirichletPoly N (freqShiftCoeff T₀ a) χ u‖ ^ 2 := fun χ ↦ by
    rw [show T₀ - T = -T + T₀ by ring, show T₀ + T = T + T₀ by ring,
      ← intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [add_comm u T₀, twistedDirichletPoly_add_eq]
  simp_rw [hshift]
  have h := gallagher_hybrid_large_sieve_weighted hQ N (freqShiftCoeff T₀ a) hT
  have hnorm : (∑ n ∈ Icc 1 N, ‖freqShiftCoeff T₀ a n‖ ^ 2) = ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 :=
    sum_congr rfl fun n hn ↦ by rw [norm_freqShiftCoeff T₀ a (mem_Icc.mp hn).1]
  rwa [hnorm] at h

/-- **General vertical-interval Gallagher hybrid large sieve** on $[A, B]$ ($A \le B$). -/
theorem gallagher_hybrid_large_sieve_Icc {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a : ℕ → ℂ)
    {A B : ℝ} (hAB : A ≤ B) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q, (∫ t in A..B, ‖twistedDirichletPoly N a χ t‖ ^ 2) ≤
      Real.pi ^ 2 * ((Q : ℝ) ^ 2 * (B - A) + 2 * N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  let T₀ : ℝ := (A + B) / 2
  let T : ℝ := (B - A) / 2
  rw [show A = T₀ - T by ring, show B = T₀ + T by ring]
  exact (gallagher_hybrid_large_sieve_shifted hQ N a T₀
    (div_nonneg (sub_nonneg.mpr hAB) zero_le_two)).trans_eq (by ring)

/-- **Discrete well-spaced Gallagher hybrid large sieve** on $(\tau_i)_{i \in s} \subseteq [-T, T]$
saving the full factor of $T$ on $N \ge 1$. -/
theorem gallagher_discrete_hybrid_large_sieve {ι : Type*} (s : Finset ι) (τ : ι → ℝ)
    {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) {δ T lam : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T) (hlam : 0 < lam)
    (hsub : ∀ i ∈ s, -T ≤ τ i - δ / 2 ∧ τ i + δ / 2 ≤ T)
    (hsep : (s : Set ι).Pairwise fun i j ↦ δ ≤ |τ i - τ j|) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q, ∑ i ∈ s, ‖twistedDirichletPoly N a χ (τ i)‖ ^ 2 ≤
      2 * Real.pi ^ 2 * ((Q : ℝ) ^ 2 * T + N) *
        ((1 / δ + lam / 2) + (Real.log N) ^ 2 / (2 * lam)) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsob : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      (∑ i ∈ s, ‖twistedDirichletPoly N a χ (τ i)‖ ^ 2) ≤
        (1 / δ + lam / 2) * (∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) +
          (1 / (2 * lam)) *
            (∫ t in (-T)..T, ‖twistedDirichletPoly N (gallagherWindowCoeff 0 a) χ t‖ ^ 2) :=
    fun {q} χ ↦ by
      simpa only [twistedDirichletPoly_def, char_gallagherWindowCoeff_eq] using
        sum_dirichletPoly_norm_sq_sobolev_le s τ hδ (by linarith : -T ≤ T) hlam hsub hsep
          (Icc 1 N) (fun n ↦ a n * χ (n : ZMod q)) 0
  have hstep1 : ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ primitiveFinset ℂ q, ∑ i ∈ s, ‖twistedDirichletPoly N a χ (τ i)‖ ^ 2 ≤
      (1 / δ + lam / 2) * (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ primitiveFinset ℂ q, (∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2)) +
      (1 / (2 * lam)) * (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ primitiveFinset ℂ q,
            (∫ t in (-T)..T, ‖twistedDirichletPoly N (gallagherWindowCoeff 0 a) χ t‖ ^ 2)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, mul_comm (1 / δ + lam / 2), mul_comm (1 / (2 * lam)),
      mul_assoc ((q : ℝ) / q.totient), mul_assoc ((q : ℝ) / q.totient), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun χ _ ↦ hsob χ
  have hI1 := gallagher_hybrid_large_sieve_weighted hQ N a hT
  have hI2 := (gallagher_hybrid_large_sieve_weighted hQ N (gallagherWindowCoeff 0 a) hT).trans
    (mul_le_mul_of_nonneg_left (sum_norm_gallagherWindowCoeff_zero_sq_Icc_le N a)
      (mul_nonneg (by positivity) (by linarith [mul_nonneg (sq_nonneg (Q : ℝ)) hT, hN_pos])))
  exact (hstep1.trans (add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity))
    (mul_le_mul_of_nonneg_left hI2 (by positivity)))).trans_eq (by ring)

/-! ### Finite-abelian Parseval identity and number-field ray-class hybrid bounds -/

private noncomputable def monoidHomComplexUnitsEquivAddChar (G : Type*) [CommGroup G] :
    (G →* ℂˣ) ≃ AddChar (Additive G) ℂ where
  toFun χ :=
    { toFun := fun x ↦ (χ (Additive.toMul x) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by simp [toMul_add, map_mul] }
  invFun ψ :=
    { toFun := fun g ↦ Units.mk0 (ψ (Additive.ofMul g)) fun h0 ↦ by
        have h1 : ψ (Additive.ofMul g) * ψ (Additive.ofMul g⁻¹) = 1 := by
          rw [← AddChar.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one,
            AddChar.map_zero_eq_one]
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      map_one' := Units.ext (by simp)
      map_mul' := fun _ _ ↦ Units.ext (by simp [ofMul_mul, AddChar.map_add_eq_mul]) }
  left_inv _ := by
    ext
    rfl
  right_inv _ := by
    ext
    rfl

/-- **Parseval identity for characters of a finite commutative group**. -/
theorem finiteAbelian_char_parseval {G : Type*} [CommGroup G] [Finite G] (w : G → ℂ) :
    (∑ᶠ χ : G →* ℂˣ, ‖∑ᶠ g : G, (χ g : ℂ) * w g‖ ^ 2) =
      (Nat.card G : ℝ) * ∑ᶠ g : G, ‖w g‖ ^ 2 := by
  classical
  have hfinG : Fintype G := Fintype.ofFinite G
  have hfinA : Fintype (Additive G) := Fintype.ofFinite (Additive G)
  have hfinHom : Fintype (G →* ℂˣ) :=
    Fintype.ofEquiv (AddChar (Additive G) ℂ) (monoidHomComplexUnitsEquivAddChar G).symm
  simp_rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  refine orthogonal_norm_sq_sum_bm univ w
    (fun (χ : G →* ℂˣ) (g : G) ↦ (χ g : ℂ)) fun g₁ _ g₂ _ ↦ ?_
  have hterm : ∀ χ : G →* ℂˣ, (χ g₁ : ℂ) * star (χ g₂ : ℂ) =
      monoidHomComplexUnitsEquivAddChar G χ (Additive.ofMul (g₁ * g₂⁻¹)) := fun χ ↦ by
    have hnorm : ‖(χ g₂ : ℂ)‖ = 1 := by
      refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G) ?_ Fintype.card_ne_zero
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
    have hstar : star (χ g₂ : ℂ) = (χ g₂⁻¹ : ℂ) := mul_right_cancel₀ (χ g₂).ne_zero <| by
      have h1 : star (χ g₂ : ℂ) * (χ g₂ : ℂ) = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hnorm]
        norm_num
      exact h1.trans (by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one])
    rw [hstar, ← Units.val_mul, ← map_mul]
    dsimp [monoidHomComplexUnitsEquivAddChar]
    rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp (monoidHomComplexUnitsEquivAddChar G)
    (fun ψ : AddChar (Additive G) ℂ ↦ ψ (Additive.ofMul (g₁ * g₂⁻¹))),
    AddChar.sum_apply_eq_ite, Fintype.card_congr (Additive.ofMul (α := G)).symm]
  simp [add_neg_eq_zero]

/-- **Ray-class Dirichlet polynomial** $\sum_{\mathfrak{a} \in S,\, N(\mathfrak{a}) \ge 1}
b(\mathfrak{a}) \chi(\mathfrak{a}) \exp(-i t \log N(\mathfrak{a}))$. -/
noncomputable def rayClassDirichletPoly {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) (b : Ideal (𝓞 K) → ℂ)
    (χ : RayClassCharacter 𝔪) (t : ℝ) : ℂ :=
  ∑ I ∈ S.filter (fun I ↦ 1 ≤ Ideal.absNorm I), b I * χ.toMultiplicativeIdealWeight I *
    Complex.exp (-Complex.I * Real.log (Ideal.absNorm I) * t)

/-- Definitional equality for `LargeSieve.rayClassDirichletPoly`. -/
theorem rayClassDirichletPoly_def {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) (b : Ideal (𝓞 K) → ℂ)
    (χ : RayClassCharacter 𝔪) (t : ℝ) :
    rayClassDirichletPoly 𝔪 S b χ t =
      ∑ I ∈ S.filter (fun I ↦ 1 ≤ Ideal.absNorm I), b I * χ.toMultiplicativeIdealWeight I *
        Complex.exp (-Complex.I * Real.log (Ideal.absNorm I) * t) := rfl

/-- Over the empty ideal set, `LargeSieve.rayClassDirichletPoly` vanishes. -/
@[scoped simp]
theorem rayClassDirichletPoly_empty {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (b : Ideal (𝓞 K) → ℂ) (χ : RayClassCharacter 𝔪) (t : ℝ) :
    rayClassDirichletPoly 𝔪 ∅ b χ t = 0 := by simp [rayClassDirichletPoly_def]

/-- Continuity of `LargeSieve.rayClassDirichletPoly` in $t \in \mathbb{R}$. -/
theorem continuous_rayClassDirichletPoly {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) (b : Ideal (𝓞 K) → ℂ)
    (χ : RayClassCharacter 𝔪) : Continuous (rayClassDirichletPoly 𝔪 S b χ) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- Norm-and-ray-class aggregated Dirichlet coefficient summing $b(\mathfrak{a})$ over ideals
$\mathfrak{a} \in S$ prime to $\mathfrak{m}$ in ray class $c$ with $N(\mathfrak{a}) = n$. -/
noncomputable def rayClassNormCoeff {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) (b : Ideal (𝓞 K) → ℂ)
    (c : RayClassGroup 𝔪) (n : ℕ) : ℂ :=
  ∑ᶠ p : {x : S // ∃ hI : Ideal.IsPrimeTo x.1 𝔪.support,
      idealClass 𝔪 ⟨x.1, mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩ = c ∧ Ideal.absNorm x.1 = n},
    b p.1.1

/-- Definitional equality for `LargeSieve.rayClassNormCoeff`. -/
theorem rayClassNormCoeff_def {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) (b : Ideal (𝓞 K) → ℂ)
    (c : RayClassGroup 𝔪) (n : ℕ) :
    rayClassNormCoeff 𝔪 S b c n =
      ∑ᶠ p : {x : S // ∃ hI : Ideal.IsPrimeTo x.1 𝔪.support,
          idealClass 𝔪 ⟨x.1, mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩ = c ∧
          Ideal.absNorm x.1 = n},
        b p.1.1 := rfl

/-- Pointwise Parseval identity across all ray-class characters modulo $\mathfrak{m}$ over $K$. -/
theorem rayClassDirichletPoly_char_parseval {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) {N : ℕ}
    (hS : ∀ I ∈ S, 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ N)
    (b : Ideal (𝓞 K) → ℂ) (t : ℝ) :
    (∑ᶠ χ : RayClassCharacter 𝔪, ‖rayClassDirichletPoly 𝔪 S b χ t‖ ^ 2) =
      (Nat.card (RayClassGroup 𝔪) : ℝ) * ∑ᶠ c : RayClassGroup 𝔪,
        ‖dirichletPoly (Icc 1 N) (rayClassNormCoeff 𝔪 S b c) t‖ ^ 2 := by
  classical
  let G := RayClassGroup 𝔪
  have hfinG : Fintype G := Fintype.ofFinite G
  let P_mem : Ideal (𝓞 K) → G → ℕ → Prop := fun I c n ↦
    ∃ hI : Ideal.IsPrimeTo I 𝔪.support,
      idealClass 𝔪 ⟨I, mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩ = c ∧ Ideal.absNorm I = n
  have hcoeff_sum : ∀ (c : G) (n : ℕ),
      rayClassNormCoeff 𝔪 S b c n = ∑ I ∈ S, if P_mem I c n then b I else 0 := fun c n ↦ by
    rw [rayClassNormCoeff_def, finsum_eq_sum_of_fintype,
      ← sum_subtype (univ.filter (fun x : S ↦ P_mem x.1 c n)) (fun _ ↦ mem_filter.trans
        (and_iff_right (mem_univ _))) (fun x : S ↦ b x.1),
      sum_filter, univ_eq_attach, sum_attach S (fun I ↦ if P_mem I c n then b I else 0)]
  have hclass_decomp : ∀ χ : RayClassCharacter 𝔪, rayClassDirichletPoly 𝔪 S b χ t =
      ∑ᶠ c : G, (χ c : ℂ) * dirichletPoly (Icc 1 N) (rayClassNormCoeff 𝔪 S b c) t := fun χ ↦ by
    rw [finsum_eq_sum_of_fintype, rayClassDirichletPoly_def,
      filter_true_of_mem fun I hIS ↦ (hS I hIS).1]
    simp_rw [dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp hn).1), hcoeff_sum, mul_sum]
    trans ∑ I ∈ S, ∑ c : G, ∑ n ∈ Icc 1 N,
        (χ c : ℂ) * ((if P_mem I c n then b I else 0) * Complex.exp (-Complex.I * Real.log n * t))
    · refine sum_congr rfl fun I hIS ↦ ?_
      by_cases hI : Ideal.IsPrimeTo I 𝔪.support
      · let cI : G := idealClass 𝔪 ⟨I, mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩
        rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo χ hI,
          RayClassCharacter.onIdeals_apply]
        have hmem_eq : ∀ c n, P_mem I c n ↔ c = cI ∧ n = Ideal.absNorm I := fun _ _ ↦
          ⟨fun ⟨_, hc, hn⟩ ↦ ⟨hc.symm, hn.symm⟩, fun ⟨hc, hn⟩ ↦ ⟨hI, hc.symm, hn.symm⟩⟩
        symm
        rw [Fintype.sum_eq_single cI (fun c hc ↦ sum_eq_zero fun n _ ↦ by
            rw [ite_eq_right_iff.mpr fun hp ↦ absurd ((hmem_eq c n).mp hp).1 hc,
              zero_mul, mul_zero]),
          sum_eq_single (Ideal.absNorm I) (fun n _ hn ↦ by
            rw [ite_eq_right_iff.mpr fun hp ↦ absurd ((hmem_eq cI n).mp hp).2 hn,
              zero_mul, mul_zero]) (fun hnot ↦ absurd (mem_Icc.mpr (hS I hIS)) hnot),
          ite_eq_left_iff.mpr fun hnot ↦
            absurd ((hmem_eq cI (Ideal.absNorm I)).mpr ⟨rfl, rfl⟩) hnot]
        have hidx : (⟨I, mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp hI)⟩ :
            integralIdealsPrimeTo 𝔪) = ⟨I, mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩ := rfl
        rw [hidx]
        ring
      · have hnot_mem : ∀ c n, ¬ P_mem I c n := fun _ _ ⟨hI', _⟩ ↦ hI hI'
        simp [hnot_mem, RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo χ hI]
    · rw [sum_comm]
      refine sum_congr rfl fun _ _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun _ _ ↦ ?_
      simp_rw [sum_mul, mul_sum]
  simp_rw [hclass_decomp]
  exact finiteAbelian_char_parseval (G := G)
    (fun c ↦ dirichletPoly (Icc 1 N) (rayClassNormCoeff 𝔪 S b c) t)

/-- **Gallagher's continuous hybrid large sieve for number-field ray-class characters**. -/
theorem rayClass_gallagher_hybrid_le {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) {N : ℕ}
    (hS : ∀ I ∈ S, 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ N)
    (b : Ideal (𝓞 K) → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    (∑ᶠ χ : RayClassCharacter 𝔪, ∫ t in (-T)..T, ‖rayClassDirichletPoly 𝔪 S b χ t‖ ^ 2) ≤
      2 * Real.pi ^ 2 * (Nat.card (RayClassGroup 𝔪) : ℝ) * (T + N) *
        ∑ᶠ c : RayClassGroup 𝔪, ∑ n ∈ Icc 1 N, ‖rayClassNormCoeff 𝔪 S b c n‖ ^ 2 := by
  classical
  let G := RayClassGroup 𝔪
  have hfinG : Fintype G := Fintype.ofFinite G
  have hfinA : Fintype (Additive G) := Fintype.ofFinite (Additive G)
  have hfinChar : Fintype (RayClassCharacter 𝔪) :=
    Fintype.ofEquiv (AddChar (Additive G) ℂ) (monoidHomComplexUnitsEquivAddChar G).symm
  simp_rw [finsum_eq_sum_of_fintype]
  have hpt : ∀ t : ℝ, (∑ χ : RayClassCharacter 𝔪, ‖rayClassDirichletPoly 𝔪 S b χ t‖ ^ 2) =
      (Nat.card G : ℝ) * ∑ c : G, ‖dirichletPoly (Icc 1 N) (rayClassNormCoeff 𝔪 S b c) t‖ ^ 2 :=
    fun t ↦ by
      simpa only [finsum_eq_sum_of_fintype] using rayClassDirichletPoly_char_parseval 𝔪 S hS b t
  rw [← intervalIntegral.integral_finsetSum fun χ _ ↦
    (show Continuous fun t : ℝ ↦ ‖rayClassDirichletPoly 𝔪 S b χ t‖ ^ 2 from
      (continuous_rayClassDirichletPoly 𝔪 S b χ).norm.pow 2).intervalIntegrable (-T) T]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun c _ ↦
    (by fun_prop : Continuous fun t : ℝ ↦
      ‖dirichletPoly (Icc 1 N) (rayClassNormCoeff 𝔪 S b c) t‖ ^ 2).intervalIntegrable (-T) T]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun c _ ↦ integral_dirichletPoly_Icc_le N (rayClassNormCoeff 𝔪 S b c) hT)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [← mul_sum]
  ring

/-- **Primitive number-field ray-class Gallagher hybrid large sieve**. -/
theorem primitive_rayClass_gallagher_hybrid_le {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) {N : ℕ}
    (hS : ∀ I ∈ S, 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ N)
    (b : Ideal (𝓞 K) → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    (∑ᶠ χ : {χ : RayClassCharacter 𝔪 // χ.IsPrimitive},
        ∫ t in (-T)..T, ‖rayClassDirichletPoly 𝔪 S b χ.1 t‖ ^ 2) ≤
      2 * Real.pi ^ 2 * (Nat.card (RayClassGroup 𝔪) : ℝ) * (T + N) *
        ∑ᶠ c : RayClassGroup 𝔪, ∑ n ∈ Icc 1 N, ‖rayClassNormCoeff 𝔪 S b c n‖ ^ 2 := by
  classical
  let G := RayClassGroup 𝔪
  have hfinG : Fintype G := Fintype.ofFinite G
  have hfinA : Fintype (Additive G) := Fintype.ofFinite (Additive G)
  have hfinChar : Fintype (RayClassCharacter 𝔪) :=
    Fintype.ofEquiv (AddChar (Additive G) ℂ) (monoidHomComplexUnitsEquivAddChar G).symm
  refine le_trans ?_ (rayClass_gallagher_hybrid_le 𝔪 S hS b hT)
  simp_rw [finsum_eq_sum_of_fintype]
  rw [← sum_image (f := fun χ : RayClassCharacter 𝔪 ↦
    ∫ t in (-T)..T, ‖rayClassDirichletPoly 𝔪 S b χ t‖ ^ 2)
    (g := Subtype.val) (fun _ _ _ _ h ↦ Subtype.ext h)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _

/-! ### Sharpness and optimality witnesses in both the $Q^2 T$ and $N$ regimes -/

private lemma q_le_primitiveCard_add_two_sum_properDivisors {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ≤ (primitiveCard ℂ q : ℝ) + 2 * ∑ d ∈ q.properDivisors, (d : ℝ) := by
  have hnez : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  have hdiv : q.divisors = insert q q.properDivisors := ext fun d ↦ by
    simp only [Nat.mem_divisors, Nat.mem_properDivisors, mem_insert]
    exact ⟨fun ⟨hd, _⟩ ↦ eq_or_lt_of_le (Nat.le_of_dvd hq hd) |>.imp_right (⟨hd, ·⟩),
      fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ dvd_rfl, Nat.pos_iff_ne_zero.mp hq⟩)
        fun ⟨hd, _⟩ ↦ ⟨hd, Nat.pos_iff_ne_zero.mp hq⟩⟩
  have hnot_mem : q ∉ q.properDivisors := fun h ↦ (Nat.mem_properDivisors.mp h).2.false
  have h1 : q = q.totient + ∑ d ∈ q.properDivisors, d.totient := by
    have h := (Nat.sum_totient q).symm
    rwa [hdiv, sum_insert hnot_mem] at h
  have h2 : q.totient = primitiveCard ℂ q + ∑ d ∈ q.properDivisors, primitiveCard ℂ d := by
    have h := (sum_divisors_primitiveCard_complex q).symm
    rwa [hdiv, sum_insert hnot_mem] at h
  have hle1 : ∑ d ∈ q.properDivisors, d.totient ≤ ∑ d ∈ q.properDivisors, d :=
    sum_le_sum fun d _ ↦ Nat.totient_le d
  have hle2 : ∑ d ∈ q.properDivisors, primitiveCard ℂ d ≤ ∑ d ∈ q.properDivisors, d := by
    refine sum_le_sum fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 hq
    have hnez_d : NeZero d := ⟨hd_pos.ne'⟩
    exact ((single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hd_pos.ne'⟩)).trans_eq
      (sum_divisors_primitiveCard_complex d)).trans (Nat.totient_le d)
  have hcast : (q : ℝ) ≤ ((primitiveCard ℂ q + 2 * ∑ d ∈ q.properDivisors, d : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  push_cast at hcast
  exact hcast

private def coprimeSixFinset (M : ℕ) : Finset ℕ := (Icc 1 M).filter (Nat.Coprime · 6)

private noncomputable def coprimeSixSum (M : ℕ) : ℝ := ∑ m ∈ coprimeSixFinset M, (m : ℝ)

private lemma coprime_six_iff_mod (m : ℕ) : Nat.Coprime m 6 ↔ m % 6 = 1 ∨ m % 6 = 5 := by
  have hfin : ∀ r : Fin 6, Nat.Coprime r.val 6 ↔ r.val = 1 ∨ r.val = 5 := by decide
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 6 m, ← Nat.Coprime]
  exact hfin ⟨m % 6, Nat.mod_lt m (by omega)⟩

private lemma coprimeSixSum_six_mul (r : ℕ) : coprimeSixSum (6 * r) = 6 * (r : ℝ) ^ 2 := by
  induction r with
  | zero => simp [coprimeSixSum, coprimeSixFinset]
  | succ r ih =>
    have hsplit : coprimeSixFinset (6 * (r + 1)) =
        coprimeSixFinset (6 * r) ∪ {6 * r + 1, 6 * r + 5} := ext fun _ ↦ by
      simp only [coprimeSixFinset, mem_union, mem_filter, mem_Icc, mem_insert, mem_singleton,
        coprime_six_iff_mod]
      omega
    have hdisj : Disjoint (coprimeSixFinset (6 * r)) {6 * r + 1, 6 * r + 5} :=
      disjoint_right.mpr fun _ hm ↦ by
        simp only [coprimeSixFinset, mem_filter, mem_Icc, mem_insert, mem_singleton] at hm ⊢
        omega
    rw [coprimeSixSum, hsplit, sum_union hdisj, ← coprimeSixSum, ih,
      sum_pair (by omega : 6 * r + 1 ≠ 6 * r + 5)]
    push_cast
    ring

private lemma coprimeSixSum_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    coprimeSixSum M₁ ≤ coprimeSixSum M₂ :=
  sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc_right h)) fun _ _ _ ↦ Nat.cast_nonneg _

private lemma coprimeSixSum_bounds (M : ℕ) :
    (M : ℝ) ^ 2 / 6 - 2 * M ≤ coprimeSixSum M ∧ coprimeSixSum M ≤ (M : ℝ) ^ 2 / 4 + 18 := by
  constructor
  · have hlo : (M : ℝ) - 5 ≤ 6 * ((M / 6 : ℕ) : ℝ) := by
      have hc : (M : ℝ) ≤ (6 : ℝ) * (M / 6 : ℕ) + 5 := by
        exact_mod_cast (by omega : M ≤ 6 * (M / 6) + 5)
      linarith
    have h1 := (coprimeSixSum_six_mul (M / 6)).symm.trans_le
      (coprimeSixSum_mono (Nat.mul_div_le M 6))
    rcases le_or_gt (M : ℝ) 5 with hM5 | hM5
    · nlinarith [sum_nonneg (s := coprimeSixFinset M) fun m _ ↦ Nat.cast_nonneg (α := ℝ) m,
        Nat.cast_nonneg (α := ℝ) M]
    · nlinarith [show ((M : ℝ) - 5) ^ 2 ≤ (6 * ((M / 6 : ℕ) : ℝ)) ^ 2 by nlinarith]
  · have hge : M ≤ 6 * (M / 6 + 1) := (Nat.lt_mul_div_succ M (by omega : 0 < 6)).le
    have hhi : ((M / 6 + 1 : ℕ) : ℝ) ≤ (M : ℝ) / 6 + 1 := by
      have h1 : (6 : ℝ) * ((M / 6 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.mul_div_le M 6
      push_cast
      linarith
    have h1 := (coprimeSixSum_mono hge).trans_eq (coprimeSixSum_six_mul (M / 6 + 1))
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2, sq_nonneg ((M : ℝ) / 6 - 2)]

private lemma sum_Icc_five_inv_sq_le (Q : ℕ) :
    ∑ k ∈ Icc 5 Q, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 4 - 1 / max (Q : ℝ) 4 := by
  induction Q with
  | zero => norm_num
  | succ Q ih =>
    rcases lt_or_ge Q 4 with hQ4 | hQ4
    · rw [Icc_eq_empty (by omega), sum_empty,
        max_eq_right (by exact_mod_cast (by omega : Q + 1 ≤ 4))]
      norm_num
    · rcases eq_or_lt_of_le hQ4 with rfl | hQ5
      · rw [show Icc 5 5 = {5} by decide, sum_singleton]
        norm_num
      · have hins : Icc 5 (Q + 1) = insert (Q + 1) (Icc 5 Q) := ext fun _ ↦ by
          simp only [mem_Icc, mem_insert]
          omega
        rw [hins, sum_insert (by simp : Q + 1 ∉ Icc 5 Q)]
        rw [max_eq_left (by exact_mod_cast hQ4 : (4 : ℝ) ≤ Q)] at ih
        push_cast
        rw [max_eq_left (by linarith [show (4 : ℝ) ≤ Q by exact_mod_cast hQ4] :
          (4 : ℝ) ≤ (Q : ℝ) + 1)]
        have hQ_pos : (0 : ℝ) < Q := by positivity
        have hQ1_pos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
        have hstep : (1 : ℝ) / ((Q : ℝ) + 1) ^ 2 ≤ 1 / (Q : ℝ) - 1 / ((Q : ℝ) + 1) := by
          rw [div_sub_div _ _ hQ_pos.ne' hQ1_pos.ne', one_mul, mul_one, add_sub_cancel_left]
          exact div_le_div_of_nonneg_left zero_le_one (mul_pos hQ_pos hQ1_pos) (by nlinarith)
        linarith

/-- **Quadratic lower bound on cumulative primitive complex Dirichlet character counts**: for all
$Q \ge 1$, $\sum_{q=1}^Q \psi_{\mathrm{prim}}(\mathbb{C}, q) \ge Q^2 / 10^6$. -/
theorem quad_le_sum_Icc_primitiveCard {Q : ℕ} (hQ : 1 ≤ Q) :
    (Q : ℝ) ^ 2 / 1000000 ≤ ∑ q ∈ Icc 1 Q, (primitiveCard ℂ q : ℝ) := by
  rcases le_or_gt Q 1000 with hQ_small | hQ_large
  · have h1_le : (1 : ℝ) ≤ ∑ q ∈ Icc 1 Q, (primitiveCard ℂ q : ℝ) := by
      have hs := single_le_sum (f := fun q : ℕ ↦ (primitiveCard ℂ q : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (mem_Icc.mpr ⟨le_rfl, hQ⟩)
      rwa [primitiveCard_one, Nat.cast_one] at hs
    nlinarith [show (Q : ℝ) ≤ 1000 by exact_mod_cast hQ_small, Nat.cast_nonneg (α := ℝ) Q]
  · have hsum_sieve : coprimeSixSum Q ≤
        (∑ q ∈ coprimeSixFinset Q, (primitiveCard ℂ q : ℝ)) +
          2 * ∑ q ∈ coprimeSixFinset Q, ∑ d ∈ q.properDivisors, (d : ℝ) := by
      rw [coprimeSixSum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun q hq ↦
        q_le_primitiveCard_add_two_sum_properDivisors (mem_Icc.mp (mem_filter.mp hq).1).1
    have hdiv_sum : ∑ q ∈ coprimeSixFinset Q, ∑ d ∈ q.properDivisors, (d : ℝ) ≤
        ∑ k ∈ Icc 5 Q, coprimeSixSum (Q / k) := by
      simp_rw [coprimeSixSum]
      rw [sum_sigma', sum_sigma']
      let s₁ : Finset (Σ _ : ℕ, ℕ) := (coprimeSixFinset Q).sigma Nat.properDivisors
      let s₂ : Finset (Σ _ : ℕ, ℕ) := (Icc 5 Q).sigma (fun k ↦ coprimeSixFinset (Q / k))
      let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p ↦ ⟨p.1 / p.2, p.2⟩
      have hinj : Set.InjOn f s₁ := fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hfst : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.fst heq
        have hsnd : p₁.2 = p₂.2 := congrArg Sigma.snd heq
        refine Sigma.ext ?_ (heq_of_eq hsnd)
        rw [← Nat.div_mul_cancel (Nat.mem_properDivisors.mp (mem_sigma.mp hp₁).2).1, hfst, hsnd,
          Nat.div_mul_cancel (Nat.mem_properDivisors.mp (mem_sigma.mp hp₂).2).1]
      have hsub_img : s₁.image f ⊆ s₂ := by
        intro y hy
        rcases mem_image.mp hy with ⟨p, hp, rfl⟩
        rcases mem_sigma.mp hp with ⟨hq, hd⟩
        rcases mem_filter.mp hq with ⟨hqI, hq6⟩
        rcases mem_Icc.mp hqI with ⟨hq1, hqQ⟩
        rcases Nat.mem_properDivisors.mp hd with ⟨hdvd, hdlt⟩
        have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd hq1
        have hmul : (p.1 / p.2) * p.2 = p.1 := Nat.div_mul_cancel hdvd
        have hk_cop := Nat.Coprime.coprime_dvd_left ⟨p.2, hmul.symm⟩ hq6
        have hk_ge2 : 2 ≤ p.1 / p.2 := by
          by_contra hlt2
          have hp_le : p.1 ≤ p.2 := by nlinarith [show p.1 / p.2 ≤ 1 by omega]
          omega
        have hk_ge5 : 5 ≤ p.1 / p.2 := by
          by_contra hlt5
          rcases (by omega : p.1 / p.2 = 2 ∨ p.1 / p.2 = 3 ∨ p.1 / p.2 = 4) with h | h | h
          · exact absurd (h ▸ hk_cop) (by decide)
          · exact absurd (h ▸ hk_cop) (by decide)
          · exact absurd (h ▸ hk_cop) (by decide)
        have hd_le_div : p.2 ≤ Q / (p.1 / p.2) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hk_ge5, (Nat.div_le_self _ _).trans hqQ⟩,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd_le_div⟩,
            Nat.Coprime.coprime_dvd_left hdvd hq6⟩⟩
      rw [← sum_image (f := fun y : Σ _ : ℕ, ℕ ↦ (y.2 : ℝ)) hinj]
      exact sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ Nat.cast_nonneg _
    have herr : ∑ k ∈ Icc 5 Q, coprimeSixSum (Q / k) ≤ (Q : ℝ) ^ 2 / 16 + 18 * Q := by
      calc ∑ k ∈ Icc 5 Q, coprimeSixSum (Q / k)
          ≤ ∑ k ∈ Icc 5 Q, (((Q / k : ℕ) : ℝ) ^ 2 / 4 + 18) :=
            sum_le_sum fun k _ ↦ (coprimeSixSum_bounds (Q / k)).2
        _ ≤ ∑ k ∈ Icc 5 Q, (((Q : ℝ) ^ 2 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2) + 18) := by
            refine sum_le_sum fun k hk ↦ ?_
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by linarith [(mem_Icc.mp hk).1])
            have hqk_le : ((Q / k : ℕ) : ℝ) ≤ (Q : ℝ) / k :=
              (le_div_iff₀ hk_pos).mpr (by exact_mod_cast Nat.div_mul_le_self Q k)
            have hqk_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hqk_le 2
            linarith [show ((Q : ℝ) / k) ^ 2 / 4 = ((Q : ℝ) ^ 2 / 4) * (1 / (k : ℝ) ^ 2) by ring]
        _ = ((Q : ℝ) ^ 2 / 4) * (∑ k ∈ Icc 5 Q, (1 : ℝ) / (k : ℝ) ^ 2) +
              18 * ((Icc 5 Q).card : ℝ) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
            ring
        _ ≤ ((Q : ℝ) ^ 2 / 4) * (1 / 4) + 18 * (Q : ℝ) := by
            have hinv := (sum_Icc_five_inv_sq_le Q).trans (sub_le_self _ (by positivity))
            have hcard : ((Icc 5 Q).card : ℝ) ≤ Q := by
              rw [Nat.card_Icc]
              exact_mod_cast (by omega : Q + 1 - 5 ≤ Q)
            nlinarith [sq_nonneg (Q : ℝ)]
        _ = (Q : ℝ) ^ 2 / 16 + 18 * Q := by ring
    have hlo_A := (coprimeSixSum_bounds Q).1
    have hprim_sub : ∑ q ∈ coprimeSixFinset Q, (primitiveCard ℂ q : ℝ) ≤
        ∑ q ∈ Icc 1 Q, (primitiveCard ℂ q : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
    nlinarith [show (1000 : ℝ) < Q by exact_mod_cast hQ_large]

/-- **Sharpness of the $Q^2 T$ conductor-frequency regime in Gallagher's hybrid large sieve**. -/
theorem gallagher_hybrid_sharpness_char_regime {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ a : ℕ → ℂ, (∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≠ 0) ∧
      (1 / 500000 : ℝ) * ((Q : ℝ) ^ 2 * T) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≤
        ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
          ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2 := by
  let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
  have h1_mem : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, hN⟩
  have hnorm_sum : ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 = 1 := by
    rw [sum_eq_single 1 (fun n _ hn ↦ by simp [a, hn]) (fun h ↦ absurd h1_mem h)]
    simp [a]
  refine ⟨a, hnorm_sum.symm ▸ one_ne_zero, ?_⟩
  rw [hnorm_sum, mul_one]
  have heval : ∀ {q : ℕ}, 1 ≤ q → ∀ χ ∈ primitiveFinset ℂ q, ∀ t : ℝ,
      twistedDirichletPoly N a χ t = 1 := fun hq1 χ _ t ↦ by
    have hnez : NeZero _ := ⟨Nat.pos_iff_ne_zero.mp hq1⟩
    rw [twistedDirichletPoly_def, dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp hn).1),
      sum_eq_single 1 (fun n _ hn ↦ by simp [a, hn]) (fun h ↦ absurd h1_mem h)]
    simp [a]
  have hq_eval : ∀ q ∈ Icc 1 Q,
      (∑ χ ∈ primitiveFinset ℂ q, ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) =
        (primitiveCard ℂ q : ℝ) * (2 * T) := fun q hq ↦ by
    trans ∑ χ ∈ primitiveFinset ℂ q, (2 * T)
    · refine sum_congr rfl fun χ hχ ↦ ?_
      rw [intervalIntegral.integral_congr fun t _ ↦
        show ‖twistedDirichletPoly N a χ t‖ ^ 2 = (1 : ℝ) by
          simp [heval (mem_Icc.mp hq).1 χ hχ t],
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add, ← two_mul]
    · rw [sum_const, card_primitiveFinset_eq_primitiveCard, nsmul_eq_mul]
  rw [sum_congr rfl hq_eval, ← sum_mul]
  nlinarith [quad_le_sum_Icc_primitiveCard hQ]

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I from mul_comm _ _, Complex.exp_mul_I]
  let z : ℂ := Complex.cos θ + Complex.sin θ * Complex.I - 1
  have hz_re : z.re = Real.cos θ - 1 := by simp [z, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hz_im : z.im = Real.sin θ := by simp [z, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hsq : ‖z‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im]
    have hc2 := Real.cos_two_mul (θ / 2)
    have hs2 := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc2 hs2
    rw [hc2, hs2]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hle : ‖z‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq, sq_abs]
    have hsq2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    linarith
  nlinarith [norm_nonneg z, abs_nonneg θ]

/-- **Sharpness of the polynomial-length $N$ regime in Gallagher's hybrid large sieve**. -/
theorem gallagher_hybrid_sharpness_len_regime {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ a : ℕ → ℂ, (∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≠ 0) ∧
      (min T 1 / 16) * (N : ℝ) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≤
        ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
          ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2 := by
  let a : ℕ → ℂ := fun n ↦ if N / 2 < n ∧ n ≤ N then 1 else 0
  let K : ℕ := N - N / 2
  have hIoc_sub : Ioc (N / 2) N ⊆ Icc 1 N := fun _ hn ↦
    mem_Icc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2⟩
  have hnot_a : ∀ n ∈ Icc 1 N, n ∉ Ioc (N / 2) N → ‖a n‖ ^ 2 = 0 := fun n _ hn ↦ by
    rw [mem_Ioc] at hn
    simp [a, hn]
  have hnorm_sum : ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 = (K : ℝ) := by
    rw [← sum_subset hIoc_sub hnot_a, sum_congr rfl fun n hn ↦
      show ‖a n‖ ^ 2 = (1 : ℝ) by simp [a, (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2],
      sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  refine ⟨a, hnorm_sum.symm ▸ Nat.cast_ne_zero.mpr (by omega), ?_⟩
  rw [hnorm_sum]
  let τ : ℝ := min T (1 / 2)
  have hτ_nn : 0 ≤ τ := le_min hT (by norm_num)
  have hdrop_q : (∫ t in (-T)..T, ‖twistedDirichletPoly N a (1 : DirichletCharacter ℂ 1) t‖ ^ 2) ≤
      ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
        ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2 :=
    (single_le_sum (f := fun χ : DirichletCharacter ℂ 1 ↦
        ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2)
      (fun _ _ ↦ intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      (mem_primitiveFinset_iff.mpr isPrimitive_one_level_one)).trans
      (single_le_sum (f := fun q : ℕ ↦ ∑ χ ∈ primitiveFinset ℂ q,
          ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
        (mem_Icc.mpr ⟨le_rfl, hQ⟩))
  have hdrop_t : (∫ t in (-τ)..τ, ‖twistedDirichletPoly N a (1 : DirichletCharacter ℂ 1) t‖ ^ 2) ≤
      ∫ t in (-T)..T, ‖twistedDirichletPoly N a (1 : DirichletCharacter ℂ 1) t‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith [min_le_left T (1 / 2)])
      (by linarith) (min_le_left T (1 / 2)) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((continuous_twistedDirichletPoly N a _).norm.pow 2).intervalIntegrable (-T) T)
  have hlow_pt : ∀ t ∈ Set.Icc (-τ) τ,
      ((K : ℝ) / 2) ^ 2 ≤ ‖twistedDirichletPoly N a (1 : DirichletCharacter ℂ 1) t‖ ^ 2 := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := (abs_le.mpr ht).trans (min_le_right _ _)
    have hnorm_ge : (K : ℝ) / 2 ≤ ‖twistedDirichletPoly N a (1 : DirichletCharacter ℂ 1) t‖ := by
      have hunit : ‖Complex.exp (Complex.I * Real.log N * t)‖ = 1 := by
        rw [show Complex.I * (Real.log N : ℂ) * (t : ℂ) =
          (((Real.log N * t : ℝ) : ℂ) * Complex.I) by
            push_cast
            ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [← one_mul ‖twistedDirichletPoly N a _ t‖, ← hunit, ← norm_mul]
      refine le_trans ?_ (Complex.re_le_norm _)
      have hprod : Complex.exp (Complex.I * Real.log N * t) *
            twistedDirichletPoly N a (1 : DirichletCharacter ℂ 1) t =
          ∑ n ∈ Ioc (N / 2) N,
            Complex.exp (Complex.I * (((Real.log N - Real.log n) * t : ℝ) : ℂ)) := by
        rw [twistedDirichletPoly_def, dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp hn).1), mul_sum,
          ← sum_subset hIoc_sub (fun n _ hn ↦ by
            rw [mem_Ioc] at hn
            simp [a, hn])]
        refine sum_congr rfl fun n hn ↦ ?_
        rcases mem_Ioc.mp hn with ⟨h1, h2⟩
        have hchar1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
          rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
        simp only [a, h1, h2, and_self, ↓reduceIte, hchar1, mul_one, one_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hprod, Complex.re_sum]
      have hterm_ge : ∀ n ∈ Ioc (N / 2) N, (1 / 2 : ℝ) ≤
          (Complex.exp (Complex.I * (((Real.log N - Real.log n) * t : ℝ) : ℂ))).re := by
        intro n hn
        rcases mem_Ioc.mp hn with ⟨hn_gt, hn_le⟩
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hlog_nn : 0 ≤ Real.log N - Real.log n :=
          sub_nonneg.mpr (Real.log_le_log hn_pos (Nat.cast_le.mpr hn_le))
        have hlog_le1 : Real.log N - Real.log n ≤ 1 := by
          rw [← Real.log_div hN_pos.ne' hn_pos.ne']
          have hdiv_lt2 : (N : ℝ) / n ≤ 2 :=
            (div_le_iff₀ hn_pos).mpr (by exact_mod_cast (by omega : N ≤ 2 * n))
          linarith [Real.log_le_sub_one_of_pos (div_pos hN_pos hn_pos)]
        let θ : ℝ := (Real.log N - Real.log n) * t
        have hθ_abs : |θ| ≤ 1 / 2 := by
          rw [show θ = (Real.log N - Real.log n) * t from rfl, abs_mul, abs_of_nonneg hlog_nn]
          exact (mul_le_mul hlog_le1 ht_abs (abs_nonneg t) zero_le_one).trans_eq (one_mul _)
        have hdist := (Complex.abs_re_le_norm (Complex.exp (Complex.I * (θ : ℂ)) - 1)).trans
          (norm_exp_I_mul_sub_one_le θ)
        rw [Complex.sub_re, Complex.one_re] at hdist
        linarith [(abs_le.mp hdist).1]
      calc (K : ℝ) / 2 = ∑ n ∈ Ioc (N / 2) N, (1 / 2 : ℝ) := by
            rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
            ring
        _ ≤ _ := sum_le_sum hterm_ge
    exact pow_le_pow_left₀ (by positivity) hnorm_ge 2
  have hint_low : 2 * τ * ((K : ℝ) / 2) ^ 2 ≤
      ∫ t in (-τ)..τ, ‖twistedDirichletPoly N a (1 : DirichletCharacter ℂ 1) t‖ ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -τ ≤ τ)
      (intervalIntegrable_const (μ := volume))
      (((continuous_twistedDirichletPoly N a _).norm.pow 2).intervalIntegrable (-τ) τ) hlow_pt
    simpa [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] using hm
  refine (le_trans ?_ hint_low).trans (hdrop_t.trans hdrop_q)
  rw [show 2 * τ * ((K : ℝ) / 2) ^ 2 = (τ * (K : ℝ) / 2) * (K : ℝ) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg K)
  have h2τ : min T 1 ≤ 2 * τ := by
    rcases le_total T (1 / 2) with h | h
    · rw [show τ = min T (1 / 2) from rfl, min_eq_left h, min_eq_left (by linarith)]
      linarith
    · rw [show τ = min T (1 / 2) from rfl, min_eq_right h]
      linarith [min_le_right T 1]
  have h2K : (N : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * K)
  nlinarith [le_min hT zero_le_one, Nat.cast_nonneg (α := ℝ) K]

end LargeSieve
