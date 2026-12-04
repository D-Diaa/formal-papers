module

public import PaperLib.NumberTheory.Analytic.HilbertInequality
public import PaperLib.NumberTheory.LFunctions.BombieriGallagherSieve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

/-!
# Logarithmic-Window Variance and Gallagher–Montgomery–Vaughan Plancherel Conversion

Establishes Montgomery–Vaughan Hilbert mean-square bounds (Iwaniec–Kowalski 2004, Theorem 9.12),
Haar and $L^2(\mathbb{R})$ Sinc–Plancherel identities, Gallagher–Montgomery–Vaughan window
variance theorems on $(0, \infty)$ and $[X, 2X]$ (Gallagher 1970, Theorem 1, and Montgomery 1971),
bandlimited sinc-smoothed and number-field ray-class extensions, and $\delta Q^2$, $\delta^2 N$
sharpness witnesses.
-/

@[expose] public section

open Finset MeasureTheory intervalIntegral DirichletCharacter
open TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped FourierTransform NumberField

namespace LargeSieve

/-! ### Montgomery–Vaughan Hilbert asymptotic mean-value theorems -/

private lemma star_mul_exp_ofReal_I (w : ℂ) (θ : ℝ) :
    star (w * Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) * star w := by
  rw [star_mul, Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- **Montgomery–Vaughan Hilbert mean-value bounds for Dirichlet polynomials**. -/
theorem dirichletPoly_mean_sq_hilbert_bounds (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n)
    {η : ℝ} (hspac : AnalyticNumberTheory.IsWellSpaced (fun x : S ↦ Real.log x.1) η)
    (c : ℕ → ℂ) (T : ℝ) :
    |((∫ t in (-T)..T, ‖dirichletPoly S c t‖ ^ 2) - 2 * T * ∑ n ∈ S, ‖c n‖ ^ 2)| ≤
      (2 * Real.pi / η) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  have hη_pos : 0 < η := hspac.pos
  let f : S → ℝ := fun x ↦ Real.log x.1
  let B : ℝ := ∑ n ∈ S, ‖c n‖ ^ 2
  have hB_nn : 0 ≤ B := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_sub : ∑ x : S, ‖c x.1‖ ^ 2 = B := by
    rw [univ_eq_attach, sum_attach S (fun n ↦ ‖c n‖ ^ 2)]
  have hint_expand : ((∫ t in (-T)..T, ‖dirichletPoly S c t‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : S, ∑ y : S, c x.1 * star (c y.1) *
        ∫ t in (-T)..T, Complex.exp ((Complex.I * ((f y - f x : ℝ) : ℂ)) * t) := by
    have hpt : ∀ t : ℝ, ((‖dirichletPoly S c t‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : S, ∑ y : S, c x.1 * star (c y.1) *
          Complex.exp ((Complex.I * ((f y - f x : ℝ) : ℂ)) * t) := fun t ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
        dirichletPoly_apply hS, star_sum, ← sum_attach S, ← univ_eq_attach, sum_mul]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_attach S, ← univ_eq_attach, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      change (c x.1 * Complex.exp (-Complex.I * (f x : ℂ) * t)) *
          star (c y.1 * Complex.exp (-Complex.I * (f y : ℂ) * t)) = _
      rw [show (-Complex.I * (f y : ℂ) * (t : ℂ)) = Complex.I * ((-f y * t : ℝ) : ℂ) by
          push_cast
          ring,
        star_mul_exp_ofReal_I,
        mul_comm (Complex.exp (-Complex.I * ((-f y * t : ℝ) : ℂ))) (star (c y.1)),
        ← mul_assoc, mul_right_comm (c x.1), mul_assoc (c x.1 * _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable (-T) T]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable (-T) T]
    exact sum_congr rfl fun y _ ↦ intervalIntegral.integral_const_mul _ _
  have hdiag_split : ((∫ t in (-T)..T, ‖dirichletPoly S c t‖ ^ 2 : ℝ) : ℂ) -
        ((2 * T * B : ℝ) : ℂ) =
      (∑ x : S, ∑ y : S, (c x.1 * Complex.exp (-Complex.I * f x * T)) *
          star (c y.1 * Complex.exp (-Complex.I * f y * T)) *
          (AnalyticNumberTheory.hilbertKernel f x y : ℂ)) * Complex.I -
      (∑ x : S, ∑ y : S, (c x.1 * Complex.exp (Complex.I * f x * T)) *
          star (c y.1 * Complex.exp (Complex.I * f y * T)) *
          (AnalyticNumberTheory.hilbertKernel f x y : ℂ)) * Complex.I := by
    rw [hint_expand, ← hB_sub, show ((2 * T * ∑ x : S, ‖c x.1‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : S, ((2 * T : ℝ) : ℂ) * ((‖c x.1‖ ^ 2 : ℝ) : ℂ) by
          push_cast
          rw [mul_sum],
      ← sum_sub_distrib, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_mul, sum_mul, ← sum_sub_distrib, ← add_sum_erase univ _ (mem_univ x)]
    have hdiag : c x.1 * star (c x.1) *
          (∫ t in (-T)..T, Complex.exp ((Complex.I * ((f x - f x : ℝ) : ℂ)) * t)) =
        ((2 * T : ℝ) : ℂ) * ((‖c x.1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, mul_one, sub_neg_eq_add, ← two_mul]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      push_cast
      ring
    rw [hdiag, add_sub_cancel_left]
    symm
    rw [← add_sum_erase univ _ (mem_univ x)]
    simp only [AnalyticNumberTheory.hilbertKernel_self, Complex.ofReal_zero, mul_zero, zero_mul,
      sub_self, zero_add]
    refine sum_congr rfl fun y hy ↦ ?_
    have hxy : x ≠ y := (ne_of_mem_erase hy).symm
    have hfyx : f y - f x ≠ 0 := sub_ne_zero.mpr fun h ↦ hxy.symm (hspac.injective h)
    have hc_ne : Complex.I * ((f y - f x : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hfyx)
    rw [integral_exp_mul_complex hc_ne, AnalyticNumberTheory.hilbertKernel_of_ne f hxy,
      show Complex.I * ((f y - f x : ℝ) : ℂ) * (T : ℂ) =
        -Complex.I * (f x : ℂ) * T + (-Complex.I * ↑(-f y * T)) by
          push_cast
          ring,
      show Complex.I * ((f y - f x : ℝ) : ℂ) * ((-T : ℝ) : ℂ) =
        Complex.I * (f x : ℂ) * T + (-Complex.I * ↑(f y * T)) by
          push_cast
          ring,
      Complex.exp_add, Complex.exp_add,
      show (-Complex.I * (f y : ℂ) * (T : ℂ)) = Complex.I * ((-f y * T : ℝ) : ℂ) by
        push_cast
        ring,
      show (Complex.I * (f y : ℂ) * (T : ℂ)) = Complex.I * ((f y * T : ℝ) : ℂ) by
        push_cast
        ring,
      star_mul_exp_ofReal_I, star_mul_exp_ofReal_I]
    have hfxy_ne : ((f x : ℂ) - f y) ≠ 0 :=
      Complex.ofReal_sub (f x) (f y) ▸
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hxy (hspac.injective h))
    have hfyx_ne : ((f y : ℂ) - f x) ≠ 0 :=
      Complex.ofReal_sub (f y) (f x) ▸ Complex.ofReal_ne_zero.mpr hfyx
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_sub]
    field_simp [Complex.I_ne_zero, hfxy_ne, hfyx_ne]
    rw [Complex.I_sq]
    ring
  have hhilb : ∀ sgn : ℝ,
      ‖∑ x : S, ∑ y : S, (c x.1 * Complex.exp ((sgn : ℂ) * Complex.I * f x * T)) *
          star (c y.1 * Complex.exp ((sgn : ℂ) * Complex.I * f y * T)) *
          (AnalyticNumberTheory.hilbertKernel f x y : ℂ)‖ ≤ (Real.pi / η) * B := fun sgn ↦ by
    let z : S → ℂ := fun x ↦ c x.1 * Complex.exp ((sgn : ℂ) * Complex.I * f x * T)
    have hz_norm : ∀ x : S, ‖z x‖ = ‖c x.1‖ := fun x ↦ by
      dsimp [z]
      rw [norm_mul, show (sgn : ℂ) * Complex.I * (f x : ℂ) * (T : ℂ) =
        (((sgn * f x * T : ℝ) : ℂ) * Complex.I) by
          push_cast
          ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h := AnalyticNumberTheory.norm_sum_hilbert_complex_conj_le hspac z z
    simp_rw [hz_norm, hB_sub] at h
    exact h.trans_eq (by
      rw [mul_assoc, ← Real.rpow_add_of_nonneg hB_nn (by norm_num) (by norm_num)]
      norm_num)
  have h1 := hhilb (-1)
  have h2 := hhilb 1
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_mul] at h1 h2
  rw [show |((∫ t in (-T)..T, ‖dirichletPoly S c t‖ ^ 2) - 2 * T * B)| =
      ‖((∫ t in (-T)..T, ‖dirichletPoly S c t‖ ^ 2 : ℝ) : ℂ) - ((2 * T * B : ℝ) : ℂ)‖ by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs], hdiag_split]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one]
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Logarithmic spacing lower bound $\frac{1}{N} \le |\log m - \log n|$ on $[1, N]$. -/
theorem nat_div_le_abs_log_sub_log {N m n : ℕ} (hm : m ∈ Icc 1 N) (hn : n ∈ Icc 1 N)
    (hmn : m ≠ n) : (1 : ℝ) / N ≤ |Real.log m - Real.log n| := by
  wlog hlt : m < n generalizing m n
  · rw [abs_sub_comm]
    exact this hn hm hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  rcases mem_Icc.mp hm with ⟨hm1, _⟩
  rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm_pos (Nat.cast_le.mpr hlt.le)))]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
  rw [Real.log_div hm_pos.ne' hn_pos.ne'] at hlog
  have hsub1 : (1 : ℝ) ≤ (n : ℝ) - m := by
    linarith [show (m : ℝ) + 1 ≤ n by exact_mod_cast (Nat.succ_le_of_lt hlt)]
  have h2 : (1 : ℝ) / N ≤ 1 - (m : ℝ) / n := by
    rw [one_sub_div hn_pos.ne']
    exact (div_le_div_of_nonneg_left zero_le_one hn_pos (Nat.cast_le.mpr hnN)).trans
      (div_le_div_of_nonneg_right hsub1 hn_pos.le)
  linarith

/-- **Montgomery–Vaughan mean-value theorem for character-twisted Dirichlet polynomials modulo $q$**
(Iwaniec–Kowalski 2004, Theorem 9.12). -/
theorem montgomery_vaughan_dirichletChar_mean_sq_bounds {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    (a : ℕ → ℂ) (T : ℝ) :
    |(∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) -
      2 * (q.totient : ℝ) * T * ∑ n ∈ (Icc 1 N).filter (Nat.Coprime · q), ‖a n‖ ^ 2| ≤
      2 * Real.pi * (q.totient : ℝ) * N *
        ∑ n ∈ (Icc 1 N).filter (Nat.Coprime · q), ‖a n‖ ^ 2 := by
  have hnez : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let S_u : (ZMod q)ˣ → Finset ℕ := fun u ↦ (Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = u)
  have hpt_parseval : ∀ t : ℝ, (∑ χ : DirichletCharacter ℂ q, ‖twistedDirichletPoly N a χ t‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖dirichletPoly (S_u u) a t‖ ^ 2 := fun t ↦ by
    let w : (ZMod q)ˣ → ℂ := fun u ↦ dirichletPoly (S_u u) a t
    have hchar_eq : ∀ χ : DirichletCharacter ℂ q,
        twistedDirichletPoly N a χ t = ∑ u : (ZMod q)ˣ, χ u * w u := fun χ ↦ by
      rw [twistedDirichletPoly_def, dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp hn).1)]
      dsimp only [w, S_u]
      simp_rw [dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp (mem_filter.mp hn).1).1),
        sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ ↦ ?_
      by_cases hn_unit : IsUnit (n : ZMod q)
      · rw [Fintype.sum_eq_single hn_unit.unit fun u hu ↦ mul_eq_zero_of_right _
            (ite_eq_right (fun h : (n : ZMod q) = u ↦ hu (Units.ext (h.symm.trans
              hn_unit.unit_spec)))),
          ite_eq_left hn_unit.unit_spec.symm, hn_unit.unit_spec]
        ring
      · rw [MulChar.map_nonunit χ hn_unit, mul_zero, zero_mul]
        symm
        exact sum_eq_zero fun u _ ↦ mul_eq_zero_of_right _
          (ite_eq_right (fun h : (n : ZMod q) = u ↦
            hn_unit ((congrArg IsUnit h.symm).mp u.isUnit)))
    simp_rw [hchar_eq]
    have hinv_sum : (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ u * w u‖ ^ 2) =
        ∑ ψ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, ψ⁻¹ u * w u‖ ^ 2 :=
      Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q))
        (fun χ ↦ ‖∑ u : (ZMod q)ˣ, χ u * w u‖ ^ 2) |>.symm.trans
        (Fintype.sum_congr _ _ fun _ ↦ by simp only [Equiv.inv_apply])
    rw [hinv_sum, dirichletChar_units_parseval w]
  have hint_eq : (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖twistedDirichletPoly N a χ t‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ∫ t in (-T)..T, ‖dirichletPoly (S_u u) a t‖ ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum fun χ _ ↦
      (show Continuous fun t : ℝ ↦ ‖twistedDirichletPoly N a χ t‖ ^ 2 from
        (continuous_twistedDirichletPoly N a χ).norm.pow 2).intervalIntegrable (-T) T]
    simp_rw [hpt_parseval]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable (-T) T]
  have hsum_Su : ∑ u : (ZMod q)ˣ, (∑ n ∈ S_u u, ‖a n‖ ^ 2) =
      ∑ n ∈ (Icc 1 N).filter (Nat.Coprime · q), ‖a n‖ ^ 2 := by
    simp_rw [S_u, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : Nat.Coprime n q
    · have hu := (ZMod.isUnit_iff_coprime n q).mpr hcop
      rw [ite_eq_left hcop, Fintype.sum_eq_single hu.unit fun u hne ↦
        ite_eq_right (fun h : (n : ZMod q) = u ↦ hne (Units.ext (h.symm.trans hu.unit_spec))),
        ite_eq_left hu.unit_spec.symm]
    · rw [ite_eq_right hcop]
      exact sum_eq_zero fun u _ ↦ ite_eq_right fun h : (n : ZMod q) = u ↦
        hcop ((ZMod.isUnit_iff_coprime n q).mp ((congrArg IsUnit h.symm).mp u.isUnit))
  have hspac_u : ∀ u : (ZMod q)ˣ,
      AnalyticNumberTheory.IsWellSpaced (fun x : S_u u ↦ Real.log x.1) ((1 : ℝ) / N) := fun u ↦
    ⟨by positivity, fun x y hxy ↦ nat_div_le_abs_log_sub_log (mem_filter.mp x.2).1
      (mem_filter.mp y.2).1 fun h ↦ hxy (Subtype.ext h)⟩
  rw [hint_eq, ← hsum_Su, show 2 * (q.totient : ℝ) * T * ∑ u : (ZMod q)ˣ, ∑ n ∈ S_u u, ‖a n‖ ^ 2 =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, (2 * T * ∑ n ∈ S_u u, ‖a n‖ ^ 2) by
        rw [← mul_sum]
        ring,
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q.totient), ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun u _ ↦ dirichletPoly_mean_sq_hilbert_bounds (S_u u)
      (fun n hn ↦ (mem_Icc.mp (mem_filter.mp hn).1).1) (hspac_u u) a T))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [← mul_sum, div_div_eq_mul_div, div_one]
  ring

private noncomputable def homUnitsEquivAddChar (G : Type*) [CommGroup G] :
    (G →* ℂˣ) ≃ AddChar (Additive G) ℂ where
  toFun χ :=
    { toFun := fun x ↦ (χ (Additive.toMul x) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by simp [toMul_add, map_mul] }
  invFun ψ :=
    { toFun := fun g ↦ Units.mk0 (ψ (Additive.ofMul g)) fun h0 ↦ zero_ne_one <| by
        have h1 : ψ (Additive.ofMul g) * ψ (Additive.ofMul g⁻¹) = 1 := by
          rw [← AddChar.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one,
            AddChar.map_zero_eq_one]
        rwa [h0, zero_mul] at h1
      map_one' := Units.ext (by simp)
      map_mul' := fun _ _ ↦ Units.ext (by simp [ofMul_mul, AddChar.map_add_eq_mul]) }
  left_inv _ := MonoidHom.ext fun _ ↦ Units.ext rfl
  right_inv _ := by
    ext
    rfl

/-- **Montgomery–Vaughan Hilbert asymptotic mean-square formula for number-field ray-class
characters**. -/
theorem rayClass_hybrid_mean_sq_bounds {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) {N : ℕ} (hN : 1 ≤ N)
    (hS : ∀ I ∈ S, 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ N)
    (b : Ideal (𝓞 K) → ℂ) (T : ℝ) :
    |(∑ᶠ χ : RayClassCharacter 𝔪, ∫ t in (-T)..T, ‖rayClassDirichletPoly 𝔪 S b χ t‖ ^ 2) -
      2 * (Nat.card (RayClassGroup 𝔪) : ℝ) * T *
        ∑ᶠ c : RayClassGroup 𝔪, ∑ n ∈ Icc 1 N, ‖rayClassNormCoeff 𝔪 S b c n‖ ^ 2| ≤
      2 * Real.pi * (Nat.card (RayClassGroup 𝔪) : ℝ) * N *
        ∑ᶠ c : RayClassGroup 𝔪, ∑ n ∈ Icc 1 N, ‖rayClassNormCoeff 𝔪 S b c n‖ ^ 2 := by
  classical
  let G := RayClassGroup 𝔪
  have hfinG : Fintype G := Fintype.ofFinite G
  have hfinA : Fintype (Additive G) := Fintype.ofFinite (Additive G)
  have hfinChar : Fintype (RayClassCharacter 𝔪) :=
    Fintype.ofEquiv (AddChar (Additive G) ℂ) (homUnitsEquivAddChar G).symm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp_rw [finsum_eq_sum_of_fintype]
  have hpt : ∀ t : ℝ, (∑ χ : RayClassCharacter 𝔪, ‖rayClassDirichletPoly 𝔪 S b χ t‖ ^ 2) =
      (Nat.card G : ℝ) * ∑ c : G, ‖dirichletPoly (Icc 1 N) (rayClassNormCoeff 𝔪 S b c) t‖ ^ 2 :=
    fun t ↦ by
      simpa only [finsum_eq_sum_of_fintype] using rayClassDirichletPoly_char_parseval 𝔪 S hS b t
  have hint_eq : (∑ χ : RayClassCharacter 𝔪,
        ∫ t in (-T)..T, ‖rayClassDirichletPoly 𝔪 S b χ t‖ ^ 2) =
      (Nat.card G : ℝ) * ∑ c : G,
        ∫ t in (-T)..T, ‖dirichletPoly (Icc 1 N) (rayClassNormCoeff 𝔪 S b c) t‖ ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum fun χ _ ↦
      (show Continuous fun t : ℝ ↦ ‖rayClassDirichletPoly 𝔪 S b χ t‖ ^ 2 from
        (continuous_rayClassDirichletPoly 𝔪 S b χ).norm.pow 2).intervalIntegrable (-T) T]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun c _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        ‖dirichletPoly (Icc 1 N) (rayClassNormCoeff 𝔪 S b c) t‖ ^ 2).intervalIntegrable (-T) T]
  have hspac : AnalyticNumberTheory.IsWellSpaced (fun x : Icc 1 N ↦ Real.log x.1) ((1 : ℝ) / N) :=
    ⟨by positivity, fun x y hxy ↦ nat_div_le_abs_log_sub_log x.2 y.2 fun h ↦ hxy (Subtype.ext h)⟩
  rw [hint_eq, show 2 * (Nat.card G : ℝ) * T *
        ∑ c : G, ∑ n ∈ Icc 1 N, ‖rayClassNormCoeff 𝔪 S b c n‖ ^ 2 =
      (Nat.card G : ℝ) * ∑ c : G,
        (2 * T * ∑ n ∈ Icc 1 N, ‖rayClassNormCoeff 𝔪 S b c n‖ ^ 2) by
          rw [← mul_sum]
          ring,
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun c _ ↦ dirichletPoly_mean_sq_hilbert_bounds (Icc 1 N)
      (fun n hn ↦ (mem_Icc.mp hn).1) hspac (rayClassNormCoeff 𝔪 S b c) T))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [← mul_sum, div_div_eq_mul_div, div_one]
  ring

/-! ### Continuous multiplicative & additive logarithmic windows and Sinc–Plancherel identity -/

/-- Multiplicative logarithmic-window sum $\sum_{1 \le n \le N,\, x < n \le x e^\delta} c_n$. -/
noncomputable def mulLogWindowSum (N : ℕ) (c : ℕ → ℂ) (δ x : ℝ) : ℂ :=
  ∑ n ∈ (Icc 1 N).filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ), c n

/-- Definitional equality for `LargeSieve.mulLogWindowSum`. -/
theorem mulLogWindowSum_def (N : ℕ) (c : ℕ → ℂ) (δ x : ℝ) :
    mulLogWindowSum N c δ x =
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ), c n := rfl

/-- At length $N = 0$, `LargeSieve.mulLogWindowSum` vanishes. -/
@[scoped simp]
theorem mulLogWindowSum_zero_len (c : ℕ → ℂ) (δ x : ℝ) : mulLogWindowSum 0 c δ x = 0 := by
  simp [mulLogWindowSum_def]

/-- For the zero coefficient sequence, `LargeSieve.mulLogWindowSum` vanishes. -/
@[scoped simp]
theorem mulLogWindowSum_zero_coeff (N : ℕ) (δ x : ℝ) : mulLogWindowSum N 0 δ x = 0 := by
  simp [mulLogWindowSum_def]

/-- Character-twisted multiplicative logarithmic-window sum. -/
noncomputable def charMulLogWindowSum (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (δ x : ℝ) : ℂ :=
  mulLogWindowSum N (fun n ↦ a n * χ (n : ZMod q)) δ x

/-- Definitional equality for `LargeSieve.charMulLogWindowSum`. -/
theorem charMulLogWindowSum_def (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (δ x : ℝ) :
    charMulLogWindowSum N a χ δ x = mulLogWindowSum N (fun n ↦ a n * χ (n : ZMod q)) δ x := rfl

/-- At length $N = 0$, `LargeSieve.charMulLogWindowSum` vanishes. -/
@[scoped simp]
theorem charMulLogWindowSum_zero_len (a : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (δ x : ℝ) : charMulLogWindowSum 0 a χ δ x = 0 := by simp [charMulLogWindowSum_def]

/-- For the zero coefficient sequence, `LargeSieve.charMulLogWindowSum` vanishes. -/
@[scoped simp]
theorem charMulLogWindowSum_zero_coeff (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (δ x : ℝ) : charMulLogWindowSum N 0 χ δ x = 0 := by
  simp [charMulLogWindowSum_def, mulLogWindowSum_def]

/-- Additive logarithmic-coordinate window sum
$\sum_{n=1}^N \mathbf{1}_{[\log n - \delta, \log n)}(u)\,c_n$. -/
noncomputable def addLogWindowSum (N : ℕ) (c : ℕ → ℂ) (δ u : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, Set.indicator (Set.Ico (Real.log n - δ) (Real.log n)) (fun _ ↦ c n) u

/-- Definitional equality for `LargeSieve.addLogWindowSum`. -/
theorem addLogWindowSum_def (N : ℕ) (c : ℕ → ℂ) (δ u : ℝ) :
    addLogWindowSum N c δ u =
      ∑ n ∈ Icc 1 N, Set.indicator (Set.Ico (Real.log n - δ) (Real.log n)) (fun _ ↦ c n) u := rfl

/-- At length $N = 0$, `LargeSieve.addLogWindowSum` vanishes. -/
@[scoped simp]
theorem addLogWindowSum_zero_len (c : ℕ → ℂ) (δ u : ℝ) :
    addLogWindowSum 0 c δ u = 0 := by simp [addLogWindowSum_def]

/-- For the zero coefficient sequence, `LargeSieve.addLogWindowSum` vanishes. -/
@[scoped simp]
theorem addLogWindowSum_zero_coeff (N : ℕ) (δ u : ℝ) :
    addLogWindowSum N 0 δ u = 0 := by simp [addLogWindowSum_def]

/-- Exponential coordinate relation $W_\delta^{\mathrm{add}}(u, c) = W_\delta(e^u, c)$. -/
theorem addLogWindowSum_eq_mulLogWindowSum_exp (N : ℕ) (c : ℕ → ℂ) (δ u : ℝ) :
    addLogWindowSum N c δ u = mulLogWindowSum N c δ (Real.exp u) := by
  rw [addLogWindowSum_def, mulLogWindowSum_def]
  simp_rw [Set.indicator_apply]
  rw [← sum_filter]
  refine sum_congr (ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, Set.mem_Ico, and_congr_right_iff]
  intro hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  rw [← Real.exp_add, ← Real.lt_log_iff_exp_lt hn_pos, ← Real.log_le_iff_le_exp hn_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩

private lemma memLp_two_addLogWindowSum (N : ℕ) (c : ℕ → ℂ) (δ : ℝ) :
    MemLp (addLogWindowSum N c δ) 2 volume :=
  memLp_finsetSum (Icc 1 N) fun n _ ↦ memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet
    (c n) (Or.inr (Real.volume_Ico ▸ ENNReal.ofReal_ne_top))

private lemma integrable_addLogWindowSum (N : ℕ) (c : ℕ → ℂ) (δ : ℝ) :
    Integrable (addLogWindowSum N c δ) volume :=
  integrable_finsetSum (Icc 1 N) fun _ _ ↦ (integrableOn_const
    (hs := Real.volume_Ico ▸ ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ico

/-- Integrability on $(0, \infty)$ of $\|W_\delta(x, c)\|^2 / x$. -/
theorem integrableOn_mulLogWindowSum_sq_div (N : ℕ) (c : ℕ → ℂ) (δ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ‖mulLogWindowSum N c δ x‖ ^ 2 / x) (Set.Ioi 0) volume := by
  have h₂ := memLp_two_addLogWindowSum N c δ
  have hsq : Integrable (fun u : ℝ ↦ ‖addLogWindowSum N c δ u‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  rw [← integrable_comp_exp (fun x : ℝ ↦ ‖mulLogWindowSum N c δ x‖ ^ 2 / x)]
  refine hsq.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  change ‖addLogWindowSum N c δ u‖ ^ 2 = Real.exp u * (‖mulLogWindowSum N c δ (Real.exp u)‖ ^ 2 /
    Real.exp u)
  rw [mul_div_cancel₀ _ (Real.exp_pos u).ne', addLogWindowSum_eq_mulLogWindowSum_exp]

/-- **Haar change-of-variables identity on $(0, \infty)$**. -/
theorem setIntegral_Ioi_mulLogWindowSum_eq_addLogWindowSum (N : ℕ) (c : ℕ → ℂ) (δ : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), ‖mulLogWindowSum N c δ x‖ ^ 2 / x) =
      ∫ u : ℝ, ‖addLogWindowSum N c δ u‖ ^ 2 := by
  rw [← integral_comp_exp (fun x : ℝ ↦ ‖mulLogWindowSum N c δ x‖ ^ 2 / x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  change Real.exp u * (‖mulLogWindowSum N c δ (Real.exp u)‖ ^ 2 / Real.exp u) =
    ‖addLogWindowSum N c δ u‖ ^ 2
  rw [mul_div_cancel₀ _ (Real.exp_pos u).ne', addLogWindowSum_eq_mulLogWindowSum_exp]

/-- **Haar change-of-variables identity on $[X_1, X_2] \subseteq (0, \infty)$**. -/
theorem intervalIntegral_mulLogWindowSum_eq_addLogWindowSum (N : ℕ) (c : ℕ → ℂ) (δ : ℝ)
    {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (hX : X₁ ≤ X₂) :
    (∫ x in X₁..X₂, ‖mulLogWindowSum N c δ x‖ ^ 2 / x) =
      ∫ u in Real.log X₁..Real.log X₂, ‖addLogWindowSum N c δ u‖ ^ 2 := by
  let g : ℝ → ℝ := Set.indicator (Set.Ioc X₁ X₂) (fun x ↦ ‖mulLogWindowSum N c δ x‖ ^ 2 / x)
  have hlhs : (∫ x in X₁..X₂, ‖mulLogWindowSum N c δ x‖ ^ 2 / x) = ∫ x in Set.Ioi 0, g x := by
    rw [intervalIntegral.integral_of_le hX]
    dsimp [g]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr fun _ hx ↦ hX₁.trans (Set.mem_Ioc.mp hx).1]
  have hrhs : (∫ u in Real.log X₁..Real.log X₂, ‖addLogWindowSum N c δ u‖ ^ 2) =
      ∫ u : ℝ, Real.exp u • g (Real.exp u) := by
    rw [intervalIntegral.integral_of_le (Real.log_le_log hX₁ hX),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hmem : u ∈ Set.Ioc (Real.log X₁) (Real.log X₂) ↔ Real.exp u ∈ Set.Ioc X₁ X₂ := by
      rw [Set.mem_Ioc, Set.mem_Ioc, Real.log_lt_iff_lt_exp hX₁,
        Real.le_log_iff_exp_le (hX₁.trans_le hX)]
    change Set.indicator (Set.Ioc (Real.log X₁) (Real.log X₂)) _ u = Real.exp u * g (Real.exp u)
    dsimp [g]
    by_cases hu : u ∈ Set.Ioc (Real.log X₁) (Real.log X₂)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mp hu),
        mul_div_cancel₀ _ (Real.exp_pos u).ne', addLogWindowSum_eq_mulLogWindowSum_exp]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mpr hu), mul_zero]
  rw [hlhs, hrhs, integral_comp_exp g]

private lemma lpNorm_two_sq_eq_integral_lw {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private lemma intervalIntegral_exp_I_mul_eq_sinc {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    (∫ t in (-T)..T, Complex.exp ((Complex.I * (ω : ℂ)) * t)) =
      ((2 * T : ℝ) : ℂ) * (Real.sinc (T * ω) : ℂ) := by
  by_cases hω : ω = 0
  · subst hω
    simp
    ring
  · have hc_ne : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    rw [integral_exp_mul_complex hc_ne]
    have hdiff : Complex.exp (Complex.I * (ω : ℂ) * T) -
        Complex.exp (Complex.I * (ω : ℂ) * ((-T : ℝ) : ℂ)) =
        2 * Complex.I * Real.sin (T * ω) := by
      rw [show Complex.I * (ω : ℂ) * (T : ℂ) = ↑(T * ω) * Complex.I by
          push_cast
          ring,
        show Complex.I * (ω : ℂ) * ((-T : ℝ) : ℂ) = ↑(-(T * ω)) * Complex.I by
          push_cast
          ring, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hdiff, Real.sinc_of_ne_zero (mul_ne_zero hT.ne' hω)]
    push_cast
    field_simp [hT.ne', hω, Complex.I_ne_zero]

private lemma fourier_indicator_Ico_delta_eq (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (c : ℂ) (ξ : ℝ) :
    (∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) •
        Set.indicator (Set.Ico (a - δ) a) (fun _ ↦ c) u) =
      c * (δ : ℂ) * (Real.sinc (Real.pi * δ * ξ) : ℂ) *
        Complex.exp (Complex.I * ↑(Real.pi * δ * ξ)) *
        Complex.exp (-2 * Real.pi * Complex.I * a * ξ) := by
  have hind : (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) •
      Set.indicator (Set.Ico (a - δ) a) (fun _ ↦ c) u) = Set.indicator (Set.Ico (a - δ) a)
        (fun u ↦ c * Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I)) := funext fun u ↦ by
    by_cases hu : u ∈ Set.Ico (a - δ) a
    · rw [smul_eq_mul, Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_comm]
    · rw [smul_eq_mul, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (sub_le_self a hδ.le)]
  let m : ℝ := a - δ / 2
  let r : ℝ := δ / 2
  have hadd : a = r + m := by ring
  rw [show a - δ = -r + m by ring, hadd, ← intervalIntegral.integral_comp_add_right]
  have hexp_split : ∀ s : ℝ, c * Complex.exp (↑(-2 * Real.pi * (s + m) * ξ) * Complex.I) =
      (c * Complex.exp (Complex.I * ↑(Real.pi * δ * ξ)) *
        Complex.exp (-2 * Real.pi * Complex.I * a * ξ)) *
        Complex.exp ((Complex.I * ↑(-2 * Real.pi * ξ)) * s) := fun s ↦ by
    rw [mul_assoc (c * _), ← Complex.exp_add, mul_assoc c, ← Complex.exp_add]
    congr 2
    dsimp [m, r]
    push_cast
    ring
  simp_rw [hexp_split, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_exp_I_mul_eq_sinc (half_pos hδ) (-2 * Real.pi * ξ), show 2 * r = δ by ring,
    show r * (-2 * Real.pi * ξ) = -(Real.pi * δ * ξ) by
      dsimp [r]
      ring, Real.sinc_neg, ← hadd]
  ring

private lemma fourier_addLogWindowSum_norm_sq (N : ℕ) (c : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ‖𝓕 (addLogWindowSum N c δ) (t / (2 * Real.pi))‖ ^ 2 =
      δ ^ 2 * (Real.sinc (δ * t / 2) ^ 2 * ‖dirichletPoly (Icc 1 N) c t‖ ^ 2) := by
  let ξ : ℝ := t / (2 * Real.pi)
  have hF : 𝓕 (addLogWindowSum N c δ) ξ = (δ : ℂ) * (Real.sinc (Real.pi * δ * ξ) : ℂ) *
      Complex.exp (Complex.I * ↑(Real.pi * δ * ξ)) *
      ∑ n ∈ Icc 1 N, c n * Complex.exp (-2 * Real.pi * Complex.I * Real.log n * ξ) := by
    rw [Real.fourier_real_eq_integral_exp_smul, show
      (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • addLogWindowSum N c δ v) =
        fun v ↦ ∑ n ∈ Icc 1 N, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
          Set.indicator (Set.Ico (Real.log n - δ) (Real.log n)) (fun _ ↦ c n) v from
      funext fun v ↦ by simp [addLogWindowSum_def, mul_sum],
      MeasureTheory.integral_finsetSum (Icc 1 N) fun n _ ↦ ?_]
    · simp_rw [fourier_indicator_Ico_delta_eq _ hδ _ ξ]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    · exact ((integrableOn_const (hs := Real.volume_Ico ▸ ENNReal.ofReal_ne_top)
        ).integrable_indicator measurableSet_Ico).bdd_smul 1
        (by fun_prop : Continuous _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  rw [show t / (2 * Real.pi) = ξ from rfl, hF, show Real.pi * δ * ξ = δ * t / 2 by
    dsimp [ξ]
    field_simp [Real.pi_ne_zero]]
  have hpoly : (∑ n ∈ Icc 1 N, c n * Complex.exp (-2 * Real.pi * Complex.I * Real.log n * ξ)) =
      dirichletPoly (Icc 1 N) c t := by
    rw [dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp hn).1)]
    refine sum_congr rfl fun n _ ↦ ?_
    congr 2
    dsimp [ξ]
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hpoly, norm_mul, norm_mul, norm_mul, show ‖Complex.exp (Complex.I * ↑(δ * t / 2))‖ = 1 by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hδ.le, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, mul_assoc]

/-- Integrability over $\mathbb{R}$ of $\mathrm{sinc}(\delta t / 2)^2
\|D([1, N], c, t)\|^2$ for $\delta > 0$. -/
theorem integrable_sinc_sq_mul_dirichletPoly_sq (N : ℕ) (c : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable
      (fun t : ℝ ↦ Real.sinc (δ * t / 2) ^ 2 * ‖dirichletPoly (Icc 1 N) c t‖ ^ 2) volume := by
  have hF₂ := (integrable_addLogWindowSum N c δ).memLp_fourier_two
    (memLp_two_addLogWindowSum N c δ)
  have hcomp := ((memLp_two_iff_integrable_sq_norm hF₂.aestronglyMeasurable).mp hF₂).comp_div
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hcongr := hcomp.congr
    (Filter.Eventually.of_forall (fourier_addLogWindowSum_norm_sq N c hδ))
  exact (hcongr.const_mul (δ ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun _ ↦
    inv_mul_cancel_left₀ (pow_ne_zero 2 hδ.ne') _)

/-- **Exact $L^2(\mathbb{R})$ Sinc–Plancherel identity for continuous logarithmic windows**. -/
theorem setIntegral_Ioi_mulLogWindowSum_eq_sinc_plancherel (N : ℕ) (c : ℕ → ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in Set.Ioi (0 : ℝ), ‖mulLogWindowSum N c δ x‖ ^ 2 / x) =
      (δ ^ 2 / (2 * Real.pi)) *
        ∫ t : ℝ, Real.sinc (δ * t / 2) ^ 2 * ‖dirichletPoly (Icc 1 N) c t‖ ^ 2 := by
  let H : ℝ → ℂ := addLogWindowSum N c δ
  have hH₁ : Integrable H volume := integrable_addLogWindowSum N c δ
  have hH₂ : MemLp H 2 volume := memLp_two_addLogWindowSum N c δ
  have hF₂ : MemLp (𝓕 H) 2 volume := hH₁.memLp_fourier_two hH₂
  have hplanch : ∫ ξ : ℝ, ‖𝓕 H ξ‖ ^ 2 = ∫ u : ℝ, ‖H u‖ ^ 2 := by
    rw [← lpNorm_two_sq_eq_integral_lw hF₂, ← lpNorm_two_sq_eq_integral_lw hH₂,
      ← toReal_eLpNorm, ← toReal_eLpNorm, hH₁.eLpNorm_fourier_two_eq hH₂]
  rw [setIntegral_Ioi_mulLogWindowSum_eq_addLogWindowSum, ← hplanch]
  have hdiv := MeasureTheory.Measure.integral_comp_div (fun ξ : ℝ ↦ ‖𝓕 H ξ‖ ^ 2) (2 * Real.pi)
  rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul,
    integral_congr_ae (Filter.Eventually.of_forall (fourier_addLogWindowSum_norm_sq N c hδ)),
    MeasureTheory.integral_const_mul] at hdiv
  calc (∫ ξ : ℝ, ‖𝓕 H ξ‖ ^ 2) = (2 * Real.pi)⁻¹ * (2 * Real.pi * ∫ ξ : ℝ, ‖𝓕 H ξ‖ ^ 2) := by
        field_simp [Real.pi_ne_zero]
    _ = (δ ^ 2 / (2 * Real.pi)) *
          ∫ t : ℝ, Real.sinc (δ * t / 2) ^ 2 * ‖dirichletPoly (Icc 1 N) c t‖ ^ 2 := by
        rw [← hdiv]
        ring

/-! ### Gallagher–Montgomery–Vaughan logarithmic-window variance theorems -/

private lemma sum_Icc_one_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / max (K : ℝ) 1 := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · rw [show Icc 1 1 = {1} by decide, sum_singleton]
      norm_num
    · have hins : Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) := ext fun _ ↦ by
        simp only [mem_Icc, mem_insert]
        omega
      rw [hins, sum_insert (by simp : K + 1 ∉ Icc 1 K)]
      rw [max_eq_left (by exact_mod_cast hK_pos : (1 : ℝ) ≤ K)] at ih
      push_cast
      rw [max_eq_left (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK_pos] :
        (1 : ℝ) ≤ (K : ℝ) + 1)]
      have hKr_pos : (0 : ℝ) < K := by positivity
      have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hstep : (1 : ℝ) / ((K : ℝ) + 1) ^ 2 ≤ 1 / (K : ℝ) - 1 / ((K : ℝ) + 1) := by
        rw [div_sub_div _ _ hKr_pos.ne' hK1_pos.ne', one_mul, mul_one, add_sub_cancel_left]
        exact div_le_div_of_nonneg_left zero_le_one (mul_pos hKr_pos hK1_pos) (by nlinarith)
      linarith

private lemma intervalIntegral_split_shells {G : ℝ → ℝ} (hG_cont : Continuous G) (T : ℝ) (K : ℕ) :
    (∫ t in (-(((K + 1 : ℕ) : ℝ) * T))..(((K + 1 : ℕ) : ℝ) * T), G t) =
      (∫ t in (-T)..T, G t) + ∑ k ∈ Icc 1 K,
        ((∫ t in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), G t) +
          (∫ t in (-(((k + 1 : ℕ) : ℝ) * T))..(-((k : ℝ) * T)), G t)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hint : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b ↦
      hG_cont.intervalIntegrable a b
    have hins : Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) := ext fun _ ↦ by
      simp only [mem_Icc, mem_insert]
      omega
    rw [hins, sum_insert (by simp : K + 1 ∉ Icc 1 K)]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-(((K + 1 + 1 : ℕ) : ℝ) * T)) (-(((K + 1 : ℕ) : ℝ) * T)))
      (hint (-(((K + 1 : ℕ) : ℝ) * T)) (((K + 1 + 1 : ℕ) : ℝ) * T))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-(((K + 1 : ℕ) : ℝ) * T)) (((K + 1 : ℕ) : ℝ) * T))
      (hint (((K + 1 : ℕ) : ℝ) * T) (((K + 1 + 1 : ℕ) : ℝ) * T))
    rw [← hsplit1, ← hsplit2, ih]
    ring

private lemma sinc_sq_le_four_div_sq {δ T t : ℝ} {k : ℕ} (hδ : 0 < δ) (hT : 0 < T)
    (hk : 1 ≤ k) (ht : (k : ℝ) * T ≤ |t|) :
    Real.sinc (δ * t / 2) ^ 2 ≤ 4 / (δ ^ 2 * T ^ 2 * (k : ℝ) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have harg_lb : (k : ℝ) * T * δ / 2 ≤ |δ * t / 2| := by
    rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (zero_lt_two' ℝ)]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ht hδ.le).trans_eq (by ring)) zero_le_two
  have harg_pos : 0 < |δ * t / 2| := lt_of_lt_of_le (by positivity) harg_lb
  rw [Real.sinc_of_ne_zero (abs_pos.mp harg_pos), div_pow, ← sq_abs (δ * t / 2)]
  have hsin_le1 : Real.sin (δ * t / 2) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2).trans_eq (one_pow 2)
  calc Real.sin (δ * t / 2) ^ 2 / |δ * t / 2| ^ 2
      ≤ 1 / |δ * t / 2| ^ 2 := div_le_div_of_nonneg_right hsin_le1 (sq_nonneg _)
    _ ≤ 1 / ((k : ℝ) * T * δ / 2) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ (by positivity) harg_lb 2)
    _ = 4 / (δ ^ 2 * T ^ 2 * (k : ℝ) ^ 2) := by ring

private lemma setIntegral_Ioi_sq_div_nonneg (f : ℝ → ℂ) :
    0 ≤ ∫ x in Set.Ioi (0 : ℝ), ‖f x‖ ^ 2 / x :=
  setIntegral_nonneg measurableSet_Ioi fun _ hx ↦ div_nonneg (sq_nonneg _) (Set.mem_Ioi.mp hx).le

/-- **Two-parameter $(T, \delta)$ Plancherel–Gallagher hybrid truncation theorem**. -/
theorem gallagher_logWindow_hybrid_truncation_le {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a : ℕ → ℂ)
    {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q,
        (∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x) ≤
      Real.pi * (δ ^ 2 * ((Q : ℝ) ^ 2 * T + N) + 8 * (Q : ℝ) ^ 2 / T + 16 * (N : ℝ) / T ^ 2) *
        ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  let E : ℝ := ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2
  let S_wt : ℝ → ℝ := fun t ↦ ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
    ∑ χ ∈ primitiveFinset ℂ q, ‖twistedDirichletPoly N a χ t‖ ^ 2
  let G : ℝ → ℝ := fun t ↦ Real.sinc (δ * t / 2) ^ 2 * S_wt t
  have hS_nn : ∀ t : ℝ, 0 ≤ S_wt t := fun _ ↦
    sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS_cont : Continuous S_wt :=
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun χ _ ↦ (continuous_twistedDirichletPoly N a χ).norm.pow 2)
  have hG_cont : Continuous G :=
    ((continuous_pow 2).comp (Real.continuous_sinc.comp (by fun_prop))).mul hS_cont
  have hG_sum : G = fun t ↦ ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q,
        Real.sinc (δ * t / 2) ^ 2 * ‖twistedDirichletPoly N a χ t‖ ^ 2 := funext fun t ↦ by
    dsimp [G, S_wt]
    rw [mul_sum]
    refine sum_congr rfl fun _ _ ↦ ?_
    rw [← mul_assoc, mul_comm (Real.sinc _ ^ 2), mul_assoc, mul_sum]
  have hG_int : Integrable G volume := by
    rw [hG_sum]
    exact integrable_finsetSum _ fun q _ ↦ (integrable_finsetSum _ fun χ _ ↦
      integrable_sinc_sq_mul_dirichletPoly_sq N (fun n ↦ a n * χ (n : ZMod q)) hδ).const_mul _
  have hlhs_eq : (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ primitiveFinset ℂ q,
          (∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x)) =
      (δ ^ 2 / (2 * Real.pi)) * ∫ t : ℝ, G t := by
    simp_rw [charMulLogWindowSum_def, setIntegral_Ioi_mulLogWindowSum_eq_sinc_plancherel _ _ hδ,
      ← twistedDirichletPoly_def]
    have hpull : (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ primitiveFinset ℂ q, (δ ^ 2 / (2 * Real.pi)) *
            ∫ t : ℝ, Real.sinc (δ * t / 2) ^ 2 * ‖twistedDirichletPoly N a χ t‖ ^ 2) =
        (δ ^ 2 / (2 * Real.pi)) * ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ primitiveFinset ℂ q,
            ∫ t : ℝ, Real.sinc (δ * t / 2) ^ 2 * ‖twistedDirichletPoly N a χ t‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun _ _ ↦ ?_
      rw [← mul_sum, ← mul_assoc, mul_comm ((_ : ℝ) / _), mul_assoc]
    rw [hpull]
    congr 1
    rw [hG_sum, MeasureTheory.integral_finsetSum _ fun q _ ↦ (integrable_finsetSum _ fun χ _ ↦
      integrable_sinc_sq_mul_dirichletPoly_sq N (fun n ↦ a n * χ (n : ZMod q)) hδ).const_mul _]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun χ _ ↦
      integrable_sinc_sq_mul_dirichletPoly_sq N (fun n ↦ a n * χ (n : ZMod q)) hδ]
  have hS_int_swap : ∀ a₀ b₀ : ℝ, (∫ t in a₀..b₀, S_wt t) =
      ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ primitiveFinset ℂ q, ∫ t in a₀..b₀, ‖twistedDirichletPoly N a χ t‖ ^ 2 :=
    fun a₀ b₀ ↦ by
      dsimp [S_wt]
      rw [intervalIntegral.integral_finsetSum fun (q : ℕ) _ ↦
        (show Continuous fun t : ℝ ↦ ((q : ℝ) / q.totient) *
          ∑ χ ∈ primitiveFinset ℂ q, ‖twistedDirichletPoly N a χ t‖ ^ 2 from
          continuous_const.mul (continuous_finsetSum _ fun χ _ ↦
            (continuous_twistedDirichletPoly N a χ).norm.pow 2)).intervalIntegrable a₀ b₀]
      refine sum_congr rfl fun _ _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun χ _ ↦
        (show Continuous fun t : ℝ ↦ ‖twistedDirichletPoly N a χ t‖ ^ 2 from
          (continuous_twistedDirichletPoly N a χ).norm.pow 2).intervalIntegrable a₀ b₀]
  have hshell_piece : ∀ {k : ℕ}, 1 ≤ k → ∀ {a₀ b₀ : ℝ}, b₀ - a₀ = T →
      (∀ t ∈ Set.Icc a₀ b₀, (k : ℝ) * T ≤ |t|) → (∫ t in a₀..b₀, G t) ≤
        (4 / (δ ^ 2 * T ^ 2 * (k : ℝ) ^ 2)) * (Real.pi ^ 2 * ((Q : ℝ) ^ 2 * T + 2 * N) * E) := by
    intro k hk1 a₀ b₀ hlen htle
    have hab : a₀ ≤ b₀ := by linarith
    let ck : ℝ := 4 / (δ ^ 2 * T ^ 2 * (k : ℝ) ^ 2)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (hG_cont.intervalIntegrable _ _)
      ((hS_cont.const_mul ck).intervalIntegrable _ _) fun t ht ↦
        mul_le_mul_of_nonneg_right (sinc_sq_le_four_div_sq hδ hT hk1 (htle t ht)) (hS_nn t)
    rw [intervalIntegral.integral_const_mul, hS_int_swap] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      ((gallagher_hybrid_large_sieve_Icc hQ N a hab).trans_eq (by rw [hlen])) (by positivity))
  let B_tot : ℝ := (2 * Real.pi ^ 2 * ((Q : ℝ) ^ 2 * T + N) +
    (16 * Real.pi ^ 2 / (δ ^ 2 * T ^ 2)) * ((Q : ℝ) ^ 2 * T + 2 * N)) * E
  have hK_le : ∀ K : ℕ,
      (∫ t in (-(((K + 1 : ℕ) : ℝ) * T))..(((K + 1 : ℕ) : ℝ) * T), G t) ≤ B_tot := fun K ↦ by
    rw [intervalIntegral_split_shells hG_cont T K]
    have hcore : (∫ t in (-T)..T, G t) ≤ 2 * Real.pi ^ 2 * ((Q : ℝ) ^ 2 * T + N) * E := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
        (hG_cont.intervalIntegrable (-T) T)
        (hS_cont.intervalIntegrable (-T) T) fun t _ ↦ by
          have hs1 : Real.sinc (δ * t / 2) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) 2).trans_eq (one_pow 2)
          exact (mul_le_mul_of_nonneg_right hs1 (hS_nn t)).trans_eq (one_mul _)
      exact hm.trans ((hS_int_swap (-T) T).le.trans
        (gallagher_hybrid_large_sieve_weighted hQ N a hT.le))
    have hshell : ∀ k ∈ Icc 1 K,
        (∫ t in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), G t) +
          (∫ t in (-(((k + 1 : ℕ) : ℝ) * T))..(-((k : ℝ) * T)), G t) ≤
        ((8 * Real.pi ^ 2 / (δ ^ 2 * T ^ 2)) * ((Q : ℝ) ^ 2 * T + 2 * N) * E) *
          ((1 : ℝ) / (k : ℝ) ^ 2) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hp := hshell_piece hk1 (show ((k + 1 : ℕ) : ℝ) * T - (k : ℝ) * T = T by
        push_cast
        ring) fun t ht ↦ (Set.mem_Icc.mp ht).1.trans (le_abs_self t)
      have hn := hshell_piece hk1 (show -((k : ℝ) * T) - -(((k + 1 : ℕ) : ℝ) * T) = T by
        push_cast
        ring) fun t ht ↦ (by linarith [(Set.mem_Icc.mp ht).2] : (k : ℝ) * T ≤ -t).trans
          (neg_le_abs t)
      exact (add_le_add hp hn).trans_eq (by ring)
    have hsum_shells : ∑ k ∈ Icc 1 K,
          ((∫ t in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), G t) +
            (∫ t in (-(((k + 1 : ℕ) : ℝ) * T))..(-((k : ℝ) * T)), G t)) ≤
        (16 * Real.pi ^ 2 / (δ ^ 2 * T ^ 2)) * ((Q : ℝ) ^ 2 * T + 2 * N) * E := by
      calc _ ≤ ((8 * Real.pi ^ 2 / (δ ^ 2 * T ^ 2)) * ((Q : ℝ) ^ 2 * T + 2 * N) * E) *
              ∑ k ∈ Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 := by
            rw [mul_sum]
            exact sum_le_sum hshell
        _ ≤ ((8 * Real.pi ^ 2 / (δ ^ 2 * T ^ 2)) * ((Q : ℝ) ^ 2 * T + 2 * N) * E) * 2 :=
            mul_le_mul_of_nonneg_left
              ((sum_Icc_one_inv_sq_le_two K).trans (sub_le_self _ (by positivity)))
              (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ = _ := by ring
    dsimp [B_tot]
    linarith
  have hb_top : Filter.Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) * T) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)).atTop_mul_const hT
  have hG_tot : (∫ t : ℝ, G t) ≤ B_tot := le_of_tendsto'
    (MeasureTheory.intervalIntegral_tendsto_integral hG_int
      (Filter.tendsto_neg_atTop_atBot.comp hb_top) hb_top) hK_le
  rw [hlhs_eq]
  refine (mul_le_mul_of_nonneg_left hG_tot (by positivity)).trans_eq ?_
  dsimp [B_tot, E]
  field_simp [Real.pi_ne_zero, hδ.ne', hT.ne']
  ring

/-- **Gallagher–Montgomery–Vaughan logarithmic-window variance on $(0, \infty)$ (weighted)**. -/
theorem gallagher_logWindow_hybrid_variance_Ioi {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a : ℕ → ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q,
        (∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x) ≤
      17 * Real.pi * (δ * (Q : ℝ) ^ 2 + δ ^ 2 * N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  refine (gallagher_logWindow_hybrid_truncation_le hQ N a hδ (inv_pos.mpr hδ)).trans
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [show δ ^ 2 * ((Q : ℝ) ^ 2 * δ⁻¹ + N) + 8 * (Q : ℝ) ^ 2 / δ⁻¹ + 16 * (N : ℝ) / (δ⁻¹) ^ 2 =
    9 * δ * (Q : ℝ) ^ 2 + 17 * δ ^ 2 * N by
      field_simp [hδ.ne']
      ring]
  calc Real.pi * (9 * δ * (Q : ℝ) ^ 2 + 17 * δ ^ 2 * N)
      ≤ Real.pi * (17 * (δ * (Q : ℝ) ^ 2 + δ ^ 2 * N)) := mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (Q : ℝ), Nat.cast_nonneg (α := ℝ) N]) Real.pi_pos.le
    _ = 17 * Real.pi * (δ * (Q : ℝ) ^ 2 + δ ^ 2 * N) := by ring

/-- **Unweighted Gallagher–Montgomery–Vaughan logarithmic-window variance on $(0, \infty)$**. -/
theorem gallagher_logWindow_hybrid_variance_Ioi_unweighted {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (a : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
        (∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x) ≤
      17 * Real.pi * (δ * (Q : ℝ) ^ 2 + δ ^ 2 * N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  refine (sum_le_sum fun q hq ↦ ?_).trans (gallagher_logWindow_hybrid_variance_Ioi hQ N a hδ)
  have h1_le : (1 : ℝ) ≤ (q : ℝ) / q.totient :=
    (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1))).mpr
      (Nat.cast_le.mpr (Nat.totient_le q))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le
    (sum_nonneg fun _ _ ↦ setIntegral_Ioi_sq_div_nonneg _)

/-- **Localized dyadic $[X, 2 X]$ Gallagher–Montgomery–Vaughan logarithmic-window variance**. -/
theorem gallagher_logWindow_hybrid_variance_dyadic {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a : ℕ → ℂ)
    {δ X : ℝ} (hδ : 0 < δ) (hX : 0 < X) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q,
        (∫ x in X..(2 * X), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x) ≤
      17 * Real.pi * (δ * (Q : ℝ) ^ 2 + δ ^ 2 * (min N ⌊2 * X * Real.exp δ⌋₊ : ℕ)) *
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ ↦ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X * Real.exp δ),
          ‖a n‖ ^ 2 := by
  let N' : ℕ := min N ⌊2 * X * Real.exp δ⌋₊
  let a' : ℕ → ℂ := fun n ↦ if X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X * Real.exp δ then a n else 0
  have hwin_eq : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}, x ∈ Set.uIoc X (2 * X) →
      charMulLogWindowSum N a χ δ x = charMulLogWindowSum N' a' χ δ x := by
    intro q χ x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rcases Set.mem_Ioc.mp hx with ⟨hx1, hx2⟩
    rw [charMulLogWindowSum_def, charMulLogWindowSum_def, mulLogWindowSum_def, mulLogWindowSum_def]
    have hset : (Icc 1 N).filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ) =
        (Icc 1 N').filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ) := ext fun n ↦ by
      simp only [mem_filter, mem_Icc, N', le_min_iff,
        Nat.le_floor_iff (by positivity : 0 ≤ 2 * X * Real.exp δ)]
      exact ⟨fun ⟨⟨h1, hN⟩, hlt, hle⟩ ↦
          ⟨⟨h1, hN, hle.trans (mul_le_mul_of_nonneg_right hx2 (Real.exp_pos δ).le)⟩, hlt, hle⟩,
        fun ⟨⟨h1, hN, _⟩, hlt, hle⟩ ↦ ⟨⟨h1, hN⟩, hlt, hle⟩⟩
    rw [hset]
    refine sum_congr rfl fun n hn ↦ ?_
    rcases (mem_filter.mp hn).2 with ⟨hlt, hle⟩
    simp [a', hx1.trans hlt, hle.trans (mul_le_mul_of_nonneg_right hx2 (Real.exp_pos δ).le)]
  have hint_le : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      (∫ x in X..(2 * X), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x) ≤
        ∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N' a' χ δ x‖ ^ 2 / x := fun {q} χ ↦ by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
        rw [hwin_eq χ hx]), intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set
      (integrableOn_mulLogWindowSum_sq_div N' (fun n ↦ a' n * χ (n : ZMod q)) δ)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦
        div_nonneg (sq_nonneg _) (Set.mem_Ioi.mp hx).le)
      (Filter.Eventually.of_forall fun _ hx ↦ hX.trans (Set.mem_Ioc.mp hx).1)
  have henergy : ∑ n ∈ Icc 1 N', ‖a' n‖ ^ 2 =
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ ↦ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X * Real.exp δ),
        ‖a n‖ ^ 2 := by
    dsimp [a']
    rw [show (∑ n ∈ Icc 1 N',
          ‖if X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X * Real.exp δ then a n else 0‖ ^ 2) =
        ∑ n ∈ (Icc 1 N').filter (fun n : ℕ ↦ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X * Real.exp δ),
          ‖a n‖ ^ 2 by
      rw [sum_filter]
      refine sum_congr rfl fun n _ ↦ ?_
      split_ifs
      · rfl
      · simp]
    refine sum_congr (ext fun n ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_filter, mem_Icc, N', le_min_iff,
      Nat.le_floor_iff (by positivity : 0 ≤ 2 * X * Real.exp δ)]
    exact ⟨fun ⟨⟨h1, hN, _⟩, hlt, hle⟩ ↦ ⟨⟨h1, hN⟩, hlt, hle⟩,
      fun ⟨⟨h1, hN⟩, hlt, hle⟩ ↦ ⟨⟨h1, hN, hle⟩, hlt, hle⟩⟩
  refine (sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun χ _ ↦ hint_le χ) (by positivity)).trans ?_
  exact (gallagher_logWindow_hybrid_variance_Ioi hQ N' a' hδ).trans_eq (by rw [henergy])

/-- **Unweighted dyadic $[X, 2 X]$ Gallagher–Montgomery–Vaughan logarithmic-window variance**. -/
theorem gallagher_logWindow_hybrid_variance_dyadic_unweighted {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ)
    (a : ℕ → ℂ) {δ X : ℝ} (hδ : 0 < δ) (hX : 0 < X) :
    ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
        (∫ x in X..(2 * X), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x) ≤
      17 * Real.pi * (δ * (Q : ℝ) ^ 2 + δ ^ 2 * N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  have h1 : ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
        (∫ x in X..(2 * X), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x) ≤
      ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) * ∑ χ ∈ primitiveFinset ℂ q,
        (∫ x in X..(2 * X), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x) := by
    refine sum_le_sum fun q hq ↦ ?_
    have h1_le : (1 : ℝ) ≤ (q : ℝ) / q.totient :=
      (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1))).mpr
        (Nat.cast_le.mpr (Nat.totient_le q))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (sum_nonneg fun _ _ ↦ by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_nonneg measurableSet_Ioc fun _ hx ↦
        div_nonneg (sq_nonneg _) (hX.trans (Set.mem_Ioc.mp hx).1).le)
  refine (h1.trans (gallagher_logWindow_hybrid_variance_dyadic hQ N a hδ hX)).trans ?_
  have hmin : ((min N ⌊2 * X * Real.exp δ⌋₊ : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (min_le_left _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

/-! ### Bandlimited sinc-smoothed windows and number-field ray-class window variance -/

/-- Bandlimited sinc-smoothed logarithmic window sum
$\sum_{n=1}^N c_n \mathrm{sinc}(T (u - \log n))$. -/
noncomputable def sincSmoothedWindowSum (N : ℕ) (c : ℕ → ℂ) (T u : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, c n * (Real.sinc (T * (u - Real.log n)) : ℂ)

/-- Definitional equality for `LargeSieve.sincSmoothedWindowSum`. -/
theorem sincSmoothedWindowSum_def (N : ℕ) (c : ℕ → ℂ) (T u : ℝ) :
    sincSmoothedWindowSum N c T u =
      ∑ n ∈ Icc 1 N, c n * (Real.sinc (T * (u - Real.log n)) : ℂ) := rfl

/-- At length $N = 0$, `LargeSieve.sincSmoothedWindowSum` vanishes. -/
@[scoped simp]
theorem sincSmoothedWindowSum_zero_len (c : ℕ → ℂ) (T u : ℝ) :
    sincSmoothedWindowSum 0 c T u = 0 := by simp [sincSmoothedWindowSum_def]

/-- Character-twisted bandlimited sinc-smoothed window sum. -/
noncomputable def charSincSmoothedWindowSum (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (T u : ℝ) : ℂ :=
  sincSmoothedWindowSum N (fun n ↦ a n * χ (n : ZMod q)) T u

/-- Definitional equality for `LargeSieve.charSincSmoothedWindowSum`. -/
theorem charSincSmoothedWindowSum_def (N : ℕ) (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (T u : ℝ) :
    charSincSmoothedWindowSum N a χ T u =
      sincSmoothedWindowSum N (fun n ↦ a n * χ (n : ZMod q)) T u := rfl

/-- At length $N = 0$, `LargeSieve.charSincSmoothedWindowSum` vanishes. -/
@[scoped simp]
theorem charSincSmoothedWindowSum_zero_len (a : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (T u : ℝ) :
    charSincSmoothedWindowSum 0 a χ T u = 0 := by simp [charSincSmoothedWindowSum_def]

/-- **Bandlimited Fourier integral representation of `sincSmoothedWindowSum`**. -/
theorem sincSmoothedWindowSum_eq_intervalIntegral (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (u : ℝ) :
    sincSmoothedWindowSum N c T u =
      ((1 / (2 * T) : ℝ) : ℂ) *
        ∫ t in (-T)..T, Complex.exp (Complex.I * u * t) * dirichletPoly (Icc 1 N) c t := by
  have hpt : ∀ t : ℝ, Complex.exp (Complex.I * u * t) * dirichletPoly (Icc 1 N) c t =
      ∑ n ∈ Icc 1 N, c n * Complex.exp ((Complex.I * ((u - Real.log n : ℝ) : ℂ)) * t) := fun t ↦ by
    rw [dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp hn).1), mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable (-T) T, sincSmoothedWindowSum_def, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_I_mul_eq_sinc hT (u - Real.log n)]
  push_cast
  field_simp [hT.ne']

/-- **Exact $L^2(\mathbb{R})$ Plancherel identity for `sincSmoothedWindowSum`**. -/
theorem integral_sincSmoothedWindowSum_sq_eq (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun u : ℝ ↦ ‖sincSmoothedWindowSum N c T u‖ ^ 2) volume ∧
      (∫ u : ℝ, ‖sincSmoothedWindowSum N c T u‖ ^ 2) =
        (Real.pi / (2 * T ^ 2)) * ∫ t in (-T)..T, ‖dirichletPoly (Icc 1 N) c t‖ ^ 2 := by
  let D : ℝ → ℂ := dirichletPoly (Icc 1 N) c
  let P : ℝ → ℂ := Set.indicator (Set.Ioc (-T) T) D
  have hP₁ : Integrable P volume :=
    ((continuous_dirichletPoly (Icc 1 N) c).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  let M₀ : ℝ := ∑ n ∈ Icc 1 N, ‖c n‖
  have hD_bdd : ∀ t : ℝ, ‖D t‖ ≤ M₀ := fun t ↦ by
    dsimp [D, M₀]
    rw [dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp hn).1)]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, show -Complex.I * (Real.log n : ℂ) * (t : ℂ) =
      (((-Real.log n * t : ℝ) : ℂ) * Complex.I) by
        push_cast
        ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hP₂ : MemLp P 2 volume := by
    have hdom : MemLp (Set.indicator (Set.Ioc (-T) T) (fun _ : ℝ ↦ M₀)) 2 volume :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet M₀
        (Or.inr (Real.volume_Ioc ▸ ENNReal.ofReal_ne_top))
    refine hdom.mono' hP₁.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [P]
    by_cases ht : t ∈ Set.Ioc (-T) T
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      exact hD_bdd t
    · simp [ht]
  have hFP₂ : MemLp (𝓕 P) 2 volume := hP₁.memLp_fourier_two hP₂
  have hFP_sq : Integrable (fun ξ : ℝ ↦ ‖𝓕 P ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFP₂.aestronglyMeasurable).mp hFP₂
  have hplanch : ∫ ξ : ℝ, ‖𝓕 P ξ‖ ^ 2 = ∫ t in (-T)..T, ‖D t‖ ^ 2 := by
    rw [← lpNorm_two_sq_eq_integral_lw hFP₂, ← toReal_eLpNorm, hP₁.eLpNorm_fourier_two_eq hP₂,
      toReal_eLpNorm, lpNorm_two_sq_eq_integral_lw hP₂, intervalIntegral.integral_of_le
      (by linarith : -T ≤ T), ← MeasureTheory.integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp [P]
      by_cases ht : t ∈ Set.Ioc (-T) T
      · simp [ht]
      · simp [ht])
  have hFP_eval : ∀ u : ℝ, 𝓕 P (u / (-2 * Real.pi)) =
      ((2 * T : ℝ) : ℂ) * sincSmoothedWindowSum N c T u := fun u ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, sincSmoothedWindowSum_eq_intervalIntegral N c hT u]
    have hmul : ((2 * T : ℝ) : ℂ) * (((1 / (2 * T) : ℝ) : ℂ) *
        ∫ t in (-T)..T, Complex.exp (Complex.I * u * t) * D t) =
        ∫ t in (-T)..T, Complex.exp (Complex.I * u * t) * D t := by
      rw [← mul_assoc]
      push_cast
      field_simp [hT.ne']
    rw [hmul, intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    change Complex.exp _ * P t = Set.indicator (Set.Ioc (-T) T) _ t
    dsimp [P]
    by_cases ht : t ∈ Set.Ioc (-T) T
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      congr 2
      push_cast
      field_simp [Real.pi_ne_zero]
    · simp [ht]
  have hnorm_pt : ∀ u : ℝ, ‖𝓕 P (u / (-2 * Real.pi))‖ ^ 2 =
      4 * T ^ 2 * ‖sincSmoothedWindowSum N c T u‖ ^ 2 := fun u ↦ by
    rw [hFP_eval u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  have hcomp_int : Integrable (fun u : ℝ ↦ 4 * T ^ 2 * ‖sincSmoothedWindowSum N c T u‖ ^ 2)
      volume := (hFP_sq.comp_div (mul_ne_zero (by norm_num) Real.pi_ne_zero)).congr
    (Filter.Eventually.of_forall hnorm_pt)
  have hsinc_int : Integrable (fun u : ℝ ↦ ‖sincSmoothedWindowSum N c T u‖ ^ 2) volume :=
    (hcomp_int.const_mul (4 * T ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun _ ↦
      inv_mul_cancel_left₀ (by positivity : (4 * T ^ 2 : ℝ) ≠ 0) _)
  refine ⟨hsinc_int, ?_⟩
  have hdiv := MeasureTheory.Measure.integral_comp_div (fun ξ : ℝ ↦ ‖𝓕 P ξ‖ ^ 2) (-2 * Real.pi)
  rw [show (-2 : ℝ) * Real.pi = -(2 * Real.pi) by ring, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul, hplanch] at hdiv
  have hnorm_pt' : ∀ u : ℝ, ‖𝓕 P (u / -(2 * Real.pi))‖ ^ 2 =
      4 * T ^ 2 * ‖sincSmoothedWindowSum N c T u‖ ^ 2 := fun u ↦ by
    rw [show -(2 * Real.pi : ℝ) = -2 * Real.pi by ring]
    exact hnorm_pt u
  rw [integral_congr_ae (Filter.Eventually.of_forall hnorm_pt'),
    MeasureTheory.integral_const_mul] at hdiv
  calc (∫ u : ℝ, ‖sincSmoothedWindowSum N c T u‖ ^ 2)
      = (4 * T ^ 2)⁻¹ * (4 * T ^ 2 * ∫ u : ℝ, ‖sincSmoothedWindowSum N c T u‖ ^ 2) := by
          field_simp [hT.ne']
    _ = (Real.pi / (2 * T ^ 2)) * ∫ t in (-T)..T, ‖D t‖ ^ 2 := by
          rw [hdiv]
          field_simp [hT.ne']
          ring

/-- **Gallagher–Montgomery–Vaughan bandlimited sinc-smoothed second-moment theorem**. -/
theorem gallagher_sincSmoothed_hybrid_variance_le {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a : ℕ → ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ primitiveFinset ℂ q,
        (∫ u : ℝ, ‖charSincSmoothedWindowSum N a χ (1 / δ) u‖ ^ 2) ≤
      Real.pi ^ 3 * (δ * (Q : ℝ) ^ 2 + δ ^ 2 * N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  have h1δ : 0 < 1 / δ := one_div_pos.mpr hδ
  have hpt : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      (∫ u : ℝ, ‖charSincSmoothedWindowSum N a χ (1 / δ) u‖ ^ 2) =
        (Real.pi * δ ^ 2 / 2) *
          ∫ t in (-(1 / δ))..(1 / δ), ‖twistedDirichletPoly N a χ t‖ ^ 2 := fun χ ↦ by
    simp_rw [charSincSmoothedWindowSum_def, twistedDirichletPoly_def]
    rw [(integral_sincSmoothedWindowSum_sq_eq N _ h1δ).2]
    congr 1
    field_simp [hδ.ne']
  simp_rw [hpt]
  have hpull : ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) * ∑ χ ∈ primitiveFinset ℂ q,
        (Real.pi * δ ^ 2 / 2) *
          (∫ t in (-(1 / δ))..(1 / δ), ‖twistedDirichletPoly N a χ t‖ ^ 2) =
      (Real.pi * δ ^ 2 / 2) * ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ primitiveFinset ℂ q,
          (∫ t in (-(1 / δ))..(1 / δ), ‖twistedDirichletPoly N a χ t‖ ^ 2) := by
    rw [mul_sum]
    refine sum_congr rfl fun _ _ ↦ ?_
    rw [← mul_sum, ← mul_assoc, mul_comm ((_ : ℝ) / _), mul_assoc]
  rw [hpull]
  refine (mul_le_mul_of_nonneg_left
    (gallagher_hybrid_large_sieve_weighted hQ N a h1δ.le) (by positivity)).trans_eq ?_
  field_simp [hδ.ne']

/-- **Number-field ray-class multiplicative logarithmic-window sum**. -/
noncomputable def rayClassLogWindowSum {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) (b : Ideal (𝓞 K) → ℂ)
    (χ : RayClassCharacter 𝔪) (δ x : ℝ) : ℂ :=
  ∑ I ∈ S.filter (fun I ↦ x < (Ideal.absNorm I : ℝ) ∧ (Ideal.absNorm I : ℝ) ≤ x * Real.exp δ),
    b I * χ.toMultiplicativeIdealWeight I

/-- Definitional equality for `LargeSieve.rayClassLogWindowSum`. -/
theorem rayClassLogWindowSum_def {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) (b : Ideal (𝓞 K) → ℂ)
    (χ : RayClassCharacter 𝔪) (δ x : ℝ) :
    rayClassLogWindowSum 𝔪 S b χ δ x =
      ∑ I ∈ S.filter (fun I ↦ x < (Ideal.absNorm I : ℝ) ∧ (Ideal.absNorm I : ℝ) ≤ x * Real.exp δ),
        b I * χ.toMultiplicativeIdealWeight I := rfl

/-- Over the empty ideal set, `LargeSieve.rayClassLogWindowSum` vanishes. -/
@[scoped simp]
theorem rayClassLogWindowSum_empty {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (b : Ideal (𝓞 K) → ℂ) (χ : RayClassCharacter 𝔪) (δ x : ℝ) :
    rayClassLogWindowSum 𝔪 ∅ b χ δ x = 0 := by simp [rayClassLogWindowSum_def]

private lemma setIntegral_Ioi_charOne_le_sum_prim {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (b : ℕ → ℂ)
    (δ : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N b (1 : DirichletCharacter ℂ 1) δ x‖ ^ 2 / x) ≤
      ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
        ∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N b χ δ x‖ ^ 2 / x :=
  (single_le_sum (f := fun χ : DirichletCharacter ℂ 1 ↦
      ∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N b χ δ x‖ ^ 2 / x)
    (fun _ _ ↦ setIntegral_Ioi_sq_div_nonneg _)
    (mem_primitiveFinset_iff.mpr isPrimitive_one_level_one)).trans
    (single_le_sum (f := fun q : ℕ ↦ ∑ χ ∈ primitiveFinset ℂ q,
        ∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N b χ δ x‖ ^ 2 / x)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ setIntegral_Ioi_sq_div_nonneg _)
      (mem_Icc.mpr ⟨le_rfl, hQ⟩))

/-- **Gallagher–Montgomery–Vaughan logarithmic-window variance for number-field ray-class
characters**. -/
theorem rayClass_logWindow_variance_le {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) {N : ℕ}
    (hS : ∀ I ∈ S, 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ N)
    (b : Ideal (𝓞 K) → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (∑ᶠ χ : RayClassCharacter 𝔪,
        ∫ x in Set.Ioi (0 : ℝ), ‖rayClassLogWindowSum 𝔪 S b χ δ x‖ ^ 2 / x) ≤
      17 * Real.pi * (Nat.card (RayClassGroup 𝔪) : ℝ) * (δ + δ ^ 2 * N) *
        ∑ᶠ c : RayClassGroup 𝔪, ∑ n ∈ Icc 1 N, ‖rayClassNormCoeff 𝔪 S b c n‖ ^ 2 := by
  classical
  let G := RayClassGroup 𝔪
  have hfinG : Fintype G := Fintype.ofFinite G
  have hfinA : Fintype (Additive G) := Fintype.ofFinite (Additive G)
  have hfinChar : Fintype (RayClassCharacter 𝔪) :=
    Fintype.ofEquiv (AddChar (Additive G) ℂ) (homUnitsEquivAddChar G).symm
  let P_mem : Ideal (𝓞 K) → G → ℕ → Prop := fun I c n ↦
    ∃ hI : Ideal.IsPrimeTo I 𝔪.support,
      idealClass 𝔪 ⟨I, mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩ = c ∧ Ideal.absNorm I = n
  have hcoeff_sum : ∀ (S' : Finset (Ideal (𝓞 K))) (c : G) (n : ℕ),
      rayClassNormCoeff 𝔪 S' b c n = ∑ I ∈ S', if P_mem I c n then b I else 0 := fun S' c n ↦ by
    rw [rayClassNormCoeff_def, finsum_eq_sum_of_fintype,
      ← sum_subtype (univ.filter (fun x : S' ↦ P_mem x.1 c n)) (fun _ ↦ mem_filter.trans
        (and_iff_right (mem_univ _))) (fun x : S' ↦ b x.1),
      sum_filter, univ_eq_attach, sum_attach S' (fun I ↦ if P_mem I c n then b I else 0)]
  simp_rw [finsum_eq_sum_of_fintype]
  have hpt : ∀ x : ℝ, (∑ χ : RayClassCharacter 𝔪, ‖rayClassLogWindowSum 𝔪 S b χ δ x‖ ^ 2 / x) =
      (Nat.card G : ℝ) * ∑ c : G, ‖mulLogWindowSum N (rayClassNormCoeff 𝔪 S b c) δ x‖ ^ 2 / x :=
    fun x ↦ by
      let Sx := S.filter fun I ↦
        x < (Ideal.absNorm I : ℝ) ∧ (Ideal.absNorm I : ℝ) ≤ x * Real.exp δ
      have hSx : ∀ I ∈ Sx, 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ N := fun I hI ↦
        hS I (mem_filter.mp hI).1
      have hpoly0 : ∀ χ : RayClassCharacter 𝔪,
          rayClassLogWindowSum 𝔪 S b χ δ x = rayClassDirichletPoly 𝔪 Sx b χ 0 := fun χ ↦ by
        rw [rayClassLogWindowSum_def, rayClassDirichletPoly_def,
          filter_true_of_mem fun I hI ↦ (hSx I hI).1]
        exact sum_congr rfl fun _ _ ↦ by simp
      have hcoeff0 : ∀ c : G, dirichletPoly (Icc 1 N) (rayClassNormCoeff 𝔪 Sx b c) 0 =
          mulLogWindowSum N (rayClassNormCoeff 𝔪 S b c) δ x := fun c ↦ by
        rw [dirichletPoly_apply (fun n hn ↦ (mem_Icc.mp hn).1), mulLogWindowSum_def, sum_filter]
        refine sum_congr rfl fun n _ ↦ ?_
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        rw [hcoeff_sum Sx c n, hcoeff_sum S c n, sum_filter]
        by_cases hnx : x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ
        · rw [ite_eq_left hnx]
          exact sum_congr rfl fun I _ ↦ by
            by_cases hp : P_mem I c n
            · rw [ite_eq_left hp, ite_eq_left (hp.choose_spec.2 ▸ hnx)]
            · simp [hp]
        · rw [ite_eq_right hnx]
          exact sum_eq_zero fun I _ ↦ by
            by_cases hp : P_mem I c n
            · rw [ite_eq_right (hp.choose_spec.2 ▸ hnx)]
            · simp [hp]
      rw [← sum_div, ← sum_div, ← mul_div_assoc]
      congr 1
      simp_rw [hpoly0, ← hcoeff0]
      simpa only [finsum_eq_sum_of_fintype] using rayClassDirichletPoly_char_parseval 𝔪 Sx hSx b 0
  have hint_char : ∀ χ : RayClassCharacter 𝔪,
      IntegrableOn (fun x : ℝ ↦ ‖rayClassLogWindowSum 𝔪 S b χ δ x‖ ^ 2 / x) (Set.Ioi 0) volume :=
    fun χ ↦ by
      have h := integrableOn_norm_sum_cpow_window_sq_div S (ω := fun I ↦ (Ideal.absNorm I : ℝ))
        (fun I hIS ↦ Nat.cast_pos.mpr (hS I hIS).1)
        (fun I ↦ b I * χ.toMultiplicativeIdealWeight I) (1 / δ)
      rwa [one_div_one_div] at h
  have hsingle : ∀ c : G,
      (∫ x in Set.Ioi (0 : ℝ), ‖mulLogWindowSum N (rayClassNormCoeff 𝔪 S b c) δ x‖ ^ 2 / x) ≤
        17 * Real.pi * (δ + δ ^ 2 * N) *
          ∑ n ∈ Icc 1 N, ‖rayClassNormCoeff 𝔪 S b c n‖ ^ 2 := fun c ↦ by
    have hwin1 : ∀ x : ℝ, mulLogWindowSum N (rayClassNormCoeff 𝔪 S b c) δ x =
        charMulLogWindowSum N (rayClassNormCoeff 𝔪 S b c) (1 : DirichletCharacter ℂ 1) δ x :=
      fun x ↦ by
        rw [charMulLogWindowSum_def]
        congr 1
        ext n
        rw [Subsingleton.elim (n : ZMod 1) 1, map_one, mul_one]
    simp_rw [hwin1]
    exact (setIntegral_Ioi_charOne_le_sum_prim le_rfl N (rayClassNormCoeff 𝔪 S b c) δ).trans
      (by simpa using
        gallagher_logWindow_hybrid_variance_Ioi_unweighted le_rfl N (rayClassNormCoeff 𝔪 S b c) hδ)
  rw [← MeasureTheory.integral_finsetSum univ fun χ _ ↦ hint_char χ]
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum univ fun c _ ↦
    integrableOn_mulLogWindowSum_sq_div N (rayClassNormCoeff 𝔪 S b c) δ]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ hsingle c)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [← mul_sum]
  ring

/-- **Primitive number-field ray-class logarithmic-window variance bound**. -/
theorem primitive_rayClass_logWindow_variance_le {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (S : Finset (Ideal (𝓞 K))) {N : ℕ}
    (hS : ∀ I ∈ S, 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ N)
    (b : Ideal (𝓞 K) → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (∑ᶠ χ : {χ : RayClassCharacter 𝔪 // χ.IsPrimitive},
        ∫ x in Set.Ioi (0 : ℝ), ‖rayClassLogWindowSum 𝔪 S b χ.1 δ x‖ ^ 2 / x) ≤
      17 * Real.pi * (Nat.card (RayClassGroup 𝔪) : ℝ) * (δ + δ ^ 2 * N) *
        ∑ᶠ c : RayClassGroup 𝔪, ∑ n ∈ Icc 1 N, ‖rayClassNormCoeff 𝔪 S b c n‖ ^ 2 := by
  classical
  have hfinG : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  have hfinA : Fintype (Additive (RayClassGroup 𝔪)) := Fintype.ofFinite _
  have hfinChar : Fintype (RayClassCharacter 𝔪) :=
    Fintype.ofEquiv (AddChar (Additive (RayClassGroup 𝔪)) ℂ)
      (homUnitsEquivAddChar (RayClassGroup 𝔪)).symm
  refine le_trans ?_ (rayClass_logWindow_variance_le 𝔪 S hS b hδ)
  simp_rw [finsum_eq_sum_of_fintype]
  rw [← sum_image (f := fun χ : RayClassCharacter 𝔪 ↦
    ∫ x in Set.Ioi (0 : ℝ), ‖rayClassLogWindowSum 𝔪 S b χ δ x‖ ^ 2 / x)
    (g := Subtype.val) (fun _ _ _ _ h ↦ Subtype.ext h)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ setIntegral_Ioi_sq_div_nonneg _

/-! ### Sharpness and optimality witnesses in both the $\delta Q^2$ and $\delta^2 N$ regimes -/

private def deltaOneSeq : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0

private lemma sum_norm_sq_deltaOneSeq {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, ‖deltaOneSeq n‖ ^ 2 = 1 := by
  rw [sum_eq_single 1 (fun n _ hn ↦ by simp [deltaOneSeq, hn])
    (fun h ↦ absurd (mem_Icc.mpr ⟨le_rfl, hN⟩) h)]
  simp [deltaOneSeq]

private lemma single_one_Ico_setIntegral_eq {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in Set.Ico (Real.exp (-δ)) (1 : ℝ),
      ‖charMulLogWindowSum N deltaOneSeq χ δ x‖ ^ 2 / x) = δ := by
  have hnez : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  have ha_pos : 0 < Real.exp (-δ) := Real.exp_pos _
  have ha_le : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcongr : (∫ x in Set.Ico (Real.exp (-δ)) (1 : ℝ),
      ‖charMulLogWindowSum N deltaOneSeq χ δ x‖ ^ 2 / x) =
      ∫ x in Set.Ico (Real.exp (-δ)) (1 : ℝ), (1 : ℝ) / x :=
    setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
      rcases Set.mem_Ico.mp hx with ⟨hx_lo, hx_hi⟩
      have h1_le : (1 : ℝ) ≤ x * Real.exp δ :=
        (show (1 : ℝ) = Real.exp (-δ) * Real.exp δ by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]).trans_le
          (mul_le_mul_of_nonneg_right hx_lo (Real.exp_pos δ).le)
      have h1_mem : 1 ∈ (Icc 1 N).filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hN⟩, by exact_mod_cast hx_hi, by exact_mod_cast h1_le⟩
      have hval : charMulLogWindowSum N deltaOneSeq χ δ x = 1 := by
        rw [charMulLogWindowSum_def, mulLogWindowSum_def,
          sum_eq_single 1 (fun n _ hn ↦ by simp [deltaOneSeq, hn]) (fun h ↦ absurd h1_mem h)]
        simp [deltaOneSeq]
      rw [hval, norm_one, one_pow]
  rw [hcongr, MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha_le]
  simp_rw [one_div]
  rw [integral_inv_of_pos ha_pos one_pos,
    show (1 : ℝ) / Real.exp (-δ) = Real.exp δ by rw [Real.exp_neg, one_div, inv_inv], Real.log_exp]

private lemma single_one_setIntegral_Ioi_ge {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) {δ : ℝ} (hδ : 0 < δ) :
    δ ≤ ∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N deltaOneSeq χ δ x‖ ^ 2 / x := by
  have hsub := setIntegral_mono_set (s := Set.Ico (Real.exp (-δ)) (1 : ℝ)) (t := Set.Ioi (0 : ℝ))
    (integrableOn_mulLogWindowSum_sq_div N (fun n ↦ deltaOneSeq n * χ (n : ZMod q)) δ)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦
      div_nonneg (sq_nonneg _) (Set.mem_Ioi.mp hx).le)
    (Filter.Eventually.of_forall fun _ hx ↦ (Real.exp_pos (-δ)).trans_le (Set.mem_Ico.mp hx).1)
  exact (single_one_Ico_setIntegral_eq hN hq χ hδ).symm.trans_le hsub

private lemma delta_quad_le_sum_prim {Q : ℕ} (hQ : 1 ≤ Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 / 1000000 : ℝ) * (δ * (Q : ℝ) ^ 2) ≤
      ∑ q ∈ Icc 1 Q, ∑ _ ∈ primitiveFinset ℂ q, δ := by
  refine (by nlinarith [quad_le_sum_Icc_primitiveCard hQ] :
    (1 / 1000000 : ℝ) * (δ * (Q : ℝ) ^ 2) ≤ δ * ∑ q ∈ Icc 1 Q, (primitiveCard ℂ q : ℝ)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun q _ ↦ by
    rw [sum_const, card_primitiveFinset_eq_primitiveCard, nsmul_eq_mul, mul_comm]

/-- **Sharpness of the $\delta Q^2$ conductor regime on $(0, \infty)$**. -/
theorem gallagher_logWindow_sharpness_char_regime {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ → ℂ, (∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≠ 0) ∧
      (1 / 1000000 : ℝ) * (δ * (Q : ℝ) ^ 2) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≤
        ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
          ∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x := by
  refine ⟨deltaOneSeq, (sum_norm_sq_deltaOneSeq hN).symm ▸ one_ne_zero, ?_⟩
  rw [sum_norm_sq_deltaOneSeq hN, mul_one]
  exact (delta_quad_le_sum_prim hQ hδ.le).trans (sum_le_sum fun q hq ↦ sum_le_sum fun χ _ ↦
    single_one_setIntegral_Ioi_ge hN (mem_Icc.mp hq).1 χ hδ)

/-- **Sharpness of the $\delta Q^2$ conductor regime on a dyadic interval $[X, 2 X]$**. -/
theorem gallagher_logWindow_sharpness_char_regime_dyadic {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ Real.log 2) :
    ∃ a : ℕ → ℂ, (∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≠ 0) ∧
      (1 / 1000000 : ℝ) * (δ * (Q : ℝ) ^ 2) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≤
        ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
          ∫ x in (1 / 2 : ℝ)..(2 * (1 / 2 : ℝ)), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x := by
  refine ⟨deltaOneSeq, (sum_norm_sq_deltaOneSeq hN).symm ▸ one_ne_zero, ?_⟩
  rw [sum_norm_sq_deltaOneSeq hN, mul_one]
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-δ) :=
    (show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]).trans_le
      (Real.exp_le_exp.mpr (neg_le_neg hδ2))
  refine (delta_quad_le_sum_prim hQ hδ.le).trans (sum_le_sum fun q hq ↦ sum_le_sum fun χ _ ↦ ?_)
  rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_Ico_eq_integral_Ioc]
  have hint_Ico : IntegrableOn (fun x : ℝ ↦ ‖charMulLogWindowSum N deltaOneSeq χ δ x‖ ^ 2 / x)
      (Set.Ico (1 / 2 : ℝ) (2 * (1 / 2 : ℝ))) volume :=
    (integrableOn_mulLogWindowSum_sq_div N (fun n ↦ deltaOneSeq n * χ (n : ZMod q)) δ).mono_set
      fun _ hx ↦ lt_of_lt_of_le (by norm_num) (Set.mem_Ico.mp hx).1
  have hsub := setIntegral_mono_set (s := Set.Ico (Real.exp (-δ)) (1 : ℝ)) hint_Ico
    (ae_restrict_of_forall_mem measurableSet_Ico fun _ hx ↦
      div_nonneg (sq_nonneg _) (lt_of_lt_of_le (by norm_num) (Set.mem_Ico.mp hx).1).le)
    (Filter.Eventually.of_forall fun _ hx ↦ Set.mem_Ico.mpr
      ⟨hexp_ge.trans (Set.mem_Ico.mp hx).1, (Set.mem_Ico.mp hx).2.trans_le (by norm_num)⟩)
  exact (single_one_Ico_setIntegral_eq hN (mem_Icc.mp hq).1 χ hδ).symm.trans_le hsub

/-- **Sharpness of the $\delta^2 N$ polynomial-length regime**. -/
theorem gallagher_logWindow_sharpness_len_regime {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ → ℂ, (∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≠ 0) ∧
      (min δ (1 / 4) ^ 2 / 64) * (N : ℝ) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≤
        ∑ q ∈ Icc 1 Q, ∑ χ ∈ primitiveFinset ℂ q,
          ∫ x in Set.Ioi (0 : ℝ), ‖charMulLogWindowSum N a χ δ x‖ ^ 2 / x := by
  let η : ℝ := min δ (1 / 4)
  have hη_pos : 0 < η := lt_min hδ (by norm_num)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_q : η ≤ 1 / 4 := min_le_right _ _
  rcases le_or_gt (η * (N : ℝ)) 4 with hsmall | hlarge
  · refine ⟨deltaOneSeq, (sum_norm_sq_deltaOneSeq hN).symm ▸ one_ne_zero, ?_⟩
    rw [sum_norm_sq_deltaOneSeq hN, mul_one]
    exact ((by nlinarith : (η ^ 2 / 64) * (N : ℝ) ≤ δ).trans
      (single_one_setIntegral_Ioi_ge hN le_rfl (1 : DirichletCharacter ℂ 1) hδ)).trans
      (setIntegral_Ioi_charOne_le_sum_prim hQ N deltaOneSeq δ)
  · let a : ℕ → ℂ := fun _ ↦ 1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hnorm_sum : ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 = (N : ℝ) := by simp [a, Nat.card_Icc]
    refine ⟨a, hnorm_sum.symm ▸ hN_pos.ne', ?_⟩
    rw [hnorm_sum]
    let J : Set ℝ := Set.Ioc ((N : ℝ) / 2) (3 * (N : ℝ) / 4)
    have hJ_sub : J ⊆ Set.Ioi 0 := fun _ hx ↦
      (div_pos hN_pos zero_lt_two).trans (Set.mem_Ioc.mp hx).1
    have hpt_low : ∀ x ∈ J, (η ^ 2 * (N : ℝ) / 16) ≤
        ‖charMulLogWindowSum N a (1 : DirichletCharacter ℂ 1) δ x‖ ^ 2 / x := by
      intro x hx
      rcases Set.mem_Ioc.mp hx with ⟨hx_lo, hx_hi⟩
      have hx_pos : 0 < x := (div_pos hN_pos zero_lt_two).trans hx_lo
      have hwin_sub : Ioc ⌊x⌋₊ ⌊x * Real.exp η⌋₊ ⊆
          (Icc 1 N).filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ) := by
        intro n hn
        rcases mem_Ioc.mp hn with ⟨hn1, hn2⟩
        have hlt_x : x < n := (Nat.floor_lt hx_pos.le).mp hn1
        have hle_η : (n : ℝ) ≤ x * Real.exp η :=
          (Nat.cast_le.mpr hn2).trans (Nat.floor_le (by positivity))
        have hle_δ : (n : ℝ) ≤ x * Real.exp δ :=
          hle_η.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hη_le_δ) hx_pos.le)
        have hle_N : (n : ℝ) ≤ N := by
          have h1m : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
          have hx_le : x ≤ (N : ℝ) * Real.exp (-η) :=
            (hx_hi.trans (by nlinarith : 3 * (N : ℝ) / 4 ≤ (1 - η) * N)).trans
              ((mul_le_mul_of_nonneg_right h1m hN_pos.le).trans_eq (mul_comm _ _))
          exact hle_η.trans ((mul_le_mul_of_nonneg_right hx_le (Real.exp_pos η).le).trans_eq
            (by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]))
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.cast_le.mp hle_N⟩, hlt_x, hle_δ⟩
      have hval : ‖charMulLogWindowSum N a (1 : DirichletCharacter ℂ 1) δ x‖ =
          (((Icc 1 N).filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ)).card : ℝ) := by
        rw [charMulLogWindowSum_def, mulLogWindowSum_def]
        have h1 : ∀ n : ℕ, a n * (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := fun n ↦ by
          simp [a, Subsingleton.elim (n : ZMod 1) 1]
        simp_rw [h1, sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
      have hcard_ge : η * (N : ℝ) / 4 ≤
          (((Icc 1 N).filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ)).card : ℝ) := by
        have hc1 : ((Ioc ⌊x⌋₊ ⌊x * Real.exp η⌋₊).card : ℝ) ≤
            (((Icc 1 N).filter (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ)).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card hwin_sub)
        rw [Nat.card_Ioc] at hc1
        have hdiff_real : x * Real.exp η - x ≥ η * (N : ℝ) / 2 := by
          nlinarith [mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp η] : 1 + η ≤ Real.exp η) hx_pos.le]
        have hfl_hi := Nat.sub_one_lt_floor (x * Real.exp η)
        have hfl_lo := Nat.floor_le hx_pos.le
        have hlt_fl : ⌊x⌋₊ ≤ ⌊x * Real.exp η⌋₊ := by
          exact_mod_cast (by linarith : (⌊x⌋₊ : ℝ) ≤ (⌊x * Real.exp η⌋₊ : ℝ))
        rw [Nat.cast_sub hlt_fl] at hc1
        linarith
      rw [hval]
      calc η ^ 2 * (N : ℝ) / 16 = (η * (N : ℝ) / 4) ^ 2 / (N : ℝ) := by
            field_simp [hN_pos.ne']
            ring
        _ ≤ (η * (N : ℝ) / 4) ^ 2 / x :=
            div_le_div_of_nonneg_left (by positivity) hx_pos (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard_ge 2) hx_pos.le
    have hint_J : IntegrableOn
        (fun x : ℝ ↦ ‖charMulLogWindowSum N a (1 : DirichletCharacter ℂ 1) δ x‖ ^ 2 / x) J volume :=
      (integrableOn_mulLogWindowSum_sq_div N
        (fun n ↦ a n * (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) δ).mono_set hJ_sub
    have hconst_J : IntegrableOn (fun _ : ℝ ↦ η ^ 2 * (N : ℝ) / 16) J volume :=
      integrableOn_const (hs := by
        dsimp [J]
        exact Real.volume_Ioc ▸ ENNReal.ofReal_ne_top)
    have hm1 := MeasureTheory.setIntegral_mono_on hconst_J hint_J measurableSet_Ioc hpt_low
    have hm2 := setIntegral_mono_set
      (integrableOn_mulLogWindowSum_sq_div N
        (fun n ↦ a n * (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) δ)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦
        div_nonneg (sq_nonneg _) (Set.mem_Ioi.mp hx).le) (Filter.Eventually.of_forall hJ_sub)
    have hJ_eval : (∫ _ in J, (η ^ 2 * (N : ℝ) / 16)) = (η ^ 2 / 64) * (N : ℝ) * (N : ℝ) := by
      dsimp [J]
      rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    exact (hJ_eval.symm.trans_le (hm1.trans hm2)).trans
      (setIntegral_Ioi_charOne_le_sum_prim hQ N a δ)

end LargeSieve
