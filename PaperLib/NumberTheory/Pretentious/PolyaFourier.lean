module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import PaperLib.NumberTheory.DirichletCharacter.GaussSum
import PaperLib.NumberTheory.Pretentious.CharacterDistance
import PaperLib.NumberTheory.Pretentious.MinorArcs
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.PartialSum

/-!
# Pólya Fourier Expansion and Major/Minor Arc Dichotomy

Layer 3 Fourier-analytic infrastructure for incomplete Dirichlet character sums:
* Pólya Fourier expansion (`DirichletCharacter.polya_fourier_bound`) relating an incomplete
  character sum $\sum_{1 \le n \le t} \chi(n)$ for a primitive character $\chi \pmod q$ to
  a twisted harmonic exponential sum at frequency $t/q$.
* Major/minor arc dichotomy (`DirichletCharacter.fourier_sum_major_or_minor`) separating
  the Pólya Fourier sum into either a Montgomery–Vaughan minor-arc bound or a major-arc
  approximation at a reduced rational $a_0 / r_0$ with $r_0 < R_0$.

## Main declarations

* `DirichletCharacter.polya_fourier_bound`
* `DirichletCharacter.fourier_sum_major_or_minor`
-/

@[expose] public section

open scoped BigOperators

namespace DirichletCharacter

/-! ### Section 1: Pólya Fourier expansion -/

private lemma norm_exp_I_sub_one_sub_linear_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  let φ : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * ((u * θ : ℝ) : ℂ)) - 1 - Complex.I * ((u * θ : ℝ) : ℂ)
  have hderiv : ∀ u : ℝ, HasDerivAt φ
      ((Complex.exp (Complex.I * ((u * θ : ℝ) : ℂ)) - 1) * (Complex.I * (θ : ℂ))) u := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s * θ : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) u := by
      simpa [mul_assoc] using
        ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (θ : ℂ)).const_mul Complex.I
    exact (((Complex.hasDerivAt_exp _).comp u hlin).sub_const 1 |>.sub hlin).congr_deriv (by ring)
  have hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ u‖ ≤ θ ^ 2 := fun u hu ↦ by
    rw [(hderiv u).deriv, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsin : 2 * |Real.sin (u * θ / 2)| ≤ |θ| :=
      (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq
        (by rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring) |>.trans
        ((mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hu.1]; exact hu.2)
          (abs_nonneg θ)).trans_eq (one_mul _))
    exact (mul_le_mul_of_nonneg_right hsin (abs_nonneg θ)).trans_eq (by rw [← sq, sq_abs])
  simpa [φ] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hderiv u).differentiableAt) hbd (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)

private lemma norm_stdExp_div_sub_inv_le {z : ℝ} (hz0 : z ≠ 0) (hz_half : |z| < 1 / 2) :
    ‖CircleMethod.stdExp z / (CircleMethod.stdExp z - 1) -
      1 / (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))‖ ≤ 2 := by
  have hz_pos := abs_pos.mpr hz0
  have hdist : |z| ≤ Real.distInt z := by
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq z; rw [hm]
    rcases eq_or_ne m 0 with rfl | hm0; · simp
    have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    linarith [abs_sub_abs_le_abs_sub (m : ℝ) z, abs_sub_comm z (m : ℝ)]
  have hden1 : 4 * |z| ≤ ‖CircleMethod.stdExp z - 1‖ :=
    (mul_le_mul_of_nonneg_left hdist (by norm_num)).trans
      (CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one z)
  have hw_ne1 : CircleMethod.stdExp z - 1 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hden1; linarith
  have hw_ne0 := CircleMethod.stdExp_ne_zero z; have hz_c := Complex.ofReal_ne_zero.mpr hz0
  have h2piz_ne : (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, hz0]
  have halg : CircleMethod.stdExp z / (CircleMethod.stdExp z - 1) -
      1 / (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) = CircleMethod.stdExp z *
        ((CircleMethod.stdExp z)⁻¹ - 1 + 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) /
        ((CircleMethod.stdExp z - 1) * (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))) := by
    field_simp [hw_ne1, hw_ne0, h2piz_ne, hz_c]; ring
  have hnum : ‖(CircleMethod.stdExp z)⁻¹ - 1 + 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)‖ ≤
      (2 * Real.pi * z) ^ 2 := by
    rw [← CircleMethod.stdExp_neg, CircleMethod.stdExp_def, show
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-z : ℝ) : ℂ)) - 1 +
        2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) = Complex.exp (Complex.I *
        (((-2 * Real.pi * z : ℝ) : ℂ))) - 1 - Complex.I * (((-2 * Real.pi * z : ℝ) : ℂ)) by
      push_cast; ring_nf]
    exact (norm_exp_I_sub_one_sub_linear_le (-2 * Real.pi * z)).trans_eq (by ring)
  have hden2 : ‖2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)‖ = 2 * Real.pi * |z| := by
    simp [abs_of_pos Real.pi_pos]
  rw [halg, norm_div, norm_mul, CircleMethod.norm_stdExp, one_mul, norm_mul, hden2]
  have hsq : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  calc _ ≤ (2 * Real.pi * z) ^ 2 / ((4 * |z|) * (2 * Real.pi * |z|)) := div_le_div₀ (sq_nonneg _)
        hnum (by positivity) (mul_le_mul_of_nonneg_right hden1 (by positivity))
    _ = Real.pi / 2 := by field_simp [Real.pi_ne_zero, hz_pos.ne']; nlinarith [hsq]
    _ ≤ 2 := by linarith [Real.pi_lt_four]

private lemma gauss_pointwise_symm {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (n : ℕ) :
    χ n * gaussSum χ⁻¹ ZMod.stdAddChar = ∑ h ∈ Finset.Icc 1 ((q - 1) / 2),
      (χ⁻¹ h * CircleMethod.stdExp ((n : ℝ) * ((h : ℝ) / q)) +
        χ⁻¹ (-(h : ZMod q)) * CircleMethod.stdExp ((n : ℝ) * (-((h : ℝ) / q)))) := by
  have : Fact (1 < q) := ⟨by omega⟩; let e := ZMod.stdAddChar (N := q); let H := (q - 1) / 2
  have hgs := gaussSum_mulShift_of_isPrimitive e hχ.inv (n : ZMod q)
  rw [inv_inv] at hgs; rw [← hgs, gaussSum]
  let posImg : Finset (ZMod q) := (Finset.Icc 1 H).image (Nat.cast : ℕ → ZMod q)
  let negImg : Finset (ZMod q) := (Finset.Icc 1 H).image (fun h : ℕ ↦ -(h : ZMod q))
  have hinj_pos : Set.InjOn (Nat.cast : ℕ → ZMod q) (Finset.Icc 1 H) := fun a ha b hb hab ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    linarith [congrArg ZMod.val hab, ZMod.val_natCast_of_lt (a := a) (n := q) (by omega),
      ZMod.val_natCast_of_lt (a := b) (n := q) (by omega)]
  have hinj_neg : Set.InjOn (fun h : ℕ ↦ -(h : ZMod q)) (Finset.Icc 1 H) :=
    fun a ha b hb hab ↦ hinj_pos ha hb (neg_inj.mp hab)
  have hdisj : Disjoint posImg negImg := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, hb, hab⟩; rw [Finset.mem_Icc] at ha hb
    have h0 : ((a + b : ℕ) : ZMod q) = 0 := by
      push_cast; exact add_eq_zero_iff_eq_neg.mpr hab.symm
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0); omega
  have hrest : ∀ x : ZMod q, x ∉ posImg ∪ negImg → χ⁻¹ x * (e.mulShift (n : ZMod q)) x = 0 :=
    fun x hx ↦ by
      suffices hnon : ¬ IsUnit x by rw [MulChar.map_nonunit χ⁻¹ hnon, zero_mul]
      intro hu; have hval_lt := ZMod.val_lt x
      have hx0 : x.val ≠ 0 := fun h0 ↦ hu.ne_zero (ZMod.val_injective q (by simpa using h0))
      by_cases hle : x.val ≤ H
      · exact hx (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨x.val, Finset.mem_Icc.mpr ⟨by omega, hle⟩, ZMod.natCast_zmod_val x⟩))
      · by_cases hge : q - H ≤ x.val
        · refine hx (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨q - x.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩))
          rw [Nat.cast_sub hval_lt.le, CharP.cast_eq_zero, zero_sub, neg_neg,
            ZMod.natCast_zmod_val]
        · have hmid : q = 2 * x.val := by dsimp [H] at hle hge; omega
          have hcop := (ZMod.isUnit_iff_coprime x.val q).mp (by rwa [ZMod.natCast_zmod_val])
          have hx1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩; omega
  rw [← Finset.sum_subset (Finset.subset_univ (posImg ∪ negImg)) (fun x _ hx ↦ hrest x hx),
    Finset.sum_union hdisj, Finset.sum_image hinj_pos, Finset.sum_image hinj_neg,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_; simp only [AddChar.mulShift_apply]
  have he1 : e ((n : ZMod q) * (h : ZMod q)) = CircleMethod.stdExp ((n : ℝ) * ((h : ℝ) / q)) := by
    let m : ℤ := ((n * h : ℕ) : ℤ)
    rw [show ((n : ZMod q) * (h : ZMod q)) = (m : ZMod q) by dsimp [m]; push_cast; ring,
      ← CircleMethod.stdExp_div_eq_stdAddChar m]; dsimp [m]; congr 1; push_cast; ring
  have he2 : e ((n : ZMod q) * -(h : ZMod q)) =
      CircleMethod.stdExp ((n : ℝ) * (-((h : ℝ) / q))) := by
    let m : ℤ := -((n * h : ℕ) : ℤ)
    rw [show ((n : ZMod q) * -(h : ZMod q)) = (m : ZMod q) by dsimp [m]; push_cast; ring,
      ← CircleMethod.stdExp_div_eq_stdAddChar m]; dsimp [m]; congr 1; push_cast; ring
  rw [he1, he2]

private lemma norm_sum_stdExp_sub_inv_le (t : ℕ) (z : ℝ) (hz0 : z ≠ 0) (hzhalf : |z| < 1 / 2) :
    ‖(∑ n ∈ Finset.Icc 1 t, CircleMethod.stdExp ((n : ℝ) * z)) -
      (CircleMethod.stdExp ((t : ℝ) * z) - 1) / (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))‖ ≤ 4 := by
  have hdist : 0 < Real.distInt z := by
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq z; rw [hm]; exact abs_pos.mpr fun hsub ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · exact hz0 (by simpa using hsub)
      · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        rw [sub_eq_zero.mp hsub] at hzhalf; linarith
  have hw_ne1 : CircleMethod.stdExp z ≠ 1 := fun h1 ↦ by
    have := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one z
    rw [h1, sub_self, norm_zero] at this; linarith
  have hsum_eq : ∑ n ∈ Finset.Icc 1 t, CircleMethod.stdExp ((n : ℝ) * z) =
      CircleMethod.stdExp z / (CircleMethod.stdExp z - 1) *
        (CircleMethod.stdExp ((t : ℝ) * z) - 1) := by
    have himg : Finset.Icc 1 t = (Finset.range t).image (· + 1) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - 1, by omega, by omega⟩,
        fun ⟨a, ha, ha_eq⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    trans CircleMethod.stdExp z * ∑ k ∈ Finset.range t, (CircleMethod.stdExp z) ^ k
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add]; congr 1; push_cast; ring
    · rw [geom_sum_eq hw_ne1, CircleMethod.stdExp_nat_mul]; ring
  rw [hsum_eq, show (CircleMethod.stdExp ((t : ℝ) * z) - 1) /
      (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))) *
      (CircleMethod.stdExp ((t : ℝ) * z) - 1) by ring, ← sub_mul, norm_mul]
  have h2 : ‖CircleMethod.stdExp ((t : ℝ) * z) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [CircleMethod.norm_stdExp, norm_one]; norm_num)
  exact (mul_le_mul (norm_stdExp_div_sub_inv_le hz0 hzhalf) h2 (norm_nonneg _)
    zero_le_two).trans_eq (by norm_num)

/-- **Pólya Fourier expansion bound**: for every primitive Dirichlet character $\chi \pmod q$
with $q \ge 3$ and every cutoff $t \in \mathbb{N}$,
$$\Bigl\|\sum_{n=1}^t \chi(n)\Bigr\| \le \frac{\sqrt{q}}{2\pi} \Bigl\|\sum_{h=1}^q
\frac{\chi^{-1}(h)}{h} \bigl(e(ht/q) - \chi^{-1}(-1) e(-ht/q)\bigr)\Bigr\|
+ \frac{\sqrt{q}}{2\pi}\|1 - \chi^{-1}(-1)\|\Bigl\|\sum_{h=1}^q \frac{\chi(h)}{h}\Bigr\|
+ 6\sqrt{q}.$$ -/
theorem polya_fourier_bound {q : ℕ} (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (t : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 t, χ n‖ ≤ (Real.sqrt q / (2 * Real.pi)) *
        ‖∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
          (CircleMethod.stdExp ((h : ℝ) * ((t : ℝ) / q)) -
          χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * ((t : ℝ) / q))))‖ +
      (Real.sqrt q / (2 * Real.pi)) * ‖1 - χ⁻¹ (-1)‖ * ‖∑ h ∈ Finset.Icc 1 q, χ h / (h : ℂ)‖ +
      6 * Real.sqrt q := by
  have : NeZero q := ⟨by omega⟩; have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let e := ZMod.stdAddChar (N := q); let std := CircleMethod.stdExp
  have hg_norm : ‖gaussSum χ⁻¹ e‖ = Real.sqrt q :=
    hχ.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar q)
  let H := (q - 1) / 2; let α := (t : ℝ) / q
  let F : ℕ → ℂ := fun h ↦ (χ⁻¹ h / (h : ℂ)) *
    (std ((h : ℝ) * α) - 1 - χ⁻¹ (-1) * (std (-((h : ℝ) * α)) - 1))
  have hmain_H : ‖(∑ n ∈ Finset.Icc 1 t, χ n) * gaussSum χ⁻¹ e -
      ((q : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * ∑ h ∈ Finset.Icc 1 H, F h‖ ≤ 8 * H := by
    rw [Finset.sum_mul]; dsimp only [e]; simp_rw [gauss_pointwise_symm hq hχ]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (8 : ℝ)) fun h hh ↦ ?_).trans_eq
        (by rw [Finset.sum_const, show (Finset.Icc 1 H).card = H by rw [Nat.card_Icc]; omega,
          nsmul_eq_mul]; ring))
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
    have hz_pos : (h : ℝ) / q ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hq_pos.ne'
    have hz_half : |(h : ℝ) / q| < 1 / 2 := by
      rw [abs_of_pos (div_pos (Nat.cast_pos.mpr hh1) hq_pos), div_lt_div_iff₀ hq_pos two_pos]
      exact_mod_cast (by omega : h * 2 < 1 * q)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show -(h : ZMod q) = (-1 : ZMod q) * (h : ZMod q) by ring, map_mul]
    have hrew : (χ⁻¹ h * ∑ x ∈ Finset.Icc 1 t, std ((x : ℝ) * ((h : ℝ) / q)) +
        χ⁻¹ (-1) * χ⁻¹ h * ∑ x ∈ Finset.Icc 1 t, std ((x : ℝ) * (-((h : ℝ) / q)))) -
        (q : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * F h =
      χ⁻¹ h * ((∑ x ∈ Finset.Icc 1 t, std ((x : ℝ) * ((h : ℝ) / q))) -
          (std ((t : ℝ) * ((h : ℝ) / q)) - 1) /
            (2 * (Real.pi : ℂ) * Complex.I * (((h : ℝ) / q : ℝ) : ℂ))) +
      (χ⁻¹ (-1) * χ⁻¹ h) * ((∑ x ∈ Finset.Icc 1 t, std ((x : ℝ) * (-((h : ℝ) / q)))) -
          (std ((t : ℝ) * (-((h : ℝ) / q))) - 1) /
            (2 * (Real.pi : ℂ) * Complex.I * ((-((h : ℝ) / q) : ℝ) : ℂ))) := by
      dsimp only [F, α, std]
      simp_rw [show ∀ x : ℕ, (x : ℝ) * ((h : ℝ) / q) = (h : ℝ) * ((q : ℝ)⁻¹ * x) from
          fun _ ↦ by ring,
        show ∀ x : ℕ, (x : ℝ) * -((h : ℝ) / q) = -((h : ℝ) * ((q : ℝ)⁻¹ * x)) from
          fun _ ↦ by ring]
      push_cast; rw [show (h : ℝ) * ((t : ℝ) / q) = (h : ℝ) * ((q : ℝ)⁻¹ * t) by ring]
      field_simp [Nat.cast_ne_zero.mpr (by omega : q ≠ 0), Nat.cast_ne_zero.mpr (by omega : h ≠ 0),
        Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]; ring
    rw [hrew]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_mul]
    have hprod1 : ‖χ⁻¹ (-1)‖ * ‖χ⁻¹ h‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (χ⁻¹.norm_le_one (-1))).trans (χ⁻¹.norm_le_one h)
    linarith [mul_le_mul (χ⁻¹.norm_le_one h) (norm_sum_stdExp_sub_inv_le t _ hz_pos hz_half)
        (norm_nonneg _) zero_le_one,
      mul_le_mul hprod1 (norm_sum_stdExp_sub_inv_le t _ (neg_ne_zero.mpr hz_pos)
        (by rwa [abs_neg])) (norm_nonneg _) zero_le_one]
  have htail : ‖∑ h ∈ Finset.Icc (H + 1) q, F h‖ ≤ 8 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 4 / ((H + 1 : ℕ) : ℝ))
        fun h hh ↦ ?_).trans ?_)
    · dsimp only [F]; rw [norm_mul, norm_div, Complex.norm_natCast]
      have h1 : ‖std ((h : ℝ) * α) - 1 - χ⁻¹ (-1) * (std (-((h : ℝ) * α)) - 1)‖ ≤ 4 := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
        have b1 : ‖std ((h : ℝ) * α) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [CircleMethod.norm_stdExp, norm_one]; norm_num)
        have b2 : ‖std (-((h : ℝ) * α)) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [CircleMethod.norm_stdExp, norm_one]; norm_num)
        linarith [b1, mul_le_mul (χ⁻¹.norm_le_one (-1)) b2 (norm_nonneg _) zero_le_one]
      exact (mul_le_mul (div_le_div₀ zero_le_one (χ⁻¹.norm_le_one h) (by positivity)
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hh).1)) h1 (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
    · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hpos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by positivity
      calc ((q + 1 - (H + 1) : ℕ) : ℝ) * (4 / ((H + 1 : ℕ) : ℝ))
          ≤ 2 * ((H + 1 : ℕ) : ℝ) * (4 / ((H + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : q + 1 - (H + 1) ≤ 2 * (H + 1))) (by positivity)
        _ = 8 := by field_simp [hpos.ne']; ring
  have hsplit_F : ∑ h ∈ Finset.Icc 1 q, F h =
      (∑ h ∈ Finset.Icc 1 H, F h) + ∑ h ∈ Finset.Icc (H + 1) q, F h := by
    rw [show Finset.Icc 1 q = Finset.Icc 1 H ∪ Finset.Icc (H + 1) q by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
  set P : ℂ := (q : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)
  have hpref : ‖P‖ = (q : ℝ) / (2 * Real.pi) := by
    dsimp [P]; simp [abs_of_pos Real.pi_pos]
  have htot_q : ‖(∑ n ∈ Finset.Icc 1 t, χ n) * gaussSum χ⁻¹ e‖ ≤
      ((q : ℝ) / (2 * Real.pi)) * ‖∑ h ∈ Finset.Icc 1 q, F h‖ + 6 * q := by
    have h1 : (∑ n ∈ Finset.Icc 1 t, χ n) * gaussSum χ⁻¹ e = P * (∑ h ∈ Finset.Icc 1 q, F h) +
        (((∑ n ∈ Finset.Icc 1 t, χ n) * gaussSum χ⁻¹ e - P * ∑ h ∈ Finset.Icc 1 H, F h) -
          P * ∑ h ∈ Finset.Icc (H + 1) q, F h) := by rw [hsplit_F]; ring
    have herr : ‖((∑ n ∈ Finset.Icc 1 t, χ n) * gaussSum χ⁻¹ e - P * ∑ h ∈ Finset.Icc 1 H, F h) -
        P * ∑ h ∈ Finset.Icc (H + 1) q, F h‖ ≤ 8 * H + ((q : ℝ) / (2 * Real.pi)) * 8 :=
      (norm_sub_le _ _).trans (add_le_add hmain_H
        (by rw [norm_mul, hpref]; exact mul_le_mul_of_nonneg_left htail (by positivity)))
    have htail_q : ((q : ℝ) / (2 * Real.pi)) * 8 ≤ 2 * (q : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    have h8H_le : (8 : ℝ) * H ≤ 4 * (q : ℝ) := by exact_mod_cast (by omega : 8 * H ≤ 4 * q)
    rw [h1]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, hpref]; linarith
  have hF_norm : ‖∑ h ∈ Finset.Icc 1 q, F h‖ ≤
      ‖∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
        (std ((h : ℝ) * α) - χ⁻¹ (-1) * std (-((h : ℝ) * α)))‖ +
      ‖1 - χ⁻¹ (-1)‖ * ‖∑ h ∈ Finset.Icc 1 q, χ h / (h : ℂ)‖ := by
    have hF_decomp : ∑ h ∈ Finset.Icc 1 q, F h =
        (∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
          (std ((h : ℝ) * α) - χ⁻¹ (-1) * std (-((h : ℝ) * α)))) -
        (1 - χ⁻¹ (-1)) * starRingEnd ℂ (∑ h ∈ Finset.Icc 1 q, χ h / (h : ℂ)) := by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by
        rw [map_div₀, ← inv_apply_eq_conj χ, Complex.conj_natCast]; dsimp only [F]; ring
    rw [hF_decomp]; refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_conj]
  have hsqrt_pos := Real.sqrt_pos.mpr hq_pos; rw [norm_mul, hg_norm] at htot_q
  have hdiv_sqrt : (q : ℝ) / Real.sqrt q = Real.sqrt q := by
    nth_rw 1 [← Real.mul_self_sqrt hq_pos.le]; exact mul_div_cancel_right₀ _ hsqrt_pos.ne'
  refine ((le_div_iff₀ hsqrt_pos).mpr (htot_q.trans (add_le_add
    (mul_le_mul_of_nonneg_left hF_norm (div_nonneg hq_pos.le (by positivity))) le_rfl))).trans_eq ?_
  dsimp only [α, std]; rw [add_div, mul_add, add_div, mul_div_right_comm, mul_div_right_comm,
    show (q : ℝ) / (2 * Real.pi) / Real.sqrt q = Real.sqrt q / (2 * Real.pi) by
      rw [div_right_comm, hdiv_sqrt],
    show 6 * (q : ℝ) / Real.sqrt q = 6 * Real.sqrt q by rw [mul_div_assoc, hdiv_sqrt], mul_assoc]

/-! ### Section 2: Major/minor arc dichotomy for the Pólya Fourier sum -/

private lemma sum_Icc_inv_sub_le_log_div {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ h ∈ Finset.Icc (N + 1) M, (1 : ℝ) / h ≤ Real.log ((M : ℝ) / N) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc (N + 1) (k + 1) = insert (k + 1) (Finset.Icc (N + 1) k) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne', show (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 =
      -(1 / ((k + 1 : ℕ) : ℝ)) by push_cast; field_simp [hk1_pos.ne']; ring] at hlog
    rw [hIcc, Finset.sum_insert (by simp), Real.log_div hk1_pos.ne' hN_pos.ne']
    rw [Real.log_div hk_pos.ne' hN_pos.ne'] at ih; linarith

private lemma norm_stdExp_sub_stdExp_le (x y : ℝ) :
    ‖CircleMethod.stdExp x - CircleMethod.stdExp y‖ ≤ 2 * Real.pi * |x - y| := by
  have hrew : CircleMethod.stdExp x - CircleMethod.stdExp y =
      CircleMethod.stdExp y * (CircleMethod.stdExp (x - y) - 1) := by
    rw [mul_sub, mul_one, ← CircleMethod.stdExp_add, add_sub_cancel]
  rw [hrew, norm_mul, CircleMethod.norm_stdExp, one_mul, CircleMethod.stdExp_def,
    show 2 * (Real.pi : ℂ) * Complex.I * ((x - y : ℝ) : ℂ) =
      Complex.I * (((2 * Real.pi * (x - y) : ℝ) : ℂ)) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (2 * Real.pi * (x - y) / 2)|
      ≤ 2 * |2 * Real.pi * (x - y) / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = 2 * Real.pi * |x - y| := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos]; ring

private lemma rat_approx_of_scale {M R₀ : ℕ}
    (hKM : 1 ≤ (M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2)) (α : ℝ) :
    ∃ (r : ℕ) (a : ℤ), 1 ≤ r ∧ (r : ℝ) ≤ (M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2) ∧
      IsCoprime a (r : ℤ) ∧
      |α - (a : ℝ) / r| ≤ (R₀ : ℝ) * (Real.log M) ^ 2 / ((r : ℝ) * M) := by
  let K : ℝ := (M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2)
  have hK_pos : 0 < K := by dsimp [K]; linarith
  obtain ⟨q_rat, hq_approx, hq_den⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le α (Nat.floor_pos.mpr hKM)
  have hr_cast : (0 : ℝ) < q_rat.den := Nat.cast_pos.mpr q_rat.pos
  have hM0 : M ≠ 0 := fun h0 ↦ by rw [h0, Nat.cast_zero, zero_div] at hKM; linarith
  refine ⟨q_rat.den, q_rat.num, q_rat.pos,
    (Nat.cast_le.mpr hq_den).trans (Nat.floor_le (by linarith)),
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q_rat.den ▸ q_rat.reduced), ?_⟩
  rw [← show (q_rat : ℝ) = (q_rat.num : ℝ) / q_rat.den from by
    exact_mod_cast (Rat.num_div_den q_rat).symm]
  have h2 : 1 / ((((⌊K⌋₊ : ℕ) : ℝ) + 1) * (q_rat.den : ℝ)) ≤ 1 / ((q_rat.den : ℝ) * K) := by
    rw [mul_comm (((⌊K⌋₊ : ℕ) : ℝ) + 1) (q_rat.den : ℝ)]
    exact one_div_le_one_div_of_le (mul_pos hr_cast hK_pos)
      (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one K).le hr_cast.le)
  exact hq_approx.trans (h2.trans_eq (by dsimp [K]; field_simp [Nat.cast_ne_zero.mpr hM0]))

private lemma coprime_rat_eq_of_eq {a₁ a₂ : ℤ} {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h1 : IsCoprime a₁ (r₁ : ℤ)) (h2 : IsCoprime a₂ (r₂ : ℤ))
    (heq : (a₁ : ℝ) / r₁ = (a₂ : ℝ) / r₂) : r₁ = r₂ := by
  have hZ : a₁ * (r₂ : ℤ) = a₂ * (r₁ : ℤ) := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr hr₁.ne')
      (Nat.cast_ne_zero.mpr hr₂.ne')).mp heq
  exact Nat.dvd_antisymm
    (Int.ofNat_dvd.mp (h1.symm.dvd_of_dvd_mul_left ⟨a₂, by rw [hZ, mul_comm]⟩))
    (Int.ofNat_dvd.mp (h2.symm.dvd_of_dvd_mul_left ⟨a₁, by rw [← hZ, mul_comm]⟩))

private lemma norm_sum_Icc_fourier_minor_le {q U₁ R₀ : ℕ}
    (χ : DirichletCharacter ℂ q) {α : ℝ} (hU₁ : 16 ≤ U₁) (hU₁q : U₁ < q) (hR₀ : 2 ≤ R₀)
    (hminor : ∀ M ∈ Finset.Icc U₁ q,
      ∃ (r : ℕ) (a : ℤ), R₀ ≤ r ∧ (r : ℝ) ≤ (M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2) ∧
        IsCoprime a (r : ℤ) ∧ |α - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    ‖∑ h ∈ Finset.Icc (U₁ + 1) q, (χ⁻¹ h / (h : ℂ)) *
        (CircleMethod.stdExp ((h : ℝ) * α) -
          χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * α)))‖ ≤
      2 ^ 45 * ((Real.log R₀ + Real.log (Real.log q) + 1) * ((Real.log q + 1) / Real.log U₁ + 1) +
        (Real.log q + 1) * Real.log (Real.log q) / Real.sqrt R₀ + 1) := by
  have hpos := PaperLib.Pretentious.norm_sum_Icc_div_mul_stdExp_le_of_no_majorArc
    χ⁻¹ hU₁ hU₁q hR₀ hminor
  have hneg := PaperLib.Pretentious.norm_sum_Icc_div_mul_stdExp_le_of_no_majorArc
    χ⁻¹ (α := -α) hU₁ hU₁q hR₀ fun M hM ↦ by
    obtain ⟨r, a, hr1, hr2, hcop, hα⟩ := hminor M hM
    refine ⟨r, -a, hr1, hr2, hcop.neg_left, ?_⟩
    rw [show -α - ((-a : ℤ) : ℝ) / r = -(α - (a : ℝ) / r) by push_cast; ring, abs_neg]
    exact hα
  have hsplit : ∑ h ∈ Finset.Icc (U₁ + 1) q, (χ⁻¹ h / (h : ℂ)) *
      (CircleMethod.stdExp ((h : ℝ) * α) - χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * α))) =
      (∑ h ∈ Finset.Icc (U₁ + 1) q, (χ⁻¹ h / (h : ℂ)) * CircleMethod.stdExp ((h : ℝ) * α)) -
        χ⁻¹ (-1) * ∑ h ∈ Finset.Icc (U₁ + 1) q,
          (χ⁻¹ h / (h : ℂ)) * CircleMethod.stdExp ((h : ℝ) * (-α)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [show (h : ℝ) * (-α) = -((h : ℝ) * α) by ring]; ring
  rw [hsplit]; refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
  linarith [mul_le_mul (χ⁻¹.norm_le_one (-1)) hneg (norm_nonneg _) zero_le_one]

private lemma norm_fourier_diff_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {α β : ℝ} {h : ℕ} (hh : 1 ≤ h) :
    ‖(χ⁻¹ h / (h : ℂ)) * (CircleMethod.stdExp ((h : ℝ) * α) -
        χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * α))) -
      (χ⁻¹ h / (h : ℂ)) * (CircleMethod.stdExp ((h : ℝ) * β) -
        χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * β)))‖ ≤ 4 * Real.pi * |α - β| := by
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  rw [show (χ⁻¹ h / (h : ℂ)) * (CircleMethod.stdExp ((h : ℝ) * α) -
        χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * α))) -
      (χ⁻¹ h / (h : ℂ)) * (CircleMethod.stdExp ((h : ℝ) * β) -
        χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * β))) = (χ⁻¹ h / (h : ℂ)) *
        ((CircleMethod.stdExp ((h : ℝ) * α) - CircleMethod.stdExp ((h : ℝ) * β)) -
          χ⁻¹ (-1) * (CircleMethod.stdExp (-((h : ℝ) * α)) -
            CircleMethod.stdExp (-((h : ℝ) * β)))) by ring,
    norm_mul, norm_div, Complex.norm_natCast]
  have h1 := (norm_stdExp_sub_stdExp_le ((h : ℝ) * α) ((h : ℝ) * β)).trans_eq
    (by rw [← mul_sub, abs_mul, abs_of_pos hh_pos])
  have h2 := (norm_stdExp_sub_stdExp_le (-((h : ℝ) * α)) (-((h : ℝ) * β))).trans_eq
    (by rw [show -((h : ℝ) * α) - -((h : ℝ) * β) = -(h : ℝ) * (α - β) by ring,
      abs_mul, abs_neg, abs_of_pos hh_pos])
  have hsub : ‖(CircleMethod.stdExp ((h : ℝ) * α) - CircleMethod.stdExp ((h : ℝ) * β)) -
      χ⁻¹ (-1) * (CircleMethod.stdExp (-((h : ℝ) * α)) -
        CircleMethod.stdExp (-((h : ℝ) * β)))‖ ≤ 4 * Real.pi * ((h : ℝ) * |α - β|) :=
    (norm_sub_le _ _).trans (by
      rw [norm_mul]
      linarith [h1, mul_le_mul (χ⁻¹.norm_le_one (-1)) h2 (norm_nonneg _) zero_le_one])
  exact (mul_le_mul (div_le_div_of_nonneg_right (χ⁻¹.norm_le_one h) hh_pos.le) hsub
    (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hh_pos.ne'])

private lemma fourier_minor_tail_of_major_gap {q U U₁ R₀ r₀ : ℕ}
    (χ : DirichletCharacter ℂ q) {α : ℝ} {a₀ : ℤ}
    (hU16 : 16 ≤ U) (hU_lt_U₁ : U < U₁) (hU₁_lt_q : U₁ < q) (hR₀2 : 2 ≤ R₀)
    (hr₀1 : 1 ≤ r₀) (hr₀_lt : r₀ < R₀) (hcop₀ : IsCoprime a₀ (r₀ : ℤ))
    (hll_nn : 0 ≤ Real.log (Real.log q))
    (hR₀_cube : 2 * (R₀ : ℝ) ^ 3 * (Real.log q) ^ 2 ≤ (U : ℝ))
    (hKM_ge : ∀ M ∈ Finset.Icc U q, 1 ≤ (M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2))
    (hδ_le : |α - (a₀ : ℝ) / r₀| ≤ (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * U))
    (hδ_pos : 0 < |α - (a₀ : ℝ) / r₀|)
    (hU₁_ceil : 2 * (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * |α - (a₀ : ℝ) / r₀|) ≤ (U₁ : ℝ)) :
    ‖∑ h ∈ Finset.Icc (U₁ + 1) q, (χ⁻¹ h / (h : ℂ)) *
        (CircleMethod.stdExp ((h : ℝ) * α) -
          χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * α)))‖ ≤
      2 ^ 45 * ((Real.log R₀ + Real.log (Real.log q) + 1) *
        ((Real.log q + 1) / Real.log U + 1) +
        (Real.log q + 1) * Real.log (Real.log q) / Real.sqrt R₀ + 1) := by
  have hU_pos : (0 : ℝ) < U := Nat.cast_pos.mpr (by omega)
  have hlogU_pos : 0 < Real.log U := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  have hr₀_pos : (0 : ℝ) < r₀ := Nat.cast_pos.mpr hr₀1
  have hR₀_pos : (0 : ℝ) < R₀ := Nat.cast_pos.mpr (by omega)
  have hU₁_pos : (0 : ℝ) < U₁ := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := |α - (a₀ : ℝ) / r₀|
  have hminor_U₁ : ∀ M ∈ Finset.Icc U₁ q,
      ∃ (r : ℕ) (a : ℤ), R₀ ≤ r ∧ (r : ℝ) ≤ (M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2) ∧
        IsCoprime a (r : ℤ) ∧ |α - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 := fun M hM ↦ by
    rcases Finset.mem_Icc.mp hM with ⟨hU₁M, hMq⟩
    have hM_U : M ∈ Finset.Icc U q := Finset.mem_Icc.mpr ⟨hU_lt_U₁.le.trans hU₁M, hMq⟩
    obtain ⟨r, a, hr1, hrK, hcop, hαr⟩ := rat_approx_of_scale (hKM_ge M hM_U) α
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hlogM_pos : 0 < Real.log M :=
      hlogU_pos.trans_le (Real.log_le_log hU_pos (by exact_mod_cast hU_lt_U₁.le.trans hU₁M))
    have hα_U₁ : |α - (a : ℝ) / r| ≤ (R₀ : ℝ) * (Real.log q) ^ 2 / ((r : ℝ) * M) :=
      hαr.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        hlogM_pos.le (Real.log_le_log hM_pos (by exact_mod_cast hMq)) 2) hR₀_pos.le)
        (mul_pos hr_pos hM_pos) le_rfl)
    have hr_ge : R₀ ≤ r := by
      by_contra! hr_lt
      by_cases heq : (a : ℝ) / r = (a₀ : ℝ) / r₀
      · have hr_eq := coprime_rat_eq_of_eq hr1 hr₀1 hcop hcop₀ heq
        have hδ_U₁ : δ ≤ (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * U₁) := by
          dsimp [δ]; rw [← heq, ← hr_eq]
          exact hα_U₁.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hr_pos hU₁_pos)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hU₁M) hr_pos.le))
        have hhalf : (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * U₁) ≤ δ / 2 := by
          rw [div_le_iff₀ (mul_pos hr₀_pos hU₁_pos)]
          nlinarith [(div_le_iff₀ (mul_pos hr₀_pos hδ_pos)).mp hU₁_ceil]
        linarith
      · have hnum1 : 1 ≤ |(a : ℝ) * r₀ - (a₀ : ℝ) * r| := by
          exact_mod_cast Int.one_le_abs fun h0 ↦ heq (by
            rw [div_eq_div_iff hr_pos.ne' hr₀_pos.ne']; exact_mod_cast sub_eq_zero.mp h0)
        have hrr₀_lt : (r : ℝ) * r₀ < (R₀ : ℝ) ^ 2 := by
          rw [sq]; exact mul_lt_mul' (by exact_mod_cast hr_lt.le) (by exact_mod_cast hr₀_lt)
            hr₀_pos.le hR₀_pos
        have hsep_lb : 1 / (R₀ : ℝ) ^ 2 < |(a : ℝ) / r - (a₀ : ℝ) / r₀| :=
          (one_div_lt_one_div_of_lt (mul_pos hr_pos hr₀_pos) hrr₀_lt).trans_le <| by
            rw [show (a : ℝ) / r - (a₀ : ℝ) / r₀ = ((a : ℝ) * r₀ - (a₀ : ℝ) * r) / ((r : ℝ) * r₀)
              by field_simp [hr_pos.ne', hr₀_pos.ne'], abs_div,
              abs_of_pos (mul_pos hr_pos hr₀_pos)]
            exact div_le_div_of_nonneg_right hnum1 (mul_pos hr_pos hr₀_pos).le
        have htri : |(a : ℝ) / r - (a₀ : ℝ) / r₀| ≤ |α - (a : ℝ) / r| + |α - (a₀ : ℝ) / r₀| := by
          rw [show (a : ℝ) / r - (a₀ : ℝ) / r₀ = (α - (a₀ : ℝ) / r₀) - (α - (a : ℝ) / r) by ring]
          exact (abs_sub _ _).trans_eq (add_comm _ _)
        have h1 := hα_U₁.trans (div_le_div_of_nonneg_left (by positivity) hU_pos
          ((one_mul (U : ℝ)).symm.trans_le (mul_le_mul (by exact_mod_cast hr1)
            (by exact_mod_cast hU_lt_U₁.le.trans hU₁M) hU_pos.le hr_pos.le)))
        have h2 := hδ_le.trans (div_le_div_of_nonneg_left (by positivity) hU_pos
          ((one_mul (U : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hr₀1) hU_pos.le)))
        have hbad : 1 / (R₀ : ℝ) ^ 2 < 2 * (R₀ : ℝ) * (Real.log q) ^ 2 / U := by
          linarith [show (R₀ : ℝ) * (Real.log q) ^ 2 / U + (R₀ : ℝ) * (Real.log q) ^ 2 / U =
            2 * (R₀ : ℝ) * (Real.log q) ^ 2 / U by ring]
        rw [div_lt_div_iff₀ (sq_pos_of_pos hR₀_pos) hU_pos] at hbad
        linarith [hR₀_cube, show 2 * (R₀ : ℝ) * (Real.log q) ^ 2 * (R₀ : ℝ) ^ 2 =
          2 * (R₀ : ℝ) ^ 3 * (Real.log q) ^ 2 by ring]
    refine ⟨r, a, hr_ge, hrK, hcop, hαr.trans ?_⟩
    have hpos : 0 < (r : ℝ) * ((M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2)) :=
      mul_pos hr_pos (lt_of_lt_of_le zero_lt_one (hKM_ge M hM_U))
    exact (show (R₀ : ℝ) * (Real.log M) ^ 2 / ((r : ℝ) * M) =
        1 / ((r : ℝ) * ((M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2))) by
      field_simp [hr_pos.ne']).trans_le (one_div_le_one_div_of_le (sq_pos_of_pos hr_pos)
        (by rw [sq]; exact mul_le_mul_of_nonneg_left hrK hr_pos.le))
  have hnorm_U₁ := norm_sum_Icc_fourier_minor_le χ (by omega : 16 ≤ U₁) hU₁_lt_q hR₀2 hminor_U₁
  have hlog_U₁ : (Real.log q + 1) / Real.log U₁ ≤ (Real.log q + 1) / Real.log U :=
    div_le_div_of_nonneg_left (by linarith [Real.log_natCast_nonneg q]) hlogU_pos
      (Real.log_le_log hU_pos (by exact_mod_cast hU_lt_U₁.le))
  have hfac_nn : 0 ≤ Real.log R₀ + Real.log (Real.log q) + 1 := by
    have : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R₀)); linarith
  exact hnorm_U₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hlog_U₁ le_rfl) hfac_nn)
      le_rfl) le_rfl) (by positivity))

/-- **Major/minor arc dichotomy for the Pólya Fourier sum**: at frequency $\alpha \in \mathbb{R}$,
either the harmonic sum
$\sum_{h=1}^q \frac{\chi^{-1}(h)}{h} (e(h\alpha) - \chi^{-1}(-1)e(-h\alpha))$
obeys a Montgomery–Vaughan minor-arc bound, or there exist a reduced rational $a_0 / r_0$ with
$1 \le r_0 < R_0$ and a cutoff $N \le q$ with $N / r_0 \ge \exp((\log q)^{1/2})$ approximating
the sum by its major-arc truncation at $a_0 / r_0$. -/
theorem fourier_sum_major_or_minor {q U R₀ : ℕ}
    (χ : DirichletCharacter ℂ q) (α : ℝ)
    (hU16 : 16 ≤ U) (hUq : U < q) (hR₀2 : 2 ≤ R₀) (hll : 4 ≤ Real.log (Real.log q))
    (hR₀_cube : 2 * (R₀ : ℝ) ^ 3 * (Real.log q) ^ 2 ≤ (U : ℝ))
    (hU_halasz : (R₀ : ℝ) ^ 2 * (Real.log q) ^ 2 * (Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) + 2) ≤ U)
    (hq_halasz : (R₀ : ℝ) * (Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) + 2) ≤ q) :
    (‖∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
        (CircleMethod.stdExp ((h : ℝ) * α) -
          χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * α)))‖ ≤
      2 * (Real.log U + 1) + 2 ^ 45 * ((Real.log R₀ + Real.log (Real.log q) + 1) *
        ((Real.log q + 1) / Real.log U + 1) +
        (Real.log q + 1) * Real.log (Real.log q) / Real.sqrt R₀ + 1)) ∨
    (∃ (r₀ N : ℕ) (a₀ : ℤ), 1 ≤ r₀ ∧ r₀ < R₀ ∧ 1 ≤ N ∧ N ≤ q ∧
      Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) ≤ ((N / r₀ : ℕ) : ℝ) ∧ IsCoprime a₀ (r₀ : ℤ) ∧
      ‖∑ h ∈ Finset.Icc 1 q, (χ⁻¹ h / (h : ℂ)) *
          (CircleMethod.stdExp ((h : ℝ) * α) -
            χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * α)))‖ ≤
        ‖∑ h ∈ Finset.Icc 1 N, (χ⁻¹ h / (h : ℂ)) *
            (CircleMethod.stdExp ((h : ℝ) * (a₀ : ℝ) / r₀) -
              χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * (a₀ : ℝ) / r₀)))‖ +
          (4 * Real.pi + 2 * Real.log (6 * (R₀ : ℝ) * (Real.log q) ^ 2) +
            2 ^ 45 * ((Real.log R₀ + Real.log (Real.log q) + 1) *
              ((Real.log q + 1) / Real.log U + 1) +
              (Real.log q + 1) * Real.log (Real.log q) / Real.sqrt R₀ + 1))) := by
  have hU_pos : (0 : ℝ) < U := Nat.cast_pos.mpr (by omega)
  have hlogU_pos : 0 < Real.log U := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlogq_ge1 : 1 ≤ Real.log q := by
    have := (Real.exp_le_exp.mpr hll).trans_eq (Real.exp_log hlogq_pos)
    linarith [Real.add_one_le_exp (4 : ℝ)]
  have hKM_ge : ∀ M ∈ Finset.Icc U q, 1 ≤ (M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2) := fun M hM ↦ by
    rcases Finset.mem_Icc.mp hM with ⟨hUM, hMq⟩
    have hlogM_pos : 0 < Real.log M :=
      hlogU_pos.trans_le (Real.log_le_log hU_pos (by exact_mod_cast hUM))
    rw [le_div_iff₀ (by positivity), one_mul]
    have h1 : (R₀ : ℝ) * (Real.log M) ^ 2 ≤ (R₀ : ℝ) ^ 2 * (Real.log q) ^ 2 :=
      mul_le_mul (by nlinarith [show (1 : ℝ) ≤ R₀ by exact_mod_cast (by omega : 1 ≤ R₀)])
        (pow_le_pow_left₀ hlogM_pos.le (Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast hMq)) 2) (sq_nonneg _) (sq_nonneg (R₀ : ℝ))
    have h2 : (R₀ : ℝ) ^ 2 * (Real.log q) ^ 2 ≤ U := (le_mul_of_one_le_right (by positivity)
      (by linarith [Real.exp_pos ((Real.log q) ^ (1 / 2 : ℝ))])).trans hU_halasz
    exact h1.trans (h2.trans (by exact_mod_cast hUM))
  let F : ℕ → ℂ := fun h ↦ (χ⁻¹ h / (h : ℂ)) *
    (CircleMethod.stdExp ((h : ℝ) * α) - χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * α)))
  have hF_norm : ∀ h : ℕ, 1 ≤ h → ‖F h‖ ≤ 2 * (h : ℝ)⁻¹ := fun h _ ↦ by
    dsimp [F]; rw [norm_mul, norm_div, Complex.norm_natCast]
    have hfac : ‖CircleMethod.stdExp ((h : ℝ) * α) -
        χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * α))‖ ≤ 2 := (norm_sub_le _ _).trans
      (by rw [CircleMethod.norm_stdExp, norm_mul, CircleMethod.norm_stdExp, mul_one]
          linarith [χ⁻¹.norm_le_one (-1)])
    exact (mul_le_mul ((div_le_div_of_nonneg_right (χ⁻¹.norm_le_one h) (Nat.cast_nonneg h)).trans_eq
      (one_div _)) hfac (norm_nonneg _) (by positivity)).trans_eq (by ring)
  by_cases hminor : ∀ M ∈ Finset.Icc U q,
      ∃ (r : ℕ) (a : ℤ), R₀ ≤ r ∧ (r : ℝ) ≤ (M : ℝ) / ((R₀ : ℝ) * (Real.log M) ^ 2) ∧
        IsCoprime a (r : ℤ) ∧ |α - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2
  · left; change ‖∑ h ∈ Finset.Icc 1 q, F h‖ ≤ _
    rw [show Finset.Icc 1 q = Finset.Icc 1 U ∪ Finset.Icc (U + 1) q by
        ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun h h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
    have hhead : ‖∑ h ∈ Finset.Icc 1 U, F h‖ ≤ 2 * (Real.log U + 1) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun h hh ↦
        hF_norm h (Finset.mem_Icc.mp hh).1).trans (by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_le_log_add_one (by omega)) zero_le_two))
    exact (norm_add_le _ _).trans (add_le_add hhead
      (norm_sum_Icc_fourier_minor_le χ hU16 hUq hR₀2 hminor))
  · right; push Not at hminor; obtain ⟨M₀, hM₀, hno⟩ := hminor
    obtain ⟨r₀, a₀, hr₀1, hr₀K, hcop₀, hα₀⟩ := rat_approx_of_scale (hKM_ge M₀ hM₀) α
    have hr₀_lt : r₀ < R₀ := by
      by_contra! hr₀_ge; refine (hno r₀ a₀ hr₀_ge hr₀K hcop₀).not_ge (hα₀.trans ?_)
      have hpos : 0 < (r₀ : ℝ) * ((M₀ : ℝ) / ((R₀ : ℝ) * (Real.log M₀) ^ 2)) :=
        mul_pos (Nat.cast_pos.mpr hr₀1) (lt_of_lt_of_le zero_lt_one (hKM_ge M₀ hM₀))
      exact (show (R₀ : ℝ) * (Real.log M₀) ^ 2 / ((r₀ : ℝ) * M₀) =
          1 / ((r₀ : ℝ) * ((M₀ : ℝ) / ((R₀ : ℝ) * (Real.log M₀) ^ 2))) by
        field_simp [Nat.cast_ne_zero.mpr (by omega : r₀ ≠ 0)]).trans_le
        (one_div_le_one_div_of_le (sq_pos_of_pos (Nat.cast_pos.mpr hr₀1))
          (by rw [sq]; exact mul_le_mul_of_nonneg_left hr₀K (Nat.cast_nonneg r₀)))
    rcases Finset.mem_Icc.mp hM₀ with ⟨hUM₀, hM₀q⟩; let δ : ℝ := |α - (a₀ : ℝ) / r₀|
    have hδ_nn : 0 ≤ δ := abs_nonneg _
    have hδ_le : δ ≤ (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * U) :=
      hα₀.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.log_natCast_nonneg M₀) (Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast hM₀q)) 2) (Nat.cast_nonneg R₀))
        (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hUM₀) (Nat.cast_nonneg r₀)))
    let N : ℕ := if δ = 0 then q else min q ⌊1 / δ⌋₊
    have hN_le_q : N ≤ q := by dsimp [N]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
    have hN_halasz : Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) ≤ ((N / r₀ : ℕ) : ℝ) := by
      have hreal : (r₀ : ℝ) * (Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) + 1) ≤ (N : ℝ) := by
        have hq_side : (r₀ : ℝ) * (Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) + 1) ≤ q :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hr₀_lt.le : (r₀ : ℝ) ≤ R₀)
            (by positivity)).trans (by nlinarith [hq_halasz])
        dsimp [N]; split_ifs with hδ0; · exact hq_side
        have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
        have hinv_ge : (r₀ : ℝ) * (Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) + 2) ≤ 1 / δ := by
          rw [le_div_iff₀ hδ_pos]
          calc (r₀ : ℝ) * (Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) + 2) * δ
              ≤ (r₀ : ℝ) * (Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) + 2) *
                  ((R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * U)) :=
                mul_le_mul_of_nonneg_left hδ_le (by positivity)
            _ = ((R₀ : ℝ) * (Real.log q) ^ 2 *
                  (Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) + 2)) / U := by
                field_simp [Nat.cast_ne_zero.mpr (by omega : r₀ ≠ 0)]
            _ ≤ 1 := (div_le_one hU_pos).mpr ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
                (by positivity) (by exact_mod_cast (by omega : 1 ≤ R₀) : (1 : ℝ) ≤ R₀))
                (by positivity)).trans_eq (by ring) |>.trans hU_halasz)
        have h1 : 1 / δ - 1 < (⌊1 / δ⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (1 / δ)]
        have hr1 : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀1
        rw [Nat.cast_min]; exact le_min hq_side (by linarith)
      have hdiv_ge : Real.exp ((Real.log q) ^ (1 / 2 : ℝ)) + 1 ≤ (N : ℝ) / r₀ :=
        (le_div_iff₀ (Nat.cast_pos.mpr hr₀1)).mpr (by linarith)
      have hm : (N : ℝ) = (r₀ : ℝ) * ((N / r₀ : ℕ) : ℝ) + ((N % r₀ : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod N r₀).symm
      have hlt : ((N % r₀ : ℕ) : ℝ) < r₀ := by exact_mod_cast Nat.mod_lt N hr₀1
      linarith [(sub_lt_iff_lt_add.mpr ((div_lt_iff₀ (Nat.cast_pos.mpr hr₀1)).mpr (by linarith)) :
        (N : ℝ) / r₀ - 1 < ((N / r₀ : ℕ) : ℝ))]
    have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero fun h0 ↦ by
      have hpos_n : 0 < N / r₀ := by
        exact_mod_cast (Real.exp_pos ((Real.log q) ^ (1 / 2 : ℝ))).trans_le hN_halasz
      simp [h0] at hpos_n
    refine ⟨r₀, N, a₀, hr₀1, hr₀_lt, hN_pos, hN_le_q, hN_halasz, hcop₀, ?_⟩
    let F₀ : ℕ → ℂ := fun h ↦ (χ⁻¹ h / (h : ℂ)) * (CircleMethod.stdExp ((h : ℝ) * (a₀ : ℝ) / r₀) -
      χ⁻¹ (-1) * CircleMethod.stdExp (-((h : ℝ) * (a₀ : ℝ) / r₀)))
    have hpert : ‖(∑ h ∈ Finset.Icc 1 N, F h) - ∑ h ∈ Finset.Icc 1 N, F₀ h‖ ≤ 4 * Real.pi := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 4 * Real.pi * δ)
        fun h hh ↦ by
          dsimp only [F, F₀]; rw [show (h : ℝ) * (a₀ : ℝ) / r₀ = (h : ℝ) * ((a₀ : ℝ) / r₀) by ring]
          exact norm_fourier_diff_le χ (Finset.mem_Icc.mp hh).1).trans ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm (N : ℝ)]
      have hNδ : (N : ℝ) * δ ≤ 1 := by
        dsimp [N]; split_ifs with hδ0; · simp [δ, hδ0]
        have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hδ_nn).trans
          ((mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hδ_nn).trans_eq
            (div_mul_cancel₀ 1 hδ_pos.ne'))
      nlinarith [Real.pi_pos]
    have hlog6_nn : 0 ≤ Real.log (6 * (R₀ : ℝ) * (Real.log q) ^ 2) := Real.log_nonneg (by
      have : (2 : ℝ) ≤ R₀ := by exact_mod_cast hR₀2
      have : (1 : ℝ) ≤ (Real.log q) ^ 2 := one_le_pow₀ hlogq_ge1
      nlinarith)
    have htail_nn : 0 ≤ 2 ^ 45 * ((Real.log R₀ + Real.log (Real.log q) + 1) *
        ((Real.log q + 1) / Real.log U + 1) +
        (Real.log q + 1) * Real.log (Real.log q) / Real.sqrt R₀ + 1) := by
      have : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R₀)); positivity
    have hF_main : ‖∑ h ∈ Finset.Icc 1 N, F h‖ ≤ ‖∑ h ∈ Finset.Icc 1 N, F₀ h‖ + 4 * Real.pi := by
      simpa only [add_sub_cancel] using (norm_add_le (∑ h ∈ Finset.Icc 1 N, F₀ h)
        ((∑ h ∈ Finset.Icc 1 N, F h) - ∑ h ∈ Finset.Icc 1 N, F₀ h)).trans (add_le_add le_rfl hpert)
    by_cases hNq : N = q
    · change ‖∑ h ∈ Finset.Icc 1 q, F h‖ ≤ ‖∑ h ∈ Finset.Icc 1 N, F₀ h‖ + _
      nth_rw 1 [← hNq]; exact hF_main.trans (by linarith)
    · have hN_lt_q := lt_of_le_of_ne hN_le_q hNq
      have hδ0 : δ ≠ 0 := fun h0 ↦ by simp [N, h0] at hNq
      have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
      have hN_eq : N = ⌊1 / δ⌋₊ := by
        dsimp [N] at hN_lt_q ⊢; rw [ite_eq_right hδ0] at hN_lt_q ⊢
        exact min_eq_right (Nat.le_of_not_lt fun h ↦ by
          rw [min_eq_left h.le] at hN_lt_q; exact lt_irrefl q hN_lt_q)
      have hN_inv : 1 / δ ≤ 2 * (N : ℝ) := by
        have h1 : 1 / δ < (N : ℝ) + 1 := by rw [hN_eq]; exact Nat.lt_floor_add_one _
        linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN_pos]
      obtain ⟨U₁, hU₁_def⟩ :
          ∃ U₁ : ℕ, U₁ = min q ⌈2 * (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ)⌉₊ := ⟨_, rfl⟩
      have hU₁_ge : 2 * U ≤ ⌈2 * (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ)⌉₊ := by
        have hstep : (2 * (U : ℝ)) ≤ 2 * (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ) := by
          rw [le_div_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le (by positivity))
            (by positivity)).trans_eq (by
              field_simp [hU_pos.ne', Nat.cast_ne_zero.mpr (by omega : r₀ ≠ 0)])
        exact (Nat.cast_le (α := ℝ)).mp (by push_cast; exact hstep.trans (Nat.le_ceil _))
      have hU_lt_U₁ : U < U₁ := hU₁_def ▸ lt_min hUq (by omega)
      have hU₁_le_q : U₁ ≤ q := hU₁_def ▸ min_le_left _ _
      have hN_lt_U₁ : N < U₁ := by
        rw [hU₁_def]; refine lt_min hN_lt_q (Nat.lt_ceil.mpr ?_)
        have hN_le_inv : (N : ℝ) ≤ 1 / δ := by rw [hN_eq]; exact Nat.floor_le (by positivity)
        have hdiv : 1 < (R₀ : ℝ) / r₀ :=
          (one_lt_div (Nat.cast_pos.mpr hr₀1)).mpr (by exact_mod_cast hr₀_lt)
        have hmul := one_lt_mul_of_lt_of_le hdiv (by nlinarith : 1 ≤ (Real.log q) ^ 2)
        have hgt1 : 1 < 2 * ((R₀ : ℝ) * (Real.log q) ^ 2 / r₀) := by
          linarith [show (R₀ : ℝ) * (Real.log q) ^ 2 / r₀ = (R₀ : ℝ) / r₀ * (Real.log q) ^ 2 by
            ring]
        linarith [div_lt_div_of_pos_right hgt1 hδ_pos,
          show 2 * ((R₀ : ℝ) * (Real.log q) ^ 2 / r₀) / δ =
            2 * (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ) by ring]
      have hmid_bd : ‖∑ h ∈ Finset.Icc (N + 1) U₁, F h‖ ≤
          2 * Real.log (6 * (R₀ : ℝ) * (Real.log q) ^ 2) := by
        have hsum_bd : ‖∑ h ∈ Finset.Icc (N + 1) U₁, F h‖ ≤ 2 * Real.log ((U₁ : ℝ) / N) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun h hh ↦
            (hF_norm h (by have := (Finset.mem_Icc.mp hh).1; omega)).trans_eq
              (by rw [← one_div])).trans (by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
              (sum_Icc_inv_sub_le_log_div hN_pos hN_lt_U₁.le) zero_le_two))
        have hU₁_ratio : (U₁ : ℝ) / N ≤ 6 * (R₀ : ℝ) * (Real.log q) ^ 2 := by
          have hceil : (U₁ : ℝ) ≤ 2 * (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ) + 1 :=
            (Nat.cast_le.mpr (hU₁_def ▸ min_le_right _ _)).trans
              ((Nat.ceil_lt_add_one (by positivity)).le)
          have hge1 : (U : ℝ) ≤ (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ) := by
            rw [le_div_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le (by positivity))
              (by positivity)).trans_eq (by
                field_simp [hU_pos.ne', Nat.cast_ne_zero.mpr (by omega : r₀ ≠ 0)])
          have hle1 : (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ) ≤
              (R₀ : ℝ) * (Real.log q) ^ 2 / δ := div_le_div_of_nonneg_left (by positivity) hδ_pos
            (le_mul_of_one_le_left hδ_pos.le (by exact_mod_cast hr₀1 : (1 : ℝ) ≤ r₀))
          have hnum : (U₁ : ℝ) ≤ 3 * (R₀ : ℝ) * (Real.log q) ^ 2 / δ := by
            have : (1 : ℝ) ≤ (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ) := by
              linarith [show (16 : ℝ) ≤ U by exact_mod_cast hU16]
            have : 2 * (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ) =
              2 * ((R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ)) := by ring
            have : 2 * ((R₀ : ℝ) * (Real.log q) ^ 2 / δ) + (R₀ : ℝ) * (Real.log q) ^ 2 / δ =
              3 * (R₀ : ℝ) * (Real.log q) ^ 2 / δ := by ring
            linarith
          rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
          calc (U₁ : ℝ) ≤ 3 * (R₀ : ℝ) * (Real.log q) ^ 2 * (1 / δ) := by
                rw [mul_one_div]; exact hnum
            _ ≤ 3 * (R₀ : ℝ) * (Real.log q) ^ 2 * (2 * N) :=
                mul_le_mul_of_nonneg_left hN_inv (by positivity)
            _ = 6 * (R₀ : ℝ) * (Real.log q) ^ 2 * N := by ring
        exact hsum_bd.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos
          (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hN_pos)) hU₁_ratio) zero_le_two)
      have htail_bd : ‖∑ h ∈ Finset.Icc (U₁ + 1) q, F h‖ ≤
          2 ^ 45 * ((Real.log R₀ + Real.log (Real.log q) + 1) *
            ((Real.log q + 1) / Real.log U + 1) +
            (Real.log q + 1) * Real.log (Real.log q) / Real.sqrt R₀ + 1) := by
        by_cases hU₁q : U₁ = q
        · rw [hU₁q, Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; exact htail_nn
        · have hU₁_lt_q := lt_of_le_of_ne hU₁_le_q hU₁q
          have hU₁_ceil : U₁ = ⌈2 * (R₀ : ℝ) * (Real.log q) ^ 2 / ((r₀ : ℝ) * δ)⌉₊ := by
            rw [hU₁_def] at hU₁_lt_q ⊢
            exact min_eq_right (Nat.le_of_not_lt fun h ↦ by
              rw [min_eq_left h.le] at hU₁_lt_q; exact lt_irrefl q hU₁_lt_q)
          exact fourier_minor_tail_of_major_gap χ hU16 hU_lt_U₁ hU₁_lt_q hR₀2 hr₀1 hr₀_lt hcop₀
            (by linarith) hR₀_cube hKM_ge hδ_le hδ_pos (hU₁_ceil ▸ Nat.le_ceil _)
      change ‖∑ h ∈ Finset.Icc 1 q, F h‖ ≤ ‖∑ h ∈ Finset.Icc 1 N, F₀ h‖ + _
      rw [show Finset.Icc 1 q = (Finset.Icc 1 N ∪ Finset.Icc (N + 1) U₁) ∪ Finset.Icc (U₁ + 1) q by
          ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun h h1 h2 ↦ by
          have := (Finset.mem_Icc.mp h2).1
          rcases Finset.mem_union.mp h1 with ha | hb <;>
            [have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2] <;> omega),
        Finset.sum_union (Finset.disjoint_left.mpr fun h h1 h2 ↦ by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
      linarith [norm_add_le (∑ h ∈ Finset.Icc 1 N, F h + ∑ h ∈ Finset.Icc (N + 1) U₁, F h)
        (∑ h ∈ Finset.Icc (U₁ + 1) q, F h),
        norm_add_le (∑ h ∈ Finset.Icc 1 N, F h) (∑ h ∈ Finset.Icc (N + 1) U₁, F h)]

end DirichletCharacter
