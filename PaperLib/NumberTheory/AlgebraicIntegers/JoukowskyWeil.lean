module

public import PaperLib.NumberTheory.AlgebraicIntegers.RealWeil
public import PaperLib.NumberTheory.AlgebraicIntegers.WeilNumber

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Joukowsky–Weil Correspondence, Quadratic Weil Bridge, and Even Real-Root Multiplicity

This module unites quadratic Weil `q`-numbers (`WeilNumber.IsWeilQNumber`), `q`-Weil polynomials
(`Polynomial.IsWeilPolynomial`), and real `q`-Weil polynomials (`Polynomial.IsRealWeilPolynomial`):
1. **Quadratic Weil Bridge**: characterizes quadratic Weil `q`-numbers `z : ℂ` as the complex roots
   of genus-`1` `q`-Weil polynomials `Polynomial.quadraticWeilPoly q a`.
2. **Joukowsky–Weil Correspondence and Even Real-Root Multiplicity**: proves that
   `Polynomial.weilLiftPoly` and `Polynomial.realWeilDescentPoly` establish a bijection between real
   `q`-Weil polynomials of genus `g` and `q`-Weil polynomials of genus `g`, characterizes `q`-Weil
   polynomials via circle roots `‖z‖ = Real.sqrt q` of even real-root multiplicity without assuming
   `q`-reciprocity a priori, establishes existence and uniqueness of the Joukowsky functional
   preimage (`List.TFAE`), and records the odd-multiplicity sharpness witness `X ^ 2 - C 4` at
   `q = 4`.

## Main declarations

* `WeilNumber.isWeilQNumber_iff_exists_isWeilPolynomial`: equivalence between quadratic Weil
  `q`-numbers and complex roots of genus-`1` `q`-Weil polynomials.
* `Polynomial.isRealWeilPolynomial_iff_isWeilPolynomial_weilLiftPoly`,
  `Polynomial.IsRealWeilPolynomial.isWeilPolynomial_weilLiftPoly`,
  `Polynomial.IsWeilPolynomial.isRealWeilPolynomial_realWeilDescentPoly`: bidirectional
  correspondence between real `q`-Weil polynomials and `q`-Weil polynomials.
* `Polynomial.even_rootMultiplicity_weilLiftPoly_of_isRealWeilPolynomial`,
  `Polynomial.IsWeilPolynomial.even_rootMultiplicity_real`,
  `Polynomial.isWeilPolynomial_of_monic_of_norm_eq_of_even_rootMultiplicity`,
  `Polynomial.isWeilPolynomial_iff_even_rootMultiplicity`: even real-root multiplicity criterion
  for `q`-Weil polynomials.
* `Polynomial.existsUnique_aeval_eq_pow_mul_of_isWeilPolynomial`,
  `Polynomial.existsUnique_isRealWeilPolynomial_of_isWeilPolynomial`,
  `Polynomial.weilPolynomial_tfae`: existence, uniqueness, and five-way `List.TFAE` equivalence.
* `Polynomial.monic_X_sq_sub_C_four`, `Polynomial.natDegree_X_sq_sub_C_four`,
  `Polynomial.norm_eq_sqrt_four_of_aeval_X_sq_sub_C_four_eq_zero`,
  `Polynomial.rootMultiplicity_map_real_X_sq_sub_C_four_two`,
  `Polynomial.rootMultiplicity_map_real_X_sq_sub_C_four_neg_two`,
  `Polynomial.odd_rootMultiplicity_map_real_X_sq_sub_C_four_two`,
  `Polynomial.odd_rootMultiplicity_map_real_X_sq_sub_C_four_neg_two`,
  `Polynomial.not_isWeilPolynomial_X_sq_sub_C_four`: sharpness witness showing `X ^ 2 - C 4` has all
  complex roots on `‖z‖ = Real.sqrt 4` yet odd real-root multiplicities at `±2`, failing `4`-Weil
  reciprocity.
-/

@[expose] public section

section QuadraticWeilBridge

namespace WeilNumber

/-- **Quadratic Weil bridge**: a complex number `z : ℂ` is a quadratic Weil `q`-number
(`WeilNumber.IsWeilQNumber q z`) if and only if `z` is a complex root of a genus-`1` `q`-Weil
polynomial `Polynomial.quadraticWeilPoly q a`. -/
theorem isWeilQNumber_iff_exists_isWeilPolynomial (q : ℕ) (z : ℂ) :
    IsWeilQNumber q z ↔
      ∃ a : ℤ, (Polynomial.quadraticWeilPoly q a).IsWeilPolynomial q 1 ∧
        Polynomial.aeval z (Polynomial.quadraticWeilPoly q a) = 0 := by
  rw [isWeilQNumber_iff]
  constructor
  · rintro ⟨hq, ⟨a, hadd⟩, hmul⟩
    refine ⟨a, (Polynomial.isWeilPolynomial_quadraticWeilPoly_iff q a).mpr
      ⟨hq, trace_sq_le_four_mul_of_add_star_of_mul_star hadd hmul⟩, ?_⟩
    rw [Polynomial.aeval_quadraticWeilPoly]
    exact quadratic_eq_zero_of_add_star_of_mul_star hadd hmul
  · rintro ⟨a, hP, hroot⟩
    have hq : 0 < q := hP.pos
    have hnorm := hP.norm_eq_sqrt hroot
    rw [Polynomial.aeval_quadraticWeilPoly] at hroot
    obtain ⟨hadd, hmul⟩ := (add_star_and_mul_star_iff_quadratic_and_norm hq a z).mpr ⟨hroot, hnorm⟩
    exact ⟨hq, ⟨a, hadd⟩, hmul⟩

end WeilNumber

end QuadraticWeilBridge

section WeilCorrespondence

namespace Polynomial

/-- Equivalence between real `q`-Weil polynomials and `q`-Weil polynomials under
`Polynomial.weilLiftPoly`: for monic `h : ℤ[X]` of degree `g`, `h` is a real `q`-Weil polynomial of
genus `g` if and only if `weilLiftPoly q g h` is a `q`-Weil polynomial of genus `g`. -/
theorem isRealWeilPolynomial_iff_isWeilPolynomial_weilLiftPoly {q g : ℕ} {h : ℤ[X]}
    (hmon : h.Monic) (hdeg : h.natDegree = g) :
    h.IsRealWeilPolynomial q g ↔ (weilLiftPoly q g h).IsWeilPolynomial q g := by
  have hrec := isQReciprocalPoly_weilLiftPoly q hmon hdeg
  constructor
  · intro hh
    rw [isWeilPolynomial_iff]
    refine ⟨hh.pos, hrec, fun z hz ↦ ?_⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      have htop : h.coeff g = 1 := by
        rw [← hdeg]
        exact hmon.coeff_natDegree
      rw [aeval_def, eval₂_at_zero, coeff_zero_weilLiftPoly, htop, one_mul,
        map_pow, map_natCast] at hz
      exact pow_ne_zero g (Nat.cast_ne_zero.mpr hh.pos.ne') hz
    rw [aeval_weilLiftPoly q g hdeg.le hz0] at hz
    have hw0 : aeval (z + (q : ℂ) / z) h = 0 :=
      (mul_eq_zero.mp hz).resolve_left (pow_ne_zero g hz0)
    have him := hh.im_eq_zero hw0
    have hre_sq := hh.re_sq_le hw0
    have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have him_eq : (z + (q : ℂ) / z).im = z.im * (1 - (q : ℝ) / Complex.normSq z) := by
      rw [Complex.add_im, div_eq_mul_inv, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        zero_mul, add_zero, Complex.inv_im]
      ring
    rw [him] at him_eq
    rcases mul_eq_zero.mp him_eq.symm with hzim | hfac
    · have hz_real : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hzim]
      set x := (z + (q : ℂ) / z).re
      have hx_eq : z.re + (q : ℝ) / z.re = x := by
        simpa [x] using congrArg Complex.re (congrArg (fun u : ℂ ↦ u + (q : ℂ) / u) hz_real)
      have hzre0 : z.re ≠ 0 := fun h0 ↦ hz0 (by rw [← hz_real, h0, Complex.ofReal_zero])
      have hquad : z.re ^ 2 - x * z.re + (q : ℝ) = 0 := by
        have hmul := congrArg (fun t : ℝ ↦ t * z.re) hx_eq
        simp only [add_mul, div_mul_cancel₀ _ hzre0] at hmul
        linarith
      have hzr_half : z.re = x / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by nlinarith [hquad, hre_sq]) (sq_nonneg _)))
      rw [Complex.normSq_apply, hzim, mul_zero, add_zero, ← sq, hzr_half]
      nlinarith [hquad, hzr_half, hre_sq]
    · exact ((div_eq_one_iff_eq hns_pos.ne').mp (by linarith)).symm
  · intro hP
    rw [isRealWeilPolynomial_iff]
    refine ⟨hP.pos, hmon, hdeg, fun w hw ↦ ?_⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 4 * (q : ℂ)) (by decide : 0 < 2)
    set z : ℂ := (w + s) / 2
    have hzQ : z ^ 2 - w * z + (q : ℂ) = 0 := by
      dsimp only [z]
      linear_combination hs / 4
    have hz0 : z ≠ 0 := fun hz_zero ↦ by
      rw [hz_zero] at hzQ
      exact (Nat.cast_ne_zero.mpr hP.pos.ne') (by linear_combination hzQ)
    have hzw : z + (q : ℂ) / z = w := by
      field_simp
      linear_combination hzQ
    have hzP : aeval z (weilLiftPoly q g h) = 0 := by
      rw [aeval_weilLiftPoly q g hdeg.le hz0, hzw, hw, mul_zero]
    have hns : Complex.normSq z = (q : ℝ) := hP.normSq_eq hzP
    have hq_div_z : (q : ℂ) / z = starRingEnd ℂ z := by
      refine div_eq_of_eq_mul hz0 ?_
      rw [mul_comm, Complex.mul_conj, hns]
      norm_cast
    have hw_eq : w = (2 * z.re : ℝ) := by
      rw [← hzw, hq_div_z]
      apply Complex.ext <;> simp [two_mul]
    rw [hw_eq, Complex.ofReal_im, Complex.ofReal_re]
    rw [Complex.normSq_apply] at hns
    exact ⟨rfl, by nlinarith [sq_nonneg z.im]⟩

/-- Lifting a real `q`-Weil polynomial `h` of genus `g` via `Polynomial.weilLiftPoly` produces a
`q`-Weil polynomial of genus `g`. -/
theorem IsRealWeilPolynomial.isWeilPolynomial_weilLiftPoly {q g : ℕ} {h : ℤ[X]}
    (hh : h.IsRealWeilPolynomial q g) : (weilLiftPoly q g h).IsWeilPolynomial q g :=
  (isRealWeilPolynomial_iff_isWeilPolynomial_weilLiftPoly hh.monic hh.natDegree_eq).mp hh

/-- Descending a `q`-Weil polynomial `f` of genus `g` via `Polynomial.realWeilDescentPoly` produces
a real `q`-Weil polynomial of genus `g`. -/
theorem IsWeilPolynomial.isRealWeilPolynomial_realWeilDescentPoly {q g : ℕ} {f : ℤ[X]}
    (hf : f.IsWeilPolynomial q g) : (realWeilDescentPoly q g f).IsRealWeilPolynomial q g := by
  have hm := monic_realWeilDescentPoly hf.pos hf.isQReciprocalPoly
  have hd := natDegree_realWeilDescentPoly hf.pos hf.isQReciprocalPoly
  rw [isRealWeilPolynomial_iff_isWeilPolynomial_weilLiftPoly hm hd,
    weilLiftPoly_realWeilDescentPoly hf.pos hf.isQReciprocalPoly]
  exact hf

private lemma monic_prod_quadratic_real (q : ℕ) :
    ∀ s : Multiset ℝ, (s.map fun α ↦ X ^ 2 - C α * X + C (q : ℝ)).prod.Monic := by
  intro s
  refine Multiset.induction_on s monic_one fun α t ih ↦ ?_
  rw [Multiset.map_cons, Multiset.prod_cons]
  have hQ : (X ^ 2 - C α * X + C (q : ℝ)).Monic := by monicity!
  exact hQ.mul ih

private lemma even_rootMultiplicity_prod_quadratic_real (q : ℕ) (x : ℝ) :
    ∀ {s : Multiset ℝ}, (∀ α ∈ s, α ^ 2 ≤ 4 * (q : ℝ)) →
      Even (((s.map fun α ↦ X ^ 2 - C α * X + C (q : ℝ)).prod).rootMultiplicity x) := by
  intro s
  refine Multiset.induction_on s ?_ fun α t ih hle ↦ ?_
  · intro _
    rw [Multiset.map_zero, Multiset.prod_zero, rootMultiplicity_eq_zero (by simp [IsRoot.def])]
    exact Even.zero
  · rw [Multiset.map_cons, Multiset.prod_cons]
    set Q : ℝ[X] := X ^ 2 - C α * X + C (q : ℝ)
    have hQ_mon : Q.Monic := by
      dsimp only [Q]
      monicity!
    have ht_mon : (t.map fun α ↦ X ^ 2 - C α * X + C (q : ℝ)).prod.Monic :=
      monic_prod_quadratic_real q t
    rw [rootMultiplicity_mul (hQ_mon.mul ht_mon).ne_zero]
    have hα_le : α ^ 2 ≤ 4 * (q : ℝ) := hle α (Multiset.mem_cons_self α t)
    have heven_Q : Even (Q.rootMultiplicity x) := by
      by_cases hx : IsRoot Q x
      · rw [IsRoot.def] at hx
        have heval : x ^ 2 - α * x + (q : ℝ) = 0 := by simpa [Q] using hx
        have hsum_sq : (x - α / 2) ^ 2 + ((q : ℝ) - α ^ 2 / 4) = 0 := by linarith
        have hx_half : x - α / 2 = 0 := sq_eq_zero_iff.mp
          (le_antisymm (by nlinarith [hsum_sq, hα_le]) (sq_nonneg _))
        have hα_eq : α = 2 * x := by linarith
        have hq_eq : (q : ℝ) = x ^ 2 := by nlinarith [heval, hα_eq]
        have hQ_sq : Q = (X - C x) ^ 2 := by
          dsimp only [Q]
          rw [hα_eq, hq_eq, map_mul, map_ofNat, map_pow]
          ring
        rw [hQ_sq, rootMultiplicity_X_sub_C_pow]
        exact ⟨1, rfl⟩
      · rw [rootMultiplicity_eq_zero hx]
        exact Even.zero
    exact heven_Q.add (ih fun β hβ ↦ hle β (Multiset.mem_cons_of_mem hβ))

private lemma map_real_weilLiftPoly_eq_prod_roots {q g : ℕ} {h : ℤ[X]}
    (hh : h.IsRealWeilPolynomial q g) :
    (weilLiftPoly q g h).map (algebraMap ℤ ℝ) =
      ((h.map (algebraMap ℤ ℝ)).roots.map fun α ↦ X ^ 2 - C α * X + C (q : ℝ)).prod := by
  obtain ⟨_, hmon, hdeg, hsp, hcard, _⟩ := (isRealWeilPolynomial_iff_splits_real q g h).mp hh
  set hr : ℝ[X] := h.map (algebraMap ℤ ℝ)
  have hr_mon : hr.Monic := hmon.map (algebraMap ℤ ℝ)
  have hinf : (Set.univ \ ({0} : Set ℝ)).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℝ))
  refine eq_of_infinite_eval_eq _ _ (hinf.mono fun x hx ↦ Set.mem_ofPred.mpr ?_)
  have hx0 : x ≠ 0 := hx.2
  rw [eval_map, ← aeval_def, aeval_weilLiftPoly q g hdeg.le hx0, aeval_def, ← eval_map,
    hsp.eval_eq_prod_roots_of_monic hr_mon, ← hcard]
  have hmul_prod : ∀ t : Multiset ℝ,
      x ^ t.card * (t.map fun α ↦ x + (q : ℝ) / x - α).prod =
        (t.map fun α ↦ x ^ 2 - α * x + (q : ℝ)).prod := fun t ↦ by
    refine Multiset.induction_on t (by simp) fun α u ih ↦ ?_
    have hquad : x * (x + (q : ℝ) / x - α) = x ^ 2 - α * x + (q : ℝ) := by
      field_simp
      ring
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
      Multiset.prod_cons, ← ih, ← hquad]
    ring
  rw [hmul_prod, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ ↦ ?_
  simp

/-- Every real root `x : ℝ` of the Joukowsky–Weil lift of a real `q`-Weil polynomial has even
multiplicity in `ℝ[X]`. -/
theorem even_rootMultiplicity_weilLiftPoly_of_isRealWeilPolynomial {q g : ℕ} {h : ℤ[X]}
    (hh : h.IsRealWeilPolynomial q g) (x : ℝ) :
    Even (((weilLiftPoly q g h).map (algebraMap ℤ ℝ)).rootMultiplicity x) := by
  obtain ⟨_, _, _, _, _, hIcc⟩ := (isRealWeilPolynomial_iff_splits_real q g h).mp hh
  rw [map_real_weilLiftPoly_eq_prod_roots hh]
  exact even_rootMultiplicity_prod_quadratic_real q x fun α hα ↦
    (real_sq_le_four_mul_iff_mem_Icc q α).mpr (hIcc α hα)

/-- Every real root `x : ℝ` of a `q`-Weil polynomial `f : ℤ[X]` of genus `g` has even multiplicity
in `ℝ[X]`. -/
theorem IsWeilPolynomial.even_rootMultiplicity_real {q g : ℕ} {f : ℤ[X]}
    (hf : f.IsWeilPolynomial q g) (x : ℝ) :
    Even ((f.map (algebraMap ℤ ℝ)).rootMultiplicity x) := by
  have hlift := weilLiftPoly_realWeilDescentPoly hf.pos hf.isQReciprocalPoly
  rw [← hlift]
  exact even_rootMultiplicity_weilLiftPoly_of_isRealWeilPolynomial
    hf.isRealWeilPolynomial_realWeilDescentPoly x

private lemma isQReciprocalPoly_real_of_monic_of_normSq_eq_of_even_rootMultiplicity (q : ℕ) :
    ∀ (g : ℕ) {P : ℝ[X]}, P.Monic → P.natDegree = 2 * g →
      (∀ z : ℂ, aeval z P = 0 → Complex.normSq z = (q : ℝ)) →
      (∀ x : ℝ, Even (P.rootMultiplicity x)) →
      P.IsQReciprocalPoly (q : ℝ) g
  | 0, P, hmon, hdeg, _, _ => by
    rw [eq_one_of_monic_natDegree_zero hmon hdeg]
    exact isQReciprocalPoly_one _
  | g + 1, P, hmon, hdeg, hnorm, heven => by
    have hdeg_pos : 0 < (P.map (algebraMap ℝ ℂ)).natDegree := by
      rw [hmon.natDegree_map, hdeg]
      omega
    have hdeg_c : (P.map (algebraMap ℝ ℂ)).degree ≠ 0 :=
      (natDegree_pos_iff_degree_pos.mp hdeg_pos).ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (P.map (algebraMap ℝ ℂ)) hdeg_c
    have hzP : aeval z P = 0 := by simpa [aeval_def, eval₂_map] using hz
    have hns : Complex.normSq z = (q : ℝ) := hnorm z hzP
    by_cases hzim : z.im = 0
    · set x : ℝ := z.re
      have hz_eq : (x : ℂ) = z := by apply Complex.ext <;> simp [x, hzim]
      have hx_root : IsRoot P x := by
        rw [IsRoot.def]
        exact Complex.ofReal_eq_zero.mp (by
          have hcoe : (x : ℂ) = algebraMap ℝ ℂ x := rfl
          rw [← hz_eq] at hzP
          rwa [hcoe, aeval_algebraMap_apply, coe_aeval_eq_eval] at hzP)
      have hrm_pos : 0 < P.rootMultiplicity x := (rootMultiplicity_pos hmon.ne_zero).mpr hx_root
      obtain ⟨m, hm⟩ := heven x
      have hrm_ge : 2 ≤ P.rootMultiplicity x := by omega
      have hdvd : (X - C x) ^ 2 ∣ P :=
        (pow_dvd_pow (X - C x) hrm_ge).trans (pow_rootMultiplicity_dvd P x)
      set K : ℝ[X] := (X - C x) ^ 2
      have hK_mon : K.Monic := (monic_X_sub_C x).pow 2
      have hx_sq : x ^ 2 = (q : ℝ) := by simpa [← hz_eq, Complex.normSq_ofReal, ← sq] using hns
      have hK_eq : K = X ^ 2 - C (2 * x) * X + C (q : ℝ) := by
        dsimp only [K]
        rw [← hx_sq, map_mul, map_ofNat, map_pow]
        ring
      have hK_deg : K.natDegree = 2 * 1 := by simp [K]
      have hK_rec : K.IsQReciprocalPoly (q : ℝ) 1 := by
        refine isQReciprocalPoly_of_lt_genus (q : ℝ) 1 K hK_mon hK_deg fun i hi ↦ ?_
        interval_cases i
        rw [hK_eq]
        simp
      obtain ⟨Q, rfl⟩ := hdvd
      have hQ_mon : Q.Monic := hK_mon.of_mul_monic_left hmon
      have hQ_deg : Q.natDegree = 2 * g := by
        have := hK_mon.natDegree_mul hQ_mon
        omega
      have hQ_norm : ∀ w : ℂ, aeval w Q = 0 → Complex.normSq w = (q : ℝ) := fun w hw ↦
        hnorm w (by rw [map_mul, hw, mul_zero])
      have hQ_even : ∀ y : ℝ, Even (Q.rootMultiplicity y) := fun y ↦ by
        have htot := heven y
        rw [rootMultiplicity_mul (hK_mon.mul hQ_mon).ne_zero] at htot
        have hK_even : Even (K.rootMultiplicity y) := by
          by_cases hyx : y = x
          · subst hyx
            simp [K, rootMultiplicity_X_sub_C_pow]
          · rw [rootMultiplicity_eq_zero (by simp [K, IsRoot.def, sub_eq_zero, hyx])]
            exact Even.zero
        obtain ⟨a, ha⟩ := htot
        obtain ⟨b, hb⟩ := hK_even
        exact ⟨a - b, by omega⟩
      have hQ_rec := isQReciprocalPoly_real_of_monic_of_normSq_eq_of_even_rootMultiplicity q g
        hQ_mon hQ_deg hQ_norm hQ_even
      simpa [Nat.add_comm 1 g] using hK_rec.mul hQ_rec
    · set K : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (q : ℝ)
      have hK_mon : K.Monic := by
        dsimp only [K]
        monicity!
      have hK_deg : K.natDegree = 2 * 1 := by
        dsimp only [K]
        compute_degree!
      have hK_rec : K.IsQReciprocalPoly (q : ℝ) 1 := by
        refine isQReciprocalPoly_of_lt_genus (q : ℝ) 1 K hK_mon hK_deg fun i hi ↦ ?_
        interval_cases i
        simp [K]
      have hconj_ne : z ≠ starRingEnd ℂ z := fun heq ↦ hzim (by
        have him_eq := congrArg Complex.im heq
        simp only [Complex.conj_im] at him_eq
        linarith)
      have hz_root_c : IsRoot (P.map (algebraMap ℝ ℂ)) z := by
        rwa [IsRoot.def, eval_map, ← aeval_def]
      have hzc_root_c : IsRoot (P.map (algebraMap ℝ ℂ)) (starRingEnd ℂ z) := by
        rw [IsRoot.def, eval_map, ← aeval_def]
        have hconj_ae : starRingEnd ℂ z = Complex.conjAe z := rfl
        rw [hconj_ae, aeval_algHom_apply, hzP, map_zero]
      have hdvd_z : X - C z ∣ P.map (algebraMap ℝ ℂ) := dvd_iff_isRoot.mpr hz_root_c
      have hdvd_zc : X - C (starRingEnd ℂ z) ∣ P.map (algebraMap ℝ ℂ) :=
        dvd_iff_isRoot.mpr hzc_root_c
      have hcop : IsCoprime (X - C z) (X - C (starRingEnd ℂ z)) :=
        (Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C z)).mpr fun hd ↦ by
          have hr := dvd_iff_isRoot.mp (hd.trans (dvd_refl _))
          rw [IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at hr
          exact hconj_ne hr
      have hdvd_prod_c : (X - C z) * (X - C (starRingEnd ℂ z)) ∣ P.map (algebraMap ℝ ℂ) :=
        hcop.mul_dvd hdvd_z hdvd_zc
      have hK_map : K.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (starRingEnd ℂ z)) := by
        have hsum : ((2 * z.re : ℝ) : ℂ) = z + starRingEnd ℂ z := by
          apply Complex.ext <;> simp [two_mul]
        have hprod : ((q : ℝ) : ℂ) = z * starRingEnd ℂ z := by
          rw [Complex.mul_conj, hns]
        dsimp only [K]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          map_X, map_C]
        have h1 : algebraMap ℝ ℂ (2 * z.re) = ((2 * z.re : ℝ) : ℂ) := rfl
        have h2 : algebraMap ℝ ℂ (q : ℝ) = ((q : ℝ) : ℂ) := rfl
        rw [h1, h2, hsum, hprod, map_add, map_mul]
        ring
      rw [← hK_map, map_dvd_map'] at hdvd_prod_c
      obtain ⟨Q, rfl⟩ := hdvd_prod_c
      have hQ_mon : Q.Monic := hK_mon.of_mul_monic_left hmon
      have hQ_deg : Q.natDegree = 2 * g := by
        have := hK_mon.natDegree_mul hQ_mon
        omega
      have hQ_norm : ∀ w : ℂ, aeval w Q = 0 → Complex.normSq w = (q : ℝ) := fun w hw ↦
        hnorm w (by rw [map_mul, hw, mul_zero])
      have hK_no_real : ∀ y : ℝ, ¬ IsRoot K y := fun y hy ↦ by
        rw [IsRoot.def] at hy
        have hev : y ^ 2 - 2 * z.re * y + (q : ℝ) = 0 := by simpa [K] using hy
        rw [Complex.normSq_apply] at hns
        have hpos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hzim
        nlinarith [sq_nonneg (y - z.re), hev, hns, hpos]
      have hQ_even : ∀ y : ℝ, Even (Q.rootMultiplicity y) := fun y ↦ by
        have htot := heven y
        rw [rootMultiplicity_mul (hK_mon.mul hQ_mon).ne_zero,
          rootMultiplicity_eq_zero (hK_no_real y), zero_add] at htot
        exact htot
      have hQ_rec := isQReciprocalPoly_real_of_monic_of_normSq_eq_of_even_rootMultiplicity q g
        hQ_mon hQ_deg hQ_norm hQ_even
      simpa [Nat.add_comm 1 g] using hK_rec.mul hQ_rec

/-- Converse Weil-polynomial criterion: if `0 < q`, `f : ℤ[X]` is monic of degree `2 * g`, every
complex root `z : ℂ` of `f` lies on the circle `‖z‖ = Real.sqrt q`, and every real root of `f` has
even multiplicity, then `f` is a `q`-Weil polynomial of genus `g` (in particular, `f` is monic
`q`-reciprocal of genus `g`). -/
theorem isWeilPolynomial_of_monic_of_norm_eq_of_even_rootMultiplicity {q g : ℕ} (hq : 0 < q)
    {f : ℤ[X]} (hmon : f.Monic) (hdeg : f.natDegree = 2 * g)
    (hnorm : ∀ z : ℂ, aeval z f = 0 → ‖z‖ = Real.sqrt q)
    (heven : ∀ x : ℝ, Even ((f.map (algebraMap ℤ ℝ)).rootMultiplicity x)) :
    f.IsWeilPolynomial q g := by
  have hns : ∀ z : ℂ, aeval z (f.map (algebraMap ℤ ℝ)) = 0 → Complex.normSq z = (q : ℝ) := by
    intro z hz
    have hzf : aeval z f = 0 := by
      rw [aeval_def, eval₂_map, Subsingleton.elim ((algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ))
        (algebraMap ℤ ℂ)] at hz
      exact hz
    rw [Complex.normSq_eq_norm_sq, hnorm z hzf, Real.sq_sqrt (Nat.cast_nonneg q)]
  have hrec_real := isQReciprocalPoly_real_of_monic_of_normSq_eq_of_even_rootMultiplicity q g
    (hmon.map (algebraMap ℤ ℝ)) (by rw [hmon.natDegree_map, hdeg]) hns heven
  have hrec_int : f.IsQReciprocalPoly (q : ℤ) g := by
    rw [isQReciprocalPoly_iff_coeff] at hrec_real ⊢
    refine ⟨hmon, hdeg, fun i hi ↦ ?_⟩
    have hi_r := hrec_real.2.2 i hi
    simp only [coeff_map, eq_intCast] at hi_r
    exact_mod_cast hi_r
  rw [isWeilPolynomial_iff]
  refine ⟨hq, hrec_int, fun z hz ↦ ?_⟩
  rw [Complex.normSq_eq_norm_sq, hnorm z hz, Real.sq_sqrt (Nat.cast_nonneg q)]

/-- Characterization of `q`-Weil polynomials via complex circle roots and even real-root
multiplicity, without assuming `q`-reciprocity a priori. -/
theorem isWeilPolynomial_iff_even_rootMultiplicity (q g : ℕ) (f : ℤ[X]) :
    f.IsWeilPolynomial q g ↔
      0 < q ∧ f.Monic ∧ f.natDegree = 2 * g ∧
        (∀ z : ℂ, aeval z f = 0 → ‖z‖ = Real.sqrt q) ∧
        ∀ x : ℝ, Even ((f.map (algebraMap ℤ ℝ)).rootMultiplicity x) :=
  ⟨fun hf ↦ ⟨hf.pos, hf.isQReciprocalPoly.monic, hf.isQReciprocalPoly.natDegree_eq,
      fun _ hz ↦ hf.norm_eq_sqrt hz, hf.even_rootMultiplicity_real⟩,
    fun ⟨hq, hmon, hdeg, hnorm, heven⟩ ↦
      isWeilPolynomial_of_monic_of_norm_eq_of_even_rootMultiplicity hq hmon hdeg hnorm heven⟩

/-- For any `q`-Weil polynomial `f : ℤ[X]` of genus `g`, there exists a unique polynomial
`h : ℤ[X]` satisfying `aeval z f = z ^ g * aeval (z + q / z) h` for all nonzero `z : ℂ`. -/
theorem existsUnique_aeval_eq_pow_mul_of_isWeilPolynomial {q g : ℕ} {f : ℤ[X]}
    (hf : f.IsWeilPolynomial q g) :
    ∃! h : ℤ[X], ∀ z : ℂ, z ≠ 0 → aeval z f = z ^ g * aeval (z + (q : ℂ) / z) h := by
  refine ⟨realWeilDescentPoly q g f, fun z hz0 ↦ ?_, fun h' hh' ↦ ?_⟩
  · conv_lhs => rw [← weilLiftPoly_realWeilDescentPoly hf.pos hf.isQReciprocalPoly]
    exact aeval_weilLiftPoly q g (natDegree_realWeilDescentPoly_le q g f) hz0
  · have hdeg' : h'.natDegree ≤ g :=
      natDegree_le_of_aeval_eq_pow_mul q g hf.isQReciprocalPoly.natDegree_eq.le hh'
    have hlift_eq : weilLiftPoly q g h' = f := by
      refine eq_of_forall_ne_zero_complex_aeval_eq fun z hz0 ↦ ?_
      rw [aeval_weilLiftPoly q g hdeg' hz0, hh' z hz0]
    rw [← hlift_eq, realWeilDescentPoly_weilLiftPoly q g hdeg']

/-- Existence and uniqueness of the real `q`-Weil polynomial: for any `q`-Weil polynomial `f : ℤ[X]`
of genus `g`, there exists a unique real `q`-Weil polynomial `h : ℤ[X]` of genus `g` whose
Joukowsky–Weil lift `weilLiftPoly q g h` equals `f`. -/
theorem existsUnique_isRealWeilPolynomial_of_isWeilPolynomial {q g : ℕ} {f : ℤ[X]}
    (hf : f.IsWeilPolynomial q g) :
    ∃! h : ℤ[X], h.IsRealWeilPolynomial q g ∧ weilLiftPoly q g h = f := by
  refine ⟨realWeilDescentPoly q g f, ⟨hf.isRealWeilPolynomial_realWeilDescentPoly,
    weilLiftPoly_realWeilDescentPoly hf.pos hf.isQReciprocalPoly⟩, ?_⟩
  rintro h' ⟨hh', hlift⟩
  exact eq_of_weilLiftPoly_eq q g hh'.natDegree_eq.le
    (natDegree_realWeilDescentPoly_le q g f)
    (hlift.trans (weilLiftPoly_realWeilDescentPoly hf.pos hf.isQReciprocalPoly).symm)

/-- Five-way equivalence (`List.TFAE`) for `q`-Weil polynomials of genus `g`:
1. `f.IsWeilPolynomial q g`;
2. `0 < q`, `f` is monic of degree `2 * g`, every complex root of `f` has norm `Real.sqrt q`, and
   every real root of `f` has even multiplicity in `ℝ[X]`;
3. `weilLiftPoly q g h = f` for some real `q`-Weil polynomial `h` of genus `g`;
4. `weilLiftPoly q g h = f` for a unique real `q`-Weil polynomial `h` of genus `g`;
5. `aeval z f = z ^ g * aeval (z + q / z) h` on `ℂˣ` for some real `q`-Weil polynomial `h` of
   genus `g`. -/
theorem weilPolynomial_tfae (q g : ℕ) (f : ℤ[X]) :
    List.TFAE [
      f.IsWeilPolynomial q g,
      0 < q ∧ f.Monic ∧ f.natDegree = 2 * g ∧
        (∀ z : ℂ, aeval z f = 0 → ‖z‖ = Real.sqrt q) ∧
        ∀ x : ℝ, Even ((f.map (algebraMap ℤ ℝ)).rootMultiplicity x),
      ∃ h : ℤ[X], h.IsRealWeilPolynomial q g ∧ weilLiftPoly q g h = f,
      ∃! h : ℤ[X], h.IsRealWeilPolynomial q g ∧ weilLiftPoly q g h = f,
      ∃ h : ℤ[X], h.IsRealWeilPolynomial q g ∧
        ∀ z : ℂ, z ≠ 0 → aeval z f = z ^ g * aeval (z + (q : ℂ) / z) h] := by
  tfae_have 1 ↔ 2 := isWeilPolynomial_iff_even_rootMultiplicity q g f
  tfae_have 1 → 4 := existsUnique_isRealWeilPolynomial_of_isWeilPolynomial
  tfae_have 4 → 3 := ExistsUnique.exists
  tfae_have 3 → 5 := fun ⟨h, hh, hlift⟩ ↦ ⟨h, hh, fun z hz0 ↦ by
    rw [← hlift, aeval_weilLiftPoly q g hh.natDegree_eq.le hz0]⟩
  tfae_have 5 → 1 := fun ⟨h, hh, heval⟩ ↦ by
    have hfeq : f = weilLiftPoly q g h :=
      eq_of_forall_ne_zero_complex_aeval_eq fun z hz0 ↦ by
        rw [heval z hz0, aeval_weilLiftPoly q g hh.natDegree_eq.le hz0]
    exact hfeq ▸ hh.isWeilPolynomial_weilLiftPoly
  tfae_finish

/-- The polynomial `X ^ 2 - C 4 : ℤ[X]` is monic. -/
theorem monic_X_sq_sub_C_four : (X ^ 2 - C 4 : ℤ[X]).Monic := by monicity!

/-- The polynomial `X ^ 2 - C 4 : ℤ[X]` has natural degree `2`. -/
theorem natDegree_X_sq_sub_C_four : (X ^ 2 - C 4 : ℤ[X]).natDegree = 2 := by compute_degree!

/-- Every complex root `z : ℂ` of `X ^ 2 - C 4 : ℤ[X]` lies on the circle `‖z‖ = Real.sqrt 4`. -/
theorem norm_eq_sqrt_four_of_aeval_X_sq_sub_C_four_eq_zero {z : ℂ}
    (hz : aeval z (X ^ 2 - C 4 : ℤ[X]) = 0) : ‖z‖ = Real.sqrt 4 := by
  have hz2 : z ^ 2 = (4 : ℂ) := sub_eq_zero.mp (by simpa [map_ofNat] using hz)
  have hnorm_sq : ‖z‖ ^ 2 = 4 := by simpa [norm_pow] using congrArg norm hz2
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg z)]

private lemma map_real_X_sq_sub_C_four_eq :
    (X ^ 2 - C 4 : ℤ[X]).map (algebraMap ℤ ℝ) = (X - C 2) * (X - C (-2)) := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_ofNat, Polynomial.map_ofNat,
    map_neg]
  ring

/-- The real root `2 : ℝ` of `X ^ 2 - C 4 : ℤ[X]` has multiplicity `1` in `ℝ[X]`. -/
theorem rootMultiplicity_map_real_X_sq_sub_C_four_two :
    ((X ^ 2 - C 4 : ℤ[X]).map (algebraMap ℤ ℝ)).rootMultiplicity 2 = 1 := by
  rw [map_real_X_sq_sub_C_four_eq,
    rootMultiplicity_mul ((monic_X_sub_C (2 : ℝ)).mul (monic_X_sub_C (-2))).ne_zero,
    rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero (by norm_num [IsRoot.def])]

/-- The real root `-2 : ℝ` of `X ^ 2 - C 4 : ℤ[X]` has multiplicity `1` in `ℝ[X]`. -/
theorem rootMultiplicity_map_real_X_sq_sub_C_four_neg_two :
    ((X ^ 2 - C 4 : ℤ[X]).map (algebraMap ℤ ℝ)).rootMultiplicity (-2) = 1 := by
  rw [map_real_X_sq_sub_C_four_eq,
    rootMultiplicity_mul ((monic_X_sub_C (2 : ℝ)).mul (monic_X_sub_C (-2))).ne_zero,
    rootMultiplicity_eq_zero (by norm_num [IsRoot.def]), rootMultiplicity_X_sub_C_self, zero_add]

/-- The real root `2 : ℝ` of `X ^ 2 - C 4 : ℤ[X]` has odd multiplicity in `ℝ[X]`. -/
theorem odd_rootMultiplicity_map_real_X_sq_sub_C_four_two :
    Odd (((X ^ 2 - C 4 : ℤ[X]).map (algebraMap ℤ ℝ)).rootMultiplicity 2) :=
  rootMultiplicity_map_real_X_sq_sub_C_four_two.symm ▸ odd_one

/-- The real root `-2 : ℝ` of `X ^ 2 - C 4 : ℤ[X]` has odd multiplicity in `ℝ[X]`. -/
theorem odd_rootMultiplicity_map_real_X_sq_sub_C_four_neg_two :
    Odd (((X ^ 2 - C 4 : ℤ[X]).map (algebraMap ℤ ℝ)).rootMultiplicity (-2)) :=
  rootMultiplicity_map_real_X_sq_sub_C_four_neg_two.symm ▸ odd_one

/-- Negative witness: `X ^ 2 - C 4 : ℤ[X]` is not a `4`-Weil polynomial of genus `1`. -/
theorem not_isWeilPolynomial_X_sq_sub_C_four : ¬ (X ^ 2 - C 4 : ℤ[X]).IsWeilPolynomial 4 1 := by
  intro hf
  have h0 := hf.isQReciprocalPoly.coeff_zero_eq_pow
  simp at h0

end Polynomial

end WeilCorrespondence
