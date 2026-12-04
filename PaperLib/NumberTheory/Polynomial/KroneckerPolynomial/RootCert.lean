module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import PaperLib.NumberTheory.AlgebraicIntegers.RealSturm

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Analytic Disjoint-Disc Root Certification, Scaled Integer Evaluation, and Chunked Bit Checks

This module provides certified root-localization and Mahler-measure bounds for complex and integer
polynomials, together with balanced binary trees and chunked bit-level divisibility checkers.

## Main definitions

- `PaperLib.Polynomial.homEvalZ`, `PaperLib.Polynomial.derivCoeffsZ`: overflow-free homogenized
  integer evaluation and formal derivative on `List ℤ`.
- `PaperLib.Polynomial.checkRootProxZ`, `PaperLib.Polynomial.checkPairSepZ`,
  `PaperLib.Polynomial.checkNoPosRootZ`, `PaperLib.Polynomial.checkNormBoundsZ`,
  `PaperLib.Polynomial.disjointDiscCertBool`: pure-`ℤ` Newton-step root-proximity, pairwise disc
  separation, positive-root exclusion, modulus-bound, and bundled disjoint-disc certificate checks.
- `PaperLib.Polynomial.BVec`, `PaperLib.Polynomial.BVec.isFull`, `PaperLib.Polynomial.BVec.get`,
  `PaperLib.Polynomial.BVec.allIdx`: balanced binary tree container with $O(\log N)$ indexing and
  shallow-depth universal quantification.
- `PaperLib.Polynomial.checkRangeTree`, `PaperLib.Polynomial.chunks16Get`,
  `PaperLib.Polynomial.checkProdBitsBlock`: binary-tree range verification, 16-coefficient chunk
  lookup, and blockwise convolution bit certification.

## Main results

- `PaperLib.Polynomial.exists_root_norm_mul_le_natDegree_mul`,
  `PaperLib.Polynomial.roots_eq_of_disjoint_discs`,
  `PaperLib.Polynomial.mahlerMeasure_bounds_of_disjoint_discs`,
  `PaperLib.Polynomial.no_pos_real_roots_of_disjoint_discs`: analytic Newton-step root-proximity
  inequality, exact multiset root identification from disjoint discs, two-sided Mahler measure
  bounds, and positive real-root exclusion.
- `PaperLib.Polynomial.homEvalZ_nil`, `PaperLib.Polynomial.homEvalZ_spec`,
  `PaperLib.Polynomial.derivCoeffsZ_nil`, `PaperLib.Polynomial.intListToPoly_derivCoeffsZ`,
  `PaperLib.Polynomial.exists_root_of_checkRootProxZ`,
  `PaperLib.Polynomial.disjointDiscCert_mahlerMeasure_bounds`,
  `PaperLib.Polynomial.disjointDiscCert_no_pos_real_roots`: correctness of homogenized integer
  evaluation, list derivatives, and certified disjoint-disc Mahler measure and root-exclusion
  checks.
- `PaperLib.Polynomial.BVec.isFull_leaf`, `PaperLib.Polynomial.BVec.isFull_pair`,
  `PaperLib.Polynomial.BVec.get_leaf`, `PaperLib.Polynomial.BVec.allIdx_eq_true_iff`,
  `PaperLib.Polynomial.checkRangeTree_eq_true_iff`, `PaperLib.Polynomial.chunks16Get_nil`,
  `PaperLib.Polynomial.coeff_intListToPoly_flatten`,
  `PaperLib.Polynomial.coeff_mul_eq_testBit_of_checkProdBitsBlocks`,
  `PaperLib.Polynomial.dvd_of_checkProdBitsBlocks`: soundness and completeness of balanced tree
  quantification, range checking, chunked polynomial lookup, and Newman-polynomial divisibility.

## References

- H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer (1993),
  DOI: `10.1007/978-3-662-02945-9`.
- P. Borwein, *Computational Excursions in Analysis and Number Theory*, Springer (2002),
  DOI: `10.1007/978-0-387-21652-2`.
- G. Everest and T. Ward, *Heights of Polynomials and Entropy in Algebraic Dynamics*, Springer
  (1999), DOI: `10.1007/978-1-4471-3898-3`.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987).
- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  DOI: `10.1017/cbo9780511542879`.
- K. G. Hare and M. J. Mossinghoff, *Negative Pisot and Salem numbers as roots of Newman
  polynomials*, Rocky Mountain Journal of Mathematics (2014), DOI: `10.1216/rmj-2014-44-1-113`.

## Tags

root certification, Newton proximity, Mahler measure, disjoint discs, balanced binary tree,
Newman polynomial
-/

public section

open Polynomial

namespace PaperLib.Polynomial

/-! ### Analytic Root Proximity and Disjoint-Disc Mahler Measure Bounds -/

section AnalyticRootCert

private lemma derivative_eval_div_eval_prod {a : ℂ} (ha : a ≠ 0) (s : Multiset ℂ) {w : ℂ}
    (hw : ∀ z ∈ s, w ≠ z) :
    (C a * (s.map fun z ↦ X - C z).prod).derivative.eval w /
      (C a * (s.map fun z ↦ X - C z).prod).eval w = (s.map fun z ↦ (w - z)⁻¹).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hwz : w ≠ z := hw z (Multiset.mem_cons_self z s)
    have hws : ∀ u ∈ s, w ≠ u := fun u hu ↦ hw u (Multiset.mem_cons_of_mem hu)
    set Q' : ℂ[X] := C a * (s.map fun u ↦ X - C u).prod
    have hQ : C a * ((z ::ₘ s).map fun u ↦ X - C u).prod = (X - C z) * Q' := by
      simp only [Q', Multiset.map_cons, Multiset.prod_cons]
      ring
    have hQ'_ne : Q'.eval w ≠ 0 := by
      simp only [Q', eval_mul, eval_C, eval_multiset_prod, Multiset.map_map,
        Function.comp_def, eval_sub, eval_X, mul_ne_zero_iff, ne_eq, ha, not_false_eq_true,
        true_and]
      intro hprod
      obtain ⟨u, hu, hu0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
      exact sub_ne_zero.mpr (hws u hu) hu0
    have hwz_ne : w - z ≠ 0 := sub_ne_zero.mpr hwz
    have hderiv : ((X - C z) * Q').derivative = Q' + (X - C z) * Q'.derivative := by
      simp [derivative_mul]
    rw [hQ, hderiv]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, Multiset.map_cons,
      Multiset.sum_cons]
    rw [add_div, mul_div_mul_left _ _ hwz_ne, ih hws, mul_comm (w - z), ← div_div,
      div_self hQ'_ne, one_div]

/-- Analytic root-proximity inequality: for every complex polynomial $P$ of positive degree and
every $w \in \mathbb{C}$, there exists a root $z \in P.\mathrm{roots}$ with
$\|z - w\| \cdot \|P'(w)\| \le (\mathrm{natDegree}(P)) \cdot \|P(w)\|$. -/
theorem exists_root_norm_mul_le_natDegree_mul {P : ℂ[X]} (hP : 0 < P.natDegree) (w : ℂ) :
    ∃ z ∈ P.roots, ‖z - w‖ * ‖P.derivative.eval w‖ ≤ (P.natDegree : ℝ) * ‖P.eval w‖ := by
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  by_cases hw : P.eval w = 0
  · refine ⟨w, (mem_roots hP_ne).mpr hw, ?_⟩
    simp [hw]
  · have hroots_card : P.roots.card = P.natDegree :=
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
    have hroots_ne : P.roots ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at hroots_card; omega
    have hw_not_mem : ∀ z ∈ P.roots, w ≠ z := by
      intro z hz hEq
      subst hEq
      exact hw ((mem_roots hP_ne).mp hz)
    have hfac : P = C P.leadingCoeff * (P.roots.map fun z ↦ X - C z).prod :=
      (IsAlgClosed.splits P).eq_prod_roots
    have hlog := derivative_eval_div_eval_prod (leadingCoeff_ne_zero.mpr hP_ne) P.roots hw_not_mem
    rw [← hfac] at hlog
    have hnorm_le :
        ‖P.derivative.eval w‖ / ‖P.eval w‖ ≤ (P.roots.map fun z ↦ ‖w - z‖⁻¹).sum := by
      rw [← norm_div, hlog]
      refine (norm_multiset_sum_le _).trans_eq ?_
      rw [Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ ↦ by simp)
    by_contra! hgt
    have hPw_n : 0 < ‖P.eval w‖ := norm_pos_iff.mpr hw
    have hd_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr hP
    have hPw_pos : 0 < (P.natDegree : ℝ) * ‖P.eval w‖ := mul_pos hd_pos hPw_n
    have hterm : ∀ z ∈ P.roots,
        ‖w - z‖⁻¹ < (‖P.derivative.eval w‖ / ‖P.eval w‖) / (P.natDegree : ℝ) := by
      intro z hz
      have h1 := hgt z hz
      have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hw_not_mem z hz).symm)
      have hP'_pos : 0 < ‖P.derivative.eval w‖ := by
        by_contra hle
        push Not at hle
        rw [le_antisymm hle (norm_nonneg _), mul_zero] at h1
        linarith
      rw [norm_sub_rev] at h1
      rw [lt_div_iff₀ hd_pos, lt_div_iff₀ hPw_n]
      calc
        ‖w - z‖⁻¹ * P.natDegree * ‖P.eval w‖
            = ((P.natDegree : ℝ) * ‖P.eval w‖) * ‖w - z‖⁻¹ := by ring
        _ < (‖w - z‖ * ‖P.derivative.eval w‖) * ‖w - z‖⁻¹ := by
              gcongr
              exact inv_pos.mpr (by rw [norm_sub_rev]; exact hzw_pos)
        _ = ‖P.derivative.eval w‖ := by
              rw [mul_assoc, mul_comm ‖P.derivative.eval w‖, ← mul_assoc,
                mul_inv_cancel₀ (by rw [norm_sub_rev]; exact hzw_pos.ne'), one_mul]
    have hsum_lt :
        (P.roots.map fun z ↦ ‖w - z‖⁻¹).sum <
          (P.roots.card : ℝ) * ((‖P.derivative.eval w‖ / ‖P.eval w‖) / (P.natDegree : ℝ)) := by
      have hlt_nsmul :
          ∀ s : Multiset ℂ, s ≠ 0 →
            (∀ z ∈ s, ‖w - z‖⁻¹ < (‖P.derivative.eval w‖ / ‖P.eval w‖) / (P.natDegree : ℝ)) →
            (s.map fun z ↦ ‖w - z‖⁻¹).sum <
              s.card • ((‖P.derivative.eval w‖ / ‖P.eval w‖) / (P.natDegree : ℝ)) := by
        intro s hs0 hts
        induction s using Multiset.induction_on with
        | empty => exact absurd rfl hs0
        | cons a s ih =>
          by_cases hs : s = 0
          · subst hs; simpa using hts a (Multiset.mem_cons_self a 0)
          · have ha := hts a (Multiset.mem_cons_self a s)
            have hs_lt := ih hs (fun z hz ↦ hts z (Multiset.mem_cons_of_mem hz))
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, succ_nsmul]
            linarith
      simpa [nsmul_eq_mul] using hlt_nsmul P.roots hroots_ne hterm
    rw [hroots_card, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hP.ne')] at hsum_lt
    linarith

/-- If $n = \deg P > 0$ disjoint open discs $B(r_k, \varepsilon_k)$ each satisfy the Newton-step
root-proximity condition $\deg(P) \|P(r_k)\| < \varepsilon_k \|P'(r_k)\|$, then $P$ has $n$ distinct
roots $z_k \in B(r_k, \varepsilon_k)$ and its multiset of roots equals $\{z_0, \dots, z_{n-1}\}$. -/
theorem roots_eq_of_disjoint_discs {P : ℂ[X]} (hdeg : 0 < P.natDegree)
    (r : Fin P.natDegree → ℂ) (ε : Fin P.natDegree → ℝ) (hε : ∀ k, 0 < ε k)
    (hprox : ∀ k, (P.natDegree : ℝ) * ‖P.eval (r k)‖ < ε k * ‖P.derivative.eval (r k)‖)
    (hsep : ∀ j k, j ≠ k → ε j + ε k ≤ ‖r j - r k‖) :
    ∃ (z : Fin P.natDegree → ℂ) (hz : Function.Injective z),
      (∀ k, ‖z k - r k‖ < ε k) ∧ P.roots = (Finset.univ.map ⟨z, hz⟩).val := by
  classical
  have hex : ∀ k : Fin P.natDegree, ∃ z ∈ P.roots, ‖z - r k‖ < ε k := by
    intro k
    obtain ⟨z, hz_mem, hz_le⟩ := exists_root_norm_mul_le_natDegree_mul hdeg (r k)
    have hlt := hz_le.trans_lt (hprox k)
    have hP'_pos : 0 < ‖P.derivative.eval (r k)‖ := by
      have h0 : 0 ≤ (P.natDegree : ℝ) * ‖P.eval (r k)‖ := by positivity
      exact pos_of_mul_pos_right (h0.trans_lt (hprox k)) (hε k).le
    exact ⟨z, hz_mem, (mul_lt_mul_iff_left₀ hP'_pos).mp hlt⟩
  let z : Fin P.natDegree → ℂ := fun k ↦ Classical.choose (hex k)
  have hz_mem (k : Fin P.natDegree) : z k ∈ P.roots := (Classical.choose_spec (hex k)).1
  have hz_lt (k : Fin P.natDegree) : ‖z k - r k‖ < ε k := (Classical.choose_spec (hex k)).2
  have hz_inj : Function.Injective z := by
    intro j k hjk
    by_contra hne
    have htri : ‖r j - r k‖ ≤ ‖z j - r j‖ + ‖z k - r k‖ := by
      calc
        ‖r j - r k‖ = ‖(r j - z j) + (z k - r k)‖ := by rw [hjk]; ring_nf
        _ ≤ ‖r j - z j‖ + ‖z k - r k‖ := norm_add_le _ _
        _ = ‖z j - r j‖ + ‖z k - r k‖ := by rw [norm_sub_rev]
    linarith [add_lt_add (hz_lt j) (hz_lt k), hsep j k hne]
  refine ⟨z, hz_inj, hz_lt, ?_⟩
  let S : Finset ℂ := Finset.univ.map ⟨z, hz_inj⟩
  have hle : S.val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro w
    by_cases hw : w ∈ S.val
    · have hc1 : S.val.count w = 1 := Multiset.count_eq_one_of_mem S.nodup hw
      obtain ⟨k, _, hkz⟩ := Finset.mem_map.mp (Finset.mem_val.mp hw)
      change z k = w at hkz
      subst hkz
      have hpos : 1 ≤ P.roots.count (z k) := Multiset.one_le_count_iff_mem.mpr (hz_mem k)
      omega
    · have hc0 : S.val.count w = 0 := Multiset.count_eq_zero.mpr hw
      omega
  have hcard : P.roots.card ≤ S.val.card := by
    have h1 : P.roots.card = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
    have h2 : S.val.card = P.natDegree := by change S.card = P.natDegree; simp [S]
    omega
  exact (Multiset.eq_of_le_of_card_le hle hcard).symm

/-- Two-sided Mahler measure bounds from $n = \deg P > 0$ disjoint root-localizing discs. -/
theorem mahlerMeasure_bounds_of_disjoint_discs {P : ℂ[X]} (hP : P.Monic) (hdeg : 0 < P.natDegree)
    (r : Fin P.natDegree → ℂ) (ε : Fin P.natDegree → ℝ) (hε : ∀ k, 0 < ε k)
    (hprox : ∀ k, (P.natDegree : ℝ) * ‖P.eval (r k)‖ < ε k * ‖P.derivative.eval (r k)‖)
    (hsep : ∀ j k, j ≠ k → ε j + ε k ≤ ‖r j - r k‖) :
    (∏ k : Fin P.natDegree, max 1 (‖r k‖ - ε k)) ≤ P.mahlerMeasure ∧
      P.mahlerMeasure ≤ ∏ k : Fin P.natDegree, max 1 (‖r k‖ + ε k) := by
  obtain ⟨z, hz, hz_lt, hroots⟩ := roots_eq_of_disjoint_discs hdeg r ε hε hprox hsep
  have hM : P.mahlerMeasure = ∏ k : Fin P.natDegree, max 1 ‖z k‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hP.leadingCoeff, norm_one, one_mul, hroots]
    rw [← Finset.prod_eq_multiset_prod, Finset.prod_map]
    rfl
  rw [hM]
  constructor
  · refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left 1 _)) fun k _ ↦ ?_
    refine max_le_max_left 1 ?_
    have htri : ‖r k‖ - ‖z k‖ ≤ ‖r k - z k‖ := norm_sub_norm_le (r k) (z k)
    rw [norm_sub_rev] at htri
    linarith [hz_lt k]
  · refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left 1 _)) fun k _ ↦ ?_
    refine max_le_max_left 1 ?_
    have htri : ‖z k‖ ≤ ‖z k - r k‖ + ‖r k‖ := norm_le_norm_sub_add (z k) (r k)
    linarith [hz_lt k]

/-- Positive real-root exclusion from disjoint root-localizing discs lying away from
$(0, +\infty)$. -/
theorem no_pos_real_roots_of_disjoint_discs {P : ℂ[X]} (hP : P.Monic) (hdeg : 0 < P.natDegree)
    (r : Fin P.natDegree → ℂ) (ε : Fin P.natDegree → ℝ) (hε : ∀ k, 0 < ε k)
    (hprox : ∀ k, (P.natDegree : ℝ) * ‖P.eval (r k)‖ < ε k * ‖P.derivative.eval (r k)‖)
    (hsep : ∀ j k, j ≠ k → ε j + ε k ≤ ‖r j - r k‖)
    (hloc : ∀ k, ε k ≤ |(r k).im| ∨ (r k).re ≤ -ε k) :
    ∀ x : ℝ, 0 < x → P.eval (x : ℂ) ≠ 0 := by
  obtain ⟨z, hz, hz_lt, hroots⟩ := roots_eq_of_disjoint_discs hdeg r ε hε hprox hsep
  intro x hx hxeval
  have hx_mem : (x : ℂ) ∈ P.roots := (mem_roots hP.ne_zero).mpr hxeval
  rw [hroots] at hx_mem
  obtain ⟨k, _, hkx⟩ := Finset.mem_map.mp (Finset.mem_val.mp hx_mem)
  change z k = (x : ℂ) at hkx
  have hdist : ‖(x : ℂ) - r k‖ < ε k := by simpa [hkx] using hz_lt k
  rcases hloc k with him | hre
  · have h1 : |(r k).im| ≤ ‖(x : ℂ) - r k‖ := by
      rw [show |(r k).im| = |((x : ℂ) - r k).im| by simp [abs_neg]]
      exact Complex.abs_im_le_norm _
    linarith
  · have hεk : 0 < ε k := hε k
    have h1 : ε k < |((x : ℂ) - r k).re| := by
      have hre_eq : ((x : ℂ) - r k).re = x - (r k).re := by simp
      rw [hre_eq, abs_of_pos (by linarith)]
      linarith
    have h2 : |((x : ℂ) - r k).re| ≤ ‖(x : ℂ) - r k‖ := Complex.abs_re_le_norm _
    linarith

end AnalyticRootCert

/-! ### Pure-`ℤ` Scaled Complex Polynomial Evaluator and Disjoint-Disc Verifier -/

section IntegerVerifier

/-- Pure-`ℤ` scaled complex evaluation of `intListToPoly coeffs` at $(a_r + a_i i) / D$, returning
`(realPart, imagPart)` scaled by $D^{\mathrm{coeffs.length} - 1}$. -/
@[expose] def homEvalZ (coeffs : List ℤ) (ar ai D : ℤ) : ℤ × ℤ :=
  let res := coeffs.foldr
    (fun c (rr, ri, dp) ↦ (rr * ar - ri * ai + c * dp, rr * ai + ri * ar, dp * D))
    (0, 0, 1)
  (res.1, res.2.1)

@[simp]
theorem homEvalZ_nil (ar ai D : ℤ) : homEvalZ [] ar ai D = (0, 0) := rfl

private lemma homEvalZ_foldr_spec (coeffs : List ℤ) (ar ai D : ℤ) (hD : D ≠ 0) :
    let res := coeffs.foldr
      (fun c (rr, ri, dp) ↦ (rr * ar - ri * ai + c * dp, rr * ai + ri * ar, dp * D))
      (0, 0, 1)
    res.2.2 = D ^ coeffs.length ∧
      (coeffs = [] → res.1 = 0 ∧ res.2.1 = 0) ∧
      ∀ (c : ℤ) (cs : List ℤ), coeffs = c :: cs →
        let w : ℂ := ((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)
        (res.1 : ℂ) + (res.2.1 : ℂ) * Complex.I =
          (D : ℂ) ^ cs.length * ((intListToPoly coeffs).map (Int.castRingHom ℂ)).eval w := by
  induction coeffs with
  | nil => refine ⟨by simp, fun _ ↦ ⟨rfl, rfl⟩, (fun _ _ h ↦ by cases h)⟩
  | cons a l ih =>
    obtain ⟨hdp, hnil, hcons⟩ := ih
    have hdp_eq :
        (List.foldr
          (fun c (rr, ri, dp) ↦ (rr * ar - ri * ai + c * dp, rr * ai + ri * ar, dp * D))
          (0, 0, 1) (a :: l)).2.2 = D ^ (a :: l).length := by
      simp only [List.foldr_cons, List.length_cons, pow_succ]
      rw [hdp]
    refine ⟨hdp_eq, (fun h ↦ by cases h), fun c cs heq ↦ ?_⟩
    cases heq
    set w : ℂ := ((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)
    have hwD : ((ar : ℂ) + (ai : ℂ) * Complex.I) = (D : ℂ) * w := by
      dsimp only [w]
      rw [mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hD)]
    cases l with
    | nil =>
      obtain ⟨h0, h1⟩ := hnil rfl
      simp only [List.foldr_cons, List.foldr_nil] at h0 h1 ⊢
      simp [intListToPoly_cons, intListToPoly_nil]
    | cons b t =>
      have ht := hcons b t rfl
      set r := List.foldr
        (fun c (rr, ri, dp) ↦ (rr * ar - ri * ai + c * dp, rr * ai + ri * ar, dp * D))
        (0, 0, 1) (b :: t)
      change ((r.1 * ar - r.2.1 * ai + a * r.2.2 : ℤ) : ℂ) +
          ((r.1 * ai + r.2.1 * ar : ℤ) : ℂ) * Complex.I = _
      have hcomplex :
          ((r.1 * ar - r.2.1 * ai + a * r.2.2 : ℤ) : ℂ) +
            ((r.1 * ai + r.2.1 * ar : ℤ) : ℂ) * Complex.I =
          ((r.1 : ℂ) + (r.2.1 : ℂ) * Complex.I) * ((ar : ℂ) + (ai : ℂ) * Complex.I) +
            (a : ℂ) * (r.2.2 : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      change r.2.2 = D ^ (b :: t).length at hdp
      change (r.1 : ℂ) + (r.2.1 : ℂ) * Complex.I =
        (D : ℂ) ^ t.length * ((intListToPoly (b :: t)).map (Int.castRingHom ℂ)).eval w at ht
      rw [hcomplex, ht, hdp, hwD, intListToPoly_cons a (b :: t), _root_.Polynomial.map_add,
        _root_.Polynomial.map_mul, _root_.Polynomial.map_C, _root_.Polynomial.map_X, eval_add,
        eval_mul, eval_C, eval_X, eq_intCast, List.length_cons, pow_succ]
      push_cast; ring

/-- Correctness of `PaperLib.Polynomial.homEvalZ`: for any nonempty coefficient list and $D \ne 0$,
`PaperLib.Polynomial.homEvalZ coeffs ar ai D` computes
$D^{\mathrm{coeffs.length} - 1} P((a_r + a_i i) / D)$. -/
theorem homEvalZ_spec {coeffs : List ℤ} (hcoeffs : coeffs ≠ []) {ar ai D : ℤ} (hD : D ≠ 0) :
    let w : ℂ := ((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)
    ((homEvalZ coeffs ar ai D).1 : ℂ) + ((homEvalZ coeffs ar ai D).2 : ℂ) * Complex.I =
      (D : ℂ) ^ (coeffs.length - 1) * ((intListToPoly coeffs).map (Int.castRingHom ℂ)).eval w := by
  cases coeffs with
  | nil => exact absurd rfl hcoeffs
  | cons c cs => exact (homEvalZ_foldr_spec (c :: cs) ar ai D hD).2.2 c cs rfl

/-- Formal derivative of an integer coefficient list. -/
@[expose] def derivCoeffsZ : List ℤ → List ℤ
  | [] => []
  | _ :: cs => (cs.zipIdx 1).map fun (c, i) ↦ (i : ℤ) * c

@[simp]
theorem derivCoeffsZ_nil : derivCoeffsZ [] = [] := rfl

/-- Agreement of `PaperLib.Polynomial.derivCoeffsZ` with `Polynomial.derivative` on
`intListToPoly`. -/
@[simp]
theorem intListToPoly_derivCoeffsZ (coeffs : List ℤ) :
    intListToPoly (derivCoeffsZ coeffs) = (intListToPoly coeffs).derivative := by
  ext n
  cases coeffs with
  | nil => rw [derivCoeffsZ_nil, intListToPoly_nil, derivative_zero]
  | cons _ cs =>
    simp only [coeff_intListToPoly, derivCoeffsZ, List.getElem?_map, List.getElem?_zipIdx,
      coeff_derivative, List.getElem?_cons_succ]
    by_cases hn : n < cs.length
    · simp [hn, mul_comm, Nat.add_comm]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hn)]

/-- Pure-`ℤ` Newton-step root-proximity check at `(pt.1 + pt.2 * I) / D` with radius
`E_num / E_den` and degree bound `d`. -/
@[expose] def checkRootProxZ (coeffs : List ℤ) (d : ℕ) (D E_num E_den : ℤ) (pt : ℤ × ℤ) :
    Bool :=
  let (pr, pi) := homEvalZ coeffs pt.1 pt.2 D
  let (dr, di) := homEvalZ (derivCoeffsZ coeffs) pt.1 pt.2 D
  decide ((d : ℤ) ^ 2 * (pr ^ 2 + pi ^ 2) * E_den ^ 2 <
    E_num ^ 2 * D ^ 2 * (dr ^ 2 + di ^ 2))

private lemma norm_sq_int_add_mul_I (x y : ℤ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  have h : (x : ℂ) + (y : ℂ) * Complex.I =
      Complex.ofReal (x : ℝ) + Complex.ofReal (y : ℝ) * Complex.I := by simp
  rw [h, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

private lemma norm_sq_scaled_point (ar ai D : ℤ) (hD : (0 : ℝ) < D) :
    ‖((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)‖ ^ 2 =
      ((ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
  rw [norm_div, div_pow, norm_sq_int_add_mul_I]
  have hDn : ‖(D : ℂ)‖ = (D : ℝ) := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_of_nonneg hD.le]
  rw [hDn]

private lemma prox_ineq_of_checkRootProxZ {coeffs : List ℤ} {d : ℕ} {D E_num E_den ar ai : ℤ}
    (hlen : coeffs.length = d + 1) (hd : 0 < d) (hD : 0 < D) (hEnum : 0 < E_num)
    (hEden : 0 < E_den) (hcheck : checkRootProxZ coeffs d D E_num E_den (ar, ai) = true) :
    let P_C := (intListToPoly coeffs).map (Int.castRingHom ℂ)
    let w : ℂ := ((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)
    (d : ℝ) * ‖P_C.eval w‖ < ((E_num : ℝ) / (E_den : ℝ)) * ‖P_C.derivative.eval w‖ := by
  set P_C := (intListToPoly coeffs).map (Int.castRingHom ℂ)
  set w : ℂ := ((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)
  have hcoeffs_ne : coeffs ≠ [] := fun h0 ↦ by simp [h0] at hlen
  have hderiv_len : (derivCoeffsZ coeffs).length = d := by
    cases coeffs with
    | nil => exact absurd rfl hcoeffs_ne
    | cons _ cs => simp only [List.length_cons] at hlen; simp [derivCoeffsZ, Nat.succ.inj hlen]
  have hderiv_ne : derivCoeffsZ coeffs ≠ [] := fun h0 ↦ by
    rw [h0, List.length_nil] at hderiv_len; omega
  have hP_eval := homEvalZ_spec hcoeffs_ne (ar := ar) (ai := ai) hD.ne'
  have hP'_eval := homEvalZ_spec hderiv_ne (ar := ar) (ai := ai) hD.ne'
  rw [intListToPoly_derivCoeffsZ, ← _root_.Polynomial.derivative_map] at hP'_eval
  change _ = (D : ℂ) ^ (coeffs.length - 1) * P_C.eval w at hP_eval
  change _ = (D : ℂ) ^ ((derivCoeffsZ coeffs).length - 1) * P_C.derivative.eval w at hP'_eval
  rw [hlen, Nat.add_sub_cancel] at hP_eval
  rw [hderiv_len] at hP'_eval
  set pr := (homEvalZ coeffs ar ai D).1
  set pi := (homEvalZ coeffs ar ai D).2
  set dr := (homEvalZ (derivCoeffsZ coeffs) ar ai D).1
  set di := (homEvalZ (derivCoeffsZ coeffs) ar ai D).2
  have hcheck_Z :
      (d : ℤ) ^ 2 * (pr ^ 2 + pi ^ 2) * E_den ^ 2 <
        E_num ^ 2 * D ^ 2 * (dr ^ 2 + di ^ 2) := by
    simpa only [checkRootProxZ, decide_eq_true_eq] using hcheck
  have hcheck_R :
      (d : ℝ) ^ 2 * ((pr : ℝ) ^ 2 + (pi : ℝ) ^ 2) * (E_den : ℝ) ^ 2 <
        (E_num : ℝ) ^ 2 * (D : ℝ) ^ 2 * ((dr : ℝ) ^ 2 + (di : ℝ) ^ 2) := by
    exact_mod_cast hcheck_Z
  have hD_R : (0 : ℝ) < D := Int.cast_pos.mpr hD
  have hD_norm : ‖(D : ℂ)‖ = (D : ℝ) := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_of_nonneg hD_R.le]
  have hnorm_P : (pr : ℝ) ^ 2 + (pi : ℝ) ^ 2 = (D : ℝ) ^ (2 * d) * ‖P_C.eval w‖ ^ 2 := by
    rw [← norm_sq_int_add_mul_I pr pi, hP_eval, norm_mul, norm_pow, hD_norm, mul_pow,
      ← pow_mul, mul_comm d 2]
  have hnorm_P' :
      (dr : ℝ) ^ 2 + (di : ℝ) ^ 2 = (D : ℝ) ^ (2 * (d - 1)) * ‖P_C.derivative.eval w‖ ^ 2 := by
    rw [← norm_sq_int_add_mul_I dr di, hP'_eval, norm_mul, norm_pow, hD_norm, mul_pow,
      ← pow_mul, mul_comm (d - 1) 2]
  have hD_pow_eq : (D : ℝ) ^ 2 * (D : ℝ) ^ (2 * (d - 1)) = (D : ℝ) ^ (2 * d) := by
    rw [← pow_add, show 2 + 2 * (d - 1) = 2 * d by omega]
  rw [hnorm_P, hnorm_P'] at hcheck_R
  have hcheck_pow :
      (D : ℝ) ^ (2 * d) * ((d : ℝ) ^ 2 * ‖P_C.eval w‖ ^ 2 * (E_den : ℝ) ^ 2) <
        (D : ℝ) ^ (2 * d) * ((E_num : ℝ) ^ 2 * ‖P_C.derivative.eval w‖ ^ 2) := by
    calc
      (D : ℝ) ^ (2 * d) * ((d : ℝ) ^ 2 * ‖P_C.eval w‖ ^ 2 * (E_den : ℝ) ^ 2)
          = (d : ℝ) ^ 2 * ((D : ℝ) ^ (2 * d) * ‖P_C.eval w‖ ^ 2) * (E_den : ℝ) ^ 2 := by ring
      _ < (E_num : ℝ) ^ 2 * (D : ℝ) ^ 2 *
            ((D : ℝ) ^ (2 * (d - 1)) * ‖P_C.derivative.eval w‖ ^ 2) := hcheck_R
      _ = ((D : ℝ) ^ 2 * (D : ℝ) ^ (2 * (d - 1))) *
            ((E_num : ℝ) ^ 2 * ‖P_C.derivative.eval w‖ ^ 2) := by ring
      _ = (D : ℝ) ^ (2 * d) * ((E_num : ℝ) ^ 2 * ‖P_C.derivative.eval w‖ ^ 2) := by
            rw [hD_pow_eq]
  have hsq_lt :
      ((d : ℝ) * ‖P_C.eval w‖ * (E_den : ℝ)) ^ 2 <
        ((E_num : ℝ) * ‖P_C.derivative.eval w‖) ^ 2 := by
    have := lt_of_mul_lt_mul_left hcheck_pow (pow_pos hD_R _).le
    linarith
  have hEden_R : (0 : ℝ) < E_den := Int.cast_pos.mpr hEden
  have hlin_lt :
      (d : ℝ) * ‖P_C.eval w‖ * (E_den : ℝ) < (E_num : ℝ) * ‖P_C.derivative.eval w‖ :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  dsimp only
  rw [div_mul_eq_mul_div, lt_div_iff₀ hEden_R]
  exact hlin_lt

/-- Soundness of `PaperLib.Polynomial.checkRootProxZ`: a passing check guarantees a complex root
`β` of `intListToPoly coeffs` within `E_num / E_den` of `(ar + ai * I) / D`. -/
theorem exists_root_of_checkRootProxZ {coeffs : List ℤ} {d : ℕ} {D E_num E_den ar ai : ℤ}
    (hlen : coeffs.length = d + 1) (hd : 0 < d) (hD : 0 < D) (hEnum : 0 < E_num)
    (hEden : 0 < E_den) (hcheck : checkRootProxZ coeffs d D E_num E_den (ar, ai) = true) :
    ∃ β : ℂ, (intListToPoly coeffs).aeval β = 0 ∧
      ‖β - (((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ))‖ < (E_num : ℝ) / (E_den : ℝ) := by
  set P : ℤ[X] := intListToPoly coeffs
  set P_C : ℂ[X] := P.map (Int.castRingHom ℂ)
  set w : ℂ := ((ar : ℂ) + (ai : ℂ) * Complex.I) / (D : ℂ)
  have hprox_d := prox_ineq_of_checkRootProxZ hlen hd hD hEnum hEden hcheck
  change (d : ℝ) * ‖P_C.eval w‖ < ((E_num : ℝ) / (E_den : ℝ)) * ‖P_C.derivative.eval w‖ at hprox_d
  have hEnum_R : (0 : ℝ) < E_num := Int.cast_pos.mpr hEnum
  have hEden_R : (0 : ℝ) < E_den := Int.cast_pos.mpr hEden
  have hP'_pos : 0 < ‖P_C.derivative.eval w‖ := by
    have h0 : 0 ≤ (d : ℝ) * ‖P_C.eval w‖ := by positivity
    exact pos_of_mul_pos_right (h0.trans_lt hprox_d) (div_pos hEnum_R hEden_R).le
  have hP_deg_pos : 0 < P_C.natDegree := by
    by_contra h0
    have hder0 : P_C.derivative = 0 := derivative_eq_zero.mpr (Nat.eq_zero_of_not_pos h0)
    rw [hder0, eval_zero, norm_zero] at hP'_pos
    exact lt_irrefl 0 hP'_pos
  have hP_deg_le : P_C.natDegree ≤ d := by
    refine (natDegree_map_le).trans (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    rw [coeff_intListToPoly, List.getElem?_eq_none (by omega), Option.getD_none]
  obtain ⟨β, hβ_mem, hβ_le⟩ := exists_root_norm_mul_le_natDegree_mul hP_deg_pos w
  have hP_deg_R : (P_C.natDegree : ℝ) ≤ d := Nat.cast_le.mpr hP_deg_le
  have hprox_w : (P_C.natDegree : ℝ) * ‖P_C.eval w‖ <
      ((E_num : ℝ) / (E_den : ℝ)) * ‖P_C.derivative.eval w‖ :=
    (by gcongr : (P_C.natDegree : ℝ) * ‖P_C.eval w‖ ≤ (d : ℝ) * ‖P_C.eval w‖).trans_lt hprox_d
  have hβ_dist : ‖β - w‖ < (E_num : ℝ) / (E_den : ℝ) :=
    (mul_lt_mul_iff_left₀ hP'_pos).mp (hβ_le.trans_lt hprox_w)
  have hβ_aeval : P.aeval β = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact isRoot_of_mem_roots hβ_mem
  exact ⟨β, hβ_aeval, hβ_dist⟩

/-- Pure-`ℤ` pairwise disc-separation check for points scaled by `D` with radius `E_num / E_den`.
-/
@[expose] def checkPairSepZ (D E_num E_den : ℤ) : List (ℤ × ℤ) → Bool
  | [] => true
  | p :: ps =>
    ps.all (fun q ↦
      decide (4 * E_num ^ 2 * D ^ 2 ≤ ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * E_den ^ 2)) &&
    checkPairSepZ D E_num E_den ps

private lemma checkPairSepZ_spec {D E_num E_den : ℤ} :
    ∀ {pts : List (ℤ × ℤ)}, checkPairSepZ D E_num E_den pts = true →
      ∀ (j k : Fin pts.length), j ≠ k →
        4 * E_num ^ 2 * D ^ 2 ≤
          ((pts[j].1 - pts[k].1) ^ 2 + (pts[j].2 - pts[k].2) ^ 2) * E_den ^ 2
  | [], _, j, _, _ => Fin.elim0 j
  | p :: ps, h, j, k, hne => by
    simp only [checkPairSepZ, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hall, htail⟩
    have hsymm (a b : ℤ × ℤ) :
        ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * E_den ^ 2 =
          ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * E_den ^ 2 := by ring
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact absurd rfl hne
      | succ k' => exact hall ps[k'] (List.getElem_mem k'.isLt)
    | succ j' =>
      cases k using Fin.cases with
      | zero => rw [hsymm]; exact hall ps[j'] (List.getElem_mem j'.isLt)
      | succ k' => exact checkPairSepZ_spec htail j' k' (fun heq ↦ hne (congrArg Fin.succ heq))

/-- Pure-`ℤ` check that the disc `B((ar + ai * I) / D, E_num / E_den)` avoids `(0, +∞)`. -/
@[expose] def checkNoPosRootZ (D E_num E_den : ℤ) (pt : ℤ × ℤ) : Bool :=
  decide (E_num * D ≤ |pt.2| * E_den ∨ pt.1 * E_den ≤ -(E_num * D))

/-- Pure-`ℤ` check that `loN / normDen ≤ ‖(pt.1 + pt.2 * I) / D‖ ≤ hiN / normDen` with
`0 ≤ loN, hiN`. -/
@[expose] def checkNormBoundsZ (D normDen : ℤ) (pt : ℤ × ℤ) (loN hiN : ℤ) : Bool :=
  decide (0 ≤ loN) && decide (0 ≤ hiN) &&
    decide (loN ^ 2 * D ^ 2 ≤ (pt.1 ^ 2 + pt.2 ^ 2) * normDen ^ 2) &&
    decide ((pt.1 ^ 2 + pt.2 ^ 2) * normDen ^ 2 ≤ hiN ^ 2 * D ^ 2)

/-- Complete pure-`ℤ` disjoint-disc certificate verifier for monic degree-`d` polynomials: checks
degree/monicity, `PaperLib.Polynomial.checkRootProxZ`, `PaperLib.Polynomial.checkPairSepZ`,
optional `PaperLib.Polynomial.checkNoPosRootZ`, `PaperLib.Polynomial.checkNormBoundsZ` (at
`normDen = E_den`), and rational lower/upper bounds `[M_lo_num / M_den, M_hi_num / M_den]` on
the Mahler measure. -/
@[expose] def disjointDiscCertBool (coeffs : List ℤ) (d : ℕ)
    (D E_num E_den M_lo_num M_hi_num M_den : ℤ) (noPos : Bool)
    (triples : List (ℤ × ℤ × ℤ × ℤ)) : Bool :=
  let pts := triples.map fun t ↦ (t.1, t.2.1)
  let prodLo := (triples.map fun t ↦ max E_den (t.2.2.1 - E_num)).prod
  let prodHi := (triples.map fun t ↦ max E_den (t.2.2.2 + E_num)).prod
  (coeffs.length == d + 1) &&
  (coeffs.getLastD 0 == 1) &&
  (triples.length == d) &&
  pts.all (checkRootProxZ coeffs d D E_num E_den) &&
  checkPairSepZ D E_num E_den pts &&
  (!noPos || pts.all (checkNoPosRootZ D E_num E_den)) &&
  triples.all (fun t ↦ checkNormBoundsZ D E_den (t.1, t.2.1) t.2.2.1 t.2.2.2) &&
  decide (M_lo_num * E_den ^ d ≤ prodLo * M_den) &&
  decide (prodHi * M_den ≤ M_hi_num * E_den ^ d)

private lemma getLastD_eq_getElem?_getD_int :
    ∀ l : List ℤ, l.getLastD 0 = l[l.length - 1]?.getD 0
  | [] | [_] => rfl
  | _ :: b :: t => by simpa [List.getLastD] using getLastD_eq_getElem?_getD_int (b :: t)

private lemma monic_and_natDegree_of_list {coeffs : List ℤ} {d : ℕ}
    (hlen : coeffs.length = d + 1) (hlast : coeffs.getLastD 0 = 1) :
    (intListToPoly coeffs).Monic ∧ (intListToPoly coeffs).natDegree = d := by
  have hdeg : (intListToPoly coeffs).natDegree = d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · rw [coeff_intListToPoly, List.getElem?_eq_none (by omega), Option.getD_none]
    · rw [coeff_intListToPoly, show d = coeffs.length - 1 by omega,
        ← getLastD_eq_getElem?_getD_int, hlast]
      exact one_ne_zero
  refine ⟨?_, hdeg⟩
  rw [Monic, leadingCoeff, hdeg, coeff_intListToPoly, show d = coeffs.length - 1 by omega,
    ← getLastD_eq_getElem?_getD_int, hlast]

private lemma cast_list_prod_int (l : List ℤ) :
    ((l.prod : ℤ) : ℝ) = (l.map (Int.cast : ℤ → ℝ)).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma fin_list_prod_eq {α β : Type*} [CommMonoid α] (f : β → α) :
    ∀ l : List β, (∏ k : Fin l.length, f l[k.1]) = (l.map f).prod
  | [] => by simp
  | a :: t => by
    change (∏ k : Fin (t.length + 1), f (a :: t)[k.1]) = _
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons]
    congr 1
    exact fin_list_prod_eq f t

private lemma cert_setup {coeffs : List ℤ} {d : ℕ} {D E_num E_den : ℤ}
    (hd : 0 < d) (hD : 0 < D) (hEnum : 0 < E_num) (hEden : 0 < E_den)
    {triples : List (ℤ × ℤ × ℤ × ℤ)}
    (hlen_c : coeffs.length = d + 1) (hlast : coeffs.getLastD 0 = 1)
    (hlen_t : triples.length = d)
    (hprox_all : (triples.map fun t ↦ (t.1, t.2.1)).all
      (checkRootProxZ coeffs d D E_num E_den) = true)
    (hsep_all : checkPairSepZ D E_num E_den (triples.map fun t ↦ (t.1, t.2.1)) = true) :
    let P_C := (intListToPoly coeffs).map (Int.castRingHom ℂ)
    let r : Fin P_C.natDegree → ℂ := fun k ↦
      let t := triples[k.1]'(by
        have h := monic_and_natDegree_of_list hlen_c hlast
        have hC : P_C.natDegree = d := by rw [h.1.natDegree_map, h.2]
        omega)
      ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I) / (D : ℂ)
    P_C.Monic ∧ P_C.natDegree = d ∧
      (∀ k, (P_C.natDegree : ℝ) * ‖P_C.eval (r k)‖ <
        ((E_num : ℝ) / (E_den : ℝ)) * ‖P_C.derivative.eval (r k)‖) ∧
      (∀ j k, j ≠ k →
        ((E_num : ℝ) / (E_den : ℝ)) + ((E_num : ℝ) / (E_den : ℝ)) ≤ ‖r j - r k‖) := by
  have ⟨hP_monic, hP_deg⟩ := monic_and_natDegree_of_list hlen_c hlast
  set P_C := (intListToPoly coeffs).map (Int.castRingHom ℂ)
  have hPC_monic : P_C.Monic := hP_monic.map (Int.castRingHom ℂ)
  have hPC_deg : P_C.natDegree = d := by rw [hP_monic.natDegree_map, hP_deg]
  have hD_R : (0 : ℝ) < D := Int.cast_pos.mpr hD
  let pts := triples.map fun t ↦ (t.1, t.2.1)
  have hpts_len : pts.length = d := by simp [pts, hlen_t]
  refine ⟨hPC_monic, hPC_deg, fun k ↦ ?_, fun j k hne ↦ ?_⟩
  · have hk_lt : k.1 < triples.length := by rw [hlen_t, ← hPC_deg]; exact k.isLt
    set t := triples[k.1]'hk_lt
    have hmem : (t.1, t.2.1) ∈ pts := List.mem_map.mpr ⟨t, List.getElem_mem hk_lt, rfl⟩
    have hchk := (List.all_eq_true.mp hprox_all) (t.1, t.2.1) hmem
    have hprox_k := prox_ineq_of_checkRootProxZ hlen_c hd hD hEnum hEden hchk
    rwa [← hPC_deg] at hprox_k
  · have hj_lt : j.1 < pts.length := by rw [hpts_len, ← hPC_deg]; exact j.isLt
    have hk_lt : k.1 < pts.length := by rw [hpts_len, ← hPC_deg]; exact k.isLt
    have hne_fin : (⟨j.1, hj_lt⟩ : Fin pts.length) ≠ ⟨k.1, hk_lt⟩ :=
      fun hEq ↦ hne (Fin.ext (Fin.mk.inj hEq))
    have hsep_int := checkPairSepZ_spec hsep_all ⟨j.1, hj_lt⟩ ⟨k.1, hk_lt⟩ hne_fin
    simp only [Fin.getElem_fin, List.getElem_map] at hsep_int
    have hj_t : j.1 < triples.length := by rw [hlen_t, ← hPC_deg]; exact j.isLt
    have hk_t : k.1 < triples.length := by rw [hlen_t, ← hPC_deg]; exact k.isLt
    have hsep_R :
        4 * (E_num : ℝ) ^ 2 * (D : ℝ) ^ 2 ≤
          (((triples[j.1].1 : ℝ) - triples[k.1].1) ^ 2 +
            ((triples[j.1].2.1 : ℝ) - triples[k.1].2.1) ^ 2) * (E_den : ℝ) ^ 2 := by
      exact_mod_cast hsep_int
    set tj := triples[j.1]'hj_t
    set tk := triples[k.1]'hk_t
    have hdiff :
        (((tj.1 : ℂ) + (tj.2.1 : ℂ) * Complex.I) / (D : ℂ)) -
          (((tk.1 : ℂ) + (tk.2.1 : ℂ) * Complex.I) / (D : ℂ)) =
        (((tj.1 - tk.1 : ℤ) : ℂ) + ((tj.2.1 - tk.2.1 : ℤ) : ℂ) * Complex.I) / (D : ℂ) := by
      push_cast; ring
    have hnorm_diff :
        ‖(((tj.1 : ℂ) + (tj.2.1 : ℂ) * Complex.I) / (D : ℂ)) -
          (((tk.1 : ℂ) + (tk.2.1 : ℂ) * Complex.I) / (D : ℂ))‖ ^ 2 =
        (((tj.1 : ℝ) - tk.1) ^ 2 + ((tj.2.1 : ℝ) - tk.2.1) ^ 2) / (D : ℝ) ^ 2 := by
      rw [hdiff, norm_sq_scaled_point _ _ _ hD_R]
      push_cast; ring
    have hsq_le :
        ((E_num : ℝ) / (E_den : ℝ) + (E_num : ℝ) / (E_den : ℝ)) ^ 2 ≤
          ‖(((tj.1 : ℂ) + (tj.2.1 : ℂ) * Complex.I) / (D : ℂ)) -
            (((tk.1 : ℂ) + (tk.2.1 : ℂ) * Complex.I) / (D : ℂ))‖ ^ 2 := by
      rw [hnorm_diff, ← two_mul, mul_pow, div_pow, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq_le

/-- Soundness of `PaperLib.Polynomial.disjointDiscCertBool` for Mahler measure upper and lower
bounds. -/
theorem disjointDiscCert_mahlerMeasure_bounds {coeffs : List ℤ} {d : ℕ}
    {D E_num E_den M_lo_num M_hi_num M_den : ℤ} {noPos : Bool}
    {triples : List (ℤ × ℤ × ℤ × ℤ)}
    (hd : 0 < d) (hD : 0 < D) (hEnum : 0 < E_num) (hEden : 0 < E_den) (hMden : 0 < M_den)
    (hcert : disjointDiscCertBool coeffs d D E_num E_den M_lo_num M_hi_num M_den noPos
      triples = true) :
    (M_lo_num : ℝ) / (M_den : ℝ) ≤ ((intListToPoly coeffs).map (Int.castRingHom ℂ)).mahlerMeasure ∧
      ((intListToPoly coeffs).map (Int.castRingHom ℂ)).mahlerMeasure ≤
        (M_hi_num : ℝ) / (M_den : ℝ) := by
  simp only [disjointDiscCertBool, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  rcases hcert with
    ⟨⟨⟨⟨⟨⟨⟨⟨hlen_c, hlast⟩, hlen_t⟩, hprox_all⟩, hsep_all⟩, _⟩, hnorms⟩, hlo_prod⟩, hhi_prod⟩
  rw [List.all_eq_true] at hnorms
  set P_C := (intListToPoly coeffs).map (Int.castRingHom ℂ)
  obtain ⟨hPC_monic, hPC_deg, hprox, hsep⟩ :=
    cert_setup hd hD hEnum hEden hlen_c hlast hlen_t hprox_all hsep_all
  have hPC_deg_pos : 0 < P_C.natDegree := by rw [hPC_deg]; exact hd
  set ε : Fin P_C.natDegree → ℝ := fun _ ↦ (E_num : ℝ) / (E_den : ℝ)
  have hD_R : (0 : ℝ) < D := Int.cast_pos.mpr hD
  have hEnum_R : (0 : ℝ) < E_num := Int.cast_pos.mpr hEnum
  have hEden_R : (0 : ℝ) < E_den := Int.cast_pos.mpr hEden
  have hMden_R : (0 : ℝ) < M_den := Int.cast_pos.mpr hMden
  have hε : ∀ k, 0 < ε k := fun _ ↦ div_pos hEnum_R hEden_R
  let r : Fin P_C.natDegree → ℂ := fun k ↦
    let t := triples[k.1]'(by rw [hlen_t, ← hPC_deg]; exact k.isLt)
    ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I) / (D : ℂ)
  obtain ⟨hm_lo, hm_hi⟩ :=
    mahlerMeasure_bounds_of_disjoint_discs hPC_monic hPC_deg_pos r ε hε hprox hsep
  have hnorm_item : ∀ k : Fin P_C.natDegree,
      let t := triples[k.1]'(by rw [hlen_t, ← hPC_deg]; exact k.isLt)
      ((max E_den (t.2.2.1 - E_num) : ℤ) : ℝ) / (E_den : ℝ) ≤ max 1 (‖r k‖ - ε k) ∧
        max 1 (‖r k‖ + ε k) ≤ ((max E_den (t.2.2.2 + E_num) : ℤ) : ℝ) / (E_den : ℝ) := by
    intro k
    have hk_lt : k.1 < triples.length := by rw [hlen_t, ← hPC_deg]; exact k.isLt
    set t := triples[k.1]'hk_lt
    have hnb := hnorms t (List.getElem_mem hk_lt)
    simp only [checkNormBoundsZ, Bool.and_eq_true, decide_eq_true_eq] at hnb
    rcases hnb with ⟨⟨⟨_, hhi0⟩, hlo_sq⟩, hhi_sq⟩
    have hhi0_R : (0 : ℝ) ≤ t.2.2.2 := by exact_mod_cast hhi0
    have hlo_sq_R : (t.2.2.1 : ℝ) ^ 2 * (D : ℝ) ^ 2 ≤
        ((t.1 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2) * (E_den : ℝ) ^ 2 := by exact_mod_cast hlo_sq
    have hhi_sq_R : ((t.1 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2) * (E_den : ℝ) ^ 2 ≤
        (t.2.2.2 : ℝ) ^ 2 * (D : ℝ) ^ 2 := by exact_mod_cast hhi_sq
    have hrk_sq : ‖r k‖ ^ 2 = ((t.1 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2) / (D : ℝ) ^ 2 :=
      norm_sq_scaled_point t.1 t.2.1 D hD_R
    have hlo_r : (t.2.2.1 : ℝ) / (E_den : ℝ) ≤ ‖r k‖ := by
      have hsq : ((t.2.2.1 : ℝ) / (E_den : ℝ)) ^ 2 ≤ ‖r k‖ ^ 2 := by
        rw [hrk_sq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        exact hlo_sq_R
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    have hhi_r : ‖r k‖ ≤ (t.2.2.2 : ℝ) / (E_den : ℝ) := by
      have hsq : ‖r k‖ ^ 2 ≤ ((t.2.2.2 : ℝ) / (E_den : ℝ)) ^ 2 := by
        rw [hrk_sq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        exact hhi_sq_R
      exact le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg hhi0_R hEden_R.le) hsq
    have hmax_div (a : ℝ) : max (E_den : ℝ) a / (E_den : ℝ) = max 1 (a / (E_den : ℝ)) := by
      rcases le_total (E_den : ℝ) a with h | h
      · rw [max_eq_right h, max_eq_right ((one_le_div hEden_R).mpr h)]
      · rw [max_eq_left h, div_self hEden_R.ne', max_eq_left ((div_le_one hEden_R).mpr h)]
    have hmax_lo :
        ((max E_den (t.2.2.1 - E_num) : ℤ) : ℝ) / (E_den : ℝ) =
          max 1 (((t.2.2.1 : ℝ) - (E_num : ℝ)) / (E_den : ℝ)) := by
      push_cast [Int.cast_max]; exact hmax_div _
    have hmax_hi :
        ((max E_den (t.2.2.2 + E_num) : ℤ) : ℝ) / (E_den : ℝ) =
          max 1 (((t.2.2.2 : ℝ) + (E_num : ℝ)) / (E_den : ℝ)) := by
      push_cast [Int.cast_max]; exact hmax_div _
    constructor
    · rw [hmax_lo]; refine max_le_max_left 1 ?_; dsimp only [ε]; rw [sub_div]; linarith
    · rw [hmax_hi]; refine max_le_max_left 1 ?_; dsimp only [ε]; rw [add_div]; linarith
  have hprod_eq (f : (ℤ × ℤ × ℤ × ℤ) → ℝ) :
      (∏ k : Fin P_C.natDegree,
          f (triples[k.1]'(by rw [hlen_t, ← hPC_deg]; exact k.isLt)) / (E_den : ℝ)) =
        ((triples.map f).prod) / (E_den : ℝ) ^ d := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (E_den : ℝ) ^ P_C.natDegree = (E_den : ℝ) ^ d by rw [hPC_deg]]
    congr 1
    have hlen_eq : P_C.natDegree = triples.length := by rw [hPC_deg, hlen_t]
    rw [Fintype.prod_equiv (finCongr hlen_eq)
      (fun k : Fin P_C.natDegree ↦ f triples[k.1])
      (fun k : Fin triples.length ↦ f triples[k.1]) (fun _ ↦ rfl)]
    exact fin_list_prod_eq f triples
  have hprod_lo_le :
      (((triples.map fun t ↦ max E_den (t.2.2.1 - E_num)).prod : ℤ) : ℝ) / (E_den : ℝ) ^ d ≤
        ∏ k : Fin P_C.natDegree, max 1 (‖r k‖ - ε k) := by
    have h := hprod_eq (fun t ↦ ((max E_den (t.2.2.1 - E_num) : ℤ) : ℝ))
    rw [cast_list_prod_int, List.map_map]
    change (List.map (fun t ↦ ((max E_den (t.2.2.1 - E_num) : ℤ) : ℝ)) triples).prod /
        (E_den : ℝ) ^ d ≤ _
    rw [← h]
    refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ (hnorm_item k).1)
    exact div_nonneg (by exact_mod_cast (le_max_left E_den _ : E_den ≤ _).trans' hEden.le)
      hEden_R.le
  have hprod_hi_le :
      ∏ k : Fin P_C.natDegree, max 1 (‖r k‖ + ε k) ≤
        (((triples.map fun t ↦ max E_den (t.2.2.2 + E_num)).prod : ℤ) : ℝ) / (E_den : ℝ) ^ d := by
    have h := hprod_eq (fun t ↦ ((max E_den (t.2.2.2 + E_num) : ℤ) : ℝ))
    rw [cast_list_prod_int, List.map_map]
    change _ ≤ (List.map (fun t ↦ ((max E_den (t.2.2.2 + E_num) : ℤ) : ℝ)) triples).prod /
        (E_den : ℝ) ^ d
    rw [← h]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left 1 _))
      (fun k _ ↦ (hnorm_item k).2)
  have hlo_R :
      (M_lo_num : ℝ) * (E_den : ℝ) ^ d ≤
        (((triples.map fun t ↦ max E_den (t.2.2.1 - E_num)).prod : ℤ) : ℝ) * (M_den : ℝ) := by
    exact_mod_cast hlo_prod
  have hhi_R :
      (((triples.map fun t ↦ max E_den (t.2.2.2 + E_num)).prod : ℤ) : ℝ) * (M_den : ℝ) ≤
        (M_hi_num : ℝ) * (E_den : ℝ) ^ d := by
    exact_mod_cast hhi_prod
  have hEden_pow_pos : (0 : ℝ) < (E_den : ℝ) ^ d := pow_pos hEden_R d
  constructor
  · exact ((div_le_div_iff₀ hMden_R hEden_pow_pos).mpr hlo_R).trans (hprod_lo_le.trans hm_lo)
  · exact hm_hi.trans (hprod_hi_le.trans ((div_le_div_iff₀ hEden_pow_pos hMden_R).mpr hhi_R))

/-- Soundness of `PaperLib.Polynomial.disjointDiscCertBool` with `noPos = true` for positive
real-root exclusion. -/
theorem disjointDiscCert_no_pos_real_roots {coeffs : List ℤ} {d : ℕ}
    {D E_num E_den M_lo_num M_hi_num M_den : ℤ} {triples : List (ℤ × ℤ × ℤ × ℤ)}
    (hd : 0 < d) (hD : 0 < D) (hEnum : 0 < E_num) (hEden : 0 < E_den)
    (hcert : disjointDiscCertBool coeffs d D E_num E_den M_lo_num M_hi_num M_den true
      triples = true) :
    ∀ x : ℝ, 0 < x → (intListToPoly coeffs).aeval x ≠ 0 := by
  simp only [disjointDiscCertBool, Bool.and_eq_true, beq_iff_eq, Bool.not_true,
    Bool.false_or] at hcert
  rcases hcert with
    ⟨⟨⟨⟨⟨⟨⟨⟨hlen_c, hlast⟩, hlen_t⟩, hprox_all⟩, hsep_all⟩, hnoPos_all⟩, _⟩, _⟩, _⟩
  rw [List.all_eq_true] at hnoPos_all
  set P_C := (intListToPoly coeffs).map (Int.castRingHom ℂ)
  obtain ⟨hPC_monic, hPC_deg, hprox, hsep⟩ :=
    cert_setup hd hD hEnum hEden hlen_c hlast hlen_t hprox_all hsep_all
  have hPC_deg_pos : 0 < P_C.natDegree := by rw [hPC_deg]; exact hd
  set ε : Fin P_C.natDegree → ℝ := fun _ ↦ (E_num : ℝ) / (E_den : ℝ)
  have hD_R : (0 : ℝ) < D := Int.cast_pos.mpr hD
  have hEnum_R : (0 : ℝ) < E_num := Int.cast_pos.mpr hEnum
  have hEden_R : (0 : ℝ) < E_den := Int.cast_pos.mpr hEden
  have hε : ∀ k, 0 < ε k := fun _ ↦ div_pos hEnum_R hEden_R
  let r : Fin P_C.natDegree → ℂ := fun k ↦
    let t := triples[k.1]'(by rw [hlen_t, ← hPC_deg]; exact k.isLt)
    ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I) / (D : ℂ)
  have hloc : ∀ k, ε k ≤ |(r k).im| ∨ (r k).re ≤ -ε k := by
    intro k
    have hk_lt : k.1 < triples.length := by rw [hlen_t, ← hPC_deg]; exact k.isLt
    set t := triples[k.1]'hk_lt
    have hmem : (t.1, t.2.1) ∈ triples.map fun u ↦ (u.1, u.2.1) :=
      List.mem_map.mpr ⟨t, List.getElem_mem hk_lt, rfl⟩
    have hchk := decide_eq_true_eq.mp (hnoPos_all (t.1, t.2.1) hmem)
    have hrk_eq : r k = ((t.1 : ℝ) / (D : ℝ) : ℂ) + ((t.2.1 : ℝ) / (D : ℝ) : ℂ) * Complex.I := by
      dsimp only [r, t]; push_cast; ring
    have hre : (r k).re = (t.1 : ℝ) / (D : ℝ) := by rw [hrk_eq]; simp
    have him : (r k).im = (t.2.1 : ℝ) / (D : ℝ) := by rw [hrk_eq]; simp
    rcases hchk with himZ | hreZ
    · left
      have himR : (E_num : ℝ) * (D : ℝ) ≤ |(t.2.1 : ℝ)| * (E_den : ℝ) := by exact_mod_cast himZ
      rw [him, abs_div, abs_of_pos hD_R]
      exact (div_le_div_iff₀ hEden_R hD_R).mpr himR
    · right
      have hreR : (t.1 : ℝ) * (E_den : ℝ) ≤ -((E_num : ℝ) * (D : ℝ)) := by exact_mod_cast hreZ
      rw [hre]
      dsimp only [ε]
      rw [div_le_iff₀ hD_R, neg_mul, div_mul_eq_mul_div, ← neg_div, le_div_iff₀ hEden_R]
      exact hreR
  have hno := no_pos_real_roots_of_disjoint_discs hPC_monic hPC_deg_pos r ε hε hprox hsep hloc
  intro x hx hxeval
  apply hno x hx
  have hhom := ((intListToPoly coeffs).hom_eval₂ (algebraMap ℤ ℝ) Complex.ofRealHom x).symm
  have hcomp : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [hcomp, eval₂_eq_eval_map] at hhom
  change P_C.eval (x : ℂ) = ((intListToPoly coeffs).aeval x : ℂ) at hhom
  rw [hhom, hxeval, Complex.ofReal_zero]

end IntegerVerifier

/-! ### Balanced Binary Tree `BVec` and Fast Chunked Divisibility Check -/

section BalancedTreeAndChunks

/-- Balanced binary tree container supporting $O(\log N)$ indexing and shallow-depth kernel
universal quantification. -/
inductive BVec (α : Type*) where
  /-- Leaf node carrying a single element. -/
  | leaf : α → BVec α
  /-- Internal binary node with left and right subtrees. -/
  | pair : BVec α → BVec α → BVec α

/-- Predicate checking that `t : BVec α` is a complete binary tree of exact height `h`. -/
@[expose] def BVec.isFull {α : Type*} : ℕ → BVec α → Bool
  | 0, .leaf _ => true
  | h + 1, .pair l r => l.isFull h && r.isFull h
  | _, _ => false

@[simp]
theorem BVec.isFull_leaf {α : Type*} (a : α) : (BVec.leaf a).isFull 0 = true := rfl

@[simp]
theorem BVec.isFull_pair {α : Type*} (h : ℕ) (l r : BVec α) :
    (BVec.pair l r).isFull (h + 1) = (l.isFull h && r.isFull h) := rfl

/-- Indexed lookup in a balanced binary tree `t : BVec α` of height `h`. -/
@[expose] def BVec.get {α : Type*} : ℕ → BVec α → ℕ → α
  | _, .leaf a, _ => a
  | 0, .pair l _, _ => l.get 0 0
  | h + 1, .pair l r, k =>
    let half := 2 ^ h
    if k < half then l.get h k else r.get h (k - half)

@[simp]
theorem BVec.get_leaf {α : Type*} (h : ℕ) (a : α) (k : ℕ) :
    (BVec.leaf a).get h k = a := by
  cases h <;> rfl

/-- Shallow-depth universal predicate check across all leaves of `t : BVec α` at height `h`,
starting at index offset `base * 2 ^ h`. -/
@[expose] def BVec.allIdx {α : Type*} (p : ℕ → α → Bool) : ℕ → ℕ → BVec α → Bool
  | 0, base, .leaf a => p base a
  | h + 1, base, .pair l r =>
    l.allIdx p h (2 * base) && r.allIdx p h (2 * base + 1)
  | _, _, _ => false

/-- Exact soundness and completeness of `PaperLib.Polynomial.BVec.allIdx`. -/
theorem BVec.allIdx_eq_true_iff {α : Type*} (p : ℕ → α → Bool) :
    ∀ (h base : ℕ) (t : BVec α),
      t.allIdx p h base = true ↔
        t.isFull h = true ∧ ∀ k < 2 ^ h, p (base * 2 ^ h + k) (t.get h k) = true
  | 0, base, .leaf a => by simp [BVec.allIdx, BVec.get]
  | 0, _, .pair _ _ => by simp [BVec.allIdx, BVec.isFull]
  | _ + 1, _, .leaf _ => by simp [BVec.allIdx, BVec.isFull]
  | h + 1, base, .pair l r => by
    have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; ring
    simp only [BVec.allIdx, BVec.isFull_pair, Bool.and_eq_true]
    rw [BVec.allIdx_eq_true_iff p h (2 * base) l,
      BVec.allIdx_eq_true_iff p h (2 * base + 1) r]
    constructor
    · rintro ⟨⟨hlf, hl⟩, ⟨hrf, hr⟩⟩
      refine ⟨⟨hlf, hrf⟩, fun k hk ↦ ?_⟩
      dsimp only [BVec.get]
      rw [hpow] at hk
      split_ifs with hlt
      · rw [show base * 2 ^ (h + 1) + k = 2 * base * 2 ^ h + k by rw [hpow]; ring]
        exact hl k hlt
      · have hge : 2 ^ h ≤ k := Nat.not_lt.mp hlt
        rw [show base * 2 ^ (h + 1) + k = (2 * base + 1) * 2 ^ h + (k - 2 ^ h) by
          rw [hpow]; zify [hge]; ring]
        exact hr (k - 2 ^ h) (by omega)
    · rintro ⟨⟨hlf, hrf⟩, hall⟩
      refine ⟨⟨hlf, fun k hk ↦ ?_⟩, ⟨hrf, fun k hk ↦ ?_⟩⟩
      · have h1 := hall k (by rw [hpow]; omega)
        dsimp only [BVec.get] at h1
        rw [ite_eq_left hk] at h1
        rwa [show 2 * base * 2 ^ h + k = base * 2 ^ (h + 1) + k by rw [hpow]; ring]
      · have h1 := hall (2 ^ h + k) (by rw [hpow]; omega)
        dsimp only [BVec.get] at h1
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at h1
        rwa [show (2 * base + 1) * 2 ^ h + k = base * 2 ^ (h + 1) + (2 ^ h + k) by
          rw [hpow]; ring]

/-- Balanced binary-tree universal verifier for `p : ℕ → Bool` over `[base * 2^h, (base+1) * 2^h)`.
-/
@[expose] def checkRangeTree (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, k => p k
  | h + 1, k => checkRangeTree p h (2 * k) && checkRangeTree p h (2 * k + 1)

/-- Exact soundness and completeness of `PaperLib.Polynomial.checkRangeTree`. -/
theorem checkRangeTree_eq_true_iff (p : ℕ → Bool) :
    ∀ (h base : ℕ), checkRangeTree p h base = true ↔ ∀ k < 2 ^ h, p (base * 2 ^ h + k) = true
  | 0, base => by simp [checkRangeTree]
  | h + 1, base => by
    have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; ring
    simp only [checkRangeTree, Bool.and_eq_true]
    rw [checkRangeTree_eq_true_iff p h (2 * base), checkRangeTree_eq_true_iff p h (2 * base + 1)]
    constructor
    · rintro ⟨hl, hr⟩ k hk
      rw [hpow] at hk
      rcases lt_or_ge k (2 ^ h) with hlt | hge
      · rw [show base * 2 ^ (h + 1) + k = 2 * base * 2 ^ h + k by rw [hpow]; ring]
        exact hl k hlt
      · rw [show base * 2 ^ (h + 1) + k = (2 * base + 1) * 2 ^ h + (k - 2 ^ h) by
          rw [hpow]; zify [hge]; ring]
        exact hr (k - 2 ^ h) (by omega)
    · intro hall
      constructor
      · intro k hk
        rw [show 2 * base * 2 ^ h + k = base * 2 ^ (h + 1) + k by rw [hpow]; ring]
        exact hall k (by rw [hpow]; omega)
      · intro k hk
        rw [show (2 * base + 1) * 2 ^ h + k = base * 2 ^ (h + 1) + (2 ^ h + k) by
          rw [hpow]; ring]
        exact hall (2 ^ h + k) (by rw [hpow]; omega)

/-- 16-coefficient chunked indexing into `chunks : List (List ℤ)`. -/
@[expose] def chunks16Get (chunks : List (List ℤ)) (k : ℕ) : ℤ :=
  (chunks.getD (k / 16) []).getD (k % 16) 0

@[simp]
theorem chunks16Get_nil (k : ℕ) : chunks16Get [] k = 0 := rfl

private lemma flatten_length_of_chunks16 :
    ∀ {chunks : List (List ℤ)}, (∀ c ∈ chunks, c.length = 16) →
      chunks.flatten.length = 16 * chunks.length
  | [], _ => rfl
  | c :: cs, h => by
    have hc : c.length = 16 := h c List.mem_cons_self
    have hcs := flatten_length_of_chunks16 fun c' hc' ↦ h c' (List.mem_cons_of_mem c hc')
    simp only [List.flatten_cons, List.length_append, List.length_cons, hc, hcs]
    omega

/-- Coefficient agreement between `intListToPoly chunks.flatten` and
`PaperLib.Polynomial.chunks16Get` when every chunk has length `16`. -/
theorem coeff_intListToPoly_flatten {chunks : List (List ℤ)}
    (hchunks : ∀ c ∈ chunks, c.length = 16) (k : ℕ) :
    (intListToPoly chunks.flatten).coeff k = chunks16Get chunks k := by
  rw [coeff_intListToPoly]
  induction chunks generalizing k with
  | nil => simp [chunks16Get]
  | cons c cs ih =>
    have hc : c.length = 16 := hchunks c List.mem_cons_self
    have hcs : ∀ c' ∈ cs, c'.length = 16 :=
      fun c' hc' ↦ hchunks c' (List.mem_cons_of_mem c hc')
    rw [List.flatten_cons]
    by_cases hk : k < 16
    · have hk_len : k < c.length := by rw [hc]; exact hk
      have hdiv : k / 16 = 0 := Nat.div_eq_of_lt hk
      have hmod : k % 16 = k := Nat.mod_eq_of_lt hk
      rw [List.getElem?_append_left hk_len]
      simp [chunks16Get, hdiv, hmod, List.getD_eq_getElem?_getD]
    · have hk_ge : c.length ≤ k := by rw [hc]; omega
      have hdiv : k / 16 = (k - 16) / 16 + 1 := by omega
      have hmod : k % 16 = (k - 16) % 16 := by omega
      rw [List.getElem?_append_right hk_ge, hc]
      simpa [chunks16Get, hdiv, hmod, List.getD_eq_getElem?_getD] using ih hcs (k - 16)

/-- Blockwise `PaperLib.Polynomial.checkRangeTree` verifier checking that the polynomial product
`(intListToPoly gList) * (intListToPoly chunks.flatten)` matches the binary digits of `n` across
`[base * 2 ^ h, (base + 1) * 2 ^ h)`. -/
@[expose] def checkProdBitsBlock (gList : List ℤ) (chunks : List (List ℤ)) (n h base : ℕ) :
    Bool :=
  checkRangeTree
    (fun k ↦
      (gList.zipIdx 0).foldl
        (fun acc (c, i) ↦ if i ≤ k then acc + c * chunks16Get chunks (k - i) else acc)
        0 == (if n.testBit k then 1 else 0))
    h base

private lemma foldl_zipIdx_conv (f : ℕ → ℤ) (k : ℕ) :
    ∀ (l : List ℤ) (m : ℕ) (acc₀ : ℤ),
      (l.zipIdx m).foldl
        (fun acc (c, i) ↦ if i ≤ k then acc + c * f (k - i) else acc) acc₀ =
      acc₀ + ∑ j ∈ Finset.range l.length,
        if m + j ≤ k then l[j]?.getD 0 * f (k - (m + j)) else 0
  | [], _, acc₀ => by simp
  | a :: t, m, acc₀ => by
    rw [List.zipIdx_cons, List.foldl_cons]
    have ih := foldl_zipIdx_conv f k t (m + 1)
      (if m ≤ k then acc₀ + a * f (k - m) else acc₀)
    rw [ih, List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some,
      List.getElem?_cons_succ]
    have hsum_congr :
        (∑ x ∈ Finset.range t.length,
          if m + 1 + x ≤ k then t[x]?.getD 0 * f (k - (m + 1 + x)) else 0) =
        ∑ x ∈ Finset.range t.length,
          if m + (x + 1) ≤ k then t[x]?.getD 0 * f (k - (m + (x + 1))) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show m + 1 + x = m + (x + 1) by omega]
    rw [hsum_congr]
    split_ifs <;> ring

private lemma conv_foldl_eq_coeff_mul {gList : List ℤ} {chunks : List (List ℤ)}
    (hchunks : ∀ c ∈ chunks, c.length = 16) (k : ℕ) :
    (gList.zipIdx 0).foldl
      (fun acc (c, i) ↦ if i ≤ k then acc + c * chunks16Get chunks (k - i) else acc) 0 =
      (intListToPoly gList * intListToPoly chunks.flatten).coeff k := by
  rw [foldl_zipIdx_conv (chunks16Get chunks) k gList 0 0, zero_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (intListToPoly gList).coeff i * (intListToPoly chunks.flatten).coeff j)]
  have hterm : ∀ j : ℕ,
      (if 0 + j ≤ k then gList[j]?.getD 0 * chunks16Get chunks (k - (0 + j)) else 0) =
        if j ≤ k then (intListToPoly gList).coeff j * (intListToPoly chunks.flatten).coeff (k - j)
        else 0 := by
    intro j
    rw [Nat.zero_add, coeff_intListToPoly, coeff_intListToPoly_flatten hchunks]
  simp_rw [hterm]
  rcases le_or_gt gList.length (k + 1) with hle | hlt
  · rw [← Finset.sum_range_add_sum_Ico _ hle]
    have h1 :
        ∑ j ∈ Finset.range gList.length,
          (if j ≤ k then
            (intListToPoly gList).coeff j * (intListToPoly chunks.flatten).coeff (k - j)
          else 0) =
        ∑ j ∈ Finset.range gList.length,
          (intListToPoly gList).coeff j * (intListToPoly chunks.flatten).coeff (k - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < gList.length := Finset.mem_range.mp hj
      exact ite_eq_left (by omega)
    have h2 :
        ∑ j ∈ Finset.Ico gList.length (k + 1),
          (intListToPoly gList).coeff j * (intListToPoly chunks.flatten).coeff (k - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : gList.length ≤ j := (Finset.mem_Ico.mp hj).1
      rw [coeff_intListToPoly, List.getElem?_eq_none hj', Option.getD_none, zero_mul]
    rw [h1, h2, add_zero]
  · have hle' : k + 1 ≤ gList.length := Nat.le_of_lt hlt
    rw [← Finset.sum_range_add_sum_Ico _ hle']
    have h1 :
        ∑ j ∈ Finset.range (k + 1),
          (if j ≤ k then
            (intListToPoly gList).coeff j * (intListToPoly chunks.flatten).coeff (k - j)
          else 0) =
        ∑ j ∈ Finset.range (k + 1),
          (intListToPoly gList).coeff j * (intListToPoly chunks.flatten).coeff (k - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < k + 1 := Finset.mem_range.mp hj
      exact ite_eq_left (by omega)
    have h2 :
        ∑ j ∈ Finset.Ico (k + 1) gList.length,
          (if j ≤ k then
            (intListToPoly gList).coeff j * (intListToPoly chunks.flatten).coeff (k - j)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      exact ite_eq_right (by omega)
    rw [h1, h2, add_zero]

/-- Coefficient-wise soundness of blockwise `PaperLib.Polynomial.checkProdBitsBlock`: if all `B`
blocks pass and cover the support degree and the bitlength of `n`, then the product matches
`n.testBit` at every coefficient. -/
theorem coeff_mul_eq_testBit_of_checkProdBitsBlocks {gList : List ℤ} {chunks : List (List ℤ)}
    {n h B : ℕ} (hchunks : ∀ c ∈ chunks, c.length = 16) (hn : n < 2 ^ (B * 2 ^ h))
    (hlen : gList.length + 16 * chunks.length - 1 ≤ B * 2 ^ h)
    (hblocks : ∀ base < B, checkProdBitsBlock gList chunks n h base = true) (k : ℕ) :
    (intListToPoly gList * intListToPoly chunks.flatten).coeff k =
      if n.testBit k then 1 else 0 := by
  by_cases hk : k < B * 2 ^ h
  · have hpow_pos : 0 < 2 ^ h := pow_pos (by decide) h
    have hbase : k / 2 ^ h < B := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hrem : k % 2 ^ h < 2 ^ h := Nat.mod_lt k hpow_pos
    have hblk := (checkRangeTree_eq_true_iff _ h (k / 2 ^ h)).mp (hblocks _ hbase) (k % 2 ^ h) hrem
    rw [Nat.div_add_mod' k (2 ^ h)] at hblk
    rw [beq_iff_eq, conv_foldl_eq_coeff_mul hchunks k] at hblk
    exact hblk
  · have hbit : n.testBit k = false :=
      Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hbit, ite_eq_right Bool.false_ne_true]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (intListToPoly gList).coeff i * (intListToPoly chunks.flatten).coeff j)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hflat_len : chunks.flatten.length = 16 * chunks.length :=
      flatten_length_of_chunks16 hchunks
    by_cases hi : i < gList.length
    · have hki : chunks.flatten.length ≤ k - i := by omega
      rw [coeff_intListToPoly chunks.flatten, List.getElem?_eq_none hki, Option.getD_none,
        mul_zero]
    · have hi' : gList.length ≤ i := Nat.le_of_not_lt hi
      rw [coeff_intListToPoly, List.getElem?_eq_none hi', Option.getD_none, zero_mul]

/-- Divisibility soundness of blockwise `PaperLib.Polynomial.checkProdBitsBlock`: certifies that
`intListToPoly gList` divides the Newman binary-digit polynomial of `n` in `ℤ[X]`. -/
theorem dvd_of_checkProdBitsBlocks {gList : List ℤ} {chunks : List (List ℤ)}
    {n m h B : ℕ} (hchunks : ∀ c ∈ chunks, c.length = 16) (hn : n < 2 ^ m)
    (hm : m ≤ B * 2 ^ h) (hlen : gList.length + 16 * chunks.length - 1 ≤ B * 2 ^ h)
    (hblocks : ∀ base < B, checkProdBitsBlock gList chunks n h base = true) :
    intListToPoly gList ∣
      intListToPoly (List.ofFn fun k : Fin m ↦ if n.testBit k.1 then (1 : ℤ) else 0) := by
  refine ⟨intListToPoly chunks.flatten, ?_⟩
  ext k
  have hn' : n < 2 ^ (B * 2 ^ h) := hn.trans_le (Nat.pow_le_pow_right (by decide) hm)
  rw [coeff_mul_eq_testBit_of_checkProdBitsBlocks hchunks hn' hlen hblocks k, coeff_intListToPoly]
  by_cases hk : k < m
  · simp [hk]
  · have hm_le : m ≤ k := Nat.le_of_not_lt hk
    have hbit : n.testBit k = false :=
      Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by decide) hm_le))
    rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; exact hm_le), Option.getD_none,
      hbit]
    simp only [Bool.false_eq_true, ↓reduceIte]

end BalancedTreeAndChunks

/-! ### Concrete Unit Witnesses -/

section ConcreteWitnesses

/-- Positive/exclusion witness via `PaperLib.Polynomial.disjointDiscCertBool`: $X^2 + 1$ has no
positive real roots and satisfies $0.99 \le M(X^2 + 1) \le 1.01$. -/
private theorem rootCert_witness_X_sq_add_one :
    (∀ x : ℝ, 0 < x → (intListToPoly [1, 0, 1]).aeval x ≠ 0) ∧
      (0.99 : ℝ) ≤ ((intListToPoly [1, 0, 1]).map (Int.castRingHom ℂ)).mahlerMeasure ∧
      ((intListToPoly [1, 0, 1]).map (Int.castRingHom ℂ)).mahlerMeasure ≤ (1.01 : ℝ) := by
  have hcert :
      disjointDiscCertBool [1, 0, 1] 2 1 1 1000 99 101 100 true
        [(0, 1, 1000, 1000), (0, -1, 1000, 1000)] = true := by
    decide
  have hno := disjointDiscCert_no_pos_real_roots (by decide) (by decide) (by decide) (by decide)
    hcert
  obtain ⟨hlo, hhi⟩ := disjointDiscCert_mahlerMeasure_bounds (by decide) (by decide) (by decide)
    (by decide) (by decide) hcert
  refine ⟨hno, ?_, ?_⟩
  · exact le_trans (by norm_num) hlo
  · exact le_trans hhi (by norm_num)

/-- Positive witness via `PaperLib.Polynomial.disjointDiscCertBool`: $X^2 - 2$ satisfies
$1.999 \le M(X^2 - 2) \le 2.001$. -/
private theorem rootCert_witness_X_sq_sub_two :
    (1.999 : ℝ) ≤ ((intListToPoly [-2, 0, 1]).map (Int.castRingHom ℂ)).mahlerMeasure ∧
      ((intListToPoly [-2, 0, 1]).map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2.001 : ℝ) := by
  have hcert :
      disjointDiscCertBool [-2, 0, 1] 2 10000 1 5000 1999 2001 1000 false
        [(14142, 0, 7071, 7071), (-14142, 0, 7071, 7071)] = true := by
    decide
  obtain ⟨hlo, hhi⟩ := disjointDiscCert_mahlerMeasure_bounds (by decide) (by decide) (by decide)
    (by decide) (by decide) hcert
  exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩

/-- Negative witness via `PaperLib.Polynomial.disjointDiscCertBool`: setting `noPos = true` on
$X^2 - 2$ fails because of the positive real root near $1.4142$. -/
private theorem not_disjointDiscCertBool_X_sq_sub_two_noPos :
    disjointDiscCertBool [-2, 0, 1] 2 10000 1 5000 1999 2001 1000 true
      [(14142, 0, 7071, 7071), (-14142, 0, 7071, 7071)] = false := by
  decide

end ConcreteWitnesses

end PaperLib.Polynomial
