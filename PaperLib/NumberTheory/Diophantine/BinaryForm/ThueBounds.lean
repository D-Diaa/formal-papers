module

public import PaperLib.NumberTheory.Diophantine.BinaryForm.Thue
public import Mathlib.Basic.Real.Basic

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.BinaryForm.DeloneNagell
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Tactic.ComputeDegree
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Analytic Thue Unit Bounds, Reducible Reductions, and Discriminant Sharpness

This pillar leaf module proves under standard Lean axioms the Delone--Nagell bound ($\le 5$
projective unit solutions for negative-discriminant binary cubic forms), states the three published
analytic upper bounds on projective unit solutions of irreducible integral binary cubic and quartic
Thue equations $F(u, v) = \pm 1$ (Bennett--Okazaki and Akhtari's unified real-root-count quartic
bound), proves under standard Lean axioms the real-root bound for negative-discriminant quartics
($r(Q) \le 2$ whenever $a \ne 0$ and $D(Q) < 0$), the complementary degenerate/reducible bounds
($a = 0$ and $\mathbb{Q}$-reducible binary cubic forms of nonzero discriminant have at most $4$
projective unit solutions, and $a = 0$ binary quartic forms of nonzero discriminant have at most
$6$), proves hypothesis-sharpness counterexamples and base cases (under standard Lean axioms) on
$F_{49}(u, v) = u^3 + u^2 v - 2 u v^2 - v^3$, $Q_0(u, v) = u^4 + v^4$, and
$Q_{\mathrm{Pell}}(u, v) = (u^2 - 2 v^2)^2$, and combines the pillars with the reductions to
discharge the five `Satisfies*Bound` interfaces from
`PaperLib.NumberTheory.Diophantine.BinaryForm.Thue`.

## Main results

- **Delone--Nagell negative-discriminant cubic bounds (under standard Lean axioms)**:
  `PaperLib.BinaryCubicForm`
  (`deloneNagell_cubicThue_negDisc_bound`, `satisfiesDeloneNagellBound`).
- **Real-root discriminant bound and quartic base-case / sharpness witnesses (under standard Lean
  axioms)**:
  `roots_real_card_le_two_of_disc_neg`,
  `roots_real_card_posDisc_sharpness`,
  `irreducible_toPoly_map_mk_one_zero_zero_zero_one`,
  `roots_real_card_mk_one_zero_zero_zero_one`,
  `not_hasAtMostProjectiveThueSolutions_mk_one_zero_neg_four_zero_four`
  (in `PaperLib.BinaryQuarticForm`).
- **Reducible/degenerate bounds and threshold monotonicity (under standard Lean axioms)**:
  `hasAtMostProjectiveThueSolutions_four_of_a_eq_zero`,
  `hasAtMostProjectiveThueSolutions_four_of_not_irreducible_of_a_ne_zero`,
  `hasAtMostProjectiveThueSolutions_four_of_a_eq_zero_or_not_irreducible`,
  `hasAtMostProjectiveThueSolutions_six_of_a_eq_zero`,
  `SatisfiesBennettOkazakiLargeDiscBound.mono`,
  `SatisfiesQuarticThueLargeDiscBound.mono`,
  `SatisfiesAkhtariNegDiscBound.mono`
  (all inside `PaperLib.BinaryCubicForm` or `PaperLib.BinaryQuarticForm`).
- **Hypothesis-sharpness counterexamples (under standard Lean axioms) on $F_{49} = \langle 1, 1, -2,
  -1 \rangle$**:
  `disc_mk_one_one_neg_two_neg_one`,
  `irreducible_toPoly_map_mk_one_one_neg_two_neg_one`,
  `not_hasAtMostProjectiveThueSolutions_eight_mk_one_one_neg_two_neg_one`,
  `not_satisfiesBennettOkazakiLargeDiscBound_of_le_49`,
  `deloneNagell_sharpness_pos_disc`
  (inside `PaperLib.BinaryCubicForm`).
- **Canonical missing-pillar `megatheorem`s**:
  `bennettOkazaki_cubicThue_bound`,
  `bennettOkazaki_cubicThue_largeDisc_bound` (in `PaperLib.BinaryCubicForm`);
  `akhtari_quarticThue_realRoots_bound` (in `PaperLib.BinaryQuarticForm`).
- **`@[megatheorem_corollary]` derivations and bridges to `Satisfies*Bound`**:
  `akhtari_quarticThue_posDisc_bound`,
  `akhtari_quarticThue_negDisc_bound`,
  `bhargavaAkhtari_quarticThue_largeDisc_bound`,
  `satisfiesBennettOkazakiBound`,
  `exists_satisfiesBennettOkazakiLargeDiscBound`,
  `exists_satisfiesQuarticThueLargeDiscBound`,
  `exists_satisfiesAkhtariNegDiscBound`,
  `PaperLib.exists_uniform_largeDisc_thueBounds`.

## References

- T. Nagell (1928), *Darstellung ganzer Zahlen durch binäre kubische Formen mit negativer
  Diskriminante*, Math. Z. 28, 10--29.
- B. N. Delone (1930), *Über die Darstellung der Zahlen durch die binären kubischen Formen von
  negativer Diskriminante*, Math. Z. 31, 1--26.
- E. Bombieri & W. M. Schmidt (1987), *On Thue's equation*, Invent. Math. 88, 69--81
  (doi:10.1007/BF01405092).
- C. L. Stewart (1991), *On the number of solutions of polynomial congruences and Thue equations*,
  J. Amer. Math. Soc. 4, 793--799 (doi:10.1090/S0894-0347-1991-1119199-X).
- M. A. Bennett (2001), *On the representation of unity by binary cubic forms*,
  Trans. Amer. Math. Soc. 353, 1507--1534 (doi:10.1090/S0002-9947-00-02658-1).
- R. Okazaki (2002), *Geometry of a cubic Thue equation*, Publ. Math. Debrecen 61, 267--314.
- S. Akhtari (2009), *Cubic Thue equations*, Publ. Math. Debrecen 75, 459--483.
- S. Akhtari (2010), *The method of Thue--Siegel for binary quartic forms*, Acta Arith. 141,
  no. 1, 1--31 (doi:10.4064/aa141-1-1).
- S. Akhtari (2012), *Upper bounds for the number of solutions to quartic Thue equations*,
  Int. J. Number Theory 8, no. 2, 335--360 (doi:10.1142/S1793042112500200).
-/

public section

open Matrix Polynomial

namespace PaperLib

section PrivateHelpers

private def bezoutColGL {u v : ℤ} (h : Int.gcd u v = 1) : GL (Fin 2) ℤ := by
  let s : ℤ := Int.gcdA u v
  let t : ℤ := Int.gcdB u v
  have hst : u * s + v * t = 1 := by
    have hg := Int.gcd_eq_gcd_ab u v
    rw [h, Nat.cast_one] at hg
    linarith
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then u else -t else if j = 0 then v else s
  let Ainv : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then s else t else if j = 0 then -v else u
  refine ⟨A, Ainv, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one] <;> linarith)

private lemma bezoutColGL_apply {u v : ℤ} (h : Int.gcd u v = 1) :
    (bezoutColGL h).1 0 0 = u ∧ (bezoutColGL h).1 1 0 = v := by
  simp [bezoutColGL]

private lemma v_eq_one_or_neg_one_of_dvd_pm_one {v val : ℤ}
    (hval : val = 1 ∨ val = -1) (hdvd : v ∣ val) : v = 1 ∨ v = -1 := by
  have hdvd1 : v ∣ 1 := by
    rcases hval with rfl | rfl
    · exact hdvd
    · exact dvd_neg.mp hdvd
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1)

private lemma finite_and_ncard_le_two_mul_of_roots_cover {S : Set ProjectiveIntPair}
    {p₁ p₂ : ℤ[X]} {d : ℕ} (hp₁ : p₁ ≠ 0) (hd₁ : p₁.natDegree ≤ d)
    (hp₂ : p₂ ≠ 0) (hd₂ : p₂.natDegree ≤ d)
    (hcov : ∀ q ∈ S, ∃ u : ℤ, q = ProjectiveIntPair.mk u 1 ∧ (p₁.eval u = 0 ∨ p₂.eval u = 0)) :
    S.Finite ∧ S.ncard ≤ 2 * d := by
  classical
  let U : Finset ℤ := p₁.roots.toFinset ∪ p₂.roots.toFinset
  let T : Finset ProjectiveIntPair := U.image (fun u ↦ ProjectiveIntPair.mk u 1)
  have hsub : S ⊆ (T : Set ProjectiveIntPair) := by
    intro q hq
    obtain ⟨u, rfl, hroot⟩ := hcov q hq
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨u, Finset.mem_union.mpr ?_, rfl⟩
    rcases hroot with h1 | h2
    · exact Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₁).mpr h1))
    · exact Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₂).mpr h2))
  have hc₁ : p₁.roots.toFinset.card ≤ d :=
    (Multiset.toFinset_card_le p₁.roots).trans ((Polynomial.card_roots' p₁).trans hd₁)
  have hc₂ : p₂.roots.toFinset.card ≤ d :=
    (Multiset.toFinset_card_le p₂.roots).trans ((Polynomial.card_roots' p₂).trans hd₂)
  have hTcard : T.card ≤ 2 * d := by
    calc T.card ≤ U.card := Finset.card_image_le
      _ ≤ p₁.roots.toFinset.card + p₂.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ d + d := Nat.add_le_add hc₁ hc₂
      _ = 2 * d := (two_mul d).symm
  refine ⟨T.finite_toSet.subset hsub, ?_⟩
  calc S.ncard ≤ (T : Set ProjectiveIntPair).ncard := Set.ncard_le_ncard hsub T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ 2 * d := hTcard

end PrivateHelpers

/-! ### Part 1: Bounds (under standard Lean axioms) for degenerate (`a = 0`) and reducible binary
  forms -/

namespace BinaryCubicForm

/-- Standard Lean axioms base/degenerate bound: every integral binary cubic form `F` with `F.disc ≠
  0` and
`F.a = 0` factors as $v (b u^2 + c u v + d v^2)$ with $b \ne 0$, and therefore has at most $4$
projective Thue unit solutions. -/
theorem hasAtMostProjectiveThueSolutions_four_of_a_eq_zero {F : BinaryCubicForm ℤ}
    (hdisc : F.disc ≠ 0) (ha : F.a = 0) : F.HasAtMostProjectiveThueSolutions 4 := by
  have hb : F.b ≠ 0 := by
    intro hb0
    apply hdisc
    rw [disc_def, ha, hb0]
    ring
  let p₁ : ℤ[X] := C F.b * X ^ 2 + C F.c * X + C (F.d - 1)
  let p₂ : ℤ[X] := C F.b * X ^ 2 + C F.c * X + C (F.d + 1)
  have hd₁ : p₁.natDegree = 2 := by dsimp [p₁]; compute_degree!
  have hd₂ : p₂.natDegree = 2 := by dsimp [p₂]; compute_degree!
  have hp₁ : p₁ ≠ 0 := by intro h0; simp [h0] at hd₁
  have hp₂ : p₂ ≠ 0 := by intro h0; simp [h0] at hd₂
  rw [hasAtMostProjectiveThueSolutions_def, show (4 : ℕ) = 2 * 2 from rfl]
  refine finite_and_ncard_le_two_mul_of_roots_cover hp₁ hd₁.le hp₂ hd₂.le ?_
  intro q hq
  obtain ⟨u, v, rfl⟩ := ProjectiveIntPair.exists_mk q
  rw [mem_projectiveThueUnitSolutions_mk] at hq
  have hdvd : v ∣ F.eval u v := by
    refine ⟨F.b * u ^ 2 + F.c * u * v + F.d * v ^ 2, ?_⟩
    rw [eval_def, ha]
    ring
  rcases v_eq_one_or_neg_one_of_dvd_pm_one hq hdvd with rfl | rfl
  · refine ⟨u, rfl, ?_⟩
    rw [eval_def, ha] at hq
    rcases hq with h1 | h1
    · left; simp [p₁]; linarith
    · right; simp [p₂]; linarith
  · refine ⟨-u, by simp, ?_⟩
    rw [eval_def, ha] at hq
    rcases hq with h1 | h1
    · right; simp [p₂]; linarith
    · left; simp [p₁]; linarith

/-- Standard Lean axioms reducible cubic bound: every integral binary cubic form `F` with `F.disc ≠
  0`,
`F.a ≠ 0`, and $\mathbb{Q}$-reducible dehomogenization `F.toPoly.map (Int.castRingHom ℚ)` has a
rational root `[u₀ : v₀]`, is `GL (Fin 2) ℤ`-equivalent to a form with vanishing leading
coefficient, and therefore has at most $4$ projective Thue unit solutions. -/
theorem hasAtMostProjectiveThueSolutions_four_of_not_irreducible_of_a_ne_zero
    {F : BinaryCubicForm ℤ} (hdisc : F.disc ≠ 0) (ha : F.a ≠ 0)
    (hred : ¬ Irreducible (F.toPoly.map (Int.castRingHom ℚ))) :
    F.HasAtMostProjectiveThueSolutions 4 := by
  let g : ℚ[X] := F.toPoly.map (Int.castRingHom ℚ)
  have hg_deg : g.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      F.natDegree_toPoly_of_a_ne_zero ha]
  have hg2 : 2 ≤ g.natDegree := by rw [hg_deg]; decide
  have hg3 : g.natDegree ≤ 3 := by rw [hg_deg]
  have hroots_ne : g.roots ≠ 0 := by
    intro h0
    exact hred ((Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three hg2 hg3).mpr h0)
  obtain ⟨r, hr_mem⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have hg_ne : g ≠ 0 := by intro h0; simp [h0] at hg_deg
  have hr : g.eval r = 0 := (Polynomial.mem_roots hg_ne).mp hr_mem
  let u₀ : ℤ := r.num
  let v₀ : ℤ := r.den
  have hcop : Int.gcd u₀ v₀ = 1 := r.reduced
  have hv₀_ne : (v₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hr_eq : r = (u₀ : ℚ) / (v₀ : ℚ) := (Rat.num_div_den r).symm
  have hevalQ : ((F.eval u₀ v₀ : ℤ) : ℚ) = 0 := by
    have hpoly : g.eval r =
        (F.a : ℚ) * r ^ 3 + (F.b : ℚ) * r ^ 2 + (F.c : ℚ) * r + (F.d : ℚ) := by
      simp [g, toPoly_def, Cubic.toPoly]
    have hhom : ((F.eval u₀ v₀ : ℤ) : ℚ) = (v₀ : ℚ) ^ 3 * g.eval r := by
      rw [hpoly, hr_eq, eval_def]
      push_cast
      field_simp [hv₀_ne]
    rw [hhom, hr, mul_zero]
  have heval0 : F.eval u₀ v₀ = 0 := Int.cast_injective hevalQ
  let A : GL (Fin 2) ℤ := bezoutColGL hcop
  have hcol := bezoutColGL_apply hcop
  have ha' : (F.actMatrix A.1).a = 0 := by
    rw [← eval_one_zero, eval_actMatrix, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
      hcol.1, hcol.2, heval0]
  have hdisc' : (F.actMatrix A.1).disc ≠ 0 := by
    rwa [disc_actMatrix_gl]
  have hequiv : F.IsGL2ZEquiv (F.actMatrix A.1) := by
    rw [isGL2ZEquiv_def]
    exact ⟨A, 1, by norm_num, (one_smul ℤ _).symm⟩
  exact (hequiv.hasAtMostProjectiveThueSolutions_iff 4).mpr
    (hasAtMostProjectiveThueSolutions_four_of_a_eq_zero hdisc' ha')

/-- Combined reduction (under standard Lean axioms) for non-irreducible cubics: if `F.disc ≠ 0` and
  either `F.a = 0` or
`F.toPoly.map (Int.castRingHom ℚ)` is reducible, then `F` has at most $4$ projective Thue unit
solutions. -/
theorem hasAtMostProjectiveThueSolutions_four_of_a_eq_zero_or_not_irreducible
    {F : BinaryCubicForm ℤ} (hdisc : F.disc ≠ 0)
    (h : F.a = 0 ∨ ¬ Irreducible (F.toPoly.map (Int.castRingHom ℚ))) :
    F.HasAtMostProjectiveThueSolutions 4 := by
  by_cases ha : F.a = 0
  · exact hasAtMostProjectiveThueSolutions_four_of_a_eq_zero hdisc ha
  · rcases h with ha0 | hred
    · exact absurd ha0 ha
    · exact hasAtMostProjectiveThueSolutions_four_of_not_irreducible_of_a_ne_zero hdisc ha hred

/-- Monotonicity of `SatisfiesBennettOkazakiLargeDiscBound` in the discriminant threshold: if the
bound holds above `D₀` and `D₀ ≤ D₁`, then it holds above `D₁`. -/
theorem SatisfiesBennettOkazakiLargeDiscBound.mono {D₀ D₁ : ℕ}
    (h : SatisfiesBennettOkazakiLargeDiscBound D₀) (hle : D₀ ≤ D₁) :
    SatisfiesBennettOkazakiLargeDiscBound D₁ := by
  rw [satisfiesBennettOkazakiLargeDiscBound_def] at h ⊢
  exact fun F hdisc hD₁ ↦ h F hdisc (hle.trans hD₁)

end BinaryCubicForm

namespace BinaryQuarticForm

/-- Standard Lean axioms degenerate quartic bound: every integral binary quartic form `F` with
  `F.disc ≠ 0` and
`F.a = 0` factors as $v (b u^3 + c u^2 v + d u v^2 + e v^3)$ with $b \ne 0$, and therefore has at
most $6$ projective Thue unit solutions. -/
theorem hasAtMostProjectiveThueSolutions_six_of_a_eq_zero {F : BinaryQuarticForm ℤ}
    (hdisc : F.disc ≠ 0) (ha : F.a = 0) : F.HasAtMostProjectiveThueSolutions 6 := by
  have hb : F.b ≠ 0 := by
    intro hb0
    apply hdisc
    rw [disc_def, Polynomial.quarticDisc_def, ha, hb0]
    ring
  let q₁ : ℤ[X] := C F.b * X ^ 3 + C F.c * X ^ 2 + C F.d * X + C (F.e - 1)
  let q₂ : ℤ[X] := C F.b * X ^ 3 + C F.c * X ^ 2 + C F.d * X + C (F.e + 1)
  have hd₁ : q₁.natDegree = 3 := by dsimp [q₁]; compute_degree!
  have hd₂ : q₂.natDegree = 3 := by dsimp [q₂]; compute_degree!
  have hq₁ : q₁ ≠ 0 := by intro h0; simp [h0] at hd₁
  have hq₂ : q₂ ≠ 0 := by intro h0; simp [h0] at hd₂
  rw [hasAtMostProjectiveThueSolutions_def, show (6 : ℕ) = 2 * 3 from rfl]
  refine finite_and_ncard_le_two_mul_of_roots_cover hq₁ hd₁.le hq₂ hd₂.le ?_
  intro q hq
  obtain ⟨u, v, rfl⟩ := ProjectiveIntPair.exists_mk q
  rw [mem_projectiveThueUnitSolutions_mk] at hq
  have hdvd : v ∣ F.eval u v := by
    refine ⟨F.b * u ^ 3 + F.c * u ^ 2 * v + F.d * u * v ^ 2 + F.e * v ^ 3, ?_⟩
    rw [eval_def, ha]
    ring
  rcases v_eq_one_or_neg_one_of_dvd_pm_one hq hdvd with rfl | rfl
  · refine ⟨u, rfl, ?_⟩
    rw [eval_def, ha] at hq
    rcases hq with h1 | h1
    · left; simp [q₁]; linarith
    · right; simp [q₂]; linarith
  · refine ⟨-u, by simp, ?_⟩
    rw [eval_def, ha] at hq
    rcases hq with h1 | h1
    · left; simp [q₁]; linarith
    · right; simp [q₂]; linarith

/-- Monotonicity of `SatisfiesQuarticThueLargeDiscBound` in the discriminant threshold. -/
theorem SatisfiesQuarticThueLargeDiscBound.mono {D₀ D₁ : ℕ}
    (h : SatisfiesQuarticThueLargeDiscBound D₀) (hle : D₀ ≤ D₁) :
    SatisfiesQuarticThueLargeDiscBound D₁ := by
  rw [satisfiesQuarticThueLargeDiscBound_def] at h ⊢
  exact fun F hdisc hirr hD₁ ↦ h F hdisc hirr (hle.trans hD₁)

/-- Monotonicity of `SatisfiesAkhtariNegDiscBound` in the discriminant threshold. -/
theorem SatisfiesAkhtariNegDiscBound.mono {D₀ D₁ : ℕ}
    (h : SatisfiesAkhtariNegDiscBound D₀) (hle : D₀ ≤ D₁) :
    SatisfiesAkhtariNegDiscBound D₁ := by
  rw [satisfiesAkhtariNegDiscBound_def] at h ⊢
  exact fun F hdisc hirr hD₁ ↦ h F hdisc hirr (hle.trans hD₁)

end BinaryQuarticForm

/-! ### Part 2: Hypothesis-sharpness counterexamples (under standard Lean axioms) ($F_{49}$,
  discriminant $49$) -/

namespace BinaryCubicForm

/-- The classical extremal binary cubic form $F_{49}(u, v) = u^3 + u^2 v - 2 u v^2 - v^3$ (defining
the maximal real subfield $\mathbb{Q}(2 \cos(2\pi / 7))$ of $\mathbb{Q}(\zeta_7)$) has discriminant
$49$. -/
theorem disc_mk_one_one_neg_two_neg_one :
    (⟨1, 1, -2, -1⟩ : BinaryCubicForm ℤ).disc = 49 := by
  rw [disc_def]
  norm_num

/-- The dehomogenized polynomial $X^3 + X^2 - 2 X - 1$ of $\langle 1, 1, -2, -1 \rangle$ is
irreducible over $\mathbb{Q}$. -/
theorem irreducible_toPoly_map_mk_one_one_neg_two_neg_one :
    Irreducible ((⟨1, 1, -2, -1⟩ : BinaryCubicForm ℤ).toPoly.map (Int.castRingHom ℚ)) := by
  let F : BinaryCubicForm ℤ := ⟨1, 1, -2, -1⟩
  have hmonic : F.toPoly.Monic := F.monic_toPoly_of_a_eq_one rfl
  have hdeg : F.toPoly.natDegree = 3 := F.natDegree_toPoly_of_a_ne_zero (by decide)
  have hroot : ∀ m : ℤ, F.toPoly.eval m ≠ 0 := by
    intro m hm
    rw [F.eval_toPoly, eval_def] at hm
    dsimp [F] at hm
    have hm_val : m ^ 3 + m ^ 2 - 2 * m - 1 = 0 := by linarith
    have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm_val
    push_cast at h2
    generalize (m : ZMod 2) = y at h2
    revert y
    decide
  have hirr := hmonic.irreducible_map_of_natDegree_eq_three (K := ℚ) hdeg hroot
  have halg : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext fun n ↦ eq_intCast _ n
  rwa [halg] at hirr

/-- Sharpness theorem (under standard Lean axioms): $F_{49}(u, v) = u^3 + u^2 v - 2 u v^2 - v^3$
  possesses at least $9$
distinct projective Thue unit solutions (`[1 : 0]`, `[0 : 1]`, `[1 : 1]`, `[-1 : 1]`, `[-2 : 1]`,
`[-1 : 2]`, `[5 : 4]`, `[-4 : 9]`, `[-9 : 5]`), so it fails `HasAtMostProjectiveThueSolutions 8`. -/
theorem not_hasAtMostProjectiveThueSolutions_eight_mk_one_one_neg_two_neg_one :
    ¬ (⟨1, 1, -2, -1⟩ : BinaryCubicForm ℤ).HasAtMostProjectiveThueSolutions 8 := by
  let F : BinaryCubicForm ℤ := ⟨1, 1, -2, -1⟩
  change ¬ F.HasAtMostProjectiveThueSolutions 8
  let pts : Fin 9 → ProjectiveIntPair := fun i ↦
    match i.1 with
    | 0 => ProjectiveIntPair.mk 1 0
    | 1 => ProjectiveIntPair.mk 0 1
    | 2 => ProjectiveIntPair.mk 1 1
    | 3 => ProjectiveIntPair.mk (-1) 1
    | 4 => ProjectiveIntPair.mk (-2) 1
    | 5 => ProjectiveIntPair.mk (-1) 2
    | 6 => ProjectiveIntPair.mk 5 4
    | 7 => ProjectiveIntPair.mk (-4) 9
    | _ => ProjectiveIntPair.mk (-9) 5
  have hinj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [pts, ProjectiveIntPair.mk_eq_iff] at hij <;>
      first | rfl | omega
  have hmem : Set.range pts ⊆ F.projectiveThueUnitSolutions := by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;>
      (simp only [pts, F, mem_projectiveThueUnitSolutions_mk, eval_mk]; norm_num)
  intro h8
  rw [hasAtMostProjectiveThueSolutions_def] at h8
  obtain ⟨hfin, hle⟩ := h8
  have hcard : 9 ≤ F.projectiveThueUnitSolutions.ncard := by
    calc 9 = Nat.card (Fin 9) := by simp
      _ = (Set.range pts).ncard := (Set.ncard_range_of_injective hinj).symm
      _ ≤ F.projectiveThueUnitSolutions.ncard := Set.ncard_le_ncard hmem hfin
  omega

/-- Sharpness (under standard Lean axioms) of the large-discriminant threshold in Bennett--Okazaki:
  for every
`D₀ ≤ 49`, `SatisfiesBennettOkazakiLargeDiscBound D₀` is false (witnessed by the irreducible
discriminant-$49$ form $F_{49}$). -/
theorem not_satisfiesBennettOkazakiLargeDiscBound_of_le_49 {D₀ : ℕ} (hD₀ : D₀ ≤ 49) :
    ¬ SatisfiesBennettOkazakiLargeDiscBound D₀ := by
  intro h
  rw [satisfiesBennettOkazakiLargeDiscBound_def] at h
  have h7 := h ⟨1, 1, -2, -1⟩
    (by rw [disc_mk_one_one_neg_two_neg_one]; decide)
    (by rw [disc_mk_one_one_neg_two_neg_one]; exact hD₀)
  exact not_hasAtMostProjectiveThueSolutions_eight_mk_one_one_neg_two_neg_one (h7.mono (by decide))

/-- Sharpness (under standard Lean axioms) of the negative-discriminant hypothesis `F.disc < 0` in
  the Delone--Nagell
theorem: there exists a monic $\mathbb{Q}$-irreducible integral binary cubic form of nonzero
(positive) discriminant violating `HasAtMostProjectiveThueSolutions 5`. -/
theorem deloneNagell_sharpness_pos_disc :
    ∃ F : BinaryCubicForm ℤ, F.a ≠ 0 ∧ F.disc ≠ 0 ∧ 0 < F.disc ∧
      Irreducible (F.toPoly.map (Int.castRingHom ℚ)) ∧
      ¬ F.HasAtMostProjectiveThueSolutions 5 :=
  ⟨⟨1, 1, -2, -1⟩, by decide,
    by rw [disc_mk_one_one_neg_two_neg_one]; decide,
    by rw [disc_mk_one_one_neg_two_neg_one]; decide,
    irreducible_toPoly_map_mk_one_one_neg_two_neg_one,
    fun h5 ↦ not_hasAtMostProjectiveThueSolutions_eight_mk_one_one_neg_two_neg_one
      (h5.mono (by decide))⟩

/-! ### Part 3: Canonical analytic Thue megatheorems (cubic) -/

/-- **Bennett--Okazaki uniform cubic Thue theorem**: every integral binary cubic form
$F(u, v) = a u^3 + b u^2 v + c u v^2 + d v^3$ with $a \ne 0$, nonzero discriminant, and
$\mathbb{Q}$-irreducible dehomogenization $F(X, 1)$ has at most $10$ projective unit solutions to
$F(u, v) = \pm 1$.

References: Michael A. Bennett (2001), *On the representation of unity by binary cubic forms*,
Trans. Amer. Math. Soc. 353, 1507--1534, Theorem 1.1; Ryotaro Okazaki (2002), *Geometry of a cubic
Thue equation*, Publ. Math. Debrecen 61, 267--314, Theorem 1. -/
megatheorem bennettOkazaki_cubicThue_bound (F : BinaryCubicForm ℤ)
    (ha : F.a ≠ 0) (hdisc : F.disc ≠ 0)
    (hirr : Irreducible (F.toPoly.map (Int.castRingHom ℚ))) :
    F.HasAtMostProjectiveThueSolutions 10

/-- **Bennett--Okazaki large-discriminant cubic Thue theorem**: there exists an absolute constant
$D_0 \in \mathbb{N}$ such that every integral binary cubic form $F$ with $a \ne 0$, nonzero
discriminant $|D(F)| \ge D_0$, and $\mathbb{Q}$-irreducible dehomogenization $F(X, 1)$ has at most
$7$ projective unit solutions to $F(u, v) = \pm 1$.

References: Michael A. Bennett (2001), *On the representation of unity by binary cubic forms*,
Trans. Amer. Math. Soc. 353, 1507--1534; Ryotaro Okazaki (2002), *Geometry of a cubic Thue
equation*, Publ. Math. Debrecen 61, 267--314, Theorem 1; Shabnam Akhtari (2009), *Cubic Thue
equations*, Publ. Math. Debrecen 75, 459--483. -/
megatheorem bennettOkazaki_cubicThue_largeDisc_bound :
    ∃ D₀ : ℕ, ∀ F : BinaryCubicForm ℤ, F.a ≠ 0 → F.disc ≠ 0 →
      Irreducible (F.toPoly.map (Int.castRingHom ℚ)) → D₀ ≤ F.disc.natAbs →
      F.HasAtMostProjectiveThueSolutions 7

/-- **Delone--Nagell negative-discriminant cubic Thue theorem**: every integral binary cubic form
$F$ with $a \ne 0$, strictly negative discriminant $D(F) < 0$, and $\mathbb{Q}$-irreducible
dehomogenization $F(X, 1)$ has at most $5$ projective unit solutions to $F(u, v) = \pm 1$.

References: Trygve Nagell (1928), *Darstellung ganzer Zahlen durch binäre kubische Formen mit
negativer Diskriminante*, Math. Z. 28, 10--29; Boris N. Delone (1930), *Über die Darstellung der
Zahlen durch die binären kubischen Formen von negativer Diskriminante*, Math. Z. 31, 1--26. -/
theorem deloneNagell_cubicThue_negDisc_bound (F : BinaryCubicForm ℤ)
    (ha : F.a ≠ 0) (hneg : F.disc < 0)
    (hirr : Irreducible (F.toPoly.map (Int.castRingHom ℚ))) :
    F.HasAtMostProjectiveThueSolutions 5 := by
  classical
  have _hdegF : F.toPoly.natDegree = 3 := F.natDegree_toPoly_of_a_ne_zero ha
  have _hneF : F.toPoly.map (Int.castRingHom ℚ) ≠ 0 := hirr.ne_zero
  rcases F.projectiveThueUnitSolutions.eq_empty_or_nonempty with hemp | ⟨q₀, hq₀⟩
  · rw [hasAtMostProjectiveThueSolutions_def, hemp]
    simp
  · rw [projectiveThueUnitSolutions_def] at hq₀
    obtain ⟨⟨u₀, v₀⟩, hp₀, _⟩ := hq₀
    obtain ⟨A, hA_a⟩ := exists_gl_actMatrix_a_eq_eval_of_mem_thueUnitSolutions hp₀
    let ε₀ : ℤ := F.eval u₀ v₀
    have hε₀_sq : ε₀ ^ 2 = 1 := by
      rcases (mem_thueUnitSolutions F (u₀, v₀)).mp hp₀ with h1 | h1 <;>
        (dsimp [ε₀]; rw [h1]; norm_num)
    let G : BinaryCubicForm ℤ := ε₀ • F.actMatrix A.1
    have hequiv : F.IsGL2ZEquiv G := by
      rw [isGL2ZEquiv_def]
      exact ⟨A, ε₀, hε₀_sq, rfl⟩
    rw [hequiv.hasAtMostProjectiveThueSolutions_iff 5]
    have hG_a : G.a = 1 := by
      simp only [G, smul_a, smul_eq_mul, hA_a]
      rw [← sq]
      exact hε₀_sq
    have hG_neg : G.disc < 0 := by
      rw [hequiv.disc_eq]
      exact hneg
    by_cases hG_irr : Irreducible (G.toPoly.map (Int.castRingHom ℚ))
    · let H : BinaryCubicForm ℤ := ⟨1, -G.b, G.c, -G.d⟩
      have hH_a : H.a ≠ 0 := one_ne_zero
      have hH_poly : H.toPoly = X ^ 3 - C G.b * X ^ 2 + C G.c * X - C G.d := by
        rw [toPoly_def, Cubic.toPoly]
        simp only [H, map_one, map_neg]
        ring
      have hH_disc : (X ^ 3 - C G.b * X ^ 2 + C G.c * X - C G.d : ℤ[X]).discr < 0 := by
        rw [← hH_poly, ← H.disc_eq_toPoly_discr hH_a]
        have heq : H.disc = G.disc := by
          rw [disc_def, disc_def, hG_a]
          dsimp [H]
          ring
        rwa [heq]
      have hH_irr : Irreducible
          ((X ^ 3 - C G.b * X ^ 2 + C G.c * X - C G.d : ℤ[X]).map (Int.castRingHom ℚ)) := by
        rw [← hH_poly]
        let pQ : ℚ[X] := G.toPoly.map (Int.castRingHom ℚ)
        let hQ : ℚ[X] := H.toPoly.map (Int.castRingHom ℚ)
        have hpQ_deg : pQ.natDegree = 3 := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
            G.natDegree_toPoly_of_a_ne_zero (by rw [hG_a]; decide)]
        have hhQ_deg : hQ.natDegree = 3 := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
            H.natDegree_toPoly_of_a_ne_zero hH_a]
        have hpQ_ne : pQ ≠ 0 := by intro h0; simp [h0] at hpQ_deg
        have hhQ_ne : hQ ≠ 0 := by intro h0; simp [h0] at hhQ_deg
        have hp_roots : pQ.roots = 0 :=
          (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
            (by rw [hpQ_deg]; decide) (by rw [hpQ_deg])).mp hG_irr
        refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
          (by rw [show (H.toPoly.map (Int.castRingHom ℚ)).natDegree = 3 from hhQ_deg]; decide)
          (by rw [show (H.toPoly.map (Int.castRingHom ℚ)).natDegree = 3 from hhQ_deg])).mpr ?_
        by_contra hne
        obtain ⟨r, hr_mem⟩ := Multiset.exists_mem_of_ne_zero hne
        have hr : hQ.eval r = 0 := (Polynomial.mem_roots hhQ_ne).mp hr_mem
        have hnegr : pQ.eval (-r) = 0 := by
          have hsum : pQ.eval (-r) + hQ.eval r = 0 := by
            have hp : pQ.eval (-r) =
                (-r) ^ 3 + (G.b : ℚ) * (-r) ^ 2 + (G.c : ℚ) * (-r) + (G.d : ℚ) := by
              simp [pQ, toPoly_def, Cubic.toPoly, hG_a]
            have hh : hQ.eval r =
                r ^ 3 - (G.b : ℚ) * r ^ 2 + (G.c : ℚ) * r - (G.d : ℚ) := by
              simp [hQ, toPoly_def, Cubic.toPoly, H]
              ring
            rw [hp, hh]
            ring
          linarith
        have hmem_p : -r ∈ pQ.roots := (Polynomial.mem_roots hpQ_ne).mpr hnegr
        rw [hp_roots] at hmem_p
        simp at hmem_p
      obtain ⟨hS1_fin, hS1_le⟩ :=
        Polynomial.finite_and_ncard_monic_cubic_thue_eq_one_le_five G.b G.c G.d hH_disc hH_irr
      let S1 : Set (ℤ × ℤ) :=
        {p : ℤ × ℤ | p.1 ^ 3 + G.b * p.1 ^ 2 * p.2 + G.c * p.1 * p.2 ^ 2 + G.d * p.2 ^ 3 = 1}
      let proj : ℤ × ℤ → ProjectiveIntPair := fun p ↦ ProjectiveIntPair.mk p.1 p.2
      have hsub : G.projectiveThueUnitSolutions ⊆ proj '' S1 := by
        intro q hq
        obtain ⟨u, v, rfl⟩ := ProjectiveIntPair.exists_mk q
        rw [mem_projectiveThueUnitSolutions_mk] at hq
        rcases hq with hpos | hneg1
        · refine ⟨(u, v), ?_, rfl⟩
          rw [eval_def, hG_a, one_mul] at hpos
          exact hpos
        · refine ⟨(-u, -v), ?_, ProjectiveIntPair.mk_neg u v⟩
          have hpos : G.eval (-u) (-v) = 1 := by
            rw [BinaryCubicForm.eval_neg, hneg1]; norm_num
          rw [eval_def, hG_a, one_mul] at hpos
          exact hpos
      rw [hasAtMostProjectiveThueSolutions_def]
      refine ⟨(hS1_fin.image proj).subset hsub, ?_⟩
      exact (Set.ncard_le_ncard hsub (hS1_fin.image proj)).trans
        ((Set.ncard_image_le hS1_fin).trans hS1_le)
    · exact (hasAtMostProjectiveThueSolutions_four_of_not_irreducible_of_a_ne_zero
        hG_neg.ne (by rw [hG_a]; decide) hG_irr).mono (by decide)

end BinaryCubicForm

/-! ### Part 4: Real-root discriminant bound, sharpness, and Akhtari quartic Thue theorem -/

namespace BinaryQuarticForm

private lemma linear_eq_lead_mul_X_sub {q : ℝ[X]} (hq : q.natDegree = 1) :
    ∃ r : ℝ, q = C q.leadingCoeff * (X - C r) := by
  have hne : q.leadingCoeff ≠ 0 := by
    intro h0
    have hq0 : q = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    simp [hq0] at hq
  refine ⟨-q.coeff 0 / q.leadingCoeff, ?_⟩
  have hlead : q.leadingCoeff = q.coeff 1 := by
    rw [Polynomial.leadingCoeff, hq]
  have hne1 : q.coeff 1 ≠ 0 := by rwa [← hlead]
  ext n
  match n with
  | 0 =>
    simp only [hlead, mul_sub, ← C_mul, coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero,
      coeff_C_zero, zero_sub]
    field_simp [hne1]
  | 1 =>
    simp only [hlead, mul_sub, ← C_mul, coeff_sub, coeff_C_mul, coeff_X_one, mul_one,
      coeff_C_succ, sub_zero]
  | n + 2 =>
    have hgt : q.natDegree < n + 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp only [mul_sub, ← C_mul, coeff_sub, coeff_C_mul, coeff_X,
      show (1 : ℕ) ≠ n + 2 by omega, ↓reduceIte, mul_zero, coeff_C_succ, sub_zero]

/-- An integral binary quartic form with $a \ne 0$ and strictly negative discriminant $D(Q) < 0$
has at most $2$ real roots (counted with multiplicity) for its dehomogenization
$Q(X, 1) \in \mathbb{R}[X]$: if it had at least $3$ real roots, then the linear quotient would
yield a fourth real root and force $D(Q) = a^6 \prod_{i < j} (r_i - r_j)^2 \ge 0$. -/
theorem roots_real_card_le_two_of_disc_neg (F : BinaryQuarticForm ℤ)
    (ha : F.a ≠ 0) (hdisc : F.disc < 0) :
    (F.toPoly.map (Int.castRingHom ℝ)).roots.card ≤ 2 := by
  let f : ℝ[X] := F.toPoly.map (Int.castRingHom ℝ)
  change f.roots.card ≤ 2
  have hf_deg : f.natDegree = 4 := by
    dsimp [f]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      F.natDegree_toPoly_of_a_ne_zero ha]
  have hf_ne : f ≠ 0 := by
    intro h0
    simp [h0] at hf_deg
  by_contra hgt
  have h3 : 3 ≤ f.roots.card := by omega
  have hne0 : f.roots ≠ 0 := by
    intro h0
    simp [h0] at h3
  obtain ⟨r₁, hr₁⟩ := Multiset.exists_mem_of_ne_zero hne0
  let s₁ := f.roots.erase r₁
  have hs₁_card : s₁.card = f.roots.card - 1 := Multiset.card_erase_of_mem hr₁
  have hs₁_ne0 : s₁ ≠ 0 := by
    intro h0
    have : s₁.card = 0 := by simp [h0]
    omega
  obtain ⟨r₂, hr₂⟩ := Multiset.exists_mem_of_ne_zero hs₁_ne0
  let s₂ := s₁.erase r₂
  have hs₂_card : s₂.card = s₁.card - 1 := Multiset.card_erase_of_mem hr₂
  have hs₂_ne0 : s₂ ≠ 0 := by
    intro h0
    have : s₂.card = 0 := by simp [h0]
    omega
  obtain ⟨r₃, hr₃⟩ := Multiset.exists_mem_of_ne_zero hs₂_ne0
  have hsub : ({r₁, r₂, r₃} : Multiset ℝ) ≤ f.roots := by
    have h1 : ({r₃} : Multiset ℝ) ≤ s₂ := Multiset.singleton_le.mpr hr₃
    have h2 : r₂ ::ₘ ({r₃} : Multiset ℝ) ≤ s₁ := by
      rw [← Multiset.cons_erase hr₂]
      exact Multiset.cons_le_cons r₂ h1
    rw [← Multiset.cons_erase hr₁]
    exact Multiset.cons_le_cons r₁ h2
  have hdvd_all : (f.roots.map fun a ↦ X - C a).prod ∣ f :=
    Polynomial.prod_multiset_X_sub_C_dvd f
  have hdvd3 : (({r₁, r₂, r₃} : Multiset ℝ).map fun a ↦ X - C a).prod ∣ f :=
    (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hsub)).trans hdvd_all
  have hprod3 : (({r₁, r₂, r₃} : Multiset ℝ).map fun a ↦ X - C a).prod =
      (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    simp [mul_assoc]
  rw [hprod3] at hdvd3
  obtain ⟨q, hfq⟩ := hdvd3
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hfq
    exact hf_ne hfq
  have hp3_ne : (X - C r₁) * (X - C r₂) * (X - C r₃) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact Polynomial.X_sub_C_ne_zero _
  have hp3_deg : ((X - C r₁) * (X - C r₂) * (X - C r₃)).natDegree = 3 := by
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hq_deg : q.natDegree = 1 := by
    have hdeg := congrArg Polynomial.natDegree hfq
    rw [hf_deg, Polynomial.natDegree_mul hp3_ne hq_ne, hp3_deg] at hdeg
    omega
  obtain ⟨r₄, hq_eq⟩ := linear_eq_lead_mul_X_sub hq_deg
  have hlead_f : f.leadingCoeff = (F.a : ℝ) := by
    rw [Polynomial.leadingCoeff, hf_deg]
    dsimp [f]
    rw [Polynomial.coeff_map, BinaryQuarticForm.coeff_toPoly_four]
    rfl
  have hlead_q : q.leadingCoeff = (F.a : ℝ) := by
    have hlc := congrArg Polynomial.leadingCoeff hfq
    rw [hlead_f, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_mul] at hlc
    simp only [Polynomial.leadingCoeff_X_sub_C, one_mul] at hlc
    exact hlc.symm
  have hf_fac : f = C (F.a : ℝ) *
      ((X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)) := by
    rw [hfq, hq_eq, hlead_q]
    ring
  let FR : BinaryQuarticForm ℝ := F.map (Int.castRingHom ℝ)
  let G : BinaryQuarticForm ℝ :=
    BinaryQuarticForm.ofLinearFactors 1 r₁ 1 r₂ 1 r₃ 1 r₄
  have hFR_toPoly : FR.toPoly = f := by
    dsimp [FR, f]
    simp [BinaryQuarticForm.toPoly_def, Polynomial.quarticPoly_def]
  have hG_toPoly : G.toPoly = (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) := by
    dsimp [G]
    rw [BinaryQuarticForm.toPoly_def, BinaryQuarticForm.ofLinearFactors_def,
      Polynomial.quarticPoly_def]
    simp only [C_neg, C_add, C_mul, map_one, one_mul, mul_one]
    ring
  have hpoly_eq : FR.toPoly = ((F.a : ℝ) • G).toPoly := by
    have hsm : ((F.a : ℝ) • G).toPoly = C (F.a : ℝ) * G.toPoly := by
      simp only [BinaryQuarticForm.toPoly_def, Polynomial.quarticPoly_def,
        BinaryQuarticForm.smul_a, BinaryQuarticForm.smul_b, BinaryQuarticForm.smul_c,
        BinaryQuarticForm.smul_d, BinaryQuarticForm.smul_e, smul_eq_mul, C_mul]
      ring
    rw [hFR_toPoly, hf_fac, hsm, hG_toPoly]
  have hFR_eq : FR = (F.a : ℝ) • G := by
    ext
    · simpa using congrArg (·.coeff 4) hpoly_eq
    · simpa using congrArg (·.coeff 3) hpoly_eq
    · simpa using congrArg (·.coeff 2) hpoly_eq
    · simpa using congrArg (·.coeff 1) hpoly_eq
    · simpa using congrArg (·.coeff 0) hpoly_eq
  have hdisc_nonneg : 0 ≤ FR.disc := by
    rw [hFR_eq, BinaryQuarticForm.disc_smul, BinaryQuarticForm.disc_of_monic_linearFactors]
    positivity
  have hdisc_cast : FR.disc = (F.disc : ℝ) := by
    dsimp [FR]
    exact BinaryQuarticForm.disc_map (Int.castRingHom ℝ) F
  rw [hdisc_cast] at hdisc_nonneg
  have hdisc_lt : (F.disc : ℝ) < 0 := Int.cast_lt_zero.mpr hdisc
  linarith

/-- Hypothesis sharpness for `roots_real_card_le_two_of_disc_neg`: the negative-discriminant
hypothesis $D(Q) < 0$ cannot be relaxed to $D(Q) \ne 0$, as witnessed by the totally real monic
quartic $Q(u, v) = u (u - v) (u - 2 v) (u - 3 v) = u^4 - 6 u^3 v + 11 u^2 v^2 - 6 u v^3$, which
has $a = 1 \ne 0$, $D(Q) = 144 > 0$, and $4 > 2$ real roots. -/
theorem roots_real_card_posDisc_sharpness :
    ∃ F : BinaryQuarticForm ℤ, F.a ≠ 0 ∧ 0 < F.disc ∧
      2 < (F.toPoly.map (Int.castRingHom ℝ)).roots.card := by
  let F : BinaryQuarticForm ℤ := ⟨1, -6, 11, -6, 0⟩
  have hdisc : 0 < F.disc := by
    rw [disc_def, Polynomial.quarticDisc_def]
    norm_num [F]
  refine ⟨F, by decide, hdisc, ?_⟩
  have hpoly : F.toPoly.map (Int.castRingHom ℝ) =
      (X - C (0 : ℝ)) * (X - C 1) * (X - C 2) * (X - C 3) := by
    simp [F, BinaryQuarticForm.toPoly_def, Polynomial.quarticPoly_def, map_ofNat]
    ring
  have hcard : (F.toPoly.map (Int.castRingHom ℝ)).roots.card = 4 := by
    rw [hpoly]
    have hne1 : (X - C (0 : ℝ)) * (X - C 1) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hne2 : (X - C (0 : ℝ)) * (X - C 1) * (X - C 2) ≠ 0 :=
      mul_ne_zero hne1 (Polynomial.X_sub_C_ne_zero _)
    have hne3 : (X - C (0 : ℝ)) * (X - C 1) * (X - C 2) * (X - C 3) ≠ 0 :=
      mul_ne_zero hne2 (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul hne3, Polynomial.roots_mul hne2, Polynomial.roots_mul hne1,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    simp
  omega

/-- The dehomogenization $X^4 + 1 = \Phi_8(X)$ of the definite quartic form
$Q_0(u, v) = u^4 + v^4$ is irreducible over $\mathbb{Q}$. Together with
`disc_mk_one_zero_zero_zero_one` ($D = 256$), `roots_real_card_mk_one_zero_zero_zero_one`
($r = 0$), and `hasAtMostProjectiveThueSolutions_mk_one_zero_zero_zero_one` ($\le 2 \le 14$),
this gives an unconditional definite base case for `akhtari_quarticThue_realRoots_bound`. -/
theorem irreducible_toPoly_map_mk_one_zero_zero_zero_one :
    Irreducible ((⟨1, 0, 0, 0, 1⟩ : BinaryQuarticForm ℤ).toPoly.map (Int.castRingHom ℚ)) := by
  have hpolyQ : (⟨1, 0, 0, 0, 1⟩ : BinaryQuarticForm ℤ).toPoly.map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic 8 ℚ := by
    have hcyc : Polynomial.cyclotomic 8 ℚ = X ^ 4 + 1 := by
      have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := 2) Nat.prime_two
      simpa [Finset.sum_range_succ, pow_two, add_comm] using h
    rw [hcyc, BinaryQuarticForm.toPoly_def, Polynomial.quarticPoly_def]
    simp
  rw [hpolyQ]
  exact Polynomial.cyclotomic.irreducible_rat (by decide)

/-- The definite quartic form $Q_0(u, v) = u^4 + v^4$ has no real roots ($r = 0$). -/
theorem roots_real_card_mk_one_zero_zero_zero_one :
    ((⟨1, 0, 0, 0, 1⟩ : BinaryQuarticForm ℤ).toPoly.map (Int.castRingHom ℝ)).roots.card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have hpolyR : (⟨1, 0, 0, 0, 1⟩ : BinaryQuarticForm ℤ).toPoly.map (Int.castRingHom ℝ) =
      X ^ 4 + 1 := by
    rw [BinaryQuarticForm.toPoly_def, Polynomial.quarticPoly_def]
    simp
  rw [hpolyR] at hr
  have hne : (X ^ 4 + 1 : ℝ[X]) ≠ 0 := by
    intro h0
    have h0' := congrArg (Polynomial.eval (0 : ℝ)) h0
    simp at h0'
  have hev : (X ^ 4 + 1 : ℝ[X]).eval r = 0 := (Polynomial.mem_roots hne).mp hr
  simp at hev
  have h4 : 0 ≤ r ^ 4 := by positivity
  linarith

private def pellPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => let p := pellPair n; (p.1 + 2 * p.2, p.1 + p.2)

private lemma pellPair_eq (n : ℕ) :
    ((pellPair n).1 ^ 2 - 2 * (pellPair n).2 ^ 2) ^ 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp [pellPair]
    have h : ((pellPair n).1 + 2 * (pellPair n).2) ^ 2 -
        2 * ((pellPair n).1 + (pellPair n).2) ^ 2 =
        -((pellPair n).1 ^ 2 - 2 * (pellPair n).2 ^ 2) := by ring
    rw [h, neg_sq]
    exact ih

private lemma pellPair_pos (n : ℕ) : 0 < (pellPair n).1 ∧ 0 ≤ (pellPair n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp [pellPair]
    omega

private lemma pellPair_snd_strictMono : StrictMono (fun n ↦ (pellPair n).2) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have ⟨h1, _⟩ := pellPair_pos n
  dsimp [pellPair]
  omega

/-- Hypothesis sharpness for `akhtari_quarticThue_realRoots_bound`: the nonzero-discriminant and
$\mathbb{Q}$-irreducibility hypotheses cannot be omitted. The form
$Q_{\mathrm{Pell}}(u, v) = (u^2 - 2 v^2)^2 = u^4 - 4 u^2 v^2 + 4 v^4$ has $a = 1 \ne 0$ and
$D = 0$, yet admits infinitely many projective Thue unit solutions arising from Pell's equation
$u^2 - 2 v^2 = \pm 1$, so it satisfies no finite bound `HasAtMostProjectiveThueSolutions B`. -/
theorem not_hasAtMostProjectiveThueSolutions_mk_one_zero_neg_four_zero_four (B : ℕ) :
    ¬ (⟨1, 0, -4, 0, 4⟩ : BinaryQuarticForm ℤ).HasAtMostProjectiveThueSolutions B := by
  intro hB
  rw [hasAtMostProjectiveThueSolutions_def] at hB
  let f : ℕ → ProjectiveIntPair := fun n ↦ ProjectiveIntPair.mk (pellPair n).1 (pellPair n).2
  let Q : BinaryQuarticForm ℤ := ⟨1, 0, -4, 0, 4⟩
  have hf_mem : ∀ n, f n ∈ Q.projectiveThueUnitSolutions := by
    intro n
    rw [mem_projectiveThueUnitSolutions_mk]
    left
    have hev : Q.eval (pellPair n).1 (pellPair n).2 =
        ((pellPair n).1 ^ 2 - 2 * (pellPair n).2 ^ 2) ^ 2 := by
      simp only [Q, eval_def]
      ring
    rw [hev]
    exact pellPair_eq n
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hrel := (ProjectiveIntPair.mk_eq_iff _ _ _ _).mp hmn
    have ⟨hm1, _⟩ := pellPair_pos m
    have ⟨hn1, _⟩ := pellPair_pos n
    rcases hrel with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact pellPair_snd_strictMono.injective h2
    · omega
  exact (Set.infinite_of_injective_forall_mem hf_inj hf_mem) hB.1

/-- **Akhtari unified quartic Thue theorem**: there exists an absolute constant
$D_0 \in \mathbb{N}$ such that every integral binary quartic form $Q$ with $a \ne 0$, nonzero
discriminant $|D(Q)| \ge D_0$, and $\mathbb{Q}$-irreducible dehomogenization $Q(X, 1)$ has at most
$\max(14, 6 r(Q) + 2)$ projective unit solutions to $Q(u, v) = \pm 1$, where $r(Q)$ is the number
of real roots of $Q(X, 1) \in \mathbb{R}[X]$ counted with multiplicity. In particular, this bound
equals $14$ when $r(Q) = 0$ (definite, $D > 0$, sharpening Akhtari's $12 \le 14$) or $r(Q) = 2$
($D < 0$), and $26$ when $r(Q) = 4$ (totally real, $D > 0$).

References: Shabnam Akhtari (2012), *Upper bounds for the number of solutions to quartic Thue
equations*, Int. J. Number Theory 8, no. 2, 335--360, Theorem 1.1
(doi:10.1142/S1793042112500200); Shabnam Akhtari (2010), *The method of Thue--Siegel for binary
quartic forms*, Acta Arith. 141, no. 1, 1--31, Theorem 1.1 (doi:10.4064/aa141-1-1). -/
megatheorem akhtari_quarticThue_realRoots_bound :
    ∃ D₀ : ℕ, ∀ F : BinaryQuarticForm ℤ, F.a ≠ 0 → F.disc ≠ 0 →
      Irreducible (F.toPoly.map (Int.castRingHom ℚ)) → D₀ ≤ F.disc.natAbs →
      F.HasAtMostProjectiveThueSolutions
        (max 14 (6 * (F.toPoly.map (Int.castRingHom ℝ)).roots.card + 2))

/-- **Akhtari positive-discriminant quartic Thue theorem**: there exists an absolute constant
$D_0 \in \mathbb{N}$ such that every integral binary quartic form $Q$ with $a \ne 0$, strictly
positive discriminant $D(Q) > 0$ with $|D(Q)| \ge D_0$, and $\mathbb{Q}$-irreducible
dehomogenization $Q(X, 1)$ has at most $26$ projective unit solutions to $Q(u, v) = \pm 1$,
derived from `akhtari_quarticThue_realRoots_bound` via $r(Q) \le \deg Q(X, 1) = 4$. -/
@[megatheorem_corollary]
theorem akhtari_quarticThue_posDisc_bound :
    ∃ D₀ : ℕ, ∀ F : BinaryQuarticForm ℤ, F.a ≠ 0 → 0 < F.disc →
      Irreducible (F.toPoly.map (Int.castRingHom ℚ)) → D₀ ≤ F.disc.natAbs →
      F.HasAtMostProjectiveThueSolutions 26 := by
  obtain ⟨D₀, hD₀⟩ := akhtari_quarticThue_realRoots_bound
  refine ⟨D₀, fun F ha hdisc hirr hD ↦ ?_⟩
  have hdeg : (F.toPoly.map (Int.castRingHom ℝ)).natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      F.natDegree_toPoly_of_a_ne_zero ha]
  have hroots : (F.toPoly.map (Int.castRingHom ℝ)).roots.card ≤ 4 :=
    (Polynomial.card_roots' _).trans_eq hdeg
  exact (hD₀ F ha hdisc.ne' hirr hD).mono (by omega)

/-- **Akhtari negative-discriminant quartic Thue theorem**: there exists an absolute constant
$D_0 \in \mathbb{N}$ such that every integral binary quartic form $Q$ with $a \ne 0$, strictly
negative discriminant $D(Q) < 0$ with $|D(Q)| \ge D_0$, and $\mathbb{Q}$-irreducible
dehomogenization $Q(X, 1)$ has at most $14$ projective unit solutions to $Q(u, v) = \pm 1$,
derived from `akhtari_quarticThue_realRoots_bound` and `roots_real_card_le_two_of_disc_neg`. -/
@[megatheorem_corollary]
theorem akhtari_quarticThue_negDisc_bound :
    ∃ D₀ : ℕ, ∀ F : BinaryQuarticForm ℤ, F.a ≠ 0 → F.disc < 0 →
      Irreducible (F.toPoly.map (Int.castRingHom ℚ)) → D₀ ≤ F.disc.natAbs →
      F.HasAtMostProjectiveThueSolutions 14 := by
  obtain ⟨D₀, hD₀⟩ := akhtari_quarticThue_realRoots_bound
  refine ⟨D₀, fun F ha hdisc hirr hD ↦ ?_⟩
  have hroots := roots_real_card_le_two_of_disc_neg F ha hdisc
  exact (hD₀ F ha hdisc.ne hirr hD).mono (by omega)

/-- Large-discriminant quartic Thue unit bound ($\le 26$ projective unit solutions) for all
irreducible integral binary quartic forms with $a \ne 0$ and nonzero discriminant
$|D(Q)| \ge D_0$, derived directly from `akhtari_quarticThue_realRoots_bound` via
$r(Q) \le \deg Q(X, 1) = 4$. -/
@[megatheorem_corollary]
theorem bhargavaAkhtari_quarticThue_largeDisc_bound :
    ∃ D₀ : ℕ, ∀ F : BinaryQuarticForm ℤ, F.a ≠ 0 → F.disc ≠ 0 →
      Irreducible (F.toPoly.map (Int.castRingHom ℚ)) → D₀ ≤ F.disc.natAbs →
      F.HasAtMostProjectiveThueSolutions 26 := by
  obtain ⟨D₀, hD₀⟩ := akhtari_quarticThue_realRoots_bound
  refine ⟨D₀, fun F ha hdisc hirr hD ↦ ?_⟩
  have hdeg : (F.toPoly.map (Int.castRingHom ℝ)).natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      F.natDegree_toPoly_of_a_ne_zero ha]
  have hroots : (F.toPoly.map (Int.castRingHom ℝ)).roots.card ≤ 4 :=
    (Polynomial.card_roots' _).trans_eq hdeg
  exact (hD₀ F ha hdisc hirr hD).mono (by omega)

end BinaryQuarticForm

/-! ### Part 5: `@[megatheorem_corollary]` bridges discharging `Satisfies*Bound` -/

namespace BinaryCubicForm

/-- Every integral binary cubic form of nonzero discriminant (whether irreducible, reducible, or
having $a = 0$) has at most $10$ projective Thue unit solutions (`SatisfiesBennettOkazakiBound`). -/
@[megatheorem_corollary]
theorem satisfiesBennettOkazakiBound : SatisfiesBennettOkazakiBound := by
  rw [satisfiesBennettOkazakiBound_def]
  intro F hdisc
  by_cases ha : F.a = 0
  · exact (hasAtMostProjectiveThueSolutions_four_of_a_eq_zero hdisc ha).mono (by decide)
  · by_cases hirr : Irreducible (F.toPoly.map (Int.castRingHom ℚ))
    · exact bennettOkazaki_cubicThue_bound F ha hdisc hirr
    · exact (hasAtMostProjectiveThueSolutions_four_of_not_irreducible_of_a_ne_zero
        hdisc ha hirr).mono (by decide)

/-- There exists $D_0 \in \mathbb{N}$ such that `SatisfiesBennettOkazakiLargeDiscBound D₀` holds
for all integral binary cubic forms of nonzero discriminant $|D(F)| \ge D_0$ (including reducible
and $a = 0$ forms, which have at most $4 \le 7$ projective solutions). -/
@[megatheorem_corollary]
theorem exists_satisfiesBennettOkazakiLargeDiscBound :
    ∃ D₀ : ℕ, SatisfiesBennettOkazakiLargeDiscBound D₀ := by
  obtain ⟨D₀, hD₀⟩ := bennettOkazaki_cubicThue_largeDisc_bound
  refine ⟨D₀, ?_⟩
  rw [satisfiesBennettOkazakiLargeDiscBound_def]
  intro F hdisc hD
  by_cases ha : F.a = 0
  · exact (hasAtMostProjectiveThueSolutions_four_of_a_eq_zero hdisc ha).mono (by decide)
  · by_cases hirr : Irreducible (F.toPoly.map (Int.castRingHom ℚ))
    · exact hD₀ F ha hdisc hirr hD
    · exact (hasAtMostProjectiveThueSolutions_four_of_not_irreducible_of_a_ne_zero
        hdisc ha hirr).mono (by decide)

/-- Every integral binary cubic form with $D(F) < 0$ (whether irreducible, reducible, or having
$a = 0$) has at most $5$ projective Thue unit solutions (`SatisfiesDeloneNagellBound`). -/
theorem satisfiesDeloneNagellBound : SatisfiesDeloneNagellBound := by
  rw [satisfiesDeloneNagellBound_def]
  intro F hneg
  have hdisc : F.disc ≠ 0 := hneg.ne
  by_cases ha : F.a = 0
  · exact (hasAtMostProjectiveThueSolutions_four_of_a_eq_zero hdisc ha).mono (by decide)
  · by_cases hirr : Irreducible (F.toPoly.map (Int.castRingHom ℚ))
    · exact deloneNagell_cubicThue_negDisc_bound F ha hneg hirr
    · exact (hasAtMostProjectiveThueSolutions_four_of_not_irreducible_of_a_ne_zero
        hdisc ha hirr).mono (by decide)

end BinaryCubicForm

namespace BinaryQuarticForm

/-- There exists $D_0 \in \mathbb{N}$ such that `SatisfiesQuarticThueLargeDiscBound D₀` holds. -/
@[megatheorem_corollary]
theorem exists_satisfiesQuarticThueLargeDiscBound :
    ∃ D₀ : ℕ, SatisfiesQuarticThueLargeDiscBound D₀ := by
  obtain ⟨D₀, hD₀⟩ := bhargavaAkhtari_quarticThue_largeDisc_bound
  refine ⟨D₀, ?_⟩
  rw [satisfiesQuarticThueLargeDiscBound_def]
  intro F hdisc hirr hD
  by_cases ha : F.a = 0
  · exact (hasAtMostProjectiveThueSolutions_six_of_a_eq_zero hdisc ha).mono (by decide)
  · exact hD₀ F ha hdisc hirr hD

/-- There exists $D_0 \in \mathbb{N}$ such that `SatisfiesAkhtariNegDiscBound D₀` holds. -/
@[megatheorem_corollary]
theorem exists_satisfiesAkhtariNegDiscBound :
    ∃ D₀ : ℕ, SatisfiesAkhtariNegDiscBound D₀ := by
  obtain ⟨D₀, hD₀⟩ := akhtari_quarticThue_negDisc_bound
  refine ⟨D₀, ?_⟩
  rw [satisfiesAkhtariNegDiscBound_def]
  intro F hneg hirr hD
  by_cases ha : F.a = 0
  · exact (hasAtMostProjectiveThueSolutions_six_of_a_eq_zero hneg.ne ha).mono (by decide)
  · exact hD₀ F ha hneg hirr hD

end BinaryQuarticForm

/-- Simultaneous discriminant threshold `D₀` above which all three large-discriminant classical
Thue bounds (`≤ 7` for cubics, `≤ 26` for quartics, and `≤ 14` for negative-discriminant quartics)
hold simultaneously. -/
@[megatheorem_corollary]
theorem exists_uniform_largeDisc_thueBounds :
    ∃ D₀ : ℕ, BinaryCubicForm.SatisfiesBennettOkazakiLargeDiscBound D₀ ∧
      BinaryQuarticForm.SatisfiesQuarticThueLargeDiscBound D₀ ∧
      BinaryQuarticForm.SatisfiesAkhtariNegDiscBound D₀ := by
  obtain ⟨D₁, h₁⟩ := BinaryCubicForm.exists_satisfiesBennettOkazakiLargeDiscBound
  obtain ⟨D₂, h₂⟩ := BinaryQuarticForm.exists_satisfiesQuarticThueLargeDiscBound
  obtain ⟨D₃, h₃⟩ := BinaryQuarticForm.exists_satisfiesAkhtariNegDiscBound
  refine ⟨max D₁ (max D₂ D₃),
    BinaryCubicForm.SatisfiesBennettOkazakiLargeDiscBound.mono h₁ (le_max_left _ _),
    BinaryQuarticForm.SatisfiesQuarticThueLargeDiscBound.mono h₂
      ((le_max_left _ _).trans (le_max_right _ _)),
    BinaryQuarticForm.SatisfiesAkhtariNegDiscBound.mono h₃
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end PaperLib
