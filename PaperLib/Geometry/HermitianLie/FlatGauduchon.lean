module

public import PaperLib.Geometry.HermitianLie.Model

/-!
# Algebraic Rigidity of Flat $t$-Gauduchon Connections and Sharpness Witnesses

Algebraic rigidity of Hermitian metric Lie algebras admitting a unitary frame in which the
$t$-Gauduchon connection vanishes for some $t \in \mathbb{R} \setminus \{0, 2\}$, together with
concrete unimodular sharpness witnesses at the two exceptional values $t = 0$ and $t = 2$:

1. **Flat $t$-Gauduchon algebraic rigidity (`FlatGauduchonRigidity`)**:
   If the $t$-Gauduchon connection coefficients
   $\Gamma^{(t), j}_{ik} = (1 - t/2) D^j_{ik} + (t/2)(-C^j_{ik} + D^j_{ki})$ vanish in a
   unitary frame `e : J.UnitaryFrame n` for some $t \in \mathbb{R} \setminus \{0, 2\}$, then `D`
   is skew-symmetric in its lower indices, `C = (2 * (1 - t) / t) * D`, every quadratic
   contraction `∑ r, D^r_{ij} D^l_{rk}` vanishes, the trace `∑ r, D^r_{rk}` vanishes via
   nilpotency (`T_k^2 = 0`), and the contraction identity `‖D‖^2 + (c - 1)|ζ|^2 = 0` forces
   `D = 0`, `C = 0`, and `IsLieAbelian L`.
2. **Sharpness at $t = 0$ and $t = 2$ (`SharpnessWitnesses`)**:
   Realized as unimodular instances of `HermitianLieModel` via `heisenberg3Constants`
   (3-dimensional complex Heisenberg algebra, $t = 0$) and `u2Constants`
   ($\mathfrak{u}(2) \cong \mathfrak{su}(2) \oplus \mathfrak{u}(1)$ with Samelson complex
   structure, $t = 2$).

## Main declarations

- `LieAlgebra.HermitianStructure.UnitaryFrame.structD_skew_of_gauduchonGamma`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.structC_eq_of_gauduchonGamma`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.sum_structD_mul_eq_zero_of_proportional`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.trace_structD_eq_zero_of_proportional`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.normSq_structD_contraction_of_proportional`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.structC_structD_eq_zero_of_skew_and_proportional`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.eq_zero_of_gauduchonGamma_eq_zero`.
- `LieAlgebra.heisenberg3Constants`, `LieAlgebra.u2Constants`,
  `LieAlgebra.flatGauduchon_sharp_zero_witness`, `LieAlgebra.flatGauduchon_sharp_two_witness`.
-/

@[expose] public section

noncomputable section

namespace LieAlgebra

/-! ### 1. Algebraic Rigidity of Flat $t$-Gauduchon Connections -/

section FlatGauduchonRigidity

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  {J : HermitianStructure L} {n : ℕ}

private lemma complex_norm_sq_eq_mul_star (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * star z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl

private lemma sum3_rot {n : ℕ} (f : Fin n → Fin n → Fin n → ℂ) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, f r i k =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f j i k := by
  calc
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, f r i k
        = ∑ i : Fin n, ∑ r : Fin n, ∑ k : Fin n, f r i k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f j i k := rfl

private lemma sum3_swap13 {n : ℕ} (f : Fin n → Fin n → Fin n → ℂ) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, f k r i =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f j i k := by
  calc
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, f k r i
        = ∑ k : Fin n, ∑ i : Fin n, ∑ r : Fin n, f k r i := Finset.sum_comm
    _ = ∑ k : Fin n, ∑ r : Fin n, ∑ i : Fin n, f k r i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r : Fin n, ∑ k : Fin n, ∑ i : Fin n, f k r i := Finset.sum_comm

private lemma sum3_outer_inner {n : ℕ} (g : Fin n → Fin n → ℂ) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, g i r * star (g k r) =
      ∑ r : Fin n, (∑ a : Fin n, g a r) * star (∑ a : Fin n, g a r) := by
  calc
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, g i r * star (g k r)
        = ∑ i : Fin n, ∑ r : Fin n, ∑ k : Fin n, g i r * star (g k r) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r : Fin n, ∑ i : Fin n, ∑ k : Fin n, g i r * star (g k r) := Finset.sum_comm
    _ = ∑ r : Fin n, (∑ a : Fin n, g a r) * star (∑ a : Fin n, g a r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum3_cdbar_split {n : ℕ} (f1 f2 f3 f4 f5 : Fin n → Fin n → Fin n → ℂ) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n,
      (f1 i k r - f2 i k r + f3 i k r - f4 i k r + f5 i k r) =
    (∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, f1 i k r) -
      (∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, f2 i k r) +
      (∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, f3 i k r) -
      (∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, f4 i k r) +
      (∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, f5 i k r) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

namespace HermitianStructure.UnitaryFrame

private lemma sum3_cdbar_diag (e : J.UnitaryFrame n) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n,
      (e.structC r i k * star (e.structD r i k) -
        e.structC i r k * star (e.structD i r k) +
        e.structC i r i * star (e.structD k r k) -
        e.structD k r i * star (e.structD k i r) +
        e.structD k r k * star (e.structD i i r)) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
    have hcd := e.toHermitianLieConstants.bianchi_CDbar i i k k
    simpa only [toHermitianLieConstants_C, toHermitianLieConstants_D] using hcd

private lemma sum3_T1 (e : J.UnitaryFrame n) {c : ℂ}
    (hC : ∀ j i k, e.structC j i k = c * e.structD j i k) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, e.structC r i k * star (e.structD r i k) =
      c * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (‖e.structD j i k‖ ^ 2 : ℂ) := by
  have hpt (i k r : Fin n) :
      e.structC r i k * star (e.structD r i k) = c * (‖e.structD r i k‖ ^ 2 : ℂ) := by
    rw [hC r i k, complex_norm_sq_eq_mul_star]; ring
  simp_rw [hpt, ← Finset.mul_sum]
  rw [sum3_rot (fun a b d ↦ (‖e.structD a b d‖ ^ 2 : ℂ))]

private lemma sum3_T2 (e : J.UnitaryFrame n) {c : ℂ}
    (hC : ∀ j i k, e.structC j i k = c * e.structD j i k) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, e.structC i r k * star (e.structD i r k) =
      c * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (‖e.structD j i k‖ ^ 2 : ℂ) := by
  have hpt (i k r : Fin n) :
      e.structC i r k * star (e.structD i r k) = c * (‖e.structD i r k‖ ^ 2 : ℂ) := by
    rw [hC i r k, complex_norm_sq_eq_mul_star]; ring
  simp_rw [hpt, ← Finset.mul_sum]
  have hsw : ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, (‖e.structD i r k‖ ^ 2 : ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (‖e.structD j i k‖ ^ 2 : ℂ) := by
    calc
      ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, (‖e.structD i r k‖ ^ 2 : ℂ)
          = ∑ i : Fin n, ∑ r : Fin n, ∑ k : Fin n, (‖e.structD i r k‖ ^ 2 : ℂ) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin n, ∑ i : Fin n, ∑ k : Fin n, (‖e.structD i r k‖ ^ 2 : ℂ) := Finset.sum_comm
  rw [hsw]

private lemma sum3_T3 (e : J.UnitaryFrame n) {c : ℂ}
    (hDskew : ∀ j i k, e.structD j i k = -e.structD j k i)
    (hC : ∀ j i k, e.structC j i k = c * e.structD j i k) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, e.structC i r i * star (e.structD k r k) =
      c * ∑ r : Fin n, (‖∑ a : Fin n, e.structD a a r‖ ^ 2 : ℂ) := by
  have hpt (i k r : Fin n) :
      e.structC i r i * star (e.structD k r k) =
        c * (e.structD i i r * star (e.structD k k r)) := by
    rw [hC i r i, hDskew i r i, hDskew k r k, star_neg]; ring
  simp_rw [hpt, ← Finset.mul_sum]
  rw [sum3_outer_inner (fun a r ↦ e.structD a a r)]
  exact congrArg (c * ·) (Finset.sum_congr rfl fun r _ ↦ (complex_norm_sq_eq_mul_star _).symm)

private lemma sum3_T4 (e : J.UnitaryFrame n)
    (hDskew : ∀ j i k, e.structD j i k = -e.structD j k i) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, e.structD k r i * star (e.structD k i r) =
      -∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (‖e.structD j i k‖ ^ 2 : ℂ) := by
  have hpt (i k r : Fin n) :
      e.structD k r i * star (e.structD k i r) = -(‖e.structD k r i‖ ^ 2 : ℂ) := by
    rw [hDskew k i r, star_neg, complex_norm_sq_eq_mul_star]; ring
  simp_rw [hpt, Finset.sum_neg_distrib]
  rw [sum3_swap13 (fun a b d ↦ (‖e.structD a b d‖ ^ 2 : ℂ))]

private lemma sum3_T5 (e : J.UnitaryFrame n)
    (hDskew : ∀ j i k, e.structD j i k = -e.structD j k i) :
    ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, e.structD k r k * star (e.structD i i r) =
      -∑ r : Fin n, (‖∑ a : Fin n, e.structD a a r‖ ^ 2 : ℂ) := by
  have hpt (i k r : Fin n) :
      e.structD k r k * star (e.structD i i r) =
        -(e.structD k k r * star (e.structD i i r)) := by
    rw [hDskew k r k]; ring
  simp_rw [hpt, Finset.sum_neg_distrib]
  have hpos :
      ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin n, e.structD k k r * star (e.structD i i r) =
        ∑ r : Fin n, (‖∑ a : Fin n, e.structD a a r‖ ^ 2 : ℂ) := by
    rw [Finset.sum_comm, sum3_outer_inner (fun a r ↦ e.structD a a r)]
    exact Finset.sum_congr rfl fun r _ ↦ (complex_norm_sq_eq_mul_star _).symm
  exact congrArg Neg.neg hpos

/-- If the $t$-Gauduchon connection coefficients vanish for some `t ≠ 0`, then `e.structD` is
skew-symmetric in its lower indices: `D^j_{ik} = -D^j_{ki}`. -/
theorem structD_skew_of_gauduchonGamma (e : J.UnitaryFrame n) {t : ℝ}
    (hΓ : ∀ j i k, (1 - (t : ℂ) / 2) * e.structD j i k +
      ((t : ℂ) / 2) * (-e.structC j i k + e.structD j k i) = 0)
    (j i k : Fin n) :
    e.structD j i k = -e.structD j k i := by
  have h1 := hΓ j i k; have h2 := hΓ j k i; have hC := e.structC_skew j k i
  linear_combination h1 + h2 + ((t : ℂ) / 2) * hC

/-- If the $t$-Gauduchon connection coefficients vanish for some `t ≠ 0`, then
`C^j_{ik} = (2 * (1 - t) / t) * D^j_{ik}`. -/
theorem structC_eq_of_gauduchonGamma (e : J.UnitaryFrame n) {t : ℝ} (ht0 : t ≠ 0)
    (hΓ : ∀ j i k, (1 - (t : ℂ) / 2) * e.structD j i k +
      ((t : ℂ) / 2) * (-e.structC j i k + e.structD j k i) = 0)
    (j i k : Fin n) :
    e.structC j i k = (2 * (1 - (t : ℂ)) / (t : ℂ)) * e.structD j i k := by
  have h1 := hΓ j i k
  have hskew := e.structD_skew_of_gauduchonGamma hΓ j k i
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hmul : ((t : ℂ) / 2) * e.structC j i k = (1 - (t : ℂ)) * e.structD j i k := by
    linear_combination -h1 + ((t : ℂ) / 2) * hskew
  field_simp [htC]
  linear_combination 2 * hmul

/-- When `D` is skew-symmetric in its lower indices and `C = c * D` with `c ≠ -1`, every quadratic
contraction `∑ r, D^r_{ij} D^l_{rk}` vanishes identically. -/
theorem sum_structD_mul_eq_zero_of_proportional (e : J.UnitaryFrame n) {c : ℂ} (hc : c ≠ -1)
    (hDskew : ∀ j i k, e.structD j i k = -e.structD j k i)
    (hC : ∀ j i k, e.structC j i k = c * e.structD j i k)
    (i j k l : Fin n) :
    ∑ r : Fin n, e.structD r i j * e.structD l r k = 0 := by
  let S (a b d : Fin n) : ℂ := ∑ r : Fin n, e.structD r a b * e.structD l r d
  have hCD_rel (a b d : Fin n) : S a b d + S b d a - c * S d a b = 0 := by
    have hcd := e.bianchi_CD l a d b
    have hsum : ∑ r : Fin n, (e.structC r a d * e.structD l b r +
        e.structD l r d * e.structD r b a - e.structD l r a * e.structD r b d) =
        c * S d a b - S a b d - S b d a := by
      simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hC r a d, hDskew l b r, hDskew r b a, hDskew r b d, hDskew r a d, hDskew r a b]; ring
    rw [hsum] at hcd
    linear_combination -hcd
  have hsum_cyc : (2 - c) * (S i j k + S j k i + S k i j) = 0 := by
    linear_combination hCD_rel i j k + hCD_rel j k i + hCD_rel k i j
  have hCC_cyc : c ^ 2 * (S i j k + S j k i + S k i j) = 0 := by
    have hcc := e.bianchi_CC i j k l
    have hrew : ∑ r : Fin n, (e.structC r i j * e.structC l r k +
        e.structC r j k * e.structC l r i + e.structC r k i * e.structC l r j) =
        c ^ 2 * (S i j k + S j k i + S k i j) := by
      simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hC r i j, hC l r k, hC r j k, hC l r i, hC r k i, hC l r j]; ring
    rwa [hrew] at hcc
  have hcyc : S i j k + S j k i + S k i j = 0 := by
    by_cases hc0 : c = 0
    · rw [hc0, sub_zero] at hsum_cyc
      exact (mul_eq_zero.mp hsum_cyc).resolve_left two_ne_zero
    · exact (mul_eq_zero.mp hCC_cyc).resolve_left (pow_ne_zero 2 hc0)
  have hc1 : 1 + c ≠ 0 := fun h ↦ hc (eq_neg_of_add_eq_zero_left (by linear_combination h))
  have hmul : (1 + c) * S i j k = 0 := by linear_combination hcyc - hCD_rel j k i
  exact (mul_eq_zero.mp hmul).resolve_left hc1

/-- Under `D^j_{ik} = -D^j_{ki}` and `C = c * D` with `c ≠ -1`, the trace matrix
`(T_k)^a_b = D^a_{bk}` satisfies `T_k^2 = 0` and hence `∑ r, D^r_{rk} = 0`. -/
theorem trace_structD_eq_zero_of_proportional (e : J.UnitaryFrame n) {c : ℂ} (hc : c ≠ -1)
    (hDskew : ∀ j i k, e.structD j i k = -e.structD j k i)
    (hC : ∀ j i k, e.structC j i k = c * e.structD j i k)
    (k : Fin n) :
    ∑ r : Fin n, e.structD r r k = 0 := by
  let T : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦ e.structD a b k
  have hsq : T * T = 0 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, T]
    have hmul := e.sum_structD_mul_eq_zero_of_proportional hc hDskew hC i k k l
    rw [← hmul]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hnil : IsNilpotent T := ⟨2, by simpa [sq] using hsq⟩
  have htr := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  simpa [Matrix.trace, Matrix.diag_apply, T] using htr

/-- Under `D^j_{ik} = -D^j_{ki}` and `C = c * D`, summing the contracted `(CDbar)` identity
yields `∑ i j k, ‖D^j_{ik}‖^2 + (c - 1) * ∑ r, ‖∑ a, D^a_{ar}‖^2 = 0`. -/
theorem normSq_structD_contraction_of_proportional (e : J.UnitaryFrame n) (c : ℂ)
    (hDskew : ∀ j i k, e.structD j i k = -e.structD j k i)
    (hC : ∀ j i k, e.structC j i k = c * e.structD j i k) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (‖e.structD j i k‖ ^ 2 : ℂ)) +
      (c - 1) * ∑ r : Fin n, (‖∑ a : Fin n, e.structD a a r‖ ^ 2 : ℂ) = 0 := by
  have hsum_cdbar := sum3_cdbar_diag e
  rw [sum3_cdbar_split (fun i k r ↦ e.structC r i k * star (e.structD r i k))
      (fun i k r ↦ e.structC i r k * star (e.structD i r k))
      (fun i k r ↦ e.structC i r i * star (e.structD k r k))
      (fun i k r ↦ e.structD k r i * star (e.structD k i r))
      (fun i k r ↦ e.structD k r k * star (e.structD i i r)),
    sum3_T1 e hC, sum3_T2 e hC, sum3_T3 e hDskew hC, sum3_T4 e hDskew,
    sum3_T5 e hDskew] at hsum_cdbar
  linear_combination hsum_cdbar

/-- If `D` is skew-symmetric in its lower indices and `C = c * D` with `c ≠ -1`, then `D = 0`,
`C = 0`, and `L` is abelian. -/
theorem structC_structD_eq_zero_of_skew_and_proportional (e : J.UnitaryFrame n) {c : ℂ}
    (hc : c ≠ -1)
    (hDskew : ∀ j i k, e.structD j i k = -e.structD j k i)
    (hC : ∀ j i k, e.structC j i k = c * e.structD j i k) :
    (∀ j i k, e.structC j i k = 0) ∧ (∀ j i k, e.structD j i k = 0) ∧ IsLieAbelian L := by
  have htr (r : Fin n) : ∑ a : Fin n, e.structD a a r = 0 :=
    e.trace_structD_eq_zero_of_proportional hc hDskew hC r
  have hcon := e.normSq_structD_contraction_of_proportional c hDskew hC
  simp only [htr, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Complex.ofReal_zero, Finset.sum_const_zero, mul_zero, add_zero] at hcon
  have hre := congrArg Complex.re hcon
  have hre_sum :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (‖e.structD j i k‖ ^ 2 : ℂ)).re =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ‖e.structD j i k‖ ^ 2 := by
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre_sum, Complex.zero_re] at hre
  have hD0 : ∀ j i k, e.structD j i k = 0 := fun j i k ↦ by
    have hi : ∑ j : Fin n, ∑ k : Fin n, ‖e.structD j i k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun d _ ↦ sq_nonneg _).mp
          hre i (Finset.mem_univ i)
    have hj : ∑ k : Fin n, ‖e.structD j i k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        Finset.sum_nonneg fun d _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    have hk : ‖e.structD j i k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ sq_nonneg _).mp hj k (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
  have hC0 : ∀ j i k, e.structC j i k = 0 := fun j i k ↦ by
    rw [hC j i k, hD0 j i k, mul_zero]
  exact ⟨hC0, hD0, (e.isLieAbelian_iff_structC_structD_eq_zero).mpr ⟨hC0, hD0⟩⟩

/-- **Algebraic rigidity of flat $t$-Gauduchon connections for $t \ne 0, 2$** (Lafuente--Stanfield /
Guo--Zheng): if the $t$-Gauduchon connection coefficients
$\Gamma^{(t), j}_{ik} = (1 - t/2) D^j_{ik} + (t/2)(-C^j_{ik} + D^j_{ki})$ vanish identically in a
unitary frame `e` for some `t ≠ 0` and `t ≠ 2`, then `e.structC = 0`, `e.structD = 0`, and `L`
is abelian. -/
theorem eq_zero_of_gauduchonGamma_eq_zero (e : J.UnitaryFrame n) {t : ℝ}
    (ht0 : t ≠ 0) (ht2 : t ≠ 2)
    (hΓ : ∀ j i k, (1 - (t : ℂ) / 2) * e.structD j i k +
      ((t : ℂ) / 2) * (-e.structC j i k + e.structD j k i) = 0) :
    (∀ j i k, e.structC j i k = 0) ∧ (∀ j i k, e.structD j i k = 0) ∧ IsLieAbelian L := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have ht2C : (t : ℂ) ≠ 2 := fun h ↦ ht2 (Complex.ofReal_injective (by simpa using h))
  have hc_ne : (2 * (1 - (t : ℂ)) / (t : ℂ)) ≠ -1 := fun hc ↦ by
    have hmul : 2 * (1 - (t : ℂ)) = -(t : ℂ) := by
      have := congrArg (· * (t : ℂ)) hc
      simpa [div_mul_cancel₀ _ htC] using this
    exact ht2C (by linear_combination -hmul)
  exact e.structC_structD_eq_zero_of_skew_and_proportional hc_ne
    (e.structD_skew_of_gauduchonGamma hΓ) (e.structC_eq_of_gauduchonGamma ht0 hΓ)

end HermitianStructure.UnitaryFrame

end FlatGauduchonRigidity

/-! ### 2. Sharpness Witnesses at $t = 0$ and $t = 2$ -/

section SharpnessWitnesses

/-- Structure constants for the $3$-dimensional complex Heisenberg Lie algebra (`n = 3`) with
`C^2_{01} = -C^2_{10} = 1` and `D = 0`, giving a flat Chern connection (`t = 0`) that is
non-abelian and non-Kähler. -/
def heisenberg3Constants : HermitianLieConstants 3 where
  C j i k := if j = 2 then (if i = 0 ∧ k = 1 then 1 else if i = 1 ∧ k = 0 then -1 else 0) else 0
  D _ _ _ := 0
  C_skew j i k := by fin_cases j <;> fin_cases i <;> fin_cases k <;> norm_num
  bianchi_CC i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Fin.sum_univ_three]
  bianchi_CD i j k l := by simp
  bianchi_CDbar i j k l := by simp

/-- Structure constants for the $4$-dimensional Lie algebra
$\mathfrak{u}(2) \cong \mathfrak{su}(2) \oplus \mathfrak{u}(1)$ (`n = 2`) with Samelson
complex structure: `C^0_{01} = -C^0_{10} = 1`, `D^0_{01} = -D^0_{10} = -1`, `C = -D`, giving
a flat Bismut connection (`t = 2`) that is non-abelian and non-Kähler. -/
def u2Constants : HermitianLieConstants 2 where
  C j i k := if j = 0 then (if i = 0 ∧ k = 1 then 1 else if i = 1 ∧ k = 0 then -1 else 0) else 0
  D j i k := if j = 0 then (if i = 0 ∧ k = 1 then -1 else if i = 1 ∧ k = 0 then 1 else 0) else 0
  C_skew j i k := by fin_cases j <;> fin_cases i <;> fin_cases k <;> norm_num
  bianchi_CC i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Fin.sum_univ_two]
  bianchi_CD i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Fin.sum_univ_two]
  bianchi_CDbar i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Fin.sum_univ_two]

/-- Sharpness at `t = 0`: `HermitianLieModel heisenberg3Constants` is a nontrivial unimodular
$6$-dimensional Hermitian metric Lie algebra whose $0$-Gauduchon (Chern) connection vanishes
(`D = 0`), while `C^2_{01} = 1 ≠ 0` and the Lie algebra is non-abelian. -/
theorem flatGauduchon_sharp_zero_witness :
    Nontrivial (HermitianLieModel heisenberg3Constants) ∧
    Module.finrank ℝ (HermitianLieModel heisenberg3Constants) = 6 ∧
    IsUnimodular ℝ (HermitianLieModel heisenberg3Constants) ∧
    (∀ j i k,
      (1 - (0 : ℂ) / 2) * (HermitianLieModel.stdFrame heisenberg3Constants).structD j i k +
        ((0 : ℂ) / 2) * (-(HermitianLieModel.stdFrame heisenberg3Constants).structC j i k +
          (HermitianLieModel.stdFrame heisenberg3Constants).structD j k i) = 0) ∧
    (HermitianLieModel.stdFrame heisenberg3Constants).structC 2 0 1 = 1 ∧
    ¬ IsLieAbelian (HermitianLieModel heisenberg3Constants) := by
  refine ⟨⟨⟨0, HermitianLieModel.ofEuclidean (EuclideanSpace.single 0 1), fun h ↦ by
      have h0 := congrArg (fun x : HermitianLieModel heisenberg3Constants ↦ x.toEuclidean 0) h
      simp only [HermitianLieModel.toEuclidean_zero, HermitianLieModel.toEuclidean_ofEuclidean,
        PiLp.single_apply, ↓reduceIte] at h0
      exact zero_ne_one h0⟩⟩,
    by simpa using (HermitianLieModel.finrank_eq_two_mul (K := heisenberg3Constants)),
    ?_, ?_, ?_, ?_⟩
  · rw [HermitianLieModel.isUnimodular_iff]
    intro i; fin_cases i <;> simp [heisenberg3Constants]
  · intro j i k; rw [HermitianLieModel.structD_stdFrame]; simp [heisenberg3Constants]
  · rw [HermitianLieModel.structC_stdFrame]; simp [heisenberg3Constants]
  · intro hab
    have h0 := ((HermitianLieModel.isLieAbelian_iff heisenberg3Constants).mp hab).1 2 0 1
    simp [heisenberg3Constants] at h0

/-- Sharpness at `t = 2`: `HermitianLieModel u2Constants` is a nontrivial unimodular
$4$-dimensional Hermitian metric Lie algebra whose $2$-Gauduchon (Bismut) connection vanishes,
while `D^0_{01} = -1 ≠ 0`, `C^0_{01} = 1 ≠ 0`, and the Lie algebra is non-abelian. -/
theorem flatGauduchon_sharp_two_witness :
    Nontrivial (HermitianLieModel u2Constants) ∧
    Module.finrank ℝ (HermitianLieModel u2Constants) = 4 ∧
    IsUnimodular ℝ (HermitianLieModel u2Constants) ∧
    (∀ j i k,
      (1 - (2 : ℂ) / 2) * (HermitianLieModel.stdFrame u2Constants).structD j i k +
        ((2 : ℂ) / 2) * (-(HermitianLieModel.stdFrame u2Constants).structC j i k +
          (HermitianLieModel.stdFrame u2Constants).structD j k i) = 0) ∧
    (HermitianLieModel.stdFrame u2Constants).structD 0 0 1 = -1 ∧
    ¬ IsLieAbelian (HermitianLieModel u2Constants) := by
  refine ⟨⟨⟨0, HermitianLieModel.ofEuclidean (EuclideanSpace.single 0 1), fun h ↦ by
      have h0 := congrArg (fun x : HermitianLieModel u2Constants ↦ x.toEuclidean 0) h
      simp only [HermitianLieModel.toEuclidean_zero, HermitianLieModel.toEuclidean_ofEuclidean,
        PiLp.single_apply, ↓reduceIte] at h0
      exact zero_ne_one h0⟩⟩,
    by simpa using (HermitianLieModel.finrank_eq_two_mul (K := u2Constants)),
    ?_, ?_, ?_, ?_⟩
  · rw [HermitianLieModel.isUnimodular_iff]
    intro i; fin_cases i <;> simp [Fin.sum_univ_two, u2Constants]
  · intro j i k
    rw [HermitianLieModel.structC_stdFrame, HermitianLieModel.structD_stdFrame,
      HermitianLieModel.structD_stdFrame]
    fin_cases j <;> fin_cases i <;> fin_cases k <;> simp [u2Constants]
  · rw [HermitianLieModel.structD_stdFrame]; simp [u2Constants]
  · intro hab
    have h0 := ((HermitianLieModel.isLieAbelian_iff u2Constants).mp hab).2 0 0 1
    simp [u2Constants] at h0

end SharpnessWitnesses

end LieAlgebra
