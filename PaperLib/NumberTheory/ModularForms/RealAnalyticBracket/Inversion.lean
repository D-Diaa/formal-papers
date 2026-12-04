module

public import PaperLib.NumberTheory.ModularForms.RealAnalyticBracket.Identities

/-!
# Constructive Rational Rankin–Cohen Inversion and Sharpness Counterexample

Under standard Lean axioms, this module constructs explicit rational Rankin–Cohen inversion
coefficients `PaperLib.NumberTheory.ModularForms.RealAnalyticBracket.rankinCohenInvCoeff`
expressing every product
$(\widetilde{R}^a_{\tau, k} f)(\widetilde{R}^{r - a}_{\tau, \ell} g)$ ($0 \le a \le r \le r_0$) of
iterated normalized Maass raising operators as a $\mathbb{Q}$-linear combination of
$\widetilde{R}^{r - j}_{\tau, k + \ell + 2j}([f, g]_{(k, \ell), j})$ whenever
$\binom{k + \ell + 2j - 2}{j} \neq 0$ for all $1 \le j \le r_0$ (in particular whenever
$k + \ell + 2r_0 - 2 < 0$), proves sharpness of the binomial nonvanishing condition via an explicit
holomorphic polynomial counterexample at $(k, \ell, r_0) = (-1, 0, 2)$, and evaluates the level-one
Eisenstein bracket $[E_4, E_6]_{(4, 6), 1} = 3456\,\Delta$.

## Main declarations (in `PaperLib.NumberTheory.ModularForms.RealAnalyticBracket`)

- `rankinCohenInvCoeff`, `rankinCohenInvCoeff_zero`, `rankinCohenInvCoeff_succ`: explicit rational
  Rankin–Cohen inversion coefficients $c_{k, \ell, r, a, j} \in \mathbb{Q}$ and their base and
  step formulas.
- `ringChoose_ne_zero_of_lt_zero`, `iterNormMaassRaising_mul_eq_sum_realAnalyticRankinCohen`,
  `iterNormMaassRaising_mul_eq_sum_realAnalyticRankinCohen_of_lt_zero`: binomial nonvanishing in the
  negative-sum regime and constructive rational Rankin–Cohen inversion.
- `realAnalyticRankinCohen_neg_one_zero_two`,
  `exists_holomorphic_not_rankinCohen_inversion_neg_one_zero_two`: identical vanishing of
  $[f, g]_{(-1, 0), 2}$ and holomorphic sharpness counterexample refuting inversion when
  $\binom{k + \ell + 2j - 2}{j} = 0$.
- `realAnalyticRankinCohen_E₄_E₆`: level-one Eisenstein bracket evaluation
  $[E_4, E_6]_{(4, 6), 1} = 3456\,\Delta$.

## References

- J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Springer, 2008, doi:10.1007/978-3-540-74119-0.
- T. Kobayashi and M. Pevzner, *Differential symmetry breaking operators: II. Rankin–Cohen
  operators for symmetric pairs*, Sel. Math. 21 (2015), doi:10.1007/s00029-015-0208-8.
- D. Zagier, *Modular forms and differential operators*, Proc. Indian Acad. Sci. Math. Sci. 104
  (1994), 57–75, doi:10.1007/bf02830874.
-/

public noncomputable section

open Complex
open scoped Derivative Manifold ModularForm UpperHalfPlane

namespace PaperLib.NumberTheory.ModularForms.RealAnalyticBracket

open ModularForm Derivative PaperLib.NumberTheory.Automorphic.RankinCohen

/-- Explicit rational inversion coefficients `c_{k, ℓ, r, a, j} ∈ ℚ` expressing
`(R̃^a_{τ, k} f)(R̃^(r - a)_{τ, ℓ} g)` as a `ℚ`-linear combination of
`R̃^(r - j)_{τ, k + ℓ + 2j}([f, g]_{(k, ℓ), j})` for `0 ≤ j ≤ r`. -/
@[expose] def rankinCohenInvCoeff (k ℓ : ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, a, j => if a = 0 ∧ j = 0 then 1 else 0
  | r + 1, a, j =>
    let c := rankinCohenInvCoeff k ℓ r
    let d := Ring.choose (k + ℓ + 2 * (r : ℚ)) (r + 1)
    let w (m : ℕ) := Ring.choose (k + (r : ℚ)) (r + 1 - m) * Ring.choose (ℓ + (r : ℚ)) m
    let c₀ :=
      if j = r + 1 then d⁻¹
      else if j ≤ r then
        d⁻¹ * ∑ m ∈ Finset.range (r + 2), w m * ∑ b ∈ Finset.range m, (-1 : ℚ) ^ b * c b j
      else 0
    (-1 : ℚ) ^ a * c₀ +
      if j ≤ r then ∑ b ∈ Finset.range a, (-1 : ℚ) ^ (a - 1 - b) * c b j else 0

@[simp, grind =] theorem rankinCohenInvCoeff_zero (k ℓ : ℚ) (a j : ℕ) :
    rankinCohenInvCoeff k ℓ 0 a j = if a = 0 ∧ j = 0 then 1 else 0 := rfl

/-- Recursive step formula for `rankinCohenInvCoeff`. -/
theorem rankinCohenInvCoeff_succ (k ℓ : ℚ) (r a j : ℕ) :
    rankinCohenInvCoeff k ℓ (r + 1) a j =
      (-1 : ℚ) ^ a *
        (if j = r + 1 then (Ring.choose (k + ℓ + 2 * (r : ℚ)) (r + 1))⁻¹
         else if j ≤ r then
           (Ring.choose (k + ℓ + 2 * (r : ℚ)) (r + 1))⁻¹ *
             ∑ m ∈ Finset.range (r + 2),
               (Ring.choose (k + (r : ℚ)) (r + 1 - m) * Ring.choose (ℓ + (r : ℚ)) m) *
                 ∑ b ∈ Finset.range m, (-1 : ℚ) ^ b * rankinCohenInvCoeff k ℓ r b j
         else 0) +
      if j ≤ r then ∑ b ∈ Finset.range a, (-1 : ℚ) ^ (a - 1 - b) * rankinCohenInvCoeff k ℓ r b j
      else 0 := rfl

/-- If `k + ℓ + 2 * r₀ - 2 < 0`, then every generalized binomial coefficient
`Ring.choose (k + ℓ + 2 * j - 2) j` for `j ∈ Finset.Icc 1 r₀` is nonzero in `ℚ`. -/
theorem ringChoose_ne_zero_of_lt_zero {k ℓ : ℚ} {r₀ : ℕ}
    (h : k + ℓ + 2 * (r₀ : ℚ) - 2 < 0) :
    ∀ j ∈ Finset.Icc 1 r₀, Ring.choose (k + ℓ + 2 * (j : ℚ) - 2) j ≠ 0 := by
  have hstep : ∀ (x : ℚ) (n : ℕ),
      ((n + 1 : ℕ) : ℚ) * Ring.choose x (n + 1) = (x - (n : ℚ)) * Ring.choose x n := fun x n ↦ by
    have hs := Ring.choose_smul_choose x (Nat.le_succ n)
    simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
      Ring.choose_one_right, nsmul_eq_mul] at hs
    linear_combination hs
  have hneg : ∀ {x : ℚ}, x < 0 → ∀ n : ℕ, Ring.choose x n ≠ 0 := fun {x} hx n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hne : (x - (n : ℚ)) * Ring.choose x n ≠ 0 :=
        mul_ne_zero (ne_of_lt (by linarith [show (0 : ℚ) ≤ (n : ℚ) by positivity])) ih
      intro h0
      exact hne (by rw [← hstep x n, h0, mul_zero])
  intro j hj
  have hjle : (j : ℚ) ≤ (r₀ : ℚ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
  exact hneg (by linarith) j

private lemma alternating_telescoping_sum (x : ℕ → ℂ) (m : ℕ) :
    x m = (-1 : ℂ) ^ m * x 0 +
      ∑ b ∈ Finset.range m, (-1 : ℂ) ^ (m - 1 - b) * (x b + x (b + 1)) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have hsum_neg : ∑ b ∈ Finset.range m, (-1 : ℂ) ^ (m - b) * (x b + x (b + 1)) =
        -∑ b ∈ Finset.range m, (-1 : ℂ) ^ (m - 1 - b) * (x b + x (b + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have := Finset.mem_range.mp hb
      rw [show m - b = (m - 1 - b) + 1 by omega, pow_succ]; ring
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, hsum_neg,
      show (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) by rw [pow_succ]; ring]
    linear_combination -ihm

private lemma rankinCohenInv_mul_x0 {r : ℕ} {x y : ℕ → ℂ} {w : ℕ → ℚ} {c : ℕ → ℕ → ℚ} {d : ℚ}
    (hcv : (d : ℂ) = ∑ m ∈ Finset.range (r + 2), (w m : ℂ))
    (hS : ∀ b ≤ r, x b + x (b + 1) = ∑ j ∈ Finset.range (r + 1), (c b j : ℂ) * y j)
    (hyr1 : y (r + 1) = ∑ m ∈ Finset.range (r + 2), (-1 : ℂ) ^ m * (w m : ℂ) * x m) :
    (d : ℂ) * x 0 = y (r + 1) +
      ∑ j ∈ Finset.range (r + 1),
        (∑ m ∈ Finset.range (r + 2),
          (w m : ℂ) * ∑ b ∈ Finset.range m, (-1 : ℂ) ^ b * (c b j : ℂ)) * y j := by
  have hsub : y (r + 1) = (d : ℂ) * x 0 -
      ∑ m ∈ Finset.range (r + 2),
        (w m : ℂ) * ∑ b ∈ Finset.range m, (-1 : ℂ) ^ b * (x b + x (b + 1)) := by
    rw [hyr1, hcv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm2 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [alternating_telescoping_sum x m, mul_add, ← mul_assoc,
      mul_right_comm ((-1 : ℂ) ^ m) (w m : ℂ), hm2, one_mul, Finset.mul_sum, Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbm := Finset.mem_range.mp hb
    set q := m - 1 - b
    have hm_eq : (-1 : ℂ) ^ m = (-1 : ℂ) ^ q * (-1 : ℂ) ^ b * (-1) := by
      rw [show m = q + (b + 1) by omega, pow_add, pow_succ]; ring
    have hmb : (-1 : ℂ) ^ m * (-1 : ℂ) ^ q = -((-1 : ℂ) ^ b) := by
      rw [hm_eq]
      have hsq : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-1 : ℂ) ^ b * (-1) * hsq
    linear_combination (w m : ℂ) * (x b + x (b + 1)) * hmb
  have hswap_j : ∑ m ∈ Finset.range (r + 2),
        (w m : ℂ) * ∑ b ∈ Finset.range m, (-1 : ℂ) ^ b * (x b + x (b + 1)) =
      ∑ j ∈ Finset.range (r + 1),
        (∑ m ∈ Finset.range (r + 2),
          (w m : ℂ) * ∑ b ∈ Finset.range m, (-1 : ℂ) ^ b * (c b j : ℂ)) * y j := by
    have hm_j : ∀ m ∈ Finset.range (r + 2),
        (w m : ℂ) * (∑ b ∈ Finset.range m, (-1 : ℂ) ^ b * (x b + x (b + 1))) =
        ∑ j ∈ Finset.range (r + 1),
          ((w m : ℂ) * ∑ b ∈ Finset.range m, (-1 : ℂ) ^ b * (c b j : ℂ)) * y j := by
      intro m hm
      have hmle := Finset.mem_range_succ_iff.mp hm
      rw [Finset.sum_congr rfl fun b hb ↦ by
        have := Finset.mem_range.mp hb
        rw [hS b (by omega), Finset.mul_sum], Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]
    rw [Finset.sum_congr rfl hm_j, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hswap_j] at hsub; linear_combination -hsub

/-- Constructive rational Rankin–Cohen inversion: assuming `Ring.choose (k + ℓ + 2 * j - 2) j ≠ 0`
for all `1 ≤ j ≤ r₀`, every product `(R̃^a_{τ, k} f)(R̃^(r - a)_{τ, ℓ} g)` (`0 ≤ a ≤ r ≤ r₀`) is a
`ℚ`-linear combination of `R̃^(r - j)_{τ, k + ℓ + 2j}([f, g]_{(k, ℓ), j})` with explicit
coefficients `rankinCohenInvCoeff k ℓ r a j`. -/
theorem iterNormMaassRaising_mul_eq_sum_realAnalyticRankinCohen {k ℓ : ℚ} {r₀ r a : ℕ}
    (hchoose : ∀ j ∈ Finset.Icc 1 r₀, Ring.choose (k + ℓ + 2 * (j : ℚ) - 2) j ≠ 0)
    (hr : r ≤ r₀) (ha : a ≤ r) {f g : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (hg : IsSmoothOnUpperHalfPlane g) (τ : ℍ) :
    iterNormMaassRaising (k : ℂ) a f τ * iterNormMaassRaising (ℓ : ℂ) (r - a) g τ =
      ∑ j ∈ Finset.range (r + 1),
        (rankinCohenInvCoeff k ℓ r a j : ℂ) *
          iterNormMaassRaising ((k : ℂ) + (ℓ : ℂ) + 2 * (j : ℂ)) (r - j)
            (realAnalyticRankinCohen k ℓ j f g) τ := by
  induction r generalizing a τ with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero ha; simp
  | succ r ih =>
    have hr0 : r ≤ r₀ := Nat.le_of_succ_le hr
    let x (m : ℕ) : ℂ :=
      iterNormMaassRaising (k : ℂ) m f τ * iterNormMaassRaising (ℓ : ℂ) (r + 1 - m) g τ
    let y (j : ℕ) : ℂ :=
      iterNormMaassRaising ((k : ℂ) + (ℓ : ℂ) + 2 * (j : ℂ)) (r + 1 - j)
        (realAnalyticRankinCohen k ℓ j f g) τ
    let c := rankinCohenInvCoeff k ℓ r
    let d : ℚ := Ring.choose (k + ℓ + 2 * (r : ℚ)) (r + 1)
    let w (m : ℕ) : ℚ := Ring.choose (k + (r : ℚ)) (r + 1 - m) * Ring.choose (ℓ + (r : ℚ)) m
    let c₀ (j : ℕ) : ℚ :=
      if j = r + 1 then d⁻¹
      else if j ≤ r then
        d⁻¹ * ∑ m ∈ Finset.range (r + 2), w m * ∑ b ∈ Finset.range m, (-1 : ℚ) ^ b * c b j
      else 0
    have hd_rat : d ≠ 0 := by
      have h := hchoose (r + 1) (Finset.mem_Icc.mpr ⟨by omega, hr⟩)
      rwa [show k + ℓ + 2 * ((r + 1 : ℕ) : ℚ) - 2 = k + ℓ + 2 * (r : ℚ) by push_cast; ring] at h
    have hd : (d : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hd_rat
    have hS : ∀ b ≤ r, x b + x (b + 1) = ∑ j ∈ Finset.range (r + 1), (c b j : ℂ) * y j := by
      intro b hb
      have hfun : (iterNormMaassRaising (k : ℂ) b f * iterNormMaassRaising (ℓ : ℂ) (r - b) g) =
          fun z ↦ ∑ j ∈ Finset.range (r + 1), (c b j : ℂ) *
            iterNormMaassRaising ((k : ℂ) + (ℓ : ℂ) + 2 * (j : ℂ)) (r - j)
              (realAnalyticRankinCohen k ℓ j f g) z := funext (ih hr0 hb)
      have hlhs : normMaassRaising ((k : ℂ) + (ℓ : ℂ) + 2 * (r : ℂ))
          (iterNormMaassRaising (k : ℂ) b f * iterNormMaassRaising (ℓ : ℂ) (r - b) g) τ =
          x b + x (b + 1) := by
        rw [show (k : ℂ) + (ℓ : ℂ) + 2 * (r : ℂ) =
            ((k : ℂ) + 2 * (b : ℂ)) + ((ℓ : ℂ) + 2 * ((r - b : ℕ) : ℂ)) by
              rw [Nat.cast_sub hb]; ring,
          normMaassRaising_mul _ _ (hf.iterNormMaassRaising _ b).isC1
            (hg.iterNormMaassRaising _ (r - b)).isC1 τ,
          ← iterNormMaassRaising_succ, ← iterNormMaassRaising_succ]
        dsimp only [x]
        rw [show r - b + 1 = r + 1 - b by omega, show r + 1 - (b + 1) = r - b by omega]; ring
      have hsm : ∀ j ∈ Finset.range (r + 1), IsSmoothOnUpperHalfPlane (fun z ↦ (c b j : ℂ) *
          iterNormMaassRaising ((k : ℂ) + (ℓ : ℂ) + 2 * (j : ℂ)) (r - j)
            (realAnalyticRankinCohen k ℓ j f g) z) := fun j _ ↦
        (((hf.realAnalyticRankinCohen k ℓ j hg).iterNormMaassRaising _ (r - j)).smul (c b j : ℂ))
      have hrhs := iterNormMaassRaising_finset_sum ((k : ℂ) + (ℓ : ℂ) + 2 * (r : ℂ)) 1
        (Finset.range (r + 1)) _ hsm τ
      simp only [iterNormMaassRaising_one] at hrhs
      rw [← hlhs, hfun, hrhs]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle := Finset.mem_range_succ_iff.mp hj
      rw [show (fun z ↦ (c b j : ℂ) * iterNormMaassRaising ((k : ℂ) + (ℓ : ℂ) + 2 * (j : ℂ))
            (r - j) (realAnalyticRankinCohen k ℓ j f g) z) =
          (c b j : ℂ) • iterNormMaassRaising ((k : ℂ) + (ℓ : ℂ) + 2 * (j : ℂ)) (r - j)
            (realAnalyticRankinCohen k ℓ j f g) from rfl,
        normMaassRaising_smul _ _
          ((hf.realAnalyticRankinCohen k ℓ j hg).iterNormMaassRaising _ (r - j)).isC1 τ,
        show (k : ℂ) + (ℓ : ℂ) + 2 * (r : ℂ) =
          ((k : ℂ) + (ℓ : ℂ) + 2 * (j : ℂ)) + 2 * ((r - j : ℕ) : ℂ) by
          rw [Nat.cast_sub hjle]; ring,
        ← iterNormMaassRaising_succ, show r - j + 1 = r + 1 - j by omega]
    have hcv : (d : ℂ) = ∑ m ∈ Finset.range (r + 2), (w m : ℂ) := by
      have h := Ring.add_choose_eq (r + 1) (Commute.all (ℓ + (r : ℚ)) (k + (r : ℚ)))
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ Ring.choose (ℓ + (r : ℚ)) i * Ring.choose (k + (r : ℚ)) j) (r + 1),
        show ℓ + (r : ℚ) + (k + (r : ℚ)) = k + ℓ + 2 * (r : ℚ) by ring] at h
      exact_mod_cast (by simpa [d, w, mul_comm] using h)
    have hyr1 : y (r + 1) = ∑ m ∈ Finset.range (r + 2), (-1 : ℂ) ^ m * (w m : ℂ) * x m := by
      dsimp only [y]
      rw [Nat.sub_self, iterNormMaassRaising_zero,
        realAnalyticRankinCohen_eq_sum_iterNormMaassRaising k ℓ (r + 1) hf hg τ,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmle : m ≤ r + 1 := Finset.mem_range_succ_iff.mp hm
      have hw_cast : (w m : ℂ) = (Ring.choose (k + ((r + 1 : ℕ) : ℚ) - 1) (r + 1 - m) : ℂ) *
          (Ring.choose (ℓ + ((r + 1 : ℕ) : ℚ) - 1) m : ℂ) := by
        dsimp only [w]
        rw [Rat.cast_mul, show ((Ring.choose (k + (r : ℚ)) (r + 1 - m) : ℚ) : ℂ) =
            Ring.choose ((k : ℂ) + (r : ℂ)) (r + 1 - m) by
              simpa using Ring.map_choose (Rat.castHom ℂ) (k + (r : ℚ)) (r + 1 - m),
          show ((Ring.choose (ℓ + (r : ℚ)) m : ℚ) : ℂ) = Ring.choose ((ℓ : ℂ) + (r : ℂ)) m by
            simpa using Ring.map_choose (Rat.castHom ℂ) (ℓ + (r : ℚ)) m]
        push_cast
        rw [show (k : ℂ) + ((r : ℂ) + 1) - 1 = (k : ℂ) + (r : ℂ) by ring,
          show (ℓ : ℂ) + ((r : ℂ) + 1) - 1 = (ℓ : ℂ) + (r : ℂ) by ring]
      rw [show r + 1 + 1 - 1 - m = r + 1 - m by omega, Nat.sub_sub_self hmle, hw_cast]
      dsimp only [x]; ring
    have hx0 : x 0 = ∑ j ∈ Finset.range (r + 2), (c₀ j : ℂ) * y j := by
      apply mul_left_cancel₀ hd
      rw [rankinCohenInv_mul_x0 hcv hS hyr1, Finset.sum_range_succ _ (r + 1), mul_add,
        Finset.mul_sum]
      have hc0_top : (d : ℂ) * ((c₀ (r + 1) : ℂ) * y (r + 1)) = y (r + 1) := by
        simp only [c₀, ite_true, Rat.cast_inv]
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      have hc0_low : ∀ j ∈ Finset.range (r + 1), (d : ℂ) * ((c₀ j : ℂ) * y j) =
          (∑ m ∈ Finset.range (r + 2),
            (w m : ℂ) * ∑ b ∈ Finset.range m, (-1 : ℂ) ^ b * (c b j : ℂ)) * y j := by
        intro j hj
        have hjle := Finset.mem_range_succ_iff.mp hj
        have hjne : j ≠ r + 1 := by omega
        dsimp only [c₀]
        rw [ite_eq_right hjne, ite_eq_left hjle]; push_cast
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      rw [hc0_top, Finset.sum_congr rfl hc0_low, add_comm]
    have hS_ext : ∀ b ≤ r, x b + x (b + 1) =
        ∑ j ∈ Finset.range (r + 2), (if j ≤ r then (c b j : ℂ) else 0) * y j := fun b hb ↦ by
      rw [Finset.sum_range_succ, ite_eq_right (by omega), zero_mul, add_zero, hS b hb]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range_succ_iff.mp hj)]
    have hsum_a : ∑ b ∈ Finset.range a, (-1 : ℂ) ^ (a - 1 - b) * (x b + x (b + 1)) =
        ∑ j ∈ Finset.range (r + 2),
          ∑ b ∈ Finset.range a,
            (-1 : ℂ) ^ (a - 1 - b) * ((if j ≤ r then (c b j : ℂ) else 0) * y j) := by
      rw [Finset.sum_congr rfl fun b hb ↦ by
        have := Finset.mem_range.mp hb
        rw [hS_ext b (by omega), Finset.mul_sum], Finset.sum_comm]
    change x a = ∑ j ∈ Finset.range (r + 2), (rankinCohenInvCoeff k ℓ (r + 1) a j : ℂ) * y j
    rw [alternating_telescoping_sum x a, hx0, Finset.mul_sum, hsum_a, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hjmem ↦ ?_
    have hjlt := Finset.mem_range.mp hjmem
    simp only [rankinCohenInvCoeff]
    rcases lt_trichotomy j (r + 1) with hj | rfl | hj
    · have hjle : j ≤ r := by omega
      have hjne : j ≠ r + 1 := by omega
      simp [hjle, hjne, c₀, d, w, c, Finset.sum_mul, add_mul, mul_assoc]
    · have hjnot : ¬ (r + 1 ≤ r) := by omega
      simp [hjnot, c₀, d, w, c, mul_assoc]
    · omega

/-- Specialization of `iterNormMaassRaising_mul_eq_sum_realAnalyticRankinCohen` to the negative-sum
regime `k + ℓ + 2 * r₀ - 2 < 0`. -/
theorem iterNormMaassRaising_mul_eq_sum_realAnalyticRankinCohen_of_lt_zero {k ℓ : ℚ} {r₀ r a : ℕ}
    (hlt : k + ℓ + 2 * (r₀ : ℚ) - 2 < 0) (hr : r ≤ r₀) (ha : a ≤ r) {f g : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (hg : IsSmoothOnUpperHalfPlane g) (τ : ℍ) :
    iterNormMaassRaising (k : ℂ) a f τ * iterNormMaassRaising (ℓ : ℂ) (r - a) g τ =
      ∑ j ∈ Finset.range (r + 1),
        (rankinCohenInvCoeff k ℓ r a j : ℂ) *
          iterNormMaassRaising ((k : ℂ) + (ℓ : ℂ) + 2 * (j : ℂ)) (r - j)
            (realAnalyticRankinCohen k ℓ j f g) τ :=
  iterNormMaassRaising_mul_eq_sum_realAnalyticRankinCohen (ringChoose_ne_zero_of_lt_zero hlt) hr
    ha hf hg τ

/-- At `(k, ℓ, r) = (-1, 0, 2)`, the binary Rankin–Cohen bracket `[f, g]_{(-1, 0), 2}` vanishes
identically for all `f, g : ℍ → ℂ`. -/
theorem realAnalyticRankinCohen_neg_one_zero_two (f g : ℍ → ℂ) :
    realAnalyticRankinCohen (-1) 0 2 f g = 0 := by
  ext τ
  rw [realAnalyticRankinCohen_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h12 : Ring.choose (1 : ℂ) 2 = 0 := by simpa using Ring.choose_natCast (R := ℂ) 1 2
  push_cast
  rw [show (-1 : ℂ) + 2 - 1 = 0 by ring, show (0 : ℂ) + 2 - 1 = 1 by ring]
  simp [h12]

/-- Sharpness counterexample at `(k, ℓ, r₀) = (-1, 0, 2)`: although `k + ℓ + 2 * r - 2 ≠ 0` for
every `0 ≤ r ≤ 2`, `Ring.choose (k + ℓ + 2 * 2 - 2) 2 = 0`, and for the holomorphic polynomials
`f(τ) = 1 + (i/2)(τ - i) - (i/2)(τ - i)^2` and `g(τ) = 1 + (τ - i)` there exist no complex
coefficients `c₀, c₁, c₂ ∈ ℂ` expressing `(R̃^a_{τ, -1} f)(R̃^(2 - a)_{τ, 0} g)` as a linear
combination of `R̃^(2 - j)_{τ, -1 + 2j}([f, g]_{(-1, 0), j})` for any `0 ≤ a ≤ 2`. -/
theorem exists_holomorphic_not_rankinCohen_inversion_neg_one_zero_two :
    (∀ r ∈ Finset.range 3, (-1 : ℚ) + 0 + 2 * (r : ℚ) - 2 ≠ 0) ∧
    Ring.choose ((-1 : ℚ) + 0 + 2 * (2 : ℚ) - 2) 2 = 0 ∧
    ∃ f g : ℍ → ℂ, IsHolomorphicOnUpperHalfPlane f ∧ IsHolomorphicOnUpperHalfPlane g ∧
      ∀ a ∈ Finset.range 3, ∀ c : ℕ → ℂ,
        (fun τ ↦ iterNormMaassRaising (-1 : ℂ) a f τ *
            iterNormMaassRaising (0 : ℂ) (2 - a) g τ) ≠
          fun τ ↦ ∑ j ∈ Finset.range 3, c j *
            iterNormMaassRaising ((-1 : ℂ) + (0 : ℂ) + 2 * (j : ℂ)) (2 - j)
              (realAnalyticRankinCohen (-1) 0 j f g) τ := by
  have hlin : ∀ r ∈ Finset.range 3, (-1 : ℚ) + 0 + 2 * (r : ℚ) - 2 ≠ 0 := by
    intro r hr; fin_cases hr <;> norm_num
  have hch0 : Ring.choose ((-1 : ℚ) + 0 + 2 * (2 : ℚ) - 2) 2 = 0 := by
    rw [show (-1 : ℚ) + 0 + 2 * (2 : ℚ) - 2 = ((1 : ℕ) : ℚ) by norm_num, Ring.choose_natCast]
    norm_num
  let u : ℍ → ℂ := (fun τ : ℍ ↦ (τ : ℂ)) - fun _ ↦ I
  let f : ℍ → ℂ := (fun _ ↦ (1 : ℂ)) + (I / 2) • u - (I / 2) • (u * u)
  let g : ℍ → ℂ := (fun _ ↦ (1 : ℂ)) + u
  have hu_md : MDiff u := UpperHalfPlane.mdifferentiable_coe.sub mdifferentiable_const
  have hf_hol : IsHolomorphicOnUpperHalfPlane f := (isHolomorphicOnUpperHalfPlane_iff _).mpr <|
    (mdifferentiable_const.add (hu_md.const_smul _)).sub ((hu_md.mul hu_md).const_smul _)
  have hg_hol : IsHolomorphicOnUpperHalfPlane g := (isHolomorphicOnUpperHalfPlane_iff _).mpr <|
    mdifferentiable_const.add hu_md
  have hu_sm : IsSmoothOnUpperHalfPlane u :=
    ((isHolomorphicOnUpperHalfPlane_iff _).mpr hu_md).isSmooth
  have hdu : dUpperHalfPlane u = fun _ ↦ 1 := by
    ext τ
    rw [dUpperHalfPlane_sub ((isHolomorphicOnUpperHalfPlane_iff _).mpr
      UpperHalfPlane.mdifferentiable_coe).isC1 (isSmoothOnUpperHalfPlane_const I).isC1 τ]
    simp
  have hdu2 : dUpperHalfPlane (u * u) = (2 : ℂ) • u := by
    ext τ; rw [dUpperHalfPlane_mul hu_sm.isC1 hu_sm.isC1 τ, hdu]; simp; ring
  have hdf1 : dUpperHalfPlane f = (fun _ ↦ I / 2) - I • u := by
    ext τ
    rw [dUpperHalfPlane_sub ((isSmoothOnUpperHalfPlane_const 1).add (hu_sm.smul _)).isC1
        ((hu_sm.mul hu_sm).smul _).isC1 τ,
      dUpperHalfPlane_add (isSmoothOnUpperHalfPlane_const 1).isC1 (hu_sm.smul _).isC1 τ,
      dUpperHalfPlane_const, dUpperHalfPlane_smul _ hu_sm.isC1 τ,
      dUpperHalfPlane_smul _ (hu_sm.mul hu_sm).isC1 τ, hdu, hdu2]
    simp; ring
  have hdf2 : dUpperHalfPlane^[2] f = fun _ ↦ -I := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hdf1]
    ext τ
    rw [dUpperHalfPlane_sub (isSmoothOnUpperHalfPlane_const _).isC1 (hu_sm.smul I).isC1 τ,
      dUpperHalfPlane_const, dUpperHalfPlane_smul I hu_sm.isC1 τ, hdu]
    simp
  have hdg1 : dUpperHalfPlane g = fun _ ↦ 1 := by
    ext τ; rw [dUpperHalfPlane_add (isSmoothOnUpperHalfPlane_const 1).isC1 hu_sm.isC1 τ, hdu]; simp
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf0 : iterNormMaassRaising (-1) 0 f UpperHalfPlane.I = 1 := by simp [f, u]
  have hg0 : iterNormMaassRaising 0 0 g UpperHalfPlane.I = 1 := by simp [g, u]
  have hf1 : iterNormMaassRaising (-1) 1 f UpperHalfPlane.I = -(2 * Real.pi : ℂ)⁻¹ := by
    rw [iterNormMaassRaising_one, normMaassRaising_eq_neg_two_pi_I_inv, hdf1]
    simp [f, u]; field_simp [hpi, I_ne_zero]; linear_combination I_sq
  have hg1 : iterNormMaassRaising 0 1 g UpperHalfPlane.I = I * (2 * Real.pi : ℂ)⁻¹ := by
    rw [iterNormMaassRaising_one, normMaassRaising_eq_neg_two_pi_I_inv, hdg1]; simp
  have hf2 : iterNormMaassRaising (-1) 2 f UpperHalfPlane.I = I / (4 * (Real.pi : ℂ) ^ 2) := by
    have h01 : Ring.choose (0 : ℂ) 1 = 0 := by simp
    have h02 : Ring.choose (0 : ℂ) 2 = 0 := by simp
    rw [iterNormMaassRaising_eq_sum_dUpperHalfPlane (-1) 2 hf_hol.isSmooth UpperHalfPlane.I,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, show (-1 : ℂ) + 2 - 1 = 0 by ring, Nat.sub_zero,
      show 2 - 1 = 1 from rfl, Nat.sub_self, h02, h01, Ring.choose_zero_right, hdf2,
      UpperHalfPlane.I_im, Complex.ofReal_one, show (-(2 - 2) : ℤ) = 0 by norm_num, zpow_zero,
      mul_one, Nat.factorial, Nat.cast_one]
    field_simp [hpi, I_ne_zero]
    rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]; ring
  have hg2 : iterNormMaassRaising 0 2 g UpperHalfPlane.I = I / (4 * (Real.pi : ℂ) ^ 2) := by
    have hg_eq : g = (fun _ ↦ (1 : ℂ) - I) + fun τ : ℍ ↦ (τ : ℂ) := by
      ext τ; simp [g, u]; ring
    have hc0 : iterNormMaassRaising 0 2 (fun _ : ℍ ↦ (1 : ℂ) - I) = 0 := by
      rw [iterNormMaassRaising_succ 0 1, show iterNormMaassRaising 0 1 (fun _ : ℍ ↦ (1 : ℂ) - I) =
        0 by ext z; simp, show (0 : ℂ) + 2 * ((1 : ℕ) : ℂ) = 2 by norm_num]
      ext z; simp
    rw [hg_eq, iterNormMaassRaising_add 0 2 (isSmoothOnUpperHalfPlane_const _)
      ((isHolomorphicOnUpperHalfPlane_iff _).mpr UpperHalfPlane.mdifferentiable_coe).isSmooth
      UpperHalfPlane.I, hc0, Pi.zero_apply, zero_add, iterNormMaassRaising_two_coe_at_I]
  have hy0 : iterNormMaassRaising ((-1 : ℂ) + (0 : ℂ) + 2 * (0 : ℂ)) 2
      (realAnalyticRankinCohen (-1) 0 0 f g) UpperHalfPlane.I = 0 := by
    rw [realAnalyticRankinCohen_zero, mul_zero, add_zero,
      iterNormMaassRaising_mul (-1) 0 2 hf_hol.isSmooth hg_hol.isSmooth UpperHalfPlane.I,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hf0, hg0, hf1, hg1, hf2,
      hg2]
    norm_num; field_simp [hpi]; ring
  have hy1 : iterNormMaassRaising ((-1 : ℂ) + (0 : ℂ) + 2 * (1 : ℂ)) 1
      (realAnalyticRankinCohen (-1) 0 1 f g) UpperHalfPlane.I = 0 := by
    have hrc1 : realAnalyticRankinCohen (-1) 0 1 f g = -(f * iterNormMaassRaising 0 1 g) := by
      ext τ
      rw [realAnalyticRankinCohen_eq_sum_iterNormMaassRaising (-1) 0 1 hf_hol.isSmooth
        hg_hol.isSmooth τ, Finset.sum_range_succ, Finset.sum_range_one]
      push_cast; simp
    rw [hrc1, iterNormMaassRaising_one,
      show (-1 : ℂ) + 0 + 2 * 1 = (-1 : ℂ) + ((0 : ℂ) + 2 * ((1 : ℕ) : ℂ)) by push_cast; ring,
      normMaassRaising_neg _ (hf_hol.isSmooth.mul (hg_hol.isSmooth.iterNormMaassRaising 0 1)).isC1
        UpperHalfPlane.I,
      normMaassRaising_mul (-1) ((0 : ℂ) + 2 * ((1 : ℕ) : ℂ)) hf_hol.isSmooth.isC1
        (hg_hol.isSmooth.iterNormMaassRaising 0 1).isC1 UpperHalfPlane.I,
      ← iterNormMaassRaising_one (-1) f, ← iterNormMaassRaising_succ 0 1 g, hf1,
      show f UpperHalfPlane.I = 1 by simp [f, u], hg1, hg2]
    field_simp [hpi]; ring
  have hy2 : iterNormMaassRaising ((-1 : ℂ) + (0 : ℂ) + 2 * (2 : ℂ)) 0
      (realAnalyticRankinCohen (-1) 0 2 f g) UpperHalfPlane.I = 0 := by
    simp [realAnalyticRankinCohen_neg_one_zero_two]
  refine ⟨hlin, hch0, f, g, hf_hol, hg_hol, fun a ha c heq ↦ ?_⟩
  have hval := congrFun heq UpperHalfPlane.I
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hval
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero,
    show 2 - 1 = 1 from rfl, Nat.sub_self] at hval
  rw [hy0, hy1, hy2] at hval
  simp only [mul_zero, add_zero] at hval
  have hnz : I / (4 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    div_ne_zero I_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi))
  fin_cases ha
  · rw [Nat.sub_zero, hf0, hg2, one_mul] at hval; exact hnz hval
  · rw [show 2 - 1 = 1 from rfl, hf1, hg1] at hval
    exact hnz (by field_simp [hpi] at hval ⊢; linear_combination -hval)
  · rw [Nat.sub_self, hf2, hg0, mul_one] at hval; exact hnz hval

/-- Level-one Eisenstein evaluation of `realAnalyticRankinCohen`:
`[E₄, E₆]_{(4, 6), 1} = 3456 • Δ`. -/
theorem realAnalyticRankinCohen_E₄_E₆ :
    realAnalyticRankinCohen 4 6 1 ⇑ModularForm.E₄ ⇑ModularForm.E₆ =
      (3456 : ℂ) • ⇑CuspForm.discriminant := by
  have h4 : IsHolomorphicOnUpperHalfPlane ⇑ModularForm.E₄ :=
    (isHolomorphicOnUpperHalfPlane_iff _).mpr (ModularFormClass.holo ModularForm.E₄)
  have h6 : IsHolomorphicOnUpperHalfPlane ⇑ModularForm.E₆ :=
    (isHolomorphicOnUpperHalfPlane_iff _).mpr (ModularFormClass.holo ModularForm.E₆)
  refine (realAnalyticRankinCohen_eq_rankinCohenBracket 4 6 1 h4 h6).trans ?_
  rw [rankinCohenBracket_E₄_E₆, smul_smul, CuspForm.coe_discriminant]
  norm_num

end PaperLib.NumberTheory.ModularForms.RealAnalyticBracket

end
