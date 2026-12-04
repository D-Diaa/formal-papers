module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PaperLib.Combinatorics.Configuration.BezoutLines

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification and Ruling Families of Doubly-Ruled Quadric Surfaces in `ℝ³`

Develops the affine classification of irreducible real quadric surfaces containing two distinct
affine lines through a regular point, reducing them via an explicit invertible affine coordinate
change to the canonical normal form $u v = w (\alpha w + \beta)$ ($\beta \ne 0$) and decomposing
all affine lines on the surface into two infinite transversal ruling families.

## Main definitions

- `PaperLib.Configuration.IsDoublyRuledQuadric`: an irreducible degree-$2$ polynomial
  $f \in \mathbb{R}[X_0, X_1, X_2]$ whose zero set contains two distinct affine lines meeting at a
  regular point of $Z(f)$.

## Main results

- `PaperLib.Configuration.isDoublyRuledQuadric_of_regular_twoRich`: characterization of
  `IsDoublyRuledQuadric` from a regular $2$-rich point on an irreducible quadric.
- `PaperLib.Configuration.doublyRuledQuadric_rulings`: every doubly-ruled quadric admits two
  infinite families $\mathcal{R}_1, \mathcal{R}_2$ of affine lines contained in $Z(f)$ whose union
  covers all affine lines in $Z(f)$ and such that every line in either family misses at most one
  line of the opposite family.

## References

- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. (2) **181** (2015), no. 1, 155–190, doi:10.4007/annals.2015.181.1.2.
- L. Guth, *Polynomial Methods in Combinatorics*, University Lecture Series, vol. 64,
  Amer. Math. Soc., Providence, RI, 2016, Ch. 9, doi:10.1090/ulect/064.
-/

public section

namespace PaperLib.Configuration

open MvPolynomial

/-- An irreducible real quadric `f ∈ ℝ[X₀, X₁, X₂]` is *doubly ruled* if its zero set contains
two distinct affine lines passing through a regular point of `Z(f)`. -/
@[expose] def IsDoublyRuledQuadric (f : MvPolynomial (Fin 3) ℝ) : Prop :=
  Irreducible f ∧ f.totalDegree = 2 ∧
    ∃ x₀ : Fin 3 → ℝ,
      MvPolynomial.eval x₀ f = 0 ∧
      (∃ m : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv m f) ≠ 0) ∧
      ∃ ℓ₁ ℓ₂ : Set (Fin 3 → ℝ),
        IsAffineLine ℓ₁ ∧ IsAffineLine ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
        x₀ ∈ ℓ₁ ∧ x₀ ∈ ℓ₂ ∧
        (∀ x ∈ ℓ₁, MvPolynomial.eval x f = 0) ∧
        (∀ x ∈ ℓ₂, MvPolynomial.eval x f = 0)

/-- The zero polynomial is not a doubly-ruled quadric. -/
@[simp]
theorem not_isDoublyRuledQuadric_zero : ¬IsDoublyRuledQuadric 0 :=
  fun h ↦ h.1.ne_zero rfl

/-- Any irreducible degree-2 polynomial admitting a regular point on two distinct affine lines in
its zero set satisfies `IsDoublyRuledQuadric`. -/
theorem isDoublyRuledQuadric_of_regular_twoRich {f : MvPolynomial (Fin 3) ℝ}
    (hirr : Irreducible f) (hdeg : f.totalDegree = 2)
    {x₀ : Fin 3 → ℝ} (hx₀ : MvPolynomial.eval x₀ f = 0)
    (hreg : ∃ m : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv m f) ≠ 0)
    {ℓ₁ ℓ₂ : Set (Fin 3 → ℝ)} (h₁ : IsAffineLine ℓ₁) (h₂ : IsAffineLine ℓ₂) (hne : ℓ₁ ≠ ℓ₂)
    (hx₁ : x₀ ∈ ℓ₁) (hx₂ : x₀ ∈ ℓ₂)
    (hsub₁ : ∀ x ∈ ℓ₁, MvPolynomial.eval x f = 0)
    (hsub₂ : ∀ x ∈ ℓ₂, MvPolynomial.eval x f = 0) :
    IsDoublyRuledQuadric f :=
  ⟨hirr, hdeg, x₀, hx₀, hreg, ℓ₁, ℓ₂, h₁, h₂, hne, hx₁, hx₂, hsub₁, hsub₂⟩

private lemma fin3_ext {x y : Fin 3 → ℝ}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Directional derivative identity along `t ↦ x₀ + t • v` for multivariate polynomials in `ℝ³`. -/
private lemma directional_deriv_eval (f : MvPolynomial (Fin 3) ℝ) (x₀ v : Fin 3 → ℝ) :
    let P : Polynomial ℝ :=
      MvPolynomial.aeval (fun i : Fin 3 ↦ Polynomial.C (x₀ i) + Polynomial.C (v i) * Polynomial.X) f
    P.eval 0 = MvPolynomial.eval x₀ f ∧
    P.derivative.eval 0 =
      ∑ m : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv m f) * v m := by
  induction f using MvPolynomial.induction_on with
  | C a =>
      simp
  | add p q hp hq =>
      rcases hp with ⟨hp0, hp1⟩
      rcases hq with ⟨hq0, hq1⟩
      refine ⟨?_, ?_⟩
      · simp [map_add, hp0, hq0]
      · simp [map_add, hp1, hq1, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
      rcases hp with ⟨hp0, hp1⟩
      refine ⟨?_, ?_⟩
      · simp [map_mul, hp0]
      · simp only [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.derivative_add, Polynomial.derivative_C,
          Polynomial.derivative_X, mul_one, zero_add, Polynomial.eval_C, Polynomial.eval_X,
          mul_zero, add_zero, hp0, hp1, pderiv_mul, pderiv_X, eval_add, eval_X,
          Pi.single_apply, zero_mul, Finset.sum_add_distrib, add_mul]
        have hsum :
            ∑ m : Fin 3, MvPolynomial.eval x₀ p *
              MvPolynomial.eval x₀ (if i = m then (1 : MvPolynomial (Fin 3) ℝ) else 0) * v m =
            MvPolynomial.eval x₀ p * v i := by
          simp
        rw [hsum]
        have hsum2 :
            ∑ m : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv m p) * x₀ i * v m =
            (∑ m : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv m p) * v m) * x₀ i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsum2]

/-- Evaluating the line pullback of `f` along `t ↦ x₀ + t • v` equals `f (x₀ + t • v)`. -/
private lemma eval_lineAeval (f : MvPolynomial (Fin 3) ℝ) (x₀ v : Fin 3 → ℝ) (t : ℝ) :
    (MvPolynomial.aeval
      (fun i : Fin 3 ↦ Polynomial.C (x₀ i) + Polynomial.C (v i) * Polynomial.X) f).eval t =
    MvPolynomial.eval (x₀ + t • v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [map_add, Polynomial.eval_add] at hp hq ⊢
      rw [hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hp ⊢
      rw [hp]; ring

/-- If `f` vanishes along the line `{x₀ + t • v}`, then `∇f(x₀) · v = 0`. -/
private lemma grad_dot_eq_zero_of_line_in_zeroSet {f : MvPolynomial (Fin 3) ℝ}
    {x₀ v : Fin 3 → ℝ} (hvan : ∀ t : ℝ, MvPolynomial.eval (x₀ + t • v) f = 0) :
    ∑ m : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv m f) * v m = 0 := by
  let P : Polynomial ℝ :=
    MvPolynomial.aeval (fun i : Fin 3 ↦ Polynomial.C (x₀ i) + Polynomial.C (v i) * Polynomial.X) f
  have hP0 : P = 0 := by
    by_contra hne
    have hfin : (Set.univ : Set ℝ).Finite := by
      refine Set.Finite.subset P.roots.toFinset.finite_toSet ?_
      intro t _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      rw [eval_lineAeval f x₀ v t, hvan t]
    exact Set.infinite_univ hfin
  have hd := (directional_deriv_eval f x₀ v).2
  rw [show (MvPolynomial.aeval
      (fun i : Fin 3 ↦ Polynomial.C (x₀ i) + Polynomial.C (v i) * Polynomial.X) f) = P from rfl,
    hP0, Polynomial.derivative_zero, Polynomial.eval_zero] at hd
  exact hd.symm

/-- Explicit 10-term expansion of any polynomial `g ∈ ℝ[X₀, X₁, X₂]` of total degree `≤ 2`. -/
private lemma mvPoly_deg_le_two_eq {g : MvPolynomial (Fin 3) ℝ} (hdeg : g.totalDegree ≤ 2) :
    g = C (g.coeff 0)
      + C (g.coeff (Finsupp.single 0 1)) * X 0
      + C (g.coeff (Finsupp.single 1 1)) * X 1
      + C (g.coeff (Finsupp.single 2 1)) * X 2
      + C (g.coeff (Finsupp.single 0 2)) * X 0 ^ 2
      + C (g.coeff (Finsupp.single 1 2)) * X 1 ^ 2
      + C (g.coeff (Finsupp.single 2 2)) * X 2 ^ 2
      + C (g.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * (X 0 * X 1)
      + C (g.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)) * (X 0 * X 2)
      + C (g.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)) * (X 1 * X 2) := by
  have hmon : ∀ (c : ℝ) (s : Fin 3 →₀ ℕ), C c * monomial s 1 = monomial s c := fun c s ↦ by
    rw [C_mul_monomial, mul_one]
  have hx0 : (X 0 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hx1 : (X 1 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 1 1) 1 := rfl
  have hx2 : (X 2 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 2 1) 1 := rfl
  have hx02 : (X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 = monomial (Finsupp.single 0 2) 1 := by
    rw [sq, hx0, monomial_mul_monomial, ← Finsupp.single_add]; norm_num
  have hx12 : (X 1 : MvPolynomial (Fin 3) ℝ) ^ 2 = monomial (Finsupp.single 1 2) 1 := by
    rw [sq, hx1, monomial_mul_monomial, ← Finsupp.single_add]; norm_num
  have hx22 : (X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 = monomial (Finsupp.single 2 2) 1 := by
    rw [sq, hx2, monomial_mul_monomial, ← Finsupp.single_add]; norm_num
  have hx01 : (X 0 * X 1 : MvPolynomial (Fin 3) ℝ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [hx0, hx1, monomial_mul_monomial, mul_one]
  have hx02' : (X 0 * X 2 : MvPolynomial (Fin 3) ℝ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
    rw [hx0, hx2, monomial_mul_monomial, mul_one]
  have hx12' : (X 1 * X 2 : MvPolynomial (Fin 3) ℝ) =
      monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    rw [hx1, hx2, monomial_mul_monomial, mul_one]
  rw [hx02, hx12, hx22, hx01, hx02', hx12', hx0, hx1, hx2]
  simp only [hmon]
  apply MvPolynomial.ext
  intro s
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_monomial]
  have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 + s 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  by_cases hs : s 0 + s 1 + s 2 ≤ 2
  · have h0le : s 0 ≤ 2 := by omega
    have h1le : s 1 ≤ 2 := by omega
    have h2le : s 2 ≤ 2 := by omega
    have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2) := by
      ext i
      fin_cases i <;> simp
    interval_cases h0 : s 0 <;> interval_cases h1 : s 1 <;> interval_cases h2 : s 2
    all_goals try omega
    all_goals
      rw [hs_eq]
      simp [Finsupp.ext_iff, Fin.forall_fin_succ]
  · have hnot : s ∉ g.support := by
      intro hmem
      have hle := MvPolynomial.le_totalDegree hmem
      rw [hsum] at hle
      omega
    have hgs : g.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hnot
    have hne : ∀ t : Fin 3 →₀ ℕ, t 0 + t 1 + t 2 ≤ 2 → t ≠ s := fun t ht heq ↦ by
      subst heq; exact hs ht
    rw [hgs,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne 0 (by simp))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp)))]
    ring

/-! ### Normal-Form Quadric `u v = w (α w + β)` (`β ≠ 0`) -/

section NormalForm

private def nfQuadric (α β : ℝ) : Set (Fin 3 → ℝ) :=
  {x | x 0 * x 1 = x 2 * (α * x 2 + β)}

private def nfLine1 (α β s : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ w : ℝ, x = ![s * w, (α * w + β) / s, w]}

private def nfLine2 (α β r : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ w : ℝ, x = ![(α * w + β) / r, r * w, w]}

private def nfHorizX (z : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ t : ℝ, x = ![t, 0, z]}

private def nfHorizY (z : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ t : ℝ, x = ![0, t, z]}

private lemma nfLine1_isAffineLine (α β s : ℝ) : IsAffineLine (nfLine1 α β s) := by
  refine ⟨![0, β / s, 0], ![s, α / s, 1], ?_, ?_⟩
  · intro hv; have := congrFun hv 2; simp at this
  · ext x
    simp only [nfLine1, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨w, rfl⟩ <;> refine ⟨w, fin3_ext ?_ ?_ ?_⟩
    · simp; ring
    · simp; ring
    · simp
    · simp; ring
    · simp; ring
    · simp

private lemma nfLine2_isAffineLine (α β r : ℝ) : IsAffineLine (nfLine2 α β r) := by
  refine ⟨![β / r, 0, 0], ![α / r, r, 1], ?_, ?_⟩
  · intro hv; have := congrFun hv 2; simp at this
  · ext x
    simp only [nfLine2, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨w, rfl⟩ <;> refine ⟨w, fin3_ext ?_ ?_ ?_⟩
    · simp; ring
    · simp; ring
    · simp
    · simp; ring
    · simp; ring
    · simp

private lemma nfHorizX_isAffineLine (z : ℝ) : IsAffineLine (nfHorizX z) := by
  refine ⟨![0, 0, z], ![1, 0, 0], ?_, ?_⟩
  · intro hv; have := congrFun hv 0; simp at this
  · ext x
    simp only [nfHorizX, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨t, rfl⟩ <;> refine ⟨t, fin3_ext ?_ ?_ ?_⟩ <;> simp

private lemma nfHorizY_isAffineLine (z : ℝ) : IsAffineLine (nfHorizY z) := by
  refine ⟨![0, 0, z], ![0, 1, 0], ?_, ?_⟩
  · intro hv; have := congrFun hv 1; simp at this
  · ext x
    simp only [nfHorizY, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨t, rfl⟩ <;> refine ⟨t, fin3_ext ?_ ?_ ?_⟩ <;> simp

private lemma nfLine1_sub (α β : ℝ) {s : ℝ} (hs : s ≠ 0) :
    nfLine1 α β s ⊆ nfQuadric α β := by
  rintro x ⟨w, rfl⟩
  simp only [nfQuadric, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hs]

private lemma nfLine2_sub (α β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    nfLine2 α β r ⊆ nfQuadric α β := by
  rintro x ⟨w, rfl⟩
  simp only [nfQuadric, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hr]

private lemma nfHorizX_zero_sub (α β : ℝ) : nfHorizX 0 ⊆ nfQuadric α β := by
  rintro x ⟨t, rfl⟩
  simp [nfQuadric]

private lemma nfHorizY_zero_sub (α β : ℝ) : nfHorizY 0 ⊆ nfQuadric α β := by
  rintro x ⟨t, rfl⟩
  simp [nfQuadric]

private lemma nfHorizX_root_sub {α β : ℝ} (hα : α ≠ 0) :
    nfHorizX (-β / α) ⊆ nfQuadric α β := by
  rintro x ⟨t, rfl⟩
  simp only [nfQuadric, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero]
  field_simp [hα]
  ring

private lemma nfHorizY_root_sub {α β : ℝ} (hα : α ≠ 0) :
    nfHorizY (-β / α) ⊆ nfQuadric α β := by
  rintro x ⟨t, rfl⟩
  simp only [nfQuadric, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul]
  field_simp [hα]
  ring

private lemma nfLine1_injective (α β : ℝ) :
    Set.InjOn (nfLine1 α β) {s : ℝ | s ≠ 0} := by
  intro s₁ _ s₂ _ heq
  have hmem : ![s₁ * 1, (α * 1 + β) / s₁, 1] ∈ nfLine1 α β s₂ := by
    rw [← heq]; exact ⟨1, rfl⟩
  rcases hmem with ⟨w, hw⟩
  have hw2 : (1 : ℝ) = w := by simpa using congrFun hw 2
  have hw0 : s₁ * 1 = s₂ * w := by simpa using congrFun hw 0
  rw [← hw2] at hw0
  linarith

private lemma nfLine2_injective (α β : ℝ) :
    Set.InjOn (nfLine2 α β) {r : ℝ | r ≠ 0} := by
  intro r₁ _ r₂ _ heq
  have hmem : ![(α * 1 + β) / r₁, r₁ * 1, 1] ∈ nfLine2 α β r₂ := by
    rw [← heq]; exact ⟨1, rfl⟩
  rcases hmem with ⟨w, hw⟩
  have hw2 : (1 : ℝ) = w := by simpa using congrFun hw 2
  have hw1 : r₁ * 1 = r₂ * w := by simpa using congrFun hw 1
  rw [← hw2] at hw1
  linarith

/-- Complete classification of affine lines on the normal-form quadric `u v = w (α w + β)`
(`β ≠ 0`) into two infinite transversal ruling families. -/
private lemma nfQuadric_rulings {α β : ℝ} (hβ : β ≠ 0) :
    ∃ R₁ R₂ : Set (Set (Fin 3 → ℝ)),
      R₁.Infinite ∧ R₂.Infinite ∧
      (∀ ℓ ∈ R₁, IsAffineLine ℓ ∧ ℓ ⊆ nfQuadric α β) ∧
      (∀ ℓ ∈ R₂, IsAffineLine ℓ ∧ ℓ ⊆ nfQuadric α β) ∧
      (∀ ℓ, IsAffineLine ℓ → ℓ ⊆ nfQuadric α β → ℓ ∈ R₁ ∨ ℓ ∈ R₂) ∧
      (∀ ℓ ∈ R₁, Set.Finite {M ∈ R₂ | Disjoint ℓ M}) ∧
      (∀ ℓ ∈ R₂, Set.Finite {M ∈ R₁ | Disjoint ℓ M}) := by
  let R₁ : Set (Set (Fin 3 → ℝ)) :=
    (nfLine1 α β '' {s : ℝ | s ≠ 0}) ∪ {nfHorizX 0} ∪
      {ℓ | α ≠ 0 ∧ ℓ = nfHorizY (-β / α)}
  let R₂ : Set (Set (Fin 3 → ℝ)) :=
    (nfLine2 α β '' {r : ℝ | r ≠ 0}) ∪ {nfHorizY 0} ∪
      {ℓ | α ≠ 0 ∧ ℓ = nfHorizX (-β / α)}
  have hnz_inf : ({s : ℝ | s ≠ 0} : Set ℝ).Infinite := by
    rw [show ({s : ℝ | s ≠ 0} : Set ℝ) = Set.univ \ {0} by ext; simp]
    exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
  have hR₁_inf : R₁.Infinite :=
    ((hnz_inf.image (nfLine1_injective α β)).mono Set.subset_union_left).mono Set.subset_union_left
  have hR₂_inf : R₂.Infinite :=
    ((hnz_inf.image (nfLine2_injective α β)).mono Set.subset_union_left).mono Set.subset_union_left
  refine ⟨R₁, R₂, hR₁_inf, hR₂_inf, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ℓ ((⟨s, hs, rfl⟩ | rfl) | ⟨hα, rfl⟩)
    · exact ⟨nfLine1_isAffineLine α β s, nfLine1_sub α β hs⟩
    · exact ⟨nfHorizX_isAffineLine 0, nfHorizX_zero_sub α β⟩
    · exact ⟨nfHorizY_isAffineLine (-β / α), nfHorizY_root_sub hα⟩
  · rintro ℓ ((⟨r, hr, rfl⟩ | rfl) | ⟨hα, rfl⟩)
    · exact ⟨nfLine2_isAffineLine α β r, nfLine2_sub α β hr⟩
    · exact ⟨nfHorizY_isAffineLine 0, nfHorizY_zero_sub α β⟩
    · exact ⟨nfHorizX_isAffineLine (-β / α), nfHorizX_root_sub hα⟩
  · intro ℓ ⟨p, d, hd, hℓeq⟩ hsub
    subst hℓeq
    have hev : ∀ t : ℝ, (p 0 + t * d 0) * (p 1 + t * d 1) =
        (p 2 + t * d 2) * (α * (p 2 + t * d 2) + β) := by
      intro t
      have hm := hsub ⟨t, rfl⟩
      simpa [nfQuadric] using hm
    have h0 := hev 0
    have h1 := hev 1
    have hm1 := hev (-1)
    have hc0 : p 0 * p 1 = p 2 * (α * p 2 + β) := by linear_combination h0
    have hc1 : p 0 * d 1 + p 1 * d 0 = (2 * α * p 2 + β) * d 2 := by
      linear_combination (h1 - hm1) / 2
    have hc2 : d 0 * d 1 = α * d 2 ^ 2 := by
      linear_combination (h1 + hm1 - 2 * h0) / 2
    by_cases hd2 : d 2 = 0
    · rw [hd2] at hc1 hc2
      have hd01 : d 0 * d 1 = 0 := by linarith
      rcases mul_eq_zero.mp hd01 with hd0 | hd1
      · have hd1ne : d 1 ≠ 0 := fun h ↦ hd (fin3_ext hd0 h hd2)
        have hp0 : p 0 = 0 := (mul_eq_zero.mp (by rw [hd0] at hc1; linarith)).resolve_right hd1ne
        have hp2 : p 2 * (α * p 2 + β) = 0 := by rw [hp0] at hc0; linarith
        have hline_eq : {x : Fin 3 → ℝ | ∃ t : ℝ, x = p + t • d} = nfHorizY (p 2) := by
          ext x
          simp only [nfHorizY, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨p 1 + t * d 1, fin3_ext (by simp [hp0, hd0]) (by simp) (by simp [hd2])⟩
          · rintro ⟨t, rfl⟩
            refine ⟨(t - p 1) / d 1, fin3_ext ?_ ?_ ?_⟩
            · simp [hp0, hd0]
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
                Matrix.cons_val_zero]
              field_simp [hd1ne]; ring
            · simp [hd2]
        rw [hline_eq]
        rcases mul_eq_zero.mp hp2 with hp2z | hp2r
        · rw [hp2z]; exact Or.inr (Or.inl (Or.inr rfl))
        · have hαne : α ≠ 0 := by intro h; rw [h] at hp2r; exact hβ (by linarith)
          have hp2eq : p 2 = -β / α := by field_simp [hαne]; linarith
          rw [hp2eq]; exact Or.inl (Or.inr ⟨hαne, rfl⟩)
      · have hd0ne : d 0 ≠ 0 := fun h ↦ hd (fin3_ext h hd1 hd2)
        have hp1 : p 1 = 0 := (mul_eq_zero.mp (by rw [hd1] at hc1; linarith)).resolve_right hd0ne
        have hp2 : p 2 * (α * p 2 + β) = 0 := by rw [hp1] at hc0; linarith
        have hline_eq : {x : Fin 3 → ℝ | ∃ t : ℝ, x = p + t • d} = nfHorizX (p 2) := by
          ext x
          simp only [nfHorizX, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨p 0 + t * d 0, fin3_ext (by simp) (by simp [hp1, hd1]) (by simp [hd2])⟩
          · rintro ⟨t, rfl⟩
            refine ⟨(t - p 0) / d 0, fin3_ext ?_ ?_ ?_⟩
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
              field_simp [hd0ne]; ring
            · simp [hp1, hd1]
            · simp [hd2]
        rw [hline_eq]
        rcases mul_eq_zero.mp hp2 with hp2z | hp2r
        · rw [hp2z]; exact Or.inl (Or.inl (Or.inr rfl))
        · have hαne : α ≠ 0 := by intro h; rw [h] at hp2r; exact hβ (by linarith)
          have hp2eq : p 2 = -β / α := by field_simp [hαne]; linarith
          rw [hp2eq]; exact Or.inr (Or.inr ⟨hαne, rfl⟩)
    · set a₀ := d 0 / d 2
      set b₀ := p 0 - p 2 * a₀
      set a₁ := d 1 / d 2
      set b₁ := p 1 - p 2 * a₁
      have hparam : {x : Fin 3 → ℝ | ∃ t : ℝ, x = p + t • d} =
          {x : Fin 3 → ℝ | ∃ w : ℝ, x = ![a₀ * w + b₀, a₁ * w + b₁, w]} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨p 2 + t * d 2, fin3_ext ?_ ?_ ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, a₀, b₀]
            field_simp [hd2]; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
              Matrix.cons_val_zero, a₁, b₁]
            field_simp [hd2]; ring
          · simp
        · rintro ⟨w, rfl⟩
          refine ⟨(w - p 2) / d 2, fin3_ext ?_ ?_ ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, a₀, b₀]
            field_simp [hd2]; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
              Matrix.cons_val_zero, a₁, b₁]
            field_simp [hd2]; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            field_simp [hd2]; ring
      have hw : ∀ w : ℝ, (a₀ * w + b₀) * (a₁ * w + b₁) = w * (α * w + β) := by
        intro w
        have hmem : ![a₀ * w + b₀, a₁ * w + b₁, w] ∈ nfQuadric α β :=
          hsub (by rw [hparam]; exact ⟨w, rfl⟩)
        simpa [nfQuadric] using hmem
      have hw0 := hw 0
      have hw1 := hw 1
      have hwm1 := hw (-1)
      have hb01 : b₀ * b₁ = 0 := by linear_combination hw0
      have hab : a₀ * b₁ + a₁ * b₀ = β := by linear_combination (hw1 - hwm1) / 2
      have ha01 : a₀ * a₁ = α := by linear_combination (hw1 + hwm1 - 2 * hw0) / 2
      rcases mul_eq_zero.mp hb01 with hb0 | hb1
      · have ha0ne : a₀ ≠ 0 := by intro h; rw [hb0, h] at hab; exact hβ (by linarith)
        have hb1eq : b₁ = β / a₀ := by rw [hb0] at hab; field_simp [ha0ne]; linarith
        have ha1eq : a₁ = α / a₀ := by field_simp [ha0ne]; linarith
        left; left; left
        refine ⟨a₀, ha0ne, ?_⟩
        rw [hparam]
        ext x
        simp only [nfLine1, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨w, rfl⟩ <;> refine ⟨w, fin3_ext ?_ ?_ ?_⟩
        · simp [hb0]
        · simp [hb1eq, ha1eq]; ring
        · simp
        · simp [hb0]
        · simp [hb1eq, ha1eq]; ring
        · simp
      · have ha1ne : a₁ ≠ 0 := by intro h; rw [hb1, h] at hab; exact hβ (by linarith)
        have hb0eq : b₀ = β / a₁ := by rw [hb1] at hab; field_simp [ha1ne]; linarith
        have ha0eq : a₀ = α / a₁ := by field_simp [ha1ne]; linarith
        right; left; left
        refine ⟨a₁, ha1ne, ?_⟩
        rw [hparam]
        ext x
        simp only [nfLine2, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨w, rfl⟩ <;> refine ⟨w, fin3_ext ?_ ?_ ?_⟩
        · simp [hb0eq, ha0eq]; ring
        · simp [hb1]
        · simp
        · simp [hb0eq, ha0eq]; ring
        · simp [hb1]
        · simp
  · rintro ℓ ((⟨s, hs, rfl⟩ | rfl) | ⟨hα, rfl⟩)
    · refine (Set.finite_singleton (nfLine2 α β (α / s))).subset ?_
      rintro M ⟨((⟨r, hr, rfl⟩ | rfl) | ⟨hα, rfl⟩), hdisj⟩
      · rw [Set.mem_singleton_iff]
        by_contra hne
        have hs' : s ≠ 0 := hs
        have hr' : r ≠ 0 := hr
        have hrs : r * s - α ≠ 0 := by
          intro h0
          apply hne
          congr 1
          field_simp [hs']
          linear_combination h0
        let w := β / (r * s - α)
        have hsr : s * r - α ≠ 0 := by rwa [mul_comm]
        have hmem1 : ![s * w, r * w, w] ∈ nfLine1 α β s := by
          refine ⟨w, fin3_ext rfl ?_ rfl⟩
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, w]
          field_simp [hs', hrs, hsr]
          ring
        have hmem2 : ![s * w, r * w, w] ∈ nfLine2 α β r := by
          refine ⟨w, fin3_ext ?_ rfl rfl⟩
          simp only [Matrix.cons_val_zero, w]
          field_simp [hr', hrs, hsr]
          ring
        exact Set.disjoint_left.mp hdisj hmem1 hmem2
      · exfalso
        have h1 : ![0, β / s, 0] ∈ nfLine1 α β s := ⟨0, fin3_ext (by simp) (by simp) rfl⟩
        have h2 : ![0, β / s, 0] ∈ nfHorizY 0 := ⟨β / s, rfl⟩
        exact Set.disjoint_left.mp hdisj h1 h2
      · exfalso
        have hs' : s ≠ 0 := hs
        have h1 : ![s * (-β / α), 0, -β / α] ∈ nfLine1 α β s := by
          refine ⟨-β / α, fin3_ext rfl ?_ rfl⟩
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hα, hs']
          ring
        have h2 : ![s * (-β / α), 0, -β / α] ∈ nfHorizX (-β / α) := ⟨s * (-β / α), rfl⟩
        exact Set.disjoint_left.mp hdisj h1 h2
    · refine (Set.finite_singleton (nfHorizX (-β / α))).subset ?_
      rintro M ⟨((⟨r, hr, rfl⟩ | rfl) | ⟨_, rfl⟩), hdisj⟩
      · exfalso
        have h1 : ![β / r, 0, 0] ∈ nfHorizX 0 := ⟨β / r, rfl⟩
        have h2 : ![β / r, 0, 0] ∈ nfLine2 α β r := ⟨0, fin3_ext (by simp) (by simp) rfl⟩
        exact Set.disjoint_left.mp hdisj h1 h2
      · exfalso
        exact Set.disjoint_left.mp hdisj (⟨0, rfl⟩ : ![0, 0, 0] ∈ nfHorizX 0)
          (⟨0, rfl⟩ : ![0, 0, 0] ∈ nfHorizY 0)
      · exact Set.mem_singleton _
    · refine (Set.finite_singleton (nfHorizY 0)).subset ?_
      rintro M ⟨((⟨r, hr, rfl⟩ | rfl) | ⟨_, rfl⟩), hdisj⟩
      · exfalso
        have hr' : r ≠ 0 := hr
        have h1 : ![0, r * (-β / α), -β / α] ∈ nfHorizY (-β / α) := ⟨r * (-β / α), rfl⟩
        have h2 : ![0, r * (-β / α), -β / α] ∈ nfLine2 α β r := by
          refine ⟨-β / α, fin3_ext ?_ rfl rfl⟩
          simp only [Matrix.cons_val_zero]
          field_simp [hα, hr']
          ring
        exact Set.disjoint_left.mp hdisj h1 h2
      · exact Set.mem_singleton _
      · exfalso
        exact Set.disjoint_left.mp hdisj
          (⟨0, rfl⟩ : ![0, 0, -β / α] ∈ nfHorizY (-β / α))
          (⟨0, rfl⟩ : ![0, 0, -β / α] ∈ nfHorizX (-β / α))
  · rintro ℓ ((⟨r, hr, rfl⟩ | rfl) | ⟨hα, rfl⟩)
    · refine (Set.finite_singleton (nfLine1 α β (α / r))).subset ?_
      rintro M ⟨((⟨s, hs, rfl⟩ | rfl) | ⟨hα, rfl⟩), hdisj⟩
      · rw [Set.mem_singleton_iff]
        by_contra hne
        have hr' : r ≠ 0 := hr
        have hs' : s ≠ 0 := hs
        have hrs : r * s - α ≠ 0 := by
          intro h0
          apply hne
          congr 1
          field_simp [hr']
          linear_combination h0
        let w := β / (r * s - α)
        have hsr : s * r - α ≠ 0 := by rwa [mul_comm]
        have hmem1 : ![s * w, r * w, w] ∈ nfLine2 α β r := by
          refine ⟨w, fin3_ext ?_ rfl rfl⟩
          simp only [Matrix.cons_val_zero, w]
          field_simp [hr', hrs, hsr]
          ring
        have hmem2 : ![s * w, r * w, w] ∈ nfLine1 α β s := by
          refine ⟨w, fin3_ext rfl ?_ rfl⟩
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, w]
          field_simp [hs', hrs, hsr]
          ring
        exact Set.disjoint_left.mp hdisj hmem1 hmem2
      · exfalso
        have h1 : ![β / r, 0, 0] ∈ nfLine2 α β r := ⟨0, fin3_ext (by simp) (by simp) rfl⟩
        have h2 : ![β / r, 0, 0] ∈ nfHorizX 0 := ⟨β / r, rfl⟩
        exact Set.disjoint_left.mp hdisj h1 h2
      · exfalso
        have hr' : r ≠ 0 := hr
        have h1 : ![0, r * (-β / α), -β / α] ∈ nfLine2 α β r := by
          refine ⟨-β / α, fin3_ext ?_ rfl rfl⟩
          simp only [Matrix.cons_val_zero]
          field_simp [hα, hr']
          ring
        have h2 : ![0, r * (-β / α), -β / α] ∈ nfHorizY (-β / α) := ⟨r * (-β / α), rfl⟩
        exact Set.disjoint_left.mp hdisj h1 h2
    · refine (Set.finite_singleton (nfHorizY (-β / α))).subset ?_
      rintro M ⟨((⟨s, hs, rfl⟩ | rfl) | ⟨_, rfl⟩), hdisj⟩
      · exfalso
        have h1 : ![0, β / s, 0] ∈ nfHorizY 0 := ⟨β / s, rfl⟩
        have h2 : ![0, β / s, 0] ∈ nfLine1 α β s := ⟨0, fin3_ext (by simp) (by simp) rfl⟩
        exact Set.disjoint_left.mp hdisj h1 h2
      · exfalso
        exact Set.disjoint_left.mp hdisj (⟨0, rfl⟩ : ![0, 0, 0] ∈ nfHorizY 0)
          (⟨0, rfl⟩ : ![0, 0, 0] ∈ nfHorizX 0)
      · exact Set.mem_singleton _
    · refine (Set.finite_singleton (nfHorizX 0)).subset ?_
      rintro M ⟨((⟨s, hs, rfl⟩ | rfl) | ⟨_, rfl⟩), hdisj⟩
      · exfalso
        have hs' : s ≠ 0 := hs
        have h1 : ![s * (-β / α), 0, -β / α] ∈ nfHorizX (-β / α) := ⟨s * (-β / α), rfl⟩
        have h2 : ![s * (-β / α), 0, -β / α] ∈ nfLine1 α β s := by
          refine ⟨-β / α, fin3_ext rfl ?_ rfl⟩
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hα, hs']
          ring
        exact Set.disjoint_left.mp hdisj h1 h2
      · exact Set.mem_singleton _
      · exfalso
        exact Set.disjoint_left.mp hdisj
          (⟨0, rfl⟩ : ![0, 0, -β / α] ∈ nfHorizX (-β / α))
          (⟨0, rfl⟩ : ![0, 0, -β / α] ∈ nfHorizY (-β / α))

end NormalForm

/-- **Ruling Classification for Doubly-Ruled Quadrics**: every doubly-ruled quadric `f` admits two
infinite families `R₁, R₂` of affine lines contained in `Z(f)` whose union covers all affine lines
in `Z(f)`, and such that every line in either family is disjoint from only finitely many lines of
the opposite family. -/
theorem doublyRuledQuadric_rulings {f : MvPolynomial (Fin 3) ℝ} (hf : IsDoublyRuledQuadric f) :
    ∃ R₁ R₂ : Set (Set (Fin 3 → ℝ)),
      R₁.Infinite ∧ R₂.Infinite ∧
      (∀ ℓ ∈ R₁, IsAffineLine ℓ ∧ ∀ x ∈ ℓ, MvPolynomial.eval x f = 0) ∧
      (∀ ℓ ∈ R₂, IsAffineLine ℓ ∧ ∀ x ∈ ℓ, MvPolynomial.eval x f = 0) ∧
      (∀ ℓ, IsAffineLine ℓ → (∀ x ∈ ℓ, MvPolynomial.eval x f = 0) → ℓ ∈ R₁ ∨ ℓ ∈ R₂) ∧
      (∀ ℓ ∈ R₁, Set.Finite {M ∈ R₂ | Disjoint ℓ M}) ∧
      (∀ ℓ ∈ R₂, Set.Finite {M ∈ R₁ | Disjoint ℓ M}) := by
  rcases hf with ⟨hirr, hdeg, x₀, hx₀, ⟨m₀, hm₀⟩, ℓ₁, ℓ₂, hℓ₁, hℓ₂, hne12, hx₁, hx₂, hsub₁, hsub₂⟩
  obtain ⟨p₁, v₁, hv₁, rfl⟩ := hℓ₁
  obtain ⟨p₂, v₂, hv₂, rfl⟩ := hℓ₂
  rcases hx₁ with ⟨t₁, rfl⟩
  rcases hx₂ with ⟨t₂, ht₂⟩
  have hv1_van : ∀ t : ℝ, MvPolynomial.eval ((p₁ + t₁ • v₁) + t • v₁) f = 0 := by
    intro t
    refine hsub₁ _ ⟨t₁ + t, ?_⟩
    ext i; simp; ring
  have hv2_van : ∀ t : ℝ, MvPolynomial.eval ((p₁ + t₁ • v₁) + t • v₂) f = 0 := by
    intro t
    refine hsub₂ _ ⟨t₂ + t, ?_⟩
    rw [ht₂]
    ext i; simp; ring
  set q₀ : Fin 3 → ℝ := p₁ + t₁ • v₁
  let n : Fin 3 → ℝ := fun m ↦ MvPolynomial.eval q₀ (MvPolynomial.pderiv m f)
  have hn_sq : 0 < ∑ m : Fin 3, (n m) ^ 2 := by
    have hpos : 0 < (n m₀) ^ 2 := sq_pos_of_ne_zero hm₀
    have hle : (n m₀) ^ 2 ≤ ∑ m : Fin 3, (n m) ^ 2 :=
      Finset.single_le_sum (fun m _ ↦ sq_nonneg (n m)) (Finset.mem_univ m₀)
    linarith
  have hdot1 : ∑ m : Fin 3, n m * v₁ m = 0 := grad_dot_eq_zero_of_line_in_zeroSet hv1_van
  have hdot2 : ∑ m : Fin 3, n m * v₂ m = 0 := grad_dot_eq_zero_of_line_in_zeroSet hv2_van
  have hv12_indep : ∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero] at hab
      rcases smul_eq_zero.mp hab with ha | hv1z
      · exact ⟨ha, rfl⟩
      · exact absurd hv1z hv₁
    · exfalso
      have hv2_eq : v₂ = (-a / b) • v₁ := by
        ext i
        have hi := congrFun hab i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        field_simp [hb]; linarith
      have ha_ne : a ≠ 0 := by
        intro ha; rw [ha, neg_zero, zero_div, zero_smul] at hv2_eq; exact hv₂ hv2_eq
      apply hne12
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨t₂ + (t - t₁) / (-a / b), ?_⟩
        have hq : p₁ + t • v₁ = q₀ + (t - t₁) • v₁ := by ext i; simp [q₀]; ring
        rw [hq, ht₂, hv2_eq]
        have hab_ne : -a / b ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha_ne) hb
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hab_ne]
        ring
      · rintro ⟨t, rfl⟩
        refine ⟨t₁ + (t - t₂) * (-a / b), ?_⟩
        have hx : p₂ + t • v₂ = q₀ + (t - t₂) • v₂ := by
          rw [show q₀ = p₂ + t₂ • v₂ from ht₂]
          ext i; simp; ring
        rw [hx, hv2_eq, smul_smul]
        ext i; simp [q₀]; ring
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ![v₁, v₂, n] j i
  have hM_mulVec : ∀ u : Fin 3 → ℝ, M.mulVec u = u 0 • v₁ + u 1 • v₂ + u 2 • n := by
    intro u
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hM_det : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨u, hu_ne, hu0⟩ := Iff.mpr Matrix.exists_mulVec_eq_zero_iff hdet0
    rw [hM_mulVec] at hu0
    have hdot_u : ∑ m : Fin 3, n m * (u 0 • v₁ + u 1 • v₂ + u 2 • n) m = 0 := by
      rw [hu0]; simp
    have hu2_eq : u 2 * ∑ m : Fin 3, (n m) ^ 2 = 0 := by
      have hexp : ∑ m : Fin 3, n m * (u 0 • v₁ + u 1 • v₂ + u 2 • n) m =
          u 0 * (∑ m : Fin 3, n m * v₁ m) + u 1 * (∑ m : Fin 3, n m * v₂ m) +
          u 2 * (∑ m : Fin 3, (n m) ^ 2) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hexp, hdot1, hdot2] at hdot_u
      linarith
    have hu2 : u 2 = 0 := (mul_eq_zero.mp hu2_eq).resolve_right hn_sq.ne'
    rw [hu2, zero_smul, add_zero] at hu0
    have ⟨hu0', hu1'⟩ := hv12_indep (u 0) (u 1) hu0
    exact hu_ne (fin3_ext hu0' hu1' hu2)
  let A : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M hM_det
  set g := affineCompAlgEquiv A q₀ f
  have hg_irr : Irreducible g :=
    (MulEquiv.irreducible_iff (affineCompAlgEquiv A q₀).toMulEquiv).mpr hirr
  have hg_deg : g.totalDegree = 2 := by
    simp [g, hdeg]
  have hg_eval : ∀ u v w : ℝ,
      MvPolynomial.eval ![u, v, w] g = MvPolynomial.eval (q₀ + u • v₁ + v • v₂ + w • n) f := by
    intro u v w
    rw [show g = affineCompAlgEquiv A q₀ f from rfl, eval_affineCompAlgEquiv]
    apply congr_arg (fun x ↦ MvPolynomial.eval x f)
    change M.mulVec ![u, v, w] + q₀ = _
    rw [hM_mulVec]
    ext i; simp; ring
  have hg_exp := mvPoly_deg_le_two_eq (le_of_eq hg_deg)
  set c0 := g.coeff 0
  set a0 := g.coeff (Finsupp.single 0 1)
  set a1 := g.coeff (Finsupp.single 1 1)
  set a2 := g.coeff (Finsupp.single 2 1)
  set q00 := g.coeff (Finsupp.single 0 2)
  set q11 := g.coeff (Finsupp.single 1 2)
  set q22 := g.coeff (Finsupp.single 2 2)
  set q01 := g.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set q02 := g.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)
  set q12 := g.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)
  have hg_val : ∀ u v w : ℝ, MvPolynomial.eval ![u, v, w] g =
      c0 + a0 * u + a1 * v + a2 * w + q00 * u ^ 2 + q11 * v ^ 2 + q22 * w ^ 2 +
      q01 * (u * v) + q02 * (u * w) + q12 * (v * w) := by
    intro u v w
    conv_lhs => rw [hg_exp]
    simp [c0, a0, a1, a2, q00, q11, q22, q01, q02, q12]
  have hvan_u : ∀ u : ℝ, MvPolynomial.eval ![u, 0, 0] g = 0 := by
    intro u; rw [hg_eval]; simpa using hv1_van u
  have hvan_v : ∀ v : ℝ, MvPolynomial.eval ![0, v, 0] g = 0 := by
    intro v; rw [hg_eval]; simpa using hv2_van v
  have hc0 : c0 = 0 := by have := hvan_u 0; rw [hg_val] at this; linarith
  have ha0 : a0 = 0 := by
    have h1 := hvan_u 1; have hm1 := hvan_u (-1)
    rw [hg_val] at h1 hm1; linarith
  have hq00 : q00 = 0 := by
    have h1 := hvan_u 1; rw [hg_val] at h1; linarith
  have ha1 : a1 = 0 := by
    have h1 := hvan_v 1; have hm1 := hvan_v (-1)
    rw [hg_val] at h1 hm1; linarith
  have hq11 : q11 = 0 := by
    have h1 := hvan_v 1; rw [hg_val] at h1; linarith
  have ha2_ne : a2 ≠ 0 := by
    have hd := (directional_deriv_eval f q₀ n).2
    let P : Polynomial ℝ :=
      MvPolynomial.aeval (fun i : Fin 3 ↦ Polynomial.C (q₀ i) + Polynomial.C (n i) * Polynomial.X) f
    have hPeq : P = Polynomial.C a2 * Polynomial.X + Polynomial.C q22 * Polynomial.X ^ 2 := by
      have hPeval : ∀ w : ℝ, P.eval w =
          (Polynomial.C a2 * Polynomial.X + Polynomial.C q22 * Polynomial.X ^ 2).eval w := by
        intro w
        rw [eval_lineAeval f q₀ n w]
        have hgw := hg_eval 0 0 w
        simp only [zero_smul, add_zero] at hgw
        rw [← hgw, hg_val, hc0, ha0, ha1, hq00, hq11]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow]
        ring
      by_contra hne
      have hsub_ne :
          P - (Polynomial.C a2 * Polynomial.X + Polynomial.C q22 * Polynomial.X ^ 2) ≠ 0 :=
        sub_ne_zero.mpr hne
      have hfin : (Set.univ : Set ℝ).Finite := by
        refine Set.Finite.subset (P - (Polynomial.C a2 * Polynomial.X +
          Polynomial.C q22 * Polynomial.X ^ 2)).roots.toFinset.finite_toSet ?_
        intro w _
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
          Polynomial.eval_sub, hPeval w, sub_self]
      exact Set.infinite_univ hfin
    have hderiv0 : P.derivative.eval 0 = a2 := by
      rw [hPeq]
      simp [Polynomial.derivative_add, Polynomial.derivative_mul]
    have ha2_eq : a2 = ∑ m : Fin 3, (n m) ^ 2 := by
      rw [← hderiv0]
      rw [show MvPolynomial.aeval
          (fun i : Fin 3 ↦ Polynomial.C (q₀ i) + Polynomial.C (n i) * Polynomial.X) f = P from rfl]
        at hd
      rw [hd]
      refine Finset.sum_congr rfl fun m _ ↦ by simp [n, sq]
    rw [ha2_eq]
    exact hn_sq.ne'
  have hq01_ne : q01 ≠ 0 := by
    intro hq01z
    have hg_fac : g = X 2 * (C a2 + C q22 * X 2 + C q02 * X 0 + C q12 * X 1) := by
      rw [hg_exp]
      simp only [c0, a0, a1, a2, q00, q11, q22, q01, q02, q12] at hc0 ha0 ha1 hq00 hq11 hq01z ⊢
      rw [hc0, ha0, ha1, hq00, hq11, hq01z]
      simp only [map_zero, zero_mul, add_zero, zero_add]
      ring
    rcases hg_irr.isUnit_or_isUnit hg_fac with hX2 | hlin
    · obtain ⟨u, hu⟩ := hX2.exists_right_inv
      have h0 := congr_arg (MvPolynomial.eval (0 : Fin 3 → ℝ)) hu
      simp at h0
    · obtain ⟨u, hu⟩ := hlin.exists_right_inv
      have hne_eval : ∀ x : Fin 3 → ℝ,
          MvPolynomial.eval x (C a2 + C q22 * X 2 + C q02 * X 0 + C q12 * X 1) ≠ 0 := by
        intro x hx
        have h0 := congr_arg (MvPolynomial.eval x) hu
        simp [hx] at h0
      have hq22 : q22 = 0 := by
        by_contra hne
        apply hne_eval ![0, 0, -a2 / q22]
        simp [mul_div_cancel₀ _ hne]
      have hq02 : q02 = 0 := by
        by_contra hne
        apply hne_eval ![-a2 / q02, 0, 0]
        simp [mul_div_cancel₀ _ hne]
      have hq12 : q12 = 0 := by
        by_contra hne
        apply hne_eval ![0, -a2 / q12, 0]
        simp [mul_div_cancel₀ _ hne]
      have hdeg_le : g.totalDegree ≤ 1 := by
        rw [hg_fac, hq22, hq02, hq12]
        simp only [map_zero, zero_mul, add_zero]
        calc (X (2 : Fin 3) * C a2).totalDegree
            ≤ (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).totalDegree +
                (C a2 : MvPolynomial (Fin 3) ℝ).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ = 1 + 0 := by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
          _ = 1 := rfl
      omega
  -- Change coordinates to put `g` in normal form `u' v' = w' (α w' + β)`.
  let α : ℝ := q02 * q12 / q01 - q22
  let β : ℝ := -a2
  have hβ_ne : β ≠ 0 := neg_ne_zero.mpr ha2_ne
  let Bmat : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1 / q01, 0, -q12 / q01;
       0, 1, -q02 / q01;
       0, 0, 1]
  have hB_det : Bmat.det ≠ 0 := by
    have hdet : Bmat.det = 1 / q01 := by
      simp [Bmat, Matrix.det_fin_three]
    rw [hdet]
    exact one_div_ne_zero hq01_ne
  let B : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Bmat hB_det
  let Cmat : Matrix.GeneralLinearGroup (Fin 3) ℝ := A * B
  have hC_eval : ∀ y : Fin 3 → ℝ,
      MvPolynomial.eval (Cmat.1.mulVec y + q₀) f = 0 ↔ y ∈ nfQuadric α β := by
    intro y
    have hvec : Cmat.1.mulVec y + q₀ =
        q₀ + ((y 0 - q12 * y 2) / q01) • v₁ + (y 1 - q02 / q01 * y 2) • v₂ + y 2 • n := by
      change (M * Bmat).mulVec y + q₀ = _
      rw [← Matrix.mulVec_mulVec, hM_mulVec]
      have hBy0 : (Bmat.mulVec y) 0 = (y 0 - q12 * y 2) / q01 := by
        simp [Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      have hBy1 : (Bmat.mulVec y) 1 = y 1 - q02 / q01 * y 2 := by
        simp [Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      have hBy2 : (Bmat.mulVec y) 2 = y 2 := by
        simp [Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hBy0, hBy1, hBy2]
      ext i; simp; ring
    rw [hvec, ← hg_eval, hg_val, hc0, ha0, ha1, hq00, hq11]
    simp only [nfQuadric, Set.mem_ofPred_eq, α, β]
    have halg : 0 + 0 * ((y 0 - q12 * y 2) / q01) + 0 * (y 1 - q02 / q01 * y 2) + a2 * y 2 +
        0 * ((y 0 - q12 * y 2) / q01) ^ 2 + 0 * (y 1 - q02 / q01 * y 2) ^ 2 + q22 * y 2 ^ 2 +
        q01 * ((y 0 - q12 * y 2) / q01 * (y 1 - q02 / q01 * y 2)) +
        q02 * ((y 0 - q12 * y 2) / q01 * y 2) + q12 * ((y 1 - q02 / q01 * y 2) * y 2) =
        y 0 * y 1 - y 2 * ((q02 * q12 / q01 - q22) * y 2 + -a2) := by
      field_simp [hq01_ne]
      ring
    rw [halg, sub_eq_zero]
  obtain ⟨R₁', R₂', hR₁'_inf, hR₂'_inf, hR₁'_sub, hR₂'_sub, hcov', hmeet₁', hmeet₂'⟩ :=
    nfQuadric_rulings (α := α) hβ_ne
  let φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ Cmat.1.mulVec y + q₀
  let ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ Cmat⁻¹.1.mulVec (x - q₀)
  have hmul1 : Cmat.1 * Cmat⁻¹.1 = 1 := congr_arg Units.val (mul_inv_cancel Cmat)
  have hmul2 : Cmat⁻¹.1 * Cmat.1 = 1 := congr_arg Units.val (inv_mul_cancel Cmat)
  have hφψ : ∀ x, φ (ψ x) = x := fun x ↦ by
    simp only [φ, ψ, Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec, sub_add_cancel]
  have hψφ : ∀ y, ψ (φ y) = y := fun y ↦ by
    simp only [φ, ψ, add_sub_cancel_right, Matrix.mulVec_mulVec, hmul2, Matrix.one_mulVec]
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hψφ
  have himg_inj : Function.Injective (fun S : Set (Fin 3 → ℝ) ↦ φ '' S) :=
    Set.image_injective.mpr hφ_inj
  have himg_eq_pre : ∀ S : Set (Fin 3 → ℝ), φ '' S = ψ ⁻¹' S := fun S ↦ by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, hψφ]; exact hy,
      fun hx ↦ ⟨ψ x, hx, hφψ x⟩⟩
  have hpre_eq_img : ∀ S : Set (Fin 3 → ℝ), φ ⁻¹' S = ψ '' S := fun S ↦ by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun hy ↦ ⟨φ y, hy, hψφ y⟩, fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, hφψ]; exact hx⟩
  have himg_line : ∀ {S : Set (Fin 3 → ℝ)}, IsAffineLine S → IsAffineLine (φ '' S) := by
    intro S hS
    rw [himg_eq_pre]
    have hψ_eq : ψ = fun x ↦ Cmat⁻¹.1.mulVec x + (-(Cmat⁻¹.1.mulVec q₀)) := by
      ext x i
      change Cmat⁻¹.1.mulVec (x - q₀) i = _
      rw [Matrix.mulVec_sub]
      simp [sub_eq_add_neg]
    rw [hψ_eq]
    exact isAffineLine_preimage_affine Cmat⁻¹ (-(Cmat⁻¹.1.mulVec q₀)) hS
  let R₁ : Set (Set (Fin 3 → ℝ)) := (fun S ↦ φ '' S) '' R₁'
  let R₂ : Set (Set (Fin 3 → ℝ)) := (fun S ↦ φ '' S) '' R₂'
  refine ⟨R₁, R₂, hR₁'_inf.image himg_inj.injOn, hR₂'_inf.image himg_inj.injOn,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    have ⟨hSl, hSq⟩ := hR₁'_sub S hS
    refine ⟨himg_line hSl, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hC_eval y).mpr (hSq hy)
  · rintro _ ⟨S, hS, rfl⟩
    have ⟨hSl, hSq⟩ := hR₂'_sub S hS
    refine ⟨himg_line hSl, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hC_eval y).mpr (hSq hy)
  · intro ℓ hℓ hℓvan
    have hpre_line : IsAffineLine (φ ⁻¹' ℓ) := isAffineLine_preimage_affine Cmat q₀ hℓ
    have hpre_sub : φ ⁻¹' ℓ ⊆ nfQuadric α β := fun y hy ↦ (hC_eval y).mp (hℓvan (φ y) hy)
    have hℓ_eq : φ '' (φ ⁻¹' ℓ) = ℓ := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨ψ x, by rwa [hφψ], hφψ x⟩⟩
    rcases hcov' (φ ⁻¹' ℓ) hpre_line hpre_sub with h1 | h2
    · exact Or.inl ⟨φ ⁻¹' ℓ, h1, hℓ_eq⟩
    · exact Or.inr ⟨φ ⁻¹' ℓ, h2, hℓ_eq⟩
  · rintro _ ⟨S, hS, rfl⟩
    have hfin := (hmeet₁' S hS).image (fun T : Set (Fin 3 → ℝ) ↦ φ '' T)
    refine hfin.subset ?_
    rintro _ ⟨⟨T, hT, rfl⟩, hdisj⟩
    refine ⟨T, ⟨hT, ?_⟩, rfl⟩
    rw [Set.disjoint_left] at hdisj ⊢
    intro y hyS hyT
    exact hdisj ⟨y, hyS, rfl⟩ ⟨y, hyT, rfl⟩
  · rintro _ ⟨S, hS, rfl⟩
    have hfin := (hmeet₂' S hS).image (fun T : Set (Fin 3 → ℝ) ↦ φ '' T)
    refine hfin.subset ?_
    rintro _ ⟨⟨T, hT, rfl⟩, hdisj⟩
    refine ⟨T, ⟨hT, ?_⟩, rfl⟩
    rw [Set.disjoint_left] at hdisj ⊢
    intro y hyS hyT
    exact hdisj ⟨y, hyS, rfl⟩ ⟨y, hyT, rfl⟩

end PaperLib.Configuration
