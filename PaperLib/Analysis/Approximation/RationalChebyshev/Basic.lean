module

public import PaperLib.NumericalAnalysis.Approximation.Lagrange

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Real Rational Chebyshev Families, Coprime Representations, and Achieser Defect

Foundational theory for real uniform rational Chebyshev approximation on compact intervals
`Set.Icc a b`: rational approximation families $\mathcal{R}_{n,m}([a, b])$, coprime reduced
representations, Achieser's defect $d(r)$, the tangent polynomial subspace identity
$W_r = \mathbb{R}[X]_{\le n + m - d(r)}$, rational equioscillation, and the rational de la
Vallée Poussin lower bound. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.IsRationalApproxOn`: membership predicate for real rational approximants of
  degree at most `(n, m)` with positive denominator on `Set.Icc a b`.
* `PaperLib.Polynomial.RationalApproxSet`: the family $\mathcal{R}_{n,m}([a, b])$ inside
  `C(Set.Icc a b, ℝ)`.
* `PaperLib.Polynomial.bestRationalUniformError`: best uniform rational approximation error
  $E_{n,m}(f; [a, b])$.
* `PaperLib.Polynomial.IsReducedRationalRep`: coprime reduced rational representations `(p₀, q₀)`
  with strictly positive denominator on `Set.Icc a b`.
* `PaperLib.Polynomial.rationalDefect`: Achieser's defect $d(r)$ relative to `(n, m)`.
* `PaperLib.Polynomial.IsRationalEquioscillatingOn`: rational equioscillation along
  `n + m + 2 - rationalDefect a b n m r` strictly increasing nodes in `Set.Icc a b`.

## Main results

* `PaperLib.Polynomial.isRationalApproxOn_iff_eval_ne_zero`,
  `PaperLib.Polynomial.RationalApproxSet.nonempty`,
  `PaperLib.Polynomial.mem_rationalApproxSet_zero_right_iff`,
  `PaperLib.Polynomial.bestRationalUniformError_nonneg`,
  `PaperLib.Polynomial.bestRationalUniformError_le_norm_sub`,
  `PaperLib.Polynomial.bestRationalUniformError_zero_right` (coincidence with
  `Polynomial.bestUniformError` when `m = 0`).
* `PaperLib.Polynomial.exists_isReducedRationalRep`,
  `PaperLib.Polynomial.exists_pos_eq_of_isReducedRationalRep`,
  `PaperLib.Polynomial.rationalDefect_eq_of_isReducedRationalRep`,
  `PaperLib.Polynomial.rationalDefect_le_m`, `PaperLib.Polynomial.rationalDefect_zero`,
  `PaperLib.Polynomial.rationalDefect_m_zero`.
* `PaperLib.Polynomial.mul_add_mul_mem_degreeLE_sub_rationalDefect`,
  `PaperLib.Polynomial.setOf_mul_add_mul_eq_degreeLE`,
  `PaperLib.Polynomial.mem_degreeLE_sub_rationalDefect_iff`,
  `PaperLib.Polynomial.sup_map_mulLeft_eq_degreeLE`.
* `PaperLib.Polynomial.le_bestRationalUniformError_of_alternating`,
  `PaperLib.Polynomial.le_bestRationalUniformError_of_forall_le_alternating`,
  `PaperLib.Polynomial.bestRationalUniformError_eq_norm_of_isRationalEquioscillatingOn`.

## References

* N. I. Achieser, *Theory of Approximation*, Frederick Ungar Publishing Co., New York, 1956.
* E. W. Cheney and H. L. Loeb, *On rational Chebyshev approximation*, Numerische Mathematik **4**
  (1962), 124–127, `doi:10.1007/bf01386303`.
* G. Meinardus, *Approximation of Functions: Theory and Numerical Methods*, Springer, 1967,
  `doi:10.1007/978-3-642-85643-3`.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Extended Edition, SIAM, 2019,
  `doi:10.1137/1.9781611975949`.
-/

public section

open scoped _root_.Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Rational Approximation Families and Uniform Error -/

private lemma eval_pos_of_ne_zero_of_pos_left {a b : ℝ} {g : ℝ[X]}
    (hne : ∀ x ∈ Set.Icc a b, g.eval x ≠ 0) (hga : 0 < g.eval a) :
    ∀ x ∈ Set.Icc a b, 0 < g.eval x := fun x hx ↦ by
  by_contra hle; push Not at hle
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1 g.continuous.continuousOn
    ⟨(lt_of_le_of_ne hle (hne x hx)).le, hga.le⟩
  exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hc0

private lemma eval_pos_or_neg_of_ne_zero_on_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ[X]}
    (hne : ∀ x ∈ Set.Icc a b, g.eval x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 < g.eval x) ∨ (∀ x ∈ Set.Icc a b, g.eval x < 0) := by
  rcases lt_or_gt_of_ne (hne a (Set.left_mem_Icc.mpr hab)) with hneg | hpos
  · right
    have h := eval_pos_of_ne_zero_of_pos_left (b := b) (g := -g)
      (fun x hx ↦ by simp [hne x hx]) (by simpa using hneg)
    exact fun x hx ↦ by simpa using h x hx
  · exact Or.inl (eval_pos_of_ne_zero_of_pos_left hne hpos)

/-- A continuous function `r : C(Set.Icc a b, ℝ)` belongs to the real rational family
$\mathcal{R}_{n,m}([a, b])$ if `r(x) = p(x) / q(x)` on `Set.Icc a b` for polynomials
`p ∈ Polynomial.degreeLE ℝ n` and `q ∈ Polynomial.degreeLE ℝ m` with `0 < q.eval x` everywhere
on `Set.Icc a b`. -/
def IsRationalApproxOn (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ)) : Prop :=
  ∃ p ∈ _root_.Polynomial.degreeLE ℝ n, ∃ q ∈ _root_.Polynomial.degreeLE ℝ m,
    (∀ x ∈ Set.Icc a b, 0 < q.eval x) ∧ ∀ x : Set.Icc a b, r x = p.eval x.1 / q.eval x.1

/-- Definitional unfolding of `PaperLib.Polynomial.IsRationalApproxOn`. -/
theorem isRationalApproxOn_def (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ)) :
    IsRationalApproxOn a b n m r =
      (∃ p ∈ _root_.Polynomial.degreeLE ℝ n, ∃ q ∈ _root_.Polynomial.degreeLE ℝ m,
        (∀ x ∈ Set.Icc a b, 0 < q.eval x) ∧
        ∀ x : Set.Icc a b, r x = p.eval x.1 / q.eval x.1) := by rfl

/-- Characterization of `PaperLib.Polynomial.IsRationalApproxOn`. -/
@[grind =]
theorem isRationalApproxOn_iff (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ)) :
    IsRationalApproxOn a b n m r ↔
      ∃ p ∈ _root_.Polynomial.degreeLE ℝ n, ∃ q ∈ _root_.Polynomial.degreeLE ℝ m,
        (∀ x ∈ Set.Icc a b, 0 < q.eval x) ∧
        ∀ x : Set.Icc a b, r x = p.eval x.1 / q.eval x.1 := by rfl

/-- On a nonempty compact interval `Set.Icc a b` (`a ≤ b`),
`PaperLib.Polynomial.IsRationalApproxOn` is equivalent to admitting a rational representation
with nonvanishing denominator `∀ x ∈ Set.Icc a b, q.eval x ≠ 0`. -/
theorem isRationalApproxOn_iff_eval_ne_zero {a b : ℝ} (hab : a ≤ b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} :
    IsRationalApproxOn a b n m r ↔
      ∃ p ∈ _root_.Polynomial.degreeLE ℝ n, ∃ q ∈ _root_.Polynomial.degreeLE ℝ m,
        (∀ x ∈ Set.Icc a b, q.eval x ≠ 0) ∧
        ∀ x : Set.Icc a b, r x = p.eval x.1 / q.eval x.1 := by
  refine ⟨fun ⟨p, hp, q, hq, hpos, heq⟩ ↦ ⟨p, hp, q, hq, fun x hx ↦ (hpos x hx).ne', heq⟩,
    fun ⟨p, hp, q, hq, hne, heq⟩ ↦ ?_⟩
  rcases eval_pos_or_neg_of_ne_zero_on_Icc hab hne with hpos | hneg
  · exact ⟨p, hp, q, hq, hpos, heq⟩
  · exact ⟨-p, neg_mem hp, -q, neg_mem hq, fun x hx ↦ by simpa using hneg x hx,
      fun x ↦ by simp [heq x, neg_div_neg_eq]⟩

/-- Monotonicity of `PaperLib.Polynomial.IsRationalApproxOn` in the degree bounds `n` and `m`. -/
theorem IsRationalApproxOn.mono {a b : ℝ} {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂)
    {r : C(Set.Icc a b, ℝ)} (hr : IsRationalApproxOn a b n₁ m₁ r) :
    IsRationalApproxOn a b n₂ m₂ r := by
  rcases hr with ⟨p, hp, q, hq, hpos, heq⟩
  exact ⟨p, _root_.Polynomial.degreeLE_mono (Nat.cast_le.mpr hn) hp, q,
    _root_.Polynomial.degreeLE_mono (Nat.cast_le.mpr hm) hq, hpos, heq⟩

/-- Every polynomial of degree at most `n` restricts to a member of `IsRationalApproxOn a b n m`. -/
theorem isRationalApproxOn_toContinuousMapOn {a b : ℝ} {n : ℕ} (m : ℕ) {p : ℝ[X]}
    (hp : p ∈ _root_.Polynomial.degreeLE ℝ n) :
    IsRationalApproxOn a b n m (p.toContinuousMapOn (Set.Icc a b)) :=
  ⟨p, hp, 1, _root_.Polynomial.mem_degreeLE.mpr (by simp), fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- At denominator degree `m = 0`, `PaperLib.Polynomial.IsRationalApproxOn a b n 0 r` holds if
and only if `r` is the restriction to `Set.Icc a b` of a polynomial of degree at most `n`. -/
theorem isRationalApproxOn_zero_right_iff {a b : ℝ} {n : ℕ} {r : C(Set.Icc a b, ℝ)} :
    IsRationalApproxOn a b n 0 r ↔
      ∃ p ∈ _root_.Polynomial.degreeLE ℝ n, r = p.toContinuousMapOn (Set.Icc a b) := by
  constructor
  · rintro ⟨p, hp, q, hq, _, heq⟩
    let c := q.coeff 0
    have hc : q = _root_.Polynomial.C c :=
      _root_.Polynomial.eq_C_of_degree_le_zero (_root_.Polynomial.mem_degreeLE.mp hq)
    exact ⟨c⁻¹ • p, Submodule.smul_mem _ _ hp, by ext x; simp [heq x, hc, div_eq_inv_mul]⟩
  · rintro ⟨p, hp, rfl⟩
    exact isRationalApproxOn_toContinuousMapOn 0 hp

/-- The real rational approximation family $\mathcal{R}_{n,m}([a, b])$ inside
`C(Set.Icc a b, ℝ)`. -/
def RationalApproxSet (a b : ℝ) (n m : ℕ) : Set C(Set.Icc a b, ℝ) :=
  {r | IsRationalApproxOn a b n m r}

/-- Definitional unfolding of `PaperLib.Polynomial.RationalApproxSet`. -/
theorem rationalApproxSet_def (a b : ℝ) (n m : ℕ) :
    RationalApproxSet a b n m = {r | IsRationalApproxOn a b n m r} := by rfl

/-- Membership characterization for `PaperLib.Polynomial.RationalApproxSet`. -/
@[simp, grind =]
theorem mem_rationalApproxSet_iff (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ)) :
    r ∈ RationalApproxSet a b n m ↔ IsRationalApproxOn a b n m r := by rfl

/-- The zero continuous map belongs to `PaperLib.Polynomial.RationalApproxSet a b n m`. -/
@[grind .]
theorem zero_mem_rationalApproxSet (a b : ℝ) (n m : ℕ) :
    (0 : C(Set.Icc a b, ℝ)) ∈ RationalApproxSet a b n m := by
  have hzero : (0 : ℝ[X]).toContinuousMapOn (Set.Icc a b) = 0 :=
    (_root_.Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).map_zero
  simpa [hzero] using isRationalApproxOn_toContinuousMapOn (a := a) (b := b) m
    (zero_mem (_root_.Polynomial.degreeLE ℝ n))

/-- `PaperLib.Polynomial.RationalApproxSet a b n m` is always nonempty. -/
theorem RationalApproxSet.nonempty (a b : ℝ) (n m : ℕ) : (RationalApproxSet a b n m).Nonempty :=
  ⟨0, zero_mem_rationalApproxSet a b n m⟩

/-- Inclusion monotonicity of `PaperLib.Polynomial.RationalApproxSet` in the degree bounds `n`
and `m`. -/
theorem RationalApproxSet.mono {a b : ℝ} {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    RationalApproxSet a b n₁ m₁ ⊆ RationalApproxSet a b n₂ m₂ := fun _ hr ↦ hr.mono hn hm

/-- At denominator degree `m = 0`, `PaperLib.Polynomial.RationalApproxSet a b n 0` consists
precisely of the restrictions to `Set.Icc a b` of polynomials in `Polynomial.degreeLE ℝ n`. -/
theorem mem_rationalApproxSet_zero_right_iff {a b : ℝ} {n : ℕ} {r : C(Set.Icc a b, ℝ)} :
    r ∈ RationalApproxSet a b n 0 ↔
      ∃ p ∈ _root_.Polynomial.degreeLE ℝ n, r = p.toContinuousMapOn (Set.Icc a b) :=
  isRationalApproxOn_zero_right_iff

/-- The degree-`(n, m)` best uniform rational approximation error of `f : C(Set.Icc a b, ℝ)`,
defined as `sInf ((fun r ↦ ‖f - r‖) '' RationalApproxSet a b n m)`. -/
noncomputable def bestRationalUniformError (a b : ℝ) (n m : ℕ) (f : C(Set.Icc a b, ℝ)) : ℝ :=
  sInf ((fun r ↦ ‖f - r‖) '' RationalApproxSet a b n m)

/-- Definitional unfolding of `PaperLib.Polynomial.bestRationalUniformError`. -/
theorem bestRationalUniformError_def (a b : ℝ) (n m : ℕ) (f : C(Set.Icc a b, ℝ)) :
    bestRationalUniformError a b n m f =
      sInf ((fun r ↦ ‖f - r‖) '' RationalApproxSet a b n m) := by rfl

/-- The best uniform rational approximation error is nonnegative. -/
theorem bestRationalUniformError_nonneg (a b : ℝ) (n m : ℕ) (f : C(Set.Icc a b, ℝ)) :
    0 ≤ bestRationalUniformError a b n m f :=
  le_csInf ((RationalApproxSet.nonempty a b n m).image _) fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- Every rational approximant `r ∈ RationalApproxSet a b n m` bounds
`PaperLib.Polynomial.bestRationalUniformError a b n m f` from above by `‖f - r‖`. -/
theorem bestRationalUniformError_le_norm_sub {a b : ℝ} {n m : ℕ} (f : C(Set.Icc a b, ℝ))
    {r : C(Set.Icc a b, ℝ)} (hr : r ∈ RationalApproxSet a b n m) :
    bestRationalUniformError a b n m f ≤ ‖f - r‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨r, hr, rfl⟩

/-- Testing against `r = 0` bounds `PaperLib.Polynomial.bestRationalUniformError a b n m f` by
`‖f‖`. -/
theorem bestRationalUniformError_le_norm (a b : ℝ) (n m : ℕ) (f : C(Set.Icc a b, ℝ)) :
    bestRationalUniformError a b n m f ≤ ‖f‖ := by
  simpa using bestRationalUniformError_le_norm_sub f (zero_mem_rationalApproxSet a b n m)

/-- The best uniform rational approximation error of the zero function is zero. -/
@[simp, grind =]
theorem bestRationalUniformError_zero (a b : ℝ) (n m : ℕ) :
    bestRationalUniformError a b n m 0 = 0 :=
  le_antisymm (by simpa using bestRationalUniformError_le_norm a b n m 0)
    (bestRationalUniformError_nonneg a b n m 0)

/-- Increasing either degree bound does not increase
`PaperLib.Polynomial.bestRationalUniformError`. -/
theorem bestRationalUniformError_anti (a b : ℝ) {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂)
    (hm : m₁ ≤ m₂) (f : C(Set.Icc a b, ℝ)) :
    bestRationalUniformError a b n₂ m₂ f ≤ bestRationalUniformError a b n₁ m₁ f :=
  csInf_le_csInf ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩
    ((RationalApproxSet.nonempty a b n₁ m₁).image _)
    (Set.image_mono (RationalApproxSet.mono hn hm))

/-- At denominator degree `m = 0`, `PaperLib.Polynomial.bestRationalUniformError a b n 0 f`
coincides with `Polynomial.bestUniformError a b n f`. -/
theorem bestRationalUniformError_zero_right (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    bestRationalUniformError a b n 0 f = bestUniformError a b n f := by
  rw [bestRationalUniformError_def, bestUniformError_def]
  refine congrArg sInf ?_
  ext y
  simp only [Set.mem_image, Set.mem_range, mem_rationalApproxSet_zero_right_iff]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, h⟩ ↦ ⟨⟨p, hp⟩, h⟩,
    fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨p.toContinuousMapOn (Set.Icc a b), ⟨p, hp, rfl⟩, h⟩⟩

/-- The rational approximation error is at most the polynomial approximation error of degree `n`. -/
theorem bestRationalUniformError_le_bestUniformError (a b : ℝ) (n m : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    bestRationalUniformError a b n m f ≤ bestUniformError a b n f :=
  (bestRationalUniformError_anti a b le_rfl (Nat.zero_le m) f).trans_eq
    (bestRationalUniformError_zero_right a b n f)

/-! ### Coprime Reduced Representations and Achieser Defect -/

/-- A pair `(p₀, q₀) : ℝ[X] × ℝ[X]` is a reduced rational representation of `r` in
`PaperLib.Polynomial.RationalApproxSet a b n m` if `p₀ ∈ Polynomial.degreeLE ℝ n`,
`q₀ ∈ Polynomial.degreeLE ℝ m`, `IsCoprime p₀ q₀`, `0 < q₀.eval x` on `Set.Icc a b`, and
`r x = p₀.eval x.1 / q₀.eval x.1` for all `x : Set.Icc a b`. -/
def IsReducedRationalRep (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ))
    (p₀ q₀ : ℝ[X]) : Prop :=
  p₀ ∈ _root_.Polynomial.degreeLE ℝ n ∧ q₀ ∈ _root_.Polynomial.degreeLE ℝ m ∧ IsCoprime p₀ q₀ ∧
    (∀ x ∈ Set.Icc a b, 0 < q₀.eval x) ∧
    ∀ x : Set.Icc a b, r x = p₀.eval x.1 / q₀.eval x.1

/-- Definitional unfolding of `PaperLib.Polynomial.IsReducedRationalRep`. -/
theorem isReducedRationalRep_def (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ))
    (p₀ q₀ : ℝ[X]) :
    IsReducedRationalRep a b n m r p₀ q₀ =
      (p₀ ∈ _root_.Polynomial.degreeLE ℝ n ∧ q₀ ∈ _root_.Polynomial.degreeLE ℝ m ∧ IsCoprime p₀ q₀ ∧
        (∀ x ∈ Set.Icc a b, 0 < q₀.eval x) ∧
        ∀ x : Set.Icc a b, r x = p₀.eval x.1 / q₀.eval x.1) := by rfl

/-- Characterization of `PaperLib.Polynomial.IsReducedRationalRep`. -/
@[grind =]
theorem isReducedRationalRep_iff (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ))
    (p₀ q₀ : ℝ[X]) :
    IsReducedRationalRep a b n m r p₀ q₀ ↔
      p₀ ∈ _root_.Polynomial.degreeLE ℝ n ∧ q₀ ∈ _root_.Polynomial.degreeLE ℝ m ∧ IsCoprime p₀ q₀ ∧
        (∀ x ∈ Set.Icc a b, 0 < q₀.eval x) ∧
        ∀ x : Set.Icc a b, r x = p₀.eval x.1 / q₀.eval x.1 := by rfl

/-- Any reduced representation of `r` witnesses
`r ∈ PaperLib.Polynomial.RationalApproxSet a b n m`. -/
theorem IsReducedRationalRep.mem_rationalApproxSet {a b : ℝ} {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]} (h : IsReducedRationalRep a b n m r p₀ q₀) :
    r ∈ RationalApproxSet a b n m := ⟨p₀, h.1, q₀, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- On a nonempty interval `Set.Icc a b` (`a ≤ b`), the denominator of a reduced representation is
nonzero. -/
theorem IsReducedRationalRep.denom_ne_zero {a b : ℝ} (hab : a ≤ b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]} (h : IsReducedRationalRep a b n m r p₀ q₀) :
    q₀ ≠ 0 := fun hq ↦ by
  have ha := h.2.2.2.1 a (Set.left_mem_Icc.mpr hab); simp [hq] at ha

/-- If `p₀ = 0` in a reduced representation, then `q₀` is a unit (a nonzero constant polynomial). -/
theorem IsReducedRationalRep.isUnit_denom_of_num_eq_zero {a b : ℝ} {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {q₀ : ℝ[X]} (h : IsReducedRationalRep a b n m r 0 q₀) :
    IsUnit q₀ :=
  isCoprime_zero_left.mp h.2.2.1

/-- **Existence of a coprime reduced representation**: for `a ≤ b`, every
`r ∈ RationalApproxSet a b n m` admits polynomials `p₀, q₀` satisfying
`PaperLib.Polynomial.IsReducedRationalRep a b n m r p₀ q₀`. -/
theorem exists_isReducedRationalRep {a b : ℝ} (hab : a ≤ b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} (hr : r ∈ RationalApproxSet a b n m) :
    ∃ p₀ q₀ : ℝ[X], IsReducedRationalRep a b n m r p₀ q₀ := by
  classical
  rcases hr with ⟨p, hp, q, hq, hq_pos, heq⟩
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have ha := hq_pos a (Set.left_mem_Icc.mpr hab); simp [h0] at ha
  set d := EuclideanDomain.gcd p q
  have hd_dvd_p : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hd_dvd_q : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hd_ne : d ≠ 0 := fun h0 ↦ hq_ne (zero_dvd_iff.mp (h0 ▸ hd_dvd_q))
  set p₁ := p / d
  set q₁ := q / d
  have hp_eq : d * p₁ = p := EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_p
  have hq_eq : d * q₁ = q := EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_q
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, mul_left_cancel₀ hd_ne ?_⟩
    calc d * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
        = (d * p₁) * EuclideanDomain.gcdA p q + (d * q₁) * EuclideanDomain.gcdB p q := by ring
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [hp_eq, hq_eq]
      _ = d := (EuclideanDomain.gcd_eq_gcd_ab p q).symm
      _ = d * 1 := (mul_one d).symm
  have hd_deg_nonneg : (0 : WithBot ℕ) ≤ d.degree := by
    rw [_root_.Polynomial.degree_eq_natDegree hd_ne]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
  have hp₁_mem : p₁ ∈ _root_.Polynomial.degreeLE ℝ n := by
    rw [_root_.Polynomial.mem_degreeLE]
    by_cases hp₁0 : p₁ = 0
    · simp [hp₁0]
    · have hp_deg : p₁.degree ≤ p.degree := by
        rw [← hp_eq, _root_.Polynomial.degree_mul]; exact le_add_of_nonneg_left hd_deg_nonneg
      exact hp_deg.trans (_root_.Polynomial.mem_degreeLE.mp hp)
  have hq₁_mem : q₁ ∈ _root_.Polynomial.degreeLE ℝ m := by
    rw [_root_.Polynomial.mem_degreeLE]
    have hq_deg : q₁.degree ≤ q.degree := by
      rw [← hq_eq, _root_.Polynomial.degree_mul]; exact le_add_of_nonneg_left hd_deg_nonneg
    exact hq_deg.trans (_root_.Polynomial.mem_degreeLE.mp hq)
  have hd_eval_ne : ∀ x ∈ Set.Icc a b, d.eval x ≠ 0 := fun x hx hdx ↦ by
    have hqx := hq_pos x hx
    rw [← hq_eq, _root_.Polynomial.eval_mul, hdx, zero_mul] at hqx
    exact lt_irrefl 0 hqx
  rcases eval_pos_or_neg_of_ne_zero_on_Icc hab hd_eval_ne with hd_pos | hd_neg
  · refine ⟨p₁, q₁, hp₁_mem, hq₁_mem, hcop, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · have hmul : d.eval x * q₁.eval x = q.eval x := by rw [← _root_.Polynomial.eval_mul, hq_eq]
      exact pos_of_mul_pos_right (hmul ▸ hq_pos x hx) (hd_pos x hx).le
    · rw [heq x, ← hp_eq, ← hq_eq, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_mul,
        mul_div_mul_left _ _ (hd_eval_ne x.1 x.2)]
  · refine ⟨-p₁, -q₁, neg_mem hp₁_mem, neg_mem hq₁_mem, hcop.neg_left.neg_right,
        fun x hx ↦ ?_, fun x ↦ ?_⟩
    · have hmul : (-d.eval x) * (-q₁).eval x = q.eval x := by
        calc (-d.eval x) * (-q₁).eval x = d.eval x * q₁.eval x := by simp
          _ = q.eval x := by rw [← _root_.Polynomial.eval_mul, hq_eq]
      exact pos_of_mul_pos_right (hmul ▸ hq_pos x hx) (neg_pos.mpr (hd_neg x hx)).le
    · rw [heq x, ← hp_eq, ← hq_eq]
      simp only [_root_.Polynomial.eval_neg, _root_.Polynomial.eval_mul, neg_div_neg_eq]
      rw [mul_div_mul_left _ _ (hd_eval_ne x.1 x.2)]

/-- **Uniqueness of reduced representations up to a positive scalar**: on a nondegenerate
interval `Set.Icc a b` (`a < b`), any two reduced representations `(p₀, q₀)` and `(p₁, q₁)` of
the same `r` are related by a common scalar `c > 0`. -/
theorem exists_pos_eq_of_isReducedRationalRep {a b : ℝ} (hab : a < b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ p₁ q₁ : ℝ[X]}
    (h₀ : IsReducedRationalRep a b n m r p₀ q₀)
    (h₁ : IsReducedRationalRep a b n m r p₁ q₁) :
    ∃ c : ℝ, 0 < c ∧ p₁ = _root_.Polynomial.C c * p₀ ∧ q₁ = _root_.Polynomial.C c * q₀ := by
  have hmul_eval : ∀ x ∈ Set.Icc a b, (p₀ * q₁ - p₁ * q₀).eval x = 0 := fun x hx ↦ by
    have hq₀ := (h₀.2.2.2.1 x hx).ne'
    have hq₁ := (h₁.2.2.2.1 x hx).ne'
    have hr := (h₀.2.2.2.2 ⟨x, hx⟩).symm.trans (h₁.2.2.2.2 ⟨x, hx⟩)
    simp only [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_mul]
    rw [div_eq_div_iff hq₀ hq₁] at hr
    linarith
  have hcross : p₀ * q₁ = p₁ * q₀ := sub_eq_zero.mp <|
    _root_.Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Icc_infinite hab).mono fun x hx ↦ hmul_eval x hx)
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd
    (h₀.2.2.1.symm.dvd_of_dvd_mul_left ⟨p₁, by linear_combination hcross⟩)
    (h₁.2.2.1.symm.dvd_of_dvd_mul_left ⟨p₀, by linear_combination -hcross⟩)
  let c := (u : ℝ[X]).coeff 0
  have hc : (u : ℝ[X]) = _root_.Polynomial.C c :=
    _root_.Polynomial.eq_C_of_degree_le_zero (_root_.Polynomial.degree_coe_units u).le
  have hq₁_eq : q₁ = _root_.Polynomial.C c * q₀ := by rw [← hu, hc, mul_comm]
  have hc_pos : 0 < c := by
    have ha := Set.left_mem_Icc.mpr hab.le
    have hq₁a := h₁.2.2.2.1 a ha
    rw [hq₁_eq, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C] at hq₁a
    exact pos_of_mul_pos_left hq₁a (h₀.2.2.2.1 a ha).le
  exact ⟨c, hc_pos, mul_right_cancel₀ (h₀.denom_ne_zero hab.le)
    (by linear_combination -hcross + p₀ * hq₁_eq), hq₁_eq⟩

/-- Cross-multiplication identity between two reduced representations of the same rational
function on `Set.Icc a b` (`a < b`). -/
theorem mul_eq_mul_of_isReducedRationalRep {a b : ℝ} (hab : a < b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ p₁ q₁ : ℝ[X]}
    (h₀ : IsReducedRationalRep a b n m r p₀ q₀)
    (h₁ : IsReducedRationalRep a b n m r p₁ q₁) : p₀ * q₁ = p₁ * q₀ := by
  obtain ⟨_, _, hp₁, hq₁⟩ := exists_pos_eq_of_isReducedRationalRep hab h₀ h₁
  rw [hp₁, hq₁]; ring

/-- Any two reduced representations of `r` on `Set.Icc a b` (`a < b`) have associated
numerators and associated denominators. -/
theorem associated_of_isReducedRationalRep {a b : ℝ} (hab : a < b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ p₁ q₁ : ℝ[X]}
    (h₀ : IsReducedRationalRep a b n m r p₀ q₀)
    (h₁ : IsReducedRationalRep a b n m r p₁ q₁) : Associated p₀ p₁ ∧ Associated q₀ q₁ := by
  obtain ⟨c, hc, hp₁, hq₁⟩ := exists_pos_eq_of_isReducedRationalRep hab h₀ h₁
  have hu : IsUnit (_root_.Polynomial.C c) := _root_.Polynomial.isUnit_C.mpr hc.ne'.isUnit
  exact ⟨⟨hu.unit, by rw [hp₁, mul_comm]; rfl⟩, ⟨hu.unit, by rw [hq₁, mul_comm]; rfl⟩⟩

/-- Any two reduced representations of `r` on `Set.Icc a b` (`a < b`) agree on numerator
vanishing and have identical numerator and denominator `natDegree`. -/
theorem natDegree_eq_of_isReducedRationalRep {a b : ℝ} (hab : a < b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ p₁ q₁ : ℝ[X]}
    (h₀ : IsReducedRationalRep a b n m r p₀ q₀)
    (h₁ : IsReducedRationalRep a b n m r p₁ q₁) :
    (p₀ = 0 ↔ p₁ = 0) ∧ p₀.natDegree = p₁.natDegree ∧ q₀.natDegree = q₁.natDegree := by
  obtain ⟨c, hc, hp₁, hq₁⟩ := exists_pos_eq_of_isReducedRationalRep hab h₀ h₁
  exact ⟨by rw [hp₁, mul_eq_zero, _root_.Polynomial.C_eq_zero]; simp [hc.ne'],
    by rw [hp₁, _root_.Polynomial.natDegree_C_mul hc.ne'],
    by rw [hq₁, _root_.Polynomial.natDegree_C_mul hc.ne']⟩

/-- **Achieser's defect** `d(r)` of `r ∈ RationalApproxSet a b n m` on `Set.Icc a b` (`a < b`):
defined from any coprime reduced representation `(p₀, q₀)` as `m` when `p₀ = 0` and
`min (n - p₀.natDegree) (m - q₀.natDegree)` otherwise (and `0` outside the domain). -/
noncomputable def rationalDefect (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ)) : ℕ := by
  classical
  exact if h : a < b ∧ r ∈ RationalApproxSet a b n m then
    let p₀ := (exists_isReducedRationalRep h.1.le h.2).choose
    let q₀ := (exists_isReducedRationalRep h.1.le h.2).choose_spec.choose
    if p₀ = 0 then m else min (n - p₀.natDegree) (m - q₀.natDegree)
  else 0

/-- Formula for `PaperLib.Polynomial.rationalDefect` in terms of any coprime reduced representation
`(p₀, q₀)` of `r` when `a < b`. -/
theorem rationalDefect_eq_of_isReducedRationalRep {a b : ℝ} (hab : a < b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]}
    (hrep : IsReducedRationalRep a b n m r p₀ q₀) :
    rationalDefect a b n m r =
      if p₀ = 0 then m else min (n - p₀.natDegree) (m - q₀.natDegree) := by
  have hcond : a < b ∧ r ∈ RationalApproxSet a b n m := ⟨hab, hrep.mem_rationalApproxSet⟩
  rw [rationalDefect, dite_eq_left hcond]
  dsimp only
  obtain ⟨h0_iff, hp_deg, hq_deg⟩ := natDegree_eq_of_isReducedRationalRep hab
    (exists_isReducedRationalRep hcond.1.le hcond.2).choose_spec.choose_spec hrep
  by_cases hp0 : p₀ = 0
  · rw [ite_eq_left (h0_iff.mpr hp0), ite_eq_left hp0]
  · rw [ite_eq_right (mt h0_iff.mp hp0), ite_eq_right hp0, hp_deg, hq_deg]

/-- Outside `a < b` or outside `RationalApproxSet a b n m`,
`PaperLib.Polynomial.rationalDefect` defaults to `0`. -/
theorem rationalDefect_eq_zero_of_notMem {a b : ℝ} {n m : ℕ} {r : C(Set.Icc a b, ℝ)}
    (h : ¬ (a < b ∧ r ∈ RationalApproxSet a b n m)) : rationalDefect a b n m r = 0 := by
  rw [rationalDefect, dite_eq_right h]

/-- Achieser's defect never exceeds the denominator degree bound `m`. -/
theorem rationalDefect_le_m (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ)) :
    rationalDefect a b n m r ≤ m := by
  by_cases h : a < b ∧ r ∈ RationalApproxSet a b n m
  · obtain ⟨p₀, q₀, hrep⟩ := exists_isReducedRationalRep h.1.le h.2
    rw [rationalDefect_eq_of_isReducedRationalRep h.1 hrep]
    split_ifs
    · exact le_rfl
    · exact (min_le_right _ _).trans (Nat.sub_le _ _)
  · rw [rationalDefect_eq_zero_of_notMem h]; exact Nat.zero_le m

/-- Achieser's defect never exceeds `n + m`. -/
theorem rationalDefect_le_add (a b : ℝ) (n m : ℕ) (r : C(Set.Icc a b, ℝ)) :
    rationalDefect a b n m r ≤ n + m :=
  (rationalDefect_le_m a b n m r).trans (Nat.le_add_left m n)

/-- On a nondegenerate interval (`a < b`), the zero function has maximal Achieser defect `m`. -/
@[simp]
theorem rationalDefect_zero {a b : ℝ} (hab : a < b) (n m : ℕ) :
    rationalDefect a b n m 0 = m := by
  have hrep : IsReducedRationalRep a b n m 0 0 1 :=
    ⟨zero_mem _, _root_.Polynomial.mem_degreeLE.mpr (by simp), isCoprime_zero_left.mpr isUnit_one,
      fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  simp [rationalDefect_eq_of_isReducedRationalRep hab hrep]

/-- When `m = 0`, every polynomial approximant `r ∈ RationalApproxSet a b n 0` has Achieser
defect `0`. -/
@[simp]
theorem rationalDefect_m_zero {a b : ℝ} (hab : a < b) {n : ℕ} {r : C(Set.Icc a b, ℝ)}
    (hr : r ∈ RationalApproxSet a b n 0) : rationalDefect a b n 0 r = 0 := by
  obtain ⟨p₀, q₀, hrep⟩ := exists_isReducedRationalRep hab.le hr
  rw [rationalDefect_eq_of_isReducedRationalRep hab hrep]
  split_ifs <;> simp

/-- Degree-sum bound for the numerator of a nonzero reduced representation with Achieser's
defect. -/
theorem IsReducedRationalRep.natDegree_num_add_rationalDefect_le {a b : ℝ} (hab : a < b)
    {n m : ℕ} {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]}
    (hrep : IsReducedRationalRep a b n m r p₀ q₀) (hp₀ : p₀ ≠ 0) :
    p₀.natDegree + rationalDefect a b n m r ≤ n := by
  rw [rationalDefect_eq_of_isReducedRationalRep hab hrep, ite_eq_right hp₀]
  have hp_le : p₀.natDegree ≤ n := by
    have hdeg := _root_.Polynomial.mem_degreeLE.mp hrep.1
    rw [_root_.Polynomial.degree_eq_natDegree hp₀] at hdeg
    exact WithBot.coe_le_coe.mp hdeg
  have : min (n - p₀.natDegree) (m - q₀.natDegree) ≤ n - p₀.natDegree := min_le_left _ _
  omega

/-- Degree-sum bound for the denominator of any reduced representation with Achieser's defect. -/
theorem IsReducedRationalRep.natDegree_denom_add_rationalDefect_le {a b : ℝ} (hab : a < b)
    {n m : ℕ} {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]}
    (hrep : IsReducedRationalRep a b n m r p₀ q₀) :
    q₀.natDegree + rationalDefect a b n m r ≤ m := by
  rw [rationalDefect_eq_of_isReducedRationalRep hab hrep]
  by_cases hp₀ : p₀ = 0
  · subst hp₀
    simp [_root_.Polynomial.natDegree_eq_zero_of_isUnit hrep.isUnit_denom_of_num_eq_zero]
  · rw [ite_eq_right hp₀]
    have hq_le : q₀.natDegree ≤ m := by
      have hdeg := _root_.Polynomial.mem_degreeLE.mp hrep.2.1
      rw [_root_.Polynomial.degree_eq_natDegree (hrep.denom_ne_zero hab.le)] at hdeg
      exact WithBot.coe_le_coe.mp hdeg
    have hmin : min (n - p₀.natDegree) (m - q₀.natDegree) ≤ m - q₀.natDegree := min_le_right _ _
    omega

/-! ### Tangent Polynomial Subspace Identity -/

private noncomputable def degreeLEEquiv (k : ℕ) :
    _root_.Polynomial.degreeLE ℝ k ≃ₗ[ℝ] (Fin (k + 1) → ℝ) :=
  (LinearEquiv.ofEq _ _ _root_.Polynomial.degreeLT_succ_eq_degreeLE.symm).trans
    (_root_.Polynomial.degreeLTEquiv ℝ (k + 1))

private lemma finrank_degreeLE (k : ℕ) : Module.finrank ℝ (_root_.Polynomial.degreeLE ℝ k) =
    k + 1 :=
  (degreeLEEquiv k).finrank_eq.trans (Module.finrank_fin_fun ℝ)

private lemma mul_mem_degreeLE_of_natDegree_add {g S : ℝ[X]} {k N : ℕ} (hg : g ≠ 0)
    (hS : S ∈ _root_.Polynomial.degreeLE ℝ k) (hle : g.natDegree + k ≤ N) :
    g * S ∈ _root_.Polynomial.degreeLE ℝ N := by
  rw [_root_.Polynomial.mem_degreeLE]
  refine (_root_.Polynomial.degree_mul_le g S).trans ?_
  rw [_root_.Polynomial.degree_eq_natDegree hg]
  exact (add_le_add le_rfl (_root_.Polynomial.mem_degreeLE.mp hS)).trans (by exact_mod_cast hle)

/-- Every tangent polynomial `q₀ * P + p₀ * Q` (with `P ∈ degreeLE ℝ n`, `Q ∈ degreeLE ℝ m`)
belongs to `Polynomial.degreeLE ℝ (n + m - rationalDefect a b n m r)`. -/
theorem mul_add_mul_mem_degreeLE_sub_rationalDefect {a b : ℝ} (hab : a < b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]}
    (hrep : IsReducedRationalRep a b n m r p₀ q₀) {P Q : ℝ[X]}
    (hP : P ∈ _root_.Polynomial.degreeLE ℝ n) (hQ : Q ∈ _root_.Polynomial.degreeLE ℝ m) :
    q₀ * P + p₀ * Q ∈ _root_.Polynomial.degreeLE ℝ (n + m - rationalDefect a b n m r) := by
  by_cases hp₀ : p₀ = 0
  · subst hp₀
    have hd : rationalDefect a b n m r = m := by
      rw [rationalDefect_eq_of_isReducedRationalRep hab hrep]; simp
    have hc : q₀ = _root_.Polynomial.C (q₀.coeff 0) := _root_.Polynomial.eq_C_of_degree_le_zero
      (_root_.Polynomial.isUnit_iff_degree_eq_zero.mp hrep.isUnit_denom_of_num_eq_zero).le
    rw [hd, Nat.add_sub_cancel, zero_mul, add_zero, hc, ← _root_.Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hP
  · have hq_bound := hrep.natDegree_denom_add_rationalDefect_le hab
    have hp_bound := hrep.natDegree_num_add_rationalDefect_le hab hp₀
    exact add_mem
      (mul_mem_degreeLE_of_natDegree_add (hrep.denom_ne_zero hab.le) hP (by omega))
      (mul_mem_degreeLE_of_natDegree_add hp₀ hQ (by omega))

private lemma exists_mul_add_mul_eq_of_mem_degreeLE_of_num_ne_zero {a b : ℝ} (hab : a < b)
    {n m : ℕ} {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]}
    (hrep : IsReducedRationalRep a b n m r p₀ q₀) (hp₀ : p₀ ≠ 0) {w : ℝ[X]}
    (hw : w ∈ _root_.Polynomial.degreeLE ℝ (n + m - rationalDefect a b n m r)) :
    ∃ P ∈ _root_.Polynomial.degreeLE ℝ n, ∃ Q ∈ _root_.Polynomial.degreeLE ℝ m, w =
      q₀ * P + p₀ * Q := by
  let d := rationalDefect a b n m r
  have hq₀_ne : q₀ ≠ 0 := hrep.denom_ne_zero hab.le
  have : d ≤ m := rationalDefect_le_m a b n m r
  have hp_bound : p₀.natDegree + d ≤ n := hrep.natDegree_num_add_rationalDefect_le hab hp₀
  have hq_bound : q₀.natDegree + d ≤ m := hrep.natDegree_denom_add_rationalDefect_le hab
  let Φ : _root_.Polynomial.degreeLE ℝ n × _root_.Polynomial.degreeLE ℝ m →ₗ[ℝ]
      _root_.Polynomial.degreeLE ℝ (n + m - d) :=
    { toFun := fun PQ ↦ ⟨q₀ * PQ.1.1 + p₀ * PQ.2.1,
        mul_add_mul_mem_degreeLE_sub_rationalDefect hab hrep PQ.1.2 PQ.2.2⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; simp [mul_add]; ring
      map_smul' := fun _ _ ↦ by apply Subtype.ext; simp [_root_.Polynomial.smul_eq_C_mul]; ring }
  let Ψ : _root_.Polynomial.degreeLE ℝ d →ₗ[ℝ]
      _root_.Polynomial.degreeLE ℝ n × _root_.Polynomial.degreeLE ℝ m :=
    { toFun := fun S ↦
        (⟨p₀ * S.1, mul_mem_degreeLE_of_natDegree_add hp₀ S.2 hp_bound⟩,
         ⟨-q₀ * S.1, mul_mem_degreeLE_of_natDegree_add (neg_ne_zero.mpr hq₀_ne) S.2
            (by simpa using hq_bound)⟩)
      map_add' := fun _ _ ↦ by apply Prod.ext <;> apply Subtype.ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> simp [_root_.Polynomial.smul_eq_C_mul] <;> ring }
  have hΨ_inj : Function.Injective Ψ := fun _ _ hS ↦
    Subtype.ext (mul_left_cancel₀ hp₀ (congrArg (fun x ↦ x.1.1) hS))
  have hker_eq : LinearMap.ker Φ = LinearMap.range Ψ := by
    ext ⟨P, Q⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Φ, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hker
      have hPQ0 : q₀ * P.1 + p₀ * Q.1 = 0 := congrArg Subtype.val hker
      obtain ⟨S, hP_eq⟩ : p₀ ∣ P.1 :=
        hrep.2.2.1.dvd_of_dvd_mul_left ⟨-Q.1, by linear_combination hPQ0⟩
      have hQ_eq : Q.1 = -q₀ * S := by
        have hpS : p₀ * (q₀ * S + Q.1) = 0 := by linear_combination hPQ0 - q₀ * hP_eq
        linear_combination (mul_eq_zero.mp hpS).resolve_left hp₀
      have hS_mem : S ∈ _root_.Polynomial.degreeLE ℝ d := by
        rw [_root_.Polynomial.mem_degreeLE]
        by_cases hS0 : S = 0
        · simp [hS0]
        · have hP_deg : p₀.natDegree + S.natDegree ≤ n := by
            rw [← _root_.Polynomial.natDegree_mul hp₀ hS0, ← hP_eq]
            have hP0 : P.1 ≠ 0 := by rw [hP_eq]; exact mul_ne_zero hp₀ hS0
            have hdeg := _root_.Polynomial.mem_degreeLE.mp P.2
            rw [_root_.Polynomial.degree_eq_natDegree hP0] at hdeg
            exact WithBot.coe_le_coe.mp hdeg
          have hQ_deg : q₀.natDegree + S.natDegree ≤ m := by
            have hqS : q₀ * S = -Q.1 := by rw [hQ_eq]; ring
            rw [← _root_.Polynomial.natDegree_mul hq₀_ne hS0, hqS]
            have hQ0 : -Q.1 ≠ 0 := by rw [← hqS]; exact mul_ne_zero hq₀_ne hS0
            have hdeg := _root_.Polynomial.mem_degreeLE.mp Q.2
            rw [← _root_.Polynomial.degree_neg, _root_.Polynomial.degree_eq_natDegree hQ0] at hdeg
            exact WithBot.coe_le_coe.mp hdeg
          have hS_nat : S.natDegree ≤ d := by
            dsimp only [d]
            rw [rationalDefect_eq_of_isReducedRationalRep hab hrep, ite_eq_right hp₀]
            exact le_min (by omega) (by omega)
          rw [_root_.Polynomial.degree_eq_natDegree hS0]
          exact WithBot.coe_le_coe.mpr hS_nat
      exact ⟨⟨S, hS_mem⟩, Prod.ext (Subtype.ext hP_eq.symm) (Subtype.ext hQ_eq.symm)⟩
    · rintro ⟨S, hS⟩
      apply Subtype.ext
      change q₀ * P.1 + p₀ * Q.1 = 0
      rw [← congrArg (fun x ↦ x.1.1) hS, ← congrArg (fun x ↦ x.2.1) hS]; ring
  have : Module.Finite ℝ (_root_.Polynomial.degreeLE ℝ n) :=
    Module.Finite.equiv (degreeLEEquiv n).symm
  have : Module.Finite ℝ (_root_.Polynomial.degreeLE ℝ m) :=
    Module.Finite.equiv (degreeLEEquiv m).symm
  have : Module.Finite ℝ (_root_.Polynomial.degreeLE ℝ d) :=
    Module.Finite.equiv (degreeLEEquiv d).symm
  have : Module.Finite ℝ (_root_.Polynomial.degreeLE ℝ (n + m - d)) :=
    Module.Finite.equiv (degreeLEEquiv (n + m - d)).symm
  have : Module.Free ℝ (_root_.Polynomial.degreeLE ℝ n) :=
    Module.Free.of_equiv (degreeLEEquiv n).symm
  have : Module.Free ℝ (_root_.Polynomial.degreeLE ℝ m) :=
    Module.Free.of_equiv (degreeLEEquiv m).symm
  have hrank_range :
      Module.finrank ℝ (LinearMap.range Φ) =
        Module.finrank ℝ (_root_.Polynomial.degreeLE ℝ (n + m - d)) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_prod, finrank_degreeLE, finrank_degreeLE, hker_eq,
      LinearMap.finrank_range_of_inj hΨ_inj, finrank_degreeLE] at hsum
    rw [finrank_degreeLE]; omega
  have hw_range : (⟨w, hw⟩ : _root_.Polynomial.degreeLE ℝ (n + m - d)) ∈ LinearMap.range Φ := by
    rw [Submodule.eq_top_of_finrank_eq hrank_range]; trivial
  rcases hw_range with ⟨⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩, hPQ⟩
  exact ⟨P, hP, Q, hQ, (congrArg Subtype.val hPQ).symm⟩

/-- **Tangent polynomial subspace identity**: for `a < b` and any reduced representation
`(p₀, q₀)` of `r ∈ RationalApproxSet a b n m`, the set `{q₀ * P + p₀ * Q | P ∈ degreeLE ℝ n,
Q ∈ degreeLE ℝ m}` coincides with `Polynomial.degreeLE ℝ (n + m - rationalDefect a b n m r)`. -/
theorem setOf_mul_add_mul_eq_degreeLE {a b : ℝ} (hab : a < b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]}
    (hrep : IsReducedRationalRep a b n m r p₀ q₀) :
    {w : ℝ[X] | ∃ P ∈ _root_.Polynomial.degreeLE ℝ n, ∃ Q ∈ _root_.Polynomial.degreeLE ℝ m,
        w = q₀ * P + p₀ * Q} =
      (_root_.Polynomial.degreeLE ℝ (n + m - rationalDefect a b n m r) : Set ℝ[X]) := by
  ext w
  refine ⟨fun ⟨P, hP, Q, hQ, h⟩ ↦ h ▸ mul_add_mul_mem_degreeLE_sub_rationalDefect hab hrep hP hQ,
    fun hw ↦ ?_⟩
  by_cases hp₀ : p₀ = 0
  · subst hp₀
    have hd : rationalDefect a b n m r = m := by
      rw [rationalDefect_eq_of_isReducedRationalRep hab hrep]; simp
    let c := q₀.coeff 0
    have hc : q₀ = _root_.Polynomial.C c := _root_.Polynomial.eq_C_of_degree_le_zero
      (_root_.Polynomial.isUnit_iff_degree_eq_zero.mp hrep.isUnit_denom_of_num_eq_zero).le
    have hc_ne : c ≠ 0 := fun hc0 ↦ hrep.denom_ne_zero hab.le (by rw [hc, hc0, map_zero])
    rw [hd, Nat.add_sub_cancel] at hw
    refine ⟨c⁻¹ • w, Submodule.smul_mem _ _ hw, 0, zero_mem _, ?_⟩
    rw [hc, mul_zero, add_zero, _root_.Polynomial.smul_eq_C_mul, ← mul_assoc,
      ← _root_.Polynomial.C_mul,
      mul_inv_cancel₀ hc_ne, _root_.Polynomial.C_1, one_mul]
  · exact exists_mul_add_mul_eq_of_mem_degreeLE_of_num_ne_zero hab hrep hp₀ hw

/-- Membership characterization of the tangent polynomial subspace `q₀ * P + p₀ * Q` for a
reduced representation `(p₀, q₀)` on `Set.Icc a b` (`a < b`). -/
theorem mem_degreeLE_sub_rationalDefect_iff {a b : ℝ} (hab : a < b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]}
    (hrep : IsReducedRationalRep a b n m r p₀ q₀) {w : ℝ[X]} :
    w ∈ _root_.Polynomial.degreeLE ℝ (n + m - rationalDefect a b n m r) ↔
      ∃ P ∈ _root_.Polynomial.degreeLE ℝ n, ∃ Q ∈ _root_.Polynomial.degreeLE ℝ m, w =
        q₀ * P + p₀ * Q :=
  Set.ext_iff.mp (setOf_mul_add_mul_eq_degreeLE hab hrep).symm w

/-- Submodule form of the tangent polynomial subspace identity for a reduced representation
`(p₀, q₀)` on `Set.Icc a b` (`a < b`). -/
theorem sup_map_mulLeft_eq_degreeLE {a b : ℝ} (hab : a < b) {n m : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]}
    (hrep : IsReducedRationalRep a b n m r p₀ q₀) :
    (_root_.Polynomial.degreeLE ℝ n).map (LinearMap.mulLeft ℝ q₀) ⊔
        (_root_.Polynomial.degreeLE ℝ m).map (LinearMap.mulLeft ℝ p₀) =
      _root_.Polynomial.degreeLE ℝ (n + m - rationalDefect a b n m r) := by
  ext w
  rw [Submodule.mem_sup]
  simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
  refine ⟨fun ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, h⟩ ↦
      h ▸ mul_add_mul_mem_degreeLE_sub_rationalDefect hab hrep hP hQ,
    fun hw ↦ ?_⟩
  obtain ⟨P, hP, Q, hQ, rfl⟩ := (mem_degreeLE_sub_rationalDefect_iff hab hrep).mp hw
  exact ⟨q₀ * P, ⟨P, hP, rfl⟩, p₀ * Q, ⟨Q, hQ, rfl⟩, rfl⟩

/-! ### Rational Equioscillation and de la Vallée Poussin Lower Bound -/

private lemma abs_sign_mul_negOnePow {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by rcases hσ with rfl | rfl <;> simp

private lemma sign_mul_negOnePow_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    (σ * (-1) ^ k) ^ 2 = 1 := by rw [← sq_abs, abs_sign_mul_negOnePow hσ k, one_pow]

private lemma sign_negOnePow_mul_eq_abs {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (hpos : 0 < σ * (-1) ^ k * y) : σ * (-1) ^ k * y = |y| := by
  rw [← abs_of_pos hpos, abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]

private lemma false_of_strictMono_alternating {k : ℕ} {Δ : ℝ[X]}
    (hΔ : Δ ∈ _root_.Polynomial.degreeLE ℝ k) {x : Fin (k + 2) → ℝ} (hx_mono : StrictMono x)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∀ i : Fin (k + 2), 0 < σ * (-1) ^ (i : ℕ) * Δ.eval (x i)) : False := by
  have hroots : ∀ j : Fin (k + 1),
      ∃ z ∈ Set.Ioo (x j.castSucc) (x j.succ), Δ.eval z = 0 := fun j ↦ by
    have h0 := hsign j.castSucc
    have h1 := hsign j.succ
    rw [Fin.val_castSucc] at h0; rw [Fin.val_succ, pow_succ] at h1
    have hmul : Δ.eval (x j.castSucc) * Δ.eval (x j.succ) < 0 := by
      have hprod := mul_pos h0 h1
      have hrew : (σ * (-1) ^ (j : ℕ) * Δ.eval (x j.castSucc)) *
          (σ * ((-1) ^ (j : ℕ) * -1) * Δ.eval (x j.succ)) =
          -((σ * (-1) ^ (j : ℕ)) ^ 2 * (Δ.eval (x j.castSucc) * Δ.eval (x j.succ))) := by ring
      rw [hrew, sign_mul_negOnePow_sq hσ j, one_mul] at hprod; linarith
    have hle : x j.castSucc ≤ x j.succ := (hx_mono j.castSucc_lt_succ).le
    have hne0 : Δ.eval (x j.castSucc) ≠ 0 := fun hz ↦
      lt_irrefl (0 : ℝ) (by rw [hz, zero_mul] at hmul; exact hmul)
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · exact intermediate_value_Ioo hle Δ.continuous.continuousOn
        ⟨hneg, pos_of_mul_neg_right hmul hneg.le⟩
    · exact intermediate_value_Ioo' hle Δ.continuous.continuousOn
        ⟨neg_of_mul_neg_right hmul hpos.le, hpos⟩
  choose z hz_mem hz_eval using hroots
  have hz_mono : StrictMono z := fun i j hij ↦
    ((hz_mem i).2.trans_le (hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
      (hz_mem j).1
  have hΔ_deg_lt : Δ.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (_root_.Polynomial.mem_degreeLE.mp hΔ).trans_lt (by norm_cast; omega)
  have hΔ_zero : Δ = 0 :=
    _root_.Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hz_mono.injective.injOn
      hΔ_deg_lt (fun j _ ↦ hz_eval j)
  have h0 := hsign 0; simp [hΔ_zero] at h0

/-- A rational approximant `r ∈ PaperLib.Polynomial.RationalApproxSet a b n m` equioscillates for
`f : C(Set.Icc a b, ℝ)` on `Set.Icc a b` if there exist `n + m + 2 - rationalDefect a b n m r`
strictly increasing nodes in `Set.Icc a b` and a sign `σ ∈ {1, -1}` at which `f - r` alternates
between `±‖f - r‖`. -/
def IsRationalEquioscillatingOn (a b : ℝ) (n m : ℕ) (f r : C(Set.Icc a b, ℝ)) : Prop :=
  r ∈ RationalApproxSet a b n m ∧
    ∃ (x : Fin (n + m + 2 - rationalDefect a b n m r) → ℝ)
      (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
      StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ k : Fin (n + m + 2 - rationalDefect a b n m r),
          f ⟨x k, hx k⟩ - r ⟨x k, hx k⟩ = σ * (-1) ^ (k : ℕ) * ‖f - r‖

/-- Definitional unfolding of `PaperLib.Polynomial.IsRationalEquioscillatingOn`. -/
theorem isRationalEquioscillatingOn_def (a b : ℝ) (n m : ℕ) (f r : C(Set.Icc a b, ℝ)) :
    IsRationalEquioscillatingOn a b n m f r =
      (r ∈ RationalApproxSet a b n m ∧
        ∃ (x : Fin (n + m + 2 - rationalDefect a b n m r) → ℝ)
          (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
          StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
            ∀ k : Fin (n + m + 2 - rationalDefect a b n m r),
              f ⟨x k, hx k⟩ - r ⟨x k, hx k⟩ = σ * (-1) ^ (k : ℕ) * ‖f - r‖) := by rfl

/-- Characterization of `PaperLib.Polynomial.IsRationalEquioscillatingOn`. -/
@[grind =]
theorem isRationalEquioscillatingOn_iff (a b : ℝ) (n m : ℕ) (f r : C(Set.Icc a b, ℝ)) :
    IsRationalEquioscillatingOn a b n m f r ↔
      r ∈ RationalApproxSet a b n m ∧
        ∃ (x : Fin (n + m + 2 - rationalDefect a b n m r) → ℝ)
          (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
          StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
            ∀ k : Fin (n + m + 2 - rationalDefect a b n m r),
              f ⟨x k, hx k⟩ - r ⟨x k, hx k⟩ = σ * (-1) ^ (k : ℕ) * ‖f - r‖ := by rfl

/-- **Rational de la Vallée Poussin lower bound**: on `Set.Icc a b` (`a < b`), if `f - r`
alternates strictly in sign along `n + m + 2 - rationalDefect a b n m r` strictly increasing
nodes in `Set.Icc a b` for `r ∈ RationalApproxSet a b n m`, then the minimum residual magnitude at
those nodes bounds `PaperLib.Polynomial.bestRationalUniformError a b n m f` from below. -/
theorem le_bestRationalUniformError_of_alternating {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) {n m : ℕ} {r : C(Set.Icc a b, ℝ)}
    (hr : r ∈ RationalApproxSet a b n m)
    {x : Fin (n + m + 2 - rationalDefect a b n m r) → ℝ}
    (hx_mono : StrictMono x) (hx : ∀ k, x k ∈ Set.Icc a b)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin (n + m + 2 - rationalDefect a b n m r),
      0 < σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - r ⟨x k, hx k⟩)) :
    (Finset.univ.image fun k : Fin (n + m + 2 - rationalDefect a b n m r) ↦
        |f ⟨x k, hx k⟩ - r ⟨x k, hx k⟩|).min'
        (Finset.Nonempty.image ⟨⟨0, by have := rationalDefect_le_add a b n m r; omega⟩,
          Finset.mem_univ _⟩ _) ≤
      bestRationalUniformError a b n m f := by
  let S := Finset.univ.image fun k : Fin (n + m + 2 - rationalDefect a b n m r) ↦
    |f ⟨x k, hx k⟩ - r ⟨x k, hx k⟩|
  let μ := S.min' (Finset.Nonempty.image ⟨⟨0, by have := rationalDefect_le_add a b n m r; omega⟩,
    Finset.mem_univ _⟩ _)
  by_contra! hlt
  rw [bestRationalUniformError_def] at hlt
  obtain ⟨_, ⟨s, hs, rfl⟩, hs_lt⟩ :=
    exists_lt_of_csInf_lt ((RationalApproxSet.nonempty a b n m).image _) hlt
  dsimp only at hs_lt
  obtain ⟨p₀, q₀, hrep⟩ := exists_isReducedRationalRep hab.le hr
  obtain ⟨p₁, hp₁, q₁, hq₁, hq₁_pos, hs_eq⟩ := hs
  let Δ : ℝ[X] := q₀ * p₁ + p₀ * (-q₁)
  have hΔ_deg : Δ ∈ _root_.Polynomial.degreeLE ℝ (n + m - rationalDefect a b n m r) :=
    mul_add_mul_mem_degreeLE_sub_rationalDefect hab hrep hp₁ (neg_mem hq₁)
  have hΔ_sign : ∀ k : Fin (n + m + 2 - rationalDefect a b n m r),
      0 < σ * (-1) ^ (k : ℕ) * Δ.eval (x k) := fun k ↦ by
    have hμ_le : μ ≤ |f ⟨x k, hx k⟩ - r ⟨x k, hx k⟩| :=
      Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hfr := sign_negOnePow_mul_eq_abs hσ k (halt k)
    have hfs : σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - s ⟨x k, hx k⟩) ≤ ‖f - s‖ :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - s) ⟨x k, hx k⟩)
    have hsr_pos : 0 < σ * (-1) ^ (k : ℕ) * (s ⟨x k, hx k⟩ - r ⟨x k, hx k⟩) := by
      have : σ * (-1) ^ (k : ℕ) * (s ⟨x k, hx k⟩ - r ⟨x k, hx k⟩) =
          σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - r ⟨x k, hx k⟩) -
            σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - s ⟨x k, hx k⟩) := by ring
      linarith
    have hq₀_pos := hrep.2.2.2.1 (x k) (hx k)
    have hq₁_k_pos := hq₁_pos (x k) (hx k)
    have hsr_eq : s ⟨x k, hx k⟩ - r ⟨x k, hx k⟩ =
        Δ.eval (x k) / (q₀.eval (x k) * q₁.eval (x k)) := by
      rw [hs_eq ⟨x k, hx k⟩, hrep.2.2.2.2 ⟨x k, hx k⟩]
      simp only [Δ, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_neg]
      field_simp [hq₀_pos.ne', hq₁_k_pos.ne']; ring
    rw [hsr_eq, ← mul_div_assoc, div_eq_mul_inv] at hsr_pos
    exact pos_of_mul_pos_left hsr_pos (inv_nonneg.mpr (mul_pos hq₀_pos hq₁_k_pos).le)
  have hd_le := rationalDefect_le_add a b n m r
  let e : Fin ((n + m - rationalDefect a b n m r) + 2) ≃o
      Fin (n + m + 2 - rationalDefect a b n m r) := Fin.castOrderIso (by omega)
  exact false_of_strictMono_alternating hΔ_deg (hx_mono.comp e.strictMono) hσ
    fun i ↦ by simpa [e] using hΔ_sign (e i)

/-- Threshold version of the rational de la Vallée Poussin lower bound: on `Set.Icc a b`
(`a < b`), if `f - r` alternates with signed residual at least `μ` along
`n + m + 2 - rationalDefect a b n m r` strictly increasing nodes in `Set.Icc a b`, then
`μ ≤ PaperLib.Polynomial.bestRationalUniformError a b n m f`. -/
theorem le_bestRationalUniformError_of_forall_le_alternating {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) {n m : ℕ} {r : C(Set.Icc a b, ℝ)}
    (hr : r ∈ RationalApproxSet a b n m)
    {x : Fin (n + m + 2 - rationalDefect a b n m r) → ℝ}
    (hx_mono : StrictMono x) (hx : ∀ k, x k ∈ Set.Icc a b)
    {σ μ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin (n + m + 2 - rationalDefect a b n m r),
      μ ≤ σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - r ⟨x k, hx k⟩)) :
    μ ≤ bestRationalUniformError a b n m f := by
  by_cases hμ : μ ≤ 0
  · exact hμ.trans (bestRationalUniformError_nonneg a b n m f)
  · push Not at hμ
    have halt_pos := fun k ↦ hμ.trans_le (halt k)
    refine le_trans ?_
      (le_bestRationalUniformError_of_alternating hab f hr hx_mono hx hσ halt_pos)
    rw [Finset.le_min'_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rw [← sign_negOnePow_mul_eq_abs hσ k (halt_pos k)]
    exact halt k

/-- **Sufficiency direction of Achieser's theorem**: on `Set.Icc a b` (`a < b`), if `r`
rationally equioscillates for `f`, then `r` attains
`PaperLib.Polynomial.bestRationalUniformError a b n m f`. -/
theorem bestRationalUniformError_eq_norm_of_isRationalEquioscillatingOn {a b : ℝ} (hab : a < b)
    {n m : ℕ} {f r : C(Set.Icc a b, ℝ)}
    (heq : IsRationalEquioscillatingOn a b n m f r) :
    bestRationalUniformError a b n m f = ‖f - r‖ := by
  obtain ⟨hr, x, hx, σ, hx_mono, hσ, halt⟩ := (isRationalEquioscillatingOn_iff _ _ _ _ _ _).mp heq
  refine le_antisymm (bestRationalUniformError_le_norm_sub f hr) ?_
  refine le_bestRationalUniformError_of_forall_le_alternating hab f hr hx_mono hx hσ fun k ↦ ?_
  rw [halt k]
  have hid : σ * (-1) ^ (k : ℕ) * (σ * (-1) ^ (k : ℕ) * ‖f - r‖) = ‖f - r‖ := by
    calc σ * (-1) ^ (k : ℕ) * (σ * (-1) ^ (k : ℕ) * ‖f - r‖)
        = (σ * (-1) ^ (k : ℕ)) ^ 2 * ‖f - r‖ := by ring
      _ = ‖f - r‖ := by rw [sign_mul_negOnePow_sq hσ k, one_mul]
  exact hid.ge

/-! ### Non-Degenerate Witnesses -/

/-- Positive witness for rational equioscillation and maximal defect `m`: on `Set.Icc (-1 : ℝ) 1`,
`0` equioscillates for `x ↦ x` in `RationalApproxSet (-1) 1 0 m` along the two endpoints `-1 < 1`.
-/
theorem isRationalEquioscillatingOn_zero_X_Icc (m : ℕ) :
    IsRationalEquioscillatingOn (-1) 1 0 m
      (_root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) 0 := by
  have hdef : rationalDefect (-1) 1 0 m (0 : C(Set.Icc (-1 : ℝ) 1, ℝ)) = m :=
    rationalDefect_zero (by norm_num) 0 m
  have hnorm : ‖_root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
      (0 : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ = 1 := by
    rw [sub_zero]
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_) ?_
    · have heval : (_root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t = t.1 := by simp
      rw [heval, Real.norm_eq_abs, abs_le]; exact t.2
    · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
        (_root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, by norm_num⟩
  let x : Fin (0 + m + 2 - rationalDefect (-1) 1 0 m (0 : C(Set.Icc (-1 : ℝ) 1, ℝ))) → ℝ :=
    fun k ↦ if (k : ℕ) = 0 then -1 else 1
  have hx : ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by dsimp only [x]; split_ifs <;> norm_num
  have hx_mono : StrictMono x := fun i j hij ↦ by
    have hi : (i : ℕ) < 2 := by have := i.isLt; omega
    have hj : (j : ℕ) < 2 := by have := j.isLt; omega
    have : (i : ℕ) < (j : ℕ) := hij
    simp [x, show (i : ℕ) = 0 by omega, show (j : ℕ) = 1 by omega]
  refine ⟨zero_mem_rationalApproxSet (-1) 1 0 m, x, hx, -1, hx_mono, Or.inr rfl, fun k ↦ ?_⟩
  have hk : (k : ℕ) < 2 := by have := k.isLt; omega
  rw [hnorm]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
  · simp [x, show (k : ℕ) = 0 by omega]
  · simp [x, hk1]

/-- Negative witness for rational equioscillation on `Set.Icc (-1 : ℝ) 1`: the constant function
`1` does not rationally equioscillate at degrees `(0, 0)` for `x ↦ x`. -/
theorem not_isRationalEquioscillatingOn_one_X_Icc :
    ¬ IsRationalEquioscillatingOn (-1) 1 0 0
      (_root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) 1 := by
  rintro ⟨_, x, hx, σ, _, hσ, halt⟩
  set f := _root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  have hdef : rationalDefect (-1) 1 0 0 (1 : C(Set.Icc (-1 : ℝ) 1, ℝ)) = 0 :=
    Nat.le_zero.mp (rationalDefect_le_m (-1) 1 0 0 1)
  have hE_pos : 0 < ‖f - 1‖ := by
    have hle := ContinuousMap.norm_coe_le_norm (f - 1) ⟨-1, by norm_num⟩
    have hval : ‖(f - 1) ⟨-1, by norm_num⟩‖ = 2 := by simp [f, Real.norm_eq_abs]; norm_num
    linarith
  let e : Fin 2 ≃o Fin (0 + 0 + 2 - rationalDefect (-1) 1 0 0 1) :=
    Fin.castOrderIso (by rw [hdef])
  have h0 : x (e 0) - 1 = σ * ‖f - 1‖ := by simpa [f, e] using halt (e 0)
  have h1 : x (e 1) - 1 = -σ * ‖f - 1‖ := by simpa [f, e] using halt (e 1)
  rcases hσ with rfl | rfl <;> linarith [(hx (e 0)).2, (hx (e 1)).2]

/-- Positive reduced-representation witness with nonconstant denominator on `Set.Icc (-1 : ℝ) 1`:
`x ↦ (x + 2)⁻¹` admits `(1, X + 2)` as a coprime reduced representation with Achieser defect `0`
in `RationalApproxSet (-1) 1 0 1` and defect `1` in `RationalApproxSet (-1) 1 1 2`. -/
theorem isReducedRationalRep_one_X_add_two :
    let r : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ (x.1 + 2)⁻¹, Continuous.inv₀ (by fun_prop) fun x ↦ by linarith [x.2.1]⟩
    IsReducedRationalRep (-1) 1 0 1 r 1 (_root_.Polynomial.X + _root_.Polynomial.C 2) ∧
      rationalDefect (-1) 1 0 1 r = 0 ∧ rationalDefect (-1) 1 1 2 r = 1 := by
  let r : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ (x.1 + 2)⁻¹, Continuous.inv₀ (by fun_prop) fun x ↦ by linarith [x.2.1]⟩
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hq_deg : (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).degree = 1 := by simp
  have hq_nat : (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).natDegree = 1 := by simp
  have hrep01 : IsReducedRationalRep (-1) 1 0 1 r 1 (_root_.Polynomial.X + _root_.Polynomial.C 2) :=
    ⟨_root_.Polynomial.mem_degreeLE.mpr (by simp),
      _root_.Polynomial.mem_degreeLE.mpr (by rw [hq_deg]; exact le_rfl), isCoprime_one_left,
      fun x hx ↦ by
        simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_X,
          _root_.Polynomial.eval_C]; linarith [hx.1],
      fun x ↦ by simp [r, one_div]⟩
  have hrep12 : IsReducedRationalRep (-1) 1 1 2 r 1 (_root_.Polynomial.X + _root_.Polynomial.C 2) :=
    ⟨_root_.Polynomial.degreeLE_mono (by norm_num) hrep01.1,
      _root_.Polynomial.degreeLE_mono (by norm_num) hrep01.2.1,
      hrep01.2.2.1, hrep01.2.2.2.1, hrep01.2.2.2.2⟩
  refine ⟨hrep01, ?_, ?_⟩
  · rw [rationalDefect_eq_of_isReducedRationalRep hab hrep01]; simp [hq_nat]
  · rw [rationalDefect_eq_of_isReducedRationalRep hab hrep12]; simp [hq_nat]

end PaperLib.Polynomial
end
