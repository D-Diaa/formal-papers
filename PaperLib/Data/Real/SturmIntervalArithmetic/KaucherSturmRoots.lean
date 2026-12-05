module

public import PaperLib.Analysis.Polynomial.RootLocation
public import PaperLib.FieldTheory.RealClosure.BudanFourier
public import PaperLib.NumericalAnalysis.IntervalArithmetic.Basic
public import PaperLib.NumericalAnalysis.RootFinding.IntervalNewton.MooreNewton
public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Sturm.Sequence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.SignVariations
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.Algebra.Polynomial.Sturm.Local
import TauCeti.Algebra.Polynomial.Sturm.SignedRemainders
import TauCeti.Data.Finset.Jumps
import TauCeti.Data.List.SignVariations

/-!
# Moore–Kaucher Interval Arithmetic, Interval Newton, and Sturm–Budan–Fujiwara Roots

This module extends Mathlib's `NonemptyInterval`, `PaperLib.NumericalAnalysis.IntervalArithmetic`,
and `PaperLib.NumericalAnalysis.RootFinding.IntervalNewton` with partial option-valued interval
operations, Kaucher generalized directed intervals, univariate polynomial interval evaluation with
Lipschitz width and interval Newton certification, and unified Descartes, Budan–Fourier, Sturm, and
Cauchy–Fujiwara root-counting and radius-enclosure theorems.

## Main definitions

* `PaperLib.NonemptyInterval.inv?`, `PaperLib.NonemptyInterval.div?`,
  `PaperLib.NonemptyInterval.interOption`, `PaperLib.NonemptyInterval.polyEval`:
  partial zero-avoiding reciprocal, division, intersection, and polynomial evaluation.
* `PaperLib.NonemptyInterval.polyNewtonStep`: polynomial interval Newton operator.
* `PaperLib.NonemptyInterval.rootEnclosureInterval`: global real-root enclosure interval from
  Fujiwara's bound.
* `PaperLib.IntervalArithmetic.KaucherInterval`, `PaperLib.IntervalArithmetic.KaucherRealInterval`,
  `PaperLib.IntervalArithmetic.KaucherInterval.dual`,
  `PaperLib.IntervalArithmetic.KaucherInterval.singleton`,
  `PaperLib.IntervalArithmetic.KaucherInterval.IsProper`,
  `PaperLib.IntervalArithmetic.KaucherInterval.IsImproper`,
  `PaperLib.IntervalArithmetic.KaucherInterval.meet`,
  `PaperLib.IntervalArithmetic.KaucherInterval.join`,
  `PaperLib.IntervalArithmetic.KaucherInterval.width`,
  `PaperLib.IntervalArithmetic.KaucherInterval.ofNonemptyInterval`,
  `PaperLib.IntervalArithmetic.KaucherInterval.toNonemptyInterval?`:
  Kaucher generalized directed intervals, order/lattice operations, directed width, and Moore
  embedding.

## Main results

* `PaperLib.NonemptyInterval.eval_mem_polyEval`, `PaperLib.NonemptyInterval.polyEval_mono`,
  `PaperLib.NonemptyInterval.mul_add_le_add_mul`,
  `PaperLib.NonemptyInterval.intervalArithmetic_fundamentalInclusion`,
  `PaperLib.NonemptyInterval.length_polyEval_le`:
  polynomial interval evaluation, subdistributivity, fundamental inclusion, and Lipschitz width.
* `PaperLib.NonemptyInterval.polyNewtonStep_eq_some_mooreNewtonOp`,
  `PaperLib.NonemptyInterval.root_mem_polyNewtonStep`,
  `PaperLib.NonemptyInterval.polyNewton_uniqueRoot`:
  interval Newton bridge, root enclosure, and contraction / unique-root certification.
* `PaperLib.IntervalArithmetic.KaucherInterval.instPartialOrder`,
  `PaperLib.IntervalArithmetic.KaucherInterval.instAddCommGroup`,
  `PaperLib.IntervalArithmetic.KaucherInterval.add_neg_cancel`,
  `PaperLib.IntervalArithmetic.KaucherInterval.add_sub_cancel_kaucher`,
  `PaperLib.IntervalArithmetic.KaucherInterval.isProper_sub_iff`:
  Kaucher generalized inclusion order, additive group laws, and inner-difference properness.
* `PaperLib.Polynomial.descartesRuleOfSigns_parityBound`,
  `PaperLib.Polynomial.budanFourier_rootCountBound`,
  `PaperLib.Polynomial.sturmSequence_exactRootCount_on_Ioc`,
  `PaperLib.Polynomial.cauchyFujiwara_rootRadiusBound`,
  `PaperLib.NonemptyInterval.mem_rootEnclosureInterval`:
  Descartes, Budan–Fourier, Sturm exact root count on `(a, b]`, and Cauchy–Fujiwara bounds.

## References

* R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*, SIAM, 2009,
  DOI: `10.1137/1.9780898717716`.
* A. Neumaier, *Interval Methods for Systems of Equations*, Encyclopedia of Mathematics and its
  Applications, Vol. 37, Cambridge University Press, 1990, DOI: `10.1017/cbo9780511526473`.
* S. P. Shary, *Algebraic approach to the interval linear static identification, tolerance, and
  control problems, or one more application of Kaucher arithmetic*, Reliable Computing 2(1),
  1996, pp. 3–33, DOI: `10.1007/bf02388185`.
* S. Markov, *On directed interval arithmetic and its applications*, J.UCS 1, 1996,
  pp. 514–526, DOI: `10.1007/978-3-642-80350-5_43`.
* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.,
  Algorithms and Computation in Mathematics, Vol. 10, Springer, 2006,
  DOI: `10.1007/3-540-33099-2`, ISBN: `978-3-540-33098-1`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, London Mathematical
  Society Monographs New Series, Vol. 26, Oxford University Press, 2002,
  DOI: `10.1093/oso/9780198534938.001.0001`.

## Tags

interval arithmetic, Kaucher intervals, interval Newton, Sturm sequence, Budan-Fourier,
Descartes rule of signs, Fujiwara bound
-/

public section

open Polynomial

private lemma list_sum_range_eq_finset_sum (f : ℕ → ℝ) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k
  | 0 => by simp
  | n + 1 => by rw [List.sum_range_succ, Finset.sum_range_succ, list_sum_range_eq_finset_sum f n]

/-! ### 1. Partial Operations, Polynomial Evaluation, and Interval Newton on `NonemptyInterval` -/

namespace PaperLib.NonemptyInterval
open _root_.NonemptyInterval

/-- Bridge equating the `Mul` instance on `NonemptyInterval ℝ` with `IntervalArithmetic.mul`. -/
theorem mul_eq_intervalArithmetic_mul (I J : NonemptyInterval ℝ) :
    I * J = IntervalArithmetic.mul I J := by
  ext <;> simp only [_root_.NonemptyInterval.fst_mul_eq, _root_.NonemptyInterval.snd_mul_eq,
    IntervalArithmetic.mul_fst, IntervalArithmetic.mul_snd]

/-- Bridge equating scalar multiplication on `NonemptyInterval ℝ` with
`IntervalArithmetic.smul`. -/
theorem smul_eq_intervalArithmetic_smul (c : ℝ) (I : NonemptyInterval ℝ) :
    c • I = IntervalArithmetic.smul c I := by
  ext <;> simp only [_root_.NonemptyInterval.fst_smul, _root_.NonemptyInterval.snd_smul,
    IntervalArithmetic.smul_fst, IntervalArithmetic.smul_snd]

/-- Partial interval reciprocal on `NonemptyInterval ℝ`, returning `some (invInterval I)` when
`0 ∉ I` (equivalently `0 < I.fst ∨ I.snd < 0`) and `none` otherwise. -/
noncomputable def inv? (I : NonemptyInterval ℝ) : Option (NonemptyInterval ℝ) :=
  if 0 < I.fst ∨ I.snd < 0 then some (invInterval I) else none

/-- Definitional expansion of `PaperLib.NonemptyInterval.inv?`. -/
theorem inv?_def (I : NonemptyInterval ℝ) :
    inv? I = if 0 < I.fst ∨ I.snd < 0 then some (invInterval I) else none := by
  rfl

/-- Characterization of when `PaperLib.NonemptyInterval.inv?` succeeds. -/
theorem inv?_eq_some_iff (I K : NonemptyInterval ℝ) :
    inv? I = some K ↔ (0 : ℝ) ∉ I ∧ K = invInterval I := by
  rw [inv?_def, notMem_zero_iff]
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

/-- `PaperLib.NonemptyInterval.inv?` fails precisely when `0 ∈ I`. -/
theorem inv?_eq_none_iff (I : NonemptyInterval ℝ) : inv? I = none ↔ (0 : ℝ) ∈ I := by
  rw [inv?_def, ← not_iff_not, notMem_zero_iff]
  split_ifs with h <;> simp [h]

/-- Membership soundness of partial interval reciprocal `PaperLib.NonemptyInterval.inv?`. -/
theorem mem_inv? {I K : NonemptyInterval ℝ} {x : ℝ} (hK : inv? I = some K) (hx : x ∈ I) :
    x⁻¹ ∈ K := by
  obtain ⟨h0, rfl⟩ := (inv?_eq_some_iff I K).mp hK
  exact inv_mem_invInterval h0 hx

/-- Inclusion monotonicity of partial interval reciprocal `PaperLib.NonemptyInterval.inv?`. -/
theorem inv?_mono {I J Jinv : NonemptyInterval ℝ} (hIJ : I ≤ J) (hJinv : inv? J = some Jinv) :
    ∃ Iinv, inv? I = some Iinv ∧ Iinv ≤ Jinv := by
  obtain ⟨hJ0, rfl⟩ := (inv?_eq_some_iff J Jinv).mp hJinv
  have hI0 : (0 : ℝ) ∉ I := fun h0 ↦ hJ0 (_root_.NonemptyInterval.coe_subset_coe.mpr hIJ h0)
  exact ⟨invInterval I, (inv?_eq_some_iff I (invInterval I)).mpr ⟨hI0, rfl⟩,
    invInterval_mono hIJ hJ0⟩

/-- Partial interval division on `NonemptyInterval ℝ`, returning `some (divInterval I J)` when
`0 ∉ J` (equivalently `0 < J.fst ∨ J.snd < 0`) and `none` otherwise. -/
noncomputable def div? (I J : NonemptyInterval ℝ) : Option (NonemptyInterval ℝ) :=
  if 0 < J.fst ∨ J.snd < 0 then some (divInterval I J) else none

/-- Definitional expansion of `PaperLib.NonemptyInterval.div?`. -/
theorem div?_def (I J : NonemptyInterval ℝ) :
    div? I J = if 0 < J.fst ∨ J.snd < 0 then some (divInterval I J) else none := by
  rfl

/-- Characterization of when `PaperLib.NonemptyInterval.div?` succeeds. -/
theorem div?_eq_some_iff (I J K : NonemptyInterval ℝ) :
    div? I J = some K ↔ (0 : ℝ) ∉ J ∧ K = divInterval I J := by
  rw [div?_def, notMem_zero_iff]
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

/-- `PaperLib.NonemptyInterval.div?` fails precisely when `0 ∈ J`. -/
theorem div?_eq_none_iff (I J : NonemptyInterval ℝ) : div? I J = none ↔ (0 : ℝ) ∈ J := by
  rw [div?_def, ← not_iff_not, notMem_zero_iff]
  split_ifs with h <;> simp [h]

/-- Expresses `div? I J` by mapping interval multiplication `(I * ·)` over `inv? J`. -/
theorem div?_eq_map_inv? (I J : NonemptyInterval ℝ) : div? I J = (inv? J).map (I * ·) := by
  rw [div?_def, inv?_def]
  split_ifs with h
  · simp [divInterval_def]
  · rfl

/-- Membership soundness of partial interval division `PaperLib.NonemptyInterval.div?`. -/
theorem mem_div? {I J K : NonemptyInterval ℝ} {x y : ℝ}
    (hK : div? I J = some K) (hx : x ∈ I) (hy : y ∈ J) : x / y ∈ K := by
  obtain ⟨h0, rfl⟩ := (div?_eq_some_iff I J K).mp hK
  exact div_mem_divInterval h0 hx hy

/-- Inclusion monotonicity of partial interval division `PaperLib.NonemptyInterval.div?`. -/
theorem div?_mono {I₁ I₂ J₁ J₂ K₂ : NonemptyInterval ℝ}
    (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) (hK₂ : div? I₂ J₂ = some K₂) :
    ∃ K₁, div? I₁ J₁ = some K₁ ∧ K₁ ≤ K₂ := by
  obtain ⟨hJ₂0, rfl⟩ := (div?_eq_some_iff I₂ J₂ K₂).mp hK₂
  have hJ₁0 : (0 : ℝ) ∉ J₁ := fun h0 ↦ hJ₂0 (_root_.NonemptyInterval.coe_subset_coe.mpr hJ h0)
  exact ⟨divInterval I₁ J₁, (div?_eq_some_iff I₁ J₁ (divInterval I₁ J₁)).mpr ⟨hJ₁0, rfl⟩,
    divInterval_mono hI hJ hJ₂0⟩

section PartialInter

variable {α : Type*} [LinearOrder α]

/-- Partial interval intersection `[max I.fst J.fst, min I.snd J.snd]` over any linear order,
returning `none` when the intervals are disjoint. -/
def interOption (I J : NonemptyInterval α) : Option (NonemptyInterval α) :=
  if h : max I.fst J.fst ≤ min I.snd J.snd then
    some ⟨(max I.fst J.fst, min I.snd J.snd), h⟩
  else none

/-- Definitional expansion of `PaperLib.NonemptyInterval.interOption`. -/
theorem interOption_def (I J : NonemptyInterval α) :
    interOption I J =
      if h : max I.fst J.fst ≤ min I.snd J.snd then
        some ⟨(max I.fst J.fst, min I.snd J.snd), h⟩
      else none := by
  rfl

/-- Characterization of when `PaperLib.NonemptyInterval.interOption` returns `some K`. -/
theorem interOption_eq_some_iff (I J K : NonemptyInterval α) :
    interOption I J = some K ↔
      max I.fst J.fst ≤ min I.snd J.snd ∧ K.fst = max I.fst J.fst ∧ K.snd = min I.snd J.snd := by
  rw [interOption_def]
  split_ifs with h
  · simp only [Option.some.injEq, _root_.NonemptyInterval.ext_iff, Prod.ext_iff, h, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  · simp [h]

/-- Membership in `interOption I J = some K` is equivalent to membership in both `I` and `J`. -/
theorem mem_interOption_iff {I J K : NonemptyInterval α}
    (hK : interOption I J = some K) (x : α) :
    x ∈ K ↔ x ∈ I ∧ x ∈ J := by
  obtain ⟨_, hlo, hhi⟩ := (interOption_eq_some_iff I J K).mp hK
  rw [mem_def, hlo, hhi, mem_def, mem_def, max_le_iff, le_min_iff]
  tauto

/-- If `interOption I J = some K`, then `K ≤ I`. -/
theorem interOption_le_left {I J K : NonemptyInterval α} (hK : interOption I J = some K) :
    K ≤ I := by
  obtain ⟨_, hlo, hhi⟩ := (interOption_eq_some_iff I J K).mp hK
  exact ⟨hlo ▸ le_max_left I.fst J.fst, hhi ▸ min_le_left I.snd J.snd⟩

/-- If `interOption I J = some K`, then `K ≤ J`. -/
theorem interOption_le_right {I J K : NonemptyInterval α} (hK : interOption I J = some K) :
    K ≤ J := by
  obtain ⟨_, hlo, hhi⟩ := (interOption_eq_some_iff I J K).mp hK
  exact ⟨hlo ▸ le_max_right I.fst J.fst, hhi ▸ min_le_right I.snd J.snd⟩

/-- Greatest-lower-bound property of `PaperLib.NonemptyInterval.interOption`: if `K ≤ I` and
`K ≤ J`, then `interOption I J` succeeds and contains `K`. -/
theorem le_interOption {I J K : NonemptyInterval α} (hKI : K ≤ I) (hKJ : K ≤ J) :
    ∃ M, interOption I J = some M ∧ K ≤ M := by
  have hle : max I.fst J.fst ≤ min I.snd J.snd :=
    (max_le hKI.1 hKJ.1).trans (K.fst_le_snd.trans (le_min hKI.2 hKJ.2))
  refine ⟨⟨(max I.fst J.fst, min I.snd J.snd), hle⟩,
    (interOption_eq_some_iff I J _).mpr ⟨hle, rfl, rfl⟩,
    ⟨max_le hKI.1 hKJ.1, le_min hKI.2 hKJ.2⟩⟩

end PartialInter

/-- On `NonemptyInterval ℝ`, `interOption I J` agrees with `some (inter I J h)` whenever the
intersection is nonempty. -/
theorem interOption_of_nonempty (I J : NonemptyInterval ℝ)
    (h : ((I : Set ℝ) ∩ (J : Set ℝ)).Nonempty) :
    interOption I J = some (inter I J h) := by
  obtain ⟨x, hxI, hxJ⟩ := h
  rw [interOption_eq_some_iff]
  exact ⟨(max_le hxI.1 hxJ.1).trans (le_min hxI.2 hxJ.2), fst_inter I J ⟨x, hxI, hxJ⟩,
    snd_inter I J ⟨x, hxI, hxJ⟩⟩

/-- Natural interval evaluation of a real polynomial `p : ℝ[X]` on `I : NonemptyInterval ℝ`. -/
noncomputable def polyEval (p : ℝ[X]) (I : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  (List.range (p.natDegree + 1)).foldl
    (fun acc k ↦ acc + IntervalArithmetic.smul (p.coeff k) (IntervalArithmetic.pow I k))
    (pure 0)

/-- Definitional expansion of `PaperLib.NonemptyInterval.polyEval`. -/
theorem polyEval_def (p : ℝ[X]) (I : NonemptyInterval ℝ) :
    polyEval p I = (List.range (p.natDegree + 1)).foldl
      (fun acc k ↦ acc + IntervalArithmetic.smul (p.coeff k) (IntervalArithmetic.pow I k))
      (pure 0) := by
  rfl

private lemma foldl_polyEval_mem (p : ℝ[X]) {I : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ I) :
    ∀ (l : List ℕ) (acc : NonemptyInterval ℝ) (s : ℝ), s ∈ acc →
      (s + (l.map fun k ↦ p.coeff k * x ^ k).sum) ∈
        l.foldl (fun a k ↦ a + IntervalArithmetic.smul (p.coeff k) (IntervalArithmetic.pow I k))
          acc
  | [], _, _, hs => by simpa using hs
  | k :: l, acc, s, hs => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ← _root_.add_assoc]
    have hterm : p.coeff k * x ^ k ∈
        IntervalArithmetic.smul (p.coeff k) (IntervalArithmetic.pow I k) :=
      IntervalArithmetic.smul_mem_smul (IntervalArithmetic.pow_mem_pow hx k)
    exact foldl_polyEval_mem p hx l _ _ ⟨add_le_add hs.1 hterm.1, add_le_add hs.2 hterm.2⟩

private lemma foldl_polyEval_mono (p : ℝ[X]) {I J : NonemptyInterval ℝ} (h : I ≤ J) :
    ∀ (l : List ℕ) (a b : NonemptyInterval ℝ), a ≤ b →
      l.foldl (fun acc k ↦ acc + IntervalArithmetic.smul (p.coeff k) (IntervalArithmetic.pow I k))
        a ≤
      l.foldl (fun acc k ↦ acc + IntervalArithmetic.smul (p.coeff k) (IntervalArithmetic.pow J k))
        b
  | [], _, _, hab => hab
  | k :: l, a, b, hab => by
    simp only [List.foldl_cons]
    exact foldl_polyEval_mono p h l _ _
      (IntervalArithmetic.add_mono hab
        (IntervalArithmetic.smul_mono _ (IntervalArithmetic.pow_mono h k)))

/-- Fundamental enclosure for polynomial interval evaluation: `x ∈ I → p.eval x ∈ polyEval p I`. -/
theorem eval_mem_polyEval (p : ℝ[X]) {I : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ I) :
    p.eval x ∈ polyEval p I := by
  rw [polyEval_def]
  have heval : p.eval x =
      0 + ((List.range (p.natDegree + 1)).map fun k ↦ p.coeff k * x ^ k).sum := by
    rw [zero_add, list_sum_range_eq_finset_sum, eval_eq_sum_range' (Nat.lt_succ_self p.natDegree) x]
  rw [heval]
  exact foldl_polyEval_mem p hx _ (pure 0) 0 (mem_pure_self 0)

/-- Inclusion monotonicity of polynomial interval evaluation
`PaperLib.NonemptyInterval.polyEval`. -/
theorem polyEval_mono (p : ℝ[X]) {I J : NonemptyInterval ℝ} (h : I ≤ J) :
    polyEval p I ≤ polyEval p J := by
  rw [polyEval_def]
  exact foldl_polyEval_mono p h _ (pure 0) (pure 0) (le_refl _)

/-- **Subdistributivity of interval arithmetic**: over any linearly ordered commutative ring,
`I * (J + K) ≤ I * J + I * K`. -/
theorem mul_add_le_add_mul {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (I J K : NonemptyInterval α) :
    IntervalArithmetic.mul I (J + K) ≤
      IntervalArithmetic.mul I J + IntervalArithmetic.mul I K := by
  have hmem : ∀ a ∈ ({I.fst, I.snd} : Finset α), ∀ b ∈ ({J.fst, J.snd} : Finset α),
      ∀ c ∈ ({K.fst, K.snd} : Finset α),
        a * (b + c) ∈ IntervalArithmetic.mul I J + IntervalArithmetic.mul I K := by
    intro a ha b hb c hc
    have ha' : a ∈ I := (Finset.mem_insert.mp ha).elim
      (· ▸ ⟨le_rfl, I.fst_le_snd⟩) (Finset.mem_singleton.mp · ▸ ⟨I.fst_le_snd, le_rfl⟩)
    have hb' : b ∈ J := (Finset.mem_insert.mp hb).elim
      (· ▸ ⟨le_rfl, J.fst_le_snd⟩) (Finset.mem_singleton.mp · ▸ ⟨J.fst_le_snd, le_rfl⟩)
    have hc' : c ∈ K := (Finset.mem_insert.mp hc).elim
      (· ▸ ⟨le_rfl, K.fst_le_snd⟩) (Finset.mem_singleton.mp · ▸ ⟨K.fst_le_snd, le_rfl⟩)
    rw [_root_.mul_add]
    have hab := IntervalArithmetic.mul_mem_mul ha' hb'
    have hac := IntervalArithmetic.mul_mem_mul ha' hc'
    exact ⟨add_le_add hab.1 hac.1, add_le_add hab.2 hac.2⟩
  rw [le_def]
  refine ⟨?_, ?_⟩
  · rw [IntervalArithmetic.mul_fst, fst_add, snd_add]
    exact le_min (le_min (hmem I.fst (by simp) J.fst (by simp) K.fst (by simp)).1
        (hmem I.fst (by simp) J.snd (by simp) K.snd (by simp)).1)
      (le_min (hmem I.snd (by simp) J.fst (by simp) K.fst (by simp)).1
        (hmem I.snd (by simp) J.snd (by simp) K.snd (by simp)).1)
  · rw [IntervalArithmetic.mul_snd, fst_add, snd_add]
    exact max_le (max_le (hmem I.fst (by simp) J.fst (by simp) K.fst (by simp)).2
        (hmem I.fst (by simp) J.snd (by simp) K.snd (by simp)).2)
      (max_le (hmem I.snd (by simp) J.fst (by simp) K.fst (by simp)).2
        (hmem I.snd (by simp) J.snd (by simp) K.snd (by simp)).2)

/-- **Fundamental Theorem of Interval Arithmetic (Inclusion Monotonicity & Enclosure)**:
all rational interval operations (`+`, unary `-`, `-`, `*`, `inv?`, `div?`, `pow`, and polynomial
interval evaluation `polyEval`) on `NonemptyInterval ℝ` are inclusion-monotone and satisfy the
fundamental inclusion property. -/
theorem intervalArithmetic_fundamentalInclusion :
    (∀ {I₁ I₂ J₁ J₂ : NonemptyInterval ℝ}, I₁ ≤ I₂ → J₁ ≤ J₂ → I₁ + J₁ ≤ I₂ + J₂) ∧
    (∀ {I₁ I₂ : NonemptyInterval ℝ}, I₁ ≤ I₂ → -I₁ ≤ -I₂) ∧
    (∀ {I₁ I₂ J₁ J₂ : NonemptyInterval ℝ}, I₁ ≤ I₂ → J₁ ≤ J₂ → I₁ - J₁ ≤ I₂ - J₂) ∧
    (∀ {I₁ I₂ J₁ J₂ : NonemptyInterval ℝ}, I₁ ≤ I₂ → J₁ ≤ J₂ →
      IntervalArithmetic.mul I₁ J₁ ≤ IntervalArithmetic.mul I₂ J₂) ∧
    (∀ {I₁ I₂ Jinv : NonemptyInterval ℝ}, I₁ ≤ I₂ → inv? I₂ = some Jinv →
      ∃ Iinv, inv? I₁ = some Iinv ∧ Iinv ≤ Jinv) ∧
    (∀ {I₁ I₂ J₁ J₂ K₂ : NonemptyInterval ℝ}, I₁ ≤ I₂ → J₁ ≤ J₂ → div? I₂ J₂ = some K₂ →
      ∃ K₁, div? I₁ J₁ = some K₁ ∧ K₁ ≤ K₂) ∧
    (∀ {I₁ I₂ : NonemptyInterval ℝ}, I₁ ≤ I₂ → ∀ k : ℕ,
      IntervalArithmetic.pow I₁ k ≤ IntervalArithmetic.pow I₂ k) ∧
    (∀ (p : ℝ[X]) {I₁ I₂ : NonemptyInterval ℝ}, I₁ ≤ I₂ → polyEval p I₁ ≤ polyEval p I₂) ∧
    (∀ {I J : NonemptyInterval ℝ} {x y : ℝ}, x ∈ I → y ∈ J → x + y ∈ I + J) ∧
    (∀ {I : NonemptyInterval ℝ} {x : ℝ}, x ∈ I → -x ∈ -I) ∧
    (∀ {I J : NonemptyInterval ℝ} {x y : ℝ}, x ∈ I → y ∈ J → x - y ∈ I - J) ∧
    (∀ {I J : NonemptyInterval ℝ} {x y : ℝ}, x ∈ I → y ∈ J →
      x * y ∈ IntervalArithmetic.mul I J) ∧
    (∀ {I K : NonemptyInterval ℝ} {x : ℝ}, inv? I = some K → x ∈ I → x⁻¹ ∈ K) ∧
    (∀ {I J K : NonemptyInterval ℝ} {x y : ℝ}, div? I J = some K → x ∈ I → y ∈ J →
      x / y ∈ K) ∧
    (∀ {I : NonemptyInterval ℝ} {x : ℝ}, x ∈ I → ∀ k : ℕ, x ^ k ∈ IntervalArithmetic.pow I k) ∧
    (∀ (p : ℝ[X]) {I : NonemptyInterval ℝ} {x : ℝ}, x ∈ I → p.eval x ∈ polyEval p I) :=
  ⟨fun hI hJ ↦ IntervalArithmetic.add_mono hI hJ,
   fun hI ↦ IntervalArithmetic.neg_mono hI,
   fun hI hJ ↦ IntervalArithmetic.sub_mono hI hJ,
   fun hI hJ ↦ IntervalArithmetic.mul_mono hI hJ,
   fun hI hJinv ↦ inv?_mono hI hJinv,
   fun hI hJ hK₂ ↦ div?_mono hI hJ hK₂,
   fun hI k ↦ IntervalArithmetic.pow_mono hI k,
   fun p _ _ hI ↦ polyEval_mono p hI,
   fun hx hy ↦ ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩,
   fun hx ↦ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩,
   fun hx hy ↦ ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩,
   fun hx hy ↦ IntervalArithmetic.mul_mem_mul hx hy,
   fun hK hx ↦ mem_inv? hK hx,
   fun hK hx hy ↦ mem_div? hK hx hy,
   fun hx k ↦ IntervalArithmetic.pow_mem_pow hx k,
   fun p _ _ hx ↦ eval_mem_polyEval p hx⟩

private lemma length_foldl_polyEval_le (p : ℝ[X]) {M : ℝ} {I : NonemptyInterval ℝ}
    (hI : IntervalArithmetic.intervalNorm I ≤ M) :
    ∀ (l : List ℕ) (acc : NonemptyInterval ℝ),
      (l.foldl
        (fun a k ↦ a + IntervalArithmetic.smul (p.coeff k) (IntervalArithmetic.pow I k))
        acc).length ≤
        acc.length + ((l.map fun k ↦ |p.coeff k| * (k : ℝ) * M ^ (k - 1)).sum) * I.length
  | [], _ => by simp
  | k :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hpow : (IntervalArithmetic.pow I k).length ≤ (k : ℝ) * M ^ (k - 1) * I.length :=
      le_trans (IntervalArithmetic.length_pow_le I k) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (IntervalArithmetic.intervalNorm_nonneg I) hI _) (Nat.cast_nonneg k))
        I.length_nonneg)
    have hterm : (IntervalArithmetic.smul (p.coeff k) (IntervalArithmetic.pow I k)).length ≤
        |p.coeff k| * (k : ℝ) * M ^ (k - 1) * I.length := by
      rw [IntervalArithmetic.length_smul]
      calc |p.coeff k| * (IntervalArithmetic.pow I k).length
          ≤ |p.coeff k| * ((k : ℝ) * M ^ (k - 1) * I.length) :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = |p.coeff k| * (k : ℝ) * M ^ (k - 1) * I.length := by ring
    have ih := length_foldl_polyEval_le p hI l
      (acc + IntervalArithmetic.smul (p.coeff k) (IntervalArithmetic.pow I k))
    rw [_root_.NonemptyInterval.length_add] at ih
    linarith

/-- **Lipschitz width bound for polynomial interval extensions**: for any `p : ℝ[X]` and
`M : ℝ` with `IntervalArithmetic.intervalNorm I ≤ M`,
`(polyEval p I).length ≤
  (∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k| * k * M ^ (k - 1)) * I.length`. -/
theorem length_polyEval_le (p : ℝ[X]) {M : ℝ} {I : NonemptyInterval ℝ}
    (hI : IntervalArithmetic.intervalNorm I ≤ M) :
    (polyEval p I).length ≤
      (∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k| * (k : ℝ) * M ^ (k - 1)) * I.length := by
  rw [polyEval_def, ← list_sum_range_eq_finset_sum]
  simpa [_root_.NonemptyInterval.length_pure] using
    length_foldl_polyEval_le p hI (List.range (p.natDegree + 1)) (pure 0)

/-- **Univariate Polynomial Interval Newton Operator**:
`N(p, X) = pure m - (pure (p.eval m)) / F'(X)` with `m = midpoint X`, returning `none` if
`0 ∈ polyEval p.derivative X`. -/
noncomputable def polyNewtonStep (p : ℝ[X]) (X : NonemptyInterval ℝ) :
    Option (NonemptyInterval ℝ) :=
  (div? (pure (p.eval (midpoint X))) (polyEval p.derivative X)).map
    (fun q ↦ pure (midpoint X) - q)

/-- Definitional expansion of `PaperLib.NonemptyInterval.polyNewtonStep`. -/
theorem polyNewtonStep_def (p : ℝ[X]) (X : NonemptyInterval ℝ) :
    polyNewtonStep p X =
      (div? (pure (p.eval (midpoint X))) (polyEval p.derivative X)).map
        (fun q ↦ pure (midpoint X) - q) := by
  rfl

/-- When `0 ∉ polyEval p.derivative X`, `polyNewtonStep p X` returns
`some (mooreNewtonOp (fun x ↦ p.eval x) (polyEval p.derivative) X)`. -/
theorem polyNewtonStep_eq_some_mooreNewtonOp {p : ℝ[X]} {X : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ polyEval p.derivative X) :
    polyNewtonStep p X =
      some (mooreNewtonOp (fun x ↦ p.eval x) (polyEval p.derivative) X) := by
  have h0' : 0 < (polyEval p.derivative X).fst ∨ (polyEval p.derivative X).snd < 0 :=
    notMem_zero_iff.mp h0
  rw [polyNewtonStep_def, div?_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0' h), Option.map_some,
    mooreNewtonOp_eq_pure_midpoint_sub, scalarDivInterval_eq_divInterval_pure]

private lemma polyNewtonStep_eq_some_iff (p : ℝ[X]) (X N : NonemptyInterval ℝ) :
    polyNewtonStep p X = some N ↔ ∃ Q : NonemptyInterval ℝ,
      div? (pure (p.eval (midpoint X))) (polyEval p.derivative X) = some Q ∧
      N = pure (midpoint X) - Q := by
  simp [polyNewtonStep_def, eq_comm]

private lemma exists_poly_mvt_slope (p : ℝ[X]) {u v : ℝ} (huv : u < v) :
    ∃ ξ ∈ Set.Ioo u v, p.eval v - p.eval u = p.derivative.eval ξ * (v - u) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ p.eval t)
    (fun t ↦ p.derivative.eval t) huv p.continuous.continuousOn (fun x _ ↦ p.hasDerivAt x)
  exact ⟨ξ, hξ, (div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hslope.symm⟩

private lemma mvt_from_midpoint (p : ℝ[X]) (X : NonemptyInterval ℝ) :
    (∃ ξ₁ : ℝ, ξ₁ ∈ X ∧ p.eval (midpoint X) - p.eval X.fst =
      p.derivative.eval ξ₁ * (midpoint X - X.fst)) ∧
    (∃ ξ₂ : ℝ, ξ₂ ∈ X ∧ p.eval X.snd - p.eval (midpoint X) =
      p.derivative.eval ξ₂ * (X.snd - midpoint X)) := by
  set m := midpoint X
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne X.fst m with hlm | hlm
    · exact ⟨m, midpoint_mem X, by rw [hlm, sub_self, sub_self, mul_zero]⟩
    · obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_poly_mvt_slope p (lt_of_le_of_ne (midpoint_mem X).1 hlm)
      exact ⟨ξ₁, ⟨hξ₁.1.le, le_trans hξ₁.2.le (midpoint_mem X).2⟩, hslope₁⟩
  · rcases eq_or_ne m X.snd with hmh | hmh
    · exact ⟨m, midpoint_mem X, by rw [hmh, sub_self, sub_self, mul_zero]⟩
    · obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_poly_mvt_slope p (lt_of_le_of_ne (midpoint_mem X).2 hmh)
      exact ⟨ξ₂, ⟨le_trans (midpoint_mem X).1 hξ₂.1.le, hξ₂.2.le⟩, hslope₂⟩

/-- Mean-value enclosure: any root `r ∈ X` of `p` lies in `polyNewtonStep p X`. -/
theorem root_mem_polyNewtonStep {p : ℝ[X]} {X N : NonemptyInterval ℝ}
    (hN : polyNewtonStep p X = some N) {r : ℝ} (hXr : r ∈ X) (hr : p.eval r = 0) :
    r ∈ N := by
  obtain ⟨Q, hQ, rfl⟩ := (polyNewtonStep_eq_some_iff p X N).mp hN
  set m := midpoint X
  have hm : m ∈ X := midpoint_mem X
  have hmv_eq : ∃ ξ : ℝ, ξ ∈ X ∧ p.eval m = p.derivative.eval ξ * (m - r) := by
    rcases lt_trichotomy r m with hlt | rfl | hgt
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_poly_mvt_slope p hlt
      exact ⟨ξ, ⟨le_trans hXr.1 hξ_mem.1.le, le_trans hξ_mem.2.le hm.2⟩, by linarith⟩
    · exact ⟨m, hm, by rw [hr, sub_self, mul_zero]⟩
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_poly_mvt_slope p hgt
      exact ⟨ξ, ⟨le_trans hm.1 hξ_mem.1.le, le_trans hξ_mem.2.le hXr.2⟩, by linarith⟩
  obtain ⟨ξ, hXξ, hmv⟩ := hmv_eq
  have hdfξ : p.derivative.eval ξ ∈ polyEval p.derivative X := eval_mem_polyEval p.derivative hXξ
  obtain ⟨h0, _⟩ := (div?_eq_some_iff _ _ _).mp hQ
  have hdf_ne : p.derivative.eval ξ ≠ 0 := ne_zero_of_mem_of_notMem_zero h0 hdfξ
  have hq_mem : m - r ∈ Q := by
    have hdiv : p.eval m / p.derivative.eval ξ ∈ Q := mem_div? hQ (mem_pure_self _) hdfξ
    rwa [hmv, mul_comm, mul_div_cancel_right₀ _ hdf_ne] at hdiv
  have hsub_mem : m - (m - r) ∈ pure m - Q :=
    ⟨sub_le_sub (mem_pure_self m).1 hq_mem.2, sub_le_sub (mem_pure_self m).2 hq_mem.1⟩
  simpa [show m - (m - r) = r by ring] using hsub_mem

/-- **Interval Newton Contraction & Unique Root Theorem**:
if `polyNewtonStep p X = some N` and `N ≤ X` (i.e. `N ⊆ X`), then `p` has a unique root `r ∈ X`,
every root `r ∈ X` belongs to `N`, and the interval length satisfies
`N.length ≤ Qinv.length * |p.eval (midpoint X)|`. -/
theorem polyNewton_uniqueRoot {p : ℝ[X]} {X N : NonemptyInterval ℝ}
    (hN : polyNewtonStep p X = some N) (hsub : N ≤ X) :
    (∃! r : ℝ, r ∈ X ∧ p.eval r = 0) ∧ (∀ r : ℝ, r ∈ X → p.eval r = 0 → r ∈ N) ∧
      ∃ Qinv : NonemptyInterval ℝ, inv? (polyEval p.derivative X) = some Qinv ∧
        N.length ≤ Qinv.length * |p.eval (midpoint X)| := by
  obtain ⟨Q, hQ, rfl⟩ := (polyNewtonStep_eq_some_iff p X N).mp hN
  obtain ⟨h0, rfl⟩ := (div?_eq_some_iff _ _ _).mp hQ
  set m := midpoint X
  set df := polyEval p.derivative X
  set Qinv := invInterval df
  have hQinv : inv? df = some Qinv := (inv?_eq_some_iff df Qinv).mpr ⟨h0, rfl⟩
  have hdf_ne : ∀ x : ℝ, x ∈ X → p.derivative.eval x ≠ 0 := fun x hx ↦
    ne_zero_of_mem_of_notMem_zero h0 (eval_mem_polyEval p.derivative hx)
  have huniq : ∀ r₁ r₂ : ℝ, r₁ ∈ X → p.eval r₁ = 0 → r₂ ∈ X → p.eval r₂ = 0 → r₁ = r₂ := by
    intro r₁ r₂ hr₁ h1 hr₂ h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_poly_mvt_slope p hlt
      rw [h1, h2, sub_self] at hξ_eq
      rcases mul_eq_zero.mp hξ_eq.symm with hd | hsub0
      · exact hdf_ne ξ ⟨le_trans hr₁.1 hξ_mem.1.le, le_trans hξ_mem.2.le hr₂.2⟩ hd
      · exact hlt.ne (sub_eq_zero.mp hsub0).symm
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_poly_mvt_slope p hgt
      rw [h1, h2, sub_self] at hξ_eq
      rcases mul_eq_zero.mp hξ_eq.symm with hd | hsub0
      · exact hdf_ne ξ ⟨le_trans hr₂.1 hξ_mem.1.le, le_trans hξ_mem.2.le hr₁.2⟩ hd
      · exact hgt.ne (sub_eq_zero.mp hsub0).symm
  have hex : ∃ r : ℝ, r ∈ X ∧ p.eval r = 0 := by
    have hsign : 0 < df.fst ∨ df.snd < 0 := notMem_zero_iff.mp h0
    have hN_lo : X.fst ≤ (pure m - divInterval (pure (p.eval m)) df).fst := hsub.1
    have hN_hi : (pure m - divInterval (pure (p.eval m)) df).snd ≤ X.snd := hsub.2
    rw [divInterval_def, pure_mul] at hN_lo hN_hi
    simp only [fst_sub, snd_sub, pure_fst, pure_snd, fst_smul, snd_smul] at hN_lo hN_hi
    obtain ⟨⟨ξ₁, hξ₁, hmv₁⟩, ⟨ξ₂, hξ₂, hmv₂⟩⟩ := mvt_from_midpoint p X
    have hQ₁ : (p.derivative.eval ξ₁)⁻¹ ∈ Qinv :=
      inv_mem_invInterval h0 (eval_mem_polyEval p.derivative hξ₁)
    have hQ₂ : (p.derivative.eval ξ₂)⁻¹ ∈ Qinv :=
      inv_mem_invInterval h0 (eval_mem_polyEval p.derivative hξ₂)
    have hupp : p.eval m * (p.derivative.eval ξ₁)⁻¹ ≤ m - X.fst := by
      have hmax : p.eval m * (p.derivative.eval ξ₁)⁻¹ ≤
          max (p.eval m * Qinv.fst) (p.eval m * Qinv.snd) := by
        rcases le_total 0 (p.eval m) with hp | hp
        · exact le_trans (mul_le_mul_of_nonneg_left hQ₁.2 hp) (le_max_right _ _)
        · exact le_trans (mul_le_mul_of_nonpos_left hQ₁.1 hp) (le_max_left _ _)
      linarith
    have hlow : -(X.snd - m) ≤ p.eval m * (p.derivative.eval ξ₂)⁻¹ := by
      have hmin : min (p.eval m * Qinv.fst) (p.eval m * Qinv.snd) ≤
          p.eval m * (p.derivative.eval ξ₂)⁻¹ := by
        rcases le_total 0 (p.eval m) with hp | hp
        · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hQ₂.1 hp)
        · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hQ₂.2 hp)
      linarith
    rcases hsign with hpos | hneg
    · have hd1 : 0 < p.derivative.eval ξ₁ :=
        lt_of_lt_of_le hpos (eval_mem_polyEval p.derivative hξ₁).1
      have hd2 : 0 < p.derivative.eval ξ₂ :=
        lt_of_lt_of_le hpos (eval_mem_polyEval p.derivative hξ₂).1
      have h1 : p.eval m ≤ (m - X.fst) * p.derivative.eval ξ₁ := by
        rw [← div_le_iff₀ hd1, div_eq_mul_inv]; exact hupp
      have h2 : -(X.snd - m) * p.derivative.eval ξ₂ ≤ p.eval m := by
        rw [← le_div_iff₀ hd2, div_eq_mul_inv]; exact hlow
      exact intermediate_value_Icc X.fst_le_snd p.continuous.continuousOn ⟨by linarith, by linarith⟩
    · have hd1 : p.derivative.eval ξ₁ < 0 :=
        lt_of_le_of_lt (eval_mem_polyEval p.derivative hξ₁).2 hneg
      have hd2 : p.derivative.eval ξ₂ < 0 :=
        lt_of_le_of_lt (eval_mem_polyEval p.derivative hξ₂).2 hneg
      have h1 : p.eval m ≤ -(X.snd - m) * p.derivative.eval ξ₂ := by
        rw [← le_div_iff_of_neg hd2, div_eq_mul_inv]; exact hlow
      have h2 : (m - X.fst) * p.derivative.eval ξ₁ ≤ p.eval m := by
        rw [← div_le_iff_of_neg hd1, div_eq_mul_inv]; exact hupp
      exact intermediate_value_Icc' X.fst_le_snd p.continuous.continuousOn
        ⟨by linarith, by linarith⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := hex
  refine ⟨⟨r, ⟨hr_mem, hr_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦ huniq r' r hr'_mem hr'_eq hr_mem hr_eq⟩,
    fun r' hr'_mem hr'_eq ↦ root_mem_polyNewtonStep hN hr'_mem hr'_eq, Qinv, hQinv, ?_⟩
  rw [_root_.NonemptyInterval.length_sub, _root_.NonemptyInterval.length_pure, zero_add,
    divInterval_def, mul_eq_intervalArithmetic_mul]
  have hmul_w := IntervalArithmetic.length_mul_le (pure (p.eval m)) Qinv
  rw [_root_.NonemptyInterval.length_pure, zero_mul, zero_add, IntervalArithmetic.intervalNorm_pure,
    mul_comm] at hmul_w
  exact hmul_w

end PaperLib.NonemptyInterval

/-! ### 2. Kaucher Generalized Directed Intervals (`KaucherInterval`, `KaucherRealInterval`) -/

namespace PaperLib.IntervalArithmetic

/-- A generalized (directed) Kaucher interval `[lo, hi]` over `α`, without requiring `lo ≤ hi`. -/
@[ext] structure KaucherInterval (α : Type*) where
  /-- Lower endpoint (not required to satisfy `lo ≤ hi`). -/
  lo : α
  /-- Upper endpoint (not required to satisfy `lo ≤ hi`). -/
  hi : α
  deriving DecidableEq, Repr

/-- Directed Kaucher generalized real intervals `[lo, hi]` with arbitrary endpoints `lo, hi : ℝ`. -/
abbrev KaucherRealInterval := KaucherInterval ℝ

namespace KaucherInterval

section Basic
variable {α : Type*}

/-- Dual conjugation `dual [a, b] = [b, a]` exchanging proper and improper Kaucher intervals. -/
@[expose] def dual (I : KaucherInterval α) : KaucherInterval α := ⟨I.hi, I.lo⟩

/-- Definitional expansion of `PaperLib.IntervalArithmetic.KaucherInterval.dual`. -/
theorem dual_def (I : KaucherInterval α) : I.dual = ⟨I.hi, I.lo⟩ := rfl

/-- Lower endpoint of `I.dual`. -/
@[simp, grind =] theorem dual_lo (I : KaucherInterval α) : I.dual.lo = I.hi := rfl

/-- Upper endpoint of `I.dual`. -/
@[simp, grind =] theorem dual_hi (I : KaucherInterval α) : I.dual.hi = I.lo := rfl

/-- Dual conjugation is an involution. -/
@[simp, grind =] theorem dual_dual (I : KaucherInterval α) : I.dual.dual = I := by ext <;> rfl

/-- Point Kaucher interval `[x, x]`. -/
@[expose] def singleton (x : α) : KaucherInterval α := ⟨x, x⟩

/-- Lower endpoint of `singleton x`. -/
@[simp, grind =] theorem singleton_lo (x : α) : (singleton x).lo = x := rfl

/-- Upper endpoint of `singleton x`. -/
@[simp, grind =] theorem singleton_hi (x : α) : (singleton x).hi = x := rfl

/-- Point Kaucher intervals are fixed by dual conjugation. -/
@[simp, grind =] theorem dual_singleton (x : α) : (singleton x).dual = singleton x := rfl
end Basic

section Order
variable {α : Type*} [LE α]

/-- Properness predicate: `I` is proper iff `I.lo ≤ I.hi`. -/
@[expose] def IsProper (I : KaucherInterval α) : Prop := I.lo ≤ I.hi

/-- Definitional expansion of `PaperLib.IntervalArithmetic.KaucherInterval.IsProper`. -/
theorem isProper_def (I : KaucherInterval α) : I.IsProper ↔ I.lo ≤ I.hi := Iff.rfl

/-- Properness of a constructed Kaucher interval. -/
@[simp, grind =] theorem isProper_mk (lo hi : α) :
    (KaucherInterval.mk lo hi).IsProper ↔ lo ≤ hi := Iff.rfl

/-- Improperness predicate: `I` is improper iff `I.hi ≤ I.lo`. -/
@[expose] def IsImproper (I : KaucherInterval α) : Prop := I.hi ≤ I.lo

/-- Definitional expansion of `PaperLib.IntervalArithmetic.KaucherInterval.IsImproper`. -/
theorem isImproper_def (I : KaucherInterval α) : I.IsImproper ↔ I.hi ≤ I.lo := Iff.rfl

/-- `I.dual` is improper iff `I` is proper. -/
@[simp, grind =] theorem isImproper_dual_iff (I : KaucherInterval α) :
    I.dual.IsImproper ↔ I.IsProper := Iff.rfl

/-- `I.dual` is proper iff `I` is improper. -/
@[simp, grind =] theorem isProper_dual_iff (I : KaucherInterval α) :
    I.dual.IsProper ↔ I.IsImproper := Iff.rfl

/-- Kaucher generalized inclusion order: `[a, b] ≤ [c, d]` iff `c ≤ a ∧ b ≤ d`. -/
@[expose] def leKaucher (I J : KaucherInterval α) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

/-- Inclusion `LE` instance on `KaucherInterval α`. -/
instance instLE : LE (KaucherInterval α) where le := leKaucher

/-- Endpoint characterization of Kaucher inclusion order. -/
theorem le_def (I J : KaucherInterval α) : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

/-- Inclusion order on constructed Kaucher intervals. -/
@[grind =] theorem le_mk_iff (a b c d : α) :
    KaucherInterval.mk a b ≤ KaucherInterval.mk c d ↔ c ≤ a ∧ b ≤ d := Iff.rfl

/-- Dual conjugation reverses the Kaucher inclusion order. -/
theorem dual_le_dual_iff (I J : KaucherInterval α) : I.dual ≤ J.dual ↔ J ≤ I := by
  simp only [le_def, dual_lo, dual_hi]
  exact and_comm
end Order

section PartialOrder
variable {α : Type*} [PartialOrder α]

/-- Partial-order instance on `KaucherInterval α` under generalized inclusion. -/
instance instPartialOrder : PartialOrder (KaucherInterval α) where
  le := leKaucher
  le_refl I := ⟨_root_.le_refl I.lo, _root_.le_refl I.hi⟩
  le_trans _ _ _ hIJ hJK := ⟨_root_.le_trans hJK.1 hIJ.1, _root_.le_trans hIJ.2 hJK.2⟩
  le_antisymm _ _ hIJ hJI :=
    KaucherInterval.ext (_root_.le_antisymm hJI.1 hIJ.1) (_root_.le_antisymm hIJ.2 hJI.2)

/-- A Kaucher interval is proper iff `I.dual ≤ I`. -/
theorem isProper_iff_dual_le (I : KaucherInterval α) : I.IsProper ↔ I.dual ≤ I := by
  simp only [isProper_def, le_def, dual_lo, dual_hi, and_self]

/-- A Kaucher interval is improper iff `I ≤ I.dual`. -/
theorem isImproper_iff_le_dual (I : KaucherInterval α) : I.IsImproper ↔ I ≤ I.dual := by
  simp only [isImproper_def, le_def, dual_lo, dual_hi, and_self]
end PartialOrder

section Lattice
variable {α : Type*} [LinearOrder α]

/-- Lattice meet `[max a c, min b d]` in Kaucher arithmetic. -/
@[expose] def meet (I J : KaucherInterval α) : KaucherInterval α := ⟨max I.lo J.lo, min I.hi J.hi⟩

/-- Lattice join `[min a c, max b d]` in Kaucher arithmetic. -/
@[expose] def join (I J : KaucherInterval α) : KaucherInterval α := ⟨min I.lo J.lo, max I.hi J.hi⟩

/-- Lower endpoint of `I.meet J`. -/
@[simp, grind =] theorem meet_lo (I J : KaucherInterval α) : (I.meet J).lo = max I.lo J.lo := rfl

/-- Upper endpoint of `I.meet J`. -/
@[simp, grind =] theorem meet_hi (I J : KaucherInterval α) : (I.meet J).hi = min I.hi J.hi := rfl

/-- Lower endpoint of `I.join J`. -/
@[simp, grind =] theorem join_lo (I J : KaucherInterval α) : (I.join J).lo = min I.lo J.lo := rfl

/-- Upper endpoint of `I.join J`. -/
@[simp, grind =] theorem join_hi (I J : KaucherInterval α) : (I.join J).hi = max I.hi J.hi := rfl

/-- `I.meet J ≤ I`. -/
theorem meet_le_left (I J : KaucherInterval α) : I.meet J ≤ I := ⟨le_max_left _ _, min_le_left _ _⟩

/-- `I.meet J ≤ J`. -/
theorem meet_le_right (I J : KaucherInterval α) : I.meet J ≤ J :=
  ⟨le_max_right _ _, min_le_right _ _⟩

/-- Universal property of `PaperLib.IntervalArithmetic.KaucherInterval.meet`. -/
theorem le_meet {I J K : KaucherInterval α} (hI : K ≤ I) (hJ : K ≤ J) : K ≤ I.meet J :=
  ⟨max_le hI.1 hJ.1, le_min hI.2 hJ.2⟩

/-- `I ≤ I.join J`. -/
theorem left_le_join (I J : KaucherInterval α) : I ≤ I.join J := ⟨min_le_left _ _, le_max_left _ _⟩

/-- `J ≤ I.join J`. -/
theorem right_le_join (I J : KaucherInterval α) : J ≤ I.join J :=
  ⟨min_le_right _ _, le_max_right _ _⟩

/-- Universal property of `PaperLib.IntervalArithmetic.KaucherInterval.join`. -/
theorem join_le {I J K : KaucherInterval α} (hI : I ≤ K) (hJ : J ≤ K) : I.join J ≤ K :=
  ⟨le_min hI.1 hJ.1, max_le hI.2 hJ.2⟩

/-- Dual conjugation sends meet to join. -/
@[simp, grind =] theorem dual_meet (I J : KaucherInterval α) :
    (I.meet J).dual = I.dual.join J.dual := by ext <;> simp

/-- Dual conjugation sends join to meet. -/
@[simp, grind =] theorem dual_join (I J : KaucherInterval α) :
    (I.join J).dual = I.dual.meet J.dual := by ext <;> simp
end Lattice

section AddCommGroup
variable {α : Type*} [AddCommGroup α]

/-- Kaucher interval addition `[a, b] + [c, d] = [a + c, b + d]`. -/
@[expose] def add (I J : KaucherInterval α) : KaucherInterval α := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- Kaucher additive group inverse `opp [a, b] = [-a, -b]`. -/
@[expose] def opp (I : KaucherInterval α) : KaucherInterval α := ⟨-I.lo, -I.hi⟩

/-- Moore negation on Kaucher intervals `[-b, -a] = (opp I).dual`. -/
@[expose] def mooreNeg (I : KaucherInterval α) : KaucherInterval α := ⟨-I.hi, -I.lo⟩

/-- Kaucher inner subtraction `[a - c, b - d]`. -/
@[expose] def subInner (I J : KaucherInterval α) : KaucherInterval α := ⟨I.lo - J.lo, I.hi - J.hi⟩

/-- Moore outer subtraction on Kaucher intervals `[a - d, b - c]`. -/
@[expose] def subMoore (I J : KaucherInterval α) : KaucherInterval α := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- Zero Kaucher interval `[0, 0]`. -/
instance instZero : Zero (KaucherInterval α) where zero := ⟨0, 0⟩

/-- Additive operation on `KaucherInterval α`. -/
instance instAdd : Add (KaucherInterval α) where add := add

/-- Additive group inverse on `KaucherInterval α`. -/
instance instNeg : Neg (KaucherInterval α) where neg := opp

/-- Inner subtraction on `KaucherInterval α`. -/
instance instSub : Sub (KaucherInterval α) where sub := subInner

/-- Lower endpoint of `0 : KaucherInterval α`. -/
@[simp, grind =] theorem zero_lo : (0 : KaucherInterval α).lo = 0 := rfl

/-- Upper endpoint of `0 : KaucherInterval α`. -/
@[simp, grind =] theorem zero_hi : (0 : KaucherInterval α).hi = 0 := rfl

/-- Lower endpoint of `I + J`. -/
@[simp, grind =] theorem add_lo (I J : KaucherInterval α) : (I + J).lo = I.lo + J.lo := rfl

/-- Upper endpoint of `I + J`. -/
@[simp, grind =] theorem add_hi (I J : KaucherInterval α) : (I + J).hi = I.hi + J.hi := rfl

/-- Lower endpoint of `-I`. -/
@[simp, grind =] theorem neg_lo (I : KaucherInterval α) : (-I).lo = -I.lo := rfl

/-- Upper endpoint of `-I`. -/
@[simp, grind =] theorem neg_hi (I : KaucherInterval α) : (-I).hi = -I.hi := rfl

/-- Lower endpoint of `I.mooreNeg`. -/
@[simp, grind =] theorem mooreNeg_lo (I : KaucherInterval α) : I.mooreNeg.lo = -I.hi := rfl

/-- Upper endpoint of `I.mooreNeg`. -/
@[simp, grind =] theorem mooreNeg_hi (I : KaucherInterval α) : I.mooreNeg.hi = -I.lo := rfl

/-- Lower endpoint of `I - J`. -/
@[simp, grind =] theorem sub_lo (I J : KaucherInterval α) : (I - J).lo = I.lo - J.lo := rfl

/-- Upper endpoint of `I - J`. -/
@[simp, grind =] theorem sub_hi (I J : KaucherInterval α) : (I - J).hi = I.hi - J.hi := rfl

/-- Moore negation equals the dual of the Kaucher additive inverse. -/
theorem mooreNeg_eq_opp_dual (I : KaucherInterval α) : I.mooreNeg = (-I).dual := rfl

/-- Commutativity of Kaucher interval addition. -/
theorem add_comm (I J : KaucherInterval α) : I + J = J + I := by ext <;> simp [_root_.add_comm]

/-- Associativity of Kaucher interval addition. -/
theorem add_assoc (I J K : KaucherInterval α) : I + J + K = I + (J + K) := by
  ext <;> simp [_root_.add_assoc]

/-- Left identity of Kaucher interval addition. -/
theorem zero_add (I : KaucherInterval α) : 0 + I = I := by ext <;> simp

/-- Right identity of Kaucher interval addition. -/
theorem add_zero (I : KaucherInterval α) : I + 0 = I := by ext <;> simp

/-- **Kaucher addition group inverse law**: `I + (-I) = 0` for all generalized intervals `I`. -/
@[grind =] theorem add_neg_cancel (I : KaucherInterval α) : I + -I = 0 := by ext <;> simp

/-- Inner subtraction equals addition of the Kaucher additive inverse. -/
theorem sub_eq_add_neg (I J : KaucherInterval α) : I - J = I + -J := by
  ext <;> simp [_root_.sub_eq_add_neg]

/-- `AddCommGroup` instance on `KaucherInterval α`. -/
instance instAddCommGroup : AddCommGroup (KaucherInterval α) where
  add := (· + ·); add_assoc := add_assoc; zero := 0; zero_add := zero_add; add_zero := add_zero
  neg := (-·); sub := (· - ·); sub_eq_add_neg := sub_eq_add_neg
  neg_add_cancel I := by rw [add_comm, add_neg_cancel]
  add_comm := add_comm; nsmul := nsmulRec; zsmul := zsmulRec

/-- Dual conjugation commutes with Kaucher interval addition. -/
@[simp, grind =] theorem dual_add (I J : KaucherInterval α) :
    (I + J).dual = I.dual + J.dual := rfl

/-- Directed width `I.hi - I.lo`. -/
@[expose] def width (I : KaucherInterval α) : α := I.hi - I.lo

/-- Definitional expansion of `PaperLib.IntervalArithmetic.KaucherInterval.width`. -/
theorem width_def (I : KaucherInterval α) : I.width = I.hi - I.lo := rfl

/-- Dual conjugation negates directed width. -/
@[simp, grind =] theorem width_dual (I : KaucherInterval α) : I.dual.width = -I.width := by
  simp only [width_def, dual_lo, dual_hi, neg_sub]

/-- **Kaucher inner-difference cancellation**: `I + (J - I) = J` in any additive commutative
group. -/
theorem add_sub_cancel_kaucher (I J : KaucherInterval α) : I + (J - I) = J :=
  add_sub_cancel I J
end AddCommGroup

section OrderedAddCommGroup
variable {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]

/-- Properness is equivalent to nonnegative directed width. -/
theorem isProper_iff_zero_le_width (I : KaucherInterval α) : I.IsProper ↔ 0 ≤ I.width := by
  rw [isProper_def, width_def, sub_nonneg]

/-- Improperness is equivalent to nonpositive directed width. -/
theorem isImproper_iff_width_le_zero (I : KaucherInterval α) : I.IsImproper ↔ I.width ≤ 0 := by
  rw [isImproper_def, width_def, sub_nonpos]

/-- **Properness of Kaucher inner difference**: `J - I` is proper if and only if
`I.width ≤ J.width`. -/
theorem isProper_sub_iff (I J : KaucherInterval α) : (J - I).IsProper ↔ I.width ≤ J.width := by
  rw [isProper_iff_zero_le_width, width_def, sub_lo, sub_hi, width_def, width_def,
    show J.hi - I.hi - (J.lo - I.lo) = J.hi - J.lo - (I.hi - I.lo) by abel, sub_nonneg]

/-- Kaucher addition is monotone in both arguments with respect to generalized inclusion. -/
theorem add_le_add {I₁ I₂ J₁ J₂ : KaucherInterval α} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ + J₁ ≤ I₂ + J₂ := by
  rw [le_def] at hI hJ ⊢
  exact ⟨_root_.add_le_add hI.1 hJ.1, _root_.add_le_add hI.2 hJ.2⟩

/-- Moore negation is monotone with respect to generalized inclusion. -/
theorem mooreNeg_le_mooreNeg {I₁ I₂ : KaucherInterval α} (hI : I₁ ≤ I₂) :
    I₁.mooreNeg ≤ I₂.mooreNeg := by
  rw [le_def] at hI ⊢
  exact ⟨neg_le_neg hI.2, neg_le_neg hI.1⟩
end OrderedAddCommGroup

section MooreCompatibility

/-- Canonical embedding of a proper `NonemptyInterval α` into `KaucherInterval α`. -/
@[expose] def ofNonemptyInterval {α : Type*} [LE α] (I : NonemptyInterval α) : KaucherInterval α :=
  ⟨I.fst, I.snd⟩

/-- Lower endpoint of `ofNonemptyInterval I`. -/
@[simp, grind =] theorem ofNonemptyInterval_lo {α : Type*} [LE α] (I : NonemptyInterval α) :
    (ofNonemptyInterval I).lo = I.fst := rfl

/-- Upper endpoint of `ofNonemptyInterval I`. -/
@[simp, grind =] theorem ofNonemptyInterval_hi {α : Type*} [LE α] (I : NonemptyInterval α) :
    (ofNonemptyInterval I).hi = I.snd := rfl

/-- Every embedded `NonemptyInterval` is proper. -/
@[simp] theorem isProper_ofNonemptyInterval {α : Type*} [LE α] (I : NonemptyInterval α) :
    (ofNonemptyInterval I).IsProper := I.fst_le_snd

/-- Convert a `KaucherInterval α` back to a `NonemptyInterval α` when proper. -/
def toNonemptyInterval? {α : Type*} [LE α] [DecidableLE α] (I : KaucherInterval α) :
    Option (NonemptyInterval α) :=
  if h : I.lo ≤ I.hi then some ⟨(I.lo, I.hi), h⟩ else none

/-- Definitional expansion of `PaperLib.IntervalArithmetic.KaucherInterval.toNonemptyInterval?`. -/
theorem toNonemptyInterval?_def {α : Type*} [LE α] [DecidableLE α] (I : KaucherInterval α) :
    I.toNonemptyInterval? = if h : I.lo ≤ I.hi then some ⟨(I.lo, I.hi), h⟩ else none := by
  rfl

/-- Retraction law for `toNonemptyInterval?` on `ofNonemptyInterval`. -/
theorem toNonemptyInterval?_ofNonemptyInterval {α : Type*} [LE α] [DecidableLE α]
    (I : NonemptyInterval α) :
    (ofNonemptyInterval I).toNonemptyInterval? = some I := by
  rw [toNonemptyInterval?_def]
  split_ifs with h
  · rfl
  · exact absurd I.fst_le_snd h

/-- `I.toNonemptyInterval? = some J` holds iff `I = ofNonemptyInterval J`. -/
theorem toNonemptyInterval?_eq_some_iff {α : Type*} [LE α] [DecidableLE α]
    (I : KaucherInterval α) (J : NonemptyInterval α) :
    I.toNonemptyInterval? = some J ↔ I = ofNonemptyInterval J := by
  rw [toNonemptyInterval?_def]
  split_ifs with h
  · exact ⟨fun hJ ↦ by obtain rfl := Option.some.inj hJ; rfl, fun hIJ ↦ by subst hIJ; rfl⟩
  · exact ⟨fun h0 ↦ by simp at h0, fun hIJ ↦ by subst hIJ; exact absurd J.fst_le_snd h⟩

/-- `ofNonemptyInterval` is an order embedding. -/
@[simp, grind =] theorem ofNonemptyInterval_le_ofNonemptyInterval_iff {α : Type*} [LE α]
    (I J : NonemptyInterval α) :
    ofNonemptyInterval I ≤ ofNonemptyInterval J ↔ I ≤ J := Iff.rfl

/-- `ofNonemptyInterval` preserves Minkowski interval addition. -/
@[simp, grind =] theorem ofNonemptyInterval_add {α : Type*} [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] (I J : NonemptyInterval α) :
    ofNonemptyInterval (I + J) = ofNonemptyInterval I + ofNonemptyInterval J := rfl

/-- `ofNonemptyInterval` maps interval negation to Moore negation `mooreNeg`. -/
@[simp, grind =] theorem ofNonemptyInterval_neg {α : Type*} [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] (I : NonemptyInterval α) :
    ofNonemptyInterval (-I) = (ofNonemptyInterval I).mooreNeg := rfl

/-- `ofNonemptyInterval` maps the interval convex hull `I ⊔ J` to the Kaucher join. -/
@[simp, grind =] theorem ofNonemptyInterval_sup {α : Type*} [LinearOrder α]
    (I J : NonemptyInterval α) :
    ofNonemptyInterval (I ⊔ J) = (ofNonemptyInterval I).join (ofNonemptyInterval J) := rfl

/-- When `interOption I J = some K`, `ofNonemptyInterval K` equals the Kaucher meet. -/
theorem ofNonemptyInterval_interOption_eq {α : Type*} [LinearOrder α] {I J K : NonemptyInterval α}
    (hK : PaperLib.NonemptyInterval.interOption I J = some K) :
    ofNonemptyInterval K = (ofNonemptyInterval I).meet (ofNonemptyInterval J) := by
  obtain ⟨_, hlo, hhi⟩ := (PaperLib.NonemptyInterval.interOption_eq_some_iff I J K).mp hK
  ext <;> simp [hlo, hhi]

end MooreCompatibility

end KaucherInterval

end PaperLib.IntervalArithmetic

/-! ### 3. Descartes' Rule of Signs, Budan–Fourier, Sturm, and Cauchy–Fujiwara -/

namespace PaperLib.Polynomial

/-- **Descartes' Rule of Signs (parity and upper bound for positive and negative roots)**:
over any ordered real closed field `R` (in particular `ℝ`) and for every polynomial `p : R[X]`:
1. `p.roots.countP (0 < ·) ≤ p.signVariations`,
2. `∃ k : ℕ, p.roots.countP (0 < ·) + 2 * k = p.signVariations`,
3. `p.roots.countP (· < 0) ≤ (p.comp (-X)).signVariations`, and
4. `∃ k : ℕ, p.roots.countP (· < 0) + 2 * k = (p.comp (-X)).signVariations`. -/
theorem descartesRuleOfSigns_parityBound {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (p : R[X]) :
    p.roots.countP (0 < ·) ≤ p.signVariations ∧
      (∃ k : ℕ, p.roots.countP (0 < ·) + 2 * k = p.signVariations) ∧
      p.roots.countP (· < 0) ≤ (p.comp (-X)).signVariations ∧
      (∃ k : ℕ, p.roots.countP (· < 0) + 2 * k = (p.comp (-X)).signVariations) := by
  obtain ⟨hpos_le, k, hk⟩ := _root_.Polynomial.descartes_rule_of_signs p
  obtain ⟨hneg_le, k', hk'⟩ := _root_.Polynomial.descartes_rule_of_signs_neg p
  exact ⟨hpos_le, ⟨k, by omega⟩, hneg_le, ⟨k', by omega⟩⟩

private lemma signVariationsAt_derivList_le_of_lt {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {f : R[X]} (hf : f ≠ 0) {a b : R} (hab : a < b) :
    TauCeti.Sturm.signVariationsAt (derivList f) b ≤
      TauCeti.Sturm.signVariationsAt (derivList f) a := by
  classical
  let cs := derivList f
  have hne : ∀ q ∈ cs, q ≠ 0 := fun q hq ↦ ne_zero_of_mem_derivList hf hq
  let S : Finset R := cs.toFinset.biUnion fun q ↦ q.roots.toFinset
  have hS (x : R) : x ∈ S ↔ ∃ q ∈ cs, q.eval x = 0 := by
    simp only [S, Finset.mem_biUnion, List.mem_toFinset, Multiset.mem_toFinset]
    exact ⟨fun ⟨q, hq, h⟩ ↦ ⟨q, hq, (mem_roots (hne q hq)).mp h⟩,
      fun ⟨q, hq, h⟩ ↦ ⟨q, hq, (mem_roots (hne q hq)).mpr h⟩⟩
  obtain ⟨ua, haua, hua⟩ := cs.exists_signs_right a
  obtain ⟨ub, hbub, hub⟩ := cs.exists_signs_right b
  obtain ⟨a', haa', ha'min⟩ := exists_between (lt_min haua hab)
  obtain ⟨b', hbb', hb'u⟩ := exists_between hbub
  have ha'S : a' ∉ S := fun h ↦ by
    obtain ⟨q, hq, hqz⟩ := (hS a').mp h
    exact eval_ne_zero_of_sign_eq_derivSignRight (hne q hq)
      (hua q hq a' ⟨haa', ha'min.trans_le (min_le_left _ _)⟩) hqz
  have hb'S : b' ∉ S := fun h ↦ by
    obtain ⟨q, hq, hqz⟩ := (hS b').mp h
    exact eval_ne_zero_of_sign_eq_derivSignRight (hne q hq) (hub q hq b' ⟨hbb', hb'u⟩) hqz
  have hjump := Finset.sum_jumps S (fun x ↦ (TauCeti.Sturm.signVariationsAt cs x : ℤ))
    (fun x ↦ (TauCeti.Sturm.signVariationsLeft cs x : ℤ) -
      (TauCeti.Sturm.signVariationsRight cs x : ℤ))
    (fun c d _ _ hcd hno ↦ congrArg Nat.cast <| TauCeti.Sturm.signVariationsAt_const cs hcd.le
      fun q hq x hx hqx ↦ hno x ((hS x).mpr ⟨q, hq, hqx⟩) hx)
    (fun c r d _ _ hcr hrd _ hsingle ↦ by
      rw [TauCeti.Sturm.signVariationsAt_eq_left fun q hq ↦ (q.signs_at_isolated_point hcr hrd
            fun x hx hxr hqx ↦ hxr (hsingle x ((hS x).mpr ⟨q, hq, hqx⟩) hx)).1,
          TauCeti.Sturm.signVariationsAt_eq_right fun q hq ↦ (q.signs_at_isolated_point hcr hrd
            fun x hx hxr hqx ↦ hxr (hsingle x ((hS x).mpr ⟨q, hq, hqx⟩) hx)).2])
    ((ha'min.trans_le (min_le_right _ _)).trans hbb') ha'S hb'S
  rw [TauCeti.Sturm.signVariationsAt_eq_right fun q hq ↦
        hua q hq a' ⟨haa', ha'min.trans_le (min_le_left _ _)⟩,
      signVariationsRight_derivList hf a,
      TauCeti.Sturm.signVariationsAt_eq_right fun q hq ↦ hub q hq b' ⟨hbb', hb'u⟩,
      signVariationsRight_derivList hf b] at hjump
  have hnonneg : (0 : ℤ) ≤ (TauCeti.Sturm.signVariationsAt cs a : ℤ) -
      (TauCeti.Sturm.signVariationsAt cs b : ℤ) :=
    hjump ▸ Finset.sum_nonneg fun x _ ↦ by
      have hR := signVariationsRight_derivList hf x
      have hL := signVariationsAt_derivList_add_rootMultiplicity_le_left hf x
      dsimp only [cs]; omega
  dsimp only [cs] at hnonneg; omega

/-- **Budan–Fourier Theorem**: over any ordered real closed field `R`, for any `p : R[X]` and
`a ≤ b`, the derivative sign-variation count `TauCeti.Sturm.signVariationsAt (derivList p)` is
antitone, the number of roots of `p` in `(a, b]` (counted with multiplicity) is at most
`TauCeti.Sturm.signVariationsAt (derivList p) a - TauCeti.Sturm.signVariationsAt (derivList p) b`,
and the deficit is even. -/
theorem budanFourier_rootCountBound {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (p : R[X]) {a b : R} (hab : a ≤ b) :
    TauCeti.Sturm.signVariationsAt (derivList p) b ≤
        TauCeti.Sturm.signVariationsAt (derivList p) a ∧
      p.roots.countP (fun r ↦ a < r ∧ r ≤ b) ≤
        TauCeti.Sturm.signVariationsAt (derivList p) a -
          TauCeti.Sturm.signVariationsAt (derivList p) b ∧
      ∃ k : ℕ, p.roots.countP (fun r ↦ a < r ∧ r ≤ b) + 2 * k =
        TauCeti.Sturm.signVariationsAt (derivList p) a -
          TauCeti.Sturm.signVariationsAt (derivList p) b := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [derivList_zero, TauCeti.Sturm.signVariationsAt_def]
  · rcases hab.eq_or_lt with rfl | hlt
    · have h0 : p.roots.countP (fun r ↦ a < r ∧ r ≤ a) = 0 :=
        Multiset.countP_eq_zero.mpr fun _ _ h ↦ h.1.not_ge h.2
      exact ⟨_root_.le_refl _, by simp [h0], 0, by simp [h0]⟩
    · have hanti := signVariationsAt_derivList_le_of_lt hp hlt
      obtain ⟨hle, k, hk⟩ := _root_.Polynomial.budan_fourier_Ioc hp hlt
      rw [Multiset.countP_eq_card_filter]
      exact ⟨hanti, hle, k, by omega⟩

private lemma sign_cases_sum (u v w : SignType) (huw : u * w = -1) (hv : v ≠ 0) :
    (if u * v = -1 then (1 : ℕ) else 0) + (if v * w = -1 then 1 else 0) = 1 := by
  revert huw hv; revert u v w; decide

private lemma signVariationsAt_eq_of_oneSided {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (a : R) (f : R[X] → SignType)
    (hf_ne : ∀ q : R[X], q ≠ 0 → f q ≠ 0)
    (hf_eq : ∀ q : R[X], q.eval a ≠ 0 → SignType.sign (q.eval a) = f q) :
    ∀ (cs : List R[X]), TauCeti.Sturm.IsAlternating cs →
      (∀ q, cs.head? = some q → q.eval a ≠ 0) →
      TauCeti.Sturm.signVariationsAt cs a = List.signVariations (cs.map f)
  | [], _, _ => by simp
  | [p], _, _ => by simp [TauCeti.Sturm.signVariationsAt_def]
  | [p, q], halt, hfront => by
    have hp0 : p.eval a ≠ 0 := hfront p rfl
    have hq0 : q.eval a ≠ 0 := halt.last q (by simp) a
    rw [TauCeti.Sturm.signVariationsAt_def, List.map_cons, List.map_cons, List.map_nil,
      ← List.signVariations_map_sign [p.eval a, q.eval a]]
    simp [hf_eq p hp0, hf_eq q hq0]
  | p :: r :: s :: ss, halt, hfront => by
    have hp0 : p.eval a ≠ 0 := hfront p rfl
    have hr_ne : r ≠ 0 := halt.nonzero r (by simp)
    have hs_ne : s ≠ 0 := halt.nonzero s (by simp)
    have hsign_id : ∀ u : SignType, SignType.sign u = u := fun u ↦ by cases u <;> decide
    by_cases hr0 : r.eval a = 0
    · have hopp : p.eval a * s.eval a < 0 := halt.alternate 0 p r s rfl rfl rfl a hr0
      have hs0 : s.eval a ≠ 0 := right_ne_zero_of_mul hopp.ne
      have ih := signVariationsAt_eq_of_oneSided a f hf_ne hf_eq (s :: ss) halt.tail.tail
        (fun q hq ↦ by rw [List.head?_cons] at hq; obtain rfl := Option.some.inj hq; exact hs0)
      rw [TauCeti.Sturm.signVariationsAt_def, List.map_cons, List.map_cons, hr0,
        List.signVariations_cons_zero_cons, List.signVariations_cons (List.map (eval a) (s :: ss)),
        ← TauCeti.Sturm.signVariationsAt_def, ih]
      simp only [List.map_cons]
      rw [List.signVariations_cons (f r :: f s :: List.map f ss),
        List.signVariations_cons (f s :: List.map f ss), List.firstSign_cons_of_ne_zero _ hs0,
        List.firstSign_cons_of_ne_zero _ (hf_ne s hs_ne),
        List.firstSign_cons_of_ne_zero _ (hf_ne r hr_ne), hsign_id (f p), hsign_id (f r),
          hsign_id (f s)]
      have hps : SignType.sign (p.eval a) * SignType.sign (s.eval a) = -1 := by
        rw [← sign_mul, sign_eq_neg_one_iff]; exact hopp
      have hps' : f p * f s = -1 := by rw [← hf_eq p hp0, ← hf_eq s hs0, hps]
      have hsum := sign_cases_sum (f p) (f r) (f s) hps' (hf_ne r hr_ne)
      rw [hf_eq p hp0, hf_eq s hs0, ite_eq_left_iff.mpr (fun h ↦ absurd hps' h)]; omega
    · have ih := signVariationsAt_eq_of_oneSided a f hf_ne hf_eq (r :: s :: ss) halt.tail
        (fun q hq ↦ by rw [List.head?_cons] at hq; obtain rfl := Option.some.inj hq; exact hr0)
      rw [TauCeti.Sturm.signVariationsAt_cons, ih]; simp only [List.map_cons]
      rw [List.signVariations_cons (f r :: f s :: List.map f ss),
        List.firstSign_cons_of_ne_zero _ hr0, List.firstSign_cons_of_ne_zero _ (hf_ne r hr_ne),
        hsign_id (f p), hsign_id (f r), hf_eq p hp0, hf_eq r hr0]

private lemma signVariationsAt_eq_signVariationsRight_of_isAlternating {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R]
    {cs : List R[X]} (halt : TauCeti.Sturm.IsAlternating cs) {a : R}
    (hfront : ∀ q, cs.head? = some q → q.eval a ≠ 0) :
    TauCeti.Sturm.signVariationsRight cs a = TauCeti.Sturm.signVariationsAt cs a := by
  rw [TauCeti.Sturm.signVariationsRight_def]
  exact (signVariationsAt_eq_of_oneSided a (fun q ↦ q.derivSignRight a)
    (fun q hq ↦ (_root_.Polynomial.derivSignRight_eq_zero_iff q a).not.mpr hq)
    (fun q hq ↦ (_root_.Polynomial.derivSignRight_eq_sign_eval q hq).symm) cs halt hfront).symm

private lemma signVariationsAt_eq_signVariationsLeft_of_isAlternating {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R]
    {cs : List R[X]} (halt : TauCeti.Sturm.IsAlternating cs) {b : R}
    (hfront : ∀ q, cs.head? = some q → q.eval b ≠ 0) :
    TauCeti.Sturm.signVariationsLeft cs b = TauCeti.Sturm.signVariationsAt cs b := by
  rw [TauCeti.Sturm.signVariationsLeft_def]
  exact (signVariationsAt_eq_of_oneSided b (fun q ↦ q.derivSignLeft b)
    (fun q hq ↦ (_root_.Polynomial.derivSignLeft_eq_zero_iff q b).not.mpr hq)
    (fun q hq ↦ (_root_.Polynomial.derivSignLeft_eq_sign_eval q hq).symm) cs halt hfront).symm

/-- **Sturm's Exact Root-Counting Theorem on `(a, b]`**:
over any ordered real closed field `R`, for any nonzero `p : R[X]` and any `a ≤ b`:
1. The exact number of distinct roots of `p` in `(a, b]` equals
   `(TauCeti.Sturm.signVariationsRight (p.sturmSeq p.derivative) a : ℤ) -
     TauCeti.Sturm.signVariationsLeft (p.sturmSeq p.derivative) b +
     (if p.eval b = 0 then 1 else 0)`.
2. Whenever `p.eval a ≠ 0`, `p.eval b ≠ 0`, and `Squarefree p`, the exact number of distinct
   roots of `p` in `(a, b]` equals
   `(TauCeti.Sturm.signVariationsAt (p.sturmSeq p.derivative) a : ℤ) -
     TauCeti.Sturm.signVariationsAt (p.sturmSeq p.derivative) b`. -/
theorem sturmSequence_exactRootCount_on_Ioc {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {p : R[X]} (hp : p ≠ 0) {a b : R} (hab : a ≤ b) :
    ((TauCeti.Sturm.signVariationsRight (p.sturmSeq p.derivative) a : ℤ) -
        TauCeti.Sturm.signVariationsLeft (p.sturmSeq p.derivative) b +
        (if p.eval b = 0 then 1 else 0) =
      (p.roots.toFinset.filter fun r ↦ a < r ∧ r ≤ b).card) ∧
    (p.eval a ≠ 0 → p.eval b ≠ 0 → Squarefree p →
      (TauCeti.Sturm.signVariationsAt (p.sturmSeq p.derivative) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (p.sturmSeq p.derivative) b =
        (p.roots.toFinset.filter fun r ↦ a < r ∧ r ≤ b).card) := by
  have hmain : (TauCeti.Sturm.signVariationsRight (p.sturmSeq p.derivative) a : ℤ) -
      TauCeti.Sturm.signVariationsLeft (p.sturmSeq p.derivative) b +
      (if p.eval b = 0 then 1 else 0) = (p.roots.toFinset.filter fun r ↦ a < r ∧ r ≤ b).card :=
    TauCeti.Sturm.card_roots_toFinset_Ioc hp hab
  refine ⟨hmain, fun ha hb hsq ↦ ?_⟩
  have hcop : IsCoprime p p.derivative :=
    (_root_.Polynomial.separable_def p).mp (PerfectField.separable_iff_squarefree.mpr hsq)
  have hsigned := TauCeti.Sturm.IsSignedRemainderSeq.sturmSeq p p.derivative
  have hne_nil : p.sturmSeq p.derivative ≠ [] := (sturmSeq_eq_nil_iff.not).mpr hp
  obtain ⟨d, hd⟩ : ∃ d, (p.sturmSeq p.derivative).getLast? = some d :=
    ⟨_, List.getLast?_eq_some_getLast hne_nil⟩
  have hd_dvd_p : d ∣ p := hsigned.last_dvd hd p (mem_sturmSeq_self hp)
  have hd_dvd_dp : d ∣ p.derivative := by
    by_cases hpd : p.derivative = 0
    · simp [hpd]
    · exact hsigned.last_dvd hd p.derivative
        (by rw [sturmSeq_cons hp]; exact List.mem_cons_of_mem _ (mem_sturmSeq_self hpd))
  have hd_unit : IsUnit d := by
    obtain ⟨u, v, huv⟩ := hcop
    exact isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hd_dvd_p u)
      (dvd_mul_of_dvd_right hd_dvd_dp v))
  have hd_ne : ∀ x : R, d.eval x ≠ 0 := fun x ↦ by
    have hdeg0 : d.natDegree = 0 := natDegree_eq_zero_of_isUnit hd_unit
    rw [eq_C_of_natDegree_eq_zero hdeg0, eval_C]
    intro h0
    rw [eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero] at hd_unit
    exact not_isUnit_zero hd_unit
  have halt := hsigned.isAlternating fun q hq x ↦ by
    rw [hq] at hd; obtain rfl := Option.some.inj hd; exact hd_ne x
  have hfront_a : ∀ q, (p.sturmSeq p.derivative).head? = some q → q.eval a ≠ 0 := fun q hq ↦ by
    rw [head?_sturmSeq hp] at hq; obtain rfl := Option.some.inj hq; exact ha
  have hfront_b : ∀ q, (p.sturmSeq p.derivative).head? = some q → q.eval b ≠ 0 := fun q hq ↦ by
    rw [head?_sturmSeq hp] at hq; obtain rfl := Option.some.inj hq; exact hb
  have hR := signVariationsAt_eq_signVariationsRight_of_isAlternating halt hfront_a
  have hL := signVariationsAt_eq_signVariationsLeft_of_isAlternating halt hfront_b
  rw [hR, hL, ite_eq_right_iff.mpr (fun h ↦ absurd h hb), add_zero] at hmain
  exact hmain

/-- **Cauchy–Fujiwara Global Root Radius Theorem**:
for any nonzero `p : ℝ[X]`, every real root `r` of `p` satisfies `|r| ≤ p.fujiwaraBound`, and
every complex root `z : ℂ` of `p` satisfies `‖z‖ ≤ p.fujiwaraBound`. -/
theorem cauchyFujiwara_rootRadiusBound {p : ℝ[X]} (hp : p ≠ 0) :
    (∀ r : ℝ, p.eval r = 0 → |r| ≤ p.fujiwaraBound) ∧
      (∀ z : ℂ, _root_.Polynomial.aeval z p = 0 → ‖z‖ ≤ p.fujiwaraBound) := by
  refine ⟨fun r hr ↦ ?_, fun z hz ↦ ?_⟩
  · simpa [Real.norm_eq_abs] using
      _root_.Polynomial.IsRoot.norm_le_fujiwaraBound hp (_root_.Polynomial.IsRoot.def.mpr hr)
  · have hpC : p.map (algebraMap ℝ ℂ) ≠ 0 :=
      (_root_.Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hp
    have hnorm := _root_.Polynomial.norm_le_fujiwaraBound_of_aeval_eq_zero hpC hz
    have heq : (p.map (algebraMap ℝ ℂ)).fujiwaraBound = p.fujiwaraBound := by
      rcases Nat.eq_zero_or_pos p.natDegree with h0 | hn
      · simp [_root_.Polynomial.fujiwaraBound_def,
          _root_.Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, h0]
      · have hne : p.natDegree ≠ 0 := hn.ne'
        have hneC : (p.map (algebraMap ℝ ℂ)).natDegree ≠ 0 := by
          rw [_root_.Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
          exact hne
        rw [_root_.Polynomial.fujiwaraBound_of_natDegree_ne_zero hneC,
          _root_.Polynomial.fujiwaraBound_of_natDegree_ne_zero hne,
          _root_.Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          _root_.Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
        simp [Complex.norm_real]
    rwa [heq] at hnorm

end PaperLib.Polynomial

namespace PaperLib.NonemptyInterval

/-- Global real-root enclosure interval `[-p.fujiwaraBound, p.fujiwaraBound]` derived from
Fujiwara's root radius bound. -/
noncomputable def rootEnclosureInterval (p : ℝ[X]) : NonemptyInterval ℝ :=
  ⟨(-p.fujiwaraBound, p.fujiwaraBound), neg_le_self (Polynomial.fujiwaraBound_nonneg p)⟩

/-- Definitional expansion of `PaperLib.NonemptyInterval.rootEnclosureInterval`. -/
theorem rootEnclosureInterval_def (p : ℝ[X]) :
    rootEnclosureInterval p =
      ⟨(-p.fujiwaraBound, p.fujiwaraBound), neg_le_self (Polynomial.fujiwaraBound_nonneg p)⟩ := by
  rfl

/-- Every real root of a nonzero `p : ℝ[X]` belongs to
`PaperLib.NonemptyInterval.rootEnclosureInterval p`. -/
theorem mem_rootEnclosureInterval {p : ℝ[X]} (hp : p ≠ 0) {r : ℝ} (hr : p.eval r = 0) :
    r ∈ rootEnclosureInterval p :=
  abs_le.mp ((PaperLib.Polynomial.cauchyFujiwara_rootRadiusBound hp).1 r hr)

end PaperLib.NonemptyInterval

/-! ### 4. Non-Degenerate Concrete and Sharpness Witnesses -/

namespace PaperLib.IntervalArithmetic.KaucherInterval

-- Non-degenerate Moore and Kaucher interval arithmetic witness on `[1, 3]` and `[2, 5]`.
open _root_.IntervalArithmetic in
example :
    let I : NonemptyInterval ℝ := ⟨(1, 3), by norm_num⟩
    let J : NonemptyInterval ℝ := ⟨(2, 5), by norm_num⟩
    let IK : KaucherRealInterval := ofNonemptyInterval I
    let JK : KaucherRealInterval := ofNonemptyInterval J
    I + J = ⟨(3, 8), by norm_num⟩ ∧ I - J = ⟨(-4, 1), by norm_num⟩ ∧
      mul I J = ⟨(2, 15), by norm_num⟩ ∧ IK + (-IK) = 0 ∧
      (IK - JK).IsImproper ∧ ¬ (IK - JK).IsProper ∧ JK + (IK - JK) = IK := by
  intro I J IK JK
  refine ⟨?_, ?_, ?_, add_neg_cancel IK, ?_, ?_, ?_⟩
  · ext <;> norm_num [I, J]
  · ext <;> norm_num [I, J]
  · ext <;> norm_num [I, J, mul_fst, mul_snd]
  · rw [isImproper_def, sub_lo, sub_hi]
    norm_num [IK, JK, I, J]
  · rw [isProper_sub_iff, width_def, width_def]
    norm_num [IK, JK, I, J]
  · exact add_sub_cancel_kaucher JK IK

end PaperLib.IntervalArithmetic.KaucherInterval

namespace PaperLib.NonemptyInterval
open _root_.NonemptyInterval

-- Non-degenerate Interval Newton root-certification witness on `p = X^3 - 2 * X - 5` and
-- `[2, 9/4]`.
example :
    let p : ℝ[X] := Polynomial.X ^ 3 - C 2 * Polynomial.X - C 5
    let I0 : NonemptyInterval ℝ := ⟨(2, 9 / 4), by norm_num⟩
    ∃ N : NonemptyInterval ℝ, polyNewtonStep p I0 = some N ∧ N ≤ I0 ∧
      (∃! r : ℝ, r ∈ I0 ∧ p.eval r = 0) := by
  intro p I0
  have hderiv : p.derivative = C 3 * Polynomial.X ^ 2 - C 2 := by
    simp only [p, derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_C, sub_zero]
    norm_num
  have hdeg_d : p.derivative.natDegree = 2 := by
    rw [hderiv]
    have hdeg1 : (C (3 : ℝ) * Polynomial.X ^ 2).natDegree = 2 :=
      Polynomial.natDegree_C_mul_X_pow 2 (3 : ℝ) (by norm_num)
    have hdeg2 : (-C (2 : ℝ)).natDegree < (C (3 : ℝ) * Polynomial.X ^ 2).natDegree := by
      rw [natDegree_neg, natDegree_C, hdeg1]; decide
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt hdeg2, hdeg1]
  have hdf_eq : polyEval p.derivative I0 = ⟨(10, 211 / 16), by norm_num⟩ := by
    rw [polyEval_def, hdeg_d]
    have hc0 : p.derivative.coeff 0 = -2 := by rw [hderiv]; simp
    have hc1 : p.derivative.coeff 1 = 0 := by rw [hderiv]; simp
    have hc2 : p.derivative.coeff 2 = 3 := by rw [hderiv]; simp [coeff_X_pow]
    rw [show List.range (2 + 1) = [0, 1, 2] by decide]
    simp only [List.foldl_cons, List.foldl_nil, hc0, hc1, hc2,
      IntervalArithmetic.pow_zero, IntervalArithmetic.pow_succ]
    ext
    · simp only [fst_add, IntervalArithmetic.smul_fst, pure_fst,
        IntervalArithmetic.mul_fst, IntervalArithmetic.mul_snd, _root_.NonemptyInterval.fst_one,
        _root_.NonemptyInterval.snd_one, I0]
      norm_num
    · simp only [snd_add, IntervalArithmetic.smul_snd, pure_snd,
        IntervalArithmetic.mul_fst, IntervalArithmetic.mul_snd, _root_.NonemptyInterval.fst_one,
        _root_.NonemptyInterval.snd_one, I0]
      norm_num
  have hm : midpoint I0 = 17 / 8 := by rw [midpoint_def]; norm_num [I0]
  have hpm : p.eval (midpoint I0) = 177 / 512 := by
    rw [hm]; simp only [p, eval_sub, eval_pow, eval_X, eval_mul, eval_C]; norm_num
  have h0 : (0 : ℝ) ∉ polyEval p.derivative I0 := by
    rw [hdf_eq, mem_mk]; norm_num
  have hinv_eq : invInterval (polyEval p.derivative I0) = ⟨(16 / 211, 1 / 10), by norm_num⟩ := by
    ext
    · rw [fst_invInterval_of_notMem_zero h0, hdf_eq]; norm_num
    · rw [snd_invInterval_of_notMem_zero h0, hdf_eq]; norm_num
  obtain ⟨N, hN⟩ : ∃ N : NonemptyInterval ℝ, polyNewtonStep p I0 = some N :=
    ⟨_, polyNewtonStep_eq_some_mooreNewtonOp h0⟩
  have hsub : N ≤ I0 := by
    obtain ⟨Q, hQ, rfl⟩ := (polyNewtonStep_eq_some_iff p I0 N).mp hN
    obtain ⟨_, rfl⟩ := (div?_eq_some_iff _ _ _).mp hQ
    rw [divInterval_def, pure_mul, hinv_eq, le_def, fst_sub, snd_sub, pure_fst, pure_snd,
      fst_smul, snd_smul, hpm, hm]
    norm_num [I0]
  exact ⟨N, hN, hsub, (polyNewton_uniqueRoot hN hsub).1⟩

end PaperLib.NonemptyInterval

namespace PaperLib.Polynomial

-- Non-degenerate Descartes, Budan–Fourier, Sturm, and Cauchy–Fujiwara root-counting witness
-- with sharpness counterexample showing strict overestimation of Budan–Fourier on `(0, 3]`.
example :
    let p : ℝ[X] :=
      (_root_.Polynomial.X - 1) * (_root_.Polynomial.X - 2) * (_root_.Polynomial.X ^ 2 + 1)
    p ≠ 0 ∧ p.signVariations = 4 ∧ p.roots.countP (0 < ·) = 2 ∧
      TauCeti.Sturm.signVariationsAt (derivList p) 0 -
        TauCeti.Sturm.signVariationsAt (derivList p) 3 = 4 ∧
      (TauCeti.Sturm.signVariationsRight (p.sturmSeq p.derivative) 1 : ℤ) -
        TauCeti.Sturm.signVariationsLeft (p.sturmSeq p.derivative) 2 +
        (if p.eval 2 = 0 then 1 else 0) = 1 ∧
      (TauCeti.Sturm.signVariationsRight (p.sturmSeq p.derivative) 0 : ℤ) -
        TauCeti.Sturm.signVariationsLeft (p.sturmSeq p.derivative) 3 +
        (if p.eval 3 = 0 then 1 else 0) = 2 ∧
      (p.roots.toFinset.filter fun r : ℝ ↦ (0 : ℝ) < r ∧ r ≤ 3).card <
        TauCeti.Sturm.signVariationsAt (derivList p) 0 -
          TauCeti.Sturm.signVariationsAt (derivList p) 3 ∧
      (2 : ℝ) ≤ p.fujiwaraBound := by
  intro p
  have h1 : (X - C (1 : ℝ) : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have h2 : (X - C (2 : ℝ) : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 2
  have hq : (X ^ 2 + 1 : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (eval 0) h; norm_num at this
  have hp_eq : p = (X - C 1) * (X - C 2) * (X ^ 2 + 1) := by simp only [p, map_one, map_ofNat]
  have hp0 : p ≠ 0 := hp_eq ▸ mul_ne_zero (mul_ne_zero h1 h2) hq
  have hroots_q : (X ^ 2 + 1 : ℝ[X]).roots = 0 :=
    Multiset.eq_zero_iff_forall_notMem.mpr fun r hr ↦ by
      rw [mem_roots hq, IsRoot.def] at hr; simp at hr; nlinarith [sq_nonneg r]
  have hroots : p.roots = ({1, 2} : Multiset ℝ) := by
    rw [hp_eq, roots_mul (mul_ne_zero (mul_ne_zero h1 h2) hq), roots_mul (mul_ne_zero h1 h2),
      roots_X_sub_C, roots_X_sub_C, hroots_q, add_zero]; rfl
  have hdeg : p.natDegree = 4 := by
    rw [hp_eq, natDegree_mul (mul_ne_zero h1 h2) hq, natDegree_mul h1 h2,
      natDegree_X_sub_C, natDegree_X_sub_C, show (X ^ 2 + 1 : ℝ[X]) = X ^ 2 + C 1 by simp,
      natDegree_X_pow_add_C]
  have hp_exp : p = X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 3 * X + 2 := by dsimp only [p]; ring
  have hdl : derivList p = [p, p.derivative, derivative^[2] p, derivative^[3] p,
      derivative^[4] p] := by
    rw [derivList_def, hdeg, show List.range 5 = [0, 1, 2, 3, 4] by decide]; rfl
  have hV0 : TauCeti.Sturm.signVariationsAt (derivList p) 0 = 4 := by
    rw [TauCeti.Sturm.signVariationsAt_def, hdl, ← List.signVariations_map_sign]
    have hmap : ([p, p.derivative, derivative^[2] p, derivative^[3] p,
        derivative^[4] p].map (eval 0)).map SignType.sign = [1, -1, 1, -1, 1] := by
      simp [hp_exp]; norm_num [sign_pos, sign_neg]
    rw [hmap]; decide
  have hV3 : TauCeti.Sturm.signVariationsAt (derivList p) 3 = 0 := by
    rw [TauCeti.Sturm.signVariationsAt_def, hdl, ← List.signVariations_map_sign]
    have hmap : ([p, p.derivative, derivative^[2] p, derivative^[3] p,
        derivative^[4] p].map (eval 3)).map SignType.sign = [1, 1, 1, 1, 1] := by
      simp [hp_exp]; norm_num [sign_pos]
    rw [hmap]; decide
  have hV_des : p.signVariations = 4 := by
    rw [← signVariationsAtExt_derivList_zero, signVariationsAtExt_extOf, hV0]
  have hpos_cnt : p.roots.countP (0 < ·) = 2 := by
    rw [hroots, Multiset.insert_eq_cons, Multiset.countP_cons, ← Multiset.cons_zero (2 : ℝ),
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  have hmem_roots : ∀ r : ℝ, r ∈ p.roots ↔ r = 1 ∨ r = 2 := fun r ↦ by
    rw [hroots, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  have hset12 : (p.roots.toFinset.filter fun r : ℝ ↦ (1 : ℝ) < r ∧ r ≤ 2) = {2} := by
    ext r
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton, hmem_roots]
    exact ⟨fun ⟨hr, hlt, _⟩ ↦ hr.elim (fun h ↦ absurd (h ▸ hlt) (by norm_num)) id,
      by rintro rfl; exact ⟨Or.inr rfl, by norm_num, _root_.le_refl 2⟩⟩
  have hset03 : (p.roots.toFinset.filter fun r : ℝ ↦ (0 : ℝ) < r ∧ r ≤ 3) = {1, 2} := by
    ext r
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, hmem_roots]
    exact ⟨And.left, by rintro (rfl | rfl) <;> exact ⟨by simp, by norm_num, by norm_num⟩⟩
  have hsturm12 := (sturmSequence_exactRootCount_on_Ioc hp0 (by norm_num : (1 : ℝ) ≤ 2)).1
  rw [hset12, Finset.card_singleton] at hsturm12
  have hsturm03 := (sturmSequence_exactRootCount_on_Ioc hp0 (by norm_num : (0 : ℝ) ≤ 3)).1
  rw [hset03, Finset.card_pair (by norm_num)] at hsturm03
  have hstrict : (p.roots.toFinset.filter fun r : ℝ ↦ (0 : ℝ) < r ∧ r ≤ 3).card <
      TauCeti.Sturm.signVariationsAt (derivList p) 0 -
        TauCeti.Sturm.signVariationsAt (derivList p) 3 := by
    rw [hset03, Finset.card_pair (by norm_num), hV0, hV3]; decide
  have hcf2 : (2 : ℝ) ≤ p.fujiwaraBound := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      (cauchyFujiwara_rootRadiusBound hp0).1 2 (by simp [p])
  exact ⟨hp0, hV_des, hpos_cnt, by rw [hV0, hV3], hsturm12, hsturm03, hstrict, hcf2⟩

end PaperLib.Polynomial
