module

public import PaperLib.MeasureTheory.Measure.FinitelyAdditiveMeasure.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.MeasureTheory.Integral.AddContent

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.Normed.Order.PositiveLinearMap
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Bounded Measurable Functions, Dunford–Schwartz Duality, and Šidak's Existence Theorem

Develops the Banach-algebra theory of bounded measurable real functions $B(X, \Sigma)$ on a
measurable space $(X, \Sigma)$, charge integration against
`PaperLib.MeasureTheory.BoundedAddContent X`, the Dunford–Schwartz isometric isomorphism
$B^*(X, \Sigma) \cong \mathrm{ba}(X, \Sigma)$, dual Markov operators $(T, A = T^*)$ induced by a
Markov transition kernel, countable-additivity preservation under $A$, and Šidak's existence
theorem for $A$-invariant finitely additive probability measures via Hahn–Banach.

## Main declarations

- **Bounded measurable functions ($B(X, \Sigma)$)**: `PaperLib.MeasureTheory.BoundedMeasurableFun`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instNormedAddCommGroup`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instNormedSpace`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instCompleteSpace`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instCommRing`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instAlgebra`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.indicator`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.const`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.ofSimpleFunc`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.denseRange_ofSimpleFunc`.
- **Charge integration and Dunford–Schwartz duality**:
  `PaperLib.MeasureTheory.BoundedAddContent.baIntegral`,
  `PaperLib.MeasureTheory.BoundedAddContent.baIntegral_ofMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.toDual`,
  `PaperLib.MeasureTheory.BoundedAddContent.ofDual`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_toDual`,
  `PaperLib.MeasureTheory.BoundedAddContent.rieszDualEquiv`.
- **Markov operators and Šidak's existence theorem**:
  `PaperLib.MeasureTheory.BoundedAddContent.markovFuncOp`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp`,
  `PaperLib.MeasureTheory.BoundedAddContent.baIntegral_markovFuncOp`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_ofMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.IsCountablyAdditive.markovContentOp`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovProbInvariantSet`,
  `PaperLib.MeasureTheory.BoundedAddContent.nonempty_markovProbInvariantSet`.

## References

- N. Dunford and J. T. Schwartz, *Linear Operators. Part I*, John Wiley & Sons, 1988,
  ISBN `0-471-60848-3`.
- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges*, Academic Press, 1983,
  `doi:10.1016/s0079-8169(09)x6004-6`.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, Springer, 2006,
  `doi:10.1007/3-540-29587-9`.
- Z. Šidák, *Integral representations for transition probabilities of Markov chains with a general
  state space*, Czechoslovak Math. J. **12** (1962), 492–522,
  `doi:10.21136/cmj.1962.100535`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal Function

namespace PaperLib.MeasureTheory

/-- The real Banach algebra $B(X, \Sigma)$ of uniformly bounded $\Sigma$-measurable functions
$X \to \mathbb{R}$ on a measurable space $(X, \Sigma)$, equipped with pointwise operations and
the supremum norm. -/
structure BoundedMeasurableFun (X : Type*) [MeasurableSpace X] where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Measurability of the underlying function. -/
  measurable' : Measurable toFun
  /-- Uniform bound on `|toFun x|` over `x : X`. -/
  bounded' : ∃ C : ℝ, ∀ x, |toFun x| ≤ C

namespace BoundedMeasurableFun

section Basics

variable {X : Type*} [MeasurableSpace X]

instance instFunLike : FunLike (BoundedMeasurableFun X) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Two bounded measurable functions are equal iff they agree at every point. -/
@[ext]
theorem ext {f g : BoundedMeasurableFun X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[fun_prop]
protected theorem measurable (f : BoundedMeasurableFun X) : Measurable f :=
  f.measurable'

protected theorem bounded (f : BoundedMeasurableFun X) : ∃ C : ℝ, ∀ x, |f x| ≤ C :=
  f.bounded'

theorem exists_nonneg_bound (f : BoundedMeasurableFun X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C :=
  let ⟨C, hC⟩ := f.bounded'
  ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- Bundle a measurable function with a uniform bound as a `BoundedMeasurableFun X`. -/
@[expose] def ofFun (f : X → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    BoundedMeasurableFun X :=
  ⟨f, hf, hbdd⟩

@[simp, grind =]
theorem ofFun_apply (f : X → ℝ) (hf : Measurable f)
    (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) (x : X) :
    ofFun f hf hbdd x = f x := rfl

/-- Constant real function as a `BoundedMeasurableFun X`. -/
@[expose] def const (c : ℝ) : BoundedMeasurableFun X where
  toFun := fun _ ↦ c
  measurable' := measurable_const
  bounded' := ⟨|c|, fun _ ↦ le_rfl⟩

@[simp, grind =]
theorem const_apply (c : ℝ) (x : X) : (const c : BoundedMeasurableFun X) x = c := rfl

/-- Indicator function $\mathbf{1}_s$ of a measurable set `s` in `BoundedMeasurableFun X`. -/
def indicator (s : Set X) (hs : MeasurableSet s) : BoundedMeasurableFun X where
  toFun := s.indicator 1
  measurable' := measurable_one.indicator hs
  bounded' := ⟨1, fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx]⟩

@[simp, grind =]
theorem indicator_apply (s : Set X) (hs : MeasurableSet s) (x : X) :
    indicator s hs x = s.indicator 1 x := by
  unfold indicator
  rfl

theorem indicator_apply_of_mem {s : Set X} (hs : MeasurableSet s) {x : X} (hx : x ∈ s) :
    indicator s hs x = 1 := by
  simp [hx]

theorem indicator_apply_of_notMem {s : Set X} (hs : MeasurableSet s) {x : X} (hx : x ∉ s) :
    indicator s hs x = 0 := by
  simp [hx]

end Basics

section Algebra

variable {X : Type*} [MeasurableSpace X]

instance instZero : Zero (BoundedMeasurableFun X) := ⟨const 0⟩

instance instOne : One (BoundedMeasurableFun X) := ⟨const 1⟩

instance instAdd : Add (BoundedMeasurableFun X) where
  add f g :=
    ⟨f + g, f.measurable.add g.measurable,
      ⟨f.bounded.choose + g.bounded.choose, fun x ↦ (abs_add_le _ _).trans
        (add_le_add (f.bounded.choose_spec x) (g.bounded.choose_spec x))⟩⟩

instance instNeg : Neg (BoundedMeasurableFun X) where
  neg f :=
    ⟨-f, f.measurable.neg,
      ⟨f.bounded.choose, fun x ↦ by simpa using f.bounded.choose_spec x⟩⟩

instance instSub : Sub (BoundedMeasurableFun X) where
  sub f g :=
    ⟨f - g, f.measurable.sub g.measurable,
      ⟨f.bounded.choose + g.bounded.choose, fun x ↦ (abs_sub _ _).trans
        (add_le_add (f.bounded.choose_spec x) (g.bounded.choose_spec x))⟩⟩

instance instMul : Mul (BoundedMeasurableFun X) where
  mul f g :=
    ⟨f * g, f.measurable.mul g.measurable,
      ⟨f.exists_nonneg_bound.choose * g.exists_nonneg_bound.choose, fun x ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (f.exists_nonneg_bound.choose_spec.2 x)
          (g.exists_nonneg_bound.choose_spec.2 x) (abs_nonneg _)
          f.exists_nonneg_bound.choose_spec.1⟩⟩

instance instSMulNat : SMul ℕ (BoundedMeasurableFun X) where
  smul n f :=
    ⟨fun x ↦ (n : ℝ) * f x, measurable_const.mul f.measurable,
      ⟨(n : ℝ) * f.bounded.choose, fun x ↦ by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (f.bounded.choose_spec x) (Nat.cast_nonneg n)⟩⟩

instance instSMulInt : SMul ℤ (BoundedMeasurableFun X) where
  smul z f :=
    ⟨fun x ↦ (z : ℝ) * f x, measurable_const.mul f.measurable,
      ⟨|(z : ℝ)| * f.bounded.choose, fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (f.bounded.choose_spec x) (abs_nonneg _)⟩⟩

instance instSMulReal : SMul ℝ (BoundedMeasurableFun X) where
  smul c f :=
    ⟨fun x ↦ c * f x, measurable_const.mul f.measurable,
      ⟨|c| * f.bounded.choose, fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (f.bounded.choose_spec x) (abs_nonneg c)⟩⟩

instance instPowNat : Pow (BoundedMeasurableFun X) ℕ where
  pow f n :=
    ⟨fun x ↦ f x ^ n, f.measurable.pow_const n,
      ⟨f.exists_nonneg_bound.choose ^ n, fun x ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (f.exists_nonneg_bound.choose_spec.2 x) n⟩⟩

instance instNatCast : NatCast (BoundedMeasurableFun X) := ⟨fun n ↦ const n⟩

instance instIntCast : IntCast (BoundedMeasurableFun X) := ⟨fun z ↦ const z⟩

@[simp, grind =]
theorem zero_apply (x : X) : (0 : BoundedMeasurableFun X) x = 0 := rfl

@[simp, grind =]
theorem one_apply (x : X) : (1 : BoundedMeasurableFun X) x = 1 := rfl

@[simp, grind =]
theorem add_apply (f g : BoundedMeasurableFun X) (x : X) : (f + g) x = f x + g x := rfl

@[simp, grind =]
theorem neg_apply (f : BoundedMeasurableFun X) (x : X) : (-f) x = -f x := rfl

@[simp, grind =]
theorem sub_apply (f g : BoundedMeasurableFun X) (x : X) : (f - g) x = f x - g x := rfl

@[simp, grind =]
theorem mul_apply (f g : BoundedMeasurableFun X) (x : X) : (f * g) x = f x * g x := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (f : BoundedMeasurableFun X) (x : X) : (c • f) x = c * f x := rfl

@[simp, grind =]
theorem pow_apply (f : BoundedMeasurableFun X) (n : ℕ) (x : X) : (f ^ n) x = f x ^ n := rfl

instance instCommRing : CommRing (BoundedMeasurableFun X) where
  nsmul := (· • ·)
  zsmul := (· • ·)
  npow n f := f ^ n
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul_zero _ := ext fun _ ↦ by
    change ((0 : ℕ) : ℝ) * _ = 0
    simp
  nsmul_succ n _ := ext fun _ ↦ by
    change ((n + 1 : ℕ) : ℝ) * _ = ((n : ℕ) : ℝ) * _ + _
    push_cast
    ring
  zsmul_zero' _ := ext fun _ ↦ by
    change ((0 : ℤ) : ℝ) * _ = 0
    simp
  zsmul_succ' n _ := ext fun _ ↦ by
    change ((Int.ofNat n.succ : ℤ) : ℝ) * _ = ((Int.ofNat n : ℤ) : ℝ) * _ + _
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    push_cast
    ring
  zsmul_neg' n _ := ext fun _ ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) * _ = -(((Int.ofNat n.succ : ℤ) : ℝ) * _)
    rw [Int.ofNat_eq_natCast, Int.cast_negSucc]
    push_cast
    ring
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  left_distrib _ _ _ := ext fun _ ↦ left_distrib _ _ _
  right_distrib _ _ _ := ext fun _ ↦ right_distrib _ _ _
  zero_mul _ := ext fun _ ↦ zero_mul _
  mul_zero _ := ext fun _ ↦ mul_zero _
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  npow_zero _ := ext fun _ ↦ pow_zero _
  npow_succ _ _ := ext fun _ ↦ pow_succ _ _
  natCast_zero := ext fun _ ↦ Nat.cast_zero
  natCast_succ _ := ext fun _ ↦ Nat.cast_succ _
  intCast_ofNat _ := ext fun _ ↦ Int.cast_natCast _
  intCast_negSucc _ := ext fun _ ↦ Int.cast_negSucc _
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _

instance instAlgebra : Algebra ℝ (BoundedMeasurableFun X) where
  algebraMap :=
    { toFun := const
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  commutes' _ _ := ext fun _ ↦ mul_comm _ _
  smul_def' _ _ := ext fun _ ↦ rfl

@[simp, grind =]
theorem algebraMap_apply (c : ℝ) (x : X) :
    algebraMap ℝ (BoundedMeasurableFun X) c x = c := rfl

theorem algebraMap_eq_const (c : ℝ) :
    algebraMap ℝ (BoundedMeasurableFun X) c = const c := rfl

theorem const_eq_smul_one (c : ℝ) : (const c : BoundedMeasurableFun X) = c • 1 := by
  ext x
  simp

@[simp, grind =]
theorem finset_sum_apply {ι : Type*} (I : Finset ι) (f : ι → BoundedMeasurableFun X) (x : X) :
    (∑ i ∈ I, f i) x = ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

@[simp]
theorem indicator_empty : indicator (∅ : Set X) MeasurableSet.empty = 0 := by
  ext x
  simp

@[simp]
theorem indicator_univ : indicator (Set.univ : Set X) MeasurableSet.univ = 1 := by
  ext x
  simp

theorem indicator_union_of_disjoint {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hdisj : Disjoint s t) :
    indicator (s ∪ t) (hs.union ht) = indicator s hs + indicator t ht := by
  ext x
  simp [Set.indicator_union_of_disjoint hdisj]

theorem indicator_compl (s : Set X) (hs : MeasurableSet s) :
    indicator sᶜ hs.compl = 1 - indicator s hs := by
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

end Algebra

section NormedComplete

variable {X : Type*} [MeasurableSpace X]

private lemma bddAbove_range_abs (f : BoundedMeasurableFun X) :
    BddAbove (Set.range fun x ↦ |f x|) :=
  let ⟨C, hC⟩ := f.bounded
  ⟨C, Set.forall_mem_range.2 hC⟩

instance instNormedAddCommGroup : NormedAddCommGroup (BoundedMeasurableFun X) where
  toAddCommGroup := instCommRing.toAddCommGroup
  norm f := ⨆ x, |f x|
  dist f g := ⨆ x, |(-f + g) x|
  dist_self f := le_antisymm
    (Real.iSup_le (fun x ↦ by simp) le_rfl)
    (Real.iSup_nonneg (fun x ↦ abs_nonneg _))
  dist_comm f g := by
    congr 1
    ext x
    simp only [add_apply, neg_apply]
    rw [← abs_neg, neg_add, neg_neg, add_comm]
  dist_triangle f g h := Real.iSup_le (fun x ↦ by
    have htri : |(-f + h) x| ≤ |(-f + g) x| + |(-g + h) x| := by
      have hid : (-f + h) x = (-f + g) x + (-g + h) x := by
        simp only [add_apply, neg_apply]
        ring
      rw [hid]
      exact abs_add_le _ _
    exact htri.trans (add_le_add
      (le_ciSup (bddAbove_range_abs (-f + g)) x)
      (le_ciSup (bddAbove_range_abs (-g + h)) x)))
    (add_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (Real.iSup_nonneg fun _ ↦ abs_nonneg _))
  dist_eq _ _ := rfl
  eq_of_dist_eq_zero {f g} h := by
    refine ext fun x ↦ ?_
    have hx : |(-f + g) x| ≤ 0 := h ▸ le_ciSup (bddAbove_range_abs (-f + g)) x
    have h0 : -f x + g x = 0 := abs_nonpos_iff.mp hx
    linarith

theorem norm_def (f : BoundedMeasurableFun X) : ‖f‖ = ⨆ x, |f x| := rfl

theorem norm_eq_sSup (f : BoundedMeasurableFun X) :
    ‖f‖ = sSup (Set.range fun x ↦ |f x|) := rfl

theorem abs_apply_le_norm (f : BoundedMeasurableFun X) (x : X) : |f x| ≤ ‖f‖ :=
  le_ciSup (bddAbove_range_abs f) x

theorem norm_le {f : BoundedMeasurableFun X} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x, |f x| ≤ C :=
  ⟨fun h x ↦ (abs_apply_le_norm f x).trans h, fun h ↦ Real.iSup_le h hC⟩

instance instSubsingleton [IsEmpty X] : Subsingleton (BoundedMeasurableFun X) :=
  ⟨fun _ _ ↦ ext isEmptyElim⟩

theorem norm_eq_zero_of_empty [IsEmpty X] (f : BoundedMeasurableFun X) : ‖f‖ = 0 := by
  simp [Subsingleton.elim f 0]

theorem norm_const_le (c : ℝ) : ‖(const c : BoundedMeasurableFun X)‖ ≤ |c| :=
  (norm_le (abs_nonneg c)).2 fun _ ↦ le_rfl

theorem norm_const [Nonempty X] (c : ℝ) : ‖(const c : BoundedMeasurableFun X)‖ = |c| :=
  le_antisymm (norm_const_le c) <|
    ‹Nonempty X›.elim fun x ↦ by simpa using (const c : BoundedMeasurableFun X).abs_apply_le_norm x

theorem norm_indicator_le_one (s : Set X) (hs : MeasurableSet s) : ‖indicator s hs‖ ≤ 1 :=
  (norm_le zero_le_one).2 fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

theorem norm_indicator_eq_one {s : Set X} (hs : MeasurableSet s) (hne : s.Nonempty) :
    ‖indicator s hs‖ = 1 :=
  le_antisymm (norm_indicator_le_one s hs) <| by
    obtain ⟨x, hx⟩ := hne
    simpa [hx] using (indicator s hs).abs_apply_le_norm x

instance instNormedSpace : NormedSpace ℝ (BoundedMeasurableFun X) where
  toModule := Algebra.toModule
  norm_smul_le c f := (norm_le (mul_nonneg (norm_nonneg c) (norm_nonneg f))).2 fun x ↦ by
    rw [smul_apply, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f x) (abs_nonneg c)

theorem tendsto_iff_tendstoUniformly {ι : Type*} {F : ι → BoundedMeasurableFun X}
    {f : BoundedMeasurableFun X} {l : Filter ι} :
    Tendsto F l (𝓝 f) ↔ TendstoUniformly (fun i ↦ ⇑(F i)) f l := by
  refine ⟨fun h ↦ Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_,
    fun h ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  · filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi x
    rw [dist_eq_norm] at hi
    rw [dist_comm, Real.dist_eq]
    exact ((F i - f).abs_apply_le_norm x).trans_lt hi
  · filter_upwards [Metric.tendstoUniformly_iff.1 h (ε / 2) (half_pos hε)] with i hi
    rw [dist_comm, dist_eq_norm]
    refine ((norm_le (half_pos hε).le).2 fun x ↦ ?_).trans_lt (half_lt_self hε)
    simpa [Real.dist_eq] using (hi x).le

/-- $B(X, \Sigma)$ is a real Banach space under the supremum norm. -/
instance instCompleteSpace : CompleteSpace (BoundedMeasurableFun X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun (f : ℕ → BoundedMeasurableFun X) hf ↦ ?_
  rcases cauchySeq_iff_le_tendsto_0.1 hf with ⟨b, b0, b_bound, b_lim⟩
  have fx_cau (x : X) : CauchySeq fun n ↦ f n x :=
    cauchySeq_iff_le_tendsto_0.2 ⟨b, b0, fun n m N hn hm ↦ by
      rw [Real.dist_eq]
      exact ((f n - f m).abs_apply_le_norm x).trans (by
        simpa [dist_eq_norm] using b_bound n m N hn hm), b_lim⟩
  choose F hF using fun x ↦ cauchySeq_tendsto_of_complete (fx_cau x)
  have hmeas : Measurable F :=
    measurable_of_tendsto_metrizable (fun n ↦ (f n).measurable) (tendsto_pi_nhds.2 hF)
  have fF_bdd (x : X) (N : ℕ) : |f N x - F x| ≤ b N := by
    have hlim : Tendsto (fun n ↦ |f N x - f n x|) atTop (𝓝 |f N x - F x|) :=
      ((tendsto_const_nhds.sub (hF x)).abs)
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    exact ((f N - f n).abs_apply_le_norm x).trans (by
      simpa [dist_eq_norm] using b_bound N n N le_rfl hn)
  refine ⟨⟨F, hmeas, ⟨‖f 0‖ + b 0, fun x ↦ ?_⟩⟩, ?_⟩
  · calc |F x| = |f 0 x - (f 0 x - F x)| := by ring_nf
      _ ≤ |f 0 x| + |f 0 x - F x| := abs_sub _ _
      _ ≤ ‖f 0‖ + b 0 := add_le_add ((f 0).abs_apply_le_norm x) (fF_bdd x 0)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_) b_lim)
    rw [dist_eq_norm]
    refine (norm_le (b0 N)).2 fun x ↦ ?_
    rw [sub_apply]
    exact fF_bdd x N

end NormedComplete

section OrderIntegrableSimple

variable {X : Type*} [MeasurableSpace X]

instance instPartialOrder : PartialOrder (BoundedMeasurableFun X) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

theorem le_iff {f g : BoundedMeasurableFun X} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

theorem nonneg_iff {f : BoundedMeasurableFun X} : 0 ≤ f ↔ ∀ x, 0 ≤ f x := Iff.rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BoundedMeasurableFun X) where
  add_le_add_left _ _ h c x := add_le_add_left (h x) (c x)

instance instIsOrderedModule : IsOrderedModule ℝ (BoundedMeasurableFun X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h x := mul_le_mul_of_nonneg_left (h x) hc
  smul_le_smul_of_nonneg_right _ hf _ _ hc x := mul_le_mul_of_nonneg_right hc (hf x)

/-- Every bounded measurable function is Bochner integrable against any finite measure. -/
theorem integrable (f : BoundedMeasurableFun X) (ν : Measure X) [IsFiniteMeasure ν] :
    Integrable f ν :=
  Integrable.of_bound f.measurable.aestronglyMeasurable ‖f‖
    (ae_of_all ν fun x ↦ by simpa [Real.norm_eq_abs] using f.abs_apply_le_norm x)

/-- Embed a real simple function into `BoundedMeasurableFun X`. -/
def ofSimpleFunc : SimpleFunc X ℝ →ₗ[ℝ] BoundedMeasurableFun X where
  toFun g :=
    ⟨g, g.measurable, by
      obtain ⟨M, hM⟩ := (g.map abs).exists_forall_le
      exact ⟨M, hM⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem ofSimpleFunc_apply (g : SimpleFunc X ℝ) (x : X) : ofSimpleFunc g x = g x := by
  unfold ofSimpleFunc
  rfl

theorem ofSimpleFunc_piecewise_const_zero (s : Set X) (hs : MeasurableSet s) (c : ℝ) :
    ofSimpleFunc (SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0)) =
      c • indicator s hs := by
  ext x
  by_cases hx : x ∈ s <;> simp [SimpleFunc.piecewise_apply, hx]

/-- Simple functions are uniformly dense in $B(X, \Sigma)$. -/
theorem denseRange_ofSimpleFunc : DenseRange (ofSimpleFunc (X := X)) := by
  intro f
  have h0 : (0 : ℝ) ∈ Metric.closedBall 0 ‖f‖ := Metric.mem_closedBall_self (norm_nonneg f)
  have hunif := SimpleFunc.tendstoUniformly_approxOn f.measurable h0
    (isCompact_closedBall (0 : ℝ) ‖f‖).totallyBounded fun x ↦
      subset_closure (by simpa [Real.norm_eq_abs] using f.abs_apply_le_norm x)
  have htend : Tendsto (fun n ↦ ofSimpleFunc
      (SimpleFunc.approxOn f f.measurable (Metric.closedBall 0 ‖f‖) 0 h0 n)) atTop (𝓝 f) :=
    tendsto_iff_tendstoUniformly.2 hunif
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ Set.mem_range_self _)

end OrderIntegrableSimple

end BoundedMeasurableFun

/-! ### 1. Charge Integration and Dunford–Schwartz Duality -/

namespace BoundedAddContent

open BoundedMeasurableFun

section ChargeIntegral

variable {X : Type*} [MeasurableSpace X]

private lemma integralSimple_add_left (μ ν : BoundedAddContent X) (g : SimpleFunc X ℝ) :
    (μ + ν).toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g =
      μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g +
        ν.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g := by
  simp only [AddContent.integralSimple_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change (μ (g ⁻¹' {c}) + ν (g ⁻¹' {c})) * c = μ (g ⁻¹' {c}) * c + ν (g ⁻¹' {c}) * c
  ring

private lemma integralSimple_sub_left (μ ν : BoundedAddContent X) (g : SimpleFunc X ℝ) :
    (μ - ν).toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g =
      μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g -
        ν.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g := by
  simp only [AddContent.integralSimple_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change (μ (g ⁻¹' {c}) - ν (g ⁻¹' {c})) * c = μ (g ⁻¹' {c}) * c - ν (g ⁻¹' {c}) * c
  ring

private lemma integralSimple_smul_left (c : ℝ) (μ : BoundedAddContent X) (g : SimpleFunc X ℝ) :
    (c • μ).toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g =
      c * μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g := by
  simp only [AddContent.integralSimple_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change (c * μ (g ⁻¹' {b})) * b = c * (μ (g ⁻¹' {b}) * b)
  ring

private lemma norm_integralSimple_le (μ : BoundedAddContent X) (g : SimpleFunc X ℝ) :
    ‖μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g‖ ≤
      ‖μ‖ * ‖ofSimpleFunc g‖ := by
  have hpos := AddContent.abs_integralSimple_le isSetRing_measurableSet (fun _ hs ↦ hs)
    (fun s hs ↦ μ.posPart_nonneg s hs)
    (fun x ↦ (ofSimpleFunc g).abs_apply_le_norm x)
  have hneg := AddContent.abs_integralSimple_le isSetRing_measurableSet (fun _ hs ↦ hs)
    (fun s hs ↦ μ.negPart_nonneg s hs)
    (fun x ↦ (ofSimpleFunc g).abs_apply_le_norm x)
  have hsplit : μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g =
      μ.posPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g -
        μ.negPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g := by
    rw [← integralSimple_sub_left, posPart_sub_negPart]
  rw [Real.norm_eq_abs, hsplit]
  have hnorm : ‖μ‖ = μ.posPart Set.univ + μ.negPart Set.univ := by
    rw [norm_def, totalVar_def, add_apply]
  calc |μ.posPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g -
        μ.negPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g|
    _ ≤ |μ.posPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g| +
        |μ.negPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g| :=
        abs_sub _ _
    _ ≤ ‖ofSimpleFunc g‖ * μ.posPart Set.univ + ‖ofSimpleFunc g‖ * μ.negPart Set.univ :=
        add_le_add hpos hneg
    _ = ‖μ‖ * ‖ofSimpleFunc g‖ := by rw [hnorm]; ring

/-- Continuous linear functional on $B(X, \Sigma)$ given by Dunford–Schwartz integration against a
bounded finitely additive signed measure $\mu \in \mathrm{ba}(X, \Sigma)$. -/
def toDual (μ : BoundedAddContent X) : StrongDual ℝ (BoundedMeasurableFun X) :=
  (μ.toAddContent.integralSimple isSetRing_measurableSet fun _ hs ↦ hs).extendOfNorm
    BoundedMeasurableFun.ofSimpleFunc

/-- Charge (Dunford–Schwartz) integral $\int_X f \, d\mu$ of $f \in B(X, \Sigma)$ with respect to
$\mu \in \mathrm{ba}(X, \Sigma)$. -/
def baIntegral (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) : ℝ :=
  toDual μ f

@[simp, grind =]
theorem toDual_apply (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    toDual μ f = baIntegral μ f := by
  unfold baIntegral
  rfl

theorem baIntegral_ofSimpleFunc (μ : BoundedAddContent X) (g : SimpleFunc X ℝ) :
    baIntegral μ (ofSimpleFunc g) =
      μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g :=
  LinearMap.extendOfNorm_eq denseRange_ofSimpleFunc ⟨‖μ‖, norm_integralSimple_le μ⟩ g

theorem baIntegral_ofSimpleFunc_eq_sum (μ : BoundedAddContent X) (g : SimpleFunc X ℝ) :
    baIntegral μ (ofSimpleFunc g) = ∑ c ∈ g.range, μ (g ⁻¹' {c}) * c := by
  rw [baIntegral_ofSimpleFunc, AddContent.integralSimple_apply]
  rfl

/-- Total-variation bound $|\int_X f \, d\mu| \le \|\mu\| \|f\|_\infty$. -/
theorem abs_baIntegral_le (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    |baIntegral μ f| ≤ ‖μ‖ * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le denseRange_ofSimpleFunc ‖μ‖
    (norm_integralSimple_le μ) f

theorem baIntegral_add_right (μ : BoundedAddContent X) (f g : BoundedMeasurableFun X) :
    baIntegral μ (f + g) = baIntegral μ f + baIntegral μ g :=
  (toDual μ).map_add f g

theorem baIntegral_smul_right (μ : BoundedAddContent X) (c : ℝ) (f : BoundedMeasurableFun X) :
    baIntegral μ (c • f) = c * baIntegral μ f :=
  (toDual μ).map_smul c f

theorem baIntegral_sub_right (μ : BoundedAddContent X) (f g : BoundedMeasurableFun X) :
    baIntegral μ (f - g) = baIntegral μ f - baIntegral μ g :=
  (toDual μ).map_sub f g

theorem baIntegral_neg_right (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    baIntegral μ (-f) = -baIntegral μ f :=
  (toDual μ).map_neg f

@[simp]
theorem baIntegral_zero_right (μ : BoundedAddContent X) :
    baIntegral μ 0 = 0 :=
  (toDual μ).map_zero

@[simp, grind =]
theorem baIntegral_indicator (μ : BoundedAddContent X) {s : Set X} (hs : MeasurableSet s) :
    baIntegral μ (indicator s hs) = μ s := by
  have h1 : indicator s hs =
      ofSimpleFunc (SimpleFunc.piecewise s hs (SimpleFunc.const X 1) (SimpleFunc.const X 0)) := by
    rw [ofSimpleFunc_piecewise_const_zero, one_smul]
  rw [h1, baIntegral_ofSimpleFunc]
  rw [AddContent.integralSimple_piecewise μ.toAddContent isSetRing_measurableSet
    (fun _ hs ↦ hs) hs (1 : ℝ), one_mul]
  rfl

@[simp, grind =]
theorem baIntegral_const (μ : BoundedAddContent X) (c : ℝ) :
    baIntegral μ (const c) = c * μ Set.univ := by
  rw [const_eq_smul_one, baIntegral_smul_right, ← BoundedMeasurableFun.indicator_univ,
    baIntegral_indicator μ MeasurableSet.univ]

@[simp, grind =]
theorem baIntegral_one (μ : BoundedAddContent X) :
    baIntegral μ 1 = μ Set.univ := by
  simpa using baIntegral_indicator μ MeasurableSet.univ

private lemma clm_ext_ofSimpleFunc {φ ψ : StrongDual ℝ (BoundedMeasurableFun X)}
    (h : ∀ g : SimpleFunc X ℝ, φ (ofSimpleFunc g) = ψ (ofSimpleFunc g)) :
    φ = ψ :=
  ContinuousLinearMap.ext fun f ↦
    congrFun (denseRange_ofSimpleFunc.equalizer φ.continuous ψ.continuous (funext h)) f

theorem baIntegral_add_left (μ ν : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    baIntegral (μ + ν) f = baIntegral μ f + baIntegral ν f := by
  have hclm : toDual (μ + ν) = toDual μ + toDual ν :=
    clm_ext_ofSimpleFunc fun g ↦ by
      simp only [_root_.add_apply, toDual_apply, baIntegral_ofSimpleFunc]
      exact integralSimple_add_left μ ν g
  exact DFunLike.congr_fun hclm f

theorem baIntegral_smul_left (c : ℝ) (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    baIntegral (c • μ) f = c * baIntegral μ f := by
  have hclm : toDual (c • μ) = c • toDual μ :=
    clm_ext_ofSimpleFunc fun g ↦ by
      simp only [_root_.smul_apply, smul_eq_mul, toDual_apply, baIntegral_ofSimpleFunc]
      exact integralSimple_smul_left c μ g
  exact DFunLike.congr_fun hclm f

theorem baIntegral_sub_left (μ ν : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    baIntegral (μ - ν) f = baIntegral μ f - baIntegral ν f := by
  rw [sub_eq_add_neg, baIntegral_add_left, show -ν = (-1 : ℝ) • ν by rw [neg_one_smul],
    baIntegral_smul_left]
  ring

@[simp]
theorem baIntegral_zero_left (f : BoundedMeasurableFun X) :
    baIntegral (0 : BoundedAddContent X) f = 0 := by
  have h := baIntegral_smul_left 0 (0 : BoundedAddContent X) f
  simpa using h

theorem baIntegral_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ)
    {f : BoundedMeasurableFun X} (hf : 0 ≤ f) :
    0 ≤ baIntegral μ f := by
  have h1 : (toDual μ) 1 = ‖μ‖ := by
    rw [toDual_apply, baIntegral_one, norm_eq_univ_of_nonneg hμ]
  refine (toDual μ).toLinearMap.apply_nonneg_of_abs_apply_le_mul_norm (u := 1) (fun g ↦ ?_) ?_
  · rw [ContinuousLinearMap.coe_coe, h1, toDual_apply]
    exact abs_baIntegral_le μ g
  · refine (norm_le (norm_nonneg f)).2 fun x ↦ ?_
    have h0 : 0 ≤ f x := hf x
    have hle : f x ≤ ‖f‖ := (le_abs_self _).trans (f.abs_apply_le_norm x)
    have hval : (‖f‖ • (1 : BoundedMeasurableFun X) - f) x = ‖f‖ - f x := by simp
    rw [hval, abs_of_nonneg (sub_nonneg.2 hle)]
    linarith

theorem baIntegral_mono {μ : BoundedAddContent X} (hμ : 0 ≤ μ)
    {f g : BoundedMeasurableFun X} (hfg : f ≤ g) :
    baIntegral μ f ≤ baIntegral μ g := by
  rw [← sub_nonneg, ← baIntegral_sub_right]
  exact baIntegral_nonneg hμ (sub_nonneg.2 hfg)

/-- For a finite positive measure `ν`, charge integration against `ofMeasure ν` coincides with
the Bochner integral. -/
theorem baIntegral_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] (f : BoundedMeasurableFun X) :
    baIntegral (ofMeasure ν) f = ∫ x, f x ∂ν := by
  let Lν : StrongDual ℝ (BoundedMeasurableFun X) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ x, g x ∂ν
        map_add' := fun g₁ g₂ ↦ integral_add (g₁.integrable ν) (g₂.integrable ν)
        map_smul' := fun c g ↦ by simpa using integral_smul c (g : X → ℝ) }
      (ν.real Set.univ) fun g ↦ by
        calc ‖∫ x, g x ∂ν‖ ≤ ∫ x, ‖g x‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _, ‖g‖ ∂ν := integral_mono (g.integrable ν).norm (integrable_const ‖g‖)
              fun x ↦ by simpa [Real.norm_eq_abs] using g.abs_apply_le_norm x
          _ = ν.real Set.univ * ‖g‖ := by simp
  have hclm : toDual (ofMeasure ν) = Lν :=
    clm_ext_ofSimpleFunc fun g ↦ by
      rw [toDual_apply, baIntegral_ofSimpleFunc_eq_sum]
      change (∑ c ∈ g.range, ofMeasure ν (g ⁻¹' {c}) * c) = ∫ x, g x ∂ν
      rw [← SimpleFunc.integral_eq_integral g ((ofSimpleFunc g).integrable ν),
        SimpleFunc.integral_eq]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [ofMeasure_apply ν (g.measurableSet_fiber c), smul_eq_mul]
  exact DFunLike.congr_fun hclm f

end ChargeIntegral

section RieszDuality

variable {X : Type*} [MeasurableSpace X]

/-- Construct a `BoundedAddContent X` from a continuous linear functional
$\varphi \in B^*(X, \Sigma)$ by evaluating on measurable indicators
$E \mapsto \varphi(\mathbf{1}_E)$. -/
def ofDual (φ : StrongDual ℝ (BoundedMeasurableFun X)) : BoundedAddContent X :=
  ofMeasurable (fun s hs ↦ φ (BoundedMeasurableFun.indicator s hs))
    (by simp)
    (fun s t hs ht hdisj ↦ by rw [indicator_union_of_disjoint hs ht hdisj, map_add])
    ⟨‖φ‖, fun s hs ↦ (φ.le_opNorm (BoundedMeasurableFun.indicator s hs)).trans
      (mul_le_of_le_one_right (norm_nonneg φ) (norm_indicator_le_one s hs))⟩

@[simp, grind =]
theorem ofDual_apply (φ : StrongDual ℝ (BoundedMeasurableFun X))
    {s : Set X} (hs : MeasurableSet s) :
    ofDual φ s = φ (BoundedMeasurableFun.indicator s hs) := by
  unfold ofDual
  exact ofMeasurable_apply _ _ _ _ hs

@[simp]
theorem ofDual_toDual (μ : BoundedAddContent X) : ofDual (toDual μ) = μ := by
  ext s hs
  rw [ofDual_apply _ hs, toDual_apply, baIntegral_indicator]

@[simp]
theorem toDual_ofDual (φ : StrongDual ℝ (BoundedMeasurableFun X)) :
    toDual (ofDual φ) = φ := by
  refine clm_ext_ofSimpleFunc fun g ↦ ?_
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    rw [ofSimpleFunc_piecewise_const_zero s hs c, map_smul, map_smul, toDual_apply,
      baIntegral_indicator, ofDual_apply _ hs]
  | @add f₁ f₂ _ hf₁ hf₂ =>
    simp only [map_add, hf₁, hf₂]

/-- Operator norm equality $\|\Phi(\mu)\|_{B^*} = \|\mu\|$ in the Dunford–Schwartz duality. -/
theorem norm_toDual (μ : BoundedAddContent X) : ‖toDual μ‖ = ‖μ‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ)
    (abs_baIntegral_le μ)) ?_
  have hsub : μ.posPart Set.univ - μ.negPart Set.univ = μ Set.univ :=
    DFunLike.congr_fun (posPart_sub_negPart μ) Set.univ
  have hnorm : ‖μ‖ = 2 * μ.posPart Set.univ - μ Set.univ := by
    rw [norm_def, totalVar_def, add_apply]
    linarith
  have hbd : ∀ C : Set X, MeasurableSet C → μ C ≤ (‖toDual μ‖ + μ Set.univ) / 2 := by
    intro C hC
    let f : BoundedMeasurableFun X := indicator C hC - indicator Cᶜ hC.compl
    have hf1 : ‖f‖ ≤ 1 := (norm_le zero_le_one).2 fun x ↦ by
      by_cases hx : x ∈ C <;> simp [f, hx]
    have hle : baIntegral μ f ≤ ‖toDual μ‖ := by
      calc baIntegral μ f ≤ |baIntegral μ f| := le_abs_self _
        _ ≤ ‖toDual μ‖ * ‖f‖ := (toDual μ).le_opNorm f
        _ ≤ ‖toDual μ‖ * 1 := mul_le_mul_of_nonneg_left hf1 (norm_nonneg _)
        _ = ‖toDual μ‖ := mul_one _
    have hval : baIntegral μ f = 2 * μ C - μ Set.univ := by
      rw [baIntegral_sub_right, baIntegral_indicator, baIntegral_indicator, μ.apply_compl hC]
      ring
    linarith
  have hpos_ne : {r : ℝ | ∃ t, MeasurableSet t ∧ t ⊆ Set.univ ∧ r = μ t}.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, empty_subset Set.univ, by simp⟩
  have hpos_le : μ.posPart Set.univ ≤ (‖toDual μ‖ + μ Set.univ) / 2 := by
    rw [posPart_apply μ MeasurableSet.univ]
    exact csSup_le hpos_ne fun r ⟨t, ht, _, hr⟩ ↦ hr ▸ hbd t ht
  linarith

@[simp]
theorem norm_ofDual (φ : StrongDual ℝ (BoundedMeasurableFun X)) : ‖ofDual φ‖ = ‖φ‖ := by
  rw [← norm_toDual, toDual_ofDual]

/-- **Dunford–Schwartz isometric duality** $B^*(X, \Sigma) \cong \mathrm{ba}(X, \Sigma)$. -/
def rieszDualEquiv :
    BoundedAddContent X ≃ₗᵢ[ℝ] StrongDual ℝ (BoundedMeasurableFun X) where
  toFun := toDual
  invFun := ofDual
  map_add' μ ν := by
    ext f
    exact baIntegral_add_left μ ν f
  map_smul' c μ := by
    ext f
    exact baIntegral_smul_left c μ f
  left_inv := ofDual_toDual
  right_inv := toDual_ofDual
  norm_map' := norm_toDual

@[simp, grind =]
theorem rieszDualEquiv_apply (μ : BoundedAddContent X) : rieszDualEquiv μ = toDual μ := by
  unfold rieszDualEquiv
  rfl

@[simp, grind =]
theorem rieszDualEquiv_symm_apply (φ : StrongDual ℝ (BoundedMeasurableFun X)) :
    rieszDualEquiv.symm φ = ofDual φ := by
  unfold rieszDualEquiv
  rfl

theorem baIntegral_nonneg_iff_forall {μ : BoundedAddContent X} :
    0 ≤ μ ↔ ∀ f : BoundedMeasurableFun X, 0 ≤ f → 0 ≤ baIntegral μ f := by
  refine ⟨fun hμ f hf ↦ baIntegral_nonneg hμ hf, fun h s hs ↦ ?_⟩
  rw [← baIntegral_indicator μ hs]
  exact h _ fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

end RieszDuality

/-! ### 2. Dual Markov Operators and Šidak's Existence Theorem -/

section MarkovOperators

variable {X : Type*} [MeasurableSpace X]

/-- Markov operator $T : B(X, \Sigma) \to B(X, \Sigma)$ associated to a Markov transition kernel
`κ`, defined by $(Tf)(x) = \int_X f(y)\,\kappa(x, dy)$. -/
def markovFuncOp (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ] :
    BoundedMeasurableFun X →L[ℝ] BoundedMeasurableFun X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun x ↦ ∫ y, f y ∂(κ x),
          (StronglyMeasurable.integral_kernel
            (Measurable.stronglyMeasurable f.measurable)).measurable,
          ⟨‖f‖, fun x ↦ by
            calc |∫ y, f y ∂(κ x)|
              _ = ‖∫ y, f y ∂(κ x)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ y, ‖f y‖ ∂(κ x) := norm_integral_le_integral_norm _
              _ ≤ ∫ _, ‖f‖ ∂(κ x) := integral_mono (f.integrable (κ x)).norm
                  (integrable_const ‖f‖) fun y ↦ by
                    simpa [Real.norm_eq_abs] using f.abs_apply_le_norm y
              _ = ‖f‖ := by simp⟩⟩
      map_add' := fun f g ↦ by
        ext x
        exact integral_add (f.integrable (κ x)) (g.integrable (κ x))
      map_smul' := fun c f ↦ by
        ext x
        change ∫ y, (c • f) y ∂(κ x) = c * ∫ y, f y ∂(κ x)
        exact integral_smul c (f : X → ℝ) }
    1 fun f ↦ by
      rw [one_mul]
      refine (norm_le (norm_nonneg f)).2 fun x ↦ ?_
      calc |∫ y, f y ∂(κ x)| = ‖∫ y, f y ∂(κ x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖f y‖ ∂(κ x) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖f‖ ∂(κ x) := integral_mono (f.integrable (κ x)).norm (integrable_const ‖f‖)
            fun y ↦ by simpa [Real.norm_eq_abs] using f.abs_apply_le_norm y
        _ = ‖f‖ := by simp

@[simp, grind =]
theorem markovFuncOp_apply (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    (f : BoundedMeasurableFun X) (x : X) :
    markovFuncOp κ f x = ∫ y, f y ∂(κ x) := by
  unfold markovFuncOp
  rfl

theorem norm_markovFuncOp_le_one (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    ‖markovFuncOp κ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun f ↦ by
    rw [one_mul]
    refine (norm_le (norm_nonneg f)).2 fun x ↦ ?_
    calc |∫ y, f y ∂(κ x)| = ‖∫ y, f y ∂(κ x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖f y‖ ∂(κ x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖f‖ ∂(κ x) := integral_mono (f.integrable (κ x)).norm (integrable_const ‖f‖)
          fun y ↦ by simpa [Real.norm_eq_abs] using f.abs_apply_le_norm y
      _ = ‖f‖ := by simp

@[simp]
theorem markovFuncOp_one (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ] :
    markovFuncOp κ 1 = 1 := by
  ext x
  simp [markovFuncOp_apply]

theorem markovFuncOp_nonneg (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {f : BoundedMeasurableFun X} (hf : 0 ≤ f) :
    0 ≤ markovFuncOp κ f := fun x ↦ by
  rw [markovFuncOp_apply]
  exact integral_nonneg fun y ↦ hf y

theorem markovFuncOp_mono (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {f g : BoundedMeasurableFun X} (hfg : f ≤ g) :
    markovFuncOp κ f ≤ markovFuncOp κ g := fun x ↦ by
  rw [markovFuncOp_apply, markovFuncOp_apply]
  exact integral_mono (f.integrable (κ x)) (g.integrable (κ x)) hfg

theorem markovFuncOp_indicator (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {s : Set X} (hs : MeasurableSet s) (x : X) :
    markovFuncOp κ (BoundedMeasurableFun.indicator s hs) x = (κ x).real s := by
  rw [markovFuncOp_apply]
  change ∫ y, s.indicator (fun _ ↦ (1 : ℝ)) y ∂(κ x) = (κ x).real s
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

/-- Dual Markov operator $A = T^* : \mathrm{ba}(X, \Sigma) \to \mathrm{ba}(X, \Sigma)$
associated to a Markov kernel `κ`, given on measurable sets by $(A\mu)(E) = \int_X \kappa(x, E)
\, d\mu(x)$. -/
def markovContentOp (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ] :
    BoundedAddContent X →L[ℝ] BoundedAddContent X :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ ofDual ((toDual μ).comp (markovFuncOp κ))
      map_add' := fun μ ν ↦ by
        ext s hs
        simp only [ofDual_apply _ hs, ContinuousLinearMap.comp_apply, toDual_apply,
          baIntegral_add_left, add_apply]
      map_smul' := fun c μ ↦ by
        ext s hs
        simp only [ofDual_apply _ hs, ContinuousLinearMap.comp_apply, toDual_apply,
          RingHom.id_apply, smul_apply]
        exact baIntegral_smul_left c μ (markovFuncOp κ (BoundedMeasurableFun.indicator s hs)) }
    1 fun μ ↦ by
      rw [one_mul]
      change ‖ofDual ((toDual μ).comp (markovFuncOp κ))‖ ≤ ‖μ‖
      rw [norm_ofDual]
      calc ‖(toDual μ).comp (markovFuncOp κ)‖
        _ ≤ ‖toDual μ‖ * ‖markovFuncOp κ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖μ‖ * 1 := by
            rw [norm_toDual]
            exact mul_le_mul_of_nonneg_left (norm_markovFuncOp_le_one κ) (norm_nonneg μ)
        _ = ‖μ‖ := mul_one _

@[simp, grind =]
theorem markovContentOp_apply (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (μ : BoundedAddContent X)
    {s : Set X} (hs : MeasurableSet s) :
    markovContentOp κ μ s = baIntegral μ (markovFuncOp κ (BoundedMeasurableFun.indicator s hs)) :=
  ofDual_apply _ hs

theorem markovContentOp_nonneg (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    0 ≤ markovContentOp κ μ := fun s hs ↦ by
  rw [markovContentOp_apply κ μ hs]
  refine baIntegral_nonneg hμ (markovFuncOp_nonneg κ fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [hx]

theorem markovContentOp_apply_univ (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (μ : BoundedAddContent X) :
    markovContentOp κ μ Set.univ = μ Set.univ := by
  rw [markovContentOp_apply κ μ MeasurableSet.univ, BoundedMeasurableFun.indicator_univ,
    markovFuncOp_one, baIntegral_one]

theorem norm_markovContentOp_of_nonneg (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    ‖markovContentOp κ μ‖ = ‖μ‖ := by
  rw [norm_eq_univ_of_nonneg (markovContentOp_nonneg κ hμ), markovContentOp_apply_univ,
    norm_eq_univ_of_nonneg hμ]

theorem norm_markovContentOp_le_one (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    ‖markovContentOp κ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun μ ↦ by
    rw [one_mul]
    change ‖ofDual ((toDual μ).comp (markovFuncOp κ))‖ ≤ ‖μ‖
    rw [norm_ofDual]
    calc ‖(toDual μ).comp (markovFuncOp κ)‖
      _ ≤ ‖toDual μ‖ * ‖markovFuncOp κ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖μ‖ * 1 := by
          rw [norm_toDual]
          exact mul_le_mul_of_nonneg_left (norm_markovFuncOp_le_one κ) (norm_nonneg μ)
      _ = ‖μ‖ := mul_one _

/-- Duality identity $\int_X Tf \, d\mu = \int_X f \, d(A\mu)$. -/
theorem baIntegral_markovFuncOp (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (μ : BoundedAddContent X)
    (f : BoundedMeasurableFun X) :
    baIntegral μ (markovFuncOp κ f) = baIntegral (markovContentOp κ μ) f := by
  have hdual : toDual (markovContentOp κ μ) = (toDual μ).comp (markovFuncOp κ) :=
    toDual_ofDual _
  exact (DFunLike.congr_fun hdual f).symm

/-- On a finite measure $\nu$, the dual Markov operator agrees with the Giry-monad mixture
`ν.bind κ`. -/
theorem markovContentOp_ofMeasure (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (ν : Measure X) [IsFiniteMeasure ν] :
    markovContentOp κ (ofMeasure ν) = ofMeasure (ν.bind κ) := by
  ext s hs
  rw [markovContentOp_apply κ (ofMeasure ν) hs, baIntegral_ofMeasure ν,
    ofMeasure_apply (ν.bind κ) hs]
  simp_rw [markovFuncOp_indicator κ hs]
  exact (Measure.bind_apply_real κ.aemeasurable hs
    (ae_of_all ν fun x ↦ measure_ne_top (κ x) s)).symm

private lemma isCountablyAdditive_markovContentOp_of_nonneg
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (hμ0 : 0 ≤ μ) (hμ : μ.IsCountablyAdditive) :
    (markovContentOp κ μ).IsCountablyAdditive := by
  let ν : Measure X := Measure.ofMeasurable (fun s _ ↦ ENNReal.ofReal (μ s)) (by simp)
    fun f hf hdisj ↦ by
      have hsum : HasSum (fun n ↦ μ (f n)) (μ (⋃ n, f n)) :=
        (isCountablyAdditive_def μ).mp hμ f hf hdisj
      rw [← hsum.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hμ0 (f n) (hf n)) hsum.summable]
  have hfin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hμν : ofMeasure ν = μ := by
    ext s hs
    rw [ofMeasure_apply ν hs, measureReal_def, Measure.ofMeasurable_apply s hs,
      ENNReal.toReal_ofReal (hμ0 s hs)]
  rw [← hμν, markovContentOp_ofMeasure κ ν]
  exact isCountablyAdditive_ofMeasure (ν.bind κ)

/-- The dual Markov operator preserves countable additivity: $A(\mathrm{ca}(X, \Sigma)) \subseteq
\mathrm{ca}(X, \Sigma)$. -/
theorem IsCountablyAdditive.markovContentOp (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X}
    (hμ : μ.IsCountablyAdditive) :
    (markovContentOp κ μ).IsCountablyAdditive := by
  have hsplit : μ = μ.posPart - μ.negPart := (posPart_sub_negPart μ).symm
  rw [hsplit, map_sub, ← mem_caSubmodule_iff]
  exact (caSubmodule X).sub_mem
    (mem_caSubmodule_iff.mpr
      (isCountablyAdditive_markovContentOp_of_nonneg κ μ.posPart_nonneg hμ.posPart))
    (mem_caSubmodule_iff.mpr
      (isCountablyAdditive_markovContentOp_of_nonneg κ μ.negPart_nonneg hμ.negPart))

/-- The set of $A$-invariant finitely additive probability measures for a Markov kernel `κ`. -/
def markovProbInvariantSet (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] : Set (BoundedAddContent X) :=
  {μ ∈ probSimplex X | markovContentOp κ μ = μ}

@[grind =]
theorem mem_markovProbInvariantSet_iff (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X} :
    μ ∈ markovProbInvariantSet κ ↔ μ ∈ probSimplex X ∧ markovContentOp κ μ = μ := by
  unfold markovProbInvariantSet
  rfl

theorem convex_markovProbInvariantSet (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    Convex ℝ (markovProbInvariantSet κ) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨convex_probSimplex X hμ.1 hν.1 ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, hμ.2, hν.2]

private lemma norm_markovFuncOp_pow_le (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (f : BoundedMeasurableFun X) :
    ∀ k : ℕ, ‖((markovFuncOp κ) ^ k) f‖ ≤ ‖f‖
  | 0 => le_rfl
  | k + 1 => by
      rw [pow_succ']
      change ‖markovFuncOp κ (((markovFuncOp κ) ^ k) f)‖ ≤ ‖f‖
      calc ‖markovFuncOp κ (((markovFuncOp κ) ^ k) f)‖
        _ ≤ ‖markovFuncOp κ‖ * ‖((markovFuncOp κ) ^ k) f‖ :=
            (markovFuncOp κ).le_opNorm _
        _ ≤ 1 * ‖f‖ := mul_le_mul (norm_markovFuncOp_le_one κ)
            (norm_markovFuncOp_pow_le κ f k) (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _

private lemma markovFuncOp_pow_one (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    ∀ k : ℕ, ((markovFuncOp κ) ^ k) (1 : BoundedMeasurableFun X) = 1
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ']
      change markovFuncOp κ (((markovFuncOp κ) ^ k) 1) = 1
      rw [markovFuncOp_pow_one κ k, markovFuncOp_one]

private lemma markovFuncOp_pow_sum_sub (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (g : BoundedMeasurableFun X) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((markovFuncOp κ) ^ k) (g - markovFuncOp κ g) =
      g - ((markovFuncOp κ) ^ n) g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, map_sub]
    have hpow : ((markovFuncOp κ) ^ n) (markovFuncOp κ g) = ((markovFuncOp κ) ^ (n + 1)) g := by
      rw [pow_succ]
      rfl
    rw [hpow]
    abel

private lemma abs_le_norm_smul_one_add_sub [Nonempty X] (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (c : ℝ) (g : BoundedMeasurableFun X) :
    |c| ≤ ‖c • (1 : BoundedMeasurableFun X) + (g - markovFuncOp κ g)‖ := by
  let T := markovFuncOp κ
  let h := c • (1 : BoundedMeasurableFun X) + (g - T g)
  have hbd (n : ℕ) : ((n + 1 : ℕ) : ℝ) * |c| ≤ ((n + 1 : ℕ) : ℝ) * ‖h‖ + 2 * ‖g‖ := by
    have hsum : ∑ k ∈ Finset.range (n + 1), (T ^ k) h =
        (((n + 1 : ℕ) : ℝ) * c) • (1 : BoundedMeasurableFun X) + (g - (T ^ (n + 1)) g) := by
      have hterm (k : ℕ) : (T ^ k) h = c • (1 : BoundedMeasurableFun X) + (T ^ k) (g - T g) := by
        rw [map_add, map_smul, markovFuncOp_pow_one κ k]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const]
      rw [Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        markovFuncOp_pow_sum_sub κ g (n + 1)]
    have h1 : (((n + 1 : ℕ) : ℝ) * c) • (1 : BoundedMeasurableFun X) =
        (∑ k ∈ Finset.range (n + 1), (T ^ k) h) - (g - (T ^ (n + 1)) g) := by
      rw [hsum]; abel
    have hnorm_sum : ‖∑ k ∈ Finset.range (n + 1), (T ^ k) h‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖h‖ := by
      calc ‖∑ k ∈ Finset.range (n + 1), (T ^ k) h‖
        _ ≤ ∑ k ∈ Finset.range (n + 1), ‖(T ^ k) h‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range (n + 1), ‖h‖ :=
            Finset.sum_le_sum fun k _ ↦ norm_markovFuncOp_pow_le κ h k
        _ = ((n + 1 : ℕ) : ℝ) * ‖h‖ := by simp
    have hnorm_diff : ‖g - (T ^ (n + 1)) g‖ ≤ 2 * ‖g‖ := by
      calc ‖g - (T ^ (n + 1)) g‖ ≤ ‖g‖ + ‖(T ^ (n + 1)) g‖ := norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add_right (norm_markovFuncOp_pow_le κ g (n + 1)) _
        _ = 2 * ‖g‖ := by ring
    calc ((n + 1 : ℕ) : ℝ) * |c|
      _ = |((n + 1 : ℕ) : ℝ) * c| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
      _ = ‖(((n + 1 : ℕ) : ℝ) * c) • (1 : BoundedMeasurableFun X)‖ := by
          rw [← const_eq_smul_one, norm_const]
      _ = ‖(∑ k ∈ Finset.range (n + 1), (T ^ k) h) - (g - (T ^ (n + 1)) g)‖ := by rw [h1]
      _ ≤ ‖∑ k ∈ Finset.range (n + 1), (T ^ k) h‖ + ‖g - (T ^ (n + 1)) g‖ := norm_sub_le _ _
      _ ≤ ((n + 1 : ℕ) : ℝ) * ‖h‖ + 2 * ‖g‖ := add_le_add hnorm_sum hnorm_diff
  have hdiv (n : ℕ) : |c| ≤ ‖h‖ + (2 * ‖g‖) / ((n + 1 : ℕ) : ℝ) := by
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ hn
    calc |c| * ((n + 1 : ℕ) : ℝ)
      _ = ((n + 1 : ℕ) : ℝ) * |c| := mul_comm _ _
      _ ≤ ((n + 1 : ℕ) : ℝ) * ‖h‖ + 2 * ‖g‖ := hbd n
      _ = (‖h‖ + (2 * ‖g‖) / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
          field_simp [hn.ne']
  have htend : Tendsto (fun n : ℕ ↦ ‖h‖ + (2 * ‖g‖) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (‖h‖ + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rw [add_zero] at htend
  exact ge_of_tendsto' htend hdiv

/-- **Šidak's existence theorem**: every Markov transition kernel on a nonempty measurable space
admits at least one invariant finitely additive probability measure. -/
theorem nonempty_markovProbInvariantSet [Nonempty X] (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    (markovProbInvariantSet κ).Nonempty := by
  let T := markovFuncOp κ
  let p : Submodule ℝ (BoundedMeasurableFun X) :=
    { carrier := {h | ∃ (c : ℝ) (g : BoundedMeasurableFun X), h = c • 1 + (g - T g)}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, g₁, rfl⟩ ⟨c₂, g₂, rfl⟩
        refine ⟨c₁ + c₂, g₁ + g₂, ?_⟩
        rw [map_add, add_smul]
        abel
      smul_mem' := by
        rintro a _ ⟨c, g, rfl⟩
        refine ⟨a * c, a • g, ?_⟩
        rw [map_smul, smul_add, smul_sub, smul_smul] }
  have hcoeff_unique : ∀ {c₁ c₂ : ℝ} {g₁ g₂ : BoundedMeasurableFun X},
      c₁ • (1 : BoundedMeasurableFun X) + (g₁ - T g₁) = c₂ • 1 + (g₂ - T g₂) → c₁ = c₂ := by
    intro c₁ c₂ g₁ g₂ h
    have hdiff : (c₁ - c₂) • (1 : BoundedMeasurableFun X) + ((g₁ - g₂) - T (g₁ - g₂)) = 0 := by
      rw [map_sub, sub_smul]
      linear_combination h
    have h0 := abs_le_norm_smul_one_add_sub κ (c₁ - c₂) (g₁ - g₂)
    rw [hdiff, norm_zero] at h0
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  let coeff (h : p) : ℝ := h.property.choose
  have hcoeff_eq (h : p) {c : ℝ} {g : BoundedMeasurableFun X}
      (heq : (h : BoundedMeasurableFun X) = c • 1 + (g - T g)) :
      coeff h = c :=
    hcoeff_unique (h.property.choose_spec.choose_spec.symm.trans heq)
  let ℓ₀_lin : p →ₗ[ℝ] ℝ :=
    { toFun := coeff
      map_add' := fun h₁ h₂ ↦ by
        obtain ⟨c₁, g₁, hg₁⟩ := h₁.property
        obtain ⟨c₂, g₂, hg₂⟩ := h₂.property
        rw [hcoeff_eq h₁ hg₁, hcoeff_eq h₂ hg₂]
        exact hcoeff_eq (h₁ + h₂) (c := c₁ + c₂) (g := g₁ + g₂) (by
          rw [Submodule.coe_add, hg₁, hg₂, map_add, add_smul]
          abel)
      map_smul' := fun a h ↦ by
        obtain ⟨c, g, hg⟩ := h.property
        rw [hcoeff_eq h hg, RingHom.id_apply, smul_eq_mul]
        exact hcoeff_eq (a • h) (by
          have hTa : T (a • g) = a • T g := map_smul T a g
          rw [Submodule.coe_smul, hg, hTa]
          ext x
          change a * (c * (1 : BoundedMeasurableFun X) x + (g x - T g x)) =
            a * c * (1 : BoundedMeasurableFun X) x + (a * g x - a * T g x)
          ring) }
  let ℓ₀ : StrongDual ℝ p :=
    LinearMap.mkContinuous ℓ₀_lin 1 fun h ↦ by
      obtain ⟨c, g, hg⟩ := h.property
      rw [one_mul, Real.norm_eq_abs]
      change |coeff h| ≤ ‖h‖
      rw [hcoeff_eq h hg]
      calc |c| ≤ ‖c • (1 : BoundedMeasurableFun X) + (g - T g)‖ :=
          abs_le_norm_smul_one_add_sub κ c g
        _ = ‖(h : BoundedMeasurableFun X)‖ := by rw [hg]
        _ = ‖h‖ := rfl
  have hℓ₀_norm : ‖ℓ₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one fun h ↦ by
    obtain ⟨c, g, hg⟩ := h.property
    rw [one_mul, Real.norm_eq_abs]
    change |coeff h| ≤ ‖h‖
    rw [hcoeff_eq h hg]
    calc |c| ≤ ‖c • (1 : BoundedMeasurableFun X) + (g - T g)‖ :=
        abs_le_norm_smul_one_add_sub κ c g
      _ = ‖(h : BoundedMeasurableFun X)‖ := by rw [hg]
      _ = ‖h‖ := rfl
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq p ℓ₀
  have h1p : (1 : BoundedMeasurableFun X) ∈ p := ⟨1, 0, by simp⟩
  have hΛ1 : Λ 1 = 1 := by
    have h := hΛ_ext ⟨1, h1p⟩
    change Λ 1 = ℓ₀ ⟨1, h1p⟩ at h
    rw [h]
    exact hcoeff_eq ⟨1, h1p⟩ (c := 1) (g := 0) (by simp)
  have hΛ_inv (g : BoundedMeasurableFun X) : Λ (T g) = Λ g := by
    have hgp : g - T g ∈ p := ⟨0, g, by simp⟩
    have h := hΛ_ext ⟨g - T g, hgp⟩
    change Λ (g - T g) = ℓ₀ ⟨g - T g, hgp⟩ at h
    have h0 : ℓ₀ ⟨g - T g, hgp⟩ = 0 := hcoeff_eq ⟨g - T g, hgp⟩ (c := 0) (g := g) (by simp)
    rw [h0, map_sub] at h
    linarith
  let μ : BoundedAddContent X := ofDual Λ
  refine ⟨μ, mem_probSimplex_iff.mpr ⟨fun s hs ↦ ?_, ?_⟩, ?_⟩
  · have hnorm_compl : ‖1 - BoundedMeasurableFun.indicator s hs‖ ≤ 1 := by
      rw [← indicator_compl s hs]
      exact norm_indicator_le_one sᶜ hs.compl
    have hle : 1 - μ s ≤ 1 := by
      calc 1 - μ s = Λ 1 - Λ (BoundedMeasurableFun.indicator s hs) := by rw [hΛ1, ofDual_apply _ hs]
        _ = Λ (1 - BoundedMeasurableFun.indicator s hs) := (map_sub Λ _ _).symm
        _ ≤ |Λ (1 - BoundedMeasurableFun.indicator s hs)| := le_abs_self _
        _ ≤ ‖Λ‖ * ‖1 - BoundedMeasurableFun.indicator s hs‖ := Λ.le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul (hΛ_norm.le.trans hℓ₀_norm) hnorm_compl (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    change 0 ≤ μ s
    linarith
  · rw [ofDual_apply _ MeasurableSet.univ, BoundedMeasurableFun.indicator_univ, hΛ1]
  · ext s hs
    rw [markovContentOp_apply κ μ hs, ← toDual_apply, toDual_ofDual,
      hΛ_inv (BoundedMeasurableFun.indicator s hs), ofDual_apply _ hs]

end MarkovOperators

end BoundedAddContent

end PaperLib.MeasureTheory
