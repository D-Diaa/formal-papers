module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.Analysis.OperatorAlgebraClassification.QwepTsirelson
import Mathlib.Algebra.Star.CHSH
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Binary and Bipartite Nonlocal Boxes, CHSH Functionals, and Correlation Hierarchy

This module defines the general bipartite no-signaling set $\mathcal{NS}$ and local polytope
$\mathcal{L}$ on top of `CStarAlgebra.BipartiteCorrelation` (with equivalence between finite
convex hulls of deterministic strategies and integral hidden-variable decompositions), specializes
to binary CHSH boxes (`PR`, `P₀`, `P₁`, `SR`, `I`, the $16$ local and $8$ nonlocal extremal
vertices, and the $8$ CHSH game winning probabilities), and proves the strict inclusion chain
$\mathcal{L} \subsetneq C_q \subseteq C_{qa} \subseteq C_{qc} \subsetneq \mathcal{NS}$ under
standard Lean axioms via Tsirelson's bound and an explicit two-qubit Bell witness.

## Main declarations

- `CommunicationComplexity.IsNoSignaling`, `CommunicationComplexity.NoSignalingSet`,
  `CommunicationComplexity.convex_noSignalingSet`,
  `CommunicationComplexity.isClosed_noSignalingSet`,
  `CommunicationComplexity.isCompact_noSignalingSet`,
  `CommunicationComplexity.commutingOperatorCorrelations_subset_noSignalingSet`,
  `CommunicationComplexity.approxTensorCorrelations_subset_noSignalingSet`.
- `CommunicationComplexity.localDetBox`, `CommunicationComplexity.LocalCorrelations`,
  `CommunicationComplexity.localCorrelations_subset_noSignalingSet`,
  `CommunicationComplexity.isCompact_localCorrelations`,
  `CommunicationComplexity.mem_localCorrelations_iff_exists_integral`,
  `CommunicationComplexity.localCorrelations_subset_finiteTensorCorrelations`.
- `CommunicationComplexity.BinaryBox`, `CommunicationComplexity.prBox`,
  `CommunicationComplexity.detZeroBox`, `CommunicationComplexity.detOneBox`,
  `CommunicationComplexity.sharedRandBox`, `CommunicationComplexity.fullyMixedBox`,
  `CommunicationComplexity.localExtremeBox`, `CommunicationComplexity.nonlocalExtremeBox`.
- `CommunicationComplexity.chshWinProb`, `CommunicationComplexity.chshPrimeWinProb`,
  `CommunicationComplexity.chshDoublePrimeWinProb`,
  `CommunicationComplexity.chshVariantWinProb`,
  `CommunicationComplexity.eq_prBox_of_chshWinProb_eq_one`,
  `CommunicationComplexity.chshVariantWinProb_le_three_fourths_of_mem_local`,
  `CommunicationComplexity.tsirelson_chshWinProb_le_of_mem_commutingOperator`,
  `CommunicationComplexity.tsirelsonBellBox`,
  `CommunicationComplexity.localCorrelations_ssubset_finiteTensorCorrelations`,
  `CommunicationComplexity.commutingOperatorCorrelations_ssubset_noSignalingSet`.
-/

public section

noncomputable section

namespace CommunicationComplexity

open scoped ComplexOrder InnerProductSpace
open CStarAlgebra

section BipartiteSets

variable {X Y A B : Type*}

/-- A bipartite correlation table `P : BipartiteCorrelation X Y A B` is **no-signaling** if every
entry is nonnegative, every input pair `(x, y)` sums to `1`, and each party's marginal distribution
is independent of the other party's input. -/
def IsNoSignaling [Fintype A] [Fintype B] (P : BipartiteCorrelation X Y A B) : Prop :=
  (∀ x y a b, 0 ≤ P x y a b) ∧
    (∀ x y, ∑ a : A, ∑ b : B, P x y a b = 1) ∧
    (∀ x y₁ y₂ a, ∑ b : B, P x y₁ a b = ∑ b : B, P x y₂ a b) ∧
    (∀ x₁ x₂ y b, ∑ a : A, P x₁ y a b = ∑ a : A, P x₂ y a b)

/-- Definitional unfolding of `IsNoSignaling`. -/
theorem isNoSignaling_def [Fintype A] [Fintype B] (P : BipartiteCorrelation X Y A B) :
    IsNoSignaling P =
      ((∀ x y a b, 0 ≤ P x y a b) ∧
        (∀ x y, ∑ a : A, ∑ b : B, P x y a b = 1) ∧
        (∀ x y₁ y₂ a, ∑ b : B, P x y₁ a b = ∑ b : B, P x y₂ a b) ∧
        (∀ x₁ x₂ y b, ∑ a : A, P x₁ y a b = ∑ a : A, P x₂ y a b)) := by rfl

/-- Characterization of `IsNoSignaling`. -/
@[simp, grind =] theorem isNoSignaling_iff [Fintype A] [Fintype B]
    {P : BipartiteCorrelation X Y A B} :
    IsNoSignaling P ↔
      (∀ x y a b, 0 ≤ P x y a b) ∧
        (∀ x y, ∑ a : A, ∑ b : B, P x y a b = 1) ∧
        (∀ x y₁ y₂ a, ∑ b : B, P x y₁ a b = ∑ b : B, P x y₂ a b) ∧
        (∀ x₁ x₂ y b, ∑ a : A, P x₁ y a b = ∑ a : A, P x₂ y a b) := by rfl

variable (X Y A B) in
/-- The set of all no-signaling bipartite correlations `NoSignalingSet X Y A B`. -/
def NoSignalingSet [Fintype A] [Fintype B] : Set (BipartiteCorrelation X Y A B) :=
  {P | IsNoSignaling P}

/-- Definitional unfolding of `NoSignalingSet`. -/
theorem noSignalingSet_def [Fintype A] [Fintype B] :
    NoSignalingSet X Y A B = {P | IsNoSignaling P} := by rfl

/-- Membership characterization of `NoSignalingSet`. -/
@[simp, grind =] theorem mem_noSignalingSet_iff [Fintype A] [Fintype B]
    {P : BipartiteCorrelation X Y A B} :
    P ∈ NoSignalingSet X Y A B ↔ IsNoSignaling P := by rfl

/-- `NoSignalingSet X Y A B` is convex. -/
theorem convex_noSignalingSet (X Y A B : Type*) [Fintype A] [Fintype B] :
    Convex ℝ (NoSignalingSet X Y A B) := by
  rintro P hP Q hQ s t hs ht hst
  refine ⟨fun x y a b ↦ ?_, fun x y ↦ ?_, fun x y₁ y₂ a ↦ ?_, fun x₁ x₂ y b ↦ ?_⟩
  · exact add_nonneg (mul_nonneg hs (hP.1 x y a b)) (mul_nonneg ht (hQ.1 x y a b))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hP.2.1 x y, hQ.2.1 x y]; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hP.2.2.1 x y₁ y₂ a, hQ.2.2.1 x y₁ y₂ a]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hP.2.2.2 x₁ x₂ y b, hQ.2.2.2 x₁ x₂ y b]

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `NoSignalingSet X Y A B` is closed in the product topology. -/
theorem isClosed_noSignalingSet (X Y A B : Type*) [Fintype A] [Fintype B] :
    IsClosed (NoSignalingSet X Y A B) := by
  have heq : NoSignalingSet X Y A B =
      (⋂ (x : X) (y : Y) (a : A) (b : B), {P : BipartiteCorrelation X Y A B | 0 ≤ P x y a b}) ∩
      (⋂ (x : X) (y : Y), {P | ∑ a : A, ∑ b : B, P x y a b = 1}) ∩
      (⋂ (x : X) (y₁ : Y) (y₂ : Y) (a : A),
        {P | ∑ b : B, P x y₁ a b = ∑ b : B, P x y₂ a b}) ∩
      (⋂ (x₁ : X) (x₂ : X) (y : Y) (b : B),
        {P | ∑ a : A, P x₁ y a b = ∑ a : A, P x₂ y a b}) := by
    ext P; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_noSignalingSet_iff, isNoSignaling_iff, and_assoc]
  rw [heq]
  have heval (x : X) (y : Y) (a : A) (b : B) :
      Continuous fun P : BipartiteCorrelation X Y A B ↦ P x y a b :=
    (continuous_apply b).comp
      ((continuous_apply a).comp ((continuous_apply y).comp (continuous_apply x)))
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun a ↦
      isClosed_iInter fun b ↦ isClosed_le continuous_const (heval x y a b)
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (continuous_finset_sum_real _ _ fun a _ ↦
        continuous_finset_sum_real _ _ fun b _ ↦ heval x y a b) continuous_const
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun y₁ ↦ isClosed_iInter fun y₂ ↦
      isClosed_iInter fun a ↦ isClosed_eq
        (continuous_finset_sum_real _ _ fun b _ ↦ heval x y₁ a b)
        (continuous_finset_sum_real _ _ fun b _ ↦ heval x y₂ a b)
  · exact isClosed_iInter fun x₁ ↦ isClosed_iInter fun x₂ ↦ isClosed_iInter fun y ↦
      isClosed_iInter fun b ↦ isClosed_eq
        (continuous_finset_sum_real _ _ fun a _ ↦ heval x₁ y a b)
        (continuous_finset_sum_real _ _ fun a _ ↦ heval x₂ y a b)

/-- `NoSignalingSet X Y A B` is compact in the product topology. -/
theorem isCompact_noSignalingSet (X Y A B : Type*) [Fintype A] [Fintype B] :
    IsCompact (NoSignalingSet X Y A B) := by
  let box : Set (BipartiteCorrelation X Y A B) := Set.pi Set.univ fun _ ↦
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_noSignalingSet X Y A B) fun P hP x _ y _ a _ b _ ↦ ?_
  refine ⟨hP.1 x y a b, ?_⟩
  have hle_b : P x y a b ≤ ∑ b' : B, P x y a b' :=
    Finset.single_le_sum (fun b' _ ↦ hP.1 x y a b') (Finset.mem_univ b)
  have hle_a : ∑ b' : B, P x y a b' ≤ ∑ a' : A, ∑ b' : B, P x y a' b' :=
    Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hP.1 x y a' b')
      (Finset.mem_univ a)
  linarith [hP.2.1 x y]

/-- Every commuting-operator quantum correlation is no-signaling: $C_{qc} \subseteq \mathcal{NS}$.
-/
theorem commutingOperatorCorrelations_subset_noSignalingSet (X Y A B : Type*)
    [Fintype A] [Fintype B] :
    CommutingOperatorCorrelations X Y A B ⊆ NoSignalingSet X Y A B := fun _ hp ↦
  ⟨fun x y a b ↦ (mem_Icc_of_mem_commutingOperatorCorrelations hp x y a b).1,
   fun x y ↦ sum_eq_one_of_mem_commutingOperatorCorrelations hp x y,
   fun x y₁ y₂ a ↦ noSignaling_left_of_mem_commutingOperatorCorrelations hp x y₁ y₂ a,
   fun x₁ x₂ y b ↦ noSignaling_right_of_mem_commutingOperatorCorrelations hp x₁ x₂ y b⟩

/-- Every approximate tensor-product quantum correlation is no-signaling:
$C_{qa} \subseteq \mathcal{NS}$. -/
theorem approxTensorCorrelations_subset_noSignalingSet (X Y A B : Type*)
    [Fintype A] [Fintype B] :
    ApproxTensorCorrelations X Y A B ⊆ NoSignalingSet X Y A B :=
  closure_minimal
    ((finiteTensorCorrelations_subset_commutingOperatorCorrelations X Y A B).trans
      (commutingOperatorCorrelations_subset_noSignalingSet X Y A B))
    (isClosed_noSignalingSet X Y A B)

/-- A deterministic local correlation box realizing Alice's strategy `f : X → A` and Bob's
strategy `g : Y → B`. -/
def localDetBox [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) :
    BipartiteCorrelation X Y A B :=
  fun x y a b ↦ if a = f x ∧ b = g y then 1 else 0

/-- Definitional unfolding of `localDetBox`. -/
theorem localDetBox_def [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) :
    localDetBox f g = fun x y a b ↦ if a = f x ∧ b = g y then 1 else 0 := by rfl

/-- Coordinate evaluation of `localDetBox`. -/
@[simp, grind =] theorem localDetBox_apply [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : Y → B) (x : X) (y : Y) (a : A) (b : B) :
    localDetBox f g x y a b = if a = f x ∧ b = g y then 1 else 0 := by rfl

/-- Every deterministic local box is no-signaling. -/
theorem localDetBox_mem_noSignalingSet [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : Y → B) :
    localDetBox f g ∈ NoSignalingSet X Y A B := by
  refine ⟨fun x y a b ↦ ?_, fun x y ↦ ?_, fun x y₁ y₂ a ↦ ?_, fun x₁ x₂ y b ↦ ?_⟩
  · rw [localDetBox_apply]; split_ifs <;> norm_num
  · calc ∑ a : A, ∑ b : B, localDetBox f g x y a b
        = ∑ a : A, if a = f x then ∑ b : B, (if b = g y then (1 : ℝ) else 0) else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : a = f x <;> simp [localDetBox_apply, ha]
      _ = 1 := by simp
  · calc ∑ b : B, localDetBox f g x y₁ a b
        = if a = f x then 1 else 0 := by
            by_cases ha : a = f x <;> simp [localDetBox_apply, ha]
      _ = ∑ b : B, localDetBox f g x y₂ a b := by
            by_cases ha : a = f x <;> simp [localDetBox_apply, ha]
  · calc ∑ a : A, localDetBox f g x₁ y a b
        = if b = g y then 1 else 0 := by
            by_cases hb : b = g y <;> simp [localDetBox_apply, hb]
      _ = ∑ a : A, localDetBox f g x₂ y a b := by
            by_cases hb : b = g y <;> simp [localDetBox_apply, hb]

variable (X Y A B) in
/-- The local correlation polytope $\mathcal{L}(X, Y, A, B)$ defined as the real convex hull of
all deterministic local strategies. -/
def LocalCorrelations [DecidableEq A] [DecidableEq B] : Set (BipartiteCorrelation X Y A B) :=
  convexHull ℝ (Set.range (localDetBox (X := X) (Y := Y) (A := A) (B := B) |>.uncurry))

/-- Definitional unfolding of `LocalCorrelations`. -/
theorem localCorrelations_def [DecidableEq A] [DecidableEq B] :
    LocalCorrelations X Y A B =
      convexHull ℝ
        (Set.range (Function.uncurry (localDetBox (X := X) (Y := Y) (A := A) (B := B)))) := by
  rfl

/-- Characterization of `LocalCorrelations` as convex hull of deterministic local boxes. -/
theorem mem_localCorrelations_iff [DecidableEq A] [DecidableEq B]
    {P : BipartiteCorrelation X Y A B} :
    P ∈ LocalCorrelations X Y A B ↔
      P ∈ convexHull ℝ {Q | ∃ (f : X → A) (g : Y → B), localDetBox f g = Q} := by
  rw [localCorrelations_def, show Set.range (Function.uncurry
    (localDetBox (X := X) (Y := Y) (A := A) (B := B))) =
    {Q | ∃ (f : X → A) (g : Y → B), localDetBox f g = Q} from by
    ext Q; simp [Function.uncurry]]

/-- Every local correlation is no-signaling: $\mathcal{L} \subseteq \mathcal{NS}$. -/
theorem localCorrelations_subset_noSignalingSet (X Y A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    LocalCorrelations X Y A B ⊆ NoSignalingSet X Y A B :=
  convexHull_min (by rintro _ ⟨⟨f, g⟩, rfl⟩; exact localDetBox_mem_noSignalingSet f g)
    (convex_noSignalingSet X Y A B)

/-- `LocalCorrelations X Y A B` is convex. -/
theorem convex_localCorrelations (X Y A B : Type*) [DecidableEq A] [DecidableEq B] :
    Convex ℝ (LocalCorrelations X Y A B) := by
  rw [localCorrelations_def]
  exact convex_convexHull ℝ _

/-- `LocalCorrelations X Y A B` is compact when input and output alphabets are finite. -/
theorem isCompact_localCorrelations (X Y A B : Type*) [Finite X] [Finite Y]
    [DecidableEq A] [DecidableEq B] [Finite A] [Finite B] :
    IsCompact (LocalCorrelations X Y A B) := by
  have : Finite ((X → A) × (Y → B)) := inferInstance
  rw [localCorrelations_def]
  exact (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)

private lemma prod_dist_eq_det_sum {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (p : U → V → ℝ) (hp : ∀ u, ∑ v : V, p u v = 1) (u₀ : U) (v₀ : V) :
    ∑ f : U → V, (if v₀ = f u₀ then ∏ u : U, p u (f u) else 0) = p u₀ v₀ := by
  classical
  have hfact :
      (∑ f : U → V, if v₀ = f u₀ then ∏ u : U, p u (f u) else 0) =
        ∑ f : U → V, ∏ u : U,
          (if u = u₀ then (if v₀ = f u then p u (f u) else 0) else p u (f u)) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hv : v₀ = f u₀
    · simp only [hv, ↓reduceIte]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      by_cases hu : u = u₀
      · simp [hu]
      · simp [hu]
    · simp only [hv, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hv])
  rw [hfact, ← Fintype.prod_sum (fun u v ↦
    if u = u₀ then (if v₀ = v then p u v else 0) else p u v)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
  have h1 : (∑ v : V, if u₀ = u₀ then (if v₀ = v then p u₀ v else 0) else p u₀ v) = p u₀ v₀ := by
    simp
  have h2 : (∏ u ∈ Finset.univ.erase u₀,
      ∑ v : V, if u = u₀ then (if v₀ = v then p u v else 0) else p u v) = 1 := by
    refine Finset.prod_eq_one fun u hu ↦ ?_
    have hne : u ≠ u₀ := Finset.ne_of_mem_erase hu
    simp [hne, hp u]
  rw [h1, h2, mul_one]

private lemma finset_sum_measure_univ {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (m : ι → MeasureTheory.Measure α) :
    (∑ i ∈ t, m i) Set.univ = ∑ i ∈ t, m i Set.univ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, ih]

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (m : ι → MeasureTheory.Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ t, MeasureTheory.Integrable f (m i)) :
    MeasureTheory.Integrable f (∑ i ∈ t, m i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact MeasureTheory.Integrable.add_measure
        (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_real {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (m : ι → MeasureTheory.Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ t, MeasureTheory.Integrable f (m i)) :
    ∫ x, f x ∂(∑ i ∈ t, m i) = ∑ i ∈ t, ∫ x, f x ∂(m i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      have ha : MeasureTheory.Integrable f (m a) := hf a (Finset.mem_insert_self a s)
      have hs : ∀ i ∈ s, MeasureTheory.Integrable f (m i) :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum : MeasureTheory.Integrable f (∑ i ∈ s, m i) :=
        integrable_finset_sum_measure s m f hs
      rw [Finset.sum_insert has, Finset.sum_insert has,
        MeasureTheory.integral_add_measure ha hsum, ih hs]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (t : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ t, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (t : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ t, MeasureTheory.Integrable (f i) μ) :
    ∫ x, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      have ha : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum : MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
        integrable_finset_sum_real μ s f hs
      simp_rw [Finset.sum_insert has]
      rw [MeasureTheory.integral_add ha hsum, ih hs]

/-- Integral hidden-variable characterization of the local polytope $\mathcal{L}(X, Y, A, B)$: a
correlation lies in $\mathcal{L}$ if and only if it is the expectation of product response
distributions over a probability measure space $(\Lambda, \mu)$. -/
theorem mem_localCorrelations_iff_exists_integral [Finite X] [Finite Y] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {P : BipartiteCorrelation X Y A B} :
    P ∈ LocalCorrelations X Y A B ↔
      ∃ (Λ : Type) (_ : MeasurableSpace Λ) (μ : MeasureTheory.Measure Λ)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (pA : Λ → X → A → ℝ) (pB : Λ → Y → B → ℝ),
        (∀ x a, Measurable fun lam ↦ pA lam x a) ∧
        (∀ y b, Measurable fun lam ↦ pB lam y b) ∧
        (∀ lam x a, 0 ≤ pA lam x a) ∧
        (∀ lam x, ∑ a : A, pA lam x a = 1) ∧
        (∀ lam y b, 0 ≤ pB lam y b) ∧
        (∀ lam y, ∑ b : B, pB lam y b = 1) ∧
        (∀ x y a b, P x y a b = ∫ lam, pA lam x a * pB lam y b ∂μ) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let : Fintype Y := Fintype.ofFinite Y
  constructor
  · intro hP
    rw [mem_localCorrelations_iff, convexHull_eq] at hP
    rcases hP with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
    let mS : MeasurableSpace (↥t) := ⊤
    let : MeasurableSingletonClass (↥t) := ⟨fun _ ↦ trivial⟩
    let μ : MeasureTheory.Measure (↥t) :=
      ∑ i ∈ t.attach, ENNReal.ofReal (w i.1) • MeasureTheory.Measure.dirac i
    have hsum_attach : ∑ i ∈ t.attach, w i.1 = 1 := by
      simpa [Finset.sum_attach t (fun i ↦ w i)] using hw1
    have hμ_univ : μ Set.univ = 1 := by
      dsimp [μ]
      rw [finset_sum_measure_univ]
      simp only [smul_apply, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw0 i.1 i.2, hsum_attach, ENNReal.ofReal_one]
    have hprob : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ_univ⟩
    have hchoose : ∀ i : ↥t, ∃ fg : (X → A) × (Y → B), localDetBox fg.1 fg.2 = z i.1 :=
      fun i ↦ by rcases hz i.1 i.2 with ⟨f, g, hfg⟩; exact ⟨(f, g), hfg⟩
    let f : ↥t → X → A := fun i ↦ (Classical.choose (hchoose i)).1
    let g : ↥t → Y → B := fun i ↦ (Classical.choose (hchoose i)).2
    have hfg (i : ↥t) : localDetBox (f i) (g i) = z i.1 := Classical.choose_spec (hchoose i)
    refine ⟨↥t, mS, μ, hprob,
      fun i x a ↦ if a = f i x then 1 else 0,
      fun i y b ↦ if b = g i y then 1 else 0,
      fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
      fun _ _ _ ↦ by dsimp only; split_ifs <;> norm_num,
      fun _ _ ↦ by simp,
      fun _ _ _ ↦ by dsimp only; split_ifs <;> norm_num,
      fun _ _ ↦ by simp,
      fun x y a b ↦ ?_⟩
    let integrand : ↥t → ℝ := fun i ↦
      (if a = f i x then (1 : ℝ) else 0) * (if b = g i y then 1 else 0)
    have hint : ∀ i ∈ t.attach,
        MeasureTheory.Integrable integrand
          (ENNReal.ofReal (w i.1) • MeasureTheory.Measure.dirac i) := by
      intro i _
      refine MeasureTheory.Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      exact MeasureTheory.integrable_dirac (by norm_num)
    dsimp [μ]
    rw [integral_finset_sum_measure_real _ _ _ hint]
    simp only [MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, smul_eq_mul]
    rw [Finset.centerMass, hw1, inv_one, one_smul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_attach t (fun i ↦ w i * z i x y a b)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hw0 i.1 i.2), ← hfg i]
    by_cases ha : a = f i x <;> by_cases hb : b = g i y <;> simp [integrand, ha, hb]
  · intro h
    rcases h with ⟨Λ, _, μ, _, pA, pB, hmA, hmB, hpA0, hpA1, hpB0, hpB1, hP⟩
    let wA : Λ → (X → A) → ℝ := fun lam f ↦ ∏ x : X, pA lam x (f x)
    let wB : Λ → (Y → B) → ℝ := fun lam g ↦ ∏ y : Y, pB lam y (g y)
    let W : (X → A) → (Y → B) → ℝ := fun f g ↦ ∫ lam, wA lam f * wB lam g ∂μ
    have hm_wA (f : X → A) : Measurable (fun lam ↦ wA lam f) :=
      Finset.measurable_prod _ fun x _ ↦ hmA x (f x)
    have hm_wB (g : Y → B) : Measurable (fun lam ↦ wB lam g) :=
      Finset.measurable_prod _ fun y _ ↦ hmB y (g y)
    have hpA_le (lam : Λ) (x : X) (a : A) : pA lam x a ≤ 1 := by
      have h := Finset.single_le_sum (fun a' _ ↦ hpA0 lam x a') (Finset.mem_univ a)
      linarith [hpA1 lam x]
    have hpB_le (lam : Λ) (y : Y) (b : B) : pB lam y b ≤ 1 := by
      have h := Finset.single_le_sum (fun b' _ ↦ hpB0 lam y b') (Finset.mem_univ b)
      linarith [hpB1 lam y]
    have hwA_nonneg (lam : Λ) (f : X → A) : 0 ≤ wA lam f :=
      Finset.prod_nonneg fun x _ ↦ hpA0 lam x (f x)
    have hwB_nonneg (lam : Λ) (g : Y → B) : 0 ≤ wB lam g :=
      Finset.prod_nonneg fun y _ ↦ hpB0 lam y (g y)
    have hwA_le_one (lam : Λ) (f : X → A) : wA lam f ≤ 1 :=
      Finset.prod_le_one₀ (fun x _ ↦ hpA0 lam x (f x)) fun x _ ↦ hpA_le lam x (f x)
    have hwB_le_one (lam : Λ) (g : Y → B) : wB lam g ≤ 1 :=
      Finset.prod_le_one₀ (fun y _ ↦ hpB0 lam y (g y)) fun y _ ↦ hpB_le lam y (g y)
    have hint (f : X → A) (g : Y → B) :
        MeasureTheory.Integrable (fun lam ↦ wA lam f * wB lam g) μ :=
      MeasureTheory.Integrable.of_bound ((hm_wA f).mul (hm_wB g)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun lam ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hwA_nonneg lam f) (hwB_nonneg lam g))]
          nlinarith [hwA_nonneg lam f, hwA_le_one lam f, hwB_nonneg lam g, hwB_le_one lam g])
    have hsum_fg (lam : Λ) : ∑ fg : (X → A) × (Y → B), wA lam fg.1 * wB lam fg.2 = 1 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∑ f : X → A, wA lam f = 1 := by
        rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun x _ ↦ hpA1 lam x
      have h2 : ∑ g : Y → B, wB lam g = 1 := by
        rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun y _ ↦ hpB1 lam y
      simp_rw [← Finset.mul_sum, h2, mul_one, h1]
    have hsum1 : ∑ fg : (X → A) × (Y → B), W fg.1 fg.2 = 1 := by
      dsimp [W]
      rw [← integral_finset_sum_real μ Finset.univ _ fun fg _ ↦ hint fg.1 fg.2]
      simp_rw [hsum_fg]; simp [MeasureTheory.measureReal_def]
    have hmem : (Finset.univ : Finset ((X → A) × (Y → B))).centerMass (fun fg ↦ W fg.1 fg.2)
        (fun fg ↦ localDetBox fg.1 fg.2) ∈
        convexHull ℝ {Q | ∃ (f : X → A) (g : Y → B), localDetBox f g = Q} :=
      Finset.centerMass_mem_convexHull Finset.univ
        (fun fg _ ↦ MeasureTheory.integral_nonneg fun lam ↦
          mul_nonneg (hwA_nonneg lam fg.1) (hwB_nonneg lam fg.2))
        (by rw [hsum1]; norm_num)
        (fun fg _ ↦ ⟨fg.1, fg.2, rfl⟩)
    have hPeq : P = (Finset.univ : Finset ((X → A) × (Y → B))).centerMass
        (fun fg ↦ W fg.1 fg.2) (fun fg ↦ localDetBox fg.1 fg.2) := by
      ext x y a b
      rw [Finset.centerMass, hsum1, inv_one, one_smul]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hP x y a b]
      have hexp (lam : Λ) :
          pA lam x a * pB lam y b =
            ∑ fg : (X → A) × (Y → B),
              (wA lam fg.1 * wB lam fg.2) * localDetBox fg.1 fg.2 x y a b := by
        rw [Fintype.sum_prod_type]
        calc pA lam x a * pB lam y b
            = (∑ f : X → A, if a = f x then wA lam f else 0) *
                (∑ g : Y → B, if b = g y then wB lam g else 0) := by
                rw [prod_dist_eq_det_sum (pA lam) (hpA1 lam),
                  prod_dist_eq_det_sum (pB lam) (hpB1 lam)]
          _ = ∑ f : X → A, ∑ g : Y → B,
                (wA lam f * wB lam g) * (if a = f x ∧ b = g y then 1 else 0) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
                by_cases ha : a = f x <;> by_cases hb : b = g y <;> simp [ha, hb]
      simp_rw [hexp]
      rw [integral_finset_sum_real μ Finset.univ _ fun fg _ ↦ (hint fg.1 fg.2).mul_const _]
      refine Finset.sum_congr rfl fun fg _ ↦ ?_
      rw [MeasureTheory.integral_mul_const, mul_comm]
    rw [mem_localCorrelations_iff, hPeq]
    exact hmem

/-- Every deterministic local box is a finite-dimensional tensor quantum correlation. -/
theorem localDetBox_mem_finiteTensorCorrelations {X Y A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) :
    localDetBox f g ∈ FiniteTensorCorrelations X Y A B := by
  let E : X → A → EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    fun x a ↦ if a = f x then 1 else 0
  let F : Y → B → EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    fun y b ↦ if b = g y then 1 else 0
  let ξ : EuclideanSpace ℂ (Fin 1 × Fin 1) := PiLp.single 2 (0, 0) 1
  have hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin 1)) E :=
    ⟨fun x a ↦ by dsimp [E]; split_ifs <;> [exact .one _; exact .zero _],
     fun x a₁ a₂ hne ↦ by dsimp [E]; split_ifs with h1 h2 <;> simp_all,
     fun x ↦ by simp [E]⟩
  have hF : IsCompletePVMSystem (EuclideanSpace ℂ (Fin 1)) F :=
    ⟨fun y b ↦ by dsimp [F]; split_ifs <;> [exact .one _; exact .zero _],
     fun y b₁ b₂ hne ↦ by dsimp [F]; split_ifs with h1 h2 <;> simp_all,
     fun y ↦ by simp [F]⟩
  refine ⟨1, 1, le_rfl, le_rfl, E, F, ξ, hE, hF, by simp [ξ], ?_⟩
  ext x y a b
  rw [localDetBox_apply, pvmCorrelationTable_apply]
  by_cases ha : a = f x <;> by_cases hb : b = g y
  · simp [E, F, ha, hb, ξ]
  · simp [E, F, ha, hb]
  · simp [E, F, ha, hb]
  · simp [E, F, ha, hb]

/-- Every local correlation is a finite-dimensional tensor quantum correlation:
$\mathcal{L} \subseteq C_q$. -/
theorem localCorrelations_subset_finiteTensorCorrelations (X Y A B : Type*)
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    LocalCorrelations X Y A B ⊆ FiniteTensorCorrelations X Y A B :=
  convexHull_min
    (by rintro _ ⟨⟨f, g⟩, rfl⟩; exact localDetBox_mem_finiteTensorCorrelations f g)
    (convex_finiteTensorCorrelations X Y A B)

end BipartiteSets

section BinaryCHSHBoxes

/-- Binary two-input, two-output correlation tables $P(a, b \mid x, y)$. -/
abbrev BinaryBox : Type := BipartiteCorrelation Bool Bool Bool Bool

/-- The Popescu--Rohrlich box $\PR(a, b \mid x, y) = \frac{1}{2}\mathbf{1}_{a \oplus b = xy}$. -/
def prBox : BinaryBox :=
  fun x y a b ↦ if xor a b = (x && y) then (1 / 2 : ℝ) else 0

/-- Definitional unfolding of `prBox`. -/
theorem prBox_def :
    prBox = fun x y a b ↦ if xor a b = (x && y) then (1 / 2 : ℝ) else 0 := by rfl

/-- Coordinate evaluation of `prBox`. -/
@[simp, grind =] theorem prBox_apply (x y a b : Bool) :
    prBox x y a b = if xor a b = (x && y) then (1 / 2 : ℝ) else 0 := by rfl

/-- The deterministic $(0, 0)$ box $\P_0(a, b \mid x, y) = \mathbf{1}_{a = b = 0}$. -/
def detZeroBox : BinaryBox :=
  fun _ _ a b ↦ if a = false ∧ b = false then 1 else 0

/-- Definitional unfolding of `detZeroBox`. -/
theorem detZeroBox_def :
    detZeroBox = fun _ _ a b ↦ if a = false ∧ b = false then 1 else 0 := by rfl

/-- Coordinate evaluation of `detZeroBox`. -/
@[simp, grind =] theorem detZeroBox_apply (x y a b : Bool) :
    detZeroBox x y a b = if a = false ∧ b = false then 1 else 0 := by rfl

/-- The deterministic $(1, 1)$ box $\P_1(a, b \mid x, y) = \mathbf{1}_{a = b = 1}$. -/
def detOneBox : BinaryBox :=
  fun _ _ a b ↦ if a = true ∧ b = true then 1 else 0

/-- Definitional unfolding of `detOneBox`. -/
theorem detOneBox_def :
    detOneBox = fun _ _ a b ↦ if a = true ∧ b = true then 1 else 0 := by rfl

/-- Coordinate evaluation of `detOneBox`. -/
@[simp, grind =] theorem detOneBox_apply (x y a b : Bool) :
    detOneBox x y a b = if a = true ∧ b = true then 1 else 0 := by rfl

/-- The shared randomness box $\SR = \frac{1}{2}(\P_0 + \P_1)$. -/
def sharedRandBox : BinaryBox :=
  (1 / 2 : ℝ) • detZeroBox + (1 / 2 : ℝ) • detOneBox

/-- Definitional unfolding of `sharedRandBox`. -/
theorem sharedRandBox_def :
    sharedRandBox = (1 / 2 : ℝ) • detZeroBox + (1 / 2 : ℝ) • detOneBox := by rfl

/-- Coordinate evaluation of `sharedRandBox`. -/
@[simp, grind =] theorem sharedRandBox_apply (x y a b : Bool) :
    sharedRandBox x y a b = if a = b then (1 / 2 : ℝ) else 0 := by
  rw [sharedRandBox_def]
  cases a <;> cases b <;> norm_num [detZeroBox_apply, detOneBox_apply]

/-- The fully mixed (white-noise) box $\I(a, b \mid x, y) = \frac{1}{4}$. -/
def fullyMixedBox : BinaryBox :=
  fun _ _ _ _ ↦ (1 / 4 : ℝ)

/-- Definitional unfolding of `fullyMixedBox`. -/
theorem fullyMixedBox_def : fullyMixedBox = fun _ _ _ _ ↦ (1 / 4 : ℝ) := by rfl

/-- Coordinate evaluation of `fullyMixedBox`. -/
@[simp, grind =] theorem fullyMixedBox_apply (x y a b : Bool) :
    fullyMixedBox x y a b = (1 / 4 : ℝ) := by rfl

/-- The $16$ local extremal vertices $\P_{\mathrm{L}}^{\mu,\nu,\sigma,\tau}$ of the binary
local polytope, producing $a = \mu x \oplus \nu$ and $b = \sigma y \oplus \tau$. -/
def localExtremeBox (μ ν σ τ : Bool) : BinaryBox :=
  localDetBox (fun x ↦ xor (μ && x) ν) (fun y ↦ xor (σ && y) τ)

/-- Definitional unfolding of `localExtremeBox`. -/
theorem localExtremeBox_def (μ ν σ τ : Bool) :
    localExtremeBox μ ν σ τ = localDetBox (fun x ↦ xor (μ && x) ν) (fun y ↦ xor (σ && y) τ) := by
  rfl

/-- Coordinate evaluation of `localExtremeBox`. -/
@[simp, grind =] theorem localExtremeBox_apply (μ ν σ τ x y a b : Bool) :
    localExtremeBox μ ν σ τ x y a b =
      if a = xor (μ && x) ν ∧ b = xor (σ && y) τ then 1 else 0 := by rfl

/-- The $8$ nonlocal extremal vertices $\P_{\mathrm{NL}}^{\mu,\nu,\sigma}$ of the binary
no-signaling polytope, producing $a \oplus b = xy \oplus \mu x \oplus \nu y \oplus \sigma$ with
uniform marginals. -/
def nonlocalExtremeBox (μ ν σ : Bool) : BinaryBox :=
  fun x y a b ↦
    if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then (1 / 2 : ℝ) else 0

/-- Definitional unfolding of `nonlocalExtremeBox`. -/
theorem nonlocalExtremeBox_def (μ ν σ : Bool) :
    nonlocalExtremeBox μ ν σ = fun x y a b ↦
      if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then (1 / 2 : ℝ) else 0 := by rfl

/-- Coordinate evaluation of `nonlocalExtremeBox`. -/
@[simp, grind =] theorem nonlocalExtremeBox_apply (μ ν σ x y a b : Bool) :
    nonlocalExtremeBox μ ν σ x y a b =
      if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then (1 / 2 : ℝ) else 0 := by rfl

theorem prBox_eq_nonlocalExtremeBox : prBox = nonlocalExtremeBox false false false := by
  ext x y a b; simp

theorem detZeroBox_eq_localExtremeBox : detZeroBox = localExtremeBox false false false false := by
  ext x y a b; simp

theorem detOneBox_eq_localExtremeBox : detOneBox = localExtremeBox false true false true := by
  ext x y a b; simp

theorem localExtremeBox_mem_localCorrelations (μ ν σ τ : Bool) :
    localExtremeBox μ ν σ τ ∈ LocalCorrelations Bool Bool Bool Bool := by
  rw [localExtremeBox_def, mem_localCorrelations_iff]
  exact subset_convexHull ℝ _ ⟨_, _, rfl⟩

theorem localExtremeBox_mem_noSignalingSet (μ ν σ τ : Bool) :
    localExtremeBox μ ν σ τ ∈ NoSignalingSet Bool Bool Bool Bool :=
  localCorrelations_subset_noSignalingSet _ _ _ _ (localExtremeBox_mem_localCorrelations μ ν σ τ)

theorem detZeroBox_mem_localCorrelations :
    detZeroBox ∈ LocalCorrelations Bool Bool Bool Bool := by
  rw [detZeroBox_eq_localExtremeBox]; exact localExtremeBox_mem_localCorrelations _ _ _ _

theorem detOneBox_mem_localCorrelations :
    detOneBox ∈ LocalCorrelations Bool Bool Bool Bool := by
  rw [detOneBox_eq_localExtremeBox]; exact localExtremeBox_mem_localCorrelations _ _ _ _

theorem sharedRandBox_mem_localCorrelations :
    sharedRandBox ∈ LocalCorrelations Bool Bool Bool Bool := by
  rw [sharedRandBox_def]
  exact (convex_localCorrelations _ _ _ _) detZeroBox_mem_localCorrelations
    detOneBox_mem_localCorrelations (by norm_num) (by norm_num) (by norm_num)

theorem fullyMixedBox_mem_localCorrelations :
    fullyMixedBox ∈ LocalCorrelations Bool Bool Bool Bool := by
  have heq : fullyMixedBox =
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • localExtremeBox false false false false +
        (1 / 2 : ℝ) • localExtremeBox false false false true) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • localExtremeBox false true false false +
        (1 / 2 : ℝ) • localExtremeBox false true false true) := by
    ext x y a b; cases a <;> cases b <;> norm_num [localExtremeBox_apply]
  rw [heq]
  exact (convex_localCorrelations _ _ _ _)
    ((convex_localCorrelations _ _ _ _)
      (localExtremeBox_mem_localCorrelations _ _ _ _)
      (localExtremeBox_mem_localCorrelations _ _ _ _) (by norm_num) (by norm_num) (by norm_num))
    ((convex_localCorrelations _ _ _ _)
      (localExtremeBox_mem_localCorrelations _ _ _ _)
      (localExtremeBox_mem_localCorrelations _ _ _ _) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem nonlocalExtremeBox_mem_noSignalingSet (μ ν σ : Bool) :
    nonlocalExtremeBox μ ν σ ∈ NoSignalingSet Bool Bool Bool Bool := by
  refine ⟨fun x y a b ↦ ?_, ?_, ?_, ?_⟩
  · rw [nonlocalExtremeBox_apply]; split_ifs <;> norm_num
  · intro x y; simp only [Fintype.sum_bool, nonlocalExtremeBox_apply]
    cases μ <;> cases ν <;> cases σ <;> cases x <;> cases y <;> norm_num
  · intro x y₁ y₂ a; simp only [Fintype.sum_bool, nonlocalExtremeBox_apply]
    cases μ <;> cases ν <;> cases σ <;> cases x <;> cases y₁ <;> cases y₂ <;> cases a <;> norm_num
  · intro x₁ x₂ y b; simp only [Fintype.sum_bool, nonlocalExtremeBox_apply]
    cases μ <;> cases ν <;> cases σ <;> cases x₁ <;> cases x₂ <;> cases y <;> cases b <;> norm_num

theorem prBox_mem_noSignalingSet : prBox ∈ NoSignalingSet Bool Bool Bool Bool := by
  rw [prBox_eq_nonlocalExtremeBox]; exact nonlocalExtremeBox_mem_noSignalingSet false false false

theorem detZeroBox_mem_noSignalingSet : detZeroBox ∈ NoSignalingSet Bool Bool Bool Bool :=
  localCorrelations_subset_noSignalingSet _ _ _ _ detZeroBox_mem_localCorrelations

theorem detOneBox_mem_noSignalingSet : detOneBox ∈ NoSignalingSet Bool Bool Bool Bool :=
  localCorrelations_subset_noSignalingSet _ _ _ _ detOneBox_mem_localCorrelations

theorem sharedRandBox_mem_noSignalingSet : sharedRandBox ∈ NoSignalingSet Bool Bool Bool Bool :=
  localCorrelations_subset_noSignalingSet _ _ _ _ sharedRandBox_mem_localCorrelations

theorem fullyMixedBox_mem_noSignalingSet : fullyMixedBox ∈ NoSignalingSet Bool Bool Bool Bool :=
  localCorrelations_subset_noSignalingSet _ _ _ _ fullyMixedBox_mem_localCorrelations

/-- Every local deterministic strategy `localDetBox f g` on binary alphabets coincides with one of
the $16$ extremal boxes `localExtremeBox μ ν σ τ`. -/
theorem localDetBox_eq_localExtremeBox (f g : Bool → Bool) :
    localDetBox f g =
      localExtremeBox (xor (f false) (f true)) (f false) (xor (g false) (g true)) (g false) := by
  ext x y a b
  cases hff : f false <;> cases hft : f true <;> cases hgf : g false <;> cases hgt : g true <;>
    cases x <;> cases y <;> simp [hff, hft, hgf, hgt]

/-- The CHSH game variant winning probability
$\mathrm{W}_{\mu,\nu,\sigma}(\P) = \frac{1}{4}\sum_{a \oplus b = xy \oplus \mu x \oplus \nu y
\oplus \sigma} \P(a, b \mid x, y)$. -/
def chshVariantWinProb (μ ν σ : Bool) (P : BinaryBox) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
    if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then P x y a b else 0

/-- Definitional unfolding of `chshVariantWinProb`. -/
theorem chshVariantWinProb_def (μ ν σ : Bool) (P : BinaryBox) :
    chshVariantWinProb μ ν σ P = (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
      if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then P x y a b else 0 := by rfl

/-- The standard CHSH winning probability $\CHSH(\P) = \frac{1}{4}\sum_{a\oplus b = xy}
\P(a, b \mid x, y)$. -/
def chshWinProb (P : BinaryBox) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
    if xor a b = (x && y) then P x y a b else 0

/-- Definitional unfolding of `chshWinProb`. -/
theorem chshWinProb_def (P : BinaryBox) :
    chshWinProb P = (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
      if xor a b = (x && y) then P x y a b else 0 := by rfl

theorem chshWinProb_eq_chshVariantWinProb (P : BinaryBox) :
    chshWinProb P = chshVariantWinProb false false false P := by
  simp [chshWinProb_def, chshVariantWinProb_def]

/-- The reflected CHSH winning probability $\CHSH'(\P) = \frac{1}{4}\sum_{a\oplus b =
(x\oplus 1)(y\oplus 1)} \P(a, b \mid x, y)$. -/
def chshPrimeWinProb (P : BinaryBox) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
    if xor a b = (!x && !y) then P x y a b else 0

/-- Definitional unfolding of `chshPrimeWinProb`. -/
theorem chshPrimeWinProb_def (P : BinaryBox) :
    chshPrimeWinProb P = (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
      if xor a b = (!x && !y) then P x y a b else 0 := by rfl

private lemma chsh_bool_prime (x y a b : Bool) :
    (xor a b = (!x && !y)) =
      (xor a b = xor (x && y) (xor (true && x) (xor (true && y) true))) := by
  cases x <;> cases y <;> cases a <;> cases b <;> rfl

theorem chshPrimeWinProb_eq_chshVariantWinProb (P : BinaryBox) :
    chshPrimeWinProb P = chshVariantWinProb true true true P := by
  rw [chshPrimeWinProb_def, chshVariantWinProb_def]
  simp_rw [chsh_bool_prime]

/-- The second reflected CHSH winning probability $\CHSH''(\P) = \frac{1}{4}\sum_{a\oplus b =
x(y\oplus 1)} \P(a, b \mid x, y)$. -/
def chshDoublePrimeWinProb (P : BinaryBox) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
    if xor a b = (x && !y) then P x y a b else 0

/-- Definitional unfolding of `chshDoublePrimeWinProb`. -/
theorem chshDoublePrimeWinProb_def (P : BinaryBox) :
    chshDoublePrimeWinProb P = (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
      if xor a b = (x && !y) then P x y a b else 0 := by rfl

private lemma chsh_bool_doublePrime (x y a b : Bool) :
    (xor a b = (x && !y)) =
      (xor a b = xor (x && y) (xor (true && x) (xor (false && y) false))) := by
  cases x <;> cases y <;> cases a <;> cases b <;> rfl

theorem chshDoublePrimeWinProb_eq_chshVariantWinProb (P : BinaryBox) :
    chshDoublePrimeWinProb P = chshVariantWinProb true false false P := by
  rw [chshDoublePrimeWinProb_def, chshVariantWinProb_def]
  simp_rw [chsh_bool_doublePrime]

@[simp] theorem chshVariantWinProb_add (μ ν σ : Bool) (P Q : BinaryBox) :
    chshVariantWinProb μ ν σ (P + Q) =
      chshVariantWinProb μ ν σ P + chshVariantWinProb μ ν σ Q := by
  simp only [chshVariantWinProb_def, Pi.add_apply]
  have hterm (x y a b : Bool) :
      (if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then P x y a b + Q x y a b
        else 0) =
      (if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then P x y a b else 0) +
      (if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then Q x y a b else 0) := by
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

@[simp] theorem chshVariantWinProb_smul (μ ν σ : Bool) (c : ℝ) (P : BinaryBox) :
    chshVariantWinProb μ ν σ (c • P) = c * chshVariantWinProb μ ν σ P := by
  simp only [chshVariantWinProb_def, Pi.smul_apply, smul_eq_mul]
  have hterm (x y a b : Bool) :
      (if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then c * P x y a b else 0) =
      c * (if xor a b = xor (x && y) (xor (μ && x) (xor (ν && y) σ)) then P x y a b else 0) := by
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

@[simp] theorem chshWinProb_add (P Q : BinaryBox) :
    chshWinProb (P + Q) = chshWinProb P + chshWinProb Q := by
  simp only [chshWinProb_eq_chshVariantWinProb, chshVariantWinProb_add]

@[simp] theorem chshWinProb_smul (c : ℝ) (P : BinaryBox) :
    chshWinProb (c • P) = c * chshWinProb P := by
  simp only [chshWinProb_eq_chshVariantWinProb, chshVariantWinProb_smul]

@[simp] theorem chshPrimeWinProb_add (P Q : BinaryBox) :
    chshPrimeWinProb (P + Q) = chshPrimeWinProb P + chshPrimeWinProb Q := by
  simp only [chshPrimeWinProb_eq_chshVariantWinProb, chshVariantWinProb_add]

@[simp] theorem chshPrimeWinProb_smul (c : ℝ) (P : BinaryBox) :
    chshPrimeWinProb (c • P) = c * chshPrimeWinProb P := by
  simp only [chshPrimeWinProb_eq_chshVariantWinProb, chshVariantWinProb_smul]

@[simp] theorem chshDoublePrimeWinProb_add (P Q : BinaryBox) :
    chshDoublePrimeWinProb (P + Q) = chshDoublePrimeWinProb P + chshDoublePrimeWinProb Q := by
  simp only [chshDoublePrimeWinProb_eq_chshVariantWinProb, chshVariantWinProb_add]

@[simp] theorem chshDoublePrimeWinProb_smul (c : ℝ) (P : BinaryBox) :
    chshDoublePrimeWinProb (c • P) = c * chshDoublePrimeWinProb P := by
  simp only [chshDoublePrimeWinProb_eq_chshVariantWinProb, chshVariantWinProb_smul]

private lemma chshWinProb_expand (P : BinaryBox) :
    chshWinProb P = (1 / 4 : ℝ) *
      (P false false false false + P false false true true +
       P false true false false + P false true true true +
       P true false false false + P true false true true +
       P true true false true + P true true true false) := by
  rw [chshWinProb_def]
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.xor_true, Bool.xor_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
  ring

private lemma chshPrimeWinProb_expand (P : BinaryBox) :
    chshPrimeWinProb P = (1 / 4 : ℝ) *
      (P false false false true + P false false true false +
       P false true false false + P false true true true +
       P true false false false + P true false true true +
       P true true false false + P true true true true) := by
  rw [chshPrimeWinProb_def]
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.xor_true, Bool.xor_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
    zero_add, add_zero]
  ring

private lemma chshDoublePrimeWinProb_expand (P : BinaryBox) :
    chshDoublePrimeWinProb P = (1 / 4 : ℝ) *
      (P false false false false + P false false true true +
       P false true false false + P false true true true +
       P true false false true + P true false true false +
       P true true false false + P true true true true) := by
  rw [chshDoublePrimeWinProb_def]
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    Bool.xor_true, Bool.xor_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
    zero_add, add_zero]
  ring

@[simp] theorem chshWinProb_prBox : chshWinProb prBox = 1 := by
  rw [chshWinProb_expand]; norm_num

@[simp] theorem chshWinProb_detZeroBox : chshWinProb detZeroBox = 3 / 4 := by
  rw [chshWinProb_expand]; norm_num

@[simp] theorem chshWinProb_detOneBox : chshWinProb detOneBox = 3 / 4 := by
  rw [chshWinProb_expand]; norm_num

@[simp] theorem chshWinProb_sharedRandBox : chshWinProb sharedRandBox = 3 / 4 := by
  simp [sharedRandBox_def]; norm_num

@[simp] theorem chshWinProb_fullyMixedBox : chshWinProb fullyMixedBox = 1 / 2 := by
  rw [chshWinProb_expand]; norm_num

@[simp] theorem chshPrimeWinProb_prBox : chshPrimeWinProb prBox = 1 / 2 := by
  rw [chshPrimeWinProb_expand]; norm_num

@[simp] theorem chshPrimeWinProb_detZeroBox : chshPrimeWinProb detZeroBox = 3 / 4 := by
  rw [chshPrimeWinProb_expand]; norm_num

@[simp] theorem chshPrimeWinProb_detOneBox : chshPrimeWinProb detOneBox = 3 / 4 := by
  rw [chshPrimeWinProb_expand]; norm_num

@[simp] theorem chshPrimeWinProb_sharedRandBox : chshPrimeWinProb sharedRandBox = 3 / 4 := by
  simp [sharedRandBox_def]; norm_num

@[simp] theorem chshPrimeWinProb_fullyMixedBox : chshPrimeWinProb fullyMixedBox = 1 / 2 := by
  rw [chshPrimeWinProb_expand]; norm_num

@[simp] theorem chshDoublePrimeWinProb_prBox : chshDoublePrimeWinProb prBox = 1 / 2 := by
  rw [chshDoublePrimeWinProb_expand]; norm_num

@[simp] theorem chshDoublePrimeWinProb_detZeroBox : chshDoublePrimeWinProb detZeroBox = 3 / 4 := by
  rw [chshDoublePrimeWinProb_expand]; norm_num

@[simp] theorem chshDoublePrimeWinProb_detOneBox : chshDoublePrimeWinProb detOneBox = 3 / 4 := by
  rw [chshDoublePrimeWinProb_expand]; norm_num

/-- Every CHSH box winning the CHSH game with probability $1$ is uniquely the $\PR$ box. -/
theorem eq_prBox_of_chshWinProb_eq_one {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (h1 : chshWinProb P = 1) :
    P = prBox := by
  rcases hP with ⟨hnonneg, hsum, hleft, hright⟩
  have hsum_eq (x y : Bool) : ∑ a : Bool, ∑ b : Bool, P x y a b = 1 := hsum x y
  have hwin_sum :
      (P false false false false + P false false true true) +
      (P false true false false + P false true true true) +
      (P true false false false + P true false true true) +
      (P true true false true + P true true true false) = 4 := by
    rw [chshWinProb_expand] at h1; linarith
  have hcell_00 : P false false false false + P false false true true ≤ 1 := by
    have hp := hsum_eq false false; simp only [Fintype.sum_bool] at hp
    linarith [hnonneg false false false true, hnonneg false false true false]
  have hcell_01 : P false true false false + P false true true true ≤ 1 := by
    have hp := hsum_eq false true; simp only [Fintype.sum_bool] at hp
    linarith [hnonneg false true false true, hnonneg false true true false]
  have hcell_10 : P true false false false + P true false true true ≤ 1 := by
    have hp := hsum_eq true false; simp only [Fintype.sum_bool] at hp
    linarith [hnonneg true false false true, hnonneg true false true false]
  have hcell_11 : P true true false true + P true true true false ≤ 1 := by
    have hp := hsum_eq true true; simp only [Fintype.sum_bool] at hp
    linarith [hnonneg true true false false, hnonneg true true true true]
  have h00 : P false false false true = 0 ∧ P false false true false = 0 ∧
      P false false false false + P false false true true = 1 := by
    have hp := hsum_eq false false; simp only [Fintype.sum_bool] at hp
    have := hnonneg false false false true; have := hnonneg false false true false
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h01 : P false true false true = 0 ∧ P false true true false = 0 ∧
      P false true false false + P false true true true = 1 := by
    have hp := hsum_eq false true; simp only [Fintype.sum_bool] at hp
    have := hnonneg false true false true; have := hnonneg false true true false
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h10 : P true false false true = 0 ∧ P true false true false = 0 ∧
      P true false false false + P true false true true = 1 := by
    have hp := hsum_eq true false; simp only [Fintype.sum_bool] at hp
    have := hnonneg true false false true; have := hnonneg true false true false
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h11 : P true true false false = 0 ∧ P true true true true = 0 ∧
      P true true false true + P true true true false = 1 := by
    have hp := hsum_eq true true; simp only [Fintype.sum_bool] at hp
    have := hnonneg true true false false; have := hnonneg true true true true
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hl10 := hleft true false true false
  have hl00 := hleft false false true false
  have hr00 := hright false true false false
  have hr10 := hright false true true false
  have hr11 := hright false true true true
  simp only [Fintype.sum_bool] at hl10 hl00 hr00 hr10 hr11
  ext x y a b
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp only [prBox_apply, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte] <;> linarith

end BinaryCHSHBoxes

section HierarchyAndTsirelson

private lemma chshVariantWinProb_le_three_fourths_of_localExtremeBox (μ ν σ μ' ν' σ' τ' : Bool) :
    chshVariantWinProb μ ν σ (localExtremeBox μ' ν' σ' τ') ≤ 3 / 4 := by
  rw [chshVariantWinProb_def]
  simp only [localExtremeBox_apply, Fintype.sum_bool]
  cases μ <;> cases ν <;> cases σ <;> cases μ' <;> cases ν' <;> cases σ' <;> cases τ' <;>
    norm_num

/-- Every local correlation satisfies the CHSH Bell inequality $\mathrm{W}_{\mu,\nu,\sigma}(\P)
\le \frac{3}{4}$. -/
theorem chshVariantWinProb_le_three_fourths_of_mem_local (μ ν σ : Bool) {P : BinaryBox}
    (hP : P ∈ LocalCorrelations Bool Bool Bool Bool) :
    chshVariantWinProb μ ν σ P ≤ 3 / 4 := by
  rw [mem_localCorrelations_iff, convexHull_eq] at hP
  rcases hP with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
  rw [Finset.centerMass, hw1, inv_one, one_smul]
  have hlin :
      chshVariantWinProb μ ν σ (∑ i ∈ t, w i • z i) =
        ∑ i ∈ t, w i * chshVariantWinProb μ ν σ (z i) := by
    classical
    clear hw0 hw1 hz
    induction t using Finset.induction_on with
    | empty => simp [chshVariantWinProb_def]
    | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, chshVariantWinProb_add,
          chshVariantWinProb_smul, ih]
  rw [hlin]
  calc ∑ i ∈ t, w i * chshVariantWinProb μ ν σ (z i)
      ≤ ∑ i ∈ t, w i * (3 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw0 i hi)
          rcases hz i hi with ⟨f, g, hfg⟩
          rw [← hfg, localDetBox_eq_localExtremeBox]
          exact chshVariantWinProb_le_three_fourths_of_localExtremeBox _ _ _ _ _ _ _
    _ = 3 / 4 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Every local correlation satisfies $\CHSH(\P) \le \frac{3}{4}$. -/
theorem chshWinProb_le_three_fourths_of_mem_local {P : BinaryBox}
    (hP : P ∈ LocalCorrelations Bool Bool Bool Bool) :
    chshWinProb P ≤ 3 / 4 := by
  rw [chshWinProb_eq_chshVariantWinProb]
  exact chshVariantWinProb_le_three_fourths_of_mem_local false false false hP

private lemma isSelfAdjoint_inv_of_binaryPVM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {E : Bool → H →L[ℂ] H}
    (hsa : ∀ b, IsStarProjection (E b)) (horth : ∀ b₁ b₂, b₁ ≠ b₂ → E b₁ * E b₂ = 0)
    (hsum : E false + E true = 1) :
    (E false - E true) ^ 2 = 1 ∧ star (E false - E true) = E false - E true := by
  have h01 : E false * E true = 0 := horth false true (by decide)
  have h10 : E true * E false = 0 := horth true false (by decide)
  have h00 : E false * E false = E false := (hsa false).isIdempotentElem.eq
  have h11 : E true * E true = E true := (hsa true).isIdempotentElem.eq
  refine ⟨?_, ?_⟩
  · calc (E false - E true) ^ 2
        = E false * E false - E false * E true - E true * E false + E true * E true := by
            rw [sq]; noncomm_ring
      _ = E false + E true := by rw [h00, h01, h10, h11]; abel
      _ = 1 := hsum
  · rw [star_sub, (hsa false).isSelfAdjoint.star_eq, (hsa true).isSelfAdjoint.star_eq]

/-- **Tsirelson's bound**: every commuting-operator quantum correlation satisfies
$\CHSH(\P) \le \frac{2 + \sqrt{2}}{4}$. -/
theorem tsirelson_chshWinProb_le_of_mem_commutingOperator {P : BinaryBox}
    (hP : P ∈ CommutingOperatorCorrelations Bool Bool Bool Bool) :
    chshWinProb P ≤ (2 + Real.sqrt 2) / 4 := by
  rcases hP with ⟨H, _, _, _, E, F, ξ, hE, hF, hcomm, hξ, rfl⟩
  let A : Bool → H →L[ℂ] H := fun x ↦ E x false - E x true
  let B : Bool → H →L[ℂ] H := fun y ↦ F y false - F y true
  have hA (x : Bool) : (A x) ^ 2 = 1 ∧ star (A x) = A x :=
    isSelfAdjoint_inv_of_binaryPVM (hE.1 x) (hE.2.1 x) <| by
      have hs := hE.2.2 x; rw [Fintype.sum_bool, add_comm] at hs; exact hs
  have hB (y : Bool) : (B y) ^ 2 = 1 ∧ star (B y) = B y :=
    isSelfAdjoint_inv_of_binaryPVM (hF.1 y) (hF.2.1 y) <| by
      have hs := hF.2.2 y; rw [Fintype.sum_bool, add_comm] at hs; exact hs
  have hc (x y : Bool) : A x * B y = B y * A x := by
    dsimp [A, B]
    simp only [mul_sub, sub_mul, hcomm]
    abel
  have htuple : IsCHSHTuple (A false) (A true) (B false) (B true) :=
    { A₀_inv := (hA false).1
      A₁_inv := (hA true).1
      B₀_inv := (hB false).1
      B₁_inv := (hB true).1
      A₀_sa := (hA false).2
      A₁_sa := (hA true).2
      B₀_sa := (hB false).2
      B₁_sa := (hB true).2
      A₀B₀_commutes := hc false false
      A₀B₁_commutes := hc false true
      A₁B₀_commutes := hc true false
      A₁B₁_commutes := hc true true }
  have hts := tsirelson_inequality (A false) (A true) (B false) (B true) htuple
  set S : H →L[ℂ] H :=
    A false * B false + A false * B true + A true * B false - A true * B true
  have hpos : (Real.sqrt 2 ^ 3 • (1 : H →L[ℂ] H) - S).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hts)
  have hre : 0 ≤ (⟪ξ, (Real.sqrt 2 ^ 3 • (1 : H →L[ℂ] H) - S) ξ⟫_ℂ).re := by
    rw [← RCLike.re_to_complex]
    exact hpos.re_inner_nonneg_right ξ
  have hnorm : (⟪ξ, ξ⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  have hcorr (x y : Bool) :
      (⟪ξ, (A x * B y) ξ⟫_ℂ).re =
        (⟪ξ, (E x false * F y false) ξ⟫_ℂ).re -
        (⟪ξ, (E x false * F y true) ξ⟫_ℂ).re -
        (⟪ξ, (E x true * F y false) ξ⟫_ℂ).re +
        (⟪ξ, (E x true * F y true) ξ⟫_ℂ).re := by
    have hmul : A x * B y =
        E x false * F y false - E x false * F y true -
        E x true * F y false + E x true * F y true := by
      dsimp [A, B]; noncomm_ring
    rw [hmul]
    simp only [add_apply, sub_apply, inner_add_right, inner_sub_right, Complex.add_re,
      Complex.sub_re]
  have hprob (x y : Bool) :
      (⟪ξ, (E x false * F y false) ξ⟫_ℂ).re +
      (⟪ξ, (E x false * F y true) ξ⟫_ℂ).re +
      (⟪ξ, (E x true * F y false) ξ⟫_ℂ).re +
      (⟪ξ, (E x true * F y true) ξ⟫_ℂ).re = 1 := by
    have h := sum_eq_one_of_mem_commutingOperatorCorrelations
      ⟨H, inferInstance, inferInstance, inferInstance, E, F, ξ, hE, hF, hcomm, hξ, rfl⟩ x y
    simp only [Fintype.sum_bool, pvmCorrelationTable_apply] at h
    linarith
  have hSre : (⟪ξ, S ξ⟫_ℂ).re = 8 * chshWinProb (pvmCorrelationTable E F ξ) - 4 := by
    dsimp [S]
    simp only [add_apply, sub_apply, inner_add_right, inner_sub_right, Complex.add_re,
      Complex.sub_re]
    rw [hcorr false false, hcorr false true, hcorr true false, hcorr true true,
      chshWinProb_expand]
    simp only [pvmCorrelationTable_apply]
    have := hprob false false; have := hprob false true
    have := hprob true false; have := hprob true true
    linarith
  have hbound : (⟪ξ, S ξ⟫_ℂ).re ≤ Real.sqrt 2 ^ 3 := by
    have hsm : (⟪ξ, (Real.sqrt 2 ^ 3 : ℝ) • ξ⟫_ℂ).re = Real.sqrt 2 ^ 3 := by
      rw [← Complex.coe_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hnorm]
      ring
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, hsm] at hre
    linarith
  have hsqrt3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]
  linarith

private def realQubit (a b : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (a : ℂ) else (b : ℂ)

private lemma realQubit_inner (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪realQubit a₁ b₁, realQubit a₂ b₂⟫_ℂ = ((a₁ * a₂ + b₁ * b₂ : ℝ) : ℂ) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, realQubit, RCLike.inner_apply]
  push_cast
  simp only [Complex.conj_ofReal]
  ring

private lemma realQubit_norm (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : ‖realQubit a b‖ = 1 := by
  have hre : (⟪realQubit a b, realQubit a b⟫_ℂ).re = 1 := by
    rw [realQubit_inner, Complex.ofReal_re]; linarith
  have hnorm_sq : ‖realQubit a b‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
    exact hre
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

private lemma rankOne_isStarProjection {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ v v) := by
  refine ⟨?_, ?_⟩
  · change InnerProductSpace.rankOne ℂ v v * InnerProductSpace.rankOne ℂ v v =
      InnerProductSpace.rankOne ℂ v v
    ext w i
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply]
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
    rw [inner_smul_right, hvv, mul_one]
  · change star (InnerProductSpace.rankOne ℂ v v) = InnerProductSpace.rankOne ℂ v v
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext1 w; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]
    rw [← inner_conj_symm u v]; ring

private def realQubitPVM (a b : ℝ) :
    Bool → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  | false => InnerProductSpace.rankOne ℂ (realQubit a b) (realQubit a b)
  | true => InnerProductSpace.rankOne ℂ (realQubit (-b) a) (realQubit (-b) a)

private lemma realQubitPVM_mem_system {c s : Bool → ℝ} (hcs : ∀ q, c q ^ 2 + s q ^ 2 = 1) :
    IsCompletePVMSystem (EuclideanSpace ℂ (Fin 2)) (fun q ↦ realQubitPVM (c q) (s q)) := by
  refine ⟨fun q b ↦ ?_, fun q b₁ b₂ hne ↦ ?_, fun q ↦ ?_⟩
  · cases b
    · exact rankOne_isStarProjection (realQubit_norm (c q) (s q) (hcs q))
    · exact rankOne_isStarProjection (realQubit_norm (-s q) (c q) (by linear_combination hcs q))
  · have h01 : ⟪realQubit (c q) (s q), realQubit (-s q) (c q)⟫_ℂ = 0 := by
      rw [realQubit_inner]; simp; ring
    have h10 : ⟪realQubit (-s q) (c q), realQubit (c q) (s q)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, h01, map_zero]
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · ext w i
      dsimp [realQubitPVM]
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        inner_smul_right, h01, mul_zero, zero_smul, zero_apply]
    · ext w i
      dsimp [realQubitPVM]
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        inner_smul_right, h10, mul_zero, zero_smul, zero_apply]
    · exact (hne rfl).elim
  · rw [Fintype.sum_bool]
    ext w i
    simp only [add_apply, one_apply_eq_self, realQubitPVM, InnerProductSpace.rankOne_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, realQubit,
      RCLike.inner_apply]
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    · simp only [Fin.isValue, h10, ↓reduceIte]
      push_cast
      simp only [map_neg, Complex.conj_ofReal]
      have hsq : ((c q : ℂ) ^ 2 + (s q : ℂ) ^ 2) = 1 := by exact_mod_cast hcs q
      linear_combination (w 0) * hsq
    · simp only [Fin.isValue, h10, ↓reduceIte]
      push_cast
      simp only [map_neg, Complex.conj_ofReal]
      have hsq : ((c q : ℂ) ^ 2 + (s q : ℂ) ^ 2) = 1 := by exact_mod_cast hcs q
      linear_combination (w 1) * hsq

private noncomputable def bellState2 : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
    if p.1 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

private lemma bellState2_norm : ‖bellState2‖ = 1 := by
  have hre : (⟪bellState2, bellState2⟫_ℂ).re = 1 := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bellState2,
      RCLike.inner_apply]
    push_cast
    simp only [Complex.add_re, Complex.mul_re]
    norm_num
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hnorm_sq : ‖bellState2‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
    exact hre
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

private lemma bellState2_born (a₁ b₁ a₂ b₂ : ℝ) :
    (⟪bellState2,
      (tensorLeftCLM (dB := 2)
          (InnerProductSpace.rankOne ℂ (realQubit a₁ b₁) (realQubit a₁ b₁)) *
       tensorRightCLM (dA := 2)
          (InnerProductSpace.rankOne ℂ (realQubit a₂ b₂) (realQubit a₂ b₂)))
        bellState2⟫_ℂ).re = (a₁ * a₂ + b₁ * b₂) ^ 2 / 2 := by
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  simp only [tensorLeftCLM_apply, tensorRightCLM_apply,
    InnerProductSpace.rankOne_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    bellState2, realQubit, RCLike.inner_apply, Fin.isValue, h01, h10, ↓reduceIte,
    PiLp.smul_apply, smul_eq_mul, Complex.conj_ofReal, map_zero, mul_zero, zero_mul, add_zero,
    zero_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- An explicit two-qubit quantum correlation witnessing Tsirelson's maximal CHSH violation
$\CHSH(\P_{\mathrm{T}}) = \frac{2 + \sqrt{2}}{4} > \frac{3}{4}$. -/
def tsirelsonBellBox : BinaryBox :=
  let s2 := 1 / Real.sqrt 2
  let c := Real.sqrt ((2 + Real.sqrt 2) / 4)
  let s := Real.sqrt ((2 - Real.sqrt 2) / 4)
  let cA : Bool → ℝ := fun x ↦ if x then s2 else 1
  let sA : Bool → ℝ := fun x ↦ if x then s2 else 0
  let cB : Bool → ℝ := fun _ ↦ c
  let sB : Bool → ℝ := fun y ↦ if y then -s else s
  pvmCorrelationTable
    (fun x a ↦ tensorLeftCLM (realQubitPVM (cA x) (sA x) a))
    (fun y b ↦ tensorRightCLM (realQubitPVM (cB y) (sB y) b))
    bellState2

private lemma tsirelsonBellBox_def :
    tsirelsonBellBox =
      let s2 := 1 / Real.sqrt 2
      let c := Real.sqrt ((2 + Real.sqrt 2) / 4)
      let s := Real.sqrt ((2 - Real.sqrt 2) / 4)
      let cA : Bool → ℝ := fun x ↦ if x then s2 else 1
      let sA : Bool → ℝ := fun x ↦ if x then s2 else 0
      let cB : Bool → ℝ := fun _ ↦ c
      let sB : Bool → ℝ := fun y ↦ if y then -s else s
      pvmCorrelationTable
        (fun x a ↦ tensorLeftCLM (realQubitPVM (cA x) (sA x) a))
        (fun y b ↦ tensorRightCLM (realQubitPVM (cB y) (sB y) b))
        bellState2 := by rfl

theorem tsirelsonBellBox_mem_finiteTensorCorrelations :
    tsirelsonBellBox ∈ FiniteTensorCorrelations Bool Bool Bool Bool := by
  let s2 := 1 / Real.sqrt 2
  let c := Real.sqrt ((2 + Real.sqrt 2) / 4)
  let s := Real.sqrt ((2 - Real.sqrt 2) / 4)
  let cA : Bool → ℝ := fun x ↦ if x then s2 else 1
  let sA : Bool → ℝ := fun x ↦ if x then s2 else 0
  let cB : Bool → ℝ := fun _ ↦ c
  let sB : Bool → ℝ := fun y ↦ if y then -s else s
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hA (q : Bool) : cA q ^ 2 + sA q ^ 2 = 1 := by
    cases q
    · simp [cA, sA]
    · simp only [cA, sA, s2, ↓reduceIte]
      rw [one_div, inv_pow, hs2]; norm_num
  have hB (q : Bool) : cB q ^ 2 + sB q ^ 2 = 1 := by
    have h2 : Real.sqrt 2 < 2 := by nlinarith
    have hc : c ^ 2 = (2 + Real.sqrt 2) / 4 := Real.sq_sqrt (by linarith [Real.sqrt_nonneg 2])
    have hs : s ^ 2 = (2 - Real.sqrt 2) / 4 := Real.sq_sqrt (by linarith)
    cases q <;> simp only [cB, sB, Bool.false_eq_true, ↓reduceIte, neg_sq] <;> linarith
  exact ⟨2, 2, by decide, by decide,
    fun x a ↦ realQubitPVM (cA x) (sA x) a,
    fun y b ↦ realQubitPVM (cB y) (sB y) b,
    bellState2, realQubitPVM_mem_system hA, realQubitPVM_mem_system hB,
    bellState2_norm, by rw [tsirelsonBellBox_def]⟩

@[simp] theorem chshWinProb_tsirelsonBellBox :
    chshWinProb tsirelsonBellBox = (2 + Real.sqrt 2) / 4 := by
  rw [tsirelsonBellBox_def]
  dsimp only
  rw [chshWinProb_expand]
  simp only [pvmCorrelationTable_apply, realQubitPVM, ↓reduceIte, Bool.false_eq_true,
    bellState2_born]
  set c := Real.sqrt ((2 + Real.sqrt 2) / 4)
  set s := Real.sqrt ((2 - Real.sqrt 2) / 4)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hc_sq : c ^ 2 = (2 + Real.sqrt 2) / 4 := Real.sq_sqrt (by linarith [Real.sqrt_nonneg 2])
  have hs_sq : s ^ 2 = (2 - Real.sqrt 2) / 4 := Real.sq_sqrt (by linarith)
  have hcs_sq : (c * s) ^ 2 = (Real.sqrt 2 / 4) ^ 2 := by
    calc (c * s) ^ 2 = c ^ 2 * s ^ 2 := by ring
      _ = ((2 + Real.sqrt 2) / 4) * ((2 - Real.sqrt 2) / 4) := by rw [hc_sq, hs_sq]
      _ = (4 - Real.sqrt 2 ^ 2) / 16 := by ring
      _ = 2 / 16 := by rw [hs2_sq]; ring
      _ = (Real.sqrt 2 / 4) ^ 2 := by rw [div_pow, hs2_sq]; norm_num
  have hcs : c * s = Real.sqrt 2 / 4 :=
    (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (div_nonneg (Real.sqrt_nonneg _) (by norm_num))).mp hcs_sq
  have hinv_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, hs2_sq]; norm_num
  ring_nf
  rw [hinv_sq, hc_sq, hs_sq]
  linear_combination (1 / 2 : ℝ) * hcs

/-- Strict inclusion of the local polytope in finite-dimensional tensor quantum correlations:
$\mathcal{L} \subsetneq C_q$. -/
theorem localCorrelations_ssubset_finiteTensorCorrelations :
    LocalCorrelations Bool Bool Bool Bool ⊂ FiniteTensorCorrelations Bool Bool Bool Bool := by
  refine ⟨localCorrelations_subset_finiteTensorCorrelations _ _ _ _, fun h ↦ ?_⟩
  have hle :=
    chshWinProb_le_three_fourths_of_mem_local (h tsirelsonBellBox_mem_finiteTensorCorrelations)
  rw [chshWinProb_tsirelsonBellBox] at hle
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Inclusion $C_{qa} \subseteq C_{qc}$ on binary CHSH boxes. -/
theorem approxTensorCorrelations_subset_commutingOperatorCorrelations_bool :
    ApproxTensorCorrelations Bool Bool Bool Bool ⊆
      CommutingOperatorCorrelations Bool Bool Bool Bool :=
  approxTensorCorrelations_subset_commutingOperatorCorrelations Bool Bool Bool Bool

/-- The $\PR$ box is not realizable in $C_{qc}$ (hence neither in $C_{qa}$ nor $C_q$). -/
theorem prBox_not_mem_commutingOperatorCorrelations :
    prBox ∉ CommutingOperatorCorrelations Bool Bool Bool Bool := by
  intro h
  have hle := tsirelson_chshWinProb_le_of_mem_commutingOperator h
  rw [chshWinProb_prBox] at hle
  have hsqrt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Strict inclusion of commuting-operator quantum correlations in the no-signaling polytope:
$C_{qc} \subsetneq \mathcal{NS}$. -/
theorem commutingOperatorCorrelations_ssubset_noSignalingSet :
    CommutingOperatorCorrelations Bool Bool Bool Bool ⊂ NoSignalingSet Bool Bool Bool Bool :=
  ⟨commutingOperatorCorrelations_subset_noSignalingSet _ _ _ _, fun h ↦
    prBox_not_mem_commutingOperatorCorrelations (h prBox_mem_noSignalingSet)⟩

end HierarchyAndTsirelson

end CommunicationComplexity

end

