module

public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Empirical Hamming Covering Numbers and Polynomial-Log Entropy Integrals

Normalized empirical Hamming distances, joint and coordinate-projected Hamming pseudometrics,
supremum covering numbers, product covering bounds, junk-value-safe Hamming entropy integrals,
exponential-polynomial-log entropy bounds, and a nontrivial 1D threshold-class example.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Empirical Hamming Distance and Joint Pseudometrics -/

section EmpHamming
variable {κ X A : Type*}

private lemma inv_card_mul_hammingDist_le_one {α β : Type*} [Fintype α] [DecidableEq β]
    (u v : α → β) : ((Fintype.card α : ℕ) : ℝ)⁻¹ * (hammingDist u v : ℝ) ≤ 1 := by
  by_cases hα : Fintype.card α = 0; · simp [hα]
  have hp : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hammingDist_le_card_fintype)
    (inv_nonneg.mpr hp.le)).trans_eq (inv_mul_cancel₀ hp.ne')

/-- Type synonym for $X \to A$ equipped with the empirical Hamming pseudometric over $x$. -/
@[expose, nolint unusedArguments]
def EmpHamming (A : Type*) (_ : κ → X) : Type _ := X → A

/-- Canonical equivalence between $X \to A$ and `EmpHamming A x`. -/
def toEmpHamming (A : Type*) (x : κ → X) : (X → A) ≃ EmpHamming A x := Equiv.refl _

/-- Definitional expansion of `toEmpHamming`. -/
lemma toEmpHamming_def (A : Type*) (x : κ → X) :
    toEmpHamming A x = Equiv.refl _ := by rw [toEmpHamming]

/-- Forward evaluation of `toEmpHamming`. -/
lemma toEmpHamming_apply (A : Type*) (x : κ → X) (f : X → A) :
    toEmpHamming A x f = f := by rw [toEmpHamming_def]; rfl

/-- Inverse evaluation of `toEmpHamming`. -/
lemma toEmpHamming_symm_apply (A : Type*) (x : κ → X) (u : EmpHamming A x) :
    (toEmpHamming A x).symm u = u := by rw [toEmpHamming_def]; rfl

section
variable [Fintype κ] [DecidableEq A]

/-- Normalized empirical Hamming distance between $f, g : X \to A$ along $x : \kappa \to X$. -/
def empHammingDist (x : κ → X) (f g : X → A) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * (hammingDist (f ∘ x) (g ∘ x) : ℝ)

/-- Definitional expansion of `empHammingDist`. -/
lemma empHammingDist_def (x : κ → X) (f g : X → A) : empHammingDist x f g =
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * (hammingDist (f ∘ x) (g ∘ x) : ℝ) := by rw [empHammingDist]

/-- `empHammingDist` equals the empirical expectation of the disagreement indicator. -/
theorem empHammingDist_eq_empiricalExpectation (x : κ → X) (f g : X → A) :
    empHammingDist x f g = empiricalExpectation x (fun z ↦ if f z = g z then (0 : ℝ) else 1) := by
  rw [empHammingDist_def, empiricalExpectation_def]; congr 1
  rw [show (∑ i : κ, if f (x i) = g (x i) then (0 : ℝ) else 1) =
    ∑ i ∈ Finset.univ, if f (x i) ≠ g (x i) then (1 : ℝ) else 0 from
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp_all, Finset.sum_boole]; rfl

/-- Nonnegativity of `empHammingDist`. -/
theorem empHammingDist_nonneg (x : κ → X) (f g : X → A) : 0 ≤ empHammingDist x f g := by
  rw [empHammingDist_def]; positivity

/-- Self-distance vanishes under `empHammingDist`. -/
@[simp, grind =] theorem empHammingDist_self (x : κ → X) (f : X → A) :
    empHammingDist x f f = 0 := by rw [empHammingDist_def, hammingDist_self]; simp

/-- Symmetry of `empHammingDist`. -/
theorem empHammingDist_comm (x : κ → X) (f g : X → A) :
    empHammingDist x f g = empHammingDist x g f := by
  rw [empHammingDist_def, empHammingDist_def, hammingDist_comm]

/-- On an empty index type $\kappa$, `empHammingDist` vanishes identically. -/
@[simp, grind =] theorem empHammingDist_of_isEmpty [IsEmpty κ] (x : κ → X) (f g : X → A) :
    empHammingDist x f g = 0 := by simp [empHammingDist_def]

/-- `empHammingDist` is always at most $1$. -/
theorem empHammingDist_le_one (x : κ → X) (f g : X → A) : empHammingDist x f g ≤ 1 := by
  rw [empHammingDist_def]; exact inv_card_mul_hammingDist_le_one _ _

/-- Triangle inequality for `empHammingDist`. -/
theorem empHammingDist_triangle (x : κ → X) (f g h : X → A) :
    empHammingDist x f h ≤ empHammingDist x f g + empHammingDist x g h := by
  rw [empHammingDist_def, empHammingDist_def, empHammingDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (mod_cast hammingDist_triangle (f ∘ x) (g ∘ x) (h ∘ x))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Empirical Hamming pseudometric space structure on `EmpHamming A x`. -/
instance instPseudoMetricSpaceEmpHamming (x : κ → X) : PseudoMetricSpace (EmpHamming A x) where
  dist u v := empHammingDist x ((toEmpHamming A x).symm u) ((toEmpHamming A x).symm v)
  dist_self u := empHammingDist_self x _
  dist_comm u v := empHammingDist_comm x _ _
  dist_triangle u v w := empHammingDist_triangle x _ _ _

/-- Distance on `EmpHamming A x` equals `empHammingDist`. -/
@[simp, grind =] theorem dist_toEmpHamming (x : κ → X) (f g : X → A) :
    dist (toEmpHamming A x f) (toEmpHamming A x g) = empHammingDist x f g := by
  change empHammingDist x ((toEmpHamming A x).symm _) ((toEmpHamming A x).symm _) = _
  simp only [Equiv.symm_apply_apply]

/-- Nonnegative distance on `EmpHamming A x` coerces to `empHammingDist`. -/
theorem nndist_toEmpHamming (x : κ → X) (f g : X → A) :
    (nndist (toEmpHamming A x f) (toEmpHamming A x g) : ℝ) = empHammingDist x f g := by
  rw [coe_nndist, dist_toEmpHamming]
end
end EmpHamming

section JointEmpHamming
variable {κ ι : Type*} {X A : ι → Type*}

/-- Type synonym for $\forall i, X_i \to A_i$ with the joint empirical Hamming pseudometric. -/
@[expose, nolint unusedArguments]
def JointEmpHamming (A : ι → Type*) (_ : (i : ι) → κ → X i) : Type _ := ∀ i, X i → A i

/-- Canonical equivalence between $\forall i, X_i \to A_i$ and `JointEmpHamming A xs`. -/
def toJointEmpHamming (A : ι → Type*) (xs : (i : ι) → κ → X i) :
    (∀ i, X i → A i) ≃ JointEmpHamming A xs := Equiv.refl _

/-- Definitional expansion of `toJointEmpHamming`. -/
lemma toJointEmpHamming_def (A : ι → Type*) (xs : (i : ι) → κ → X i) :
    toJointEmpHamming A xs = Equiv.refl _ := by rw [toJointEmpHamming]

/-- Forward evaluation of `toJointEmpHamming`. -/
lemma toJointEmpHamming_apply (A : ι → Type*) (xs : (i : ι) → κ → X i) (f : ∀ i, X i → A i) :
    toJointEmpHamming A xs f = f := by rw [toJointEmpHamming_def]; rfl

/-- Inverse evaluation of `toJointEmpHamming`. -/
lemma toJointEmpHamming_symm_apply (A : ι → Type*) (xs : (i : ι) → κ → X i)
    (u : JointEmpHamming A xs) : (toJointEmpHamming A xs).symm u = u := by
  rw [toJointEmpHamming_def]; rfl

section
variable [Fintype κ] [Fintype ι] [∀ i, DecidableEq (A i)]

/-- Joint normalized empirical Hamming distance across coordinates $i \in \iota$ along `xs`. -/
def jointEmpHammingDist (xs : (i : ι) → κ → X i) (f g : ∀ i, X i → A i) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
    (hammingDist (fun j i ↦ f i (xs i j)) (fun j i ↦ g i (xs i j)) : ℝ)

/-- Definitional expansion of `jointEmpHammingDist`. -/
lemma jointEmpHammingDist_def (xs : (i : ι) → κ → X i) (f g : ∀ i, X i → A i) :
    jointEmpHammingDist xs f g = ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
      (hammingDist (fun j i ↦ f i (xs i j)) (fun j i ↦ g i (xs i j)) : ℝ) := by
  rw [jointEmpHammingDist]

/-- Nonnegativity of `jointEmpHammingDist`. -/
theorem jointEmpHammingDist_nonneg (xs : (i : ι) → κ → X i) (f g : ∀ i, X i → A i) :
    0 ≤ jointEmpHammingDist xs f g := by rw [jointEmpHammingDist_def]; positivity

/-- Self-distance vanishes under `jointEmpHammingDist`. -/
@[simp, grind =] theorem jointEmpHammingDist_self (xs : (i : ι) → κ → X i) (f : ∀ i, X i → A i) :
    jointEmpHammingDist xs f f = 0 := by rw [jointEmpHammingDist_def, hammingDist_self]; simp

/-- Symmetry of `jointEmpHammingDist`. -/
theorem jointEmpHammingDist_comm (xs : (i : ι) → κ → X i) (f g : ∀ i, X i → A i) :
    jointEmpHammingDist xs f g = jointEmpHammingDist xs g f := by
  rw [jointEmpHammingDist_def, jointEmpHammingDist_def, hammingDist_comm]

/-- On an empty index type $\kappa$, `jointEmpHammingDist` vanishes identically. -/
@[simp, grind =] theorem jointEmpHammingDist_of_isEmpty [IsEmpty κ] (xs : (i : ι) → κ → X i)
    (f g : ∀ i, X i → A i) : jointEmpHammingDist xs f g = 0 := by simp [jointEmpHammingDist_def]

/-- `jointEmpHammingDist` is always at most $1$. -/
theorem jointEmpHammingDist_le_one (xs : (i : ι) → κ → X i) (f g : ∀ i, X i → A i) :
    jointEmpHammingDist xs f g ≤ 1 := by
  rw [jointEmpHammingDist_def]; exact inv_card_mul_hammingDist_le_one _ _

/-- Triangle inequality for `jointEmpHammingDist`. -/
theorem jointEmpHammingDist_triangle (xs : (i : ι) → κ → X i) (f g h : ∀ i, X i → A i) :
    jointEmpHammingDist xs f h ≤ jointEmpHammingDist xs f g + jointEmpHammingDist xs g h := by
  rw [jointEmpHammingDist_def, jointEmpHammingDist_def, jointEmpHammingDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (mod_cast hammingDist_triangle
    (fun j i ↦ f i (xs i j)) (fun j i ↦ g i (xs i j)) (fun j i ↦ h i (xs i j)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Union bound: joint empirical Hamming distance is at most the sum of coordinate distances. -/
theorem jointEmpHammingDist_le_sum (xs : (i : ι) → κ → X i) (f g : ∀ i, X i → A i) :
    jointEmpHammingDist xs f g ≤ ∑ i : ι, empHammingDist (xs i) (f i) (g i) := by
  classical
  rw [jointEmpHammingDist_def]; simp_rw [empHammingDist_def, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  norm_cast; simp only [hammingDist]
  refine (Finset.card_le_card fun j hj ↦ ?_).trans Finset.card_biUnion_le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff, not_forall] at hj
  rcases hj with ⟨i, hi⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩⟩

/-- Joint empirical Hamming pseudometric space structure on `JointEmpHamming A xs`. -/
instance instPseudoMetricSpaceJointEmpHamming (xs : (i : ι) → κ → X i) :
    PseudoMetricSpace (JointEmpHamming A xs) where
  dist u v := jointEmpHammingDist xs ((toJointEmpHamming A xs).symm u)
    ((toJointEmpHamming A xs).symm v)
  dist_self u := jointEmpHammingDist_self xs _
  dist_comm u v := jointEmpHammingDist_comm xs _ _
  dist_triangle u v w := jointEmpHammingDist_triangle xs _ _ _

/-- Distance on `JointEmpHamming A xs` equals `jointEmpHammingDist`. -/
@[simp, grind =] theorem dist_toJointEmpHamming (xs : (i : ι) → κ → X i) (f g : ∀ i, X i → A i) :
    dist (toJointEmpHamming A xs f) (toJointEmpHamming A xs g) = jointEmpHammingDist xs f g := by
  change jointEmpHammingDist xs ((toJointEmpHamming A xs).symm _) ((toJointEmpHamming A xs).symm _)
    = _
  simp only [Equiv.symm_apply_apply]

/-- Nonnegative distance on `JointEmpHamming A xs` coerces to `jointEmpHammingDist`. -/
theorem nndist_toJointEmpHamming (xs : (i : ι) → κ → X i) (f g : ∀ i, X i → A i) :
    (nndist (toJointEmpHamming A xs f) (toJointEmpHamming A xs g) : ℝ) =
      jointEmpHammingDist xs f g := by rw [coe_nndist, dist_toJointEmpHamming]
end
end JointEmpHamming

/-! ### 2. Supremum Hamming Covering Numbers and Product Bounds -/

section SupHammingCovering

private lemma enat_prod_eq_top {ι : Type*} {f : ι → ℕ∞} [Fintype ι] (hpos : ∀ i, 0 < f i)
    {i₀ : ι} (hi₀ : f i₀ = ⊤) : (∏ i : ι, f i) = ⊤ := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀), hi₀, ENat.top_mul]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'

private lemma pi_univ_eq_empty_of_coord {ι : Type*} {X A : ι → Type*} {ℱ : ∀ i, Set (X i → A i)}
    {i : ι} (hi : ℱ i = ∅) : Set.pi Set.univ ℱ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by simpa [hi] using hf i (Set.mem_univ i)

section
variable {κ X A : Type*} [DecidableEq A]

/-- Supremum of internal $\varepsilon$-covering numbers over nonempty finite samples. -/
def supHammingCovering (ε : ℝ≥0) (ℱ : Set (X → A)) : ℕ∞ :=
  ⨆ (n : ℕ) (x : Fin (n + 1) → X), Metric.coveringNumber ε (toEmpHamming A x '' ℱ)

/-- Definitional expansion of `supHammingCovering`. -/
lemma supHammingCovering_def (ε : ℝ≥0) (ℱ : Set (X → A)) : supHammingCovering ε ℱ =
    ⨆ (n : ℕ) (x : Fin (n + 1) → X), Metric.coveringNumber ε (toEmpHamming A x '' ℱ) := by
  rw [supHammingCovering]

/-- Every nonempty finite sample's covering number is bounded above by `supHammingCovering`. -/
theorem coveringNumber_toEmpHamming_le_supHammingCovering [Fintype κ] [Nonempty κ] (x : κ → X)
    (ε : ℝ≥0) (ℱ : Set (X → A)) :
    Metric.coveringNumber ε (toEmpHamming A x '' ℱ) ≤ supHammingCovering ε ℱ := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := κ))
  let e : Fin (n + 1) ≃ κ := (Fintype.equivFinOfCardEq hn).symm
  let x' : Fin (n + 1) → X := x ∘ e
  let φ : EmpHamming A x → EmpHamming A x' := fun u ↦ toEmpHamming A x' ((toEmpHamming A x).symm u)
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun u v ↦ by
    conv_rhs =>
      rw [← (toEmpHamming A x).apply_symm_apply u, ← (toEmpHamming A x).apply_symm_apply v,
        dist_toEmpHamming]
    simp only [φ, dist_toEmpHamming, empHammingDist_def, Fintype.card_fin, hn, hammingDist]
    congr 2; exact Finset.card_equiv e fun i ↦ by simp [x']
  have hφ_inj : Set.InjOn φ (toEmpHamming A x '' ℱ) := fun _ _ _ _ huv ↦
    (toEmpHamming A x).symm.injective ((toEmpHamming A x').injective huv)
  have him : φ '' (toEmpHamming A x '' ℱ) = toEmpHamming A x' '' ℱ := by
    rw [← Set.image_comp]; congr 1
  rw [← hφ_iso.coveringNumber_image' hφ_inj, him, supHammingCovering_def]
  exact le_iSup_of_le n (le_iSup_of_le x' le_rfl)

/-- `supHammingCovering` is antitone in the radius $\varepsilon$. -/
theorem supHammingCovering_anti {ε δ : ℝ≥0} (h : ε ≤ δ) (ℱ : Set (X → A)) :
    supHammingCovering δ ℱ ≤ supHammingCovering ε ℱ :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ Metric.coveringNumber_anti h

/-- `supHammingCovering` of the empty class vanishes. -/
@[simp, grind =] theorem supHammingCovering_empty (ε : ℝ≥0) :
    supHammingCovering ε (∅ : Set (X → A)) = 0 := by simp [supHammingCovering_def]

/-- Subset monotonicity of `supHammingCovering` up to the internal-cover factor $1/2$. -/
theorem supHammingCovering_mono {ε : ℝ≥0} {ℱ 𝒢 : Set (X → A)} (h : ℱ ⊆ 𝒢) :
    supHammingCovering ε ℱ ≤ supHammingCovering (ε / 2) 𝒢 :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ Metric.coveringNumber_subset_le (Set.image_mono h)
end

section
variable {ι Z : Type*} [Fintype ι] {X A : ι → Type*} [∀ i, DecidableEq (A i)]

/-- Joint supremum Hamming covering number over nonempty finite samples in each coordinate. -/
def supJointHammingCovering (ε : ℝ≥0) (ℱ : ∀ i, Set (X i → A i)) : ℕ∞ :=
  ⨆ (n : ℕ) (xs : (i : ι) → Fin (n + 1) → X i),
    Metric.coveringNumber ε (toJointEmpHamming A xs '' Set.pi Set.univ ℱ)

/-- Definitional expansion of `supJointHammingCovering`. -/
lemma supJointHammingCovering_def (ε : ℝ≥0) (ℱ : ∀ i, Set (X i → A i)) :
    supJointHammingCovering ε ℱ = ⨆ (n : ℕ) (xs : (i : ι) → Fin (n + 1) → X i),
      Metric.coveringNumber ε (toJointEmpHamming A xs '' Set.pi Set.univ ℱ) := by
  rw [supJointHammingCovering]

/-- `supJointHammingCovering` is antitone in the radius $\varepsilon$. -/
theorem supJointHammingCovering_anti {ε δ : ℝ≥0} (h : ε ≤ δ) (ℱ : ∀ i, Set (X i → A i)) :
    supJointHammingCovering δ ℱ ≤ supJointHammingCovering ε ℱ :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ Metric.coveringNumber_anti h

/-- `supJointHammingCovering` vanishes if any coordinate class is empty. -/
theorem supJointHammingCovering_empty (ε : ℝ≥0) {ℱ : ∀ i, Set (X i → A i)} {i : ι}
    (hi : ℱ i = ∅) : supJointHammingCovering ε ℱ = 0 := by
  simp [supJointHammingCovering_def, pi_univ_eq_empty_of_coord hi]

/-- Subset monotonicity of `supJointHammingCovering` up to the internal-cover factor $1/2$. -/
theorem supJointHammingCovering_mono {ε : ℝ≥0} {ℱ 𝒢 : ∀ i, Set (X i → A i)}
    (h : ∀ i, ℱ i ⊆ 𝒢 i) : supJointHammingCovering ε ℱ ≤ supJointHammingCovering (ε / 2) 𝒢 :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦
    Metric.coveringNumber_subset_le (Set.image_mono fun _ hf i hi ↦ h i (hf i hi))

/-- Projected supremum Hamming covering number along `proj : (i : ι) → Z → X i`. -/
def supProjectedHammingCovering (proj : (i : ι) → Z → X i) (ε : ℝ≥0) (ℱ : ∀ i, Set (X i → A i)) :
    ℕ∞ := ⨆ (n : ℕ) (z : Fin (n + 1) → Z),
  Metric.coveringNumber ε (toJointEmpHamming A (fun i j ↦ proj i (z j)) '' Set.pi Set.univ ℱ)

/-- Definitional expansion of `supProjectedHammingCovering`. -/
lemma supProjectedHammingCovering_def (proj : (i : ι) → Z → X i) (ε : ℝ≥0)
    (ℱ : ∀ i, Set (X i → A i)) : supProjectedHammingCovering proj ε ℱ =
      ⨆ (n : ℕ) (z : Fin (n + 1) → Z), Metric.coveringNumber ε
        (toJointEmpHamming A (fun i j ↦ proj i (z j)) '' Set.pi Set.univ ℱ) := by
  rw [supProjectedHammingCovering]

/-- `supProjectedHammingCovering` is antitone in the radius $\varepsilon$. -/
theorem supProjectedHammingCovering_anti (proj : (i : ι) → Z → X i) {ε δ : ℝ≥0} (h : ε ≤ δ)
    (ℱ : ∀ i, Set (X i → A i)) :
    supProjectedHammingCovering proj δ ℱ ≤ supProjectedHammingCovering proj ε ℱ :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ Metric.coveringNumber_anti h

/-- `supProjectedHammingCovering` vanishes if any coordinate class is empty. -/
theorem supProjectedHammingCovering_empty (proj : (i : ι) → Z → X i) (ε : ℝ≥0)
    {ℱ : ∀ i, Set (X i → A i)} {i : ι} (hi : ℱ i = ∅) :
    supProjectedHammingCovering proj ε ℱ = 0 := by
  simp [supProjectedHammingCovering_def, pi_univ_eq_empty_of_coord hi]

/-- Subset monotonicity of `supProjectedHammingCovering` up to the internal-cover factor $1/2$. -/
theorem supProjectedHammingCovering_mono (proj : (i : ι) → Z → X i) {ε : ℝ≥0}
    {ℱ 𝒢 : ∀ i, Set (X i → A i)} (h : ∀ i, ℱ i ⊆ 𝒢 i) :
    supProjectedHammingCovering proj ε ℱ ≤ supProjectedHammingCovering proj (ε / 2) 𝒢 :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦
    Metric.coveringNumber_subset_le (Set.image_mono fun _ hf i hi ↦ h i (hf i hi))

/-- Projected supremum Hamming covering number is bounded above by the joint one. -/
theorem supProjectedHammingCovering_le_supJointHammingCovering (proj : (i : ι) → Z → X i)
    (ε : ℝ≥0) (ℱ : ∀ i, Set (X i → A i)) :
    supProjectedHammingCovering proj ε ℱ ≤ supJointHammingCovering ε ℱ :=
  iSup_mono fun _ ↦ iSup_le fun z ↦ le_iSup_of_le (fun i j ↦ proj i (z j)) le_rfl

/-- Product bound for `supJointHammingCovering`: covering the product class at radius
$|\iota|\,\varepsilon$ requires at most the product of coordinate $\varepsilon$-covering numbers. -/
theorem supJointHammingCovering_mul_le_prod (ε : ℝ≥0) (ℱ : ∀ i, Set (X i → A i)) :
    supJointHammingCovering ((Fintype.card ι : ℝ≥0) * ε) ℱ ≤
      ∏ i : ι, supHammingCovering ε (ℱ i) := by
  classical
  by_cases hne : ∀ i : ι, (ℱ i).Nonempty; swap
  · rcases not_forall.mp hne with ⟨i₀, hi₀⟩
    rw [supJointHammingCovering_empty _ (Set.not_nonempty_iff_eq_empty.mp hi₀)]; exact zero_le
  by_cases hX : ∀ i : ι, Nonempty (X i); swap
  · rcases not_forall.mp hX with ⟨i₀, hi₀⟩; rw [supJointHammingCovering_def]
    exact iSup_le fun _ ↦ iSup_le fun xs ↦ IsEmpty.elim ⟨fun f ↦ hi₀ ⟨f i₀ 0⟩⟩ xs
  have hpos : ∀ i : ι, 0 < supHammingCovering ε (ℱ i) := fun i ↦
    (Metric.coveringNumber_pos_iff.mpr ((hne i).image _)).trans_le
      (coveringNumber_toEmpHamming_le_supHammingCovering (fun _ : Fin 1 ↦ (hX i).some) ε (ℱ i))
  by_cases htop : ∃ i : ι, supHammingCovering ε (ℱ i) = ⊤
  · rcases htop with ⟨i₀, hi₀⟩; exact le_top.trans_eq (enat_prod_eq_top hpos hi₀).symm
  push Not at htop; rw [supJointHammingCovering_def]; refine iSup_le fun _ ↦ iSup_le fun xs ↦ ?_
  let S : ∀ i, Set (EmpHamming (A i) (xs i)) := fun i ↦ toEmpHamming (A i) (xs i) '' ℱ i
  have hcov : ∀ i, Metric.coveringNumber ε (S i) ≠ ⊤ := fun i ↦
    ((coveringNumber_toEmpHamming_le_supHammingCovering (xs i) ε (ℱ i)).trans_lt
      (Ne.lt_top (htop i))).ne
  let C : ∀ i, Finset _ := fun i ↦ (Metric.finite_minimalCover (ε := ε) (A := S i)).toFinset
  have hC : ∀ i, (C i : Set _) = Metric.minimalCover ε (S i) := fun _ ↦ Set.Finite.coe_toFinset _
  have hlift : ∀ i u, u ∈ C i → ∃ g ∈ ℱ i, toEmpHamming (A i) (xs i) g = u := fun i u hu ↦
    Metric.minimalCover_subset (by rw [← hC]; exact Finset.mem_coe.mp hu)
  let lift : (∀ i, EmpHamming (A i) (xs i)) → ∀ i, X i → A i := fun u i ↦
    if h : u i ∈ C i then (hlift i (u i) h).choose else (hne i).some
  let T := Fintype.piFinset C
  let D : Finset (JointEmpHamming A xs) := T.image (fun u ↦ toJointEmpHamming A xs (lift u))
  have hD_cov : Metric.IsCover ((Fintype.card ι : ℝ≥0) * ε)
      (toJointEmpHamming A xs '' Set.pi Set.univ ℱ) (D : Set (JointEmpHamming A xs)) := by
    rintro _ ⟨f, hf, rfl⟩
    have hch : ∀ i : ι, ∃ u ∈ C i, dist (toEmpHamming (A i) (xs i) (f i)) u ≤ ε := fun i ↦ by
      obtain ⟨u, hu, hdu⟩ := Set.mem_iUnion₂.mp ((Metric.isCover_minimalCover
        (hcov i)).subset_iUnion_closedBall ⟨f i, hf i (Set.mem_univ i), rfl⟩)
      exact ⟨u, Finset.mem_coe.mp ((hC i).symm ▸ hu), Metric.mem_closedBall.mp hdu⟩
    let u : ∀ i, EmpHamming (A i) (xs i) := fun i ↦ (hch i).choose
    refine ⟨toJointEmpHamming A xs (lift u), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Fintype.mem_piFinset.mpr fun i ↦ (hch i).choose_spec.1)), ?_⟩
    change edist _ _ ≤ _; rw [edist_dist, dist_toJointEmpHamming, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ((jointEmpHammingDist_le_sum xs f (lift u)).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ : ι ↦ (ε : ℝ)) fun i _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
    have hu : u i ∈ C i := (hch i).choose_spec.1
    have heq : toEmpHamming (A i) (xs i) (lift u i) = u i := by
      dsimp only [lift]; split_ifs; exact (hlift i (u i) hu).choose_spec.2
    have hle : dist (toEmpHamming (A i) (xs i) (f i)) (u i) ≤ ε := (hch i).choose_spec.2
    rwa [← heq, dist_toEmpHamming] at hle
  refine (hD_cov.coveringNumber_le_encard fun _ hy ↦ ?_).trans ?_
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, _, rfl⟩
    refine ⟨lift v, fun i _ ↦ ?_, rfl⟩
    dsimp only [lift]; split_ifs with h; · exact (hlift i (v i) h).choose_spec.1
    · exact (hne i).some_mem
  · calc (D : Set (JointEmpHamming A xs)).encard ≤ (T.card : ℕ∞) := by
          rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr Finset.card_image_le
      _ = ∏ i : ι, ((C i).card : ℕ∞) := by rw [Fintype.card_piFinset]; push_cast; rfl
      _ ≤ ∏ i : ι, supHammingCovering ε (ℱ i) := Finset.prod_le_prod fun i _ ↦ by
          rw [← Set.encard_coe_eq_coe_finsetCard, hC, Metric.encard_minimalCover (hcov i)]
          exact coveringNumber_toEmpHamming_le_supHammingCovering (xs i) ε (ℱ i)

/-- Product bound for `supProjectedHammingCovering`. -/
theorem supProjectedHammingCovering_mul_le_prod (proj : (i : ι) → Z → X i) (ε : ℝ≥0)
    (ℱ : ∀ i, Set (X i → A i)) : supProjectedHammingCovering proj
      ((Fintype.card ι : ℝ≥0) * ε) ℱ ≤ ∏ i : ι, supHammingCovering ε (ℱ i) :=
  (supProjectedHammingCovering_le_supJointHammingCovering proj _ ℱ).trans
    (supJointHammingCovering_mul_le_prod ε ℱ)

/-- Product bound at divided radius $\varepsilon / |\iota|$ for `supJointHammingCovering`. -/
theorem supJointHammingCovering_le_prod_div (ε : ℝ≥0) (ℱ : ∀ i, Set (X i → A i)) :
    supJointHammingCovering ε ℱ ≤
      ∏ i : ι, supHammingCovering (ε / (Fintype.card ι : ℝ≥0)) (ℱ i) := by
  by_cases hι : Nonempty ι
  · have hcard : (Fintype.card ι : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simpa [mul_div_cancel₀ _ hcard] using
      supJointHammingCovering_mul_le_prod (ε / (Fintype.card ι : ℝ≥0)) ℱ
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hι
    rw [Finset.univ_eq_empty, Finset.prod_empty, supJointHammingCovering_def]
    refine iSup_le fun _ ↦ iSup_le fun xs ↦ ?_
    have : Subsingleton (JointEmpHamming A xs) :=
      ⟨fun _ _ ↦ (toJointEmpHamming A xs).symm.injective <| funext fun i ↦ hEmpty.elim i⟩
    exact (Metric.coveringNumber_le_encard_self _).trans
      (Set.encard_le_one_iff_subsingleton.mpr Set.subsingleton_of_subsingleton)

/-- Product bound at divided radius $\varepsilon / |\iota|$ for `supProjectedHammingCovering`. -/
theorem supProjectedHammingCovering_le_prod_div (proj : (i : ι) → Z → X i) (ε : ℝ≥0)
    (ℱ : ∀ i, Set (X i → A i)) : supProjectedHammingCovering proj ε ℱ ≤
      ∏ i : ι, supHammingCovering (ε / (Fintype.card ι : ℝ≥0)) (ℱ i) :=
  (supProjectedHammingCovering_le_supJointHammingCovering proj ε ℱ).trans
    (supJointHammingCovering_le_prod_div ε ℱ)
end
end SupHammingCovering

/-! ### 3. Junk-Value-Safe Entropy Integrals and Exponential Product Bounds -/

section HammingEntropy

/-- Extended-real logarithm of an `ℕ∞`-valued covering number (`⊤ ↦ ⊤`, no `ENat.toNat` loss). -/
def enatLogEntropy (n : ℕ∞) : ℝ≥0∞ :=
  match n with | ⊤ => ⊤ | (k : ℕ) => ENNReal.ofReal (Real.log (k : ℝ))

/-- Definitional expansion of `enatLogEntropy`. -/
lemma enatLogEntropy_def (n : ℕ∞) : enatLogEntropy n =
    match n with | ⊤ => ⊤ | (k : ℕ) => ENNReal.ofReal (Real.log (k : ℝ)) := by
  unfold enatLogEntropy; rfl

/-- `enatLogEntropy` sends `⊤` to `⊤`. -/
@[simp] theorem enatLogEntropy_top : enatLogEntropy ⊤ = ⊤ := by unfold enatLogEntropy; rfl

/-- `enatLogEntropy` on a natural number cast `(k : ℕ∞)`. -/
@[simp] theorem enatLogEntropy_coe (k : ℕ) :
    enatLogEntropy (k : ℕ∞) = ENNReal.ofReal (Real.log k) := by unfold enatLogEntropy; rfl

/-- `enatLogEntropy` vanishes at `0`. -/
@[simp] theorem enatLogEntropy_zero : enatLogEntropy 0 = 0 := by
  rw [← Nat.cast_zero, enatLogEntropy_coe]; simp

/-- `enatLogEntropy` vanishes at `1`. -/
@[simp] theorem enatLogEntropy_one : enatLogEntropy 1 = 0 := by
  rw [← Nat.cast_one, enatLogEntropy_coe]; simp

/-- `enatLogEntropy n = ⊤` if and only if `n = ⊤`. -/
@[simp] theorem enatLogEntropy_eq_top_iff (n : ℕ∞) : enatLogEntropy n = ⊤ ↔ n = ⊤ := by
  cases n with | top => simp | coe k => simp [ENNReal.ofReal_ne_top]

/-- Monotonicity of `enatLogEntropy` on `ℕ∞`. -/
theorem enatLogEntropy_mono : Monotone enatLogEntropy := by
  intro m n hmn; cases n with
  | top => exact le_top
  | coe k =>
    cases m with
    | top => exact False.elim (ENat.natCast_ne_top k (top_le_iff.mp hmn))
    | coe j =>
      rcases Nat.eq_zero_or_pos j with rfl | hj; · simp
      exact ENNReal.ofReal_le_ofReal (Real.log_le_log (mod_cast hj) (mod_cast Nat.cast_le.mp hmn))

/-- Subadditivity of `enatLogEntropy` under multiplication in `ℕ∞`. -/
theorem enatLogEntropy_mul_le (m n : ℕ∞) :
    enatLogEntropy (m * n) ≤ enatLogEntropy m + enatLogEntropy n := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  cases m with
  | top => simp [ENat.top_mul hn0]
  | coe a => cases n with
    | top => simp [ENat.mul_top hm0]
    | coe b =>
      rw [← Nat.cast_mul, enatLogEntropy_coe, enatLogEntropy_coe, enatLogEntropy_coe,
        Nat.cast_mul, Real.log_mul (mod_cast hm0) (mod_cast hn0),
        ENNReal.ofReal_add (Real.log_natCast_nonneg a) (Real.log_natCast_nonneg b)]

/-- Subadditivity of `enatLogEntropy` over finite products in `ℕ∞`. -/
theorem enatLogEntropy_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    enatLogEntropy (∏ i ∈ s, f i) ≤ ∑ i ∈ s, enatLogEntropy (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (enatLogEntropy_mul_le _ _).trans (add_le_add le_rfl ih)

/-- Junk-value-safe Lebesgue Hamming entropy integral
$\int_{(0, 1]} (\log N(\varepsilon^2))^{1/2}\,d\varepsilon \in [0, \infty]$. -/
def hammingEntropyLinteg (N : ℝ≥0 → ℕ∞) : ℝ≥0∞ :=
  ∫⁻ ε in Set.Ioc (0 : ℝ) 1, (enatLogEntropy (N (Real.toNNReal (ε ^ 2)))) ^ (1 / 2 : ℝ)

/-- Definitional expansion of `hammingEntropyLinteg`. -/
lemma hammingEntropyLinteg_def (N : ℝ≥0 → ℕ∞) : hammingEntropyLinteg N =
    ∫⁻ ε in Set.Ioc (0 : ℝ) 1, (enatLogEntropy (N (Real.toNNReal (ε ^ 2)))) ^ (1 / 2 : ℝ) := by
  rw [hammingEntropyLinteg]

/-- Pointwise monotonicity of `hammingEntropyLinteg`. -/
theorem hammingEntropyLinteg_mono {N₁ N₂ : ℝ≥0 → ℕ∞} (h : ∀ ε, N₁ ε ≤ N₂ ε) :
    hammingEntropyLinteg N₁ ≤ hammingEntropyLinteg N₂ :=
  setLIntegral_mono' measurableSet_Ioc fun _ _ ↦
    ENNReal.rpow_le_rpow (enatLogEntropy_mono (h _)) (by norm_num)

/-- Real-valued Bochner Hamming entropy integral
$\int_{(0, 1]} \sqrt{\log(N(\varepsilon^2).\mathrm{toNat})}\,d\varepsilon$. -/
def hammingEntropyIntegral (N : ℝ≥0 → ℕ∞) : ℝ :=
  ∫ ε in Set.Ioc (0 : ℝ) 1, √(Real.log ((N (Real.toNNReal (ε ^ 2))).toNat : ℝ))

/-- Definitional expansion of `hammingEntropyIntegral`. -/
lemma hammingEntropyIntegral_def (N : ℝ≥0 → ℕ∞) : hammingEntropyIntegral N =
    ∫ ε in Set.Ioc (0 : ℝ) 1, √(Real.log ((N (Real.toNNReal (ε ^ 2))).toNat : ℝ)) := by
  rw [hammingEntropyIntegral]

/-- `hammingEntropyIntegral` is unconditionally nonnegative. -/
theorem hammingEntropyIntegral_nonneg (N : ℝ≥0 → ℕ∞) : 0 ≤ hammingEntropyIntegral N :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- Finiteness of `hammingEntropyLinteg N` for antitone `N` forces `N ε < ⊤` for all `ε > 0`. -/
theorem coveringNumber_lt_top_of_hammingEntropyLinteg_lt_top {N : ℝ≥0 → ℕ∞} (hN : Antitone N)
    (hE : hammingEntropyLinteg N < ⊤) : ∀ ε : ℝ≥0, 0 < ε → N ε < ⊤ := by
  intro ε hε; by_contra htop; rw [not_lt, top_le_iff] at htop
  let δ : ℝ := min (√(ε : ℝ)) 1
  have hδ : 0 < δ := lt_min (Real.sqrt_pos.mpr hε) zero_lt_one
  have hval : ∀ t ∈ Set.Ioc 0 δ,
      (enatLogEntropy (N (Real.toNNReal (t ^ 2)))) ^ (1 / 2 : ℝ) = ⊤ := fun t ht ↦ by
    have hle : Real.toNNReal (t ^ 2) ≤ ε := NNReal.coe_le_coe.mp <| by
      rw [Real.coe_toNNReal _ (sq_nonneg t)]
      exact (pow_le_pow_left₀ ht.1.le (ht.2.trans (min_le_left _ _)) 2).trans_eq
        (Real.sq_sqrt (NNReal.coe_nonneg ε))
    have htop' : N (Real.toNNReal (t ^ 2)) = ⊤ := top_le_iff.mp (le_trans htop.ge (hN hle))
    rw [htop', enatLogEntropy_top, ENNReal.top_rpow_of_pos (by norm_num)]
  exact hE.not_ge <| by
    rw [hammingEntropyLinteg_def]
    refine le_trans ?_
      (lintegral_mono_set (Set.Ioc_subset_Ioc_right (show δ ≤ 1 from min_le_right _ _)))
    rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hval t ht, setLIntegral_const,
      Real.volume_Ioc, sub_zero, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hδ).ne']

private lemma enatLogEntropy_rpow_eq_ofReal_sqrt {n : ℕ∞} (hn : n ≠ ⊤) :
    (enatLogEntropy n) ^ (1 / 2 : ℝ) = ENNReal.ofReal (√(Real.log (n.toNat : ℝ))) := by
  cases n with
  | top => exact False.elim (hn rfl)
  | coe k =>
    rw [enatLogEntropy_coe, ENNReal.ofReal_rpow_of_nonneg (Real.log_natCast_nonneg k) (by norm_num),
      Real.sqrt_eq_rpow, ENat.toNat_natCast]

private lemma integrableOn_hammingEntropyIntegrand {N : ℝ≥0 → ℕ∞} (hN : Antitone N)
    (hE : hammingEntropyLinteg N < ⊤) : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((N (Real.toNNReal (ε ^ 2))).toNat : ℝ))) (Set.Ioc 0 1) := by
  let g : ℝ → ℝ≥0∞ := fun ε ↦
    if 0 ≤ ε then (enatLogEntropy (N (Real.toNNReal (ε ^ 2)))) ^ (1 / 2 : ℝ) else ⊤
  have hg_anti : Antitone g := fun a b hab ↦ by
    dsimp only [g]; split_ifs with hb ha ha
    · exact ENNReal.rpow_le_rpow
        (enatLogEntropy_mono (hN (Real.toNNReal_mono (pow_le_pow_left₀ ha hab 2)))) (by norm_num)
    · exact le_top
    · exact False.elim (hb (ha.trans hab))
    · exact le_top
  have hae : (fun ε : ℝ ↦ ENNReal.ofReal (√(Real.log ((N (Real.toNNReal (ε ^ 2))).toNat : ℝ))))
      =ᵐ[volume.restrict (Set.Ioc 0 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    simp only [g, hε.1.le, ↓reduceIte, enatLogEntropy_rpow_eq_ofReal_sqrt
      (coveringNumber_lt_top_of_hammingEntropyLinteg_lt_top hN hE _
        (Real.toNNReal_pos.mpr (sq_pos_of_pos hε.1))).ne]
  refine ⟨hg_anti.measurable.ennreal_toReal.aemeasurable.aestronglyMeasurable.congr
    (hae.symm.mono fun ε hε ↦ by dsimp only; rw [hε, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]),
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _), lintegral_congr_ae hae]
  have hlt : ∫⁻ a in Set.Ioc (0 : ℝ) 1, g a = hammingEntropyLinteg N := by
    rw [hammingEntropyLinteg_def]
    exact setLIntegral_congr_fun measurableSet_Ioc fun _ hε ↦ by
      simp only [g, hε.1.le, ↓reduceIte]
  exact hlt ▸ hE

/-- When `N` is antitone and `hammingEntropyLinteg N < ⊤`, the Bochner entropy integral equals
`(hammingEntropyLinteg N).toReal`. -/
theorem hammingEntropyIntegral_eq_toReal_linteg {N : ℝ≥0 → ℕ∞} (hN : Antitone N)
    (hE : hammingEntropyLinteg N < ⊤) :
    hammingEntropyIntegral N = (hammingEntropyLinteg N).toReal := by
  have hcongr : hammingEntropyLinteg N = ∫⁻ ε in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (√(Real.log ((N (Real.toNNReal (ε ^ 2))).toNat : ℝ))) :=
    setLIntegral_congr_fun measurableSet_Ioc fun ε hε ↦ enatLogEntropy_rpow_eq_ofReal_sqrt
      (coveringNumber_lt_top_of_hammingEntropyLinteg_lt_top hN hE _
        (Real.toNNReal_pos.mpr (sq_pos_of_pos hε.1))).ne
  rw [hammingEntropyIntegral_def,
    ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.sqrt_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (integrableOn_hammingEntropyIntegrand hN hE)
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _), hcongr]

/-- Monotonicity of `hammingEntropyIntegral` under antitone finite dominating function. -/
theorem hammingEntropyIntegral_mono {N₁ N₂ : ℝ≥0 → ℕ∞} (h : ∀ ε, N₁ ε ≤ N₂ ε)
    (hN₂ : Antitone N₂) (hE₂ : hammingEntropyLinteg N₂ < ⊤) :
    hammingEntropyIntegral N₁ ≤ hammingEntropyIntegral N₂ := by
  by_cases hint₁ : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((N₁ (Real.toNNReal (ε ^ 2))).toNat : ℝ))) (Set.Ioc 0 1)
  · refine setIntegral_mono_on hint₁ (integrableOn_hammingEntropyIntegrand hN₂ hE₂)
      measurableSet_Ioc fun ε hε ↦ Real.sqrt_le_sqrt ?_
    have hfin₂ := (coveringNumber_lt_top_of_hammingEntropyLinteg_lt_top hN₂ hE₂ _
      (Real.toNNReal_pos.mpr (sq_pos_of_pos hε.1))).ne
    rcases Nat.eq_zero_or_pos (N₁ (Real.toNNReal (ε ^ 2))).toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (mod_cast hpos) (mod_cast ENat.toNat_le_toNat (h _) hfin₂)
  · rw [hammingEntropyIntegral_def, integral_undef hint₁]; exact hammingEntropyIntegral_nonneg N₂

private lemma sqrt_add_le_hc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

section ExpBound
variable {ι : Type*} [Fintype ι]

/-- Product entropy bound under exponential-polynomial-log covering growth
$N_i(\varepsilon) \le C \exp(D \varepsilon^{-\omega})$ with $\omega \in (0, 1)$. -/
theorem hammingEntropyLinteg_prod_le_of_exp_bound {N : ι → ℝ≥0 → ℕ∞} {M : ℝ≥0 → ℕ∞} {C D ω : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hN_bound : ∀ i : ι, ∀ ε : ℝ≥0, 0 < ε →
      N i ε ≠ ⊤ ∧ ((N i ε).toNat : ℝ) ≤ C * Real.exp (D * ((ε : ℝ)⁻¹) ^ ω))
    (hM_le : ∀ ε : ℝ≥0, M ε ≤ ∏ i : ι, N i (ε / (Fintype.card ι : ℝ≥0))) :
    hammingEntropyLinteg M ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * √(max 0 (Real.log C)) +
        (Fintype.card ι : ℝ) ^ (1 + ω / 2) * √D / (1 - ω)) := by
  by_cases hι : IsEmpty ι
  · rw [hammingEntropyLinteg_def, setLIntegral_congr_fun measurableSet_Ioc fun ε _ ↦ ?_,
      lintegral_zero]
    · exact zero_le
    · have h1 : M (Real.toNNReal (ε ^ 2)) ≤ 1 := by simpa using hM_le (Real.toNNReal (ε ^ 2))
      rw [le_antisymm ((enatLogEntropy_mono h1).trans_eq enatLogEntropy_one) zero_le,
        ENNReal.zero_rpow_of_pos (by norm_num)]
  have hne : Nonempty ι := not_isEmpty_iff.mp hι
  let m : ℝ := (Fintype.card ι : ℝ); have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_pos : 0 < m := zero_lt_one.trans_le hm1
  let A : ℝ := max 0 (Real.log C); let B : ℝ := m ^ (1 + ω / 2) * √D
  have hpt : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (enatLogEntropy (M (Real.toNNReal (ε ^ 2)))) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (m * √A + B * ε ^ (-ω)) := fun ε hε ↦ by
    have hε_pos : 0 < ε := hε.1
    let δ : ℝ≥0 := Real.toNNReal (ε ^ 2) / (Fintype.card ι : ℝ≥0)
    have hδ_pos : 0 < δ :=
      div_pos (Real.toNNReal_pos.mpr (sq_pos_of_pos hε_pos)) (mod_cast Fintype.card_pos)
    have hlog_i : ∀ i : ι, enatLogEntropy (N i δ) ≤
        ENNReal.ofReal (A + D * (m / ε ^ 2) ^ ω) := fun i ↦ by
      obtain ⟨hfin, hbd⟩ := hN_bound i δ hδ_pos
      cases hN : N i δ with
      | top => exact False.elim (hfin hN)
      | coe k =>
        rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
        rw [enatLogEntropy_coe]; refine ENNReal.ofReal_le_ofReal ?_
        have hlog_le := Real.log_le_log (Nat.cast_pos.mpr hk) (by simpa [hN] using hbd)
        rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp,
          show (δ : ℝ) = ε ^ 2 / m by simp [δ, m, Real.coe_toNNReal _ (sq_nonneg ε)],
          inv_div] at hlog_le
        exact hlog_le.trans (add_le_add (le_max_right _ _) le_rfl)
    have hsum : enatLogEntropy (M (Real.toNNReal (ε ^ 2))) ≤
        ENNReal.ofReal (m * (A + D * (m / ε ^ 2) ^ ω)) :=
      (enatLogEntropy_mono (hM_le _)).trans <| (enatLogEntropy_prod_le Finset.univ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hlog_i i).trans_eq <| by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hX : 0 ≤ A + D * (m / ε ^ 2) ^ ω := add_nonneg (le_max_left _ _)
      (mul_nonneg hD (Real.rpow_nonneg (div_nonneg hm_pos.le (sq_nonneg _)) _))
    refine (ENNReal.rpow_le_rpow hsum (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hm_pos.le hX) (by norm_num), ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt_le : √(m * (A + D * (m / ε ^ 2) ^ ω)) ≤ m * √(A + D * (m / ε ^ 2) ^ ω) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (show m ≤ m ^ 2 by nlinarith [hm1]) hX))
        |>.trans_eq (by rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le])
    have he : √((ε ^ 2) ^ ω) = ε ^ ω := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg ε), ← Real.rpow_natCast ε 2,
        ← Real.rpow_mul hε_pos.le]; congr 1; ring
    have hm_pow : m * √(D * (m / ε ^ 2) ^ ω) = B * ε ^ (-ω) := by
      rw [Real.sqrt_mul hD, Real.div_rpow hm_pos.le (sq_nonneg ε),
        Real.sqrt_div (Real.rpow_nonneg hm_pos.le ω), Real.sqrt_eq_rpow (m ^ ω),
        ← Real.rpow_mul hm_pos.le, mul_one_div, he, div_eq_mul_inv, ← Real.rpow_neg hε_pos.le,
        show m * (√D * (m ^ (ω / 2) * ε ^ (-ω))) = (m * m ^ (ω / 2)) * √D * ε ^ (-ω) by ring,
        ← Real.rpow_one_add' hm_pos.le (by positivity)]
    exact hsqrt_le.trans <| (mul_le_mul_of_nonneg_left
      (sqrt_add_le_hc (le_max_left 0 _) (by positivity)) hm_pos.le).trans_eq <| by
      rw [mul_add, hm_pow]
  have hint : IntegrableOn (fun ε : ℝ ↦ m * √A + B * ε ^ (-ω)) (Set.Ioc 0 1) :=
    (integrableOn_const (C := m * √A) (hs := by simp)).add
      (((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -ω)).1).const_mul B)
  have hval : ∫ ε in Set.Ioc (0 : ℝ) 1, (m * √A + B * ε ^ (-ω)) = m * √A + B / (1 - ω) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -ω)).const_mul B),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -ω)),
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, show -ω + 1 = 1 - ω by ring]; ring
  refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
    fun ε hε ↦ add_nonneg (mul_nonneg hm_pos.le (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) (Real.rpow_nonneg hε.1.le _))), hval]

/-- Finiteness corollary of `hammingEntropyLinteg_prod_le_of_exp_bound`. -/
theorem hammingEntropyLinteg_lt_top_of_exp_bound {N : ι → ℝ≥0 → ℕ∞} {M : ℝ≥0 → ℕ∞} {C D ω : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hN_bound : ∀ i : ι, ∀ ε : ℝ≥0, 0 < ε →
      N i ε ≠ ⊤ ∧ ((N i ε).toNat : ℝ) ≤ C * Real.exp (D * ((ε : ℝ)⁻¹) ^ ω))
    (hM_le : ∀ ε : ℝ≥0, M ε ≤ ∏ i : ι, N i (ε / (Fintype.card ι : ℝ≥0))) :
    hammingEntropyLinteg M < ⊤ :=
  (hammingEntropyLinteg_prod_le_of_exp_bound hC hD hω0 hω1 hN_bound hM_le).trans_lt
    ENNReal.ofReal_lt_top

/-- Bochner entropy integral bound under exponential-polynomial-log covering growth. -/
theorem hammingEntropyIntegral_prod_le_of_exp_bound {N : ι → ℝ≥0 → ℕ∞} {M : ℝ≥0 → ℕ∞}
    (hM : Antitone M) {C D ω : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hN_bound : ∀ i : ι, ∀ ε : ℝ≥0, 0 < ε →
      N i ε ≠ ⊤ ∧ ((N i ε).toNat : ℝ) ≤ C * Real.exp (D * ((ε : ℝ)⁻¹) ^ ω))
    (hM_le : ∀ ε : ℝ≥0, M ε ≤ ∏ i : ι, N i (ε / (Fintype.card ι : ℝ≥0))) :
    hammingEntropyIntegral M ≤ (Fintype.card ι : ℝ) * √(max 0 (Real.log C)) +
        (Fintype.card ι : ℝ) ^ (1 + ω / 2) * √D / (1 - ω) := by
  rw [hammingEntropyIntegral_eq_toReal_linteg hM
    (hammingEntropyLinteg_lt_top_of_exp_bound hC hD hω0 hω1 hN_bound hM_le)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hammingEntropyLinteg_prod_le_of_exp_bound hC hD hω0 hω1 hN_bound hM_le)

section
variable {Z : Type*} {X A : ι → Type*} [∀ i, DecidableEq (A i)]

/-- Joint Hamming `hammingEntropyLinteg` bound under coordinate exponential covering growth. -/
theorem hammingEntropyLinteg_supJointHammingCovering_le (ℱ : ∀ i, Set (X i → A i)) {C D ω : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hcov : ∀ i : ι, ∀ ε : ℝ≥0, 0 < ε → supHammingCovering ε (ℱ i) ≠ ⊤ ∧
      ((supHammingCovering ε (ℱ i)).toNat : ℝ) ≤ C * Real.exp (D * ((ε : ℝ)⁻¹) ^ ω)) :
    hammingEntropyLinteg (fun ε ↦ supJointHammingCovering ε ℱ) ≤ ENNReal.ofReal
      ((Fintype.card ι : ℝ) * √(max 0 (Real.log C)) +
        (Fintype.card ι : ℝ) ^ (1 + ω / 2) * √D / (1 - ω)) :=
  hammingEntropyLinteg_prod_le_of_exp_bound hC hD hω0 hω1 hcov fun _ ↦
    supJointHammingCovering_le_prod_div _ ℱ

/-- Finiteness of `hammingEntropyLinteg` for `supJointHammingCovering`. -/
theorem hammingEntropyLinteg_supJointHammingCovering_lt_top (ℱ : ∀ i, Set (X i → A i)) {C D ω : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hcov : ∀ i : ι, ∀ ε : ℝ≥0, 0 < ε → supHammingCovering ε (ℱ i) ≠ ⊤ ∧
      ((supHammingCovering ε (ℱ i)).toNat : ℝ) ≤ C * Real.exp (D * ((ε : ℝ)⁻¹) ^ ω)) :
    hammingEntropyLinteg (fun ε ↦ supJointHammingCovering ε ℱ) < ⊤ :=
  (hammingEntropyLinteg_supJointHammingCovering_le ℱ hC hD hω0 hω1 hcov).trans_lt
    ENNReal.ofReal_lt_top

/-- Joint Hamming Bochner entropy integral bound under coordinate exponential covering growth. -/
theorem hammingEntropyIntegral_supJointHammingCovering_le (ℱ : ∀ i, Set (X i → A i)) {C D ω : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hcov : ∀ i : ι, ∀ ε : ℝ≥0, 0 < ε → supHammingCovering ε (ℱ i) ≠ ⊤ ∧
      ((supHammingCovering ε (ℱ i)).toNat : ℝ) ≤ C * Real.exp (D * ((ε : ℝ)⁻¹) ^ ω)) :
    hammingEntropyIntegral (fun ε ↦ supJointHammingCovering ε ℱ) ≤
      (Fintype.card ι : ℝ) * √(max 0 (Real.log C)) +
        (Fintype.card ι : ℝ) ^ (1 + ω / 2) * √D / (1 - ω) :=
  hammingEntropyIntegral_prod_le_of_exp_bound
    (fun _ _ h ↦ supJointHammingCovering_anti h ℱ) hC hD hω0 hω1 hcov fun _ ↦
    supJointHammingCovering_le_prod_div _ ℱ

/-- Projected Hamming `hammingEntropyLinteg` bound under coordinate exponential covering growth. -/
theorem hammingEntropyLinteg_supProjectedHammingCovering_le (proj : (i : ι) → Z → X i)
    (ℱ : ∀ i, Set (X i → A i)) {C D ω : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hcov : ∀ i : ι, ∀ ε : ℝ≥0, 0 < ε → supHammingCovering ε (ℱ i) ≠ ⊤ ∧
      ((supHammingCovering ε (ℱ i)).toNat : ℝ) ≤ C * Real.exp (D * ((ε : ℝ)⁻¹) ^ ω)) :
    hammingEntropyLinteg (fun ε ↦ supProjectedHammingCovering proj ε ℱ) ≤ ENNReal.ofReal
      ((Fintype.card ι : ℝ) * √(max 0 (Real.log C)) +
        (Fintype.card ι : ℝ) ^ (1 + ω / 2) * √D / (1 - ω)) :=
  hammingEntropyLinteg_prod_le_of_exp_bound hC hD hω0 hω1 hcov fun _ ↦
    supProjectedHammingCovering_le_prod_div proj _ ℱ

/-- Finiteness of `hammingEntropyLinteg` for `supProjectedHammingCovering`. -/
theorem hammingEntropyLinteg_supProjectedHammingCovering_lt_top (proj : (i : ι) → Z → X i)
    (ℱ : ∀ i, Set (X i → A i)) {C D ω : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hcov : ∀ i : ι, ∀ ε : ℝ≥0, 0 < ε → supHammingCovering ε (ℱ i) ≠ ⊤ ∧
      ((supHammingCovering ε (ℱ i)).toNat : ℝ) ≤ C * Real.exp (D * ((ε : ℝ)⁻¹) ^ ω)) :
    hammingEntropyLinteg (fun ε ↦ supProjectedHammingCovering proj ε ℱ) < ⊤ :=
  (hammingEntropyLinteg_supProjectedHammingCovering_le proj ℱ hC hD hω0 hω1 hcov).trans_lt
    ENNReal.ofReal_lt_top

/-- Projected Hamming Bochner entropy integral bound under coordinate exponential growth. -/
theorem hammingEntropyIntegral_supProjectedHammingCovering_le (proj : (i : ι) → Z → X i)
    (ℱ : ∀ i, Set (X i → A i)) {C D ω : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hcov : ∀ i : ι, ∀ ε : ℝ≥0, 0 < ε → supHammingCovering ε (ℱ i) ≠ ⊤ ∧
      ((supHammingCovering ε (ℱ i)).toNat : ℝ) ≤ C * Real.exp (D * ((ε : ℝ)⁻¹) ^ ω)) :
    hammingEntropyIntegral (fun ε ↦ supProjectedHammingCovering proj ε ℱ) ≤
      (Fintype.card ι : ℝ) * √(max 0 (Real.log C)) +
        (Fintype.card ι : ℝ) ^ (1 + ω / 2) * √D / (1 - ω) :=
  hammingEntropyIntegral_prod_le_of_exp_bound
    (fun _ _ h ↦ supProjectedHammingCovering_anti proj h ℱ) hC hD hω0 hω1 hcov fun _ ↦
    supProjectedHammingCovering_le_prod_div proj _ ℱ
end
end ExpBound
end HammingEntropy

/-! ### 4. Concrete Example: One-Dimensional Threshold Class -/

section ThresholdWitness

/-- The one-dimensional class of half-line threshold classifiers
$z \mapsto \mathbf{1}_{z \le \theta}$ on $\mathbb{R}$. -/
def threshClass : Set (ℝ → Bool) := {f | ∃ θ : ℝ, f = fun z ↦ decide (z ≤ θ)}

/-- Definitional expansion of `threshClass`. -/
lemma threshClass_def : threshClass = {f | ∃ θ : ℝ, f = fun z ↦ decide (z ≤ θ)} := by
  rw [threshClass]

/-- Membership characterization for `threshClass`. -/
@[simp, grind =] theorem mem_threshClass_iff {f : ℝ → Bool} :
    f ∈ threshClass ↔ ∃ θ : ℝ, f = fun z ↦ decide (z ≤ θ) := by rw [threshClass_def]; rfl

private lemma empHammingDist_thresh_eq_abs_sub {m : ℕ} (x : Fin m → ℝ) (θ₁ θ₂ : ℝ) :
    empHammingDist x (fun z ↦ decide (z ≤ θ₁)) (fun z ↦ decide (z ≤ θ₂)) =
      ((m : ℝ)⁻¹) * |((Finset.univ.filter (fun j : Fin m ↦ x j ≤ θ₁)).card : ℝ) -
        ((Finset.univ.filter (fun j : Fin m ↦ x j ≤ θ₂)).card : ℝ)| := by
  wlog hle : θ₁ ≤ θ₂ generalizing θ₁ θ₂
  · rw [empHammingDist_comm, abs_sub_comm]; exact this θ₂ θ₁ (le_of_not_ge hle)
  rw [empHammingDist_def, Fintype.card_fin]; congr 1
  let s₁ := Finset.univ.filter (fun j : Fin m ↦ x j ≤ θ₁)
  let s₂ := Finset.univ.filter (fun j : Fin m ↦ x j ≤ θ₂)
  have hsub : s₁ ⊆ s₂ := fun j hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hle⟩
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ decide (x j ≤ θ₁) ≠ decide (x j ≤ θ₂)) =
      s₂ \ s₁ := by
    ext j; simp only [s₁, s₂, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases h1 : x j ≤ θ₁; · simp [h1, h1.trans hle]
    · by_cases h2 : x j ≤ θ₂ <;> simp [h1, h2]
  have hcard := Finset.card_le_card hsub
  change ((Finset.univ.filter (fun j : Fin m ↦ decide (x j ≤ θ₁) ≠ decide (x j ≤ θ₂))).card : ℝ)
    = _
  rw [hfilt, Finset.card_sdiff_of_subset hsub,
    abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hcard)), neg_sub, Nat.cast_sub hcard]

/-- Explicit upper bound on the supremum Hamming covering number of `threshClass`:
$\sup_x N(\varepsilon, \mathcal{F}_{\mathrm{thresh}}|_x) \le \lceil \varepsilon^{-1} \rceil + 2$. -/
theorem supHammingCovering_threshClass_le {ε : ℝ≥0} (hε : 0 < ε) :
    supHammingCovering ε threshClass ≤ (⌈(ε : ℝ)⁻¹⌉₊ + 2 : ℕ) := by
  classical
  rw [supHammingCovering_def]; refine iSup_le fun n ↦ iSup_le fun x ↦ ?_
  let m : ℕ := n + 1; let w : ℝ := (m : ℝ) * (ε : ℝ)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hw_pos : 0 < w := mul_pos hm_pos hε
  let count : ℝ → ℕ := fun θ ↦ (Finset.univ.filter (fun j : Fin m ↦ x j ≤ θ)).card
  let bucket : ℝ → ℕ := fun θ ↦ Nat.floor ((count θ : ℝ) / w)
  let N : ℕ := ⌈(ε : ℝ)⁻¹⌉₊
  have hbucket_le : ∀ θ : ℝ, bucket θ ≤ N := fun θ ↦ by
    have hcnt : (count θ : ℝ) ≤ m :=
      mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
    have hdiv : (count θ : ℝ) / w ≤ (ε : ℝ)⁻¹ :=
      (div_le_div_of_nonneg_right hcnt hw_pos.le).trans_eq (by dsimp [w]; field_simp [hm_pos.ne'])
    exact Nat.cast_le.mp <| (Nat.floor_le (by positivity)).trans (hdiv.trans (Nat.le_ceil _))
  let good : Finset ℕ := (Finset.range (N + 1)).filter (fun q ↦ ∃ θ : ℝ, bucket θ = q)
  let center : ℕ → EmpHamming Bool x := fun q ↦
    if h : ∃ θ : ℝ, bucket θ = q then toEmpHamming Bool x (fun z ↦ decide (z ≤ h.choose))
    else toEmpHamming Bool x (fun z ↦ decide (z ≤ 0))
  let C : Set (EmpHamming Bool x) := good.image center
  have hC_sub : C ⊆ toEmpHamming Bool x '' threshClass := by
    rintro _ hy; rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
    have hex := (Finset.mem_filter.mp hq).2
    exact ⟨fun z ↦ decide (z ≤ hex.choose), ⟨hex.choose, rfl⟩, by simp [center, hex]⟩
  have hC_cov : Metric.IsCover ε (toEmpHamming Bool x '' threshClass) C := by
    rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
    let q := bucket θ; have hex : ∃ θ' : ℝ, bucket θ' = q := ⟨θ, rfl⟩
    refine ⟨center q, Finset.mem_coe.mpr (Finset.mem_image_of_mem center
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbucket_le θ)), hex⟩)), ?_⟩
    change edist _ _ ≤ _
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    simp only [center, hex, ↓reduceDIte, dist_toEmpHamming, empHammingDist_thresh_eq_abs_sub]
    have hb : ∀ ψ, (bucket ψ : ℝ) * w ≤ count ψ ∧ (count ψ : ℝ) < ((bucket ψ : ℝ) + 1) * w :=
      fun ψ ↦ ⟨(le_div_iff₀ hw_pos).mp (Nat.floor_le (by positivity)),
        (div_lt_iff₀ hw_pos).mp (Nat.lt_floor_add_one _)⟩
    have ⟨h1, h2⟩ := hb θ; have ⟨h3, h4⟩ := hb hex.choose; rw [hex.choose_spec] at h3 h4
    have habs : |((count θ : ℝ) - (count hex.choose : ℝ))| ≤ w :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hm_pos.le)).trans_eq
      (by dsimp [w]; field_simp [hm_pos.ne'])
  refine (hC_cov.coveringNumber_le_encard hC_sub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr <| Finset.card_image_le.trans <|
    (Finset.card_filter_le _ _).trans <| (Finset.card_range (N + 1)).le.trans (by omega)

/-- The threshold class has finite Hamming entropy integral. -/
theorem hammingEntropyLinteg_threshClass_lt_top :
    hammingEntropyLinteg (fun ε ↦ supHammingCovering ε threshClass) < ⊤ := by
  have hpt : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      (enatLogEntropy (supHammingCovering (Real.toNNReal (ε ^ 2)) threshClass)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * ε ^ (-(1 / 2 : ℝ))) := fun ε hε ↦ by
    have hε0 : 0 < ε := hε.1
    have h1 := enatLogEntropy_mono
      (supHammingCovering_threshClass_le (Real.toNNReal_pos.mpr (sq_pos_of_pos hε0)))
    rw [enatLogEntropy_coe, Real.coe_toNNReal _ (sq_nonneg ε)] at h1
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.log_natCast_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal ?_
    have hceil : ((⌈(ε ^ 2)⁻¹⌉₊ + 2 : ℕ) : ℝ) ≤ (2 * ε⁻¹) ^ 2 := by
      have h1' : (⌈(ε ^ 2)⁻¹⌉₊ : ℝ) < ε⁻¹ ^ 2 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).trans_eq (by rw [inv_pow])
      have h2' : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by
        rw [inv_pow]; exact (one_le_inv₀ (sq_pos_of_pos hε0)).mpr (pow_le_one₀ hε0.le hε.2)
      push_cast; linarith
    have hlog : Real.log ((⌈(ε ^ 2)⁻¹⌉₊ + 2 : ℕ) : ℝ) ≤ 4 * ε⁻¹ := by
      have h1' := Real.log_le_log (by positivity : (0 : ℝ) < (⌈(ε ^ 2)⁻¹⌉₊ + 2 : ℕ)) hceil
      have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * ε⁻¹)
      rw [Real.log_pow] at h1'; push_cast at h1' ⊢; linarith
    exact (Real.sqrt_le_sqrt hlog).trans_eq <| by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
        Real.rpow_neg hε0.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  have hint : IntegrableOn (fun ε : ℝ ↦ 2 * ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul 2
  refine (setLIntegral_mono' measurableSet_Ioc hpt).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
    fun ε hε ↦ mul_nonneg zero_le_two (Real.rpow_nonneg hε.1.le _))]
  exact ENNReal.ofReal_lt_top

/-- The threshold class has strictly positive Hamming Bochner entropy integral. -/
theorem hammingEntropyIntegral_threshClass_pos :
    0 < hammingEntropyIntegral (fun ε ↦ supHammingCovering ε threshClass) := by
  have hfin := hammingEntropyLinteg_threshClass_lt_top
  rw [hammingEntropyIntegral_eq_toReal_linteg (fun _ _ h ↦ supHammingCovering_anti h _) hfin]
  let x : Fin 2 → ℝ := ![0, 1]
  have hdist01 : dist (toEmpHamming Bool x (fun z ↦ decide (z ≤ 0)))
      (toEmpHamming Bool x (fun z ↦ decide (z ≤ 1))) = 1 / 2 := by
    rw [dist_toEmpHamming, empHammingDist_thresh_eq_abs_sub x 0 1,
      show Finset.univ.filter (fun j : Fin 2 ↦ x j ≤ 0) = {0} from by
        ext j; fin_cases j <;> simp [x],
      show Finset.univ.filter (fun j : Fin 2 ↦ x j ≤ 1) = {0, 1} from by
        ext j; fin_cases j <;> simp [x]]
    norm_num
  have hpt : ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 3), ENNReal.ofReal (√(Real.log 2)) ≤
      (enatLogEntropy (supHammingCovering (Real.toNNReal (ε ^ 2)) threshClass)) ^ (1 / 2 : ℝ) :=
    fun ε hε ↦ by
      let δ : ℝ≥0 := Real.toNNReal (ε ^ 2)
      have hδ_le : (δ : ℝ) ≤ 1 / 9 := by
        rw [Real.coe_toNNReal _ (sq_nonneg ε)]; nlinarith [hε.1, hε.2]
      have hcov2 : 2 ≤ supHammingCovering δ threshClass := by
        refine le_trans ?_ (coveringNumber_toEmpHamming_le_supHammingCovering x δ threshClass)
        by_contra hlt; rw [not_le] at hlt
        have hne := (lt_trans hlt (ENat.natCast_lt_top 2)).ne
        have hsub : (Metric.minimalCover δ (toEmpHamming Bool x '' threshClass)).Subsingleton :=
          Set.encard_le_one_iff_subsingleton.mp
            ((Metric.encard_minimalCover hne).symm ▸ Order.le_of_lt_add_one hlt)
        obtain ⟨c₀, hc₀, hd₀⟩ := Set.mem_iUnion₂.mp ((Metric.isCover_minimalCover
          hne).subset_iUnion_closedBall ⟨fun z ↦ decide (z ≤ 0), ⟨0, rfl⟩, rfl⟩)
        obtain ⟨c₁, hc₁, hd₁⟩ := Set.mem_iUnion₂.mp ((Metric.isCover_minimalCover
          hne).subset_iUnion_closedBall ⟨fun z ↦ decide (z ≤ 1), ⟨1, rfl⟩, rfl⟩)
        have htri := dist_triangle (toEmpHamming Bool x (fun z ↦ decide (z ≤ 0))) c₀
          (toEmpHamming Bool x (fun z ↦ decide (z ≤ 1)))
        rw [dist_comm c₀] at htri
        linarith [Metric.mem_closedBall.mp hd₀, hsub hc₀ hc₁ ▸ Metric.mem_closedBall.mp hd₁]
      have h2 : ENNReal.ofReal (Real.log 2) ≤
          enatLogEntropy (supHammingCovering δ threshClass) := by
        have := enatLogEntropy_mono hcov2
        rwa [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, enatLogEntropy_coe, Nat.cast_ofNat] at this
      refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq' ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.log_nonneg one_le_two) (by norm_num),
        ← Real.sqrt_eq_rpow]
  have hlow : ENNReal.ofReal ((1 / 3 : ℝ) * √(Real.log 2)) ≤
      hammingEntropyLinteg (fun ε ↦ supHammingCovering ε threshClass) := calc
    ENNReal.ofReal ((1 / 3 : ℝ) * √(Real.log 2))
      = ∫⁻ _ in Set.Ioc (0 : ℝ) (1 / 3), ENNReal.ofReal (√(Real.log 2)) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) (1 / 3), (enatLogEntropy
          (supHammingCovering (Real.toNNReal (ε ^ 2)) threshClass)) ^ (1 / 2 : ℝ) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ ≤ hammingEntropyLinteg (fun ε ↦ supHammingCovering ε threshClass) :=
        lintegral_mono_set (Set.Ioc_subset_Ioc_right (by norm_num))
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos one_lt_two)))
    ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hlow)

end ThresholdWitness

end ProbabilityTheory
