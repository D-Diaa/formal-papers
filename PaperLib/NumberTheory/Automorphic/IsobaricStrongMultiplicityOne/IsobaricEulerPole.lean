module

public import PaperLib.NumberTheory.AutomorphicForm.SatakeTrace
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Data.Multiset.Bind
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Isobaric Sums, Rankin–Selberg Euler Products, and Exact Pole Orders at $s = 1$

Formal and analytic theory of isobaric sums $\Pi = \boxplus_{a} \pi_a^{\boxplus m_a}$ of unitary
cuspidal automorphic representations of $\mathrm{GL}_n(\mathbb{A}_F)$ over a number field $F$:

- Additive Satake multiset union $\alpha_v(\Pi) = \bigsqcup_a m_a \cdot \alpha_v(\pi_a)$,
  tensor-product Rankin–Selberg Satake multisets $\alpha_v(\Pi) \otimes \alpha_v(\Pi')$, and
  exact bilinearity of local inverse Euler factors.
- Symmetric-square and exterior-square local Satake factorization
  $P_v(\alpha \otimes \alpha, X) = P_v(\mathrm{Sym}^2 \alpha, X) \cdot P_v(\wedge^2 \alpha, X)$.
- Strict Jacquet–Shalika local bound $|\alpha_{v,j}| < q_v^{1/2}$ deduced from the
  Luo–Rudnick–Sarnak exponent bound $|\alpha_{v,j}| \le q_v^{1/2 - 1/(n^2 + 1)}$.
- Exact real-axis and complex pole-order calculus at $s = 1$ (`HasRealPoleOrderAtOne`,
  `HasComplexPoleOrderAtOne`) and simple pole of partial Dedekind zeta functions $\zeta_F^S(s)$.
- Bilinearity, Euler-product factorization, exact pole order
  $-\mathrm{ord}_{s=1} L^S(s, \Pi \times (\Pi')^\vee) = \sum_a m_a m'_a$, positive self-pairing
  residue, Gram-matrix cuspidality criterion, and finite-set Jacquet–Shalika uniqueness of
  unitary isobaric decompositions.

## Literature references

- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I & II*, Amer. J. Math. 103 (1981), 499–558 and 777–815.
- H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464.
-/

public section

namespace PaperLib.AutomorphicForm

open _root_.AutomorphicForm

open Filter Topology NumberField IsDedekindDomain
open scoped BigOperators

section IsobaricSumAlgebra

/-- Formal isobaric sum $\Pi = \boxplus_{a} \pi_a^{\boxplus m_a}$ of finitely many isomorphism
classes of unitary cuspidal automorphic representations, encoded as a finitely supported
multiplicity function $\iota \to_0 \mathbb{N}$. -/
public abbrev IsobaricSum (ι : Type*) : Type _ := ι →₀ ℕ

variable {ι : Type*}

/-- Gram inner product $\langle P, Q \rangle = \sum_a m_a m'_a$ of two formal isobaric sums. -/
def isobaricInner (P Q : IsobaricSum ι) : ℕ :=
  P.sum fun a m ↦ m * Q a

/-- Defining formula for `PaperLib.AutomorphicForm.isobaricInner`. -/
lemma isobaricInner_def (P Q : IsobaricSum ι) :
    isobaricInner P Q = P.sum fun a m ↦ m * Q a := by rfl

/-- Left-zero vanishing of `PaperLib.AutomorphicForm.isobaricInner`. -/
@[simp, grind =]
lemma isobaricInner_zero_left (Q : IsobaricSum ι) :
    isobaricInner (0 : IsobaricSum ι) Q = 0 := by simp [isobaricInner]

/-- Right-zero vanishing of `PaperLib.AutomorphicForm.isobaricInner`. -/
@[simp, grind =]
lemma isobaricInner_zero_right (P : IsobaricSum ι) :
    isobaricInner P (0 : IsobaricSum ι) = 0 := by simp [isobaricInner]

/-- Evaluation of `PaperLib.AutomorphicForm.isobaricInner` against a single cuspidal summand on
the left. -/
@[simp, grind =]
lemma isobaricInner_single_left (a : ι) (m : ℕ) (Q : IsobaricSum ι) :
    isobaricInner (Finsupp.single a m) Q = m * Q a := by
  simp [isobaricInner, Finsupp.sum_single_index]

/-- Evaluation of `PaperLib.AutomorphicForm.isobaricInner` against a single cuspidal summand on
the right. -/
@[simp, grind =]
lemma isobaricInner_single_right (P : IsobaricSum ι) (a : ι) (m : ℕ) :
    isobaricInner P (Finsupp.single a m) = P a * m := by
  classical
  simp only [isobaricInner, Finsupp.sum, Finsupp.single_apply]
  by_cases ha : a ∈ P.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro h; exact absurd ha h
  · have h0 : P a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro b hb; simp [show a ≠ b from fun h ↦ ha (h ▸ hb)]

/-- Symmetry of the isobaric Gram inner product $\langle P, Q \rangle = \langle Q, P \rangle$. -/
theorem isobaricInner_comm (P Q : IsobaricSum ι) :
    isobaricInner P Q = isobaricInner Q P := by
  classical
  have h1 : isobaricInner P Q = ∑ a ∈ P.support ∪ Q.support, P a * Q a := by
    rw [isobaricInner, Finsupp.sum]
    exact Finset.sum_subset Finset.subset_union_left fun a _ ha ↦ by
      simp [Finsupp.notMem_support_iff.mp ha]
  have h2 : isobaricInner Q P = ∑ a ∈ P.support ∪ Q.support, Q a * P a := by
    rw [isobaricInner, Finsupp.sum]
    exact Finset.sum_subset Finset.subset_union_right fun a _ ha ↦ by
      simp [Finsupp.notMem_support_iff.mp ha]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Additivity of `PaperLib.AutomorphicForm.isobaricInner` in the first argument. -/
@[simp, grind =]
theorem isobaricInner_add_left (P₁ P₂ Q : IsobaricSum ι) :
    isobaricInner (P₁ + P₂) Q = isobaricInner P₁ Q + isobaricInner P₂ Q := by
  simp only [isobaricInner]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Additivity of `PaperLib.AutomorphicForm.isobaricInner` in the second argument. -/
@[simp, grind =]
theorem isobaricInner_add_right (P Q₁ Q₂ : IsobaricSum ι) :
    isobaricInner P (Q₁ + Q₂) = isobaricInner P Q₁ + isobaricInner P Q₂ := by
  rw [isobaricInner_comm, isobaricInner_add_left, isobaricInner_comm Q₁, isobaricInner_comm Q₂]

/-- Scalar multiplication in the first argument of `PaperLib.AutomorphicForm.isobaricInner`. -/
@[simp, grind =]
theorem isobaricInner_smul_left (k : ℕ) (P Q : IsobaricSum ι) :
    isobaricInner (k • P) Q = k * isobaricInner P Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, isobaricInner_add_left, ih, add_mul, one_mul]

/-- Scalar multiplication in the second argument of `PaperLib.AutomorphicForm.isobaricInner`. -/
@[simp, grind =]
theorem isobaricInner_smul_right (k : ℕ) (P Q : IsobaricSum ι) :
    isobaricInner P (k • Q) = k * isobaricInner P Q := by
  rw [isobaricInner_comm, isobaricInner_smul_left, isobaricInner_comm]

/-- Self-pairing formula $\langle P, P \rangle = \sum_{a \in \mathrm{supp}(P)} m_a^2$. -/
theorem isobaricInner_self_eq_sum_sq (P : IsobaricSum ι) :
    isobaricInner P P = ∑ a ∈ P.support, (P a) ^ 2 := by
  simp only [isobaricInner, Finsupp.sum, sq]

/-- Self-pairing vanishes if and only if the isobaric sum is zero. -/
theorem isobaricInner_self_eq_zero_iff (P : IsobaricSum ι) :
    isobaricInner P P = 0 ↔ P = 0 := by
  rw [isobaricInner_self_eq_sum_sq, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext a
    by_cases ha : a ∈ P.support
    · exact sq_eq_zero_iff.mp (h a ha)
    · exact Finsupp.notMem_support_iff.mp ha
  · rintro rfl; simp

/-- Cuspidality criterion from the self-pairing Gram norm: $\langle P, P \rangle = 1$ if and only
if $P$ is a single cuspidal summand with multiplicity $1$. -/
theorem isobaricInner_self_eq_one_iff (P : IsobaricSum ι) :
    isobaricInner P P = 1 ↔ ∃ a : ι, P = Finsupp.single a 1 := by
  classical
  constructor
  · intro h
    rw [isobaricInner_self_eq_sum_sq] at h
    have hcard : P.support.card = 1 := by
      have hle : P.support.card ≤ ∑ a ∈ P.support, (P a) ^ 2 := by
        calc P.support.card = ∑ _a ∈ P.support, 1 := by simp
          _ ≤ ∑ a ∈ P.support, (P a) ^ 2 := Finset.sum_le_sum fun a ha ↦ by
            have hpos : 1 ≤ P a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
            nlinarith
      have hpos : 0 < P.support.card := by
        by_contra h0
        simp only [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at h0
        rw [h0] at h; simp at h
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    rw [ha, Finset.sum_singleton] at h
    have hm : P a = 1 := by nlinarith
    refine ⟨a, ?_⟩
    ext b
    by_cases hb : b = a
    · subst hb; simp [hm]
    · have hnot : b ∉ P.support := by rw [ha]; simp [hb]
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hb]
  · rintro ⟨a, rfl⟩; simp

/-- Any isobaric sum with total multiplicity at least $2$ has self-pairing strictly greater than
$1$, and hence cannot mimic a single cuspidal representation. -/
theorem one_lt_isobaricInner_self_of_two_le_sum {P : IsobaricSum ι}
    (h : 2 ≤ P.sum fun _ m ↦ m) : 1 < isobaricInner P P := by
  have hle : (P.sum fun _ m ↦ m) ≤ isobaricInner P P := by
    rw [isobaricInner_self_eq_sum_sq, Finsupp.sum]
    exact Finset.sum_le_sum fun a _ ↦ by nlinarith
  omega

/-- Two formal isobaric sums with the same Gram pairings against every single cuspidal class are
identical. -/
theorem isobaricSum_eq_of_isobaricInner_single_eq {P Q : IsobaricSum ι}
    (h : ∀ a : ι, isobaricInner P (Finsupp.single a 1) = isobaricInner Q (Finsupp.single a 1)) :
    P = Q := by
  ext a; simpa using h a

end IsobaricSumAlgebra

section LocalSatakeAndEulerFactors

variable {ι : Type*}

/-- Additive Satake multiset union $\alpha_v(P) = \bigsqcup_a m_a \cdot \alpha_v(\pi_a)$ of an
isobaric sum $P = \boxplus_a \pi_a^{\boxplus m_a}$ at a place $v$. -/
def isobaricSatakeMultiset {V : Type*} (satake : ι → V → Multiset ℂ)
    (P : IsobaricSum ι) (v : V) : Multiset ℂ :=
  P.sum fun a m ↦ m • satake a v

/-- Defining formula for `PaperLib.AutomorphicForm.isobaricSatakeMultiset`. -/
lemma isobaricSatakeMultiset_def {V : Type*} (satake : ι → V → Multiset ℂ)
    (P : IsobaricSum ι) (v : V) :
    isobaricSatakeMultiset satake P v = P.sum fun a m ↦ m • satake a v := by rfl

/-- Zero isobaric sum has empty Satake multiset. -/
@[simp, grind =]
lemma isobaricSatakeMultiset_zero {V : Type*} (satake : ι → V → Multiset ℂ) (v : V) :
    isobaricSatakeMultiset satake (0 : IsobaricSum ι) v = 0 := by simp [isobaricSatakeMultiset]

/-- Satake multiset of a single cuspidal component with multiplicity $m$. -/
@[simp, grind =]
lemma isobaricSatakeMultiset_single {V : Type*} (satake : ι → V → Multiset ℂ)
    (a : ι) (m : ℕ) (v : V) :
    isobaricSatakeMultiset satake (Finsupp.single a m) v = m • satake a v := by
  simp [isobaricSatakeMultiset]

/-- Additivity of Satake multisets under isobaric sum. -/
@[simp, grind =]
theorem isobaricSatakeMultiset_add {V : Type*} (satake : ι → V → Multiset ℂ)
    (P₁ P₂ : IsobaricSum ι) (v : V) :
    isobaricSatakeMultiset satake (P₁ + P₂) v =
      isobaricSatakeMultiset satake P₁ v + isobaricSatakeMultiset satake P₂ v := by
  simp only [isobaricSatakeMultiset]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)

/-- Scalar multiplicity compatibility for `PaperLib.AutomorphicForm.isobaricSatakeMultiset`. -/
@[simp, grind =]
theorem isobaricSatakeMultiset_smul {V : Type*} (satake : ι → V → Multiset ℂ)
    (k : ℕ) (P : IsobaricSum ι) (v : V) :
    isobaricSatakeMultiset satake (k • P) v = k • isobaricSatakeMultiset satake P v := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, isobaricSatakeMultiset_add, ih, succ_nsmul]

/-- Total degree (cardinality) of the Satake multiset of an isobaric sum. -/
theorem card_isobaricSatakeMultiset {V : Type*} (satake : ι → V → Multiset ℂ)
    (P : IsobaricSum ι) (v : V) :
    (isobaricSatakeMultiset satake P v).card = P.sum fun a m ↦ m * (satake a v).card := by
  classical
  simp only [isobaricSatakeMultiset, Finsupp.sum]
  induction P.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, Multiset.card_nsmul, ih]

/-- Inverse local Euler polynomial $P(A, X) = \prod_{\alpha \in A} (1 - \alpha X)$ attached to a
finite multiset $A$ of complex Satake parameters. -/
def invLocalEulerPoly (A : Multiset ℂ) (X : ℂ) : ℂ :=
  (A.map fun α ↦ 1 - α * X).prod

/-- Defining formula for `PaperLib.AutomorphicForm.invLocalEulerPoly`. -/
lemma invLocalEulerPoly_def (A : Multiset ℂ) (X : ℂ) :
    invLocalEulerPoly A X = (A.map fun α ↦ 1 - α * X).prod := by rfl

/-- Empty Satake multiset yields constant inverse Euler polynomial $1$. -/
@[simp, grind =]
lemma invLocalEulerPoly_zero (X : ℂ) : invLocalEulerPoly 0 X = 1 := by simp [invLocalEulerPoly]

/-- Singleton Satake multiset $\{\alpha\}$ yields $1 - \alpha X$. -/
@[simp, grind =]
lemma invLocalEulerPoly_singleton (α X : ℂ) : invLocalEulerPoly {α} X = 1 - α * X := by
  simp [invLocalEulerPoly]

/-- Multiplicativity of `PaperLib.AutomorphicForm.invLocalEulerPoly` under multiset union. -/
@[simp, grind =]
theorem invLocalEulerPoly_add (A B : Multiset ℂ) (X : ℂ) :
    invLocalEulerPoly (A + B) X = invLocalEulerPoly A X * invLocalEulerPoly B X := by
  simp [invLocalEulerPoly]

/-- Power compatibility of `PaperLib.AutomorphicForm.invLocalEulerPoly` under multiset scaling. -/
@[simp, grind =]
theorem invLocalEulerPoly_nsmul (m : ℕ) (A : Multiset ℂ) (X : ℂ) :
    invLocalEulerPoly (m • A) X = (invLocalEulerPoly A X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, invLocalEulerPoly_add, ih, pow_succ]

/-- Evaluation at $X = 0$ equals $1$. -/
@[simp, grind =]
lemma invLocalEulerPoly_eval_zero (A : Multiset ℂ) : invLocalEulerPoly A 0 = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, invLocalEulerPoly_add, invLocalEulerPoly_singleton, ih]; ring

/-- Compatibility of `PaperLib.AutomorphicForm.invLocalEulerPoly` with the canonical tuple inverse
$\mathrm{GL}_n$ factor `AutomorphicForm.invGLnFactor`. -/
theorem invLocalEulerPoly_ofFn {m : ℕ} (α : Fin m → ℂ) (X : ℂ) :
    invLocalEulerPoly (Multiset.ofList (List.ofFn α)) X = invGLnFactor α X := by
  rw [invLocalEulerPoly_def, invGLnFactor_def, Multiset.map_coe, Multiset.prod_coe,
    List.map_ofFn, Fin.prod_univ_def, List.ofFn_eq_map]; rfl

/-- Nonvanishing of `PaperLib.AutomorphicForm.invLocalEulerPoly` when $|\alpha| |X| < 1$ for all
$\alpha \in A$. -/
theorem invLocalEulerPoly_ne_zero_of_norm_mul_lt_one {A : Multiset ℂ} {X : ℂ}
    (h : ∀ α ∈ A, ‖α‖ * ‖X‖ < 1) : invLocalEulerPoly A X ≠ 0 := by
  rw [invLocalEulerPoly_def]
  refine Multiset.prod_ne_zero fun hz ↦ ?_
  rcases Multiset.mem_map.mp hz with ⟨α, hα, h0⟩
  have h1 : α * X = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖α‖ * ‖X‖ = 1 := by rw [← norm_mul, h1, norm_one]
  linarith [h α hα]

/-- Rankin–Selberg tensor-product Satake multiset $A \otimes B = \{\alpha \beta : \alpha \in A,
\beta \in B\}$. -/
def rankinSelbergSatakeMultiset (A B : Multiset ℂ) : Multiset ℂ :=
  (A ×ˢ B).map fun p ↦ p.1 * p.2

/-- Defining formula for `PaperLib.AutomorphicForm.rankinSelbergSatakeMultiset`. -/
lemma rankinSelbergSatakeMultiset_def (A B : Multiset ℂ) :
    rankinSelbergSatakeMultiset A B = (A ×ˢ B).map fun p ↦ p.1 * p.2 := by rfl

/-- Cardinality of the Rankin–Selberg Satake multiset equals $|A| \cdot |B|$. -/
@[simp, grind =]
lemma card_rankinSelbergSatakeMultiset (A B : Multiset ℂ) :
    (rankinSelbergSatakeMultiset A B).card = A.card * B.card := by
  simp [rankinSelbergSatakeMultiset]

/-- Left-zero vanishing of `PaperLib.AutomorphicForm.rankinSelbergSatakeMultiset`. -/
@[simp, grind =]
lemma rankinSelbergSatakeMultiset_zero_left (B : Multiset ℂ) :
    rankinSelbergSatakeMultiset 0 B = 0 := by simp [rankinSelbergSatakeMultiset]

/-- Right-zero vanishing of `PaperLib.AutomorphicForm.rankinSelbergSatakeMultiset`. -/
@[simp, grind =]
lemma rankinSelbergSatakeMultiset_zero_right (A : Multiset ℂ) :
    rankinSelbergSatakeMultiset A 0 = 0 := by simp [rankinSelbergSatakeMultiset]

/-- Singleton evaluation of `PaperLib.AutomorphicForm.rankinSelbergSatakeMultiset`. -/
@[simp, grind =]
lemma rankinSelbergSatakeMultiset_singleton (α β : ℂ) :
    rankinSelbergSatakeMultiset {α} {β} = {α * β} := by simp [rankinSelbergSatakeMultiset]

/-- Left additivity of `PaperLib.AutomorphicForm.rankinSelbergSatakeMultiset`. -/
@[simp, grind =]
theorem rankinSelbergSatakeMultiset_add_left (A₁ A₂ B : Multiset ℂ) :
    rankinSelbergSatakeMultiset (A₁ + A₂) B =
      rankinSelbergSatakeMultiset A₁ B + rankinSelbergSatakeMultiset A₂ B := by
  simp [rankinSelbergSatakeMultiset, Multiset.add_product]

/-- Right additivity of `PaperLib.AutomorphicForm.rankinSelbergSatakeMultiset`. -/
@[simp, grind =]
theorem rankinSelbergSatakeMultiset_add_right (A B₁ B₂ : Multiset ℂ) :
    rankinSelbergSatakeMultiset A (B₁ + B₂) =
      rankinSelbergSatakeMultiset A B₁ + rankinSelbergSatakeMultiset A B₂ := by
  simp [rankinSelbergSatakeMultiset, Multiset.product_add]

private lemma rankinSelbergSatakeMultiset_singleton_comm (a : ℂ) (B : Multiset ℂ) :
    rankinSelbergSatakeMultiset {a} B = rankinSelbergSatakeMultiset B {a} := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [← Multiset.singleton_add, rankinSelbergSatakeMultiset_add_right,
      rankinSelbergSatakeMultiset_add_left, ih]
    simp [mul_comm]

/-- Commutativity of `PaperLib.AutomorphicForm.rankinSelbergSatakeMultiset`. -/
theorem rankinSelbergSatakeMultiset_comm (A B : Multiset ℂ) :
    rankinSelbergSatakeMultiset A B = rankinSelbergSatakeMultiset B A := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, rankinSelbergSatakeMultiset_add_left,
      rankinSelbergSatakeMultiset_add_right, ih, rankinSelbergSatakeMultiset_singleton_comm]

/-- Membership characterization for `PaperLib.AutomorphicForm.rankinSelbergSatakeMultiset`. -/
theorem mem_rankinSelbergSatakeMultiset_iff {A B : Multiset ℂ} {γ : ℂ} :
    γ ∈ rankinSelbergSatakeMultiset A B ↔ ∃ α ∈ A, ∃ β ∈ B, α * β = γ := by
  simp only [rankinSelbergSatakeMultiset, Multiset.mem_map, Multiset.mem_product, Prod.exists]
  exact ⟨fun ⟨α, β, ⟨hα, hβ⟩, h⟩ ↦ ⟨α, hα, β, hβ, h⟩,
    fun ⟨α, hα, β, hβ, h⟩ ↦ ⟨α, β, ⟨hα, hβ⟩, h⟩⟩

private lemma rankinSelbergSatakeMultiset_map_mul_singleton (c a : ℂ) (B : Multiset ℂ) :
    rankinSelbergSatakeMultiset ({a * c} : Multiset ℂ) B =
      (rankinSelbergSatakeMultiset {a} B).map (· * c) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [← Multiset.singleton_add, rankinSelbergSatakeMultiset_add_right,
      rankinSelbergSatakeMultiset_add_right, Multiset.map_add, ih]
    simp [mul_right_comm]

/-- Scaling the first Satake multiset by $c$ scales every tensor-product parameter by $c$. -/
theorem rankinSelbergSatakeMultiset_map_mul_left (c : ℂ) (A B : Multiset ℂ) :
    rankinSelbergSatakeMultiset (A.map (· * c)) B =
      (rankinSelbergSatakeMultiset A B).map (· * c) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, rankinSelbergSatakeMultiset_add_left,
      rankinSelbergSatakeMultiset_add_left, Multiset.map_add, ih, Multiset.map_singleton,
      rankinSelbergSatakeMultiset_map_mul_singleton]

/-- Scaling the second Satake multiset by $c$ scales every tensor-product parameter by $c$. -/
theorem rankinSelbergSatakeMultiset_map_mul_right (c : ℂ) (A B : Multiset ℂ) :
    rankinSelbergSatakeMultiset A (B.map (· * c)) =
      (rankinSelbergSatakeMultiset A B).map (· * c) := by
  rw [rankinSelbergSatakeMultiset_comm, rankinSelbergSatakeMultiset_map_mul_left,
    rankinSelbergSatakeMultiset_comm]

/-- Inverse local Rankin–Selberg Euler factor
$P_v(A \otimes B, X) = \prod_{\alpha \in A} \prod_{\beta \in B} (1 - \alpha \beta X)$. -/
def invRankinSelbergLocalFactor (A B : Multiset ℂ) (X : ℂ) : ℂ :=
  invLocalEulerPoly (rankinSelbergSatakeMultiset A B) X

/-- Defining formula for `PaperLib.AutomorphicForm.invRankinSelbergLocalFactor`. -/
lemma invRankinSelbergLocalFactor_def (A B : Multiset ℂ) (X : ℂ) :
    invRankinSelbergLocalFactor A B X = invLocalEulerPoly (rankinSelbergSatakeMultiset A B) X := by
  rfl

/-- Left-zero identity for `PaperLib.AutomorphicForm.invRankinSelbergLocalFactor`. -/
@[simp, grind =]
lemma invRankinSelbergLocalFactor_zero_left (B : Multiset ℂ) (X : ℂ) :
    invRankinSelbergLocalFactor 0 B X = 1 := by simp [invRankinSelbergLocalFactor]

/-- Right-zero identity for `PaperLib.AutomorphicForm.invRankinSelbergLocalFactor`. -/
@[simp, grind =]
lemma invRankinSelbergLocalFactor_zero_right (A : Multiset ℂ) (X : ℂ) :
    invRankinSelbergLocalFactor A 0 X = 1 := by simp [invRankinSelbergLocalFactor]

/-- Singleton evaluation of `PaperLib.AutomorphicForm.invRankinSelbergLocalFactor`. -/
@[simp, grind =]
lemma invRankinSelbergLocalFactor_singleton (α β X : ℂ) :
    invRankinSelbergLocalFactor {α} {β} X = 1 - α * β * X := by
  simp [invRankinSelbergLocalFactor]

/-- Left multiplicativity of `PaperLib.AutomorphicForm.invRankinSelbergLocalFactor`. -/
@[simp, grind =]
theorem invRankinSelbergLocalFactor_add_left (A₁ A₂ B : Multiset ℂ) (X : ℂ) :
    invRankinSelbergLocalFactor (A₁ + A₂) B X =
      invRankinSelbergLocalFactor A₁ B X * invRankinSelbergLocalFactor A₂ B X := by
  simp [invRankinSelbergLocalFactor]

/-- Right multiplicativity of `PaperLib.AutomorphicForm.invRankinSelbergLocalFactor`. -/
@[simp, grind =]
theorem invRankinSelbergLocalFactor_add_right (A B₁ B₂ : Multiset ℂ) (X : ℂ) :
    invRankinSelbergLocalFactor A (B₁ + B₂) X =
      invRankinSelbergLocalFactor A B₁ X * invRankinSelbergLocalFactor A B₂ X := by
  simp [invRankinSelbergLocalFactor]

/-- Scaling a Satake multiset by $c$ shifts $X \mapsto c X$ in the inverse Euler polynomial. -/
theorem invLocalEulerPoly_map_mul (c : ℂ) (A : Multiset ℂ) (X : ℂ) :
    invLocalEulerPoly (A.map (· * c)) X = invLocalEulerPoly A (c * X) := by
  simp only [invLocalEulerPoly, Multiset.map_map, Function.comp_def, mul_assoc]

/-- Exact bilinearity of local Rankin–Selberg inverse Euler factors for isobaric sums. -/
theorem invRankinSelbergLocalFactor_isobaric {ι' V : Type*}
    (satake : ι → V → Multiset ℂ) (satake' : ι' → V → Multiset ℂ)
    (P : IsobaricSum ι) (Q : IsobaricSum ι') (v : V) (X : ℂ) :
    invRankinSelbergLocalFactor (isobaricSatakeMultiset satake P v)
        (isobaricSatakeMultiset satake' Q v) X =
      ∏ a ∈ P.support, ∏ b ∈ Q.support,
        (invRankinSelbergLocalFactor (satake a v) (satake' b v) X) ^ (P a * Q b) := by
  classical
  have hleft : ∀ (S : Finset ι) (f : ι → Multiset ℂ) (B : Multiset ℂ),
      invRankinSelbergLocalFactor (∑ a ∈ S, f a) B X =
        ∏ a ∈ S, invRankinSelbergLocalFactor (f a) B X := by
    intro S f B
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, invRankinSelbergLocalFactor_add_left, ih, Finset.prod_insert ha]
  have hright : ∀ (A : Multiset ℂ) (T : Finset ι') (g : ι' → Multiset ℂ),
      invRankinSelbergLocalFactor A (∑ b ∈ T, g b) X =
        ∏ b ∈ T, invRankinSelbergLocalFactor A (g b) X := by
    intro A T g
    induction T using Finset.induction_on with
    | empty => simp
    | insert b t hb ih =>
      rw [Finset.sum_insert hb, invRankinSelbergLocalFactor_add_right, ih, Finset.prod_insert hb]
  have hnsmul_right : ∀ (m' : ℕ) (A B : Multiset ℂ),
      invRankinSelbergLocalFactor A (m' • B) X = (invRankinSelbergLocalFactor A B X) ^ m' := by
    intro m' A B
    induction m' with
    | zero => simp
    | succ m' ih => rw [succ_nsmul, invRankinSelbergLocalFactor_add_right, ih, pow_succ]
  have hnsmul : ∀ (m m' : ℕ) (A B : Multiset ℂ),
      invRankinSelbergLocalFactor (m • A) (m' • B) X =
        (invRankinSelbergLocalFactor A B X) ^ (m * m') := by
    intro m m' A B
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, invRankinSelbergLocalFactor_add_left, ih, hnsmul_right,
        ← pow_add, add_mul, one_mul]
  simp only [isobaricSatakeMultiset, Finsupp.sum]
  rw [hleft]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [hright]
  exact Finset.prod_congr rfl fun b _ ↦ hnsmul (P a) (Q b) (satake a v) (satake' b v)

/-- Symmetric-square Satake multiset $\mathrm{Sym}^2(\alpha) = \{\alpha_i \alpha_j : i \le j\}$. -/
def sym2SatakeMultiset {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≤ p.2).val.map fun p ↦ α p.1 * α p.2

/-- Exterior-square Satake multiset $\wedge^2(\alpha) = \{\alpha_i \alpha_j : i < j\}$. -/
def wedge2SatakeMultiset {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).val.map fun p ↦ α p.1 * α p.2

/-- Defining formula for `PaperLib.AutomorphicForm.sym2SatakeMultiset`. -/
lemma sym2SatakeMultiset_def {n : ℕ} (α : Fin n → ℂ) :
    sym2SatakeMultiset α =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≤ p.2).val.map
        fun p ↦ α p.1 * α p.2 := by rfl

/-- Defining formula for `PaperLib.AutomorphicForm.wedge2SatakeMultiset`. -/
lemma wedge2SatakeMultiset_def {n : ℕ} (α : Fin n → ℂ) :
    wedge2SatakeMultiset α =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).val.map
        fun p ↦ α p.1 * α p.2 := by rfl

/-- For $\mathrm{GL}_1$, the exterior-square Satake multiset is empty. -/
@[simp, grind =]
theorem wedge2SatakeMultiset_fin_one (α : Fin 1 → ℂ) : wedge2SatakeMultiset α = 0 := by
  simp only [wedge2SatakeMultiset, Multiset.map_eq_zero, Finset.val_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p _
  exact not_lt_of_ge (le_of_eq (Subsingleton.elim p.2 p.1))

/-- For $\mathrm{GL}_1$, the symmetric-square Satake multiset is $\{\alpha_0^2\}$. -/
@[simp, grind =]
theorem sym2SatakeMultiset_fin_one (α : Fin 1 → ℂ) :
    sym2SatakeMultiset α = {α 0 * α 0} := by
  have hfilt : ((Finset.univ : Finset (Fin 1 × Fin 1)).filter fun p ↦ p.1 ≤ p.2) = {(0, 0)} := by
    ext ⟨i, j⟩; simp [Fin.eq_zero i, Fin.eq_zero j]
  rw [sym2SatakeMultiset_def, hfilt]; simp

private lemma multiset_singleton_product_map_eq {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (a : α) (t : Multiset β) :
    ({f a} : Multiset γ) ×ˢ (t.map g) = (({a} : Multiset α) ×ˢ t).map fun p ↦ (f p.1, g p.2) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, Multiset.product_add, Multiset.product_add,
      Multiset.map_add, ih]
    simp

private lemma multiset_product_map_eq {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (s : Multiset α) (t : Multiset β) :
    (s.map f) ×ˢ (t.map g) = (s ×ˢ t).map fun p ↦ (f p.1, g p.2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, Multiset.add_product, Multiset.add_product,
      Multiset.map_add, ih, Multiset.map_singleton, multiset_singleton_product_map_eq]

/-- Exact multiset decomposition $\alpha \otimes \alpha = \mathrm{Sym}^2(\alpha) \sqcup
\wedge^2(\alpha)$ of the tensor square of a Satake parameter tuple. -/
theorem rankinSelbergSatakeMultiset_self_eq_sym2_add_wedge2 {n : ℕ} (α : Fin n → ℂ) :
    rankinSelbergSatakeMultiset (Multiset.ofList (List.ofFn α))
        (Multiset.ofList (List.ofFn α)) =
      sym2SatakeMultiset α + wedge2SatakeMultiset α := by
  have hofFn : Multiset.ofList (List.ofFn α) = (Finset.univ : Finset (Fin n)).val.map α := by
    change Multiset.ofList (List.ofFn α) = (Multiset.ofList (List.finRange n)).map α
    rw [Multiset.map_coe, ← List.ofFn_eq_map]
  have hprod :
      rankinSelbergSatakeMultiset (Multiset.ofList (List.ofFn α))
          (Multiset.ofList (List.ofFn α)) =
        (Finset.univ : Finset (Fin n × Fin n)).val.map fun p ↦ α p.1 * α p.2 := by
    rw [hofFn, rankinSelbergSatakeMultiset_def, multiset_product_map_eq, Multiset.map_map]; rfl
  rw [hprod]
  let S₁ : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let S₂ : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact not_lt_of_ge hp1 hp2
  have hunion : S₁.disjUnion S₂ hdisj = Finset.univ := by
    ext p
    simp only [S₁, S₂, Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt p.1 p.2
  have hval : (Finset.univ : Finset (Fin n × Fin n)).val = S₁.val + S₂.val := by
    rw [← hunion, Finset.disjUnion_val]
  rw [hval, Multiset.map_add, sym2SatakeMultiset_def, wedge2SatakeMultiset_def]
  congr 1
  let e : (Fin n × Fin n) ≃ (Fin n × Fin n) := Equiv.prodComm (Fin n) (Fin n)
  have hmap : S₂.val.map (fun p ↦ α p.1 * α p.2) =
      (S₂.map e.toEmbedding).val.map (fun p ↦ α p.1 * α p.2) := by
    rw [Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun p _ ↦ by simp [e, mul_comm]
  rw [hmap]; congr 2; ext ⟨i, j⟩; simp [S₂, e]

/-- Exact local symmetric-square and exterior-square Euler factor decomposition:
$P_v(\alpha \otimes \alpha, X) = P_v(\mathrm{Sym}^2 \alpha, X) \cdot P_v(\wedge^2 \alpha, X)$. -/
theorem invRankinSelbergLocalFactor_self_eq_sym2_mul_wedge2 {n : ℕ} (α : Fin n → ℂ) (X : ℂ) :
    invRankinSelbergLocalFactor (Multiset.ofList (List.ofFn α))
        (Multiset.ofList (List.ofFn α)) X =
      invLocalEulerPoly (sym2SatakeMultiset α) X *
        invLocalEulerPoly (wedge2SatakeMultiset α) X := by
  rw [invRankinSelbergLocalFactor_def, rankinSelbergSatakeMultiset_self_eq_sym2_add_wedge2,
    invLocalEulerPoly_add]

/-- Any Satake parameter obeying the Luo–Rudnick–Sarnak estimate
$|\alpha| \le (\mathrm{N}\mathfrak{p})^{\frac{1}{2} - \frac{1}{n^2 + 1}}$ satisfies the strict
Jacquet–Shalika local bound $|\alpha| < (\mathrm{N}\mathfrak{p})^{1/2}$ at every prime ideal
$\mathfrak{p}$. -/
theorem norm_satake_lt_rpow_half_of_lrs_bound {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (p : HeightOneSpectrum (𝓞 F)) {α : ℂ}
    (hα : ‖α‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1))) :
    ‖α‖ < (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
  have hne0 : Ideal.absNorm p.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
  have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp p.isPrime.ne_top
  have h1 : 1 < (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast (show 1 < Ideal.absNorm p.asIdeal by omega)
  have hexp : 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1) < (1 / 2 : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
    linarith [one_div_pos.mpr hpos]
  exact lt_of_le_of_lt hα (Real.rpow_lt_rpow_of_exponent_lt h1 hexp)

end LocalSatakeAndEulerFactors

section PoleOrderCalculus

/-- Exact pole order $k \in \mathbb{Z}$ of $L : \mathbb{C} \to \mathbb{C}$ along the real ray
$\sigma \to 1^+$: $\lim_{\sigma \to 1^+} (\sigma - 1)^k L(\sigma) = c$ for some $c \ne 0$. -/
def HasRealPoleOrderAtOne (L : ℂ → ℂ) (k : ℤ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ k * L (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 c)

/-- Exact complex pole order $k \in \mathbb{Z}$ of $L : \mathbb{C} \to \mathbb{C}$ in the
punctured neighborhood $s \to 1$, $s \ne 1$. -/
def HasComplexPoleOrderAtOne (L : ℂ → ℂ) (k : ℤ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun s : ℂ ↦ (s - 1) ^ k * L s) (𝓝[≠] (1 : ℂ)) (𝓝 c)

/-- Definitional unfolding of `PaperLib.AutomorphicForm.HasRealPoleOrderAtOne`. -/
lemma hasRealPoleOrderAtOne_def (L : ℂ → ℂ) (k : ℤ) :
    HasRealPoleOrderAtOne L k =
      (∃ c : ℂ, c ≠ 0 ∧
        Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ k * L (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 c)) := by rfl

/-- Definitional unfolding of `PaperLib.AutomorphicForm.HasComplexPoleOrderAtOne`. -/
lemma hasComplexPoleOrderAtOne_def (L : ℂ → ℂ) (k : ℤ) :
    HasComplexPoleOrderAtOne L k =
      (∃ c : ℂ, c ≠ 0 ∧
        Tendsto (fun s : ℂ ↦ (s - 1) ^ k * L s) (𝓝[≠] (1 : ℂ)) (𝓝 c)) := by rfl

private lemma tendsto_ofReal_nhdsGT_nhdsNE :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact Complex.ofReal_injective.ne (ne_of_gt hσ)

private lemma tendsto_finset_prod_local {α β : Type*} {l : Filter α} (S : Finset β)
    (f : β → α → ℂ) (g : β → ℂ) (h : ∀ i ∈ S, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∏ i ∈ S, f i a) l (𝓝 (∏ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hasProd_finset_prod_local {α β : Type*} (S : Finset β)
    (f : β → α → ℂ) (g : β → ℂ) (h : ∀ i ∈ S, HasProd (f i) (g i)) :
    HasProd (fun a ↦ ∏ i ∈ S, f i a) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Complex pole order at $s = 1$ restricts to the same real-axis pole order along $\sigma \to 1^+$.
-/
theorem HasComplexPoleOrderAtOne.toReal {L : ℂ → ℂ} {k : ℤ}
    (h : HasComplexPoleOrderAtOne L k) : HasRealPoleOrderAtOne L k := by
  rcases h with ⟨c, hc, hlim⟩
  exact ⟨c, hc, hlim.comp tendsto_ofReal_nhdsGT_nhdsNE⟩

private lemma tendsto_ofReal_sub_one_zpow_pos {m : ℤ} (hm : 0 < m) :
    Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ m) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  have hn : n ≠ 0 := by omega
  have hsub : Tendsto (fun σ : ℝ ↦ (σ : ℂ) - 1) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun σ : ℝ ↦ (σ : ℂ) - 1) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℂ) - 1)) :=
      (Complex.continuous_ofReal.sub continuous_const).tendsto 1
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  simpa [zpow_natCast, zero_pow hn] using hsub.pow n

/-- Uniqueness of the real-axis pole order at $s = 1$. -/
theorem HasRealPoleOrderAtOne.unique {L : ℂ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : HasRealPoleOrderAtOne L k₁) (h₂ : HasRealPoleOrderAtOne L k₂) : k₁ = k₂ := by
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  rcases h₁ with ⟨c₁, _, hlim₁⟩
  rcases h₂ with ⟨c₂, hc₂, hlim₂⟩
  have hmul : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ (k₂ - k₁) * (((σ : ℂ) - 1) ^ k₁ * L σ))
      (𝓝[>] (1 : ℝ)) (𝓝 (0 * c₁)) :=
    (tendsto_ofReal_sub_one_zpow_pos (sub_pos.mpr hlt)).mul hlim₁
  rw [zero_mul] at hmul
  have hev : (fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ (k₂ - k₁) * (((σ : ℂ) - 1) ^ k₁ * L σ)) =ᶠ[𝓝[>] 1]
      (fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ k₂ * L σ) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hne0 : ((σ : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (ne_of_gt hσ))
    rw [← mul_assoc, ← zpow_add₀ hne0, sub_add_cancel]
  exact hc₂ (tendsto_nhds_unique hlim₂ (hmul.congr' hev))

/-- Uniqueness of the complex pole order at $s = 1$. -/
theorem HasComplexPoleOrderAtOne.unique {L : ℂ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : HasComplexPoleOrderAtOne L k₁) (h₂ : HasComplexPoleOrderAtOne L k₂) : k₁ = k₂ :=
  h₁.toReal.unique h₂.toReal

/-- Congruence for `PaperLib.AutomorphicForm.HasRealPoleOrderAtOne` under eventual equality along
$\sigma \to 1^+$. -/
theorem HasRealPoleOrderAtOne.congr {L₁ L₂ : ℂ → ℂ} {k : ℤ}
    (h : HasRealPoleOrderAtOne L₁ k)
    (heq : (fun σ : ℝ ↦ L₁ σ) =ᶠ[𝓝[>] (1 : ℝ)] (fun σ : ℝ ↦ L₂ σ)) :
    HasRealPoleOrderAtOne L₂ k := by
  rcases h with ⟨c, hc, hlim⟩
  exact ⟨c, hc, hlim.congr' (by filter_upwards [heq] with σ hσ; rw [hσ])⟩

/-- Equality of functions on the real ray $\sigma > 1$ implies equality of real-axis pole orders. -/
theorem HasRealPoleOrderAtOne.unique_of_eq_on_Ioi {L₁ L₂ : ℂ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : HasRealPoleOrderAtOne L₁ k₁) (h₂ : HasRealPoleOrderAtOne L₂ k₂)
    (heq : ∀ σ : ℝ, 1 < σ → L₁ σ = L₂ σ) : k₁ = k₂ :=
  (h₁.congr (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact heq σ hσ)).unique h₂

/-- Constant nonzero function $1$ has pole order $0$ at $s = 1$. -/
theorem hasRealPoleOrderAtOne_one : HasRealPoleOrderAtOne (fun _ ↦ (1 : ℂ)) 0 :=
  ⟨1, one_ne_zero, by simp⟩

/-- Any function continuous and nonzero at $s = 1$ has complex pole order $0$. -/
theorem hasComplexPoleOrderAtOne_zero_of_continuousAt {L : ℂ → ℂ}
    (hcont : ContinuousAt L 1) (hne : L 1 ≠ 0) : HasComplexPoleOrderAtOne L 0 :=
  ⟨L 1, hne, by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- Real-axis pole order $0$ from continuity and nonvanishing at $s = 1$. -/
theorem hasRealPoleOrderAtOne_zero_of_continuousAt {L : ℂ → ℂ}
    (hcont : ContinuousAt L 1) (hne : L 1 ≠ 0) : HasRealPoleOrderAtOne L 0 :=
  (hasComplexPoleOrderAtOne_zero_of_continuousAt hcont hne).toReal

/-- Multiplicativity of real-axis pole orders at $s = 1$. -/
theorem HasRealPoleOrderAtOne.mul {L₁ L₂ : ℂ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : HasRealPoleOrderAtOne L₁ k₁) (h₂ : HasRealPoleOrderAtOne L₂ k₂) :
    HasRealPoleOrderAtOne (fun s ↦ L₁ s * L₂ s) (k₁ + k₂) := by
  rcases h₁ with ⟨c₁, hc₁, hlim₁⟩
  rcases h₂ with ⟨c₂, hc₂, hlim₂⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, (hlim₁.mul hlim₂).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  have hne0 : ((σ : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (ne_of_gt hσ))
  rw [zpow_add₀ hne0]; ring

/-- Multiplicativity of complex pole orders at $s = 1$. -/
theorem HasComplexPoleOrderAtOne.mul {L₁ L₂ : ℂ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : HasComplexPoleOrderAtOne L₁ k₁) (h₂ : HasComplexPoleOrderAtOne L₂ k₂) :
    HasComplexPoleOrderAtOne (fun s ↦ L₁ s * L₂ s) (k₁ + k₂) := by
  rcases h₁ with ⟨c₁, hc₁, hlim₁⟩
  rcases h₂ with ⟨c₂, hc₂, hlim₂⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, (hlim₁.mul hlim₂).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
  have hne0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [zpow_add₀ hne0]; ring

/-- Natural-number power rule for real-axis pole orders: $\mathrm{ord}(L^m) = m \cdot k$. -/
theorem HasRealPoleOrderAtOne.pow {L : ℂ → ℂ} {k : ℤ}
    (h : HasRealPoleOrderAtOne L k) (m : ℕ) :
    HasRealPoleOrderAtOne (fun s ↦ (L s) ^ m) (m * k) := by
  induction m with
  | zero => simpa using hasRealPoleOrderAtOne_one
  | succ m ih =>
    rcases ih.mul h with ⟨c, hc, hlim⟩
    have hexp : ((m + 1 : ℕ) : ℤ) * k = (m : ℤ) * k + k := by push_cast; ring
    exact ⟨c, hc, by rw [hexp]; simpa [pow_succ] using hlim⟩

/-- Natural-number power rule for complex pole orders at $s = 1$. -/
theorem HasComplexPoleOrderAtOne.pow {L : ℂ → ℂ} {k : ℤ}
    (h : HasComplexPoleOrderAtOne L k) (m : ℕ) :
    HasComplexPoleOrderAtOne (fun s ↦ (L s) ^ m) (m * k) := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ m ih =>
    rcases ih.mul h with ⟨c, hc, hlim⟩
    have hexp : ((m + 1 : ℕ) : ℤ) * k = (m : ℤ) * k + k := by push_cast; ring
    exact ⟨c, hc, by rw [hexp]; simpa [pow_succ] using hlim⟩

/-- Finite-product rule for real-axis pole orders at $s = 1$. -/
theorem HasRealPoleOrderAtOne.prod {α : Type*} (S : Finset α) (L : α → ℂ → ℂ) (k : α → ℤ)
    (h : ∀ i ∈ S, HasRealPoleOrderAtOne (L i) (k i)) :
    HasRealPoleOrderAtOne (fun s ↦ ∏ i ∈ S, L i s) (∑ i ∈ S, k i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasRealPoleOrderAtOne_one
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha, Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite-product rule for complex pole orders at $s = 1$. -/
theorem HasComplexPoleOrderAtOne.prod {α : Type*} (S : Finset α) (L : α → ℂ → ℂ) (k : α → ℤ)
    (h : ∀ i ∈ S, HasComplexPoleOrderAtOne (L i) (k i)) :
    HasComplexPoleOrderAtOne (fun s ↦ ∏ i ∈ S, L i s) (∑ i ∈ S, k i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha, Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Inversion rule for real-axis pole orders: $\mathrm{ord}(L^{-1}) = -k$. -/
theorem HasRealPoleOrderAtOne.inv {L : ℂ → ℂ} {k : ℤ}
    (h : HasRealPoleOrderAtOne L k) :
    HasRealPoleOrderAtOne (fun s ↦ (L s)⁻¹) (-k) := by
  rcases h with ⟨c, hc, hlim⟩
  refine ⟨c⁻¹, inv_ne_zero hc, (hlim.inv₀ hc).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with σ _
  rw [mul_inv, zpow_neg]

/-- Partial Dedekind zeta function $\zeta_F^S(s) = \zeta_F(s) \cdot \prod_{\mathfrak{p} \in S}
(1 - \mathrm{N}\mathfrak{p}^{-s})$ away from a finite set $S$ of prime ideals of $F$. -/
noncomputable def partialDedekindZeta (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  NumberField.dedekindZeta F s * ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))

/-- Defining formula for `PaperLib.AutomorphicForm.partialDedekindZeta`. -/
lemma partialDedekindZeta_def (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    partialDedekindZeta F S s =
      NumberField.dedekindZeta F s * ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) := by rfl

/-- Empty exclusion recovers the full Dedekind zeta function. -/
@[simp, grind =]
lemma partialDedekindZeta_empty (F : Type*) [Field F] [NumberField F] (s : ℂ) :
    partialDedekindZeta F ∅ s = NumberField.dedekindZeta F s := by simp [partialDedekindZeta]

/-- The Dedekind zeta function $\zeta_F(s)$ has a simple pole (order $1$) along $\sigma \to 1^+$. -/
theorem hasRealPoleOrderAtOne_dedekindZeta (F : Type*) [Field F] [NumberField F] :
    HasRealPoleOrderAtOne (NumberField.dedekindZeta F) 1 := by
  refine ⟨(NumberField.dedekindZeta_residue F : ℂ),
    Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero F), ?_⟩
  simpa [zpow_one] using NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F

/-- Excluding any finite set $S$ of prime ideals preserves the simple pole of $\zeta_F^S(s)$ along
$\sigma \to 1^+$ with strictly positive residue. -/
theorem tendsto_sub_one_mul_partialDedekindZeta (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * partialDedekindZeta F S (σ : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue F : ℂ) *
        ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-1 : ℂ)))) := by
  have h1 := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F
  have h2 : Tendsto
      (fun σ : ℝ ↦ ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ))))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-1 : ℂ)))) := by
    refine tendsto_finset_prod_local (l := 𝓝[>] (1 : ℝ)) S
      (fun p (σ : ℝ) ↦ 1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-(σ : ℂ)))
      (fun p ↦ 1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-1 : ℂ)) fun p _ ↦ ?_
    have hpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
    have hre : (0 : ℝ) < ((Ideal.absNorm p.asIdeal : ℂ)).re := by simpa using hpos
    have hcont : ContinuousAt
        (fun s : ℂ ↦ 1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) (1 : ℂ) :=
      continuousAt_const.sub (continuousAt_const.cpow continuousAt_neg (Or.inl hre))
    exact hcont.tendsto.comp (tendsto_ofReal_nhdsGT_nhdsNE.mono_right nhdsWithin_le_nhds)
  simpa [partialDedekindZeta, mul_assoc] using h1.mul h2

/-- Every partial Dedekind zeta function $\zeta_F^S(s)$ has exact real-axis pole order $1$ at
$s = 1$. -/
theorem hasRealPoleOrderAtOne_partialDedekindZeta (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    HasRealPoleOrderAtOne (partialDedekindZeta F S) 1 := by
  refine ⟨_, TauCeti.dedekindZeta_residue_mul_prod_one_sub_absNorm_cpow_neg_one_ne_zero S, ?_⟩
  simpa [zpow_one] using tendsto_sub_one_mul_partialDedekindZeta F S

end PoleOrderCalculus

section IsobaricPartialL

variable {F : Type*} [Field F] {ι : Type*}

/-- Finite set of primes ramified for at least one cuspidal summand of $P$. -/
noncomputable def isobaricRamifiedPrimes
    (ramified : ι → Finset (HeightOneSpectrum (𝓞 F))) (P : IsobaricSum ι) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  let := Classical.decEq (HeightOneSpectrum (𝓞 F))
  P.support.biUnion ramified

/-- Defining formula for `PaperLib.AutomorphicForm.isobaricRamifiedPrimes`. -/
lemma isobaricRamifiedPrimes_def
    (ramified : ι → Finset (HeightOneSpectrum (𝓞 F))) (P : IsobaricSum ι) :
    isobaricRamifiedPrimes ramified P =
      let := Classical.decEq (HeightOneSpectrum (𝓞 F))
      P.support.biUnion ramified := by rfl

/-- Containment of ramified primes for each cuspidal summand in the support of $P$. -/
lemma ramified_subset_of_isobaricRamifiedPrimes_subset
    {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P : IsobaricSum ι}
    (hS : isobaricRamifiedPrimes ramified P ⊆ S) {a : ι} (ha : a ∈ P.support) :
    ramified a ⊆ S := by
  classical
  exact (Finset.subset_biUnion_of_mem ramified ha).trans hS

/-- Partial Rankin–Selberg $L$-function of two formal isobaric sums:
$L^S(s, P \times Q^\vee) = \prod_{a, b} L^S(s, \pi_a \times \pi_b^\vee)^{P(a)\, Q(b)}$. -/
def isobaricPartialL (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P Q : IsobaricSum ι) (s : ℂ) : ℂ :=
  ∏ a ∈ P.support, ∏ b ∈ Q.support, (partialL S a b s) ^ (P a * Q b)

/-- Defining product formula for `PaperLib.AutomorphicForm.isobaricPartialL`. -/
lemma isobaricPartialL_def (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P Q : IsobaricSum ι) (s : ℂ) :
    isobaricPartialL partialL S P Q s =
      ∏ a ∈ P.support, ∏ b ∈ Q.support, (partialL S a b s) ^ (P a * Q b) := by rfl

/-- Left-zero identity $L^S(s, 0 \times Q^\vee) = 1$. -/
@[simp, grind =]
lemma isobaricPartialL_zero_left (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (Q : IsobaricSum ι) (s : ℂ) :
    isobaricPartialL partialL S 0 Q s = 1 := by simp [isobaricPartialL]

/-- Right-zero identity $L^S(s, P \times 0^\vee) = 1$. -/
@[simp, grind =]
lemma isobaricPartialL_zero_right (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : IsobaricSum ι) (s : ℂ) :
    isobaricPartialL partialL S P 0 s = 1 := by simp [isobaricPartialL]

/-- Single-component evaluation $L^S(s, \pi_a \times \pi_b^\vee)$. -/
@[simp, grind =]
lemma isobaricPartialL_single (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a b : ι) (s : ℂ) :
    isobaricPartialL partialL S (Finsupp.single a 1) (Finsupp.single b 1) s = partialL S a b s := by
  simp [isobaricPartialL]

/-- Left multiplicativity of partial Rankin–Selberg $L$-functions under isobaric sum. -/
theorem isobaricPartialL_add_left (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P₁ P₂ Q : IsobaricSum ι) (s : ℂ) :
    isobaricPartialL partialL S (P₁ + P₂) Q s =
      isobaricPartialL partialL S P₁ Q s * isobaricPartialL partialL S P₂ Q s := by
  classical
  let U := P₁.support ∪ P₂.support
  have h1 : ∀ P : IsobaricSum ι, P.support ⊆ U →
      isobaricPartialL partialL S P Q s =
        ∏ a ∈ U, ∏ b ∈ Q.support, (partialL S a b s) ^ (P a * Q b) := by
    intro P hP
    rw [isobaricPartialL]
    exact Finset.prod_subset hP fun a _ ha ↦ by simp [Finsupp.notMem_support_iff.mp ha]
  rw [h1 (P₁ + P₂) Finsupp.support_add, h1 P₁ Finset.subset_union_left,
    h1 P₂ Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [Finsupp.add_apply, add_mul, pow_add]

/-- Right multiplicativity of partial Rankin–Selberg $L$-functions under isobaric sum. -/
theorem isobaricPartialL_add_right (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P Q₁ Q₂ : IsobaricSum ι) (s : ℂ) :
    isobaricPartialL partialL S P (Q₁ + Q₂) s =
      isobaricPartialL partialL S P Q₁ s * isobaricPartialL partialL S P Q₂ s := by
  classical
  let U := Q₁.support ∪ Q₂.support
  have h1 : ∀ Q : IsobaricSum ι, Q.support ⊆ U →
      isobaricPartialL partialL S P Q s =
        ∏ a ∈ P.support, ∏ b ∈ U, (partialL S a b s) ^ (P a * Q b) := by
    intro Q hQ
    rw [isobaricPartialL]
    exact Finset.prod_congr rfl fun a _ ↦
      Finset.prod_subset hQ fun b _ hb ↦ by simp [Finsupp.notMem_support_iff.mp hb]
  rw [h1 (Q₁ + Q₂) Finsupp.support_add, h1 Q₁ Finset.subset_union_left,
    h1 Q₂ Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [Finsupp.add_apply, mul_add, pow_add]

variable [NumberField F]

/-- Analytic Rankin–Selberg Euler-product, simple-diagonal-pole, and closed half-plane
$\mathrm{Re}(w) \ge 1$ nonvanishing properties for a family of unitary cuspidal Satake multisets
and partial Rankin–Selberg $L$-functions over a number field $F$. -/
def IsRankinSelbergIsobaricFamily
    (ramified : ι → Finset (HeightOneSpectrum (𝓞 F)))
    (satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ) : Prop :=
  (∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b : ι) {s : ℂ},
    ramified a ⊆ S → ramified b ⊆ S → 1 < s.re →
    HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦
      let := Classical.propDecidable
      if v ∈ S then (1 : ℂ) else
        (invRankinSelbergLocalFactor (satake a v) ((satake b v).map (starRingEnd ℂ))
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (partialL S a b s)) ∧
  (∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a : ι),
    ramified a ⊆ S →
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * partialL S a a s) (𝓝[≠] (1 : ℂ)) (𝓝 (c : ℂ))) ∧
  (∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b : ι) {w : ℂ},
    ramified a ⊆ S → ramified b ⊆ S → 1 ≤ w.re → (a ≠ b ∨ w ≠ 1) →
    ContinuousAt (partialL S a b) w ∧ partialL S a b w ≠ 0)

/-- Defining equivalence for `PaperLib.AutomorphicForm.IsRankinSelbergIsobaricFamily`. -/
lemma isRankinSelbergIsobaricFamily_iff
    (ramified : ι → Finset (HeightOneSpectrum (𝓞 F)))
    (satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ) :
    IsRankinSelbergIsobaricFamily ramified satake partialL ↔
      (∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b : ι) {s : ℂ},
        ramified a ⊆ S → ramified b ⊆ S → 1 < s.re →
        HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦
          let := Classical.propDecidable
          if v ∈ S then (1 : ℂ) else
            (invRankinSelbergLocalFactor (satake a v) ((satake b v).map (starRingEnd ℂ))
              ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (partialL S a b s)) ∧
      (∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a : ι),
        ramified a ⊆ S →
        ∃ c : ℝ, 0 < c ∧
          Tendsto (fun s : ℂ ↦ (s - 1) * partialL S a a s) (𝓝[≠] (1 : ℂ)) (𝓝 (c : ℂ))) ∧
      (∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b : ι) {w : ℂ},
        ramified a ⊆ S → ramified b ⊆ S → 1 ≤ w.re → (a ≠ b ∨ w ≠ 1) →
        ContinuousAt (partialL S a b) w ∧ partialL S a b w ≠ 0) := by rfl

section FamilyTheorems

variable {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
  {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
  {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}

/-- Exact Euler product representation of $L^S(s, P \times Q^\vee)$ on $\mathrm{Re}(s) > 1$ solely
in terms of the unramified Satake multisets $\alpha_v(P)$ and $\alpha_v(Q)$ for $v \notin S$. -/
theorem hasProd_isobaricPartialL
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P Q : IsobaricSum ι}
    (hS : isobaricRamifiedPrimes ramified P ⊆ S) (hS' : isobaricRamifiedPrimes ramified Q ⊆ S)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦
      let := Classical.propDecidable
      if v ∈ S then (1 : ℂ) else
        (invRankinSelbergLocalFactor (isobaricSatakeMultiset satake P v)
          ((isobaricSatakeMultiset satake Q v).map (starRingEnd ℂ))
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (isobaricPartialL partialL S P Q s) := by
  classical
  have hprod :
      HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦
        ∏ a ∈ P.support, ∏ b ∈ Q.support,
          (let := Classical.propDecidable
          if v ∈ S then (1 : ℂ) else
            (invRankinSelbergLocalFactor (satake a v) ((satake b v).map (starRingEnd ℂ))
              ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) ^ (P a * Q b))
        (isobaricPartialL partialL S P Q s) := by
    rw [isobaricPartialL]
    refine hasProd_finset_prod_local P.support _ _ fun a ha ↦
      hasProd_finset_prod_local Q.support _ _ fun b hb ↦ ?_
    exact (hF.1 S a b
      (ramified_subset_of_isobaricRamifiedPrimes_subset hS ha)
      (ramified_subset_of_isobaricRamifiedPrimes_subset hS' hb) hs).pow (P a * Q b)
  refine hprod.congr_fun fun v ↦ ?_
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    have hconj :
        (isobaricSatakeMultiset satake Q v).map (starRingEnd ℂ) =
          isobaricSatakeMultiset (fun b u ↦ (satake b u).map (starRingEnd ℂ)) Q v := by
      simp only [isobaricSatakeMultiset, Finsupp.sum]
      induction Q.support using Finset.induction_on with
      | empty => simp
      | insert b t hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, Multiset.map_add, Multiset.map_nsmul, ih]
    rw [hconj, invRankinSelbergLocalFactor_isobaric]
    simp only [inv_pow, Finset.prod_inv_distrib]

/-- Exact complex pole order of a single cuspidal Rankin–Selberg $L$-function at $s = 1$:
$1$ if $a = b$ and $0$ if $a \ne b$. -/
theorem hasComplexPoleOrderAtOne_partialL
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a b : ι}
    (ha : ramified a ⊆ S) (hb : ramified b ⊆ S) :
    HasComplexPoleOrderAtOne (partialL S a b)
      (let := Classical.propDecidable; if a = b then (1 : ℤ) else 0) := by
  classical
  by_cases hab : a = b
  · subst hab
    rcases hF.2.1 S a ha with ⟨c, hc, hlim⟩
    exact ⟨(c : ℂ), Complex.ofReal_ne_zero.mpr hc.ne', by simpa [zpow_one] using hlim⟩
  · have hcont := hF.2.2 S a b ha hb (by simp : (1 : ℝ) ≤ (1 : ℂ).re) (Or.inl hab)
    simpa [hab] using hasComplexPoleOrderAtOne_zero_of_continuousAt hcont.1 hcont.2

/-- Exact complex pole order of $L^S(s, P \times Q^\vee)$ at $s = 1$ equals the Gram inner
product $\langle P, Q \rangle = \sum_a P(a)\, Q(a)$. -/
theorem hasComplexPoleOrderAtOne_isobaricPartialL
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P Q : IsobaricSum ι}
    (hS : isobaricRamifiedPrimes ramified P ⊆ S) (hS' : isobaricRamifiedPrimes ramified Q ⊆ S) :
    HasComplexPoleOrderAtOne (isobaricPartialL partialL S P Q) (isobaricInner P Q : ℤ) := by
  classical
  have h := HasComplexPoleOrderAtOne.prod P.support
    (fun a s ↦ ∏ b ∈ Q.support, (partialL S a b s) ^ (P a * Q b))
    (fun a ↦ ∑ b ∈ Q.support, ((P a * Q b : ℕ) : ℤ) * (if a = b then (1 : ℤ) else 0))
    fun a ha ↦ HasComplexPoleOrderAtOne.prod Q.support
      (fun b s ↦ (partialL S a b s) ^ (P a * Q b))
      (fun b ↦ ((P a * Q b : ℕ) : ℤ) * (if a = b then (1 : ℤ) else 0))
      fun b hb ↦ (hasComplexPoleOrderAtOne_partialL hF
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS ha)
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS' hb)).pow (P a * Q b)
  have hexp :
      (∑ a ∈ P.support, ∑ b ∈ Q.support,
        ((P a * Q b : ℕ) : ℤ) * (if a = b then (1 : ℤ) else 0)) = (isobaricInner P Q : ℤ) := by
    rw [isobaricInner_def, Finsupp.sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha' : a ∈ Q.support
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba.symm]
      · intro h; exact absurd ha' h
    · have h0 : Q a = 0 := Finsupp.notMem_support_iff.mp ha'
      rw [Finset.sum_eq_zero]
      · simp [h0]
      · intro b hb; simp [show a ≠ b from fun h ↦ ha' (h ▸ hb)]
  rw [hexp] at h
  exact h

/-- Exact real-axis pole order of $L^S(s, P \times Q^\vee)$ along $\sigma \to 1^+$ equals
$\langle P, Q \rangle = \sum_a P(a)\, Q(a)$. -/
theorem hasRealPoleOrderAtOne_isobaricPartialL
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P Q : IsobaricSum ι}
    (hS : isobaricRamifiedPrimes ramified P ⊆ S) (hS' : isobaricRamifiedPrimes ramified Q ⊆ S) :
    HasRealPoleOrderAtOne (isobaricPartialL partialL S P Q) (isobaricInner P Q : ℤ) :=
  (hasComplexPoleOrderAtOne_isobaricPartialL hF hS hS').toReal

/-- Conjugate symmetry $L^S(\sigma, \pi_b \times \pi_a^\vee) =
\overline{L^S(\sigma, \pi_a \times \pi_b^\vee)}$ on the real ray $\sigma > 1$. -/
theorem partialL_swap_real
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a b : ι}
    (ha : ramified a ⊆ S) (hb : ramified b ⊆ S) {σ : ℝ} (hσ : 1 < σ) :
    partialL S b a (σ : ℂ) = starRingEnd ℂ (partialL S a b (σ : ℂ)) := by
  have hσc : (1 : ℝ) < (σ : ℂ).re := by simp [hσ]
  have hpa := hF.1 S a b ha hb hσc
  have hpb := hF.1 S b a hb ha hσc
  have hpa_conj := hpa.map (starRingEnd ℂ).toMonoidHom Complex.continuous_conj
  refine hpb.unique (hpa_conj.congr_fun fun v ↦ ?_)
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [Function.comp_apply, hv, ↓reduceIte]
    change _ = (starRingEnd ℂ) _
    rw [map_inv₀]; congr 1
    have hreal : starRingEnd ℂ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ))) =
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.conj_ofReal]
    have hstarPoly : ∀ (A B : Multiset ℂ) (X : ℂ),
        starRingEnd ℂ (invRankinSelbergLocalFactor A B X) =
          invRankinSelbergLocalFactor (A.map (starRingEnd ℂ)) (B.map (starRingEnd ℂ))
            (starRingEnd ℂ X) := by
      intro A B X
      simp only [invRankinSelbergLocalFactor, invLocalEulerPoly, rankinSelbergSatakeMultiset]
      rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
      have hmp : (A.map (starRingEnd ℂ) ×ˢ B.map (starRingEnd ℂ)).map (fun p ↦ p.1 * p.2) =
          ((A ×ˢ B).map fun p ↦ p.1 * p.2).map (starRingEnd ℂ) := by
        rw [multiset_product_map_eq, Multiset.map_map, Multiset.map_map]
        exact Multiset.map_congr rfl fun p _ ↦ by simp
      rw [hmp, Multiset.map_map, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun z _ ↦ by simp
    rw [hstarPoly, hreal, Multiset.map_map]
    have hcomp : (starRingEnd ℂ ∘ starRingEnd ℂ) = id := by ext z; simp
    rw [hcomp, Multiset.map_id, invRankinSelbergLocalFactor_def,
      rankinSelbergSatakeMultiset_comm, ← invRankinSelbergLocalFactor_def]

/-- Positive-residue real-axis pole behavior for diagonal self-pairings
$L^S(s, P \times P^\vee)$ along $\sigma \to 1^+$. -/
theorem exists_pos_residue_isobaricPartialL_self
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P : IsobaricSum ι}
    (hS : isobaricRamifiedPrimes ramified P ⊆ S) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ (isobaricInner P P : ℤ) *
        isobaricPartialL partialL S P P (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (c : ℂ)) := by
  classical
  have h1 : ∀ (a : ι), a ∈ P.support →
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) ^ ((P a * P a : ℕ) : ℤ) *
          (partialL S a a (σ : ℂ)) ^ (P a * P a)) (𝓝[>] (1 : ℝ)) (𝓝 (c : ℂ)) := by
    intro a ha
    rcases hF.2.1 S a (ramified_subset_of_isobaricRamifiedPrimes_subset hS ha) with ⟨c, hc, hlim⟩
    refine ⟨c ^ (P a * P a), pow_pos hc _, ?_⟩
    rw [Complex.ofReal_pow]
    refine ((hlim.comp tendsto_ofReal_nhdsGT_nhdsNE).pow (P a * P a)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ _
    simp only [Function.comp_apply, mul_pow, zpow_natCast]
  have hprod_eq : ∀ σ : ℝ, 1 < σ →
      ((σ : ℂ) - 1) ^ (isobaricInner P P : ℤ) * isobaricPartialL partialL S P P (σ : ℂ) =
        (∏ a ∈ P.support, ((σ : ℂ) - 1) ^ ((P a * P a : ℕ) : ℤ) *
          (partialL S a a (σ : ℂ)) ^ (P a * P a)) *
        ∏ p ∈ (P.support ×ˢ P.support).filter (fun p ↦ p.1 ≠ p.2),
          (partialL S p.1 p.2 (σ : ℂ)) ^ (P p.1 * P p.2) := by
    intro σ hσ
    have hne : ((σ : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (ne_of_gt hσ))
    rw [isobaricPartialL, ← Finset.prod_product']
    have hpart : (P.support ×ˢ P.support) =
        (P.support ×ˢ P.support).filter (fun p ↦ p.1 = p.2) ∪
        (P.support ×ˢ P.support).filter (fun p ↦ p.1 ≠ p.2) := by
      ext p; by_cases h : p.1 = p.2 <;> simp [h]
    have hdisj : Disjoint ((P.support ×ˢ P.support).filter (fun p ↦ p.1 = p.2))
        ((P.support ×ˢ P.support).filter (fun p ↦ p.1 ≠ p.2)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    conv_lhs => rw [hpart, Finset.prod_union hdisj, ← mul_assoc]
    congr 1
    have hdiag : (P.support ×ˢ P.support).filter (fun p ↦ p.1 = p.2) =
        P.support.image (fun a ↦ (a, a)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      exact ⟨fun ⟨⟨ha, _⟩, h⟩ ↦ ⟨a, ha, by cases h; rfl⟩,
        fun ⟨c, hc, hce⟩ ↦ by cases hce; exact ⟨⟨hc, hc⟩, rfl⟩⟩
    rw [hdiag, Finset.prod_image (fun a _ b _ h ↦ (Prod.mk.inj h).1), Finset.prod_mul_distrib]
    have hzpow : ∏ a ∈ P.support, ((σ : ℂ) - 1) ^ ((P a * P a : ℕ) : ℤ) =
        ((σ : ℂ) - 1) ^ (∑ a ∈ P.support, ((P a * P a : ℕ) : ℤ)) := by
      clear hdiag hdisj hpart
      induction P.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hne]
    rw [hzpow]; congr 2
    rw [isobaricInner_self_eq_sum_sq, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [sq]
  have hdiag_lim : ∃ c₁ : ℝ, 0 < c₁ ∧
      Tendsto (fun σ : ℝ ↦ ∏ a ∈ P.support, ((σ : ℂ) - 1) ^ ((P a * P a : ℕ) : ℤ) *
        (partialL S a a (σ : ℂ)) ^ (P a * P a)) (𝓝[>] (1 : ℝ)) (𝓝 (c₁ : ℂ)) := by
    choose cf hcf hlimf using h1
    refine ⟨∏ a ∈ P.support.attach, cf a.1 a.2, Finset.prod_pos fun a _ ↦ hcf a.1 a.2, ?_⟩
    rw [Complex.ofReal_prod]
    have ht := tendsto_finset_prod_local (l := 𝓝[>] (1 : ℝ)) P.support.attach
      (fun a (σ : ℝ) ↦ ((σ : ℂ) - 1) ^ ((P a.1 * P a.1 : ℕ) : ℤ) *
        (partialL S a.1 a.1 (σ : ℂ)) ^ (P a.1 * P a.1))
      (fun a ↦ (cf a.1 a.2 : ℂ)) (fun a _ ↦ hlimf a.1 a.2)
    exact ht.congr fun σ ↦ Finset.prod_attach P.support fun a ↦
      ((σ : ℂ) - 1) ^ ((P a * P a : ℕ) : ℤ) * (partialL S a a (σ : ℂ)) ^ (P a * P a)
  have hoff_lim : ∃ c₂ : ℝ, 0 < c₂ ∧
      Tendsto (fun σ : ℝ ↦ ∏ p ∈ (P.support ×ˢ P.support).filter (fun p ↦ p.1 ≠ p.2),
        (partialL S p.1 p.2 (σ : ℂ)) ^ (P p.1 * P p.2)) (𝓝[>] (1 : ℝ)) (𝓝 (c₂ : ℂ)) := by
    let Off := (P.support ×ˢ P.support).filter (fun p ↦ p.1 ≠ p.2)
    have hlimP := tendsto_finset_prod_local (l := 𝓝[>] (1 : ℝ)) Off
      (fun p (σ : ℝ) ↦ (partialL S p.1 p.2 (σ : ℂ)) ^ (P p.1 * P p.2))
      (fun p ↦ (partialL S p.1 p.2 1) ^ (P p.1 * P p.2)) fun p hp ↦ by
        simp only [Off, Finset.mem_filter, Finset.mem_product] at hp
        have hcont := (hF.2.2 S p.1 p.2
          (ramified_subset_of_isobaricRamifiedPrimes_subset hS hp.1.1)
          (ramified_subset_of_isobaricRamifiedPrimes_subset hS hp.1.2)
          (by simp : (1 : ℝ) ≤ (1 : ℂ).re) (Or.inl hp.2)).1
        exact (hcont.tendsto.comp
          (tendsto_ofReal_nhdsGT_nhdsNE.mono_right nhdsWithin_le_nhds)).pow _
    have hconj1 : ∀ p ∈ Off, partialL S p.2 p.1 1 = starRingEnd ℂ (partialL S p.1 p.2 1) := by
      intro p hp
      simp only [Off, Finset.mem_filter, Finset.mem_product] at hp
      have hL1 := (hF.2.2 S p.1 p.2
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS hp.1.1)
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS hp.1.2)
        (by simp : (1 : ℝ) ≤ (1 : ℂ).re) (Or.inl hp.2)).1.tendsto.comp
        (tendsto_ofReal_nhdsGT_nhdsNE.mono_right nhdsWithin_le_nhds)
      have hL2 := (hF.2.2 S p.2 p.1
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS hp.1.2)
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS hp.1.1)
        (by simp : (1 : ℝ) ≤ (1 : ℂ).re) (Or.inl (Ne.symm hp.2))).1.tendsto.comp
        (tendsto_ofReal_nhdsGT_nhdsNE.mono_right nhdsWithin_le_nhds)
      refine tendsto_nhds_unique hL2
        ((Complex.continuous_conj.continuousAt.tendsto.comp hL1).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      exact (partialL_swap_real hF
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS hp.1.1)
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS hp.1.2) hσ).symm
    let Off_lt := Off.filter fun p ↦ WellOrderingRel p.1 p.2
    let Off_gt := Off.filter fun p ↦ WellOrderingRel p.2 p.1
    have hOff_union : Off = Off_lt ∪ Off_gt := by
      ext p
      simp only [Off_lt, Off_gt, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hp ↦ (trichotomous_of WellOrderingRel p.1 p.2).elim
          (fun h ↦ Or.inl ⟨hp, h⟩)
          (fun h ↦ h.elim (fun heq ↦ absurd heq (Finset.mem_filter.mp hp).2)
            (fun h ↦ Or.inr ⟨hp, h⟩)),
        fun h ↦ h.elim And.left And.left⟩
    have hOff_disj : Disjoint Off_lt Off_gt := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact asymm_of WellOrderingRel (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hP_eq :
        ∏ p ∈ Off, (partialL S p.1 p.2 1) ^ (P p.1 * P p.2) =
          ((∏ p ∈ Off_lt, ‖partialL S p.1 p.2 1‖ ^ (2 * (P p.1 * P p.2)) : ℝ) : ℂ) := by
      rw [hOff_union, Finset.prod_union hOff_disj]
      have hgt : ∏ p ∈ Off_gt, (partialL S p.1 p.2 1) ^ (P p.1 * P p.2) =
          ∏ p ∈ Off_lt, (starRingEnd ℂ (partialL S p.1 p.2 1)) ^ (P p.1 * P p.2) := by
        refine Finset.prod_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Off_lt, Off_gt, Off, Finset.mem_filter, Finset.mem_product,
            Prod.fst_swap, Prod.snd_swap] at hp ⊢
          exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, Ne.symm hp.1.2⟩, hp.2⟩
        · intro _ _ _ _ h; exact Prod.swap_injective h
        · intro q hq
          refine ⟨q.swap, ?_, Prod.swap_swap q⟩
          simp only [Off_lt, Off_gt, Off, Finset.mem_filter, Finset.mem_product,
            Prod.fst_swap, Prod.snd_swap] at hq ⊢
          exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, Ne.symm hq.1.2⟩, hq.2⟩
        · intro p hp
          have hpOff : p ∈ Off := (Finset.mem_filter.mp hp).1
          have hswapOff : p.swap ∈ Off := by
            simp only [Off, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
              at hpOff ⊢
            exact ⟨⟨hpOff.1.2, hpOff.1.1⟩, Ne.symm hpOff.2⟩
          have hc := hconj1 p.swap hswapOff
          simp only [Prod.fst_swap, Prod.snd_swap] at hc
          simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (P p.1), hc]
      rw [hgt, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← mul_pow, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul]
    have hc2_pos : 0 < ∏ p ∈ Off_lt, ‖partialL S p.1 p.2 1‖ ^ (2 * (P p.1 * P p.2)) := by
      refine Finset.prod_pos fun p hp ↦ pow_pos ?_ _
      have hpOff : p ∈ Off := (Finset.mem_filter.mp hp).1
      simp only [Off, Finset.mem_filter, Finset.mem_product] at hpOff
      exact norm_pos_iff.mpr (hF.2.2 S p.1 p.2
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS hpOff.1.1)
        (ramified_subset_of_isobaricRamifiedPrimes_subset hS hpOff.1.2)
        (by simp : (1 : ℝ) ≤ (1 : ℂ).re) (Or.inl hpOff.2)).2
    exact ⟨_, hc2_pos, hP_eq ▸ hlimP⟩
  rcases hdiag_lim with ⟨c₁, hc₁, hlim₁⟩
  rcases hoff_lim with ⟨c₂, hc₂, hlim₂⟩
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
  have hmul := hlim₁.mul hlim₂
  rw [← Complex.ofReal_mul] at hmul
  exact hmul.congr' (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact (hprod_eq σ hσ).symm)

/-- If two formal isobaric sums have identical unramified Satake multisets outside a finite set
$S$ containing their ramified places, then their partial Rankin–Selberg $L$-functions against any
test isobaric sum $R$ coincide identically on $\mathrm{Re}(s) > 1$. -/
theorem isobaricPartialL_eq_of_satake_eq_outside_finset
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P Q R : IsobaricSum ι}
    (hS : isobaricRamifiedPrimes ramified P ⊆ S) (hS' : isobaricRamifiedPrimes ramified Q ⊆ S)
    (hSR : isobaricRamifiedPrimes ramified R ⊆ S)
    (hsat : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      isobaricSatakeMultiset satake P v = isobaricSatakeMultiset satake Q v)
    {s : ℂ} (hs : 1 < s.re) :
    isobaricPartialL partialL S P R s = isobaricPartialL partialL S Q R s := by
  have h1 := hasProd_isobaricPartialL hF hS hSR hs
  have h2 := hasProd_isobaricPartialL hF hS' hSR hs
  refine h1.unique (h2.congr_fun fun v ↦ ?_)
  by_cases hv : v ∈ S
  · simp [hv]
  · simp [hv, hsat v hv]

/-- **Jacquet–Shalika Unitary Isobaric Classification (finite excluded set)**: if two unitary
isobaric sums $P, Q$ have identical unramified Satake multisets outside a finite set $S$, then
$P = Q$ globally. -/
theorem isobaricSum_eq_of_satake_eq_outside_finset
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P Q : IsobaricSum ι}
    (hsat : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      isobaricSatakeMultiset satake P v = isobaricSatakeMultiset satake Q v) :
    P = Q := by
  classical
  refine isobaricSum_eq_of_isobaricInner_single_eq fun a ↦ ?_
  let S' : Finset (HeightOneSpectrum (𝓞 F)) :=
    S ∪ isobaricRamifiedPrimes ramified P ∪ isobaricRamifiedPrimes ramified Q ∪ ramified a
  have hS_sub : S ⊆ S' := fun v hv ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hP : isobaricRamifiedPrimes ramified P ⊆ S' := fun v hv ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
  have hQ : isobaricRamifiedPrimes ramified Q ⊆ S' := fun v hv ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  have ha : isobaricRamifiedPrimes ramified (Finsupp.single a 1) ⊆ S' := by
    intro v hv
    rw [isobaricRamifiedPrimes, Finset.mem_biUnion] at hv
    rcases hv with ⟨b, hb, hvb⟩
    have hba : b = a := by simpa using hb
    subst hba
    exact Finset.mem_union_right _ hvb
  have hsat' : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S' →
      isobaricSatakeMultiset satake P v = isobaricSatakeMultiset satake Q v :=
    fun v hv ↦ hsat v fun hmem ↦ hv (hS_sub hmem)
  have h1 := hasRealPoleOrderAtOne_isobaricPartialL hF hP ha
  have h2 := hasRealPoleOrderAtOne_isobaricPartialL hF hQ ha
  have heq_int := h1.unique_of_eq_on_Ioi h2 fun σ hσ ↦
    isobaricPartialL_eq_of_satake_eq_outside_finset hF hP hQ ha hsat' (by simp [hσ])
  exact_mod_cast heq_int

/-- **Weak Strong Multiplicity One (finite excluded set)**: two unitary cuspidal representations
with matching unramified Satake multisets outside any finite set $S$ are globally identical. -/
theorem cusp_eq_of_satake_eq_outside_finset
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a b : ι}
    (hsat : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → satake a v = satake b v) :
    a = b := by
  classical
  have hsum : Finsupp.single a 1 = Finsupp.single b 1 :=
    isobaricSum_eq_of_satake_eq_outside_finset hF (S := S) fun v hv ↦ by simpa using hsat v hv
  by_contra hab
  have h0 : (Finsupp.single a 1 : IsobaricSum ι) a =
      (Finsupp.single b 1 : IsobaricSum ι) a := congrArg (· a) hsum
  simp [Finsupp.single_eq_of_ne hab] at h0

/-- No non-cuspidal isobaric sum (with total multiplicity at least $2$) can match the unramified
Satake multisets of a single cuspidal representation outside any finite set $S$. -/
theorem not_satake_eq_single_of_two_le_sum
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P : IsobaricSum ι}
    (hP : 2 ≤ P.sum fun _ m ↦ m) (a : ι) :
    ¬ (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      isobaricSatakeMultiset satake P v = satake a v) := by
  intro hsat
  have hsum : P = Finsupp.single a 1 :=
    isobaricSum_eq_of_satake_eq_outside_finset hF fun v hv ↦ by simpa using hsat v hv
  have hlt := one_lt_isobaricInner_self_of_two_le_sum hP
  rw [hsum] at hlt; simp at hlt

end FamilyTheorems

end IsobaricPartialL

end PaperLib.AutomorphicForm
