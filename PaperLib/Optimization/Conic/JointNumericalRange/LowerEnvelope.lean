module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.BurerMonteiro.FactorizedSDP
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.Matrix.Block

/-!
# Joint Quadratic Numerical Ranges, Lower Envelopes, and Extreme Eigenvalues

Foundational theory of joint quadratic numerical ranges, augmented quadratic ranges, extended-real
lower envelopes, density-matrix spectral representations, and extreme-eigenvalue characterizations,
proved entirely under standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.quadRange`: joint quadratic numerical range
  $\{(x^\top A_i x)_{i \in \iota} : x \in \mathbb{R}^n\}$.
- `PaperLib.Optimization.augQuadRange`: augmented joint quadratic numerical range
  $\{((x^\top A_i x)_{i \in \iota}, x^\top B x) : x \in \mathbb{R}^n\}$.
- `PaperLib.Optimization.lowerEnvelope`: extended-real quadratic lower envelope
  $v(a) = \inf \{x^\top B x : (x^\top A_i x)_{i \in \iota} = a\}$.
- `PaperLib.Optimization.IsConvexEReal`: epigraph convexity of an extended-real function.
- `PaperLib.Optimization.densityMatrices`: real spectrahedron
  $\{X \succeq 0 : \mathrm{tr}(X) = 1\}$.
- `PaperLib.Optimization.maxEigenvalue`, `PaperLib.Optimization.minEigenvalue`: extreme
  eigenvalues of a real $n \times n$ matrix via its symmetric part $\frac{1}{2}(P + P^\top)$.

## Main results

- `PaperLib.Optimization.isConvexEReal_iff_of_bot_lt`,
  `PaperLib.Optimization.IsConvexEReal.map_sum_le`: domain/Jensen characterization and finite
  convex-combination inequality for `IsConvexEReal`.
- `PaperLib.Optimization.dom_lowerEnvelope_eq_quadRange`,
  `PaperLib.Optimization.lowerEnvelope_hierarchy`: effective domain identity and the hierarchy
  `Convex ℝ (augQuadRange A B) → IsConvexEReal (lowerEnvelope A B) → Convex ℝ (quadRange A)`.
- `PaperLib.Optimization.convex_lowerEnvelope_of_card_le_two`: convexity of `lowerEnvelope A B`
  when $|\iota| \le 2$ and $B \succeq 0$, via perturbed SDP relaxations and Barvinok–Pataki rank
  bounds.
- `PaperLib.Optimization.exists_orthogonal_diagonal_of_pairwise_commute`,
  `PaperLib.Optimization.convex_augQuadRange_of_commute`,
  `PaperLib.Optimization.convex_lowerEnvelope_of_commute`: simultaneous orthogonal diagonalization
  and convexity for pairwise commuting symmetric families.
- `PaperLib.Optimization.isConvexEReal_lowerEnvelope_blockDiagonal'`,
  `PaperLib.Optimization.isConvexEReal_lowerEnvelope_directSum`,
  `PaperLib.Optimization.isConvexEReal_lowerEnvelope_smul`,
  `PaperLib.Optimization.isConvexEReal_lowerEnvelope_comp_linear`: permanence of lower-envelope
  convexity under block direct sums, nonnegative scaling, and linear post-composition.
- `PaperLib.Optimization.isCompact_densityMatrices`, `PaperLib.Optimization.convex_densityMatrices`,
  `PaperLib.Optimization.exists_spectral_convex_comb_of_mem_densityMatrices`: compactness,
  convexity, and spectral rank-one decomposition of `densityMatrices`.
- `PaperLib.Optimization.dotProduct_mulVec_le_maxEigenvalue`,
  `PaperLib.Optimization.exists_unit_dotProduct_mulVec_eq_maxEigenvalue`,
  `PaperLib.Optimization.dotProduct_mulVec_eq_maxEigenvalue_iff_mulVec_eq`,
  `PaperLib.Optimization.minEigenvalue_le_dotProduct_mulVec`,
  `PaperLib.Optimization.exists_unit_dotProduct_mulVec_eq_minEigenvalue`,
  `PaperLib.Optimization.le_smul_one_iff_maxEigenvalue_le`,
  `PaperLib.Optimization.le_iff_maxEigenvalue_sub_nonpos`,
  `PaperLib.Optimization.iSup_densityMatrices_trace_mul_eq_maxEigenvalue`,
  `PaperLib.Optimization.sSup_densityMatrices_trace_mul_eq_maxEigenvalue`,
  `PaperLib.Optimization.abs_maxEigenvalue_sub_le`,
  `PaperLib.Optimization.continuous_maxEigenvalue`,
  `PaperLib.Optimization.continuousOn_maxEigenvalue_isSymm`: Rayleigh-quotient, eigenvector,
  Loewner-order, density-matrix trace, Frobenius 1-Lipschitz, and continuity properties of
  `maxEigenvalue` and `minEigenvalue`.

## References

- I. Pólik and T. Terlaky, *A Survey of the S-Lemma*, SIAM Review 49 (2007), 371–418,
  DOI `10.1137/s003614450444614x`.
- H. Wolkowicz, R. Saigal, and L. Vandenberghe (eds.), *Handbook of Semidefinite Programming*,
  Springer, 2000, DOI `10.1007/978-1-4615-4381-7`.
- A. Ben-Tal and A. Nemirovski, *Lectures on Modern Convex Optimization*, SIAM, 2001,
  DOI `10.1137/1.9780898718829`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
-/

public section

open Matrix Set _root_.Optimization
open scoped MatrixOrder

namespace PaperLib.Optimization

/-! ### 1. Joint numerical ranges and lower envelope -/

section JointNumericalRange

/-- Joint quadratic numerical range
$\{ (x^\top A_i x)_{i \in \iota} : x \in \mathbb{R}^n \}$. -/
def quadRange {ι n : Type*} [Fintype n] (A : ι → Matrix n n ℝ) : Set (ι → ℝ) :=
  Set.range fun x : n → ℝ ↦ fun i ↦ x ⬝ᵥ (A i *ᵥ x)

theorem quadRange_def {ι n : Type*} [Fintype n] (A : ι → Matrix n n ℝ) :
    quadRange A = Set.range fun x : n → ℝ ↦ fun i ↦ x ⬝ᵥ (A i *ᵥ x) := by rfl

@[grind =] theorem mem_quadRange_iff {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} {a : ι → ℝ} :
    a ∈ quadRange A ↔ ∃ x : n → ℝ, (fun i ↦ x ⬝ᵥ (A i *ᵥ x)) = a := Iff.rfl

theorem zero_mem_quadRange {ι n : Type*} [Fintype n] (A : ι → Matrix n n ℝ) :
    0 ∈ quadRange A := ⟨0, by simp; rfl⟩

/-- Augmented joint quadratic numerical range
$\{ ((x^\top A_i x)_{i \in \iota}, x^\top B x) : x \in \mathbb{R}^n \}$. -/
def augQuadRange {ι n : Type*} [Fintype n] (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) :
    Set ((ι → ℝ) × ℝ) :=
  Set.range fun x : n → ℝ ↦ (fun i ↦ x ⬝ᵥ (A i *ᵥ x), x ⬝ᵥ (B *ᵥ x))

theorem augQuadRange_def {ι n : Type*} [Fintype n] (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) :
    augQuadRange A B = Set.range fun x : n → ℝ ↦ (fun i ↦ x ⬝ᵥ (A i *ᵥ x), x ⬝ᵥ (B *ᵥ x)) := by
  rfl

@[grind =] theorem mem_augQuadRange_iff {ι n : Type*} [Fintype n] {A : ι → Matrix n n ℝ}
    {B : Matrix n n ℝ} {p : (ι → ℝ) × ℝ} :
    p ∈ augQuadRange A B ↔
      ∃ x : n → ℝ, (fun i ↦ x ⬝ᵥ (A i *ᵥ x)) = p.1 ∧ x ⬝ᵥ (B *ᵥ x) = p.2 := by
  simp [augQuadRange, Prod.ext_iff]

theorem zero_mem_augQuadRange {ι n : Type*} [Fintype n] (A : ι → Matrix n n ℝ)
    (B : Matrix n n ℝ) : (0, 0) ∈ augQuadRange A B := ⟨0, by simp; rfl⟩

/-- Extended-real quadratic lower envelope
$v(a) = \inf \{ x^\top B x : (x^\top A_i x)_{i \in \iota} = a \}$. -/
noncomputable def lowerEnvelope {ι n : Type*} [Fintype n]
    (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) (a : ι → ℝ) : EReal :=
  sInf ((fun x : n → ℝ ↦ ((x ⬝ᵥ (B *ᵥ x) : ℝ) : EReal)) ''
    {x : n → ℝ | (fun i ↦ x ⬝ᵥ (A i *ᵥ x)) = a})

theorem lowerEnvelope_def {ι n : Type*} [Fintype n]
    (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) (a : ι → ℝ) :
    lowerEnvelope A B a = sInf ((fun x : n → ℝ ↦ ((x ⬝ᵥ (B *ᵥ x) : ℝ) : EReal)) ''
      {x : n → ℝ | (fun i ↦ x ⬝ᵥ (A i *ᵥ x)) = a}) := by rfl

/-- Upper bound on `lowerEnvelope A B a` from any feasible vector `x`. -/
theorem lowerEnvelope_le_of_eq {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ} {a : ι → ℝ} {x : n → ℝ}
    (hx : (fun i ↦ x ⬝ᵥ (A i *ᵥ x)) = a) :
    lowerEnvelope A B a ≤ ((x ⬝ᵥ (B *ᵥ x) : ℝ) : EReal) := sInf_le ⟨x, hx, rfl⟩

/-- Lower bound characterization for `lowerEnvelope A B a`. -/
theorem le_lowerEnvelope_iff {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ} {a : ι → ℝ} {r : EReal} :
    r ≤ lowerEnvelope A B a ↔
      ∀ x : n → ℝ, (fun i ↦ x ⬝ᵥ (A i *ᵥ x)) = a → r ≤ ((x ⬝ᵥ (B *ᵥ x) : ℝ) : EReal) := by
  simp [lowerEnvelope_def]

@[simp] theorem lowerEnvelope_eq_top_iff {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ} {a : ι → ℝ} :
    lowerEnvelope A B a = ⊤ ↔ a ∉ quadRange A := by
  rw [lowerEnvelope_def, sInf_eq_top, mem_quadRange_iff]; simp [EReal.coe_ne_top]

@[simp] theorem lowerEnvelope_lt_top_iff {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ} {a : ι → ℝ} :
    lowerEnvelope A B a < ⊤ ↔ a ∈ quadRange A := by
  rw [lt_top_iff_ne_top, ne_eq, lowerEnvelope_eq_top_iff, not_not]

/-- Epigraph convexity of an extended-real function $f : E \to [-\infty, \infty]$. -/
def IsConvexEReal {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

theorem IsConvexEReal_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → EReal) :
    IsConvexEReal f = Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by rfl

@[grind =] theorem isConvexEReal_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → EReal) :
    IsConvexEReal f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := Iff.rfl

private lemma ereal_le_coe_of_forall_add_pos {z : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → z ≤ ((c + ε : ℝ) : EReal)) : z ≤ (c : EReal) := by
  rcases eq_or_ne z ⊥ with rfl | hbot
  · exact bot_le
  · have htop : z ≠ ⊤ := ((h 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)).ne
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle := h ε hε; rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle

/-- When `f` never takes the value `⊥`, epigraph convexity is equivalent to convexity of its
effective domain `{a | f a < ⊤}` together with Jensen's inequality on `{a | f a < ⊤}`. -/
theorem isConvexEReal_iff_of_bot_lt {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hf : ∀ a, ⊥ < f a) :
    IsConvexEReal f ↔
      Convex ℝ {a | f a < ⊤} ∧
        ∀ ⦃a₁ a₂ : E⦄, f a₁ < ⊤ → f a₂ < ⊤ →
          ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → 0 ≤ t₂ → t₁ + t₂ = 1 →
            f (t₁ • a₁ + t₂ • a₂) ≤ (t₁ : EReal) * f a₁ + (t₂ : EReal) * f a₂ := by
  have hcoe : ∀ a, f a < ⊤ → ((f a).toReal : EReal) = f a :=
    fun a ha ↦ EReal.coe_toReal ha.ne_top (hf a).ne'
  refine ⟨fun hconv ↦ ?_, fun ⟨_, hjensen⟩ ↦ ?_⟩
  · have hj : ∀ ⦃a₁ a₂ : E⦄, f a₁ < ⊤ → f a₂ < ⊤ →
        ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → 0 ≤ t₂ → t₁ + t₂ = 1 →
          f (t₁ • a₁ + t₂ • a₂) ≤ (t₁ : EReal) * f a₁ + (t₂ : EReal) * f a₂ := by
      intro a₁ a₂ ha₁ ha₂ t₁ t₂ ht₁ ht₂ ht
      have hep := hconv
        (show (a₁, (f a₁).toReal) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} from (hcoe a₁ ha₁).symm.le)
        (show (a₂, (f a₂).toReal) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} from (hcoe a₂ ha₂).symm.le)
        ht₁ ht₂ ht
      change f (t₁ • a₁ + t₂ • a₂) ≤ ((t₁ * (f a₁).toReal + t₂ * (f a₂).toReal : ℝ) : EReal)
        at hep
      rwa [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, hcoe a₁ ha₁, hcoe a₂ ha₂] at hep
    refine ⟨fun a₁ ha₁ a₂ ha₂ t₁ t₂ ht₁ ht₂ ht ↦ ?_, hj⟩
    have hlt₁ : (t₁ : EReal) * f a₁ < ⊤ :=
      by rw [← hcoe a₁ ha₁, ← EReal.coe_mul]; exact EReal.coe_lt_top _
    have hlt₂ : (t₂ : EReal) * f a₂ < ⊤ :=
      by rw [← hcoe a₂ ha₂, ← EReal.coe_mul]; exact EReal.coe_lt_top _
    exact (hj ha₁ ha₂ ht₁ ht₂ ht).trans_lt (EReal.add_lt_top hlt₁.ne hlt₂.ne)
  · intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
    change f p₁.1 ≤ (p₁.2 : EReal) at hp₁; change f p₂.1 ≤ (p₂.2 : EReal) at hp₂
    have ha₁ : f p₁.1 < ⊤ := hp₁.trans_lt (EReal.coe_lt_top _)
    have ha₂ : f p₂.1 < ⊤ := hp₂.trans_lt (EReal.coe_lt_top _)
    have hr₁ : (f p₁.1).toReal ≤ p₁.2 := EReal.coe_le_coe_iff.mp ((hcoe p₁.1 ha₁).symm ▸ hp₁)
    have hr₂ : (f p₂.1).toReal ≤ p₂.2 := EReal.coe_le_coe_iff.mp ((hcoe p₂.1 ha₂).symm ▸ hp₂)
    change f (t₁ • p₁.1 + t₂ • p₂.1) ≤ ((t₁ * p₁.2 + t₂ * p₂.2 : ℝ) : EReal)
    refine (hjensen ha₁ ha₂ ht₁ ht₂ ht).trans ?_
    rw [← hcoe p₁.1 ha₁, ← hcoe p₂.1 ha₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact add_le_add (mul_le_mul_of_nonneg_left hr₁ ht₁) (mul_le_mul_of_nonneg_left hr₂ ht₂)

private lemma convex_sum_mem_of_addCommMonoid {ι E' : Type*} [AddCommMonoid E'] [Module ℝ E']
    {C : Set E'} (hC : Convex ℝ C) (s : Finset ι) (w : ι → ℝ) (z : ι → E')
    (hw₀ : ∀ j ∈ s, 0 ≤ w j) (hw₁ : ∑ j ∈ s, w j = 1) (hz : ∀ j ∈ s, z j ∈ C) :
    (∑ j ∈ s, w j • z j) ∈ C := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw₁
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw₁ ⊢
    rcases eq_or_lt_of_le (hw₀ a (Finset.mem_insert_self a s)) with hwa0 | hwa_pos
    · rw [← hwa0, zero_smul, zero_add]; rw [← hwa0, zero_add] at hw₁
      exact ih w (fun j hj ↦ hw₀ j (Finset.mem_insert_of_mem hj)) hw₁
        (fun j hj ↦ hz j (Finset.mem_insert_of_mem hj))
    · set r : ℝ := ∑ j ∈ s, w j
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun j hj ↦
          hw₀ j (Finset.mem_insert_of_mem hj)) with hr0 | hr_pos
      · have hw_zero : ∀ j ∈ s, w j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
          hw₀ j (Finset.mem_insert_of_mem hj)).mp hr0.symm
        have hwa1 : w a = 1 := by linarith
        have hsum0 : (∑ j ∈ s, w j • z j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hw_zero j hj, zero_smul]
        rw [hwa1, one_smul, hsum0, add_zero]; exact hz a (Finset.mem_insert_self a s)
      · have hy : (∑ j ∈ s, (w j / r) • z j) ∈ C := ih (fun j ↦ w j / r)
          (fun j hj ↦ div_nonneg (hw₀ j (Finset.mem_insert_of_mem hj)) hr_pos.le)
          (by rw [← Finset.sum_div, div_self hr_pos.ne'])
          (fun j hj ↦ hz j (Finset.mem_insert_of_mem hj))
        have hcomb := hC (hz a (Finset.mem_insert_self a s)) hy hwa_pos.le hr_pos.le (by linarith)
        have heq : w a • z a + r • (∑ j ∈ s, (w j / r) • z j) = w a • z a + ∑ j ∈ s, w j • z j := by
          congr 1; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
        rwa [heq] at hcomb

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal)
    (hg : ∀ j ∈ s, g j ≠ ⊥) : ∑ j ∈ s, g j ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]; exact EReal.add_ne_bot_iff.mpr
      ⟨hg j (Finset.mem_insert_self j s), ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)⟩

/-- Finite convex-combination Jensen inequality for `IsConvexEReal`. -/
theorem IsConvexEReal.map_sum_le {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] {f : E → EReal} (hf : IsConvexEReal f) (w : ι → ℝ) (a : ι → E)
    (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1) (hbot : ∀ j, ⊥ < f (a j)) :
    f (∑ j, w j • a j) ≤ ∑ j, (w j : EReal) * f (a j) := by
  classical
  by_cases htop : ∃ j, w j ≠ 0 ∧ f (a j) = ⊤
  · obtain ⟨j₀, hwj₀, hfj₀⟩ := htop
    have hj₀_pos : 0 < w j₀ := lt_of_le_of_ne (hw₀ j₀) (Ne.symm hwj₀)
    have hne_bot : ∀ j ∈ Finset.univ, (w j : EReal) * f (a j) ≠ ⊥ := fun j _ ↦
      (EReal.mul_ne_bot (w j : EReal) (f (a j))).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (hbot j).ne', Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr (hw₀ j))⟩
    have hsum_top : (∑ j, (w j : EReal) * f (a j)) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hfj₀,
        EReal.coe_mul_top_of_pos hj₀_pos, EReal.top_add_of_ne_bot]
      exact finset_sum_ereal_ne_bot _ _ fun j hj ↦ hne_bot j (Finset.mem_of_mem_erase hj)
    rw [hsum_top]; exact le_top
  · push Not at htop
    let s : Finset ι := Finset.univ.filter (fun j ↦ w j ≠ 0)
    have hsub : s ⊆ Finset.univ := Finset.filter_subset _ _
    have hsupp : ∀ j ∉ s, w j = 0 := fun j hj ↦ by simpa [s] using hj
    have hw_sum : ∑ j ∈ s, w j = 1 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ w j ≠ 0) w
      have hzero : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ w j ≠ 0), w j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simpa using (Finset.mem_filter.mp hj).2
      rw [hzero, add_zero] at hsplit; exact hsplit.trans hw₁
    have hmem : ∀ j ∈ s, (a j, (f (a j)).toReal) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
      fun j hj ↦ (EReal.coe_toReal (lt_top_iff_ne_top.mpr
        (htop j (Finset.mem_filter.mp hj).2)).ne (hbot j).ne').symm.le
    have hcomb := convex_sum_mem_of_addCommMonoid ((isConvexEReal_iff f).mp hf) s w
      (fun j ↦ (a j, (f (a j)).toReal)) (fun j _ ↦ hw₀ j) hw_sum hmem
    have hfst : (∑ j ∈ s, w j • (a j, (f (a j)).toReal)).1 = ∑ j, w j • a j := by
      change (LinearMap.fst ℝ E ℝ) (∑ j ∈ s, w j • (a j, (f (a j)).toReal)) = ∑ j, w j • a j
      rw [map_sum]; simp only [map_smul, LinearMap.fst_apply]
      exact Finset.sum_subset hsub fun j _ hj ↦ by rw [hsupp j hj, zero_smul]
    have hsnd : (∑ j ∈ s, w j • (a j, (f (a j)).toReal)).2 =
        ∑ j ∈ s, w j * (f (a j)).toReal := map_sum (LinearMap.snd ℝ E ℝ) _ s
    dsimp only [Set.mem_ofPred_eq] at hcomb
    rw [hfst, hsnd, EReal.coe_finsetSum] at hcomb; refine hcomb.trans_eq ?_
    have hcongr : (∑ j ∈ s, ((w j * (f (a j)).toReal : ℝ) : EReal)) =
        ∑ j ∈ s, (w j : EReal) * f (a j) := Finset.sum_congr rfl fun j hj ↦ by
      rw [EReal.coe_mul, EReal.coe_toReal
        (lt_top_iff_ne_top.mpr (htop j (Finset.mem_filter.mp hj).2)).ne (hbot j).ne']
    rw [hcongr]
    exact Finset.sum_subset hsub fun j _ hj ↦ by rw [hsupp j hj, EReal.coe_zero, zero_mul]

end JointNumericalRange

/-! ### 2. Lower-envelope geometry and permanence properties -/

section LowerEnvelopeGeometry

/-- When `B` is positive semidefinite, `lowerEnvelope A B a` is nonnegative everywhere. -/
theorem lowerEnvelope_nonneg_of_posSemidef {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ} (hB : B.PosSemidef) (a : ι → ℝ) :
    0 ≤ lowerEnvelope A B a :=
  le_sInf fun _ ⟨x, _, h⟩ ↦
    h ▸ EReal.coe_nonneg.mpr (by simpa [star_trivial] using hB.dotProduct_mulVec_nonneg x)

/-- When `B` is positive semidefinite, `⊥ < lowerEnvelope A B a` everywhere. -/
theorem bot_lt_lowerEnvelope_of_posSemidef {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ} (hB : B.PosSemidef) (a : ι → ℝ) :
    ⊥ < lowerEnvelope A B a :=
  (EReal.bot_lt_coe 0).trans_le (lowerEnvelope_nonneg_of_posSemidef hB a)

/-- The effective domain `{a | lowerEnvelope A B a < ⊤}` equals `quadRange A` for any matrix `B`. -/
theorem dom_lowerEnvelope_eq_quadRange {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ} :
    {a | lowerEnvelope A B a < ⊤} = quadRange A := Set.ext fun _ ↦ lowerEnvelope_lt_top_iff

private lemma convex_comb_add_eps {t₁ t₂ p₁ p₂ q₁ q₂ ε : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht : t₁ + t₂ = 1) (hq₁ : q₁ ≤ p₁ + ε) (hq₂ : q₂ ≤ p₂ + ε) :
    t₁ * q₁ + t₂ * q₂ ≤ t₁ * p₁ + t₂ * p₂ + ε := by
  calc t₁ * q₁ + t₂ * q₂ ≤ t₁ * (p₁ + ε) + t₂ * (p₂ + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁ ht₁) (mul_le_mul_of_nonneg_left hq₂ ht₂)
    _ = t₁ * p₁ + t₂ * p₂ + (t₁ + t₂) * ε := by ring
    _ = t₁ * p₁ + t₂ * p₂ + ε := by rw [ht, one_mul]

private lemma isConvexEReal_sInf_image_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set (E × ℝ)} (hS : Convex ℝ S) :
    IsConvexEReal (fun a : E ↦ sInf ((fun p : E × ℝ ↦ (p.2 : EReal)) '' {p ∈ S | p.1 = a})) := by
  intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
  change sInf ((fun p : E × ℝ ↦ (p.2 : EReal)) '' {p ∈ S | p.1 = p₁.1}) ≤ (p₁.2 : EReal) at hp₁
  change sInf ((fun p : E × ℝ ↦ (p.2 : EReal)) '' {p ∈ S | p.1 = p₂.1}) ≤ (p₂.2 : EReal) at hp₂
  change sInf ((fun p : E × ℝ ↦ (p.2 : EReal)) '' {p ∈ S | p.1 = t₁ • p₁.1 + t₂ • p₂.1}) ≤
    ((t₁ * p₁.2 + t₂ * p₂.2 : ℝ) : EReal)
  refine ereal_le_coe_of_forall_add_pos fun ε hε ↦ ?_
  obtain ⟨_, ⟨q₁, ⟨hq₁S, hq₁_eq⟩, rfl⟩, hq₁_lt⟩ :=
    sInf_lt_iff.mp (hp₁.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right p₁.2 hε)))
  obtain ⟨_, ⟨q₂, ⟨hq₂S, hq₂_eq⟩, rfl⟩, hq₂_lt⟩ :=
    sInf_lt_iff.mp (hp₂.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right p₂.2 hε)))
  exact le_trans (sInf_le ⟨t₁ • q₁ + t₂ • q₂,
    ⟨hS hq₁S hq₂S ht₁ ht₂ ht, by simp [hq₁_eq, hq₂_eq]⟩, rfl⟩) (EReal.coe_le_coe
    (convex_comb_add_eps ht₁ ht₂ ht
      (EReal.coe_lt_coe_iff.mp hq₁_lt).le (EReal.coe_lt_coe_iff.mp hq₂_lt).le))

/-- **Lower-envelope convexity hierarchy**: for $B \succeq 0$, convexity of `augQuadRange A B`
implies epigraph convexity of `lowerEnvelope A B`, which implies convexity of `quadRange A`. -/
theorem lowerEnvelope_hierarchy {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    (Convex ℝ (augQuadRange A B) → IsConvexEReal (lowerEnvelope A B)) ∧
      (IsConvexEReal (lowerEnvelope A B) → Convex ℝ (quadRange A)) := by
  refine ⟨fun haug ↦ ?_, fun hconv ↦ ?_⟩
  · have hfn : lowerEnvelope A B = fun a ↦
        sInf ((fun p : (ι → ℝ) × ℝ ↦ (p.2 : EReal)) '' {p ∈ augQuadRange A B | p.1 = a}) := by
      ext a; rw [lowerEnvelope_def]; congr 1; ext y; simp [mem_augQuadRange_iff]
    rw [hfn]; exact isConvexEReal_sInf_image_of_convex haug
  · rw [← dom_lowerEnvelope_eq_quadRange (B := B)]
    exact ((isConvexEReal_iff_of_bot_lt (bot_lt_lowerEnvelope_of_posSemidef hB)).mp hconv).1

private def frobNormSq {n : Type*} [Fintype n] (X : Matrix n n ℝ) : ℝ := (Xᵀ * X).trace

private lemma frobNormSq_eq_sum {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    frobNormSq X = ∑ i : n, ∑ j : n, (X i j) ^ 2 := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobNormSq_nonneg {n : Type*} [Fintype n] (X : Matrix n n ℝ) : 0 ≤ frobNormSq X := by
  rw [frobNormSq_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

private lemma continuous_frobNormSq {n : Type*} [Fintype n] : Continuous (frobNormSq (n := n)) :=
  Continuous.matrix_trace (continuous_id.matrix_transpose.matrix_mul continuous_id)

private lemma frobNormSq_eq_zero_iff {n : Type*} [Fintype n] {X : Matrix n n ℝ} :
    frobNormSq X = 0 ↔ X = 0 := by
  rw [frobNormSq_eq_sum]; refine ⟨fun h ↦ ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j))

private lemma frobNormSq_parallelogram {n : Type*} [Fintype n]
    (X₁ X₂ : Matrix n n ℝ) {α β : ℝ} (hsum : α + β = 1) :
    frobNormSq (α • X₁ + β • X₂) + α * β * frobNormSq (X₁ - X₂) =
      α * frobNormSq X₁ + β * frobNormSq X₂ := by
  simp only [frobNormSq_eq_sum, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hβ : β = 1 - α := by linarith
  rw [hβ]; ring

private lemma trace_mul_vecMulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    (M * vecMulVec x x).trace = x ⬝ᵥ (M *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_eq_vecMulVec_of_posSemidef_of_rank_le_one {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (hrank : X.rank ≤ 1) :
    ∃ x : n → ℝ, X = vecMulVec x x := by
  classical
  have hH : X.IsHermitian := hX.isHermitian
  let V : Matrix n n ℝ := ↑hH.eigenvectorUnitary; let ev : n → ℝ := hH.eigenvalues
  have hspec : X = V * diagonal ev * Vᵀ := by
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using hH.spectral_theorem
  have hcard : Fintype.card {i : n // ev i ≠ 0} ≤ 1 := by rwa [← hH.rank_eq_card_non_zero_eigs]
  rcases isEmpty_or_nonempty {i : n // ev i ≠ 0} with hemp | ⟨⟨i₀, hi₀⟩⟩
  · refine ⟨0, ?_⟩
    have hev0 : ∀ i, ev i = 0 := fun i ↦ by by_contra hne; exact hemp.false ⟨i, hne⟩
    rw [hspec, show diagonal ev = 0 from by ext i j; by_cases hij : i = j <;> simp [hij, hev0]]
    simp
  · have hsub : Subsingleton {i : n // ev i ≠ 0} := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hev_eq : ∀ i : n, i ≠ i₀ → ev i = 0 := fun i hi ↦ by
      by_contra hne; exact hi (Subtype.ext_iff.mp
        (Subsingleton.elim (⟨i, hne⟩ : {j : n // ev j ≠ 0}) ⟨i₀, hi₀⟩))
    let s : ℝ := Real.sqrt (ev i₀)
    have hs_sq : s * s = ev i₀ := Real.mul_self_sqrt (hX.eigenvalues_nonneg i₀)
    refine ⟨fun k ↦ s * V k i₀, ?_⟩; rw [hspec]; ext a b
    simp only [Matrix.mul_apply, vecMulVec_apply, diagonal_apply, mul_ite, mul_zero,
      transpose_apply]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i₀)]
      calc V a i₀ * ev i₀ * V b i₀ = V a i₀ * (s * s) * V b i₀ := by rw [hs_sq]
        _ = s * V a i₀ * (s * V b i₀) := by ring
    · intro i _ hi
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), hev_eq i hi, mul_zero, zero_mul]
    · intro habs; exact False.elim (habs (Finset.mem_univ i₀))

private lemma abs_entry_le_trace_of_posSemidef {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (i j : n) : |X i j| ≤ X.trace := by
  classical
  have hsymm : X j i = X i j := hX.isHermitian.apply i j
  have hplus := hX.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j 1)
  have hminus := hX.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct, mulVec_single_one, single_dotProduct, Matrix.col_apply, one_mul]
    at hplus hminus
  rw [hsymm] at hplus hminus
  have hi_le : X i i ≤ X.trace :=
    Finset.single_le_sum (fun k _ ↦ hX.diag_nonneg (i := k)) (Finset.mem_univ i)
  have hj_le : X j j ≤ X.trace :=
    Finset.single_le_sum (fun k _ ↦ hX.diag_nonneg (i := k)) (Finset.mem_univ j)
  rw [abs_le]; constructor <;> linarith

private lemma continuous_sdpObj {n : Type*} [Fintype n] (C : Matrix n n ℝ) :
    Continuous (sdpObj C) := by
  have h : sdpObj C = fun X ↦ (Cᵀ * X).trace := funext fun X ↦ sdpObj_def C X
  rw [h]; exact Continuous.matrix_trace (continuous_const.matrix_mul continuous_id)

private lemma isCompact_sdpFeasible_sublevel_of_posDef {ι n : Type*} [Fintype n]
    (A : ι → Matrix n n ℝ) (a : ι → ℝ) {C : Matrix n n ℝ} (hC : C.PosDef) (M₀ : ℝ) :
    IsCompact (sdpFeasible A a ∩ {X : Matrix n n ℝ | sdpObj C X ≤ M₀}) := by
  classical
  have hcont_lin : Continuous (sdpLinearMap A) :=
    continuous_pi fun k ↦ Continuous.matrix_trace (continuous_const.matrix_mul continuous_id)
  have hclosed_feas : IsClosed (sdpFeasible A a) := by
    rw [show sdpFeasible A a =
        {X : Matrix n n ℝ | X.PosSemidef} ∩ {X : Matrix n n ℝ | sdpLinearMap A X = a} from by
      ext X; simp [mem_sdpFeasible_iff]]
    exact isClosed_setOfPred_posSemidef.inter (isClosed_eq hcont_lin continuous_const)
  have hclosed : IsClosed (sdpFeasible A a ∩ {X : Matrix n n ℝ | sdpObj C X ≤ M₀}) :=
    hclosed_feas.inter (isClosed_le (continuous_sdpObj C) continuous_const)
  rcases isEmpty_or_nonempty n with hemp | hne
  · exact isCompact_univ.of_isClosed_subset hclosed (Set.subset_univ _)
  · have hH : C.IsHermitian := hC.isHermitian
    let V : Matrix n n ℝ := ↑hH.eigenvectorUnitary
    have hV_VT : V * Vᵀ = 1 := by
      simpa only [V, ← Matrix.mem_orthogonalGroup_iff] using hH.eigenvectorUnitary.prop
    let ev : n → ℝ := hH.eigenvalues; let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty ev
    have hcmin_pos : 0 < cmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hC.eigenvalues_pos i
    have hdiff_psd : (C - cmin • (1 : Matrix n n ℝ)).PosSemidef := by
      have hspec : C = V * diagonal ev * Vᵀ := by
        simpa only [V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
          Matrix.mul_assoc] using hH.spectral_theorem
      have h1 : cmin • (1 : Matrix n n ℝ) = V * diagonal (fun _ ↦ cmin) * Vᵀ := by
        rw [show diagonal (fun _ : n ↦ cmin) = cmin • (1 : Matrix n n ℝ) from by
          ext i j; simp [diagonal_apply, Matrix.one_apply],
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV_VT]
      rw [show C - cmin • (1 : Matrix n n ℝ) = V * diagonal (fun i ↦ ev i - cmin) * Vᵀ from by
        rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (PosSemidef.diagonal fun i ↦
          sub_nonneg.mpr (Finset.inf'_le ev (Finset.mem_univ i))).mul_mul_conjTranspose_same V
    let R : ℝ := max 0 (M₀ / cmin)
    refine (isCompact_univ_pi fun _ : n ↦ isCompact_univ_pi fun _ : n ↦
      isCompact_Icc (a := -R) (b := R)).of_isClosed_subset hclosed
        fun (X : Matrix n n ℝ) ⟨hX_feas, hX_obj⟩ ↦ ?_
    have hX_psd : X.PosSemidef := (mem_sdpFeasible_iff.mp hX_feas).1
    have htr_eq : ((C - cmin • (1 : Matrix n n ℝ)) * X).trace = sdpObj C X - cmin * X.trace := by
      rw [Matrix.sub_mul, trace_sub, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul,
        ← sdpObj_of_isSymm (isHermitian_iff_isSymm.mp hH) X]
    have htr_le : X.trace ≤ R := ((le_div_iff₀' hcmin_pos).mpr
      ((sub_nonneg.mp (htr_eq ▸ hdiff_psd.trace_mul_nonneg hX_psd)).trans hX_obj)).trans
        (le_max_right 0 (M₀ / cmin))
    intro i _ j _; exact abs_le.mp ((abs_entry_le_trace_of_posSemidef hX_psd i j).trans htr_le)

private lemma exists_extremePoint_isMinOn_sdpObj_of_sublevel_compact {ι n : Type*} [Fintype n]
    (A : ι → Matrix n n ℝ) (a : ι → ℝ) (C : Matrix n n ℝ) (M₀ : ℝ)
    (hcomp : IsCompact (sdpFeasible A a ∩ {X : Matrix n n ℝ | sdpObj C X ≤ M₀}))
    (hne : (sdpFeasible A a ∩ {X : Matrix n n ℝ | sdpObj C X ≤ M₀}).Nonempty) :
    ∃ Xstar ∈ (sdpFeasible A a).extremePoints ℝ, IsMinOn (sdpObj C) (sdpFeasible A a) Xstar := by
  obtain ⟨X₀, hX₀S, hX₀_minS⟩ := hcomp.exists_isMinOn hne (continuous_sdpObj C).continuousOn
  have hX₀_min : IsMinOn (sdpObj C) (sdpFeasible A a) X₀ := fun X hX ↦ by
    change sdpObj C X₀ ≤ sdpObj C X; rcases le_or_gt (sdpObj C X) M₀ with hle | hlt
    · exact hX₀_minS ⟨hX, hle⟩
    · exact hX₀S.2.trans hlt.le
  obtain ⟨Xstar, ⟨hXsS, hXs_val⟩, hXs_max⟩ :=
    (hcomp.inter_right (isClosed_eq (continuous_sdpObj C) continuous_const)).exists_isMaxOn
      ⟨X₀, hX₀S, rfl⟩ (continuous_frobNormSq (n := n)).continuousOn
  dsimp only [Set.mem_ofPred_eq] at hXs_val
  have hXs_min : IsMinOn (sdpObj C) (sdpFeasible A a) Xstar := fun X hX ↦ by
    change sdpObj C Xstar ≤ sdpObj C X; rw [hXs_val]; exact hX₀_min hX
  refine ⟨Xstar, ⟨hXsS.1, fun X₁ hX₁ X₂ hX₂ hseg ↦ ?_⟩, hXs_min⟩
  obtain ⟨α, β, hα, hβ, hsum, hcomb⟩ := hseg
  have hlin : sdpObj C Xstar = α * sdpObj C X₁ + β * sdpObj C X₂ := by
    rw [← hcomb]; simp_rw [sdpObj_def]
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul]
  have hge₁ := hX₀_min hX₁; have hge₂ := hX₀_min hX₂
  have hsum₀ : α * sdpObj C X₀ + β * sdpObj C X₀ = sdpObj C X₀ := by rw [← add_mul, hsum, one_mul]
  have hval₁ : sdpObj C X₁ = sdpObj C X₀ := by
    by_contra hne₁
    have hlt := add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (lt_of_le_of_ne hge₁ (Ne.symm hne₁)) hα)
      (mul_le_mul_of_nonneg_left hge₂ hβ.le)
    linarith [hXs_val]
  have hval₂ : sdpObj C X₂ = sdpObj C X₀ := by
    rw [hval₁] at hlin; exact mul_left_cancel₀ hβ.ne' (by linarith [hXs_val])
  have hle₁ := hXs_max ⟨⟨hX₁, hval₁.le.trans hX₀S.2⟩, hval₁⟩
  have hle₂ := hXs_max ⟨⟨hX₂, hval₂.le.trans hX₀S.2⟩, hval₂⟩
  have hdiff_zero : frobNormSq (X₁ - X₂) = 0 := by
    have hle_comb : frobNormSq Xstar + α * β * frobNormSq (X₁ - X₂) ≤ frobNormSq Xstar := by
      calc frobNormSq Xstar + α * β * frobNormSq (X₁ - X₂)
          = frobNormSq (α • X₁ + β • X₂) + α * β * frobNormSq (X₁ - X₂) := by rw [hcomb]
        _ = α * frobNormSq X₁ + β * frobNormSq X₂ := frobNormSq_parallelogram X₁ X₂ hsum
        _ ≤ α * frobNormSq Xstar + β * frobNormSq Xstar :=
            add_le_add (mul_le_mul_of_nonneg_left hle₁ hα.le) (mul_le_mul_of_nonneg_left hle₂ hβ.le)
        _ = frobNormSq Xstar := by rw [← add_mul, hsum, one_mul]
    nlinarith [mul_pos hα hβ, frobNormSq_nonneg (X₁ - X₂)]
  have hX₁₂ : X₁ = X₂ := sub_eq_zero.mp (frobNormSq_eq_zero_iff.mp hdiff_zero)
  subst hX₁₂; rw [← hcomb, ← add_smul, hsum, one_smul]

private noncomputable def sdpVal {ι n : Type*} [Fintype n]
    (A : ι → Matrix n n ℝ) (C : Matrix n n ℝ) (a : ι → ℝ) : EReal :=
  sInf ((fun X : Matrix n n ℝ ↦ ((sdpObj C X : ℝ) : EReal)) '' sdpFeasible A a)

private lemma isConvexEReal_sdpVal {ι n : Type*} [Fintype n]
    (A : ι → Matrix n n ℝ) (C : Matrix n n ℝ) : IsConvexEReal (sdpVal A C) := by
  let S : Set ((ι → ℝ) × ℝ) :=
    {p | ∃ X : Matrix n n ℝ, X.PosSemidef ∧ sdpLinearMap A X = p.1 ∧ sdpObj C X = p.2}
  have hS : Convex ℝ S := by
    rintro p₁ ⟨X₁, hX₁_psd, hX₁_lin, hX₁_obj⟩ p₂ ⟨X₂, hX₂_psd, hX₂_lin, hX₂_obj⟩
      t₁ t₂ ht₁ ht₂ _ht
    refine ⟨t₁ • X₁ + t₂ • X₂, (hX₁_psd.smul ht₁).add (hX₂_psd.smul ht₂), ?_, ?_⟩
    · rw [sdpLinearMap_add, sdpLinearMap_smul, sdpLinearMap_smul, hX₁_lin, hX₂_lin]; rfl
    · simp_rw [sdpObj_def]
      rw [Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
        smul_eq_mul, smul_eq_mul, ← sdpObj_def, ← sdpObj_def, hX₁_obj, hX₂_obj]; rfl
  have hfn : sdpVal A C = fun a ↦
      sInf ((fun p : (ι → ℝ) × ℝ ↦ (p.2 : EReal)) '' {p ∈ S | p.1 = a}) := by
    ext a; simp only [sdpVal]; congr 1; ext y; refine ⟨?_, ?_⟩
    · rintro ⟨X, hX, rfl⟩; rw [mem_sdpFeasible_iff] at hX
      exact ⟨(a, sdpObj C X), ⟨⟨X, hX.1, hX.2, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨a', r⟩, ⟨⟨X, hpsd, hlin, hobj⟩, ha'⟩, hy⟩
      dsimp only at ha' hobj; subst ha' hobj hy
      exact ⟨X, mem_sdpFeasible_iff.mpr ⟨hpsd, hlin⟩, rfl⟩
  rw [hfn]; exact isConvexEReal_sInf_image_of_convex hS

private lemma lowerEnvelope_eq_sdpVal_of_card_le_two {ι n : Type*} [Fintype ι] [Fintype n]
    (hcard : Fintype.card ι ≤ 2) (A : ι → Matrix n n ℝ) {C : Matrix n n ℝ} (hC : C.PosDef)
    (a : ι → ℝ) : lowerEnvelope A C a = sdpVal A C a := by
  have hCsymm : C.IsSymm := isHermitian_iff_isSymm.mp hC.isHermitian
  refine le_antisymm ?_ ?_
  · rcases Set.eq_empty_or_nonempty (sdpFeasible A a) with hemp | ⟨X₀, hX₀⟩
    · simp [sdpVal, hemp]
    · obtain ⟨Xstar, hXs_ext, hXs_min⟩ :=
        exists_extremePoint_isMinOn_sdpObj_of_sublevel_compact A a C (sdpObj C X₀)
          (isCompact_sdpFeasible_sublevel_of_posDef A a hC (sdpObj C X₀))
          ⟨X₀, hX₀, show sdpObj C X₀ ≤ sdpObj C X₀ from le_rfl⟩
      have htri : Xstar.rank * (Xstar.rank + 1) / 2 ≤ 2 :=
        (extremePoint_rank_triangle_le hXs_ext).trans hcard
      have hrank : Xstar.rank ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hdiv : 3 ≤ Xstar.rank * (Xstar.rank + 1) / 2 :=
          (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
        omega
      obtain ⟨x, hx⟩ := exists_eq_vecMulVec_of_posSemidef_of_rank_le_one hXs_ext.1.1 hrank
      have hx_eq : (fun i ↦ x ⬝ᵥ (A i *ᵥ x)) = a := by
        ext i; rw [← trace_mul_vecMulVec, ← hx, ← sdpLinearMap_apply]
        exact congr_fun hXs_ext.1.2 i
      have hle_env : lowerEnvelope A C a ≤ ((sdpObj C Xstar : ℝ) : EReal) := by
        rw [sdpObj_of_isSymm hCsymm, hx, trace_mul_vecMulVec]; exact lowerEnvelope_le_of_eq hx_eq
      refine hle_env.trans (le_sInf ?_); rintro _ ⟨X, hX, rfl⟩; exact EReal.coe_le_coe (hXs_min hX)
  · refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
    have hfeas : vecMulVec x x ∈ sdpFeasible A a := mem_sdpFeasible_iff.mpr
      ⟨by simpa only [star_trivial] using posSemidef_vecMulVec_self_star x,
        by ext i; rw [sdpLinearMap_apply, trace_mul_vecMulVec]; exact congr_fun hx i⟩
    have hle : sdpVal A C a ≤ ((sdpObj C (vecMulVec x x) : ℝ) : EReal) :=
      sInf_le ⟨vecMulVec x x, hfeas, rfl⟩
    rwa [sdpObj_of_isSymm hCsymm, trace_mul_vecMulVec] at hle

/-- **Two-constraint lower-envelope convexity**: if $|\iota| \le 2$ and $B \succeq 0$, then
`lowerEnvelope A B` is epigraph-convex (`IsConvexEReal`). -/
theorem convex_lowerEnvelope_of_card_le_two {ι n : Type*} [Fintype ι] [Fintype n]
    (hcard : Fintype.card ι ≤ 2) {A : ι → Matrix n n ℝ}
    {B : Matrix n n ℝ} (hB : B.PosSemidef) : IsConvexEReal (lowerEnvelope A B) := by
  classical
  have hconv_eps : ∀ ε : ℝ, 0 < ε →
      IsConvexEReal (lowerEnvelope A (B + ε • (1 : Matrix n n ℝ))) := fun ε hε ↦ by
    have hpos : (B + ε • (1 : Matrix n n ℝ)).PosDef := (PosDef.one.smul hε).posSemidef_add hB
    rw [funext fun a ↦ lowerEnvelope_eq_sdpVal_of_card_le_two hcard A hpos a]
    exact isConvexEReal_sdpVal A (B + ε • (1 : Matrix n n ℝ))
  have hmono : ∀ ⦃ε₁ ε₂ : ℝ⦄, ε₁ ≤ ε₂ → ∀ a,
      lowerEnvelope A (B + ε₁ • (1 : Matrix n n ℝ)) a ≤
        lowerEnvelope A (B + ε₂ • (1 : Matrix n n ℝ)) a := fun ε₁ ε₂ hle a ↦ by
    refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
    refine (lowerEnvelope_le_of_eq hx).trans (EReal.coe_le_coe ?_)
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))) _
  have hexists_eps : ∀ (a : ι → ℝ) (r : ℝ), lowerEnvelope A B a < (r : EReal) →
      ∃ ε : ℝ, 0 < ε ∧ lowerEnvelope A (B + ε • (1 : Matrix n n ℝ)) a ≤ (r : EReal) := by
    intro a r hlt; obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := sInf_lt_iff.mp hlt
    have hx_real : x ⬝ᵥ (B *ᵥ x) < r := EReal.coe_lt_coe_iff.mp hx_lt
    have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    let ε : ℝ := (r - x ⬝ᵥ (B *ᵥ x)) / (2 * (x ⬝ᵥ x + 1))
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hx_real) (by positivity)
    refine ⟨ε, hε_pos, (lowerEnvelope_le_of_eq hx).trans (EReal.coe_le_coe ?_)⟩
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h2 : ε * (x ⬝ᵥ x + 1) = (r - x ⬝ᵥ (B *ᵥ x)) / 2 := by dsimp [ε]; field_simp
    linarith
  intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
  change lowerEnvelope A B p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change lowerEnvelope A B p₂.1 ≤ (p₂.2 : EReal) at hp₂
  change lowerEnvelope A B (t₁ • p₁.1 + t₂ • p₂.1) ≤ ((t₁ * p₁.2 + t₂ * p₂.2 : ℝ) : EReal)
  refine ereal_le_coe_of_forall_add_pos fun δ hδ ↦ ?_
  obtain ⟨ε₁, hε₁_pos, hε₁_le⟩ := hexists_eps p₁.1 (p₁.2 + δ)
    (hp₁.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right p₁.2 hδ)))
  obtain ⟨ε₂, hε₂_pos, hε₂_le⟩ := hexists_eps p₂.1 (p₂.2 + δ)
    (hp₂.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right p₂.2 hδ)))
  let ε : ℝ := min ε₁ ε₂; have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  have hcomb := (hconv_eps ε hε_pos)
    (show (p₁.1, p₁.2 + δ) ∈
        {p : (ι → ℝ) × ℝ | lowerEnvelope A (B + ε • (1 : Matrix n n ℝ)) p.1 ≤ (p.2 : EReal)}
      from (hmono (min_le_left ε₁ ε₂) p₁.1).trans hε₁_le)
    (show (p₂.1, p₂.2 + δ) ∈
        {p : (ι → ℝ) × ℝ | lowerEnvelope A (B + ε • (1 : Matrix n n ℝ)) p.1 ≤ (p.2 : EReal)}
      from (hmono (min_le_right ε₁ ε₂) p₂.1).trans hε₂_le) ht₁ ht₂ ht
  change lowerEnvelope A (B + ε • (1 : Matrix n n ℝ)) (t₁ • p₁.1 + t₂ • p₂.1) ≤
    ((t₁ * (p₁.2 + δ) + t₂ * (p₂.2 + δ) : ℝ) : EReal) at hcomb
  exact (by simpa using hmono hε_pos.le (t₁ • p₁.1 + t₂ • p₂.1) :
    lowerEnvelope A B (t₁ • p₁.1 + t₂ • p₂.1) ≤
      lowerEnvelope A (B + ε • (1 : Matrix n n ℝ)) (t₁ • p₁.1 + t₂ • p₂.1)).trans
    (hcomb.trans (EReal.coe_le_coe (convex_comb_add_eps ht₁ ht₂ ht le_rfl le_rfl)))

private lemma exists_orthonormalBasis_eigenvectors_of_internal {ι n S : Type*}
    [Fintype n] [DecidableEq S] (hFinS : Finite S)
    {M : ι → Matrix n n ℝ} {V' : S → Submodule ℝ (EuclideanSpace ℝ n)}
    (horth' : OrthogonalFamily ℝ (fun γ ↦ V' γ) (fun γ ↦ (V' γ).subtypeₗᵢ))
    (hint' : DirectSum.IsInternal V') (heig_val : S → ι → ℝ) (hspec_sub : ∀ (γ : S) (i : ι)
      (x : EuclideanSpace ℝ n), x ∈ V' γ → M i *ᵥ ⇑x = heig_val γ i • ⇑x) :
    ∃ (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (d : ι → n → ℝ),
      ∀ i j, M i *ᵥ ⇑(b j) = d i j • ⇑(b j) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let b₀ := hint'.collectedOrthonormalBasis horth' fun γ ↦ stdOrthonormalBasis ℝ (V' γ)
  have hcard : Fintype.card (Σ γ : S, Fin (Module.finrank ℝ (V' γ))) = Fintype.card n := by
    simpa only [finrank_euclideanSpace] using (Module.finrank_eq_card_basis b₀.toBasis).symm
  let e : (Σ γ : S, Fin (Module.finrank ℝ (V' γ))) ≃ n := Fintype.equivOfCardEq hcard
  refine ⟨b₀.reindex e, fun i j ↦ heig_val (e.symm j).1 i, fun i j ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply]; exact hspec_sub (e.symm j).1 i (b₀ (e.symm j))
    (hint'.collectedOrthonormalBasis_mem horth' (fun γ ↦ stdOrthonormalBasis ℝ (V' γ)) (e.symm j))

/-- **Simultaneous orthogonal diagonalization**: any pairwise commuting family of real symmetric
matrices `M : ι → Matrix n n ℝ` is simultaneously diagonalized by a single orthogonal matrix
`U : Matrix.orthogonalGroup n ℝ`. -/
theorem exists_orthogonal_diagonal_of_pairwise_commute {ι n : Type*} [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n ℝ} (hM : ∀ i, (M i).IsSymm) (hcomm : ∀ i j, Commute (M i) (M j)) :
    ∃ (U : Matrix.orthogonalGroup n ℝ) (d : ι → n → ℝ),
      ∀ i, (U : Matrix n n ℝ)ᵀ * M i * (U : Matrix n n ℝ) = diagonal (d i) := by
  classical
  let T : ι → Module.End ℝ (EuclideanSpace ℝ n) := fun i ↦ (M i).toEuclideanLin
  have hT : ∀ i, (T i).IsSymmetric := fun i ↦
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr (hM i))
  have hC : Pairwise fun i j ↦ Commute (T i) (T j) := fun i j _ ↦ by
    change (M i).toEuclideanLin * (M j).toEuclideanLin =
      (M j).toEuclideanLin * (M i).toEuclideanLin
    simp only [toEuclideanLin, Module.End.mul_eq_comp, ← toLpLin_mul_same, (hcomm i j).eq]
  let V : (ι → ℝ) → Submodule ℝ (EuclideanSpace ℝ n) :=
    fun γ ↦ ⨅ i, Module.End.eigenspace (T i) (γ i)
  have horth : OrthogonalFamily ℝ (fun γ ↦ V γ) (fun γ ↦ (V γ).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  let S : Set (ι → ℝ) := {γ | V γ ≠ ⊥}
  have hS_fin : Finite S := by
    choose u hu_mem hu_ne using fun γ : S ↦ Submodule.exists_mem_ne_zero_of_ne_bot γ.2
    have hu_orth : Orthonormal ℝ (fun γ : S ↦ ‖u γ‖⁻¹ • u γ) := by
      rw [orthonormal_iff_ite]; intro γ₁ γ₂
      by_cases h : γ₁ = γ₂
      · subst h; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne γ₁)), one_pow]
      · rw [ite_eq_right h]
        exact horth (Subtype.coe_injective.ne h)
          ⟨‖u γ₁‖⁻¹ • u γ₁, (V γ₁.1).smul_mem _ (hu_mem γ₁)⟩
          ⟨‖u γ₂‖⁻¹ • u γ₂, (V γ₂.1).smul_mem _ (hu_mem γ₂)⟩
    exact hu_orth.linearIndependent.finite
  let V' : S → Submodule ℝ (EuclideanSpace ℝ n) := fun γ ↦ V γ.1
  have horth' : OrthogonalFamily ℝ (fun γ ↦ V' γ) (fun γ ↦ (V' γ).subtypeₗᵢ) :=
    fun _ _ hne ↦ horth (Subtype.coe_injective.ne hne)
  have hint' : DirectSum.IsInternal V' := by
    have hsup : (⨆ γ : S, V' γ) = ⨆ γ : ι → ℝ, V γ := iSup_ne_bot_subtype (f := V)
    rw [OrthogonalFamily.isInternal_iff horth', Submodule.orthogonal_eq_bot_iff, hsup]
    exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hC
  obtain ⟨b, d, heig⟩ := exists_orthonormalBasis_eigenvectors_of_internal hS_fin horth' hint'
    (fun γ i ↦ γ.1 i) (fun γ i x hx ↦ congr_arg WithLp.ofLp
      (Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx i)))
  let U : Matrix.orthogonalGroup n ℝ :=
    ⟨(EuclideanSpace.basisFun n ℝ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun n ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hU_mulVec : ∀ j : n, (U : Matrix n n ℝ) *ᵥ Pi.single j 1 = ⇑(b j) := fun j ↦ by
    ext k; rw [mulVec_single_one, Matrix.col_apply]; exact Module.Basis.toMatrix_apply _ _ k j
  have hUT_U : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
    simpa only [← Matrix.mem_orthogonalGroup_iff'] using U.prop
  have hUT_mulVec : ∀ j : n, (U : Matrix n n ℝ)ᵀ *ᵥ ⇑(b j) = Pi.single j 1 := fun j ↦ by
    rw [← hU_mulVec, mulVec_mulVec, hUT_U, one_mulVec]
  refine ⟨U, d, fun i ↦ ?_⟩; ext k j
  have hcol : ((U : Matrix n n ℝ)ᵀ * M i * (U : Matrix n n ℝ)) *ᵥ Pi.single j 1 =
      diagonal (d i) *ᵥ Pi.single j 1 := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hU_mulVec, heig i j, mulVec_smul,
      hUT_mulVec, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
  simpa only [mulVec_single_one, Matrix.col_apply] using congr_fun hcol k

/-- **Commuting-family convexity of `augQuadRange`**: if `A_i` are symmetric, `B succeq 0`, and
all matrices in `(A, B)` pairwise commute, then `augQuadRange A B` is convex. -/
theorem convex_augQuadRange_of_commute {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm)
    {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (hAA : ∀ i j, Commute (A i) (A j)) (hAB : ∀ i, Commute (A i) B) :
    Convex ℝ (augQuadRange A B) := by
  classical
  let M : Option ι → Matrix n n ℝ := Option.elim' B A
  have hM : ∀ k, (M k).IsSymm := fun k ↦ by
    cases k with
    | none => exact isHermitian_iff_isSymm.mp hB.isHermitian
    | some i => exact hA i
  have hcomm : ∀ k₁ k₂, Commute (M k₁) (M k₂) := fun k₁ k₂ ↦ by
    cases k₁ <;> cases k₂
    · exact Commute.refl B
    · exact (hAB _).symm
    · exact hAB _
    · exact hAA _ _
  obtain ⟨U, d, hd⟩ := exists_orthogonal_diagonal_of_pairwise_commute hM hcomm
  let dA : ι → n → ℝ := fun i ↦ d (some i); let dB : n → ℝ := d none
  have hU_UT : (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
    simpa only [← Matrix.mem_orthogonalGroup_iff] using U.prop
  have hquad_eq : ∀ (K : Matrix n n ℝ) (dk : n → ℝ),
      (U : Matrix n n ℝ)ᵀ * K * (U : Matrix n n ℝ) = diagonal dk →
      ∀ y : n → ℝ, ((U : Matrix n n ℝ) *ᵥ y) ⬝ᵥ (K *ᵥ ((U : Matrix n n ℝ) *ᵥ y)) =
        ∑ k : n, (y k) ^ 2 * dk k := fun K dk hK y ↦ by
    calc ((U : Matrix n n ℝ) *ᵥ y) ⬝ᵥ (K *ᵥ ((U : Matrix n n ℝ) *ᵥ y))
        = (y ᵥ* (U : Matrix n n ℝ)ᵀ) ⬝ᵥ (K *ᵥ ((U : Matrix n n ℝ) *ᵥ y)) := by rw [vecMul_transpose]
      _ = y ⬝ᵥ (((U : Matrix n n ℝ)ᵀ * K * (U : Matrix n n ℝ)) *ᵥ y) := by
          simp only [dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
      _ = ∑ k : n, (y k) ^ 2 * dk k := by
          rw [hK]; simp only [dotProduct, mulVec_diagonal]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  let T : (n → ℝ) →ₗ[ℝ] ((ι → ℝ) × ℝ) :=
    { toFun z := (fun i ↦ ∑ k : n, z k * dA i k, ∑ k : n, z k * dB k)
      map_add' z₁ z₂ := by ext i <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' c z := by ext i <;> simp [mul_assoc, Finset.mul_sum] }
  let cone : Set (n → ℝ) := {z : n → ℝ | ∀ k, 0 ≤ z k}
  have hcone : Convex ℝ cone := fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ _ k ↦
    add_nonneg (mul_nonneg ht₁ (hz₁ k)) (mul_nonneg ht₂ (hz₂ k))
  have himg : augQuadRange A B = T '' cone := by
    ext p; rw [mem_augQuadRange_iff, Set.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨x, hx1, hx2⟩; let y : n → ℝ := (U : Matrix n n ℝ)ᵀ *ᵥ x
      have hx_eq : (U : Matrix n n ℝ) *ᵥ y = x := by rw [mulVec_mulVec, hU_UT, one_mulVec]
      refine ⟨fun k ↦ (y k) ^ 2, fun k ↦ sq_nonneg (y k), ?_⟩; ext i
      · change (∑ k : n, (y k) ^ 2 * dA i k) = p.1 i
        rw [← hquad_eq (A i) (dA i) (hd (some i)) y, hx_eq, ← hx1]
      · change (∑ k : n, (y k) ^ 2 * dB k) = p.2
        rw [← hquad_eq B dB (hd none) y, hx_eq, ← hx2]
    · rintro ⟨z, hz, rfl⟩; let y : n → ℝ := fun k ↦ Real.sqrt (z k)
      have hy_sq : ∀ k, (y k) ^ 2 = z k := fun k ↦ Real.sq_sqrt (hz k)
      refine ⟨(U : Matrix n n ℝ) *ᵥ y, ?_, ?_⟩
      · ext i; rw [hquad_eq (A i) (dA i) (hd (some i)) y]; simp [hy_sq, T]
      · rw [hquad_eq B dB (hd none) y]; simp [hy_sq, T]
  rw [himg]; exact hcone.linear_image T

/-- **Commuting-family convexity of `lowerEnvelope`**: if `A_i` are symmetric, `B succeq 0`, and
all matrices in `(A, B)` pairwise commute, then `lowerEnvelope A B` is epigraph-convex. -/
theorem convex_lowerEnvelope_of_commute {ι n : Type*} [Fintype n]
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm)
    {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (hAA : ∀ i j, Commute (A i) (A j)) (hAB : ∀ i, Commute (A i) B) :
    IsConvexEReal (lowerEnvelope A B) :=
  (lowerEnvelope_hierarchy hB).1 (convex_augQuadRange_of_commute hA hB hAA hAB)

private lemma dotProduct_blockDiagonal'_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : κ → Type*} [∀ k, Fintype (n k)]
    (M : ∀ k, Matrix (n k) (n k) ℝ) (x : (Σ k, n k) → ℝ) :
    x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
      ∑ k : κ, (fun j ↦ x ⟨k, j⟩) ⬝ᵥ (M k *ᵥ fun j ↦ x ⟨k, j⟩) := by
  change (∑ p : Σ k, n k, x p * ∑ q : Σ k, n k, Matrix.blockDiagonal' M p q * x q) =
    ∑ k : κ, ∑ i : n k, x ⟨k, i⟩ * ∑ j : n k, M k i j * x ⟨k, j⟩
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk'), zero_mul]
  · intro habs; exact False.elim (habs (Finset.mem_univ k))

/-- **Direct-sum permanence for dependent block sizes**: if every block lower envelope
`lowerEnvelope (A k) (B k)` is convex, then the block-diagonal lower envelope is convex. -/
theorem isConvexEReal_lowerEnvelope_blockDiagonal' {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : κ → Type*} [∀ k, Fintype (n k)]
    {A : ∀ k, ι → Matrix (n k) (n k) ℝ} {B : ∀ k, Matrix (n k) (n k) ℝ}
    (hconv : ∀ k, IsConvexEReal (lowerEnvelope (A k) (B k))) :
    IsConvexEReal (lowerEnvelope
      (fun i ↦ Matrix.blockDiagonal' fun k ↦ A k i) (Matrix.blockDiagonal' B)) := by
  classical
  let A_blk : ι → Matrix (Σ k, n k) (Σ k, n k) ℝ :=
    fun i ↦ Matrix.blockDiagonal' fun k ↦ A k i
  let B_blk : Matrix (Σ k, n k) (Σ k, n k) ℝ := Matrix.blockDiagonal' B
  rcases isEmpty_or_nonempty κ with hemp | hne
  · have hzero : ∀ x : (Σ k, n k) → ℝ, ∀ M : ∀ k, Matrix (n k) (n k) ℝ,
        x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) = 0 := fun x M ↦ by
      rw [dotProduct_blockDiagonal'_mulVec]
      exact Finset.sum_eq_zero fun k _ ↦ False.elim (hemp.false k)
    have hpt : ∀ p : (ι → ℝ) × ℝ, lowerEnvelope A_blk B_blk p.1 ≤ (p.2 : EReal) →
        p.1 = 0 ∧ 0 ≤ p.2 := by
      rintro ⟨a, r⟩ har; change lowerEnvelope A_blk B_blk a ≤ (r : EReal) at har
      obtain ⟨_, ⟨x, hx, rfl⟩, _⟩ :=
        sInf_lt_iff.mp (har.trans_lt (EReal.coe_lt_coe (lt_add_one r)))
      refine ⟨by rw [← hx]; ext i; exact hzero x (fun k ↦ A k i), EReal.coe_nonneg.mp ?_⟩
      refine har.trans' (le_sInf ?_); rintro _ ⟨y, _, rfl⟩
      change (0 : EReal) ≤ ((y ⬝ᵥ (B_blk *ᵥ y) : ℝ) : EReal); rw [hzero y B]; exact le_rfl
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ _ht
    obtain ⟨hp₁0, hr₁⟩ := hpt p₁ hp₁; obtain ⟨hp₂0, hr₂⟩ := hpt p₂ hp₂
    have h0_feas : (fun i ↦ (0 : (Σ k, n k) → ℝ) ⬝ᵥ (A_blk i *ᵥ 0)) = t₁ • p₁.1 + t₂ • p₂.1 := by
      rw [hp₁0, hp₂0, smul_zero, smul_zero, add_zero]; ext i; simp
    exact (by simpa using lowerEnvelope_le_of_eq (B := B_blk) h0_feas :
      lowerEnvelope A_blk B_blk (t₁ • p₁.1 + t₂ • p₂.1) ≤ 0).trans
        (EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg ht₁ hr₁) (mul_nonneg ht₂ hr₂)))
  · intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
    change lowerEnvelope A_blk B_blk p₁.1 ≤ (p₁.2 : EReal) at hp₁
    change lowerEnvelope A_blk B_blk p₂.1 ≤ (p₂.2 : EReal) at hp₂
    change lowerEnvelope A_blk B_blk (t₁ • p₁.1 + t₂ • p₂.1) ≤
      ((t₁ * p₁.2 + t₂ * p₂.2 : ℝ) : EReal)
    refine ereal_le_coe_of_forall_add_pos fun ε hε ↦ ?_
    let δ : ℝ := ε / 2; have hδ_pos : 0 < δ := half_pos hε
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := sInf_lt_iff.mp
      (hp₁.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right p₁.2 hδ_pos)))
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂_lt⟩ := sInf_lt_iff.mp
      (hp₂.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right p₂.2 hδ_pos)))
    have hx₁_real : x₁ ⬝ᵥ (B_blk *ᵥ x₁) < p₁.2 + δ := EReal.coe_lt_coe_iff.mp hx₁_lt
    have hx₂_real : x₂ ⬝ᵥ (B_blk *ᵥ x₂) < p₂.2 + δ := EReal.coe_lt_coe_iff.mp hx₂_lt
    let a₁_blk : κ → ι → ℝ := fun k i ↦ (fun j ↦ x₁ ⟨k, j⟩) ⬝ᵥ (A k i *ᵥ fun j ↦ x₁ ⟨k, j⟩)
    let a₂_blk : κ → ι → ℝ := fun k i ↦ (fun j ↦ x₂ ⟨k, j⟩) ⬝ᵥ (A k i *ᵥ fun j ↦ x₂ ⟨k, j⟩)
    let b₁_blk : κ → ℝ := fun k ↦ (fun j ↦ x₁ ⟨k, j⟩) ⬝ᵥ (B k *ᵥ fun j ↦ x₁ ⟨k, j⟩)
    let b₂_blk : κ → ℝ := fun k ↦ (fun j ↦ x₂ ⟨k, j⟩) ⬝ᵥ (B k *ᵥ fun j ↦ x₂ ⟨k, j⟩)
    have ha₁_sum : ∑ k : κ, a₁_blk k = p₁.1 := by
      ext i; rw [Finset.sum_apply, ← hx₁]
      exact (dotProduct_blockDiagonal'_mulVec (fun k ↦ A k i) x₁).symm
    have ha₂_sum : ∑ k : κ, a₂_blk k = p₂.1 := by
      ext i; rw [Finset.sum_apply, ← hx₂]
      exact (dotProduct_blockDiagonal'_mulVec (fun k ↦ A k i) x₂).symm
    let m : ℝ := Fintype.card κ; have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
    have hstep_k : ∀ k : κ, ∃ yk : n k → ℝ,
        (fun i ↦ yk ⬝ᵥ (A k i *ᵥ yk)) = t₁ • a₁_blk k + t₂ • a₂_blk k ∧
          yk ⬝ᵥ (B k *ᵥ yk) < t₁ * b₁_blk k + t₂ * b₂_blk k + δ / m := fun k ↦ by
      have hcomb_k := (hconv k)
        (show (a₁_blk k, b₁_blk k) ∈
            {p : (ι → ℝ) × ℝ | lowerEnvelope (A k) (B k) p.1 ≤ (p.2 : EReal)}
          from lowerEnvelope_le_of_eq rfl)
        (show (a₂_blk k, b₂_blk k) ∈
            {p : (ι → ℝ) × ℝ | lowerEnvelope (A k) (B k) p.1 ≤ (p.2 : EReal)}
          from lowerEnvelope_le_of_eq rfl) ht₁ ht₂ ht
      change lowerEnvelope (A k) (B k) (t₁ • a₁_blk k + t₂ • a₂_blk k) ≤
        ((t₁ * b₁_blk k + t₂ * b₂_blk k : ℝ) : EReal) at hcomb_k
      obtain ⟨_, ⟨yk, hyk_eq, rfl⟩, hyk_lt⟩ := sInf_lt_iff.mp
        (hcomb_k.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right _ (div_pos hδ_pos hm_pos))))
      exact ⟨yk, hyk_eq, EReal.coe_lt_coe_iff.mp hyk_lt⟩
    choose y hy_eq hy_lt using hstep_k
    let z : (Σ k, n k) → ℝ := fun q ↦ y q.1 q.2
    have hz_eq : (fun i ↦ z ⬝ᵥ (A_blk i *ᵥ z)) = t₁ • p₁.1 + t₂ • p₂.1 := by
      ext i; rw [dotProduct_blockDiagonal'_mulVec]
      have hsum : (∑ k : κ, y k ⬝ᵥ (A k i *ᵥ y k)) = ∑ k : κ, (t₁ • a₁_blk k + t₂ • a₂_blk k) i :=
        Finset.sum_congr rfl fun k _ ↦ congr_fun (hy_eq k) i
      rw [hsum]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_apply, ha₁_sum, ha₂_sum]
    have hz_lt : z ⬝ᵥ (B_blk *ᵥ z) < t₁ * p₁.2 + t₂ * p₂.2 + ε := by
      rw [dotProduct_blockDiagonal'_mulVec]
      have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hy_lt k
      have hsum_eq : (∑ k : κ, (t₁ * b₁_blk k + t₂ * b₂_blk k + δ / m)) =
          t₁ * (∑ k : κ, b₁_blk k) + t₂ * (∑ k : κ, b₂_blk k) + δ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        dsimp [m]; field_simp
      rw [hsum_eq, (dotProduct_blockDiagonal'_mulVec B x₁).symm,
        (dotProduct_blockDiagonal'_mulVec B x₂).symm] at hsum_lt
      have hc := convex_comb_add_eps ht₁ ht₂ ht hx₁_real.le hx₂_real.le
      dsimp [δ] at hc hsum_lt ⊢; linarith
    exact (lowerEnvelope_le_of_eq hz_eq).trans (EReal.coe_le_coe hz_lt.le)

private lemma dotProduct_submatrix_equiv {m m' : Type*} [Fintype m] [Fintype m']
    (e : m ≃ m') (M : Matrix m' m' ℝ) (y : m' → ℝ) :
    (y ∘ e) ⬝ᵥ (M.submatrix e e *ᵥ (y ∘ e)) = y ⬝ᵥ (M *ᵥ y) := by
  simp only [dotProduct, mulVec, Matrix.submatrix_apply, Function.comp_apply, Finset.mul_sum]
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv e
    (fun j ↦ y (e i) * (M (e i) (e j) * y (e j))) (fun j ↦ y (e i) * (M (e i) j * y j))
    (fun _ ↦ rfl)

private lemma lowerEnvelope_submatrix_equiv {ι m m' : Type*} [Fintype m] [Fintype m']
    (e : m ≃ m') (A : ι → Matrix m' m' ℝ) (B : Matrix m' m' ℝ) :
    lowerEnvelope (fun i ↦ (A i).submatrix e e) (B.submatrix e e) = lowerEnvelope A B := by
  ext a; simp only [lowerEnvelope_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩; have hcomp : (x ∘ e.symm) ∘ e = x := by ext k; simp
    refine ⟨x ∘ e.symm, funext fun i ↦ ?_, ?_⟩
    · have h := dotProduct_submatrix_equiv e (A i) (x ∘ e.symm)
      rw [hcomp] at h; exact h.symm.trans (congr_fun hx i)
    · have h := dotProduct_submatrix_equiv e B (x ∘ e.symm)
      rw [hcomp] at h; exact congrArg Real.toEReal h.symm
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y ∘ e, funext fun i ↦ (dotProduct_submatrix_equiv e (A i) y).trans (congr_fun hy i),
      congrArg Real.toEReal (dotProduct_submatrix_equiv e B y)⟩

/-- **Direct-sum permanence (`Matrix.blockDiagonal`)**: if
`IsConvexEReal (lowerEnvelope (A k) (B k))` for every `k`, then the block-diagonal lower envelope
`lowerEnvelope (fun i ↦ Matrix.blockDiagonal (fun k ↦ A k i)) (Matrix.blockDiagonal B)` is
epigraph-convex. -/
theorem isConvexEReal_lowerEnvelope_directSum {ι κ n : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] {A : κ → ι → Matrix n n ℝ} {B : κ → Matrix n n ℝ}
    (hconv : ∀ k, IsConvexEReal (lowerEnvelope (A k) (B k))) :
    IsConvexEReal (lowerEnvelope
      (fun i ↦ Matrix.blockDiagonal fun k ↦ A k i) (Matrix.blockDiagonal B)) := by
  let e : (n × κ) ≃ (Σ _ : κ, n) := (Equiv.prodComm n κ).trans (Equiv.sigmaEquivProd κ n).symm
  have hsubA : (fun i ↦ Matrix.blockDiagonal fun k ↦ A k i) =
      fun i ↦ (Matrix.blockDiagonal' fun k ↦ A k i).submatrix e e := by ext i ⟨a, k⟩ ⟨b, k'⟩; rfl
  have hsubB : Matrix.blockDiagonal B = (Matrix.blockDiagonal' B).submatrix e e := by
    ext ⟨a, k⟩ ⟨b, k'⟩; rfl
  rw [hsubA, hsubB, lowerEnvelope_submatrix_equiv e]
  exact isConvexEReal_lowerEnvelope_blockDiagonal' hconv

private lemma lowerEnvelope_one_le_div_of_smul_le {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : ι → Matrix n n ℝ} {s : ℝ} (hs_pos : 0 < s) {a : ι → ℝ} {r : ℝ}
    (hscale : lowerEnvelope A (s • (1 : Matrix n n ℝ)) a =
      (s : EReal) * lowerEnvelope A (1 : Matrix n n ℝ) a)
    (hp : lowerEnvelope A (s • (1 : Matrix n n ℝ)) a ≤ (r : EReal)) :
    lowerEnvelope A (1 : Matrix n n ℝ) a ≤ ((r / s : ℝ) : EReal) := by
  rw [hscale] at hp
  have hbot := bot_lt_lowerEnvelope_of_posSemidef (A := A) (PosSemidef.one (n := n) (R := ℝ)) a
  have htop : lowerEnvelope A (1 : Matrix n n ℝ) a ≠ ⊤ := fun h ↦ by
    rw [h, EReal.coe_mul_top_of_pos hs_pos] at hp; exact (EReal.coe_lt_top r).not_ge hp
  have hr_eq : ((lowerEnvelope A (1 : Matrix n n ℝ) a).toReal : EReal) =
      lowerEnvelope A (1 : Matrix n n ℝ) a := EReal.coe_toReal htop hbot.ne'
  rw [← hr_eq, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hp
  rw [← hr_eq, EReal.coe_le_coe_iff]; exact (le_div_iff₀' hs_pos).mpr hp

/-- Nonnegative scalar permanence: if `lowerEnvelope A 1` is convex and `0 ≤ s`, then
`lowerEnvelope A (s • 1)` is convex (covering both `s > 0` and `s = 0`). -/
theorem isConvexEReal_lowerEnvelope_smul {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : ι → Matrix n n ℝ} (hconv : IsConvexEReal (lowerEnvelope A (1 : Matrix n n ℝ)))
    {s : ℝ} (hs : 0 ≤ s) : IsConvexEReal (lowerEnvelope A (s • (1 : Matrix n n ℝ))) := by
  classical
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hquad : Convex ℝ (quadRange A) :=
      (lowerEnvelope_hierarchy (PosSemidef.one (n := n) (R := ℝ))).2 hconv
    have hzero_val : ∀ a : ι → ℝ,
        lowerEnvelope A ((0 : ℝ) • (1 : Matrix n n ℝ)) a = if a ∈ quadRange A then 0 else ⊤ := by
      intro a; by_cases ha : a ∈ quadRange A
      · obtain ⟨x₀, hx₀⟩ := ha; rw [ite_eq_left ⟨x₀, hx₀⟩]
        exact le_antisymm (by simpa using lowerEnvelope_le_of_eq (B := (0 : ℝ) • 1) hx₀)
          (le_sInf fun _ ⟨x, _, h⟩ ↦ h ▸ by simp)
      · rw [ite_eq_right ha, lowerEnvelope_eq_top_iff]; exact ha
    have hpt : ∀ p : (ι → ℝ) × ℝ,
        lowerEnvelope A ((0 : ℝ) • (1 : Matrix n n ℝ)) p.1 ≤ (p.2 : EReal) →
        p.1 ∈ quadRange A ∧ 0 ≤ p.2 := by
      rintro ⟨a, r⟩ har; rw [hzero_val a] at har
      have ha : a ∈ quadRange A := by
        by_contra hnot; rw [ite_eq_right hnot] at har; exact (EReal.coe_lt_top r).not_ge har
      rw [ite_eq_left ha, EReal.coe_nonneg] at har; exact ⟨ha, har⟩
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
    obtain ⟨ha₁, hr₁⟩ := hpt p₁ hp₁; obtain ⟨ha₂, hr₂⟩ := hpt p₂ hp₂
    change lowerEnvelope A ((0 : ℝ) • (1 : Matrix n n ℝ)) (t₁ • p₁.1 + t₂ • p₂.1) ≤
      ((t₁ * p₁.2 + t₂ * p₂.2 : ℝ) : EReal)
    rw [hzero_val _, ite_eq_left (hquad ha₁ ha₂ ht₁ ht₂ ht), EReal.coe_nonneg]
    exact add_nonneg (mul_nonneg ht₁ hr₁) (mul_nonneg ht₂ hr₂)
  · have hscale : ∀ a : ι → ℝ,
        lowerEnvelope A (s • (1 : Matrix n n ℝ)) a =
          (s : EReal) * lowerEnvelope A (1 : Matrix n n ℝ) a := by
      intro a; refine le_antisymm ?_ ?_
      · rcases eq_or_ne (lowerEnvelope A (1 : Matrix n n ℝ) a) ⊤ with htop | hne_top
        · rw [htop, EReal.coe_mul_top_of_pos hs_pos]; exact le_top
        · have hbot :=
            (bot_lt_lowerEnvelope_of_posSemidef (A := A) (PosSemidef.one (n := n) (R := ℝ)) a).ne'
          set r : ℝ := (lowerEnvelope A (1 : Matrix n n ℝ) a).toReal
          have hr_eq : (r : EReal) = lowerEnvelope A (1 : Matrix n n ℝ) a :=
            EReal.coe_toReal hne_top hbot
          rw [← hr_eq, ← EReal.coe_mul]; refine ereal_le_coe_of_forall_add_pos fun ε hε ↦ ?_
          have hlt : lowerEnvelope A (1 : Matrix n n ℝ) a < ((r + ε / s : ℝ) : EReal) :=
            hr_eq ▸ EReal.coe_lt_coe (lt_add_of_pos_right r (div_pos hε hs_pos))
          obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := sInf_lt_iff.mp hlt
          refine (lowerEnvelope_le_of_eq hx).trans (EReal.coe_le_coe ?_)
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
          have hmul := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hx_lt) hs_pos
          have hrw : s * (r + ε / s) = s * r + ε := by have hs_ne : s ≠ 0 := hs_pos.ne'; field_simp
          linarith
      · refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
        refine (mul_le_mul_of_nonneg_left (lowerEnvelope_le_of_eq (B := 1) hx)
          (EReal.coe_nonneg.mpr hs_pos.le)).trans_eq ?_
        change ((s * (x ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ x)) : ℝ) : EReal) =
          ((x ⬝ᵥ ((s • (1 : Matrix n n ℝ)) *ᵥ x) : ℝ) : EReal)
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
    have hcomb := hconv
      (show (p₁.1, p₁.2 / s) ∈
          {p : (ι → ℝ) × ℝ | lowerEnvelope A (1 : Matrix n n ℝ) p.1 ≤ (p.2 : EReal)}
        from lowerEnvelope_one_le_div_of_smul_le hs_pos (hscale p₁.1) hp₁)
      (show (p₂.1, p₂.2 / s) ∈
          {p : (ι → ℝ) × ℝ | lowerEnvelope A (1 : Matrix n n ℝ) p.1 ≤ (p.2 : EReal)}
        from lowerEnvelope_one_le_div_of_smul_le hs_pos (hscale p₂.1) hp₂) ht₁ ht₂ ht
    change lowerEnvelope A (1 : Matrix n n ℝ) (t₁ • p₁.1 + t₂ • p₂.1) ≤
      ((t₁ * (p₁.2 / s) + t₂ * (p₂.2 / s) : ℝ) : EReal) at hcomb
    change lowerEnvelope A (s • (1 : Matrix n n ℝ)) (t₁ • p₁.1 + t₂ • p₂.1) ≤
      ((t₁ * p₁.2 + t₂ * p₂.2 : ℝ) : EReal)
    rw [hscale]
    refine (mul_le_mul_of_nonneg_left hcomb (EReal.coe_nonneg.mpr hs_pos.le)).trans_eq ?_
    rw [← EReal.coe_mul]; congr 1; have hs_ne : s ≠ 0 := hs_pos.ne'; field_simp

/-- Linear post-composition permanence: if $A'_j = \sum_i c_{ji} A_i$ and
`lowerEnvelope A B` is convex, then `lowerEnvelope A' B` is convex. -/
theorem isConvexEReal_lowerEnvelope_comp_linear {ι ι' n : Type*} [Fintype ι] [Fintype n]
    {A : ι → Matrix n n ℝ} {A' : ι' → Matrix n n ℝ} {c : ι' → ι → ℝ}
    (hA' : ∀ j, A' j = ∑ i, c j i • A i) {B : Matrix n n ℝ}
    (hconv : IsConvexEReal (lowerEnvelope A B)) : IsConvexEReal (lowerEnvelope A' B) := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι' → ℝ) :=
    { toFun a := fun j ↦ ∑ i : ι, c j i * a i
      map_add' a₁ a₂ := by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' r a := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hquad_L : ∀ x : n → ℝ, (fun j ↦ x ⬝ᵥ (A' j *ᵥ x)) = L (fun i ↦ x ⬝ᵥ (A i *ᵥ x)) := by
    intro x; ext j; rw [hA' j]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, sum_mulVec, dotProduct_sum, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  have himage_eq : ∀ b : ι' → ℝ,
      lowerEnvelope A' B b = sInf ((lowerEnvelope A B) '' {a : ι → ℝ | L a = b}) := by
    intro b; refine le_antisymm ?_ ?_
    · refine le_sInf ?_; rintro _ ⟨a, ha, rfl⟩; refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
      exact lowerEnvelope_le_of_eq (by rw [hquad_L x, hx, ha])
    · refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
      have hLx : L (fun i ↦ x ⬝ᵥ (A i *ᵥ x)) = b := by rw [← hquad_L x]; exact hx
      exact le_trans (sInf_le ⟨fun i ↦ x ⬝ᵥ (A i *ᵥ x), hLx, rfl⟩) (lowerEnvelope_le_of_eq rfl)
  intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht
  change lowerEnvelope A' B p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change lowerEnvelope A' B p₂.1 ≤ (p₂.2 : EReal) at hp₂
  change lowerEnvelope A' B (t₁ • p₁.1 + t₂ • p₂.1) ≤ ((t₁ * p₁.2 + t₂ * p₂.2 : ℝ) : EReal)
  rw [himage_eq p₁.1] at hp₁; rw [himage_eq p₂.1] at hp₂
  rw [himage_eq (t₁ • p₁.1 + t₂ • p₂.1)]; refine ereal_le_coe_of_forall_add_pos fun ε hε ↦ ?_
  obtain ⟨_, ⟨a₁, ha₁, rfl⟩, ha₁_lt⟩ :=
    sInf_lt_iff.mp (hp₁.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right p₁.2 hε)))
  obtain ⟨_, ⟨a₂, ha₂, rfl⟩, ha₂_lt⟩ :=
    sInf_lt_iff.mp (hp₂.trans_lt (EReal.coe_lt_coe (lt_add_of_pos_right p₂.2 hε)))
  have hcomb := hconv
    (show (a₁, p₁.2 + ε) ∈ {p : (ι → ℝ) × ℝ | lowerEnvelope A B p.1 ≤ (p.2 : EReal)} from ha₁_lt.le)
    (show (a₂, p₂.2 + ε) ∈ {p : (ι → ℝ) × ℝ | lowerEnvelope A B p.1 ≤ (p.2 : EReal)} from ha₂_lt.le)
    ht₁ ht₂ ht
  change lowerEnvelope A B (t₁ • a₁ + t₂ • a₂) ≤
    ((t₁ * (p₁.2 + ε) + t₂ * (p₂.2 + ε) : ℝ) : EReal) at hcomb
  have hL_comb : L (t₁ • a₁ + t₂ • a₂) = t₁ • p₁.1 + t₂ • p₂.1 := by
    rw [map_add, map_smul, map_smul, ha₁, ha₂]
  exact le_trans (sInf_le ⟨t₁ • a₁ + t₂ • a₂, hL_comb, rfl⟩)
    (hcomb.trans (EReal.coe_le_coe (convex_comb_add_eps ht₁ ht₂ ht le_rfl le_rfl)))

end LowerEnvelopeGeometry

/-! ### 3. Density matrices and extreme eigenvalues -/

section DensityMatricesAndEigenvalues

/-- The spectrahedron of real $n \times n$ density matrices
$\{ X \succeq 0 : \mathrm{tr}(X) = 1 \}$. -/
def densityMatrices (n : Type*) [Fintype n] : Set (Matrix n n ℝ) :=
  {X | X.PosSemidef ∧ X.trace = 1}

theorem densityMatrices_def (n : Type*) [Fintype n] :
    densityMatrices n = {X | X.PosSemidef ∧ X.trace = 1} := by rfl

@[grind =]
theorem mem_densityMatrices_iff {n : Type*} [Fintype n] {X : Matrix n n ℝ} :
    X ∈ densityMatrices n ↔ X.PosSemidef ∧ X.trace = 1 := Iff.rfl

/-- Every unit vector `x` induces a rank-one density matrix `vecMulVec x x`. -/
theorem vecMulVec_mem_densityMatrices {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ⬝ᵥ x = 1) :
    vecMulVec x x ∈ densityMatrices n :=
  mem_densityMatrices_iff.mpr
    ⟨by simpa only [star_trivial] using posSemidef_vecMulVec_self_star x, hx⟩

/-- Compactness of `densityMatrices n`. -/
theorem isCompact_densityMatrices (n : Type*) [Fintype n] : IsCompact (densityMatrices n) := by
  have hclosed : IsClosed (densityMatrices n) := by
    rw [show densityMatrices n =
        {X : Matrix n n ℝ | X.PosSemidef} ∩ {X : Matrix n n ℝ | X.trace = 1} from by
      ext X; simp [mem_densityMatrices_iff]]
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const)
  refine (isCompact_univ_pi fun _ : n ↦ isCompact_univ_pi fun _ : n ↦
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hclosed
      fun (X : Matrix n n ℝ) hX i _ j _ ↦ ?_
  obtain ⟨hX_psd, hX_tr⟩ := (mem_densityMatrices_iff (X := X)).mp hX
  exact abs_le.mp (hX_tr ▸ abs_entry_le_trace_of_posSemidef hX_psd i j)

/-- Convexity of `densityMatrices n`. -/
theorem convex_densityMatrices (n : Type*) [Fintype n] : Convex ℝ (densityMatrices n) := by
  intro X₁ hX₁ X₂ hX₂ α β hα hβ hsum; rw [mem_densityMatrices_iff] at hX₁ hX₂ ⊢
  refine ⟨(hX₁.1.smul hα).add (hX₂.1.smul hβ), ?_⟩
  rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, hX₁.2, hX₂.2]; linarith

/-- Nonemptiness of `densityMatrices n` when `n` is nonempty. -/
theorem nonempty_densityMatrices (n : Type*) [Fintype n] [Nonempty n] :
    (densityMatrices n).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact ⟨vecMulVec (Pi.single i₀ 1) (Pi.single i₀ 1), vecMulVec_mem_densityMatrices (by simp)⟩

/-- **Spectral rank-one convex decomposition**: every density matrix
$X \in \mathrm{densityMatrices}\;n$ is a convex combination
$X = \sum_{j \in n} \lambda_j v_j v_j^\top$ of rank-one projectors onto an orthonormal
eigenbasis. -/
theorem exists_spectral_convex_comb_of_mem_densityMatrices {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : X ∈ densityMatrices n) :
    ∃ (lam : n → ℝ) (v : n → n → ℝ),
      (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧ (∀ j, v j ⬝ᵥ v j = 1) ∧
        X = ∑ j : n, lam j • vecMulVec (v j) (v j) := by
  classical
  rw [mem_densityMatrices_iff] at hX; have hH : X.IsHermitian := hX.1.isHermitian
  let V : Matrix n n ℝ := ↑hH.eigenvectorUnitary
  have hVT_V : Vᵀ * V = 1 := by
    simpa only [V, ← Matrix.mem_orthogonalGroup_iff'] using hH.eigenvectorUnitary.prop
  let lam : n → ℝ := hH.eigenvalues; let v : n → n → ℝ := fun j i ↦ V i j
  have hspec : X = V * diagonal lam * Vᵀ := by simpa only [V, lam, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    Function.id_comp, Matrix.mul_assoc] using hH.spectral_theorem
  refine ⟨lam, v, fun j ↦ hX.1.eigenvalues_nonneg j, ?_, fun j ↦ ?_, ?_⟩
  · have htr := hH.trace_eq_sum_eigenvalues; change X.trace = ∑ j, lam j at htr; rw [← htr, hX.2]
  · calc v j ⬝ᵥ v j = ∑ i : n, V i j * V i j := rfl
      _ = (Vᵀ * V) j j := by simp [Matrix.mul_apply]
      _ = 1 := by rw [hVT_V, Matrix.one_apply_eq]
  · rw [hspec]; ext a b
    rw [show V * diagonal lam = fun i j ↦ V i j * lam j from by ext i j; simp [mul_diagonal]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, v]
    change (∑ j : n, (V a j * lam j) * Vᵀ j b) = ∑ j : n, lam j * (V a j * V b j)
    exact Finset.sum_congr rfl fun j _ ↦ by rw [transpose_apply]; ring

private lemma symmPart_isHermitian {n : Type*} (P : Matrix n n ℝ) :
    ((1 / 2 : ℝ) • (P + Pᵀ)).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- Largest eigenvalue of a real $n \times n$ matrix (via its symmetric part
$\frac{1}{2}(P + P^\top)$). -/
noncomputable def maxEigenvalue {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P : Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (by rw [isHermitian_iff_isSymm, IsSymm,
    transpose_smul, transpose_add, transpose_transpose, add_comm] :
    ((1 / 2 : ℝ) • (P + Pᵀ)).IsHermitian).eigenvalues

theorem maxEigenvalue_def {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P : Matrix n n ℝ) : maxEigenvalue P = Finset.univ.sup' Finset.univ_nonempty (by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_add, transpose_transpose,
      add_comm] : ((1 / 2 : ℝ) • (P + Pᵀ)).IsHermitian).eigenvalues := by rfl

/-- Smallest eigenvalue of a real $n \times n$ matrix (via its symmetric part
$\frac{1}{2}(P + P^\top)$). -/
noncomputable def minEigenvalue {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P : Matrix n n ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (by rw [isHermitian_iff_isSymm, IsSymm,
    transpose_smul, transpose_add, transpose_transpose, add_comm] :
    ((1 / 2 : ℝ) • (P + Pᵀ)).IsHermitian).eigenvalues

theorem minEigenvalue_def {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P : Matrix n n ℝ) : minEigenvalue P = Finset.univ.inf' Finset.univ_nonempty (by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_add, transpose_transpose,
      add_comm] : ((1 / 2 : ℝ) • (P + Pᵀ)).IsHermitian).eigenvalues := by rfl

private lemma dotProduct_symmPart_mulVec {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (P + Pᵀ)) *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
  have hT : x ⬝ᵥ (Pᵀ *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, hT]; ring

private lemma rayleigh_bounds_any {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P : Matrix n n ℝ) (x : n → ℝ) :
    minEigenvalue P * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧
      x ⬝ᵥ (P *ᵥ x) ≤ maxEigenvalue P * (x ⬝ᵥ x) := by
  let S : Matrix n n ℝ := (1 / 2 : ℝ) • (P + Pᵀ); have hS : S.IsHermitian := symmPart_isHermitian P
  let V : Matrix n n ℝ := ↑hS.eigenvectorUnitary; let ev : n → ℝ := hS.eigenvalues
  have hV_VT : V * Vᵀ = 1 := by
    simpa only [V, ← Matrix.mem_orthogonalGroup_iff] using hS.eigenvectorUnitary.prop
  have hspec : S = V * diagonal ev * Vᵀ := by
    simpa only [S, V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using hS.spectral_theorem
  let y : n → ℝ := Vᵀ *ᵥ x
  have hxV : x ᵥ* V = y := by
    ext j; simp only [y, vecMul, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
    calc y ⬝ᵥ y = (x ᵥ* V) ⬝ᵥ (Vᵀ *ᵥ x) := by rw [hxV]
      _ = (x ᵥ* (V * Vᵀ)) ⬝ᵥ x := by rw [dotProduct_mulVec, vecMul_vecMul]
      _ = x ⬝ᵥ x := by rw [hV_VT, vecMul_one]
  have hquad : x ⬝ᵥ (P *ᵥ x) = ∑ i : n, ev i * (y i) ^ 2 := by
    rw [← dotProduct_symmPart_mulVec P x]
    have hmul : (V * diagonal ev * Vᵀ) *ᵥ x = V *ᵥ (diagonal ev *ᵥ y) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
    have hdp := dotProduct_mulVec x V (diagonal ev *ᵥ y)
    change x ⬝ᵥ (S *ᵥ x) = _; rw [hspec, hmul, hdp, hxV]
    simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad, ← hy_norm, minEigenvalue_def, maxEigenvalue_def]
  simp only [dotProduct, Finset.mul_sum, ← sq]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg (y i)),
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' ev (Finset.mem_univ i)) (sq_nonneg (y i))⟩

private lemma unit_eigenvector_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (i₀ : n) :
    let x : n → ℝ := ⇑(hS.eigenvectorBasis i₀)
    x ⬝ᵥ x = 1 ∧ S *ᵥ x = hS.eigenvalues i₀ • x := by
  intro x; refine ⟨?_, hS.mulVec_eigenvectorBasis i₀⟩
  have hVT_V : (hS.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hS.eigenvectorUnitary : Matrix n n ℝ) =
      1 := by
    have hV_mem := hS.eigenvectorUnitary.prop; rwa [← Matrix.mem_orthogonalGroup_iff']
  calc x ⬝ᵥ x = ∑ k : n, (hS.eigenvectorUnitary : Matrix n n ℝ) k i₀ *
          (hS.eigenvectorUnitary : Matrix n n ℝ) k i₀ := rfl
    _ = ((hS.eigenvectorUnitary : Matrix n n ℝ)ᵀ *
          (hS.eigenvectorUnitary : Matrix n n ℝ)) i₀ i₀ := by simp [Matrix.mul_apply]
    _ = 1 := by rw [hVT_V, Matrix.one_apply_eq]

/-- Rayleigh quotient upper bound: for any real matrix `P` and unit vector `x`,
`x ⬝ᵥ (P *ᵥ x) ≤ maxEigenvalue P`. -/
theorem dotProduct_mulVec_le_maxEigenvalue {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {P : Matrix n n ℝ} {x : n → ℝ} (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (P *ᵥ x) ≤ maxEigenvalue P := by
  have h := (rayleigh_bounds_any P x).2; rwa [hx, mul_one] at h

/-- Attainment of `maxEigenvalue P` on the unit sphere for any real matrix `P`. -/
theorem exists_unit_dotProduct_mulVec_eq_maxEigenvalue {n : Type*}
    [Fintype n] [Nonempty n] [DecidableEq n] (P : Matrix n n ℝ) :
    ∃ x : n → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ (P *ᵥ x) = maxEigenvalue P := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (symmPart_isHermitian P).eigenvalues
  obtain ⟨hx_norm, hx_eig⟩ := unit_eigenvector_of_isHermitian (symmPart_isHermitian P) i₀
  refine ⟨⇑((symmPart_isHermitian P).eigenvectorBasis i₀), hx_norm, ?_⟩
  rw [← dotProduct_symmPart_mulVec P _, hx_eig, dotProduct_smul, hx_norm, smul_eq_mul,
    mul_one, maxEigenvalue_def, hi₀]

/-- Rayleigh quotient lower bound: for any real matrix `P` and unit vector `x`,
`minEigenvalue P ≤ x ⬝ᵥ (P *ᵥ x)`. -/
theorem minEigenvalue_le_dotProduct_mulVec {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {P : Matrix n n ℝ} {x : n → ℝ} (hx : x ⬝ᵥ x = 1) :
    minEigenvalue P ≤ x ⬝ᵥ (P *ᵥ x) := by
  have h := (rayleigh_bounds_any P x).1; rwa [hx, mul_one] at h

/-- Attainment of `minEigenvalue P` on the unit sphere for any real matrix `P`. -/
theorem exists_unit_dotProduct_mulVec_eq_minEigenvalue {n : Type*}
    [Fintype n] [Nonempty n] [DecidableEq n] (P : Matrix n n ℝ) :
    ∃ x : n → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ (P *ᵥ x) = minEigenvalue P := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (symmPart_isHermitian P).eigenvalues
  obtain ⟨hx_norm, hx_eig⟩ := unit_eigenvector_of_isHermitian (symmPart_isHermitian P) i₀
  refine ⟨⇑((symmPart_isHermitian P).eigenvectorBasis i₀), hx_norm, ?_⟩
  rw [← dotProduct_symmPart_mulVec P _, hx_eig, dotProduct_smul, hx_norm, smul_eq_mul,
    mul_one, minEigenvalue_def, hi₀]

/-- Ordering `minEigenvalue P ≤ maxEigenvalue P`. -/
theorem minEigenvalue_le_maxEigenvalue {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P : Matrix n n ℝ) : minEigenvalue P ≤ maxEigenvalue P := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hx : (Pi.single i₀ (1 : ℝ)) ⬝ᵥ (Pi.single i₀ (1 : ℝ)) = 1 := by simp
  have h := rayleigh_bounds_any P (Pi.single i₀ 1)
  rw [hx, mul_one, mul_one] at h; exact h.1.trans h.2

/-- Loewner scalar upper bound equivalence: for symmetric `P`,
`P ≤ μ • 1 ↔ maxEigenvalue P ≤ μ`. -/
theorem le_smul_one_iff_maxEigenvalue_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.IsSymm) (μ : ℝ) :
    P ≤ μ • (1 : Matrix n n ℝ) ↔ maxEigenvalue P ≤ μ := by
  rw [Matrix.le_iff]
  have hH : (μ • (1 : Matrix n n ℝ) - P).IsHermitian := by
    rw [isHermitian_iff_isSymm]; exact (isSymm_one.smul μ).sub hP
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [hH, true_and, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, hx, hval⟩ := exists_unit_dotProduct_mulVec_eq_maxEigenvalue P
    have hle := h x; rwa [hval, hx, mul_one] at hle
  · exact (rayleigh_bounds_any P x).2.trans
      (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)))

/-- **Rayleigh-quotient eigenvector equivalence**: for symmetric `P` and unit `x`,
`x ⬝ᵥ (P *ᵥ x) = maxEigenvalue P ↔ P *ᵥ x = maxEigenvalue P • x`. -/
theorem dotProduct_mulVec_eq_maxEigenvalue_iff_mulVec_eq {n : Type*}
    [Fintype n] [Nonempty n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    {x : n → ℝ} (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (P *ᵥ x) = maxEigenvalue P ↔ P *ᵥ x = maxEigenvalue P • x := by
  refine ⟨fun hval ↦ ?_, fun heig ↦ ?_⟩
  · have hpsd : (maxEigenvalue P • (1 : Matrix n n ℝ) - P).PosSemidef :=
      Matrix.le_iff.mp ((le_smul_one_iff_maxEigenvalue_le hP (maxEigenvalue P)).mpr le_rfl)
    have hzero : star x ⬝ᵥ ((maxEigenvalue P • (1 : Matrix n n ℝ) - P) *ᵥ x) = 0 := by
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hx, mul_one, hval, sub_self]
    have hmul := hpsd.dotProduct_mulVec_zero_iff.mp hzero
    simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hmul; exact hmul.symm
  · rw [heig, dotProduct_smul, hx, smul_eq_mul, mul_one]

/-- Loewner order characterization via largest eigenvalue of the difference: for symmetric `P, B`,
`P ≤ B ↔ maxEigenvalue (P - B) ≤ 0`. -/
theorem le_iff_maxEigenvalue_sub_nonpos {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {P B : Matrix n n ℝ} (hP : P.IsSymm) (hB : B.IsSymm) :
    P ≤ B ↔ maxEigenvalue (P - B) ≤ 0 := by
  have hiff := le_smul_one_iff_maxEigenvalue_le (hP.sub hB) 0
  rw [zero_smul] at hiff; rw [← hiff, Matrix.le_iff, Matrix.le_iff, zero_sub, neg_sub]

@[simp] theorem maxEigenvalue_zero {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n] :
    maxEigenvalue (0 : Matrix n n ℝ) = 0 := by
  obtain ⟨x, _, hval⟩ := exists_unit_dotProduct_mulVec_eq_maxEigenvalue (0 : Matrix n n ℝ)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact le_antisymm (by rw [← hval]; simp) <| by
    simpa using dotProduct_mulVec_le_maxEigenvalue (P := (0 : Matrix n n ℝ))
      (x := Pi.single i₀ 1) (by simp)

@[simp] theorem maxEigenvalue_one {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n] :
    maxEigenvalue (1 : Matrix n n ℝ) = 1 := by
  obtain ⟨x, hx, hval⟩ := exists_unit_dotProduct_mulVec_eq_maxEigenvalue (1 : Matrix n n ℝ)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact le_antisymm (by rw [← hval, one_mulVec, hx]) <| by
    simpa using dotProduct_mulVec_le_maxEigenvalue (P := (1 : Matrix n n ℝ))
      (x := Pi.single i₀ 1) (by simp)

@[simp] theorem minEigenvalue_zero {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n] :
    minEigenvalue (0 : Matrix n n ℝ) = 0 := by
  obtain ⟨x, _, hval⟩ := exists_unit_dotProduct_mulVec_eq_minEigenvalue (0 : Matrix n n ℝ)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine le_antisymm ?_ (by rw [← hval]; simp)
  simpa using minEigenvalue_le_dotProduct_mulVec (P := (0 : Matrix n n ℝ))
    (x := Pi.single i₀ 1) (by simp)

@[simp] theorem minEigenvalue_one {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n] :
    minEigenvalue (1 : Matrix n n ℝ) = 1 := by
  obtain ⟨x, hx, hval⟩ := exists_unit_dotProduct_mulVec_eq_minEigenvalue (1 : Matrix n n ℝ)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine le_antisymm ?_ (by rw [← hval, one_mulVec, hx])
  simpa using minEigenvalue_le_dotProduct_mulVec (P := (1 : Matrix n n ℝ))
    (x := Pi.single i₀ 1) (by simp)

/-- **Variational density-matrix characterization of `maxEigenvalue`**: for any real matrix `P`,
$\sup_{X \in \mathrm{densityMatrices}\;n} \mathrm{tr}(P X) = \lambda_{\max}(P)$. -/
theorem iSup_densityMatrices_trace_mul_eq_maxEigenvalue {n : Type*}
    [Fintype n] [Nonempty n] [DecidableEq n] (P : Matrix n n ℝ) :
    (⨆ X : densityMatrices n, (P * X.1).trace) = maxEigenvalue P := by
  obtain ⟨X₀, hX₀⟩ := nonempty_densityMatrices n
  have hne : Nonempty (densityMatrices n) := ⟨⟨X₀, hX₀⟩⟩
  have hle : ∀ X : densityMatrices n, (P * X.1).trace ≤ maxEigenvalue P := by
    intro X
    obtain ⟨lam, v, hlam_nn, hlam_sum, hv_unit, hX_eq⟩ :=
      exists_spectral_convex_comb_of_mem_densityMatrices X.2
    rw [hX_eq, Matrix.mul_sum, trace_sum]
    calc (∑ j : n, (P * (lam j • vecMulVec (v j) (v j))).trace)
        = ∑ j : n, lam j * (v j ⬝ᵥ (P *ᵥ v j)) := Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_vecMulVec]
      _ ≤ ∑ j : n, lam j * maxEigenvalue P :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (dotProduct_mulVec_le_maxEigenvalue (hv_unit j)) (hlam_nn j)
      _ = (∑ j : n, lam j) * maxEigenvalue P := (Finset.sum_mul Finset.univ lam _).symm
      _ = maxEigenvalue P := by rw [hlam_sum, one_mul]
  refine le_antisymm (ciSup_le hle) ?_
  obtain ⟨x, hx, hval⟩ := exists_unit_dotProduct_mulVec_eq_maxEigenvalue P
  have hbdd : BddAbove (Set.range fun X : densityMatrices n ↦ (P * X.1).trace) :=
    ⟨maxEigenvalue P, fun _ ⟨X, hX⟩ ↦ hX ▸ hle X⟩
  have hle_sup : x ⬝ᵥ (P *ᵥ x) ≤ ⨆ X : densityMatrices n, (P * X.1).trace := by
    simpa [trace_mul_vecMulVec] using
      le_ciSup hbdd ⟨vecMulVec x x, vecMulVec_mem_densityMatrices hx⟩
  exact hval ▸ hle_sup

/-- Set-image `sSup` variant of `iSup_densityMatrices_trace_mul_eq_maxEigenvalue`. -/
theorem sSup_densityMatrices_trace_mul_eq_maxEigenvalue {n : Type*}
    [Fintype n] [Nonempty n] [DecidableEq n] (P : Matrix n n ℝ) :
    sSup ((fun X : Matrix n n ℝ ↦ (P * X).trace) '' densityMatrices n) = maxEigenvalue P := by
  rw [← iSup_densityMatrices_trace_mul_eq_maxEigenvalue P, iSup, Set.image_eq_range]

private lemma abs_dotProduct_mulVec_le_sqrt_frob {n : Type*} [Fintype n]
    (Δ : Matrix n n ℝ) (x : n → ℝ) : |x ⬝ᵥ (Δ *ᵥ x)| ≤ Real.sqrt (frobNormSq Δ) * (x ⬝ᵥ x) := by
  have hsq : (x ⬝ᵥ (Δ *ᵥ x)) ^ 2 ≤ frobNormSq Δ * (x ⬝ᵥ x) ^ 2 := by
    have hsum : x ⬝ᵥ (Δ *ᵥ x) = ∑ p : n × n, Δ p.1 p.2 * (x p.1 * x p.2) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hfrob : frobNormSq Δ = ∑ p : n × n, (Δ p.1 p.2) ^ 2 := by
      rw [frobNormSq_eq_sum, Fintype.sum_prod_type]
    have hvec : (x ⬝ᵥ x) ^ 2 = ∑ p : n × n, (x p.1 * x p.2) ^ 2 := by
      simp only [dotProduct, Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, hfrob, hvec]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : n × n ↦ Δ p.1 p.2) (fun p : n × n ↦ x p.1 * x p.2)
  have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hx_nn, ← Real.sqrt_mul (frobNormSq_nonneg Δ)]
  exact Real.sqrt_le_sqrt hsq

private lemma maxEigenvalue_sub_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P Q : Matrix n n ℝ) : maxEigenvalue P - maxEigenvalue Q ≤ Real.sqrt (frobNormSq (P - Q)) := by
  obtain ⟨x, hx, hval⟩ := exists_unit_dotProduct_mulVec_eq_maxEigenvalue P
  have hleQ := (rayleigh_bounds_any Q x).2; rw [hx, mul_one] at hleQ
  have hdiff : maxEigenvalue P - maxEigenvalue Q ≤ x ⬝ᵥ ((P - Q) *ᵥ x) := by
    rw [sub_mulVec, dotProduct_sub, hval]; linarith
  have hcs := abs_dotProduct_mulVec_le_sqrt_frob (P - Q) x; rw [hx, mul_one] at hcs
  exact hdiff.trans ((le_abs_self _).trans hcs)

/-- **Frobenius 1-Lipschitz bound for `maxEigenvalue`**: the largest-eigenvalue functional is
1-Lipschitz with respect to the Frobenius norm on real $n \times n$ matrices. -/
theorem abs_maxEigenvalue_sub_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P Q : Matrix n n ℝ) :
    |maxEigenvalue P - maxEigenvalue Q| ≤ Real.sqrt (∑ i : n, ∑ j : n, (P i j - Q i j) ^ 2) := by
  have hsum : frobNormSq (P - Q) = ∑ i : n, ∑ j : n, (P i j - Q i j) ^ 2 := by
    simp only [frobNormSq_eq_sum, Matrix.sub_apply]
  have hsymm : frobNormSq (Q - P) = frobNormSq (P - Q) := by
    simp only [frobNormSq_eq_sum, Matrix.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hsum]
  exact abs_sub_le_iff.mpr ⟨maxEigenvalue_sub_le P Q, hsymm ▸ maxEigenvalue_sub_le Q P⟩

/-- **Continuity of `maxEigenvalue`**: the largest-eigenvalue functional is globally continuous
(and 1-Lipschitz with respect to the Frobenius norm) on real $n \times n$ matrices. -/
@[fun_prop]
theorem continuous_maxEigenvalue (n : Type*) [Fintype n] [Nonempty n] [DecidableEq n] :
    Continuous (maxEigenvalue (n := n)) := by
  rw [continuous_iff_continuousAt]; intro P
  have hbound : ∀ Q : Matrix n n ℝ,
      |maxEigenvalue Q - maxEigenvalue P| ≤ Real.sqrt (frobNormSq (Q - P)) := fun Q ↦ by
    simpa only [frobNormSq_eq_sum, Matrix.sub_apply] using abs_maxEigenvalue_sub_le Q P
  have htend : Filter.Tendsto (fun Q : Matrix n n ℝ ↦ Real.sqrt (frobNormSq (Q - P)))
      (nhds P) (nhds 0) := by
    have ht := ((Real.continuous_sqrt.comp (continuous_frobNormSq.comp
      (continuous_id.sub (continuous_const (y := P))))).continuousAt (x := P)).tendsto
    simpa [Function.comp_def, Pi.sub_def, frobNormSq_eq_zero_iff.mpr rfl] using ht
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend

/-- Continuity of `maxEigenvalue` restricted to the subspace of real symmetric matrices. -/
@[fun_prop]
theorem continuousOn_maxEigenvalue_isSymm (n : Type*) [Fintype n] [Nonempty n] [DecidableEq n] :
    ContinuousOn (maxEigenvalue (n := n)) {P : Matrix n n ℝ | P.IsSymm} :=
  (continuous_maxEigenvalue n).continuousOn

end DensityMatricesAndEigenvalues
end PaperLib.Optimization
