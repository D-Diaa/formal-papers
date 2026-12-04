module

public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Generalized Bott Towers and Borel–Hirzebruch Cohomology Rings

This module defines generalized Bott towers
$B_h \to B_{h-1} \to \dots \to B_1 \to B_0 = \{\mathrm{pt}\}$ of iterated complex projective space
bundles $B_i = P(\underline{\mathbb{C}} \oplus \xi_i) \to B_{i-1}$ with fiber dimensions
$n_i \ge 1$ and split stage bundles
$\xi_i = \bigoplus_{r=0}^{n_i - 1} \bigotimes_{k < i} \gamma_k^{\otimes (-a^i_{r, k})}$,
together with admissible stage permutations and Borel–Hirzebruch cohomology ring presentations over
an arbitrary commutative ring $R$.

## Main declarations

- `PaperLib.AlgebraicTopology.GeneralizedBottTower`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.IsBottTower`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.IsTrivialTower`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.IsUpperDecoupled`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.trivialGeneralizedBottTower`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.twoStageBottTower`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.truncate`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.associatedMatrixEntry`: tower data, predicates,
  truncation, and associated matrix entries.
- `PaperLib.AlgebraicTopology.GeneralizedBottTower.IsAdmissibleStagePerm`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.permute`: admissible stage permutations.
- `PaperLib.AlgebraicTopology.GeneralizedBottTower.lineBundleRootPoly`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.stageRelationPoly`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.stageChernPoly`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.bottCohomologyIdeal`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.BottCohomologyRing`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.bottHomogeneousSubmodule`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.stageChernClass`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.totalStageChernClass`: Borel–Hirzebruch
  cohomology ring, grading, and Chern classes.
- `PaperLib.AlgebraicTopology.IsGradedRingEquiv`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.IsRingTrivial`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.IsQTrivial`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.IsZTrivial`: graded ring isomorphisms and
  triviality.
-/

public section

namespace PaperLib.AlgebraicTopology

/-- An $h$-stage generalized Bott tower $B_h \to B_{h-1} \to \dots \to B_0 = \{\mathrm{pt}\}$,
encoded by the complex projective fiber dimensions $n_i > 0$ and the strictly lower-triangular
integer twisting exponents $a^i_{r, k}$ ($0 \le i < h$, $0 \le r < n_i$, $0 \le k < h$). -/
@[ext]
structure GeneralizedBottTower (h : ℕ) where
  /-- Complex projective fiber dimension $n_i$ at stage $i \in \mathrm{Fin}\,h$. -/
  fiberDim : Fin h → ℕ
  /-- Positivity $n_i > 0$ of every projective fiber dimension. -/
  fiberDim_pos : ∀ i : Fin h, 0 < fiberDim i
  /-- Twisting exponent $a^i_{r, k} \in \mathbb{Z}$ for the $r$-th line bundle summand of
  $\xi_i$ with respect to stage $k$. -/
  exponent : ∀ (i : Fin h), Fin (fiberDim i) → Fin h → ℤ
  /-- Strict lower-triangularity: $a^i_{r, k} = 0$ whenever $i \le k$. -/
  exponent_eq_zero_of_ge : ∀ (i : Fin h) (r : Fin (fiberDim i)) (k : Fin h),
    i ≤ k → exponent i r k = 0

/-- A ring isomorphism $\Phi : A \simeq+* B$ is graded with respect to families of homogeneous
pieces $G_1 : \mathbb{N} \to \mathrm{Set}\,A$ and $G_2 : \mathbb{N} \to \mathrm{Set}\,B$ if
$\Phi(x) \in G_2(d) \iff x \in G_1(d)$ for all degrees $d$ and elements $x$. -/
@[expose] def IsGradedRingEquiv {A B : Type*} [Ring A] [Ring B]
    (G₁ : ℕ → Set A) (G₂ : ℕ → Set B) (Φ : A ≃+* B) : Prop :=
  ∀ d x, Φ x ∈ G₂ d ↔ x ∈ G₁ d

theorem isGradedRingEquiv_def {A B : Type*} [Ring A] [Ring B]
    {G₁ : ℕ → Set A} {G₂ : ℕ → Set B} {Φ : A ≃+* B} :
    IsGradedRingEquiv G₁ G₂ Φ ↔ ∀ d x, Φ x ∈ G₂ d ↔ x ∈ G₁ d :=
  Iff.rfl

/-- A ring isomorphism is graded if and only if both it and its inverse preserve every homogeneous
piece. -/
theorem isGradedRingEquiv_iff {A B : Type*} [Ring A] [Ring B]
    {G₁ : ℕ → Set A} {G₂ : ℕ → Set B} {Φ : A ≃+* B} :
    IsGradedRingEquiv G₁ G₂ Φ ↔
      (∀ d x, x ∈ G₁ d → Φ x ∈ G₂ d) ∧ (∀ d y, y ∈ G₂ d → Φ.symm y ∈ G₁ d) := by
  refine ⟨fun h ↦ ⟨fun d x hx ↦ (h d x).mpr hx, fun d y hy ↦ ?_⟩, fun ⟨hf, hb⟩ d x ↦
    ⟨fun hx ↦ by simpa using hb d (Φ x) hx, hf d x⟩⟩
  have h' := h d (Φ.symm y)
  rw [RingEquiv.apply_symm_apply] at h'
  exact h'.mp hy

/-- The identity ring equivalence is graded for any grading family. -/
theorem IsGradedRingEquiv.refl {A : Type*} [Ring A] (G : ℕ → Set A) :
    IsGradedRingEquiv G G (RingEquiv.refl A) :=
  fun _ _ ↦ Iff.rfl

/-- The inverse of a graded ring isomorphism is graded. -/
theorem IsGradedRingEquiv.symm {A B : Type*} [Ring A] [Ring B]
    {G₁ : ℕ → Set A} {G₂ : ℕ → Set B} {Φ : A ≃+* B}
    (hΦ : IsGradedRingEquiv G₁ G₂ Φ) : IsGradedRingEquiv G₂ G₁ Φ.symm := fun d y ↦ by
  have h := hΦ d (Φ.symm y)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

/-- Composition of graded ring isomorphisms is graded. -/
theorem IsGradedRingEquiv.trans {A B C : Type*} [Ring A] [Ring B] [Ring C]
    {G₁ : ℕ → Set A} {G₂ : ℕ → Set B} {G₃ : ℕ → Set C}
    {Φ : A ≃+* B} {Ψ : B ≃+* C}
    (hΦ : IsGradedRingEquiv G₁ G₂ Φ) (hΨ : IsGradedRingEquiv G₂ G₃ Ψ) :
    IsGradedRingEquiv G₁ G₃ (Φ.trans Ψ) :=
  fun d x ↦ (hΨ d (Φ x)).trans (hΦ d x)

namespace GeneralizedBottTower

section BasicStructure

variable {h : ℕ}

/-- A generalized Bott tower is a (classical) Bott tower when every projective fiber has complex
dimension $n_i = 1$ (iterated $\mathbb{C}P^1$-bundles). -/
@[expose] def IsBottTower (B : GeneralizedBottTower h) : Prop :=
  ∀ i : Fin h, B.fiberDim i = 1

theorem isBottTower_def {B : GeneralizedBottTower h} :
    B.IsBottTower ↔ ∀ i : Fin h, B.fiberDim i = 1 :=
  Iff.rfl

/-- A generalized Bott tower is a trivial bundle tower (a product of complex projective spaces)
when all twisting exponents vanish. -/
@[expose] def IsTrivialTower (B : GeneralizedBottTower h) : Prop :=
  ∀ (i : Fin h) (r : Fin (B.fiberDim i)) (k : Fin h), B.exponent i r k = 0

theorem isTrivialTower_def {B : GeneralizedBottTower h} :
    B.IsTrivialTower ↔ ∀ (i : Fin h) (r : Fin (B.fiberDim i)) (k : Fin h), B.exponent i r k = 0 :=
  Iff.rfl

/-- A generalized Bott tower is upper-decoupled from stage $r$ onwards when every exponent
$a^i_{j, k}$ with $r \le i$ and $r \le k$ vanishes. -/
@[expose] def IsUpperDecoupled (B : GeneralizedBottTower h) (r : ℕ) : Prop :=
  ∀ (i : Fin h) (j : Fin (B.fiberDim i)) (k : Fin h),
    r ≤ i.val → r ≤ k.val → B.exponent i j k = 0

theorem isUpperDecoupled_def {B : GeneralizedBottTower h} {r : ℕ} :
    B.IsUpperDecoupled r ↔
      ∀ (i : Fin h) (j : Fin (B.fiberDim i)) (k : Fin h),
        r ≤ i.val → r ≤ k.val → B.exponent i j k = 0 :=
  Iff.rfl

/-- The trivial generalized Bott tower $\prod_{i=0}^{h-1} \mathbb{C}P^{n_i}$ with prescribed
positive fiber dimensions $n_i > 0$ and all twisting exponents equal to $0$. -/
@[expose] def trivialGeneralizedBottTower (n : Fin h → ℕ) (hn : ∀ i : Fin h, 0 < n i) :
    GeneralizedBottTower h where
  fiberDim := n
  fiberDim_pos := hn
  exponent := fun _ _ _ ↦ 0
  exponent_eq_zero_of_ge := fun _ _ _ _ ↦ rfl

@[simp, grind =]
lemma trivialGeneralizedBottTower_fiberDim (n : Fin h → ℕ) (hn : ∀ i : Fin h, 0 < n i) :
    (trivialGeneralizedBottTower n hn).fiberDim = n := rfl

@[simp, grind =]
lemma trivialGeneralizedBottTower_exponent (n : Fin h → ℕ) (hn : ∀ i : Fin h, 0 < n i)
    (i : Fin h) (r : Fin (n i)) (k : Fin h) :
    (trivialGeneralizedBottTower n hn).exponent i r k = 0 := rfl

/-- The trivial generalized Bott tower satisfies `IsTrivialTower`. -/
@[simp]
theorem isTrivialTower_trivialGeneralizedBottTower (n : Fin h → ℕ) (hn : ∀ i : Fin h, 0 < n i) :
    (trivialGeneralizedBottTower n hn).IsTrivialTower :=
  fun _ _ _ ↦ rfl

/-- Every trivial generalized Bott tower equals `trivialGeneralizedBottTower` with its fiber
dimensions. -/
theorem eq_trivialGeneralizedBottTower_of_isTrivialTower {B : GeneralizedBottTower h}
    (hB : B.IsTrivialTower) :
    B = trivialGeneralizedBottTower B.fiberDim B.fiberDim_pos := by
  refine GeneralizedBottTower.ext rfl (heq_of_eq ?_)
  funext i r k
  exact hB i r k

/-- A $2$-stage generalized Bott tower $P(\underline{\mathbb{C}} \oplus \bigoplus_r
\gamma_0^{\otimes (-a_r)}) \to \mathbb{C}P^{n_0}$ with fiber dimensions $n_0, n_1 > 0$ and
twisting vector $a : \mathrm{Fin}\,n_1 \to \mathbb{Z}$. -/
@[expose] def twoStageBottTower (n₀ n₁ : ℕ) (h₀ : 0 < n₀) (h₁ : 0 < n₁)
    (a : Fin n₁ → ℤ) : GeneralizedBottTower 2 where
  fiberDim := fun i ↦ if i = 0 then n₀ else n₁
  fiberDim_pos := fun i ↦ by fin_cases i <;> assumption
  exponent := fun i ↦
    match i with
    | ⟨0, _⟩ => fun _ _ ↦ 0
    | ⟨1, _⟩ => fun r k ↦ if k = 0 then a r else 0
  exponent_eq_zero_of_ge := fun i r k hik ↦ by
    fin_cases i <;> fin_cases k
    · rfl
    · rfl
    · exact absurd hik (by decide)
    · rfl

@[simp, grind =]
lemma twoStageBottTower_fiberDim_zero (n₀ n₁ : ℕ) (h₀ : 0 < n₀) (h₁ : 0 < n₁)
    (a : Fin n₁ → ℤ) : (twoStageBottTower n₀ n₁ h₀ h₁ a).fiberDim 0 = n₀ := rfl

@[simp, grind =]
lemma twoStageBottTower_fiberDim_one (n₀ n₁ : ℕ) (h₀ : 0 < n₀) (h₁ : 0 < n₁)
    (a : Fin n₁ → ℤ) : (twoStageBottTower n₀ n₁ h₀ h₁ a).fiberDim 1 = n₁ := rfl

@[simp, grind =]
lemma twoStageBottTower_exponent_zero (n₀ n₁ : ℕ) (h₀ : 0 < n₀) (h₁ : 0 < n₁)
    (a : Fin n₁ → ℤ) (r : Fin n₀) (k : Fin 2) :
    (twoStageBottTower n₀ n₁ h₀ h₁ a).exponent 0 r k = 0 := rfl

@[simp, grind =]
lemma twoStageBottTower_exponent_one_zero (n₀ n₁ : ℕ) (h₀ : 0 < n₀) (h₁ : 0 < n₁)
    (a : Fin n₁ → ℤ) (r : Fin n₁) :
    (twoStageBottTower n₀ n₁ h₀ h₁ a).exponent 1 r 0 = a r := rfl

@[simp, grind =]
lemma twoStageBottTower_exponent_one_one (n₀ n₁ : ℕ) (h₀ : 0 < n₀) (h₁ : 0 < n₁)
    (a : Fin n₁ → ℤ) (r : Fin n₁) :
    (twoStageBottTower n₀ n₁ h₀ h₁ a).exponent 1 r 1 = 0 := rfl

/-- The $m$-stage truncation $B_m$ ($m \le h$) of an $h$-stage generalized Bott tower $B_h$. -/
@[expose] def truncate (B : GeneralizedBottTower h) (m : ℕ) (hm : m ≤ h) :
    GeneralizedBottTower m where
  fiberDim := fun i ↦ B.fiberDim (Fin.castLE hm i)
  fiberDim_pos := fun i ↦ B.fiberDim_pos (Fin.castLE hm i)
  exponent := fun i r k ↦ B.exponent (Fin.castLE hm i) r (Fin.castLE hm k)
  exponent_eq_zero_of_ge := fun i r k hik ↦
    B.exponent_eq_zero_of_ge (Fin.castLE hm i) r (Fin.castLE hm k) hik

@[simp, grind =]
lemma truncate_fiberDim (B : GeneralizedBottTower h) (m : ℕ) (hm : m ≤ h) (i : Fin m) :
    (B.truncate m hm).fiberDim i = B.fiberDim (Fin.castLE hm i) := rfl

@[simp, grind =]
lemma truncate_exponent (B : GeneralizedBottTower h) (m : ℕ) (hm : m ≤ h)
    (i : Fin m) (r : Fin (B.fiberDim (Fin.castLE hm i))) (k : Fin m) :
    (B.truncate m hm).exponent i r k = B.exponent (Fin.castLE hm i) r (Fin.castLE hm k) := rfl

@[simp, grind =]
lemma truncate_self (B : GeneralizedBottTower h) : B.truncate h le_rfl = B := rfl

@[simp, grind =]
lemma truncate_truncate (B : GeneralizedBottTower h) {m₁ m₂ : ℕ}
    (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ h) :
    (B.truncate m₂ h₂).truncate m₁ h₁₂ = B.truncate m₁ (h₁₂.trans h₂) := rfl

/-- Truncating a Bott tower yields a Bott tower. -/
theorem isBottTower_truncate {B : GeneralizedBottTower h} (hB : B.IsBottTower)
    (m : ℕ) (hm : m ≤ h) : (B.truncate m hm).IsBottTower :=
  fun i ↦ hB (Fin.castLE hm i)

/-- Truncating a trivial generalized Bott tower yields a trivial generalized Bott tower. -/
theorem isTrivialTower_truncate {B : GeneralizedBottTower h} (hB : B.IsTrivialTower)
    (m : ℕ) (hm : m ≤ h) : (B.truncate m hm).IsTrivialTower :=
  fun i r k ↦ hB (Fin.castLE hm i) r (Fin.castLE hm k)

/-- The entry at stage $i$, summand $r$, and column $k$ of the associated block-lower-triangular
vector matrix of $B_h$: equal to $1$ on the diagonal $k = i$, to $a^i_{r, k}$ for $k < i$, and to
$0$ for $i < k$. -/
@[expose] def associatedMatrixEntry (B : GeneralizedBottTower h) (i : Fin h)
    (r : Fin (B.fiberDim i)) (k : Fin h) : ℤ :=
  if k = i then 1 else B.exponent i r k

theorem associatedMatrixEntry_def (B : GeneralizedBottTower h) (i : Fin h)
    (r : Fin (B.fiberDim i)) (k : Fin h) :
    B.associatedMatrixEntry i r k = if k = i then 1 else B.exponent i r k :=
  rfl

@[simp, grind =]
lemma associatedMatrixEntry_self (B : GeneralizedBottTower h) (i : Fin h)
    (r : Fin (B.fiberDim i)) : B.associatedMatrixEntry i r i = 1 := by
  simp [associatedMatrixEntry_def]

@[simp, grind =]
lemma associatedMatrixEntry_of_lt (B : GeneralizedBottTower h) {i k : Fin h}
    (r : Fin (B.fiberDim i)) (hki : k < i) :
    B.associatedMatrixEntry i r k = B.exponent i r k := by
  simp [associatedMatrixEntry_def, ne_of_lt hki]

@[simp, grind =]
lemma associatedMatrixEntry_of_gt (B : GeneralizedBottTower h) {i k : Fin h}
    (r : Fin (B.fiberDim i)) (hik : i < k) :
    B.associatedMatrixEntry i r k = 0 := by
  simp [associatedMatrixEntry_def, ne_of_gt hik, B.exponent_eq_zero_of_ge i r k (le_of_lt hik)]

/-- Off-diagonal entries of `associatedMatrixEntry` agree with the twisting exponents. -/
lemma associatedMatrixEntry_of_ne (B : GeneralizedBottTower h) {i k : Fin h}
    (r : Fin (B.fiberDim i)) (hki : k ≠ i) :
    B.associatedMatrixEntry i r k = B.exponent i r k := by
  simp [associatedMatrixEntry_def, hki]

end BasicStructure

section AdmissibleStagePerm

variable {h : ℕ}

/-- A permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,h)$ is admissible for a generalized Bott
tower $B$ if reindexing stages by $\sigma$ preserves strict lower-triangularity of the twisting
exponents: $a^{\sigma(i)}_{r, \sigma(k)} = 0$ whenever $i \le k$. -/
@[expose] def IsAdmissibleStagePerm (B : GeneralizedBottTower h) (σ : Equiv.Perm (Fin h)) : Prop :=
  ∀ (i : Fin h) (r : Fin (B.fiberDim (σ i))) (k : Fin h),
    i ≤ k → B.exponent (σ i) r (σ k) = 0

theorem isAdmissibleStagePerm_def {B : GeneralizedBottTower h} {σ : Equiv.Perm (Fin h)} :
    B.IsAdmissibleStagePerm σ ↔
      ∀ (i : Fin h) (r : Fin (B.fiberDim (σ i))) (k : Fin h),
        i ≤ k → B.exponent (σ i) r (σ k) = 0 :=
  Iff.rfl

/-- The generalized Bott tower obtained from $B$ by reindexing stages along an admissible
permutation $\sigma$. -/
@[expose] def permute (B : GeneralizedBottTower h) (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) : GeneralizedBottTower h where
  fiberDim := fun i ↦ B.fiberDim (σ i)
  fiberDim_pos := fun i ↦ B.fiberDim_pos (σ i)
  exponent := fun i r k ↦ B.exponent (σ i) r (σ k)
  exponent_eq_zero_of_ge := hσ

@[simp, grind =]
lemma permute_fiberDim (B : GeneralizedBottTower h) (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) (i : Fin h) :
    (B.permute σ hσ).fiberDim i = B.fiberDim (σ i) := rfl

@[simp, grind =]
lemma permute_exponent (B : GeneralizedBottTower h) (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) (i : Fin h) (r : Fin (B.fiberDim (σ i))) (k : Fin h) :
    (B.permute σ hσ).exponent i r k = B.exponent (σ i) r (σ k) := rfl

/-- The identity permutation is always admissible for any generalized Bott tower. -/
theorem isAdmissibleStagePerm_refl (B : GeneralizedBottTower h) :
    B.IsAdmissibleStagePerm (Equiv.refl (Fin h)) :=
  fun i r k hik ↦ B.exponent_eq_zero_of_ge i r k hik

/-- Every permutation is admissible for a trivial generalized Bott tower. -/
theorem isAdmissibleStagePerm_trivialGeneralizedBottTower (n : Fin h → ℕ)
    (hn : ∀ i : Fin h, 0 < n i) (σ : Equiv.Perm (Fin h)) :
    (trivialGeneralizedBottTower n hn).IsAdmissibleStagePerm σ :=
  fun _ _ _ _ ↦ rfl

/-- Permuting a trivial generalized Bott tower yields the trivial tower with permuted fiber
dimensions. -/
@[simp]
theorem permute_trivialGeneralizedBottTower (n : Fin h → ℕ) (hn : ∀ i : Fin h, 0 < n i)
    (σ : Equiv.Perm (Fin h)) :
    (trivialGeneralizedBottTower n hn).permute σ
        (isAdmissibleStagePerm_trivialGeneralizedBottTower n hn σ) =
      trivialGeneralizedBottTower (fun i ↦ n (σ i)) (fun i ↦ hn (σ i)) :=
  rfl

/-- An adjacent transposition swapping stages $m$ and $m + 1$ is admissible whenever stage $m + 1$
has zero twisting exponents with respect to stage $m$. -/
theorem isAdmissibleStagePerm_swap_succ (B : GeneralizedBottTower h) {m : ℕ} (hm : m + 1 < h)
    (hzero : ∀ r : Fin (B.fiberDim ⟨m + 1, hm⟩),
      B.exponent ⟨m + 1, hm⟩ r ⟨m, Nat.lt_of_succ_lt hm⟩ = 0) :
    B.IsAdmissibleStagePerm (Equiv.swap (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin h) ⟨m + 1, hm⟩) := by
  let a : Fin h := ⟨m, Nat.lt_of_succ_lt hm⟩
  let b : Fin h := ⟨m + 1, hm⟩
  let σ : Equiv.Perm (Fin h) := Equiv.swap a b
  have hval : ∀ x : Fin h,
      (σ x).val = if x.val = m then m + 1 else if x.val = m + 1 then m else x.val := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [σ, a, b]
    · by_cases hxb : x = b
      · subst hxb; simp [σ, a, b]
      · have hm1 : x.val ≠ m := fun heq ↦ hxa (Fin.ext heq)
        have hm2 : x.val ≠ m + 1 := fun heq ↦ hxb (Fin.ext heq)
        simp [σ, Equiv.swap_apply_of_ne_of_ne hxa hxb, hm1, hm2]
  intro i r k hik
  by_cases hσ : σ i ≤ σ k
  · exact B.exponent_eq_zero_of_ge (σ i) r (σ k) hσ
  · have hlt : (σ k).val < (σ i).val := not_le.mp hσ
    have hik' : i.val ≤ k.val := hik
    rw [hval i, hval k] at hlt
    have hpair : i = a ∧ k = b := by
      split_ifs at hlt <;>
        first | omega | exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rcases hpair with ⟨rfl, rfl⟩
    have hσa : σ a = b := Equiv.swap_apply_left a b
    have hσb : σ b = a := Equiv.swap_apply_right a b
    have hcast : ∀ r' : Fin (B.fiberDim (σ a)), B.exponent (σ a) r' (σ b) = 0 := by
      rw [hσa, hσb]; exact hzero
    exact hcast r

/-- The inverse of an admissible stage permutation $\sigma$ is admissible for the permuted tower
`B.permute σ hσ`. -/
theorem isAdmissibleStagePerm_symm (B : GeneralizedBottTower h) (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) :
    (B.permute σ hσ).IsAdmissibleStagePerm σ.symm := fun i r k hik ↦
  B.exponent_eq_zero_of_ge (σ (σ.symm i)) r (σ (σ.symm k)) (by simpa using hik)

/-- Permuting by the identity permutation leaves a generalized Bott tower unchanged. -/
@[simp, grind =]
theorem permute_refl (B : GeneralizedBottTower h) :
    B.permute (Equiv.refl (Fin h)) B.isAdmissibleStagePerm_refl = B := rfl

/-- Permuting by an admissible permutation $\sigma$ and then by $\sigma^{-1}$ recovers the
original generalized Bott tower. -/
@[simp, grind =]
theorem permute_symm_permute (B : GeneralizedBottTower h) (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) :
    (B.permute σ hσ).permute σ.symm (B.isAdmissibleStagePerm_symm σ hσ) = B := by
  refine GeneralizedBottTower.ext (funext fun i ↦ by simp) ?_
  refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
  subst hi
  refine Function.hfunext (by simp) fun r₁ r₂ hr ↦ ?_
  refine Function.hfunext rfl fun k₁ k₂ hk ↦ ?_
  subst hk
  revert r₁ hr
  change ∀ (r₁ : Fin (B.fiberDim (σ (σ.symm i₁)))),
    r₁ ≍ r₂ → B.exponent (σ (σ.symm i₁)) r₁ (σ (σ.symm k₁)) ≍ B.exponent i₁ r₂ k₁
  rw [Equiv.apply_symm_apply σ i₁, Equiv.apply_symm_apply σ k₁]
  rintro r₁ rfl
  rfl

end AdmissibleStagePerm

section CohomologyPresentation

variable {h : ℕ}

section Polynomials

variable (B : GeneralizedBottTower h) (R : Type*) [CommRing R]

/-- Linear Chern root polynomial $\sum_{k=0}^{h-1} a^i_{r, k} X_k \in R[X_0, \dots, X_{h-1}]$
associated to the $r$-th line bundle summand of $\xi_i$. -/
noncomputable def lineBundleRootPoly (i : Fin h) (r : Fin (B.fiberDim i)) :
    MvPolynomial (Fin h) R :=
  ∑ k : Fin h, (B.exponent i r k : R) • MvPolynomial.X k

theorem lineBundleRootPoly_def (i : Fin h) (r : Fin (B.fiberDim i)) :
    B.lineBundleRootPoly R i r = ∑ k : Fin h, (B.exponent i r k : R) • MvPolynomial.X k := by
  rfl

/-- Because $a^i_{r, k} = 0$ for $k \ge i$, `lineBundleRootPoly` depends only on variables
$X_k$ with $k < i$. -/
theorem lineBundleRootPoly_eq_sum_lt (i : Fin h) (r : Fin (B.fiberDim i)) :
    B.lineBundleRootPoly R i r =
      ∑ k : Fin i.val,
        (B.exponent i r (Fin.castLE i.isLt.le k) : R) •
          MvPolynomial.X (Fin.castLE i.isLt.le k) := by
  rw [lineBundleRootPoly_def,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin h ↦ k < i)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin h ↦ ¬ k < i),
      (B.exponent i r k : R) • (MvPolynomial.X k : MvPolynomial (Fin h) R) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [B.exponent_eq_zero_of_ge i r k (not_lt.mp (Finset.mem_filter.mp hk).2), Int.cast_zero,
        zero_smul]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (k : Fin i.val) _ ↦ Fin.castLE i.isLt.le k)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun a _ b _ hab ↦ Fin.castLE_injective i.isLt.le hab)
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Every line bundle root polynomial is homogeneous of degree $1$. -/
theorem isHomogeneous_lineBundleRootPoly (i : Fin h) (r : Fin (B.fiberDim i)) :
    (B.lineBundleRootPoly R i r).IsHomogeneous 1 := by
  rw [lineBundleRootPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact (MvPolynomial.isHomogeneous_X R k).C_mul _

/-- The $i$-th Borel–Hirzebruch defining relation polynomial
$X_i \prod_{r=0}^{n_i - 1} (X_i + \sum_k a^i_{r, k} X_k) \in R[X_0, \dots, X_{h-1}]$. -/
noncomputable def stageRelationPoly (i : Fin h) : MvPolynomial (Fin h) R :=
  MvPolynomial.X i * ∏ r : Fin (B.fiberDim i), (MvPolynomial.X i + B.lineBundleRootPoly R i r)

theorem stageRelationPoly_def (i : Fin h) :
    B.stageRelationPoly R i =
      MvPolynomial.X i *
        ∏ r : Fin (B.fiberDim i), (MvPolynomial.X i + B.lineBundleRootPoly R i r) := by
  rfl

/-- The $k$-th elementary symmetric polynomial in the line bundle roots of $\xi_i$, representing
the $k$-th Chern class $c_k(\xi_i)$ in $R[X_0, \dots, X_{h-1}]$. -/
noncomputable def stageChernPoly (i : Fin h) (k : ℕ) : MvPolynomial (Fin h) R :=
  ∑ s ∈ (Finset.univ : Finset (Fin (B.fiberDim i))).powersetCard k,
    ∏ r ∈ s, B.lineBundleRootPoly R i r

theorem stageChernPoly_def (i : Fin h) (k : ℕ) :
    B.stageChernPoly R i k =
      ∑ s ∈ (Finset.univ : Finset (Fin (B.fiberDim i))).powersetCard k,
        ∏ r ∈ s, B.lineBundleRootPoly R i r := by
  rfl

@[simp, grind =]
lemma stageChernPoly_zero (i : Fin h) : B.stageChernPoly R i 0 = 1 := by
  simp [stageChernPoly_def]

/-- The first stage Chern polynomial equals the sum of the line bundle root polynomials. -/
theorem stageChernPoly_one (i : Fin h) :
    B.stageChernPoly R i 1 = ∑ r : Fin (B.fiberDim i), B.lineBundleRootPoly R i r := by
  rw [stageChernPoly_def, Finset.powersetCard_one, Finset.sum_map]; simp

@[simp, grind =]
lemma stageChernPoly_eq_zero_of_gt (i : Fin h) {k : ℕ} (hk : B.fiberDim i < k) :
    B.stageChernPoly R i k = 0 := by
  rw [stageChernPoly_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- The $k$-th stage Chern polynomial is homogeneous of degree $k$. -/
theorem isHomogeneous_stageChernPoly (i : Fin h) (k : ℕ) :
    (B.stageChernPoly R i k).IsHomogeneous k := by
  rw [stageChernPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hprod : (∏ r ∈ s, B.lineBundleRootPoly R i r).IsHomogeneous (∑ _r ∈ s, 1) :=
    MvPolynomial.IsHomogeneous.prod s (fun r ↦ B.lineBundleRootPoly R i r) (fun _ ↦ 1)
      fun r _ ↦ B.isHomogeneous_lineBundleRootPoly R i r
  simpa [(Finset.mem_powersetCard.mp hs).2] using hprod

/-- The $i$-th defining relation polynomial is homogeneous of degree $n_i + 1$. -/
theorem isHomogeneous_stageRelationPoly (i : Fin h) :
    (B.stageRelationPoly R i).IsHomogeneous (B.fiberDim i + 1) := by
  rw [stageRelationPoly_def]
  have hprod : (∏ r : Fin (B.fiberDim i),
      (MvPolynomial.X i + B.lineBundleRootPoly R i r)).IsHomogeneous
      (∑ _r : Fin (B.fiberDim i), 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ (fun _ ↦ 1) fun r _ ↦
      (MvPolynomial.isHomogeneous_X R i).add (B.isHomogeneous_lineBundleRootPoly R i r)
  have hdeg : 1 + ∑ _r : Fin (B.fiberDim i), 1 = B.fiberDim i + 1 := by simp [Nat.add_comm]
  rw [← hdeg]
  exact (MvPolynomial.isHomogeneous_X R i).mul hprod

end Polynomials

@[simp]
lemma lineBundleRootPoly_trivialGeneralizedBottTower (R : Type*) [CommRing R]
    (n : Fin h → ℕ) (hn : ∀ i : Fin h, 0 < n i) (i : Fin h) (r : Fin (n i)) :
    (trivialGeneralizedBottTower n hn).lineBundleRootPoly R i r = 0 := by
  dsimp only [lineBundleRootPoly]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [trivialGeneralizedBottTower]

/-- For the trivial generalized Bott tower, the $i$-th defining relation is $X_i^{n_i + 1}$. -/
@[simp]
theorem stageRelationPoly_trivialGeneralizedBottTower (R : Type*) [CommRing R]
    (n : Fin h → ℕ) (hn : ∀ i : Fin h, 0 < n i) (i : Fin h) :
    (trivialGeneralizedBottTower n hn).stageRelationPoly R i = MvPolynomial.X i ^ (n i + 1) := by
  rw [stageRelationPoly_def]
  change MvPolynomial.X i *
      ∏ r : Fin (n i),
        (MvPolynomial.X i + (trivialGeneralizedBottTower n hn).lineBundleRootPoly R i r) = _
  simp only [lineBundleRootPoly_trivialGeneralizedBottTower, add_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_succ']

/-- For a trivial generalized Bott tower, all positive-degree stage Chern polynomials vanish. -/
theorem stageChernPoly_eq_zero_of_isTrivialTower {B : GeneralizedBottTower h}
    (hB : B.IsTrivialTower) (R : Type*) [CommRing R] (i : Fin h) {k : ℕ} (hk : 0 < k) :
    B.stageChernPoly R i k = 0 := by
  rw [stageChernPoly_def]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  obtain ⟨r, hr⟩ := Finset.card_pos.mp ((Finset.mem_powersetCard.mp hs).2.symm ▸ hk)
  refine Finset.prod_eq_zero hr ?_
  rw [lineBundleRootPoly_def]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [hB i r m, Int.cast_zero, zero_smul]

/-- Elementary-symmetric expansion of $\prod_{r \in u} (x + f(r))$ over a commutative ring. -/
private lemma prod_add_eq_sum_powersetCard {ι S : Type*} [CommRing S] (u : Finset ι)
    (x : S) (f : ι → S) :
    ∏ r ∈ u, (x + f r) =
      ∑ k ∈ Finset.range (u.card + 1),
        (∑ s ∈ u.powersetCard k, ∏ r ∈ s, f r) * x ^ (u.card - k) := by
  classical
  simp_rw [add_comm x]
  rw [Finset.prod_add]
  have hpow : u.powerset =
      (Finset.range (u.card + 1)).biUnion (fun k ↦ u.powersetCard k) := by
    ext s
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun hsu ↦ ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_card hsu), hsu, rfl⟩,
      fun ⟨_, _, hsu, _⟩ ↦ hsu⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (u.card + 1)) : Set ℕ)
      (fun k ↦ u.powersetCard k) := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
      hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  rw [hpow, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rcases Finset.mem_powersetCard.mp hs with ⟨hsu, hcard⟩
  rw [Finset.prod_const, Finset.card_sdiff_of_subset hsu, hcard]

section QuotientRing

variable (B : GeneralizedBottTower h) (R : Type*) [CommRing R]

/-- Chern-class expansion of the $i$-th defining relation polynomial:
$X_i \prod_{r=0}^{n_i - 1} (X_i + \ell_{i, r}) = \sum_{k=0}^{n_i} c_k(\xi_i) X_i^{n_i + 1 - k}$. -/
theorem stageRelationPoly_eq_sum_stageChernPoly (i : Fin h) :
    B.stageRelationPoly R i =
      ∑ k ∈ Finset.range (B.fiberDim i + 1),
        B.stageChernPoly R i k * MvPolynomial.X i ^ (B.fiberDim i + 1 - k) := by
  rw [stageRelationPoly_def,
    prod_add_eq_sum_powersetCard Finset.univ (MvPolynomial.X i) (B.lineBundleRootPoly R i)]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ B.fiberDim i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [stageChernPoly_def, ← mul_assoc, mul_comm (MvPolynomial.X i), mul_assoc,
    ← pow_succ', Nat.succ_sub hle]

/-- Monic Chern-class expansion separating $X_i^{n_i + 1}$ from the lower terms
$\sum_{k=1}^{n_i} c_k(\xi_i) X_i^{n_i + 1 - k}$. -/
theorem stageRelationPoly_eq_pow_add_sum_Icc (i : Fin h) :
    B.stageRelationPoly R i =
      MvPolynomial.X i ^ (B.fiberDim i + 1) +
        ∑ k ∈ Finset.Icc 1 (B.fiberDim i),
          B.stageChernPoly R i k * MvPolynomial.X i ^ (B.fiberDim i + 1 - k) := by
  have hIco : Finset.Ico 1 (B.fiberDim i + 1) = Finset.Icc 1 (B.fiberDim i) := by ext k; simp
  rw [stageRelationPoly_eq_sum_stageChernPoly, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
    stageChernPoly_zero, one_mul, Nat.sub_zero, hIco]

/-- The Borel–Hirzebruch cohomology ideal in $R[X_0, \dots, X_{h-1}]$, generated by the stage
relation polynomials `stageRelationPoly R i` ($i \in \mathrm{Fin}\,h$). -/
@[expose] noncomputable def bottCohomologyIdeal : Ideal (MvPolynomial (Fin h) R) :=
  Ideal.span (Set.range (B.stageRelationPoly R))

theorem bottCohomologyIdeal_def :
    B.bottCohomologyIdeal R = Ideal.span (Set.range (B.stageRelationPoly R)) := by rfl

/-- Each stage relation polynomial belongs to the Borel–Hirzebruch cohomology ideal. -/
theorem stageRelationPoly_mem_bottCohomologyIdeal (i : Fin h) :
    B.stageRelationPoly R i ∈ B.bottCohomologyIdeal R :=
  Ideal.subset_span ⟨i, rfl⟩

/-- The Borel–Hirzebruch cohomology ring $H^*(B_h; R) = R[X_0, \dots, X_{h-1}] / I(B_h)$ of a
generalized Bott tower $B_h$ with coefficients in a commutative ring $R$. -/
@[expose] def BottCohomologyRing : Type _ :=
  MvPolynomial (Fin h) R ⧸ B.bottCohomologyIdeal R

/-- Commutative ring structure on `BottCohomologyRing`. -/
noncomputable instance instCommRingBottCohomologyRing :
    CommRing (B.BottCohomologyRing R) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin h) R ⧸ B.bottCohomologyIdeal R))

/-- $R$-algebra structure on `BottCohomologyRing`. -/
noncomputable instance instAlgebraBottCohomologyRing :
    Algebra R (B.BottCohomologyRing R) :=
  inferInstanceAs (Algebra R (MvPolynomial (Fin h) R ⧸ B.bottCohomologyIdeal R))

/-- Canonical quotient $R$-algebra epimorphism $R[X_0, \dots, X_{h-1}] \twoheadrightarrow
H^*(B_h; R)$. -/
@[expose] noncomputable def bottCohomologyMk :
    MvPolynomial (Fin h) R →ₐ[R] B.BottCohomologyRing R :=
  Ideal.Quotient.mkₐ R (B.bottCohomologyIdeal R)

/-- The canonical quotient map `bottCohomologyMk` is surjective. -/
theorem bottCohomologyMk_surjective : Function.Surjective (B.bottCohomologyMk R) :=
  Ideal.Quotient.mk_surjective

/-- A polynomial maps to $0$ in `BottCohomologyRing` if and only if it belongs to
`bottCohomologyIdeal`. -/
theorem bottCohomologyMk_eq_zero_iff (p : MvPolynomial (Fin h) R) :
    B.bottCohomologyMk R p = 0 ↔ p ∈ B.bottCohomologyIdeal R :=
  Ideal.Quotient.eq_zero_iff_mem

@[simp, grind =]
lemma bottCohomologyMk_stageRelationPoly (i : Fin h) :
    B.bottCohomologyMk R (B.stageRelationPoly R i) = 0 :=
  (B.bottCohomologyMk_eq_zero_iff R _).mpr (B.stageRelationPoly_mem_bottCohomologyIdeal R i)

/-- Universal property of `BottCohomologyRing`: an $R$-algebra homomorphism
$f : R[X_0, \dots, X_{h-1}] \to_{\mathrm{Alg}} S$ annihilating every stage relation descends to
$H^*(B_h; R) \to_{\mathrm{Alg}} S$. -/
@[expose] noncomputable def bottCohomologyLift {S : Type*} [CommRing S] [Algebra R S]
    (f : MvPolynomial (Fin h) R →ₐ[R] S) (hf : ∀ i : Fin h, f (B.stageRelationPoly R i) = 0) :
    B.BottCohomologyRing R →ₐ[R] S :=
  Ideal.Quotient.liftₐ (B.bottCohomologyIdeal R) f fun _ hp ↦
    (Ideal.span_le (I := RingHom.ker f.toRingHom)).mpr (by rintro _ ⟨i, rfl⟩; exact hf i) hp

@[simp, grind =]
lemma bottCohomologyLift_mk {S : Type*} [CommRing S] [Algebra R S]
    (f : MvPolynomial (Fin h) R →ₐ[R] S) (hf : ∀ i : Fin h, f (B.stageRelationPoly R i) = 0)
    (p : MvPolynomial (Fin h) R) :
    B.bottCohomologyLift R f hf (B.bottCohomologyMk R p) = f p := by rfl

/-- The $i$-th cohomology generator $x_i = [X_i] \in H^2(B_h; R)$, corresponding to minus the
first Chern class of the tautological line bundle on stage $i$. -/
@[expose] noncomputable def bottCohomologyGen (i : Fin h) : B.BottCohomologyRing R :=
  B.bottCohomologyMk R (MvPolynomial.X i)

theorem bottCohomologyGen_def (i : Fin h) :
    B.bottCohomologyGen R i = B.bottCohomologyMk R (MvPolynomial.X i) := by rfl

/-- The homogeneous degree-$2d$ submodule $H^{2d}(B_h; R) \subseteq H^*(B_h; R)$, defined as the
image of degree-$d$ homogeneous polynomials under `bottCohomologyMk`. -/
@[expose] noncomputable def bottHomogeneousSubmodule (d : ℕ) :
    Submodule R (B.BottCohomologyRing R) :=
  (MvPolynomial.homogeneousSubmodule (Fin h) R d).map (B.bottCohomologyMk R).toLinearMap

/-- The $k$-th Chern class $c_k(\xi_i) \in H^{2k}(B_h; R)$ of the stage-$i$ bundle $\xi_i$. -/
noncomputable def stageChernClass (i : Fin h) (k : ℕ) : B.BottCohomologyRing R :=
  B.bottCohomologyMk R (B.stageChernPoly R i k)

theorem stageChernClass_def (i : Fin h) (k : ℕ) :
    B.stageChernClass R i k = B.bottCohomologyMk R (B.stageChernPoly R i k) := by rfl

@[simp, grind =]
lemma stageChernClass_zero (i : Fin h) : B.stageChernClass R i 0 = 1 := by
  rw [stageChernClass_def, stageChernPoly_zero, map_one]

@[simp, grind =]
lemma stageChernClass_eq_zero_of_gt (i : Fin h) {k : ℕ} (hk : B.fiberDim i < k) :
    B.stageChernClass R i k = 0 := by
  rw [stageChernClass_def, stageChernPoly_eq_zero_of_gt B R i hk, map_zero]

/-- The first stage Chern class equals the sum of the line bundle root classes. -/
theorem stageChernClass_one (i : Fin h) :
    B.stageChernClass R i 1 =
      ∑ r : Fin (B.fiberDim i), B.bottCohomologyMk R (B.lineBundleRootPoly R i r) := by
  rw [stageChernClass_def, stageChernPoly_one, map_sum]

/-- Explicit expansion of the first stage Chern class $c_1(\xi_i)$ in the generators $x_k$. -/
theorem stageChernClass_one_eq_sum (i : Fin h) :
    B.stageChernClass R i 1 =
      ∑ k : Fin h, (∑ r : Fin (B.fiberDim i), (B.exponent i r k : R)) •
        B.bottCohomologyGen R k := by
  rw [stageChernClass_one]
  simp_rw [lineBundleRootPoly_def, map_sum, map_smul, ← bottCohomologyGen_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_smul ..).symm

/-- The Borel–Hirzebruch Chern-class relation $x_i^{n_i + 1} + \sum_{k=1}^{n_i} c_k(\xi_i)
x_i^{n_i + 1 - k} = 0$ in $H^*(B_h; R)$. -/
theorem bottCohomologyGen_pow_add_sum_stageChernClass_eq_zero (i : Fin h) :
    B.bottCohomologyGen R i ^ (B.fiberDim i + 1) +
      ∑ k ∈ Finset.Icc 1 (B.fiberDim i),
        B.stageChernClass R i k * B.bottCohomologyGen R i ^ (B.fiberDim i + 1 - k) = 0 := by
  have hrel := B.bottCohomologyMk_stageRelationPoly R i
  rw [B.stageRelationPoly_eq_pow_add_sum_Icc R i, map_add, map_pow, map_sum] at hrel
  simpa only [map_mul, map_pow, bottCohomologyGen_def, stageChernClass_def] using hrel

/-- The total Chern class $c(\xi_i) = \prod_{r=0}^{n_i - 1} (1 + [\ell_{i, r}]) \in H^*(B_h; R)$
of the stage-$i$ bundle $\xi_i$. -/
noncomputable def totalStageChernClass (i : Fin h) : B.BottCohomologyRing R :=
  ∏ r : Fin (B.fiberDim i), (1 + B.bottCohomologyMk R (B.lineBundleRootPoly R i r))

theorem totalStageChernClass_def (i : Fin h) :
    B.totalStageChernClass R i =
      ∏ r : Fin (B.fiberDim i), (1 + B.bottCohomologyMk R (B.lineBundleRootPoly R i r)) := by rfl

/-- Expansion of the total stage Chern class as the sum of homogeneous Chern classes
$c(\xi_i) = \sum_{k=0}^{n_i} c_k(\xi_i)$. -/
theorem totalStageChernClass_eq_sum_stageChernClass (i : Fin h) :
    B.totalStageChernClass R i =
      ∑ k ∈ Finset.range (B.fiberDim i + 1), B.stageChernClass R i k := by
  rw [totalStageChernClass_def,
    prod_add_eq_sum_powersetCard Finset.univ (1 : B.BottCohomologyRing R)
      (fun r ↦ B.bottCohomologyMk R (B.lineBundleRootPoly R i r))]
  simp only [Finset.card_univ, Fintype.card_fin, one_pow, mul_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stageChernClass_def, stageChernPoly_def, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (map_prod ..).symm

/-- A generalized Bott tower $B_h$ is $R$-trivial if its cohomology ring $H^*(B_h; R)$ is
graded-ring isomorphic to the cohomology ring of the trivial tower
$\prod_{i=0}^{h-1} \mathbb{C}P^{n_i}$ with the same fiber dimensions. -/
@[expose] def IsRingTrivial : Prop :=
  ∃ Φ : B.BottCohomologyRing R ≃+*
      (trivialGeneralizedBottTower B.fiberDim B.fiberDim_pos).BottCohomologyRing R,
    IsGradedRingEquiv
      (fun d ↦ (B.bottHomogeneousSubmodule R d : Set (B.BottCohomologyRing R)))
      (fun d ↦ ((trivialGeneralizedBottTower B.fiberDim B.fiberDim_pos).bottHomogeneousSubmodule
        R d : Set _)) Φ

end QuotientRing

/-- Ring-homomorphism universal property of `BottCohomologyRing`: a ring homomorphism
$f : R[X_0, \dots, X_{h-1}] \to+* T$ annihilating every stage relation descends to
$H^*(B_h; R) \to+* T$. -/
@[expose] noncomputable def bottCohomologyRingLift (B : GeneralizedBottTower h) {R T : Type*}
    [CommRing R] [CommRing T] (f : MvPolynomial (Fin h) R →+* T)
    (hf : ∀ i : Fin h, f (B.stageRelationPoly R i) = 0) :
    B.BottCohomologyRing R →+* T :=
  Ideal.Quotient.lift (B.bottCohomologyIdeal R) f fun _ hp ↦
    (Ideal.span_le (I := RingHom.ker f)).mpr (by rintro _ ⟨i, rfl⟩; exact hf i) hp

@[simp, grind =]
lemma bottCohomologyRingLift_mk (B : GeneralizedBottTower h) {R T : Type*}
    [CommRing R] [CommRing T] (f : MvPolynomial (Fin h) R →+* T)
    (hf : ∀ i : Fin h, f (B.stageRelationPoly R i) = 0) (p : MvPolynomial (Fin h) R) :
    B.bottCohomologyRingLift f hf (B.bottCohomologyMk R p) = f p := by rfl

/-- Two $R$-algebra homomorphisms out of `BottCohomologyRing` agree if they agree on all
polynomial classes `bottCohomologyMk R (MvPolynomial.X i)`. -/
theorem bottCohomologyAlgHom_ext {B : GeneralizedBottTower h} {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {f g : B.BottCohomologyRing R →ₐ[R] S}
    (hgen : ∀ i : Fin h,
      f (B.bottCohomologyMk R (MvPolynomial.X i)) = g (B.bottCohomologyMk R (MvPolynomial.X i))) :
    f = g := by
  ext x
  obtain ⟨p, rfl⟩ := B.bottCohomologyMk_surjective R x
  exact DFunLike.congr_fun (MvPolynomial.algHom_ext hgen :
    f.comp (B.bottCohomologyMk R) = g.comp (B.bottCohomologyMk R)) p

/-- For the trivial generalized Bott tower, $x_i^{n_i + 1} = 0$ in $H^*(B_h; R)$. -/
@[simp]
theorem trivialGeneralizedBottTower_bottCohomologyGen_pow_eq_zero (R : Type*) [CommRing R]
    (n : Fin h → ℕ) (hn : ∀ i : Fin h, 0 < n i) (i : Fin h) :
    (trivialGeneralizedBottTower n hn).bottCohomologyGen R i ^ (n i + 1) = 0 := by
  rw [bottCohomologyGen_def, ← map_pow, ← stageRelationPoly_trivialGeneralizedBottTower R n hn i]
  exact (trivialGeneralizedBottTower n hn).bottCohomologyMk_stageRelationPoly R i

/-- Membership characterization for `bottHomogeneousSubmodule`. -/
theorem mem_bottHomogeneousSubmodule_iff {B : GeneralizedBottTower h} {R : Type*} [CommRing R]
    {d : ℕ} {x : B.BottCohomologyRing R} :
    x ∈ B.bottHomogeneousSubmodule R d ↔
      ∃ p : MvPolynomial (Fin h) R, p.IsHomogeneous d ∧ B.bottCohomologyMk R p = x := by
  simp [bottHomogeneousSubmodule]

/-- Every cohomology generator $x_i$ lies in the degree-$2$ homogeneous submodule
$H^2(B_h; R)$. -/
theorem bottCohomologyGen_mem_bottHomogeneousSubmodule_one (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] (i : Fin h) :
    B.bottCohomologyGen R i ∈ B.bottHomogeneousSubmodule R 1 :=
  mem_bottHomogeneousSubmodule_iff.mpr ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X R i, rfl⟩

/-- Multiplication respects the grading on `bottHomogeneousSubmodule`. -/
theorem mul_mem_bottHomogeneousSubmodule {B : GeneralizedBottTower h} {R : Type*} [CommRing R]
    {d₁ d₂ : ℕ} {x y : B.BottCohomologyRing R}
    (hx : x ∈ B.bottHomogeneousSubmodule R d₁) (hy : y ∈ B.bottHomogeneousSubmodule R d₂) :
    x * y ∈ B.bottHomogeneousSubmodule R (d₁ + d₂) := by
  obtain ⟨p, hp, rfl⟩ := mem_bottHomogeneousSubmodule_iff.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_bottHomogeneousSubmodule_iff.mp hy
  exact mem_bottHomogeneousSubmodule_iff.mpr ⟨p * q, hp.mul hq, map_mul _ p q⟩

/-- Powers respect the grading on `bottHomogeneousSubmodule`. -/
theorem pow_mem_bottHomogeneousSubmodule {B : GeneralizedBottTower h} {R : Type*} [CommRing R]
    {d : ℕ} {x : B.BottCohomologyRing R} (hx : x ∈ B.bottHomogeneousSubmodule R d) (k : ℕ) :
    x ^ k ∈ B.bottHomogeneousSubmodule R (k * d) := by
  obtain ⟨p, hp, rfl⟩ := mem_bottHomogeneousSubmodule_iff.mp hx
  exact mem_bottHomogeneousSubmodule_iff.mpr
    ⟨p ^ k, by simpa [Nat.mul_comm] using hp.pow k, map_pow _ p k⟩

/-- The $k$-th stage Chern class lies in the degree-$2k$ homogeneous submodule. -/
theorem stageChernClass_mem_bottHomogeneousSubmodule (B : GeneralizedBottTower h)
    (R : Type*) [CommRing R] (i : Fin h) (k : ℕ) :
    B.stageChernClass R i k ∈ B.bottHomogeneousSubmodule R k :=
  mem_bottHomogeneousSubmodule_iff.mpr ⟨B.stageChernPoly R i k,
    B.isHomogeneous_stageChernPoly R i k, rfl⟩

theorem isRingTrivial_def {B : GeneralizedBottTower h} {R : Type*} [CommRing R] :
    B.IsRingTrivial R ↔
      ∃ Φ : B.BottCohomologyRing R ≃+*
          (trivialGeneralizedBottTower B.fiberDim B.fiberDim_pos).BottCohomologyRing R,
        IsGradedRingEquiv
          (fun d ↦ (B.bottHomogeneousSubmodule R d : Set (B.BottCohomologyRing R)))
          (fun d ↦ ((trivialGeneralizedBottTower B.fiberDim B.fiberDim_pos).bottHomogeneousSubmodule
            R d : Set _)) Φ :=
  Iff.rfl

/-- A generalized Bott tower $B_h$ is $\mathbb{Q}$-trivial if it is `IsRingTrivial ℚ`. -/
@[expose] def IsQTrivial (B : GeneralizedBottTower h) : Prop := B.IsRingTrivial ℚ

theorem isQTrivial_def {B : GeneralizedBottTower h} : B.IsQTrivial ↔ B.IsRingTrivial ℚ := Iff.rfl

/-- A generalized Bott tower $B_h$ is $\mathbb{Z}$-trivial if it is `IsRingTrivial ℤ`. -/
@[expose] def IsZTrivial (B : GeneralizedBottTower h) : Prop := B.IsRingTrivial ℤ

theorem isZTrivial_def {B : GeneralizedBottTower h} : B.IsZTrivial ↔ B.IsRingTrivial ℤ := Iff.rfl

/-- Every trivial generalized Bott tower is $R$-trivial over every commutative ring $R$. -/
theorem isRingTrivial_of_isTrivialTower {B : GeneralizedBottTower h} (hB : B.IsTrivialTower)
    (R : Type*) [CommRing R] : B.IsRingTrivial R := by
  rcases B with ⟨fd, hpos, exp, hexp⟩
  obtain rfl : exp = fun _ _ _ ↦ 0 := funext fun i ↦ funext fun r ↦ funext fun k ↦ hB i r k
  exact ⟨RingEquiv.refl _, IsGradedRingEquiv.refl _⟩

end CohomologyPresentation

section Witnesses

/-- The type of $2$-stage generalized Bott towers is nontrivial. -/
instance instNontrivialGeneralizedBottTowerTwo : Nontrivial (GeneralizedBottTower 2) :=
  ⟨twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ 0),
    twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ 1), fun h ↦ by
      have h1 := congr_arg (fun B : GeneralizedBottTower 2 ↦
        B.exponent 1 ⟨0, B.fiberDim_pos 1⟩ 0) h
      simp at h1⟩

/-- Positive witness for `IsBottTower` on a nontrivial $2$-stage tower. -/
theorem exists_isBottTower_two : ∃ B : GeneralizedBottTower 2, B.IsBottTower :=
  ⟨twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ 1),
    fun i ↦ by fin_cases i <;> rfl⟩

/-- Negative witness for `IsBottTower` on a nontrivial $2$-stage tower. -/
theorem exists_not_isBottTower_two : ∃ B : GeneralizedBottTower 2, ¬ B.IsBottTower :=
  ⟨twoStageBottTower 1 2 Nat.one_pos (by decide) (fun _ ↦ 0), fun h ↦ by
    have h1 := h 1; simp at h1⟩

/-- Positive witness for `IsTrivialTower` on a nontrivial $2$-stage tower. -/
theorem exists_isTrivialTower_two : ∃ B : GeneralizedBottTower 2, B.IsTrivialTower :=
  ⟨trivialGeneralizedBottTower (fun _ ↦ 1) (fun _ ↦ Nat.one_pos),
    isTrivialTower_trivialGeneralizedBottTower _ _⟩

/-- Negative witness for `IsTrivialTower` on a nontrivial $2$-stage tower. -/
theorem exists_not_isTrivialTower_two : ∃ B : GeneralizedBottTower 2, ¬ B.IsTrivialTower :=
  ⟨twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ 1), fun h ↦ by
    have h10 := h 1 ⟨0, Nat.one_pos⟩ 0; simp at h10⟩

/-- Positive witness for `IsUpperDecoupled` at stage $0$ on a nontrivial $2$-stage tower. -/
theorem exists_isUpperDecoupled_two : ∃ B : GeneralizedBottTower 2, B.IsUpperDecoupled 0 :=
  ⟨trivialGeneralizedBottTower (fun _ ↦ 1) (fun _ ↦ Nat.one_pos), fun _ _ _ _ _ ↦ rfl⟩

/-- Negative witness for `IsUpperDecoupled` at stage $0$ on a nontrivial $2$-stage tower. -/
theorem exists_not_isUpperDecoupled_two : ∃ B : GeneralizedBottTower 2, ¬ B.IsUpperDecoupled 0 :=
  ⟨twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ 1), fun h ↦ by
    have h10 := h 1 ⟨0, Nat.one_pos⟩ 0 (Nat.zero_le _) (Nat.zero_le _); simp at h10⟩

/-- Positive witness for `IsAdmissibleStagePerm` using a nontrivial swap on a $2$-stage tower. -/
theorem exists_isAdmissibleStagePerm_two :
    ∃ (B : GeneralizedBottTower 2) (σ : Equiv.Perm (Fin 2)),
      σ ≠ Equiv.refl (Fin 2) ∧ B.IsAdmissibleStagePerm σ :=
  ⟨trivialGeneralizedBottTower (fun _ ↦ 1) (fun _ ↦ Nat.one_pos), Equiv.swap 0 1,
    fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp at h0,
    isAdmissibleStagePerm_trivialGeneralizedBottTower _ _ _⟩

/-- Negative witness for `IsAdmissibleStagePerm` using a swap on a twisted $2$-stage tower. -/
theorem exists_not_isAdmissibleStagePerm_two :
    ∃ (B : GeneralizedBottTower 2) (σ : Equiv.Perm (Fin 2)), ¬ B.IsAdmissibleStagePerm σ := by
  let B := twoStageBottTower 1 1 Nat.one_pos Nat.one_pos (fun _ ↦ 1)
  refine ⟨B, Equiv.swap 0 1, fun h ↦ ?_⟩
  have hswap0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left 0 1
  have hswap1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right 0 1
  have h01 : ∀ r : Fin (B.fiberDim (Equiv.swap 0 1 0)),
      B.exponent (Equiv.swap 0 1 0) r (Equiv.swap 0 1 1) = 0 :=
    fun r ↦ h 0 r 1 (by decide)
  rw [hswap0, hswap1] at h01
  have h10 := h01 ⟨0, Nat.one_pos⟩
  simp [B] at h10

end Witnesses

end GeneralizedBottTower

end PaperLib.AlgebraicTopology
