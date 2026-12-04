module

public import PaperLib.RepresentationTheory.PositiveDefinite.Basic
public import Mathlib.Analysis.Convex.Extreme

/-!
# Automorphism-Invariant Group Traces and Thoma Characters

This module develops automorphism-invariant traces $\mathrm{Tr}(\Gamma, G)$ and extreme-point
characters $\mathrm{Char}(\Gamma, G)$ for a group $G$ acting on $\Gamma$ by group automorphisms,
as well as conjugation-invariant group traces $\mathrm{Tr}(\Gamma)$ and Thoma characters
$\mathrm{Char}(\Gamma)$, together with their convexity, orbit-orthogonality vanishing, and
domination-proportionality characterizations, the canonical Dirac trace, quadratic $\pm 1$-valued
group characters, and concrete non-constant witnesses on the non-abelian symmetric group
$S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$.

## Main declarations

* `Group.IsInvariantTrace`, `Group.invariantTraceSet`: $G$-invariant normalized positive-type
  functions on $\Gamma$ and their set $\mathrm{Tr}(\Gamma, G)$.
* `Group.IsInvariantCharacter`, `Group.invariantCharacterSet`, `Group.convex_invariantTraceSet`,
  `Group.isInvariantCharacter_iff_dominated_proportional`: $\mathbb{R}$-extreme points
  $\mathrm{Char}(\Gamma, G)$ of $\mathrm{Tr}(\Gamma, G)$, convexity of $\mathrm{Tr}(\Gamma, G)$,
  and the domination-proportionality characterization.
* `Group.IsGroupTrace`, `Group.groupTraceSet`, `Group.IsGroupCharacter`,
  `Group.groupCharacterSet`: conjugation-invariant group traces $\mathrm{Tr}(\Gamma)$ and Thoma
  characters $\mathrm{Char}(\Gamma)$.
* `Group.IsInvariantTrace.diracIndicator`, `Group.isGroupTrace_diracIndicator`,
  `Group.isInvariantCharacter_intUnitsHom`, `Group.isGroupCharacter_intUnitsHom`,
  `Group.permSignChar`: canonical Dirac traces, $\pm 1$-valued Thoma characters, and the
  alternating sign character on $\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$.

## Source correspondence

* Section (`sec:invariant_traces_thoma`): module scope covering automorphism-invariant traces,
  conjugation-invariant group traces, and Thoma characters.
* Definition (`def:invariant_traces_and_thoma_characters`): `Group.IsInvariantTrace`,
  `Group.isInvariantTrace_iff`, `Group.IsInvariantTrace.isPositiveType`,
  `Group.IsInvariantTrace.map_one`, `Group.IsInvariantTrace.autInvariant`,
  `Group.IsInvariantTrace.const_one`, `Group.not_isInvariantTrace_zero`,
  `Group.exists_not_isInvariantTrace`, `Group.invariantTraceSet`, `Group.invariantTraceSet_def`,
  `Group.mem_invariantTraceSet_iff`, `Group.invariantCharacterSet`,
  `Group.invariantCharacterSet_def`, `Group.IsInvariantCharacter`,
  `Group.isInvariantCharacter_iff`, `Group.mem_invariantCharacterSet_iff`,
  `Group.IsInvariantCharacter.isInvariantTrace`, `Group.not_isInvariantCharacter_zero`,
  `Group.exists_not_isInvariantCharacter`, `Group.groupTraceSet`, `Group.groupTraceSet_def`,
  `Group.groupCharacterSet`, `Group.groupCharacterSet_def`, `Group.IsGroupTrace`,
  `Group.isGroupTrace_iff_isInvariantTrace`, `Group.IsGroupTrace.isPositiveType`,
  `Group.IsGroupTrace.map_one`, `Group.IsGroupTrace.autInvariant`,
  `Group.IsGroupTrace.map_mul_comm`, `Group.not_isGroupTrace_zero`,
  `Group.exists_not_isGroupTrace`, `Group.mem_groupTraceSet_iff`, `Group.IsGroupCharacter`,
  `Group.isGroupCharacter_iff`, `Group.IsGroupCharacter.isGroupTrace`,
  `Group.IsGroupCharacter.isInvariantTrace`, `Group.not_isGroupCharacter_zero`,
  `Group.exists_not_isGroupCharacter`, `Group.mem_groupCharacterSet_iff`.
* Theorem (`thm:invariant_character_domination_proportional`):
  `Group.IsInvariantTrace.eq_zero_of_pairwise_orthog`, `Group.convex_invariantTraceSet`,
  `Group.convex_groupTraceSet`, `Group.IsInvariantCharacter.eq_re_one_smul_of_dominated`,
  `Group.isInvariantCharacter_iff_dominated_proportional`,
  `Group.IsInvariantCharacter.exists_pos_smul_of_dominated_ne_zero`,
  `Group.isInvariantCharacter_iff_exists_pos_smul_of_dominated`,
  `Group.isAutInvariant_conjAct_iff`, `Group.isGroupTrace_iff`,
  `Group.isGroupCharacter_iff_dominated_proportional`,
  `Group.apply_mul_eq_of_dominated_of_apply_eq_one`, `Group.isInvariantCharacter_const_one`,
  `Group.isGroupCharacter_const_one`.
* Proposition (`prop:dirac_trace_and_sign_character`): `Group.isAutInvariant_diracIndicator`,
  `Group.IsInvariantTrace.diracIndicator`, `Group.isGroupTrace_diracIndicator`,
  `Group.isPositiveType_intUnitsHom`, `Group.isInvariantCharacter_intUnitsHom`,
  `Group.isGroupCharacter_intUnitsHom`, `Group.exists_conjAct_permFin3_ne`,
  `Group.exists_not_isAutInvariant_permFin3`, `Group.diracIndicator_permFin3_swap_ne_one`,
  `Group.exists_isAutInvariant_permFin3`, `Group.exists_isInvariantTrace_permFin3`,
  `Group.exists_isGroupTrace_permFin3`, `Group.permSignChar`, `Group.permSignChar_def`,
  `Group.permSignChar_apply`, `Group.permSignChar_swap_eq_neg_one`,
  `Group.isGroupCharacter_permSignChar`, `Group.exists_isInvariantCharacter_permFin3`,
  `Group.exists_isGroupCharacter_permFin3`.
-/

@[expose] public section

namespace Group

section InvariantTraceDefs

/-- A *$G$-invariant trace* on a group $\Gamma$ under an action of $G$ by group automorphisms is a
$G$-invariant function $\varphi : \Gamma \to \mathbb{C}$ of positive type normalized by
$\varphi(1) = 1$. -/
def IsInvariantTrace {Γ : Type*} [Group Γ] (G : Type*) [Group G] [MulDistribMulAction G Γ]
    (φ : Γ → ℂ) : Prop :=
  IsPositiveType φ ∧ φ 1 = 1 ∧ IsAutInvariant G φ

@[simp, grind =]
lemma isInvariantTrace_iff {Γ : Type*} [Group Γ] (G : Type*) [Group G] [MulDistribMulAction G Γ]
    (φ : Γ → ℂ) :
    IsInvariantTrace G φ ↔ IsPositiveType φ ∧ φ 1 = 1 ∧ IsAutInvariant G φ :=
  Iff.rfl

namespace IsInvariantTrace

variable {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ] {φ : Γ → ℂ}

/-- Positive-type property of a $G$-invariant trace. -/
lemma isPositiveType (hφ : IsInvariantTrace G φ) : IsPositiveType φ :=
  hφ.1

/-- Identity normalization $\varphi(1) = 1$ of a $G$-invariant trace. -/
lemma map_one (hφ : IsInvariantTrace G φ) : φ 1 = 1 :=
  hφ.2.1

/-- $G$-automorphism invariance of a $G$-invariant trace. -/
lemma autInvariant (hφ : IsInvariantTrace G φ) : IsAutInvariant G φ :=
  hφ.2.2

/-- The constant function $1$ on $\Gamma$ is a $G$-invariant trace for any group $G$ acting on
$\Gamma$ by group automorphisms. -/
lemma const_one : IsInvariantTrace G (fun _ : Γ ↦ (1 : ℂ)) :=
  ⟨IsPositiveType.const_one, rfl, isAutInvariant_const_one G⟩

end IsInvariantTrace

/-- The zero function on $\Gamma$ is not a $G$-invariant trace. -/
lemma not_isInvariantTrace_zero {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ] :
    ¬ IsInvariantTrace G (0 : Γ → ℂ) := by
  rintro ⟨_, h1, _⟩
  exact zero_ne_one h1

/-- On any group $\Gamma$, there exists a function $\varphi : \Gamma \to \mathbb{C}$ that is not a
$G$-invariant trace. -/
lemma exists_not_isInvariantTrace {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ] :
    ∃ φ : Γ → ℂ, ¬ IsInvariantTrace G φ :=
  ⟨0, not_isInvariantTrace_zero⟩

/-- The set $\mathrm{Tr}(\Gamma, G)$ of all $G$-invariant traces on $\Gamma$. -/
def invariantTraceSet (Γ G : Type*) [Group Γ] [Group G] [MulDistribMulAction G Γ] :
    Set (Γ → ℂ) :=
  {φ | IsInvariantTrace G φ}

/-- Definitional unfolding of `Group.invariantTraceSet`. -/
lemma invariantTraceSet_def (Γ G : Type*) [Group Γ] [Group G] [MulDistribMulAction G Γ] :
    invariantTraceSet Γ G = {φ | IsInvariantTrace G φ} :=
  rfl

@[simp, grind =]
lemma mem_invariantTraceSet_iff {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ]
    {φ : Γ → ℂ} :
    φ ∈ invariantTraceSet Γ G ↔ IsInvariantTrace G φ :=
  Iff.rfl

/-- The set $\mathrm{Char}(\Gamma, G)$ of all $G$-invariant characters on $\Gamma$, defined as the
$\mathbb{R}$-extreme points of $\mathrm{Tr}(\Gamma, G)$. -/
noncomputable def invariantCharacterSet (Γ G : Type*) [Group Γ] [Group G]
    [MulDistribMulAction G Γ] : Set (Γ → ℂ) :=
  (invariantTraceSet Γ G).extremePoints ℝ

/-- Definitional unfolding of `Group.invariantCharacterSet`. -/
lemma invariantCharacterSet_def (Γ G : Type*) [Group Γ] [Group G] [MulDistribMulAction G Γ] :
    invariantCharacterSet Γ G = (invariantTraceSet Γ G).extremePoints ℝ :=
  rfl

/-- A *$G$-invariant character* on a group $\Gamma$ is an $\mathbb{R}$-extreme point of the trace
space $\mathrm{Tr}(\Gamma, G)$. -/
def IsInvariantCharacter {Γ : Type*} [Group Γ] (G : Type*) [Group G] [MulDistribMulAction G Γ]
    (φ : Γ → ℂ) : Prop :=
  φ ∈ (invariantTraceSet Γ G).extremePoints ℝ

@[simp, grind =]
lemma isInvariantCharacter_iff {Γ : Type*} [Group Γ] (G : Type*) [Group G]
    [MulDistribMulAction G Γ] (φ : Γ → ℂ) :
    IsInvariantCharacter G φ ↔ φ ∈ (invariantTraceSet Γ G).extremePoints ℝ :=
  Iff.rfl

@[simp, grind =]
lemma mem_invariantCharacterSet_iff {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ]
    {φ : Γ → ℂ} :
    φ ∈ invariantCharacterSet Γ G ↔ IsInvariantCharacter G φ :=
  Iff.rfl

/-- Every $G$-invariant character belongs to $\mathrm{Tr}(\Gamma, G)$. -/
lemma IsInvariantCharacter.isInvariantTrace {Γ G : Type*} [Group Γ] [Group G]
    [MulDistribMulAction G Γ] {φ : Γ → ℂ} (hφ : IsInvariantCharacter G φ) :
    IsInvariantTrace G φ :=
  hφ.1

/-- The zero function on $\Gamma$ is not a $G$-invariant character. -/
lemma not_isInvariantCharacter_zero {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ] :
    ¬ IsInvariantCharacter G (0 : Γ → ℂ) :=
  fun h ↦ not_isInvariantTrace_zero h.isInvariantTrace

/-- On any group $\Gamma$, there exists a function $\varphi : \Gamma \to \mathbb{C}$ that is not a
$G$-invariant character. -/
lemma exists_not_isInvariantCharacter {Γ G : Type*} [Group Γ] [Group G]
    [MulDistribMulAction G Γ] :
    ∃ φ : Γ → ℂ, ¬ IsInvariantCharacter G φ :=
  ⟨0, not_isInvariantCharacter_zero⟩

end InvariantTraceDefs

section GroupTraceDefs

/-- The set $\mathrm{Tr}(\Gamma)$ of all conjugation-invariant group traces on $\Gamma$. -/
def groupTraceSet (Γ : Type*) [Group Γ] : Set (Γ → ℂ) :=
  invariantTraceSet Γ (ConjAct Γ)

/-- Definitional unfolding of `Group.groupTraceSet`. -/
lemma groupTraceSet_def (Γ : Type*) [Group Γ] :
    groupTraceSet Γ = invariantTraceSet Γ (ConjAct Γ) :=
  rfl

/-- The set $\mathrm{Char}(\Gamma)$ of all group (Thoma) characters on $\Gamma$. -/
noncomputable def groupCharacterSet (Γ : Type*) [Group Γ] : Set (Γ → ℂ) :=
  invariantCharacterSet Γ (ConjAct Γ)

/-- Definitional unfolding of `Group.groupCharacterSet`. -/
lemma groupCharacterSet_def (Γ : Type*) [Group Γ] :
    groupCharacterSet Γ = invariantCharacterSet Γ (ConjAct Γ) :=
  rfl

/-- Conjugation invariance under `ConjAct Γ` on a group $\Gamma$ is equivalent to the trace
identity $\forall x, y \in \Gamma,\; \varphi(xy) = \varphi(yx)$. -/
lemma isAutInvariant_conjAct_iff {Γ : Type*} [Group Γ] {φ : Γ → ℂ} :
    IsAutInvariant (ConjAct Γ) φ ↔ ∀ x y : Γ, φ (x * y) = φ (y * x) := by
  rw [isAutInvariant_iff]
  constructor
  · intro h x y
    have hxy := h (ConjAct.toConjAct y) (x * y)
    simp only [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, mul_assoc, mul_inv_cancel,
      mul_one] at hxy
    exact hxy.symm
  · intro h g γ
    rw [ConjAct.smul_def, mul_assoc, h (ConjAct.ofConjAct g) (γ * (ConjAct.ofConjAct g)⁻¹),
      mul_assoc, inv_mul_cancel, mul_one]

/-- A *group trace* on $\Gamma$ is a $\mathrm{ConjAct}\,\Gamma$-invariant trace on $\Gamma$ (a
conjugation-invariant function of positive type normalized by $\varphi(1) = 1$). -/
def IsGroupTrace {Γ : Type*} [Group Γ] (φ : Γ → ℂ) : Prop :=
  IsInvariantTrace (ConjAct Γ) φ

/-- Characterization of `Group.IsGroupTrace` as a `ConjAct Γ`-invariant trace. -/
lemma isGroupTrace_iff_isInvariantTrace {Γ : Type*} [Group Γ] (φ : Γ → ℂ) :
    IsGroupTrace φ ↔ IsInvariantTrace (ConjAct Γ) φ :=
  Iff.rfl

/-- A function $\varphi : \Gamma \to \mathbb{C}$ is a group trace on $\Gamma$ if and only if
$\varphi$ is of positive type, $\varphi(1) = 1$, and $\varphi(xy) = \varphi(yx)$ for all
$x, y \in \Gamma$. -/
@[simp, grind =]
theorem isGroupTrace_iff {Γ : Type*} [Group Γ] {φ : Γ → ℂ} :
    IsGroupTrace φ ↔
      IsPositiveType φ ∧ φ 1 = 1 ∧ ∀ x y : Γ, φ (x * y) = φ (y * x) := by
  rw [isGroupTrace_iff_isInvariantTrace, isInvariantTrace_iff, isAutInvariant_conjAct_iff]

namespace IsGroupTrace

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ}

/-- Positive-type property of a group trace. -/
lemma isPositiveType (hφ : IsGroupTrace φ) : IsPositiveType φ :=
  hφ.1

/-- Identity normalization $\varphi(1) = 1$ of a group trace. -/
lemma map_one (hφ : IsGroupTrace φ) : φ 1 = 1 :=
  hφ.2.1

/-- Conjugation invariance of a group trace under `ConjAct Γ`. -/
lemma autInvariant (hφ : IsGroupTrace φ) : IsAutInvariant (ConjAct Γ) φ :=
  hφ.2.2

/-- Trace commutativity $\varphi(xy) = \varphi(yx)$ of a group trace on $\Gamma$. -/
lemma map_mul_comm (hφ : IsGroupTrace φ) (x y : Γ) : φ (x * y) = φ (y * x) :=
  isAutInvariant_conjAct_iff.mp hφ.autInvariant x y

end IsGroupTrace

/-- The zero function on $\Gamma$ is not a group trace. -/
lemma not_isGroupTrace_zero {Γ : Type*} [Group Γ] : ¬ IsGroupTrace (0 : Γ → ℂ) :=
  not_isInvariantTrace_zero

/-- On any group $\Gamma$, there exists a function $\varphi : \Gamma \to \mathbb{C}$ that is not a
group trace. -/
lemma exists_not_isGroupTrace {Γ : Type*} [Group Γ] : ∃ φ : Γ → ℂ, ¬ IsGroupTrace φ :=
  ⟨0, not_isGroupTrace_zero⟩

@[simp, grind =]
lemma mem_groupTraceSet_iff {Γ : Type*} [Group Γ] {φ : Γ → ℂ} :
    φ ∈ groupTraceSet Γ ↔ IsGroupTrace φ :=
  Iff.rfl

/-- A *group character* (or *Thoma character*) on $\Gamma$ is an $\mathbb{R}$-extreme point of
$\mathrm{Tr}(\Gamma)$. -/
def IsGroupCharacter {Γ : Type*} [Group Γ] (φ : Γ → ℂ) : Prop :=
  IsInvariantCharacter (ConjAct Γ) φ

@[simp, grind =]
lemma isGroupCharacter_iff {Γ : Type*} [Group Γ] (φ : Γ → ℂ) :
    IsGroupCharacter φ ↔ IsInvariantCharacter (ConjAct Γ) φ :=
  Iff.rfl

namespace IsGroupCharacter

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ}

/-- Every group (Thoma) character on $\Gamma$ is a group trace on $\Gamma$. -/
lemma isGroupTrace (hφ : IsGroupCharacter φ) : IsGroupTrace φ :=
  IsInvariantCharacter.isInvariantTrace hφ

/-- Every group (Thoma) character on $\Gamma$ is a `ConjAct Γ`-invariant trace on $\Gamma$. -/
lemma isInvariantTrace (hφ : IsGroupCharacter φ) : IsInvariantTrace (ConjAct Γ) φ :=
  IsInvariantCharacter.isInvariantTrace hφ

end IsGroupCharacter

/-- The zero function on $\Gamma$ is not a group character. -/
lemma not_isGroupCharacter_zero {Γ : Type*} [Group Γ] : ¬ IsGroupCharacter (0 : Γ → ℂ) :=
  not_isInvariantCharacter_zero

/-- On any group $\Gamma$, there exists a function $\varphi : \Gamma \to \mathbb{C}$ that is not a
group character. -/
lemma exists_not_isGroupCharacter {Γ : Type*} [Group Γ] : ∃ φ : Γ → ℂ, ¬ IsGroupCharacter φ :=
  ⟨0, not_isGroupCharacter_zero⟩

@[simp, grind =]
lemma mem_groupCharacterSet_iff {Γ : Type*} [Group Γ] {φ : Γ → ℂ} :
    φ ∈ groupCharacterSet Γ ↔ IsGroupCharacter φ :=
  Iff.rfl

end GroupTraceDefs

section ConvexityAndDomination

variable {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ]

/-- If $\varphi \in \mathrm{Tr}(\Gamma, G)$ and $(g_n)_{n \in \mathbb{N}}$ is a sequence in $G$
satisfying $\varphi((g_n \cdot \gamma)(g_m \cdot \gamma)^{-1}) = 0$ for all $n \ne m$, then
$\varphi(\gamma) = 0$. -/
theorem IsInvariantTrace.eq_zero_of_pairwise_orthog {φ : Γ → ℂ}
    (hφ : IsInvariantTrace G φ) {γ : Γ} (g : ℕ → G)
    (horth : ∀ n m : ℕ, n ≠ m → φ ((g n • γ) * (g m • γ)⁻¹) = 0) :
    φ γ = 0 := by
  have hx0 : φ (g 0 • γ)⁻¹ = 0 := by
    refine hφ.isPositiveType.eq_zero_of_pairwise_orthog (fun n ↦ (g n • γ)⁻¹) ?_ ?_
    · intro n m hnm
      rw [inv_inv]
      exact horth m n hnm.symm
    · intro n
      rw [hφ.isPositiveType.norm_map_inv, hφ.isPositiveType.norm_map_inv,
        (isAutInvariant_iff G φ).mp hφ.autInvariant (g n) γ,
        (isAutInvariant_iff G φ).mp hφ.autInvariant (g 0) γ]
  rw [hφ.isPositiveType.map_inv_eq_star, (isAutInvariant_iff G φ).mp hφ.autInvariant (g 0) γ,
    star_eq_zero] at hx0
  exact hx0

/-- The set $\mathrm{Tr}(\Gamma, G)$ of $G$-invariant traces on $\Gamma$ is convex over
$\mathbb{R}$. -/
theorem convex_invariantTraceSet : Convex ℝ (invariantTraceSet Γ G) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  rw [mem_invariantTraceSet_iff] at hφ₁ hφ₂ ⊢
  refine ⟨(hφ₁.isPositiveType.smul_of_nonneg ha).add
    (hφ₂.isPositiveType.smul_of_nonneg hb), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hφ₁.map_one, hφ₂.map_one, Complex.real_smul, mul_one]
    exact_mod_cast hab
  · rw [isAutInvariant_iff]
    intro g γ
    simp only [Pi.add_apply, Pi.smul_apply,
      (isAutInvariant_iff G φ₁).mp hφ₁.autInvariant g γ,
      (isAutInvariant_iff G φ₂).mp hφ₂.autInvariant g γ]

/-- Every $G$-invariant function $\psi$ of positive type dominated by
$\varphi \in \mathrm{Char}(\Gamma, G)$ satisfies $\psi = (\mathrm{Re}\,\psi(1)) \cdot \varphi$. -/
theorem IsInvariantCharacter.eq_re_one_smul_of_dominated {φ ψ : Γ → ℂ}
    (hφ : IsInvariantCharacter G φ) (hψ : IsPositiveType ψ) (hψ_inv : IsAutInvariant G ψ)
    (hdom : IsPositiveTypeDominated φ ψ) :
    ψ = (ψ 1).re • φ := by
  set t : ℝ := (ψ 1).re
  have ht_nonneg : 0 ≤ t := hψ.zero_le_re_one
  have hsub_pos : IsPositiveType (φ - ψ) := hdom.isPositiveType_sub
  have h1_sub : ((φ - ψ) 1).re = 1 - t := by simp [t, hφ.isInvariantTrace.map_one]
  have ht_le_one : t ≤ 1 := by linarith [hsub_pos.zero_le_re_one]
  by_cases ht0 : t = 0
  · rw [hψ.eq_zero_of_re_one_eq_zero ht0, ht0, zero_smul]
  · by_cases ht1 : t = 1
    · have hsub0 : φ - ψ = 0 := hsub_pos.eq_zero_of_re_one_eq_zero (by linarith [h1_sub])
      rw [ht1, one_smul, sub_eq_zero.mp hsub0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht0)
      have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_le_one ht1)
      let φ₁ : Γ → ℂ := t⁻¹ • ψ
      let φ₂ : Γ → ℂ := (1 - t)⁻¹ • (φ - ψ)
      have hφ₁ : φ₁ ∈ invariantTraceSet Γ G := by
        rw [mem_invariantTraceSet_iff]
        refine ⟨hψ.smul_of_nonneg (inv_nonneg.mpr ht_nonneg), ?_, ?_⟩
        · dsimp only [φ₁]
          rw [Pi.smul_apply, Complex.real_smul, ← hψ.coe_re_one]
          exact_mod_cast inv_mul_cancel₀ ht0
        · rw [isAutInvariant_iff]
          intro g γ
          simp [φ₁, (isAutInvariant_iff G ψ).mp hψ_inv g γ]
      have hφ₂ : φ₂ ∈ invariantTraceSet Γ G := by
        rw [mem_invariantTraceSet_iff]
        refine ⟨hsub_pos.smul_of_nonneg (inv_nonneg.mpr h1t_pos.le), ?_, ?_⟩
        · dsimp only [φ₂]
          rw [Pi.smul_apply, Complex.real_smul, ← hsub_pos.coe_re_one, h1_sub]
          exact_mod_cast inv_mul_cancel₀ (ne_of_gt h1t_pos)
        · rw [isAutInvariant_iff]
          intro g γ
          simp [φ₂, (isAutInvariant_iff G φ).mp hφ.isInvariantTrace.autInvariant g γ,
            (isAutInvariant_iff G ψ).mp hψ_inv g γ]
      have h_seg : φ ∈ openSegment ℝ φ₁ φ₂ := by
        refine ⟨t, 1 - t, ht_pos, h1t_pos, add_sub_cancel t 1, ?_⟩
        ext γ
        simp only [φ₁, φ₂, Pi.add_apply, Pi.sub_apply, smul_smul,
          mul_inv_cancel₀ ht0, mul_inv_cancel₀ (ne_of_gt h1t_pos), one_smul, add_sub_cancel]
      rw [← hφ.2 hφ₁ hφ₂ h_seg, smul_smul, mul_inv_cancel₀ ht0, one_smul]

/-- **Domination-proportionality characterization of $\mathrm{Char}(\Gamma, G)$**: a function
$\varphi : \Gamma \to \mathbb{C}$ lies in $\mathrm{Char}(\Gamma, G)$ if and only if
$\varphi \in \mathrm{Tr}(\Gamma, G)$ and every $G$-invariant function $\psi : \Gamma \to \mathbb{C}$
of positive type dominated by $\varphi$ satisfies $\psi = (\mathrm{Re}\,\psi(1)) \cdot \varphi$. -/
theorem isInvariantCharacter_iff_dominated_proportional {φ : Γ → ℂ} :
    IsInvariantCharacter G φ ↔
      IsInvariantTrace G φ ∧
        ∀ ψ : Γ → ℂ, IsPositiveType ψ → IsAutInvariant G ψ →
          IsPositiveTypeDominated φ ψ → ψ = (ψ 1).re • φ := by
  refine ⟨fun hφ ↦ ⟨hφ.isInvariantTrace, fun ψ ↦ hφ.eq_re_one_smul_of_dominated⟩, ?_⟩
  rintro ⟨hφ, hprop⟩
  refine ⟨hφ, fun φ₁ hφ₁ φ₂ hφ₂ ⟨a, b, ha, hb, _, hcomb⟩ ↦ ?_⟩
  rw [mem_invariantTraceSet_iff] at hφ₁ hφ₂
  let ψ : Γ → ℂ := a • φ₁
  have hψ_pos : IsPositiveType ψ := hφ₁.isPositiveType.smul_of_nonneg ha.le
  have hψ_inv : IsAutInvariant G ψ := by
    rw [isAutInvariant_iff]
    intro g γ
    simp [ψ, (isAutInvariant_iff G φ₁).mp hφ₁.autInvariant g γ]
  have hdom : IsPositiveTypeDominated φ ψ := by
    have h_sub : φ - ψ = b • φ₂ := by rw [← hcomb, add_sub_cancel_left]
    rw [isPositiveTypeDominated_iff, h_sub]
    exact hφ₂.isPositiveType.smul_of_nonneg hb.le
  have h_eq := hprop ψ hψ_pos hψ_inv hdom
  have hψ1 : (ψ 1).re = a := by simp [ψ, hφ₁.map_one, Complex.real_smul]
  rw [hψ1] at h_eq
  exact smul_right_injective (Γ → ℂ) (ne_of_gt ha) h_eq

/-- Every nonzero $G$-invariant function $\psi$ of positive type dominated by
$\varphi \in \mathrm{Char}(\Gamma, G)$ satisfies $\psi = c \cdot \varphi$ for some real scalar
$c > 0$. -/
theorem IsInvariantCharacter.exists_pos_smul_of_dominated_ne_zero {φ ψ : Γ → ℂ}
    (hφ : IsInvariantCharacter G φ) (hψ_pos : IsPositiveType ψ)
    (hψ_inv : IsAutInvariant G ψ) (hdom : IsPositiveTypeDominated φ ψ)
    (hψ_ne : ψ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ψ = c • φ := by
  have h_eq := hφ.eq_re_one_smul_of_dominated hψ_pos hψ_inv hdom
  refine ⟨(ψ 1).re, lt_of_le_of_ne hψ_pos.zero_le_re_one fun h0 ↦ hψ_ne ?_, h_eq⟩
  rw [h_eq, ← h0, zero_smul]

/-- Characterization of $\mathrm{Char}(\Gamma, G)$ by positive-scalar proportionality of nonzero
dominated $G$-invariant functions of positive type. -/
theorem isInvariantCharacter_iff_exists_pos_smul_of_dominated {φ : Γ → ℂ} :
    IsInvariantCharacter G φ ↔
      IsInvariantTrace G φ ∧
        ∀ ψ : Γ → ℂ, IsPositiveType ψ → IsAutInvariant G ψ →
          IsPositiveTypeDominated φ ψ → ψ ≠ 0 → ∃ c : ℝ, 0 < c ∧ ψ = c • φ := by
  rw [isInvariantCharacter_iff_dominated_proportional]
  constructor
  · rintro ⟨hφ, hprop⟩
    exact ⟨hφ, fun ψ hψ hψ_inv hdom hne ↦
      IsInvariantCharacter.exists_pos_smul_of_dominated_ne_zero
        (isInvariantCharacter_iff_dominated_proportional.mpr ⟨hφ, hprop⟩) hψ hψ_inv hdom hne⟩
  · rintro ⟨hφ, hprop⟩
    refine ⟨hφ, fun ψ hψ hψ_inv hdom ↦ ?_⟩
    by_cases hne : ψ = 0
    · subst hne
      simp
    · obtain ⟨c, _, hc⟩ := hprop ψ hψ hψ_inv hdom hne
      have h1 : (ψ 1).re = c := by
        simpa [hφ.map_one, Complex.real_smul] using congrArg Complex.re (congrFun hc 1)
      rw [h1, hc]

end ConvexityAndDomination

section GroupCharacterizations

variable {Γ : Type*} [Group Γ]

/-- The set $\mathrm{Tr}(\Gamma)$ of group traces on $\Gamma$ is convex over $\mathbb{R}$. -/
theorem convex_groupTraceSet : Convex ℝ (groupTraceSet Γ) :=
  convex_invariantTraceSet

/-- **Domination-proportionality characterization of $\mathrm{Char}(\Gamma)$**: a function
$\varphi : \Gamma \to \mathbb{C}$ lies in $\mathrm{Char}(\Gamma)$ if and only if
$\varphi \in \mathrm{Tr}(\Gamma)$ and every conjugation-invariant function
$\psi : \Gamma \to \mathbb{C}$ of positive type dominated by $\varphi$ satisfies
$\psi = (\mathrm{Re}\,\psi(1)) \cdot \varphi$. -/
theorem isGroupCharacter_iff_dominated_proportional {φ : Γ → ℂ} :
    IsGroupCharacter φ ↔
      IsGroupTrace φ ∧
        ∀ ψ : Γ → ℂ, IsPositiveType ψ → (∀ x y : Γ, ψ (x * y) = ψ (y * x)) →
          IsPositiveTypeDominated φ ψ → ψ = (ψ 1).re • φ := by
  rw [isGroupCharacter_iff, isInvariantCharacter_iff_dominated_proportional,
    isGroupTrace_iff_isInvariantTrace]
  simp only [isAutInvariant_conjAct_iff]

/-- If $\psi : \Gamma \to \mathbb{C}$ is of positive type and dominated by
$\Phi : \Gamma \to \mathbb{C}$ with $\Phi(1) = 1$, then $\psi(xk) = \psi(x)$ for every
$k \in \Gamma$ satisfying $\Phi(k) = 1$ and every $x \in \Gamma$. -/
theorem apply_mul_eq_of_dominated_of_apply_eq_one {Φ ψ : Γ → ℂ} (hΦ1 : Φ 1 = 1)
    (hψ : IsPositiveType ψ) (hdom : IsPositiveTypeDominated Φ ψ)
    {k : Γ} (hk : Φ k = 1) (x : Γ) :
    ψ (x * k) = ψ x := by
  have h_dom_two := hdom.isPositiveType_sub.two_point_re_nonneg k 1 (-1)
  simp only [Pi.sub_apply, hΦ1, hk, map_one, one_mul, Complex.sub_re, Complex.one_re,
    Complex.normSq_neg, star_neg, star_one, neg_one_mul, Complex.neg_re] at h_dom_two
  have h_re_le : (ψ 1).re - (ψ (x⁻¹ * (x * k))).re ≤ 0 := by
    rw [inv_mul_cancel_left]
    linarith
  have h_krein := hψ.krein_ineq x (x * k)
  have h_rhs_le : 2 * (ψ 1).re * ((ψ 1).re - (ψ (x⁻¹ * (x * k))).re) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hψ.zero_le_re_one) h_re_le
  have h_norm_sq : ‖ψ x - ψ (x * k)‖ ^ 2 ≤ 0 := h_krein.trans h_rhs_le
  have h_eq : ψ x - ψ (x * k) = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (ψ x - ψ (x * k))]
  exact (sub_eq_zero.mp h_eq).symm

/-- Every group homomorphism $\chi : \Gamma \to^* \mathbb{Z}^\times$ defines a function of positive
type $\gamma \mapsto (\chi(\gamma) : \mathbb{C})$ on $\Gamma$. -/
theorem isPositiveType_intUnitsHom (χ : Γ →* ℤˣ) :
    IsPositiveType (fun γ : Γ ↦ ((χ γ : ℤ) : ℂ)) := by
  rw [isPositiveType_iff]
  intro n g c
  have h_sum :
      (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * ((χ ((g j)⁻¹ * g i) : ℤ) : ℂ)) =
        (∑ i : Fin n, c i * ((χ (g i) : ℤ) : ℂ)) *
          star (∑ j : Fin n, c j * ((χ (g j) : ℤ) : ℂ)) := by
    rw [star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, star_mul', star_intCast]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]
    ring
  rw [h_sum, Complex.star_def, Complex.mul_conj]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_re _ ▸ Complex.normSq_nonneg _⟩

end GroupCharacterizations

section ConstOneAndDirac

variable {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ]

/-- The constant function $1$ is a $G$-invariant character on $\Gamma$ for any group $G$ acting on
$\Gamma$ by group automorphisms. -/
theorem isInvariantCharacter_const_one :
    IsInvariantCharacter G (fun _ : Γ ↦ (1 : ℂ)) := by
  rw [isInvariantCharacter_iff_dominated_proportional]
  refine ⟨IsInvariantTrace.const_one, fun ψ hψ _ hdom ↦ ?_⟩
  ext γ
  have hγ := apply_mul_eq_of_dominated_of_apply_eq_one rfl hψ hdom (k := γ) rfl 1
  rw [one_mul] at hγ
  rw [Pi.smul_apply, Complex.real_smul, mul_one, hγ, hψ.coe_re_one]

/-- The Dirac indicator `Group.diracIndicator` on any group $\Gamma$ is $G$-invariant for every
group $G$ acting on $\Gamma$ by group automorphisms. -/
lemma isAutInvariant_diracIndicator :
    IsAutInvariant G (diracIndicator Γ : Γ → ℂ) := by
  rw [isAutInvariant_iff]
  intro g γ
  have h1 : g • γ = 1 ↔ γ = 1 :=
    ⟨fun h ↦ by simpa [smul_one] using congrArg (g⁻¹ • ·) h, fun h ↦ by simp [h]⟩
  by_cases hγ : γ = 1
  · simp [hγ]
  · rw [diracIndicator_of_ne_one hγ, diracIndicator_of_ne_one (mt h1.mp hγ)]

/-- The Dirac indicator `Group.diracIndicator` on any group $\Gamma$ belongs to
$\mathrm{Tr}(\Gamma, G)$ for every group $G$ acting on $\Gamma$ by group automorphisms. -/
theorem IsInvariantTrace.diracIndicator :
    IsInvariantTrace G (Group.diracIndicator Γ : Γ → ℂ) :=
  ⟨IsPositiveType.diracIndicator, diracIndicator_one, isAutInvariant_diracIndicator⟩

/-- If $\chi : \Gamma \to^* \mathbb{Z}^\times$ is a group homomorphism whose complex-valued
character $\varphi_\chi(\gamma) = (\chi(\gamma) : \mathbb{C})$ is $G$-invariant, then
$\varphi_\chi \in \mathrm{Char}(\Gamma, G)$. -/
theorem isInvariantCharacter_intUnitsHom {χ : Γ →* ℤˣ}
    (hinv : IsAutInvariant G (fun γ : Γ ↦ ((χ γ : ℤ) : ℂ))) :
    IsInvariantCharacter G (fun γ : Γ ↦ ((χ γ : ℤ) : ℂ)) := by
  rw [isInvariantCharacter_iff_dominated_proportional]
  refine ⟨⟨isPositiveType_intUnitsHom χ, by simp, hinv⟩, fun ψ hψ _ hdom ↦ ?_⟩
  let φ : Γ → ℂ := fun γ ↦ ((χ γ : ℤ) : ℂ)
  have hφ_sq (γ : Γ) : φ γ * φ γ = 1 := by
    dsimp only [φ]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let θ : Γ → ℂ := φ * ψ
  have hθ : IsPositiveType θ := (isPositiveType_intUnitsHom χ).mul hψ
  have hdom1 : IsPositiveTypeDominated (fun _ ↦ 1) θ := by
    have h_eq : (fun _ : Γ ↦ (1 : ℂ)) - θ = φ * (φ - ψ) := by
      ext γ
      simp only [θ, Pi.sub_apply, Pi.mul_apply, mul_sub, hφ_sq γ]
    rw [isPositiveTypeDominated_iff, h_eq]
    exact (isPositiveType_intUnitsHom χ).mul hdom.isPositiveType_sub
  ext γ
  have hγ := apply_mul_eq_of_dominated_of_apply_eq_one rfl hθ hdom1 (k := γ) rfl 1
  have hθ1 : θ 1 = ((ψ 1).re : ℂ) := by
    simp [θ, φ, hψ.coe_re_one]
  rw [one_mul, hθ1] at hγ
  calc
    ψ γ = (φ γ * φ γ) * ψ γ := by rw [hφ_sq γ, one_mul]
    _ = φ γ * θ γ := by simp [θ, mul_assoc]
    _ = ((ψ 1).re • φ) γ := by
      rw [hγ]
      simp [Complex.real_smul, mul_comm]

end ConstOneAndDirac

section GroupCharacters

variable {Γ : Type*} [Group Γ]

/-- The constant function $1$ on any group $\Gamma$ belongs to $\mathrm{Char}(\Gamma)$. -/
theorem isGroupCharacter_const_one :
    IsGroupCharacter (fun _ : Γ ↦ (1 : ℂ)) :=
  isInvariantCharacter_const_one

/-- The Dirac indicator `Group.diracIndicator` on any group $\Gamma$ is a conjugation-invariant
group trace in $\mathrm{Tr}(\Gamma)$. -/
theorem isGroupTrace_diracIndicator :
    IsGroupTrace (diracIndicator Γ : Γ → ℂ) :=
  IsInvariantTrace.diracIndicator

/-- Every group homomorphism $\chi : \Gamma \to^* \mathbb{Z}^\times$ defines a Thoma group
character $\gamma \mapsto (\chi(\gamma) : \mathbb{C})$ in $\mathrm{Char}(\Gamma)$. -/
theorem isGroupCharacter_intUnitsHom (χ : Γ →* ℤˣ) :
    IsGroupCharacter (fun γ : Γ ↦ ((χ γ : ℤ) : ℂ)) :=
  isInvariantCharacter_intUnitsHom
    (isAutInvariant_conjAct_iff.mpr fun x y ↦ by simp [mul_comm])

end GroupCharacters

section PermWitnesses

/-- Inner conjugation on the non-abelian symmetric group
$S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$ acts non-trivially: conjugating $(1\,2)$ by $(0\,1)$
does not fix $(1\,2)$. -/
lemma exists_conjAct_permFin3_ne :
    ∃ (g : ConjAct (Equiv.Perm (Fin 3))) (γ : Equiv.Perm (Fin 3)), g • γ ≠ γ :=
  ⟨ConjAct.toConjAct (Equiv.swap 0 1), Equiv.swap 1 2, by decide⟩

/-- On $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, there exists a function that is not invariant
under inner conjugation. -/
lemma exists_not_isAutInvariant_permFin3 :
    ∃ φ : Equiv.Perm (Fin 3) → ℂ, ¬ IsAutInvariant (ConjAct (Equiv.Perm (Fin 3))) φ :=
  exists_not_isAutInvariant exists_conjAct_permFin3_ne

/-- On $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, the Dirac indicator vanishes at the
transposition $(0\,1)$ and is therefore not equal to $1$ there. -/
lemma diracIndicator_permFin3_swap_ne_one :
    (diracIndicator (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) : ℂ) ≠ 1 := by
  have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  rw [diracIndicator_of_ne_one hne]
  exact zero_ne_one

/-- On the non-abelian symmetric group $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, there exists a
function invariant under inner conjugation that does not equal $1$ at $(0\,1)$. -/
lemma exists_isAutInvariant_permFin3 :
    ∃ φ : Equiv.Perm (Fin 3) → ℂ,
      IsAutInvariant (ConjAct (Equiv.Perm (Fin 3))) φ ∧ φ (Equiv.swap 0 1) ≠ 1 :=
  ⟨diracIndicator (Equiv.Perm (Fin 3)), isAutInvariant_diracIndicator,
    diracIndicator_permFin3_swap_ne_one⟩

/-- On the non-abelian symmetric group $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, there exists a
conjugation-invariant trace that does not equal $1$ at $(0\,1)$. -/
lemma exists_isInvariantTrace_permFin3 :
    ∃ φ : Equiv.Perm (Fin 3) → ℂ,
      IsInvariantTrace (ConjAct (Equiv.Perm (Fin 3))) φ ∧ φ (Equiv.swap 0 1) ≠ 1 :=
  ⟨diracIndicator (Equiv.Perm (Fin 3)), IsInvariantTrace.diracIndicator,
    diracIndicator_permFin3_swap_ne_one⟩

/-- On the non-abelian symmetric group $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, there exists a
group trace in $\mathrm{Tr}(S_3)$ that does not equal $1$ at $(0\,1)$. -/
lemma exists_isGroupTrace_permFin3 :
    ∃ φ : Equiv.Perm (Fin 3) → ℂ, IsGroupTrace φ ∧ φ (Equiv.swap 0 1) ≠ 1 :=
  ⟨diracIndicator (Equiv.Perm (Fin 3)), isGroupTrace_diracIndicator,
    diracIndicator_permFin3_swap_ne_one⟩

/-- The alternating sign character $\varepsilon : S_3 \to \mathbb{C}$ on
$\mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$ sending even permutations to $1$ and odd permutations to
$-1$. -/
def permSignChar (σ : Equiv.Perm (Fin 3)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- Definitional unfolding of `Group.permSignChar`. -/
lemma permSignChar_def :
    permSignChar = fun σ : Equiv.Perm (Fin 3) ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) :=
  rfl

@[simp, grind =]
lemma permSignChar_apply (σ : Equiv.Perm (Fin 3)) :
    permSignChar σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) :=
  rfl

/-- On the transposition $(0\,1) \in S_3$, `Group.permSignChar` takes value $-1$. -/
lemma permSignChar_swap_eq_neg_one :
    permSignChar (Equiv.swap 0 1) = -1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp [permSignChar_apply, Equiv.Perm.sign_swap h01]

/-- The alternating sign character `Group.permSignChar` on
$S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$ is an extremal Thoma group character in
$\mathrm{Char}(S_3)$. -/
theorem isGroupCharacter_permSignChar :
    IsGroupCharacter permSignChar :=
  isGroupCharacter_intUnitsHom Equiv.Perm.sign

/-- On the non-abelian symmetric group $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, there exists an
extremal conjugation-invariant character that does not equal $1$ at $(0\,1)$. -/
lemma exists_isInvariantCharacter_permFin3 :
    ∃ φ : Equiv.Perm (Fin 3) → ℂ,
      IsInvariantCharacter (ConjAct (Equiv.Perm (Fin 3))) φ ∧ φ (Equiv.swap 0 1) ≠ 1 := by
  refine ⟨permSignChar, isGroupCharacter_permSignChar, ?_⟩
  rw [permSignChar_swap_eq_neg_one]
  norm_num

/-- On the non-abelian symmetric group $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, there exists a
Thoma group character in $\mathrm{Char}(S_3)$ that does not equal $1$ at $(0\,1)$. -/
lemma exists_isGroupCharacter_permFin3 :
    ∃ φ : Equiv.Perm (Fin 3) → ℂ, IsGroupCharacter φ ∧ φ (Equiv.swap 0 1) ≠ 1 :=
  exists_isInvariantCharacter_permFin3

end PermWitnesses

end Group
