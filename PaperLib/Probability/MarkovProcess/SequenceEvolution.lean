module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.InformationTheory.Hamming

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Context-Dependent Sequence Evolution CTMCs

Finite-alphabet continuous-time Markov chains (CTMCs) for sequence evolution on `Fin n → α`,
comparing context-dependent single-site substitution models (DSMs) against their underlying
independent-site models (ISMs). The module formalizes local context-dependent rate specifications,
conservative Q-matrices as `Matrix.IsMarkovGenerator` instances, the Kronecker-sum decomposition
and exact product-form transition matrix exponential of the independent-site model, finite
transition-set rate extrema, and single-jump exit-rate variation bounds. All results are proved
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.ContextDependentRates`, `ProbabilityTheory.ismModel`:
  context-dependent single-site substitution model and its independent-site specialization.
* `ProbabilityTheory.tgamma`, `ProbabilityTheory.siteExitRate`, `ProbabilityTheory.seqExitRate`,
  `ProbabilityTheory.siteExitRate_update_of_not_mem`:
  context-dependent transition rates, sitewise and total exit rates, and locality under updates.
* `ProbabilityTheory.dsmRateMatrix`, `ProbabilityTheory.isMarkovGenerator_dsmRateMatrix`,
  `ProbabilityTheory.departureRate_dsmRateMatrix`:
  context-dependent sequence-space rate matrix, Hamming-distance support, Markov generator
  property, and departure rate identity.
* `ProbabilityTheory.ismSiteRateMatrix`, `ProbabilityTheory.ismRateMatrix`,
  `ProbabilityTheory.singleSiteLiftMatrix`, `ProbabilityTheory.ismRateMatrix_eq_sum_singleSiteLift`,
  `ProbabilityTheory.exp_smul_ismRateMatrix_eq_prod`:
  independent-site single-site and joint rate matrices, Kronecker-sum decomposition, and exact
  product-form transition semigroup identity.
* `ProbabilityTheory.phiMax`, `ProbabilityTheory.phiMin`, `ProbabilityTheory.phiStar`,
  `ProbabilityTheory.gammaMax`, `ProbabilityTheory.gammaMin`, `ProbabilityTheory.gammaStar`,
  `ProbabilityTheory.tgammaMax`, `ProbabilityTheory.tgammaMin`,
  `ProbabilityTheory.abs_seqExitRate_update_sub_le`,
  `ProbabilityTheory.abs_seqExitRate_ismModel_update_sub_le`:
  finite-set rate extrema and single-jump total exit-rate variation bounds.
* `ProbabilityTheory.twoSiteBoolModel`:
  non-degenerate two-site binary context-dependent witness model.
-/

public section

open scoped Matrix BigOperators

namespace ProbabilityTheory

universe u

/-! ### 1. Context-dependent sequence evolution models -/

section Model

/-- A context-dependent single-site substitution model on sequences of length `n` over an alphabet
`α`. At site `i`, the base substitution rate from `a` to `b` is `gamma i a b`, modulated by a
positive local context factor `phi i x b` depending only on the entries of `x` in `context i`.
Both context neighborhoods and reverse influence sets have cardinality at most `contextSize + 1`. -/
structure ContextDependentRates (α : Type u) (n : ℕ) where
  /-- Base single-site substitution rate from state `a` to state `b` at site `i`. -/
  gamma : Fin n → α → α → ℝ
  /-- Context-dependent multiplicative rate modifier for changing site `i` of `x` to `b`. -/
  phi : Fin n → (Fin n → α) → α → ℝ
  /-- Set of sites whose states influence the substitution rates at site `i`. -/
  context : Fin n → Finset (Fin n)
  /-- Upper bound on the number of non-self sites in each context and each influence set. -/
  contextSize : ℕ
  /-- Positivity of off-diagonal base substitution rates. -/
  gamma_pos : ∀ i x b, x ≠ b → 0 < gamma i x b
  /-- Positivity of off-diagonal context rate modifiers. -/
  phi_pos : ∀ i x b, x i ≠ b → 0 < phi i x b
  /-- Every site lies in its own context neighborhood. -/
  mem_context_self : ∀ i, i ∈ context i
  /-- Uniform bound on context neighborhood sizes. -/
  context_card_le : ∀ i, (context i).card ≤ contextSize + 1
  /-- Uniform bound on reverse influence set sizes. -/
  influence_card_le : ∀ j, (Finset.univ.filter fun i ↦ j ∈ context i).card ≤ contextSize + 1
  /-- Locality: `phi i x b` depends on `x` only through coordinates in `context i`. -/
  phi_locality : ∀ i x y b, (∀ j ∈ context i, x j = y j) → phi i x b = phi i y b

variable {α : Type u} {n : ℕ}

/-- The independent-site model (ISM) associated with a context-dependent model `M`, obtained by
replacing all context modifiers with `1` and restricting every context neighborhood to `{i}`. -/
def ismModel (M : ContextDependentRates α n) : ContextDependentRates α n where
  gamma := M.gamma
  phi := fun _ _ _ ↦ 1
  context := fun i ↦ {i}
  contextSize := 0
  gamma_pos := M.gamma_pos
  phi_pos := fun _ _ _ _ ↦ zero_lt_one
  mem_context_self := fun i ↦ Finset.mem_singleton_self i
  context_card_le := fun _ ↦ by simp
  influence_card_le := fun j ↦ by
    have h : (Finset.univ.filter fun i : Fin n ↦ j ∈ ({i} : Finset (Fin n))) = {j} := by
      ext i; simp [eq_comm]
    rw [h]; simp
  phi_locality := fun _ _ _ _ _ ↦ rfl

/-- Base substitution rates of `ismModel M` agree with `M.gamma`. -/
@[simp] theorem ismModel_gamma (M : ContextDependentRates α n) :
    (ismModel M).gamma = M.gamma := by rfl

/-- Context modifiers of `ismModel M` are identically `1`. -/
@[simp] theorem ismModel_phi (M : ContextDependentRates α n) :
    (ismModel M).phi = fun _ _ _ ↦ 1 := by rfl

/-- Context neighborhoods of `ismModel M` are singletons `{i}`. -/
@[simp] theorem ismModel_context (M : ContextDependentRates α n) :
    (ismModel M).context = fun i ↦ {i} := by rfl

/-- Context size bound of `ismModel M` is `0`. -/
@[simp] theorem ismModel_contextSize (M : ContextDependentRates α n) :
    (ismModel M).contextSize = 0 := by rfl

end Model

/-! ### 2. Context-dependent rates and exit rates -/

section Rates

variable {α : Type u} {n : ℕ}

/-- Context-dependent substitution rate `γ̃_i(x, b) = γ_i(x_i, b) · φ_i(x, b)` for mutating
site `i` of sequence `x` to state `b`. -/
def tgamma (M : ContextDependentRates α n) (i : Fin n) (x : Fin n → α) (b : α) : ℝ :=
  M.gamma i (x i) b * M.phi i x b

/-- Definitional expansion of `tgamma`. -/
theorem tgamma_def (M : ContextDependentRates α n) (i : Fin n) (x : Fin n → α) (b : α) :
    tgamma M i x b = M.gamma i (x i) b * M.phi i x b := by rfl

/-- Evaluation lemma for `tgamma`. -/
@[simp] theorem tgamma_apply (M : ContextDependentRates α n) (i : Fin n) (x : Fin n → α) (b : α) :
    tgamma M i x b = M.gamma i (x i) b * M.phi i x b := by rfl

/-- Context-dependent transition rates are strictly positive for nontrivial substitutions. -/
theorem tgamma_pos (M : ContextDependentRates α n) {i : Fin n} {x : Fin n → α} {b : α}
    (hxb : x i ≠ b) : 0 < tgamma M i x b :=
  mul_pos (M.gamma_pos i (x i) b hxb) (M.phi_pos i x b hxb)

/-- On the independent-site model `ismModel M`, `tgamma` reduces to the base rate `M.gamma`. -/
theorem tgamma_ismModel (M : ContextDependentRates α n) (i : Fin n) (x : Fin n → α) (b : α) :
    tgamma (ismModel M) i x b = M.gamma i (x i) b := by
  simp

/-- Updating a site `s ∉ M.context i` leaves `tgamma M i x c` unchanged. -/
theorem tgamma_update_of_not_mem (M : ContextDependentRates α n) {i s : Fin n} {x : Fin n → α}
    {b c : α} (hs : s ∉ M.context i) :
    tgamma M i (Function.update x s b) c = tgamma M i x c := by
  have his : i ≠ s := fun h ↦ hs (h ▸ M.mem_context_self i)
  have hloc : ∀ j ∈ M.context i, Function.update x s b j = x j := fun j hj ↦
    Function.update_of_ne (by rintro rfl; exact hs hj) b x
  simp only [tgamma_apply, Function.update_of_ne his, M.phi_locality i _ x c hloc]

variable [Fintype α] [DecidableEq α]

/-- Total outgoing substitution rate at site `i` from sequence `x`. -/
def siteExitRate (M : ContextDependentRates α n) (i : Fin n) (x : Fin n → α) : ℝ :=
  ∑ b ∈ Finset.univ.erase (x i), tgamma M i x b

/-- Definitional expansion of `siteExitRate`. -/
theorem siteExitRate_def (M : ContextDependentRates α n) (i : Fin n) (x : Fin n → α) :
    siteExitRate M i x = ∑ b ∈ Finset.univ.erase (x i), tgamma M i x b := by rfl

/-- Every site exit rate is nonnegative. -/
theorem siteExitRate_nonneg (M : ContextDependentRates α n) (i : Fin n) (x : Fin n → α) :
    0 ≤ siteExitRate M i x := by
  rw [siteExitRate_def]
  exact Finset.sum_nonneg fun b hb ↦ (tgamma_pos M (Ne.symm (Finset.ne_of_mem_erase hb))).le

/-- Site exit rate of the independent-site model `ismModel M`. -/
theorem siteExitRate_ismModel (M : ContextDependentRates α n) (i : Fin n) (x : Fin n → α) :
    siteExitRate (ismModel M) i x = ∑ b ∈ Finset.univ.erase (x i), M.gamma i (x i) b := by
  simp [siteExitRate_def]

/-- Updating a site `s ∉ M.context i` leaves `siteExitRate M i x` unchanged. -/
theorem siteExitRate_update_of_not_mem (M : ContextDependentRates α n) {i s : Fin n}
    {x : Fin n → α} {b : α} (hs : s ∉ M.context i) :
    siteExitRate M i (Function.update x s b) = siteExitRate M i x := by
  have his : i ≠ s := fun h ↦ hs (h ▸ M.mem_context_self i)
  rw [siteExitRate_def, siteExitRate_def, Function.update_of_ne his]
  exact Finset.sum_congr rfl fun _ _ ↦ tgamma_update_of_not_mem M hs

/-- Total outgoing exit rate from sequence `x` across all sites. -/
def seqExitRate (M : ContextDependentRates α n) (x : Fin n → α) : ℝ :=
  ∑ i : Fin n, siteExitRate M i x

/-- Definitional expansion of `seqExitRate`. -/
theorem seqExitRate_def (M : ContextDependentRates α n) (x : Fin n → α) :
    seqExitRate M x = ∑ i : Fin n, siteExitRate M i x := by rfl

/-- The total sequence exit rate is nonnegative. -/
theorem seqExitRate_nonneg (M : ContextDependentRates α n) (x : Fin n → α) :
    0 ≤ seqExitRate M x := by
  rw [seqExitRate_def]
  exact Finset.sum_nonneg fun i _ ↦ siteExitRate_nonneg M i x

end Rates

/-! ### 3. Rate matrices, Markov generator properties, and ISM product semigroup -/

section RateMatrices

variable {α : Type u} {n : ℕ}

private lemma eq_update_iff_forall_ne {x y : Fin n → α} {i : Fin n} :
    y = Function.update x i (y i) ↔ ∀ j, j ≠ i → x j = y j := by
  constructor
  · intro h j hj; rw [h, Function.update_of_ne hj]
  · intro h; ext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, h j hj]

private lemma hammingDist_le_one_of_eq_update [DecidableEq α] {x y : Fin n → α} {i : Fin n}
    (h : y = Function.update x i (y i)) : hammingDist x y ≤ 1 := by
  have hsub : Finset.univ.filter (fun j ↦ x j ≠ y j) ⊆ {i} := by
    intro j hj
    rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]
    by_contra hji; exact hj.2 (eq_update_iff_forall_ne.mp h j hji)
  calc
    hammingDist x y = (Finset.univ.filter fun j ↦ x j ≠ y j).card := rfl
    _ ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton i

/-- Lift of a single-site operator `Q : Matrix α α ℝ` to act on coordinate `i` of sequences in
`Fin n → α` (and as the identity on all other coordinates). -/
def singleSiteLiftMatrix [DecidableEq α] (Q : Matrix α α ℝ) (i : Fin n) :
    Matrix (Fin n → α) (Fin n → α) ℝ :=
  fun x y ↦ if ∀ j, j ≠ i → x j = y j then Q (x i) (y i) else 0

/-- Definitional expansion of `singleSiteLiftMatrix`. -/
theorem singleSiteLiftMatrix_def [DecidableEq α] (Q : Matrix α α ℝ) (i : Fin n)
    (x y : Fin n → α) :
    singleSiteLiftMatrix Q i x y = if ∀ j, j ≠ i → x j = y j then Q (x i) (y i) else 0 := by rfl

/-- Evaluation lemma for `singleSiteLiftMatrix`. -/
@[simp] theorem singleSiteLiftMatrix_apply [DecidableEq α] (Q : Matrix α α ℝ) (i : Fin n)
    (x y : Fin n → α) :
    singleSiteLiftMatrix Q i x y = if ∀ j, j ≠ i → x j = y j then Q (x i) (y i) else 0 := by rfl

variable [Fintype α] [DecidableEq α]

/-- Sequence-space rate matrix (Q-matrix) of the context-dependent substitution model `M`.
Diagonal entries equal `-seqExitRate M x`; off-diagonal entries are supported on single-site
substitutions `y = Function.update x i (y i)` with rate `tgamma M i x (y i)`. -/
def dsmRateMatrix (M : ContextDependentRates α n) : Matrix (Fin n → α) (Fin n → α) ℝ :=
  fun x y ↦
    if x = y then -seqExitRate M x
    else ∑ i : Fin n, if y = Function.update x i (y i) then tgamma M i x (y i) else 0

/-- Definitional expansion of `dsmRateMatrix`. -/
theorem dsmRateMatrix_def (M : ContextDependentRates α n) (x y : Fin n → α) :
    dsmRateMatrix M x y =
      if x = y then -seqExitRate M x
      else ∑ i : Fin n, if y = Function.update x i (y i) then tgamma M i x (y i) else 0 := by rfl

/-- Diagonal entries of `dsmRateMatrix M` equal `-seqExitRate M x`. -/
theorem dsmRateMatrix_diag (M : ContextDependentRates α n) (x : Fin n → α) :
    dsmRateMatrix M x x = -seqExitRate M x := by
  rw [dsmRateMatrix_def, ite_eq_left rfl]

/-- Single-site off-diagonal entries of `dsmRateMatrix M` equal `tgamma M i x b`. -/
theorem dsmRateMatrix_update (M : ContextDependentRates α n) (x : Fin n → α) (i : Fin n)
    {b : α} (hb : x i ≠ b) :
    dsmRateMatrix M x (Function.update x i b) = tgamma M i x b := by
  have hne : x ≠ Function.update x i b := fun h ↦ hb (by simpa using congrFun h i)
  rw [dsmRateMatrix_def, ite_eq_right hne, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    refine ite_eq_right fun h ↦ hb ?_
    have hi := congrFun h i
    simp [Function.update_of_ne (Ne.symm hji)] at hi
    exact hi.symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pairs of sequences at Hamming distance greater than `1` have zero rate in `dsmRateMatrix M`. -/
theorem dsmRateMatrix_eq_zero_of_one_lt_hammingDist (M : ContextDependentRates α n)
    {x y : Fin n → α} (h : 1 < hammingDist x y) : dsmRateMatrix M x y = 0 := by
  have hne : x ≠ y := by rintro rfl; simp at h
  rw [dsmRateMatrix_def, ite_eq_right hne]
  exact Finset.sum_eq_zero fun _ _ ↦
    ite_eq_right fun hupd ↦ absurd (hammingDist_le_one_of_eq_update hupd) (not_le_of_gt h)

private lemma sum_update_indicator (M : ContextDependentRates α n) (x : Fin n → α) (i : Fin n) :
    ∑ y ∈ Finset.univ.erase x,
      (if y = Function.update x i (y i) then tgamma M i x (y i) else 0) =
      siteExitRate M i x := by
  rw [siteExitRate_def, ← Finset.sum_filter]
  refine Finset.sum_bij (fun y _ ↦ y i) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_erase] at hy
    refine Finset.mem_erase.mpr ⟨fun h ↦ hy.1.1 ?_, Finset.mem_univ _⟩
    rw [hy.2, h, Function.update_eq_self]
  · intro y₁ hy₁ y₂ hy₂ hval
    rw [Finset.mem_filter] at hy₁ hy₂; rw [hy₁.2, hy₂.2, hval]
  · intro b hb
    refine ⟨Function.update x i b, ?_, by simp⟩
    rw [Finset.mem_filter, Finset.mem_erase]
    have hbx : b ≠ x i := Finset.ne_of_mem_erase hb
    exact ⟨⟨fun h ↦ hbx (by simpa using congrFun h i), Finset.mem_univ _⟩, by simp⟩
  · intro _ _; rfl

/-- `dsmRateMatrix M` is a conservative finite-state Markov generator. -/
theorem isMarkovGenerator_dsmRateMatrix (M : ContextDependentRates α n) :
    (dsmRateMatrix M).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr ?_, ?_⟩
  · intro x y hxy
    rw [dsmRateMatrix_def, ite_eq_right hxy]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs with hupd
    · have hxi : x i ≠ y i := fun h ↦ hxy (by rw [hupd, ← h, Function.update_eq_self])
      exact (tgamma_pos M hxi).le
    · exact le_rfl
  · intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), dsmRateMatrix_diag]
    have htail : ∑ y ∈ Finset.univ.erase x, dsmRateMatrix M x y = seqExitRate M x := by
      calc
        ∑ y ∈ Finset.univ.erase x, dsmRateMatrix M x y
            = ∑ y ∈ Finset.univ.erase x,
                ∑ i : Fin n,
                  if y = Function.update x i (y i) then tgamma M i x (y i) else 0 :=
              Finset.sum_congr rfl fun y hy ↦ by
                rw [dsmRateMatrix_def, ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hy))]
        _ = ∑ i : Fin n, ∑ y ∈ Finset.univ.erase x,
              if y = Function.update x i (y i) then tgamma M i x (y i) else 0 := Finset.sum_comm
        _ = ∑ i : Fin n, siteExitRate M i x :=
              Finset.sum_congr rfl fun i _ ↦ sum_update_indicator M x i
        _ = seqExitRate M x := by rw [seqExitRate_def]
    rw [htail, neg_add_cancel]

/-- The Markov generator departure rate of `dsmRateMatrix M` at `x` equals `seqExitRate M x`. -/
theorem departureRate_dsmRateMatrix (M : ContextDependentRates α n) (x : Fin n → α) :
    Matrix.departureRate (dsmRateMatrix M) x = seqExitRate M x := by
  rw [(isMarkovGenerator_dsmRateMatrix M).departureRate_eq_neg_diag x, dsmRateMatrix_diag, neg_neg]

/-- Single-site rate matrix at site `i` for the independent-site model associated with `M`. -/
def ismSiteRateMatrix (M : ContextDependentRates α n) (i : Fin n) : Matrix α α ℝ :=
  fun a b ↦ if a = b then -∑ c ∈ Finset.univ.erase a, M.gamma i a c else M.gamma i a b

/-- Definitional expansion of `ismSiteRateMatrix`. -/
theorem ismSiteRateMatrix_def (M : ContextDependentRates α n) (i : Fin n) (a b : α) :
    ismSiteRateMatrix M i a b =
      if a = b then -∑ c ∈ Finset.univ.erase a, M.gamma i a c else M.gamma i a b := by rfl

/-- Evaluation lemma for `ismSiteRateMatrix`. -/
@[simp] theorem ismSiteRateMatrix_apply (M : ContextDependentRates α n) (i : Fin n) (a b : α) :
    ismSiteRateMatrix M i a b =
      if a = b then -∑ c ∈ Finset.univ.erase a, M.gamma i a c else M.gamma i a b := by rfl

/-- Every single-site ISM rate matrix `ismSiteRateMatrix M i` is a Markov generator. -/
theorem isMarkovGenerator_ismSiteRateMatrix (M : ContextDependentRates α n) (i : Fin n) :
    (ismSiteRateMatrix M i).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr ?_, ?_⟩
  · intro a b hab; rw [ismSiteRateMatrix_def, ite_eq_right hab]; exact (M.gamma_pos i a b hab).le
  · intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ismSiteRateMatrix_def, ite_eq_left rfl]
    have hsum : ∑ b ∈ Finset.univ.erase a, ismSiteRateMatrix M i a b =
        ∑ c ∈ Finset.univ.erase a, M.gamma i a c :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [ismSiteRateMatrix_def, ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hb))]
    rw [hsum, neg_add_cancel]

/-- The departure rate of `ismSiteRateMatrix M i` at state `a` is the sum of off-diagonal base
rates out of `a`. -/
theorem departureRate_ismSiteRateMatrix (M : ContextDependentRates α n) (i : Fin n) (a : α) :
    Matrix.departureRate (ismSiteRateMatrix M i) a = ∑ c ∈ Finset.univ.erase a, M.gamma i a c := by
  rw [(isMarkovGenerator_ismSiteRateMatrix M i).departureRate_eq_neg_diag a,
    ismSiteRateMatrix_def, ite_eq_left rfl, neg_neg]

/-- Joint sequence-space rate matrix of the independent-site model `ismModel M`. -/
def ismRateMatrix (M : ContextDependentRates α n) : Matrix (Fin n → α) (Fin n → α) ℝ :=
  dsmRateMatrix (ismModel M)

/-- Definitional expansion of `ismRateMatrix`. -/
theorem ismRateMatrix_def (M : ContextDependentRates α n) :
    ismRateMatrix M = dsmRateMatrix (ismModel M) := by rfl

/-- `ismRateMatrix M` is a Markov generator. -/
theorem isMarkovGenerator_ismRateMatrix (M : ContextDependentRates α n) :
    (ismRateMatrix M).IsMarkovGenerator :=
  isMarkovGenerator_dsmRateMatrix (ismModel M)

/-- The departure rate of `ismRateMatrix M` at `x` equals `seqExitRate (ismModel M) x`. -/
theorem departureRate_ismRateMatrix (M : ContextDependentRates α n) (x : Fin n → α) :
    Matrix.departureRate (ismRateMatrix M) x = seqExitRate (ismModel M) x :=
  departureRate_dsmRateMatrix (ismModel M) x

/-- **Kronecker-sum decomposition of the ISM generator**: `ismRateMatrix M` decomposes as the sum
of the single-site lifts of `ismSiteRateMatrix M i`. -/
theorem ismRateMatrix_eq_sum_singleSiteLift (M : ContextDependentRates α n) :
    ismRateMatrix M = ∑ i : Fin n, singleSiteLiftMatrix (ismSiteRateMatrix M i) i := by
  ext x y
  rw [ismRateMatrix_def, dsmRateMatrix_def, Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [seqExitRate_def, siteExitRate_ismModel]
  · rw [ite_eq_right hxy]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [singleSiteLiftMatrix_apply]
    by_cases hcoord : ∀ j, j ≠ i → x j = y j
    · have hupd : y = Function.update x i (y i) := eq_update_iff_forall_ne.mpr hcoord
      have hxi : x i ≠ y i := fun h ↦ hxy <| funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact h
        · exact hcoord j hj
      rw [ite_eq_left hupd, ite_eq_left hcoord, tgamma_ismModel, ismSiteRateMatrix_def,
        ite_eq_right hxi]
    · have hupd : y ≠ Function.update x i (y i) :=
        fun h ↦ hcoord (eq_update_iff_forall_ne.mp h)
      rw [ite_eq_right hupd, ite_eq_right hcoord]

private lemma prod_mul_singleSiteLift (f : Fin n → Matrix α α ℝ) (Q : Matrix α α ℝ) (i : Fin n)
    (x y : Fin n → α) :
    ((Matrix.of fun u v : Fin n → α ↦ ∏ j : Fin n, f j (u j) (v j)) *
      singleSiteLiftMatrix Q i) x y =
      (∏ j ∈ Finset.univ.erase i, f j (x j) (y j)) * (f i * Q) (x i) (y i) := by
  rw [Matrix.mul_apply]
  have hsum :
      ∑ z : Fin n → α, (∏ j : Fin n, f j (x j) (z j)) * singleSiteLiftMatrix Q i z y =
        ∑ c : α, (∏ j : Fin n, f j (x j) (Function.update y i c j)) * Q c (y i) := by
    have hfilter :
        ∑ z : Fin n → α, (∏ j : Fin n, f j (x j) (z j)) * singleSiteLiftMatrix Q i z y =
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → α ↦ ∀ j, j ≠ i → z j = y j),
            (∏ j : Fin n, f j (x j) (z j)) * Q (z i) (y i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [singleSiteLiftMatrix_apply]; split_ifs <;> simp
    rw [hfilter]
    refine Finset.sum_bij (fun z _ ↦ z i) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ hval
      rw [Finset.mem_filter] at hz₁ hz₂
      ext j; by_cases hj : j = i
      · subst hj; exact hval
      · rw [hz₁.2 j hj, hz₂.2 j hj]
    · intro c _
      refine ⟨Function.update y i c, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun j hj ↦ Function.update_of_ne hj c y⟩, by simp⟩
    · intro z hz
      rw [Finset.mem_filter] at hz
      have hzeq : Function.update y i (z i) = z := by
        ext j; by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj, hz.2 j hj]
      rw [hzeq]
  calc
    ((Matrix.of fun u v : Fin n → α ↦ ∏ j : Fin n, f j (u j) (v j)) *
        singleSiteLiftMatrix Q i) x y
        = ∑ z : Fin n → α, (∏ j : Fin n, f j (x j) (z j)) * singleSiteLiftMatrix Q i z y := rfl
    _ = ∑ c : α, (∏ j : Fin n, f j (x j) (Function.update y i c j)) * Q c (y i) := hsum
    _ = ∑ c : α,
          ((∏ j ∈ Finset.univ.erase i, f j (x j) (y j)) * f i (x i) c) * Q c (y i) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            Function.update_self, mul_comm (f i (x i) c)]
          congr 2
          exact Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    _ = (∏ j ∈ Finset.univ.erase i, f j (x j) (y j)) * ∑ c : α, f i (x i) c * Q c (y i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∏ j ∈ Finset.univ.erase i, f j (x j) (y j)) * (f i * Q) (x i) (y i) := rfl

private lemma hasDerivAt_exp_smul_entry {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (a b : S) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) a b)
      ((NormedSpace.exp (t • Q) * Q) a b) t :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul Q t) a) b

private lemma hasDerivAt_exp_smul_entry_left {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (a b : S) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) a b)
      ((Q * NormedSpace.exp (t • Q)) a b) t :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul_left Q t) a) b

/-- **Product-form transition matrix of the independent-site model**: the matrix exponential of
`T • ismRateMatrix M` factorizes entrywise as the product of the single-site matrix exponentials
`NormedSpace.exp (T • ismSiteRateMatrix M i)`. -/
theorem exp_smul_ismRateMatrix_eq_prod (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) :
    NormedSpace.exp (T • ismRateMatrix M) x y =
      ∏ i : Fin n, NormedSpace.exp (T • ismSiteRateMatrix M i) (x i) (y i) := by
  set Q : Matrix (Fin n → α) (Fin n → α) ℝ := ismRateMatrix M
  set P : ℝ → Matrix (Fin n → α) (Fin n → α) ℝ :=
    fun t ↦ Matrix.of fun u v ↦
      ∏ i : Fin n, NormedSpace.exp (t • ismSiteRateMatrix M i) (u i) (v i)
  have hP0 : P 0 = 1 := by
    ext u v
    simp only [P, Matrix.of_apply, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv]
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by by_contra h; push Not at h; exact huv (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hP_deriv : ∀ t u v, HasDerivAt (fun s ↦ P s u v) ((P t * Q) u v) t := by
    intro t u v
    have hprod :
        HasDerivAt (fun s ↦ ∏ i : Fin n, NormedSpace.exp (s • ismSiteRateMatrix M i) (u i) (v i))
          (∑ i : Fin n,
            (∏ j ∈ Finset.univ.erase i, NormedSpace.exp (t • ismSiteRateMatrix M j) (u j) (v j)) *
              (NormedSpace.exp (t • ismSiteRateMatrix M i) * ismSiteRateMatrix M i) (u i) (v i))
          t := by
      simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦
        hasDerivAt_exp_smul_entry (ismSiteRateMatrix M i) t (u i) (v i)
    have hrhs :
        (P t * Q) u v =
          ∑ i : Fin n,
            (∏ j ∈ Finset.univ.erase i, NormedSpace.exp (t • ismSiteRateMatrix M j) (u j) (v j)) *
              (NormedSpace.exp (t • ismSiteRateMatrix M i) *
                ismSiteRateMatrix M i) (u i) (v i) := by
      calc
        (P t * Q) u v
            = (P t * ∑ i : Fin n, singleSiteLiftMatrix (ismSiteRateMatrix M i) i) u v := by
                rw [show Q = ∑ i : Fin n, singleSiteLiftMatrix (ismSiteRateMatrix M i) i from
                  ismRateMatrix_eq_sum_singleSiteLift M]
        _ = (∑ i : Fin n, P t * singleSiteLiftMatrix (ismSiteRateMatrix M i) i) u v := by
              rw [Matrix.mul_sum]
        _ = ∑ i : Fin n, (P t * singleSiteLiftMatrix (ismSiteRateMatrix M i) i) u v :=
              Matrix.sum_apply _ _ _ _
        _ = _ := Finset.sum_congr rfl fun i _ ↦
              prod_mul_singleSiteLift (fun j ↦ NormedSpace.exp (t • ismSiteRateMatrix M j))
                (ismSiteRateMatrix M i) i u v
    rw [hrhs]; exact hprod
  have hG_eq : P T * NormedSpace.exp ((-T) • Q) = 1 := by
    ext u v
    have hconst :
        (P T * NormedSpace.exp ((-T) • Q)) u v = (P 0 * NormedSpace.exp ((0 : ℝ) • Q)) u v := by
      let g : ℝ → ℝ := fun t ↦ (P t * NormedSpace.exp ((-t) • Q)) u v
      have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
        intro t
        have hterm :
            ∀ z : Fin n → α,
              HasDerivAt (fun s ↦ P s u z * NormedSpace.exp ((-s) • Q) z v)
                ((P t * Q) u z * NormedSpace.exp ((-t) • Q) z v +
                  P t u z * (-(Q * NormedSpace.exp ((-t) • Q)) z v)) t := fun z ↦ by
          have hE : HasDerivAt (fun s ↦ NormedSpace.exp ((-s) • Q) z v)
              (-(Q * NormedSpace.exp ((-t) • Q)) z v) t := by
            simpa [Function.comp_def] using
              HasDerivAt.comp t (hasDerivAt_exp_smul_entry_left Q (-t) z v) (hasDerivAt_neg t)
          exact (hP_deriv t u z).mul hE
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun z _ ↦ hterm z
        have hzero :
            ∑ z : Fin n → α,
              ((P t * Q) u z * NormedSpace.exp ((-t) • Q) z v +
                P t u z * (-(Q * NormedSpace.exp ((-t) • Q)) z v)) = 0 := by
          calc
            _ = ((P t * Q) * NormedSpace.exp ((-t) • Q)) u v -
                  (P t * (Q * NormedSpace.exp ((-t) • Q))) u v := by
                simp [Matrix.mul_apply, Finset.sum_add_distrib, sub_eq_add_neg,
                  Finset.sum_neg_distrib]
            _ = 0 := by rw [Matrix.mul_assoc, sub_self]
        rwa [hzero] at hsum
      simpa [g] using is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
        (fun t ↦ (hderiv t).deriv) T 0
    rw [hconst, hP0, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  have hmat : NormedSpace.exp (T • Q) = P T := by
    calc
      NormedSpace.exp (T • Q) = 1 * NormedSpace.exp (T • Q) := (Matrix.one_mul _).symm
      _ = (P T * NormedSpace.exp ((-T) • Q)) * NormedSpace.exp (T • Q) := by rw [hG_eq]
      _ = P T * (NormedSpace.exp ((-T) • Q) * NormedSpace.exp (T • Q)) := Matrix.mul_assoc _ _ _
      _ = P T * NormedSpace.exp (((-T) + T) • Q) := by rw [← Matrix.exp_add_smul Q (-T) T]
      _ = P T := by simp
  rw [hmat]; rfl

end RateMatrices

/-! ### 4. Rate extrema and single-jump exit-rate variation bounds -/

section ExtremaAndVariation

/-- Finite set of nontrivial single-site transitions `(i, a, b)` with `a ≠ b`. -/
def siteTransitions (α : Type u) [Fintype α] [DecidableEq α] (n : ℕ) :
    Finset (Fin n × α × α) :=
  Finset.univ.filter fun p ↦ p.2.1 ≠ p.2.2

/-- Finite set of nontrivial context-dependent transitions `(i, x, b)` with `x i ≠ b`. -/
def seqTransitions (α : Type u) [Fintype α] [DecidableEq α] (n : ℕ) :
    Finset (Fin n × (Fin n → α) × α) :=
  Finset.univ.filter fun p ↦ p.2.1 p.1 ≠ p.2.2

variable {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}

/-- Definitional expansion of `siteTransitions`. -/
theorem siteTransitions_def :
    siteTransitions α n = Finset.univ.filter fun p : Fin n × α × α ↦ p.2.1 ≠ p.2.2 := by rfl

/-- Membership criterion for `siteTransitions`. -/
@[simp] theorem mem_siteTransitions {p : Fin n × α × α} :
    p ∈ siteTransitions α n ↔ p.2.1 ≠ p.2.2 := by simp [siteTransitions_def]

/-- `siteTransitions α n` is nonempty whenever `0 < n` and `1 < Fintype.card α`. -/
theorem siteTransitions_nonempty (hn : 0 < n) (ha : 1 < Fintype.card α) :
    (siteTransitions α n).Nonempty := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp ha
  exact ⟨(⟨0, hn⟩, a, b), mem_siteTransitions.mpr hab⟩

/-- Definitional expansion of `seqTransitions`. -/
theorem seqTransitions_def :
    seqTransitions α n =
      Finset.univ.filter fun p : Fin n × (Fin n → α) × α ↦ p.2.1 p.1 ≠ p.2.2 := by rfl

/-- Membership criterion for `seqTransitions`. -/
@[simp] theorem mem_seqTransitions {p : Fin n × (Fin n → α) × α} :
    p ∈ seqTransitions α n ↔ p.2.1 p.1 ≠ p.2.2 := by simp [seqTransitions_def]

/-- `seqTransitions α n` is nonempty whenever `0 < n` and `1 < Fintype.card α`. -/
theorem seqTransitions_nonempty (hn : 0 < n) (ha : 1 < Fintype.card α) :
    (seqTransitions α n).Nonempty := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp ha
  exact ⟨(⟨0, hn⟩, fun _ ↦ a, b), mem_seqTransitions.mpr hab⟩

/-- Maximum context modifier `φ_i(x, b)` over all nontrivial transitions `x i ≠ b` (or `0` when
no nontrivial transitions exist). -/
def phiMax (M : ContextDependentRates α n) : ℝ :=
  if h : (seqTransitions α n).Nonempty then
    (seqTransitions α n).sup' h fun p ↦ M.phi p.1 p.2.1 p.2.2
  else 0

/-- Definitional expansion of `phiMax`. -/
theorem phiMax_def (M : ContextDependentRates α n) :
    phiMax M = if h : (seqTransitions α n).Nonempty then
      (seqTransitions α n).sup' h fun p ↦ M.phi p.1 p.2.1 p.2.2 else 0 := by rfl

/-- Minimum context modifier `φ_i(x, b)` over all nontrivial transitions `x i ≠ b` (or `0` when
no nontrivial transitions exist). -/
def phiMin (M : ContextDependentRates α n) : ℝ :=
  if h : (seqTransitions α n).Nonempty then
    (seqTransitions α n).inf' h fun p ↦ M.phi p.1 p.2.1 p.2.2
  else 0

/-- Definitional expansion of `phiMin`. -/
theorem phiMin_def (M : ContextDependentRates α n) :
    phiMin M = if h : (seqTransitions α n).Nonempty then
      (seqTransitions α n).inf' h fun p ↦ M.phi p.1 p.2.1 p.2.2 else 0 := by rfl

/-- Dynamic range `φ_* = φ_max / φ_min` of the context modifiers. -/
noncomputable def phiStar (M : ContextDependentRates α n) : ℝ := phiMax M / phiMin M

/-- Definitional expansion of `phiStar`. -/
theorem phiStar_def (M : ContextDependentRates α n) :
    phiStar M = phiMax M / phiMin M := by rfl

/-- Maximum base rate `γ_i(a, b)` over all nontrivial transitions `a ≠ b` (or `0` when empty). -/
def gammaMax (M : ContextDependentRates α n) : ℝ :=
  if h : (siteTransitions α n).Nonempty then
    (siteTransitions α n).sup' h fun p ↦ M.gamma p.1 p.2.1 p.2.2
  else 0

/-- Definitional expansion of `gammaMax`. -/
theorem gammaMax_def (M : ContextDependentRates α n) :
    gammaMax M = if h : (siteTransitions α n).Nonempty then
      (siteTransitions α n).sup' h fun p ↦ M.gamma p.1 p.2.1 p.2.2 else 0 := by rfl

/-- Minimum base rate `γ_i(a, b)` over all nontrivial transitions `a ≠ b` (or `0` when empty). -/
def gammaMin (M : ContextDependentRates α n) : ℝ :=
  if h : (siteTransitions α n).Nonempty then
    (siteTransitions α n).inf' h fun p ↦ M.gamma p.1 p.2.1 p.2.2
  else 0

/-- Definitional expansion of `gammaMin`. -/
theorem gammaMin_def (M : ContextDependentRates α n) :
    gammaMin M = if h : (siteTransitions α n).Nonempty then
      (siteTransitions α n).inf' h fun p ↦ M.gamma p.1 p.2.1 p.2.2 else 0 := by rfl

/-- Dynamic range `γ_* = γ_max / γ_min` of the base substitution rates. -/
noncomputable def gammaStar (M : ContextDependentRates α n) : ℝ := gammaMax M / gammaMin M

/-- Definitional expansion of `gammaStar`. -/
theorem gammaStar_def (M : ContextDependentRates α n) :
    gammaStar M = gammaMax M / gammaMin M := by rfl

/-- Maximum context-dependent rate `γ̃_i(x, b)` over all nontrivial transitions `x i ≠ b`
(or `0` when empty). -/
def tgammaMax (M : ContextDependentRates α n) : ℝ :=
  if h : (seqTransitions α n).Nonempty then
    (seqTransitions α n).sup' h fun p ↦ tgamma M p.1 p.2.1 p.2.2
  else 0

/-- Definitional expansion of `tgammaMax`. -/
theorem tgammaMax_def (M : ContextDependentRates α n) :
    tgammaMax M = if h : (seqTransitions α n).Nonempty then
      (seqTransitions α n).sup' h fun p ↦ tgamma M p.1 p.2.1 p.2.2 else 0 := by rfl

/-- Minimum context-dependent rate `γ̃_i(x, b)` over all nontrivial transitions `x i ≠ b`
(or `0` when empty). -/
def tgammaMin (M : ContextDependentRates α n) : ℝ :=
  if h : (seqTransitions α n).Nonempty then
    (seqTransitions α n).inf' h fun p ↦ tgamma M p.1 p.2.1 p.2.2
  else 0

/-- Definitional expansion of `tgammaMin`. -/
theorem tgammaMin_def (M : ContextDependentRates α n) :
    tgammaMin M = if h : (seqTransitions α n).Nonempty then
      (seqTransitions α n).inf' h fun p ↦ tgamma M p.1 p.2.1 p.2.2 else 0 := by rfl

/-- Upper bound `M.phi i x b ≤ phiMax M` for any nontrivial transition `x i ≠ b`. -/
theorem le_phiMax (M : ContextDependentRates α n) {i : Fin n} {x : Fin n → α} {b : α}
    (hxb : x i ≠ b) : M.phi i x b ≤ phiMax M := by
  have hmem : (i, x, b) ∈ seqTransitions α n := mem_seqTransitions.mpr hxb
  rw [phiMax_def, dite_eq_left ⟨(i, x, b), hmem⟩]
  exact Finset.le_sup' (fun p : Fin n × (Fin n → α) × α ↦ M.phi p.1 p.2.1 p.2.2) hmem

/-- Lower bound `phiMin M ≤ M.phi i x b` for any nontrivial transition `x i ≠ b`. -/
theorem phiMin_le (M : ContextDependentRates α n) {i : Fin n} {x : Fin n → α} {b : α}
    (hxb : x i ≠ b) : phiMin M ≤ M.phi i x b := by
  have hmem : (i, x, b) ∈ seqTransitions α n := mem_seqTransitions.mpr hxb
  rw [phiMin_def, dite_eq_left ⟨(i, x, b), hmem⟩]
  exact Finset.inf'_le (fun p : Fin n × (Fin n → α) × α ↦ M.phi p.1 p.2.1 p.2.2) hmem

/-- `phiMin M ≤ phiMax M`. -/
theorem phiMin_le_phiMax (M : ContextDependentRates α n) : phiMin M ≤ phiMax M := by
  rw [phiMin_def, phiMax_def]; split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (Finset.inf'_le (fun q : Fin n × (Fin n → α) × α ↦ M.phi q.1 q.2.1 q.2.2) hp).trans
      (Finset.le_sup' (fun q : Fin n × (Fin n → α) × α ↦ M.phi q.1 q.2.1 q.2.2) hp)
  · exact le_rfl

/-- Strict positivity of `phiMin M` when `0 < n` and `1 < Fintype.card α`. -/
theorem phiMin_pos (M : ContextDependentRates α n) (hn : 0 < n) (ha : 1 < Fintype.card α) :
    0 < phiMin M := by
  rw [phiMin_def, dite_eq_left (seqTransitions_nonempty hn ha), Finset.lt_inf'_iff]
  exact fun p hp ↦ M.phi_pos p.1 p.2.1 p.2.2 (mem_seqTransitions.mp hp)

/-- Strict positivity of `phiMax M` when `0 < n` and `1 < Fintype.card α`. -/
theorem phiMax_pos (M : ContextDependentRates α n) (hn : 0 < n) (ha : 1 < Fintype.card α) :
    0 < phiMax M :=
  (phiMin_pos M hn ha).trans_le (phiMin_le_phiMax M)

/-- The context modifier ratio satisfies `1 ≤ phiStar M` when `0 < n` and `1 < Fintype.card α`. -/
theorem one_le_phiStar (M : ContextDependentRates α n) (hn : 0 < n) (ha : 1 < Fintype.card α) :
    1 ≤ phiStar M := by
  rw [phiStar_def, one_le_div (phiMin_pos M hn ha)]; exact phiMin_le_phiMax M

/-- Upper bound `M.gamma i a b ≤ gammaMax M` for any nontrivial transition `a ≠ b`. -/
theorem le_gammaMax (M : ContextDependentRates α n) {i : Fin n} {a b : α} (hab : a ≠ b) :
    M.gamma i a b ≤ gammaMax M := by
  have hmem : (i, a, b) ∈ siteTransitions α n := mem_siteTransitions.mpr hab
  rw [gammaMax_def, dite_eq_left ⟨(i, a, b), hmem⟩]
  exact Finset.le_sup' (fun p : Fin n × α × α ↦ M.gamma p.1 p.2.1 p.2.2) hmem

/-- Lower bound `gammaMin M ≤ M.gamma i a b` for any nontrivial transition `a ≠ b`. -/
theorem gammaMin_le (M : ContextDependentRates α n) {i : Fin n} {a b : α} (hab : a ≠ b) :
    gammaMin M ≤ M.gamma i a b := by
  have hmem : (i, a, b) ∈ siteTransitions α n := mem_siteTransitions.mpr hab
  rw [gammaMin_def, dite_eq_left ⟨(i, a, b), hmem⟩]
  exact Finset.inf'_le (fun p : Fin n × α × α ↦ M.gamma p.1 p.2.1 p.2.2) hmem

/-- `gammaMin M ≤ gammaMax M`. -/
theorem gammaMin_le_gammaMax (M : ContextDependentRates α n) : gammaMin M ≤ gammaMax M := by
  rw [gammaMin_def, gammaMax_def]; split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (Finset.inf'_le (fun q : Fin n × α × α ↦ M.gamma q.1 q.2.1 q.2.2) hp).trans
      (Finset.le_sup' (fun q : Fin n × α × α ↦ M.gamma q.1 q.2.1 q.2.2) hp)
  · exact le_rfl

/-- Strict positivity of `gammaMin M` when `0 < n` and `1 < Fintype.card α`. -/
theorem gammaMin_pos (M : ContextDependentRates α n) (hn : 0 < n) (ha : 1 < Fintype.card α) :
    0 < gammaMin M := by
  rw [gammaMin_def, dite_eq_left (siteTransitions_nonempty hn ha), Finset.lt_inf'_iff]
  exact fun p hp ↦ M.gamma_pos p.1 p.2.1 p.2.2 (mem_siteTransitions.mp hp)

/-- Strict positivity of `gammaMax M` when `0 < n` and `1 < Fintype.card α`. -/
theorem gammaMax_pos (M : ContextDependentRates α n) (hn : 0 < n) (ha : 1 < Fintype.card α) :
    0 < gammaMax M :=
  (gammaMin_pos M hn ha).trans_le (gammaMin_le_gammaMax M)

/-- The base rate ratio satisfies `1 ≤ gammaStar M` when `0 < n` and `1 < Fintype.card α`. -/
theorem one_le_gammaStar (M : ContextDependentRates α n) (hn : 0 < n) (ha : 1 < Fintype.card α) :
    1 ≤ gammaStar M := by
  rw [gammaStar_def, one_le_div (gammaMin_pos M hn ha)]; exact gammaMin_le_gammaMax M

/-- Upper bound `tgamma M i x b ≤ tgammaMax M` for any nontrivial transition `x i ≠ b`. -/
theorem le_tgammaMax (M : ContextDependentRates α n) {i : Fin n} {x : Fin n → α} {b : α}
    (hxb : x i ≠ b) : tgamma M i x b ≤ tgammaMax M := by
  have hmem : (i, x, b) ∈ seqTransitions α n := mem_seqTransitions.mpr hxb
  rw [tgammaMax_def, dite_eq_left ⟨(i, x, b), hmem⟩]
  exact Finset.le_sup' (fun p : Fin n × (Fin n → α) × α ↦ tgamma M p.1 p.2.1 p.2.2) hmem

/-- Lower bound `tgammaMin M ≤ tgamma M i x b` for any nontrivial transition `x i ≠ b`. -/
theorem tgammaMin_le (M : ContextDependentRates α n) {i : Fin n} {x : Fin n → α} {b : α}
    (hxb : x i ≠ b) : tgammaMin M ≤ tgamma M i x b := by
  have hmem : (i, x, b) ∈ seqTransitions α n := mem_seqTransitions.mpr hxb
  rw [tgammaMin_def, dite_eq_left ⟨(i, x, b), hmem⟩]
  exact Finset.inf'_le (fun p : Fin n × (Fin n → α) × α ↦ tgamma M p.1 p.2.1 p.2.2) hmem

/-- `tgammaMin M ≤ tgammaMax M`. -/
theorem tgammaMin_le_tgammaMax (M : ContextDependentRates α n) : tgammaMin M ≤ tgammaMax M := by
  rw [tgammaMin_def, tgammaMax_def]; split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (Finset.inf'_le (fun q : Fin n × (Fin n → α) × α ↦ tgamma M q.1 q.2.1 q.2.2) hp).trans
      (Finset.le_sup' (fun q : Fin n × (Fin n → α) × α ↦ tgamma M q.1 q.2.1 q.2.2) hp)
  · exact le_rfl

/-- Strict positivity of `tgammaMin M` when `0 < n` and `1 < Fintype.card α`. -/
theorem tgammaMin_pos (M : ContextDependentRates α n) (hn : 0 < n) (ha : 1 < Fintype.card α) :
    0 < tgammaMin M := by
  rw [tgammaMin_def, dite_eq_left (seqTransitions_nonempty hn ha), Finset.lt_inf'_iff]
  exact fun p hp ↦ tgamma_pos M (mem_seqTransitions.mp hp)

/-- Strict positivity of `tgammaMax M` when `0 < n` and `1 < Fintype.card α`. -/
theorem tgammaMax_pos (M : ContextDependentRates α n) (hn : 0 < n) (ha : 1 < Fintype.card α) :
    0 < tgammaMax M :=
  (tgammaMin_pos M hn ha).trans_le (tgammaMin_le_tgammaMax M)

/-- Submultiplicativity of the maximum transition rate: `tgammaMax M ≤ gammaMax M * phiMax M`. -/
theorem tgammaMax_le_gammaMax_mul_phiMax (M : ContextDependentRates α n) :
    tgammaMax M ≤ gammaMax M * phiMax M := by
  rw [tgammaMax_def]; split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro p hp
    have hpb : p.2.1 p.1 ≠ p.2.2 := mem_seqTransitions.mp hp
    rw [tgamma_def]
    exact mul_le_mul (le_gammaMax M hpb) (le_phiMax M hpb)
      (M.phi_pos p.1 p.2.1 p.2.2 hpb).le
      ((M.gamma_pos p.1 (p.2.1 p.1) p.2.2 hpb).le.trans (le_gammaMax M hpb))
  · rw [phiMax_def, dite_eq_right hne, mul_zero]

/-- Supermultiplicativity of the minimum transition rate: `gammaMin M * phiMin M ≤ tgammaMin M`. -/
theorem gammaMin_mul_phiMin_le_tgammaMin (M : ContextDependentRates α n) :
    gammaMin M * phiMin M ≤ tgammaMin M := by
  rw [tgammaMin_def]; split_ifs with hne
  · rw [Finset.le_inf'_iff]
    intro p hp
    have hpb : p.2.1 p.1 ≠ p.2.2 := mem_seqTransitions.mp hp
    rw [tgamma_def]
    have hphiMin_nonneg : 0 ≤ phiMin M := by
      rw [phiMin_def, dite_eq_left hne, Finset.le_inf'_iff]
      exact fun q hq ↦ (M.phi_pos q.1 q.2.1 q.2.2 (mem_seqTransitions.mp hq)).le
    exact mul_le_mul (gammaMin_le M hpb) (phiMin_le M hpb) hphiMin_nonneg
      (M.gamma_pos p.1 (p.2.1 p.1) p.2.2 hpb).le
  · rw [phiMin_def, dite_eq_right hne, mul_zero]

private lemma seqTransitions_nonempty_iff_siteTransitions_nonempty :
    (seqTransitions α n).Nonempty ↔ (siteTransitions α n).Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(p.1, p.2.1 p.1, p.2.2), mem_siteTransitions.mpr (mem_seqTransitions.mp hp)⟩
  · rintro ⟨p, hp⟩
    exact ⟨(p.1, fun _ ↦ p.2.1, p.2.2), mem_seqTransitions.mpr (mem_siteTransitions.mp hp)⟩

/-- On `ismModel M`, `tgammaMax` coincides with `gammaMax M`. -/
theorem tgammaMax_ismModel (M : ContextDependentRates α n) :
    tgammaMax (ismModel M) = gammaMax M := by
  apply le_antisymm
  · rw [tgammaMax_def]; split_ifs with hne
    · rw [Finset.sup'_le_iff]
      exact fun p hp ↦ by rw [tgamma_ismModel]; exact le_gammaMax M (mem_seqTransitions.mp hp)
    · rw [gammaMax_def,
        dite_eq_right (mt seqTransitions_nonempty_iff_siteTransitions_nonempty.mpr hne)]
  · rw [gammaMax_def]; split_ifs with hne
    · rw [Finset.sup'_le_iff]
      intro p hp
      have h := le_tgammaMax (ismModel M) (i := p.1) (x := fun _ ↦ p.2.1) (b := p.2.2)
        (mem_siteTransitions.mp hp)
      rwa [tgamma_ismModel] at h
    · rw [tgammaMax_def,
        dite_eq_right (mt seqTransitions_nonempty_iff_siteTransitions_nonempty.mp hne)]

/-- On `ismModel M`, `tgammaMin` coincides with `gammaMin M`. -/
theorem tgammaMin_ismModel (M : ContextDependentRates α n) :
    tgammaMin (ismModel M) = gammaMin M := by
  apply le_antisymm
  · rw [gammaMin_def]; split_ifs with hne
    · rw [Finset.le_inf'_iff]
      intro p hp
      have h := tgammaMin_le (ismModel M) (i := p.1) (x := fun _ ↦ p.2.1) (b := p.2.2)
        (mem_siteTransitions.mp hp)
      rwa [tgamma_ismModel] at h
    · rw [tgammaMin_def,
        dite_eq_right (mt seqTransitions_nonempty_iff_siteTransitions_nonempty.mp hne)]
  · rw [tgammaMin_def]; split_ifs with hne
    · rw [Finset.le_inf'_iff]
      exact fun p hp ↦ by rw [tgamma_ismModel]; exact gammaMin_le M (mem_seqTransitions.mp hp)
    · rw [gammaMin_def,
        dite_eq_right (mt seqTransitions_nonempty_iff_siteTransitions_nonempty.mpr hne)]

private lemma siteExitRate_le_card_mul_tgammaMax (M : ContextDependentRates α n) (i : Fin n)
    (x : Fin n → α) :
    siteExitRate M i x ≤ ((Fintype.card α - 1 : ℕ) : ℝ) * tgammaMax M := by
  rw [siteExitRate_def]
  calc
    ∑ b ∈ Finset.univ.erase (x i), tgamma M i x b
        ≤ ∑ _b ∈ Finset.univ.erase (x i), tgammaMax M :=
          Finset.sum_le_sum fun b hb ↦ le_tgammaMax M (Ne.symm (Finset.ne_of_mem_erase hb))
    _ = ((Fintype.card α - 1 : ℕ) : ℝ) * tgammaMax M := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ (x i))]

private lemma card_mul_tgammaMin_le_siteExitRate (M : ContextDependentRates α n) (i : Fin n)
    (x : Fin n → α) :
    ((Fintype.card α - 1 : ℕ) : ℝ) * tgammaMin M ≤ siteExitRate M i x := by
  rw [siteExitRate_def]
  calc
    ((Fintype.card α - 1 : ℕ) : ℝ) * tgammaMin M
        = ∑ _b ∈ Finset.univ.erase (x i), tgammaMin M := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ (x i))]
    _ ≤ ∑ b ∈ Finset.univ.erase (x i), tgamma M i x b :=
          Finset.sum_le_sum fun b hb ↦ tgammaMin_le M (Ne.symm (Finset.ne_of_mem_erase hb))

/-- **Single-jump exit-rate variation bound**: mutating one site `s` of sequence `x` to `b`
changes the total exit rate `seqExitRate M` by at most
`(|α| - 1) · (contextSize + 1) · (tgammaMax M - tgammaMin M)`. -/
theorem abs_seqExitRate_update_sub_le (M : ContextDependentRates α n) (x : Fin n → α)
    (s : Fin n) (b : α) :
    |seqExitRate M (Function.update x s b) - seqExitRate M x| ≤
      ((Fintype.card α - 1 : ℕ) : ℝ) * ((M.contextSize + 1 : ℕ) : ℝ) *
        (tgammaMax M - tgammaMin M) := by
  have hdiff :
      seqExitRate M (Function.update x s b) - seqExitRate M x =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ∈ M.context i),
          (siteExitRate M i (Function.update x s b) - siteExitRate M i x) := by
    rw [seqExitRate_def, seqExitRate_def, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hs
    · rfl
    · rw [siteExitRate_update_of_not_mem M hs, sub_self]
  have hsite : ∀ i : Fin n,
      |siteExitRate M i (Function.update x s b) - siteExitRate M i x| ≤
        ((Fintype.card α - 1 : ℕ) : ℝ) * (tgammaMax M - tgammaMin M) := fun i ↦ by
    have h1 := siteExitRate_le_card_mul_tgammaMax M i (Function.update x s b)
    have h2 := card_mul_tgammaMin_le_siteExitRate M i (Function.update x s b)
    have h3 := siteExitRate_le_card_mul_tgammaMax M i x
    have h4 := card_mul_tgammaMin_le_siteExitRate M i x
    rw [abs_le]; constructor <;> linarith
  have hnonneg : 0 ≤ ((Fintype.card α - 1 : ℕ) : ℝ) * (tgammaMax M - tgammaMin M) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (tgammaMin_le_tgammaMax M))
  rw [hdiff]
  calc
    |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ∈ M.context i),
        (siteExitRate M i (Function.update x s b) - siteExitRate M i x)|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ∈ M.context i),
            |siteExitRate M i (Function.update x s b) - siteExitRate M i x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ s ∈ M.context i),
          ((Fintype.card α - 1 : ℕ) : ℝ) * (tgammaMax M - tgammaMin M) :=
          Finset.sum_le_sum fun i _ ↦ hsite i
    _ = (((Finset.univ.filter fun i : Fin n ↦ s ∈ M.context i).card : ℕ) : ℝ) *
          (((Fintype.card α - 1 : ℕ) : ℝ) * (tgammaMax M - tgammaMin M)) := by simp
    _ ≤ ((M.contextSize + 1 : ℕ) : ℝ) *
          (((Fintype.card α - 1 : ℕ) : ℝ) * (tgammaMax M - tgammaMin M)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (M.influence_card_le s)) hnonneg
    _ = ((Fintype.card α - 1 : ℕ) : ℝ) * ((M.contextSize + 1 : ℕ) : ℝ) *
          (tgammaMax M - tgammaMin M) := by ring

/-- **Single-jump exit-rate variation bound for the independent-site model**: mutating one site `s`
changes `seqExitRate (ismModel M)` by at most `(|α| - 1) · (gammaMax M - gammaMin M)`. -/
theorem abs_seqExitRate_ismModel_update_sub_le (M : ContextDependentRates α n) (x : Fin n → α)
    (s : Fin n) (b : α) :
    |seqExitRate (ismModel M) (Function.update x s b) - seqExitRate (ismModel M) x| ≤
      ((Fintype.card α - 1 : ℕ) : ℝ) * (gammaMax M - gammaMin M) := by
  have h := abs_seqExitRate_update_sub_le (ismModel M) x s b
  simpa [tgammaMax_ismModel, tgammaMin_ismModel] using h

end ExtremaAndVariation

/-! ### 5. Non-degenerate two-site binary witness -/

section Witness

/-- Concrete two-site binary (`Bool`) context-dependent substitution model with unit base rates,
context size `1`, and context modifier `2` when the neighboring site is `true` and `1` otherwise. -/
def twoSiteBoolModel : ContextDependentRates Bool 2 where
  gamma := fun _ _ _ ↦ 1
  phi := fun i x _ ↦ if x (1 - i) then 2 else 1
  context := fun _ ↦ Finset.univ
  contextSize := 1
  gamma_pos := fun _ _ _ _ ↦ zero_lt_one
  phi_pos := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  mem_context_self := fun i ↦ Finset.mem_univ i
  context_card_le := fun _ ↦ by simp
  influence_card_le := fun _ ↦ by simp
  phi_locality := fun i x y _ hxy ↦ by rw [hxy (1 - i) (Finset.mem_univ _)]

/-- Base rates of `twoSiteBoolModel` are identically `1`. -/
@[simp] theorem twoSiteBoolModel_gamma : twoSiteBoolModel.gamma = fun _ _ _ ↦ 1 := by rfl

/-- Context modifiers of `twoSiteBoolModel` equal `2` when the neighbor is `true` and `1` else. -/
@[simp] theorem twoSiteBoolModel_phi :
    twoSiteBoolModel.phi = fun i x _ ↦ if x (1 - i) then 2 else 1 := by rfl

/-- Every site in `twoSiteBoolModel` has full context `Finset.univ`. -/
@[simp] theorem twoSiteBoolModel_context : twoSiteBoolModel.context = fun _ ↦ Finset.univ := by rfl

/-- The context size bound of `twoSiteBoolModel` is `1`. -/
@[simp] theorem twoSiteBoolModel_contextSize : twoSiteBoolModel.contextSize = 1 := by rfl

/-- `dsmRateMatrix twoSiteBoolModel` is a conservative Markov generator. -/
theorem isMarkovGenerator_twoSiteBoolModel :
    (dsmRateMatrix twoSiteBoolModel).IsMarkovGenerator :=
  isMarkovGenerator_dsmRateMatrix twoSiteBoolModel

/-- The maximum context modifier of `twoSiteBoolModel` is `2`. -/
theorem phiMax_twoSiteBoolModel : phiMax twoSiteBoolModel = 2 := by
  apply le_antisymm
  · rw [phiMax_def]; split_ifs with hne
    · rw [Finset.sup'_le_iff]; intro p _; simp only [twoSiteBoolModel_phi]; split_ifs <;> norm_num
    · norm_num
  · have h := le_phiMax twoSiteBoolModel (i := (0 : Fin 2)) (x := fun _ ↦ true) (b := false)
      (by decide)
    simpa [twoSiteBoolModel_phi] using h

/-- The minimum context modifier of `twoSiteBoolModel` is `1`. -/
theorem phiMin_twoSiteBoolModel : phiMin twoSiteBoolModel = 1 := by
  apply le_antisymm
  · have h := phiMin_le twoSiteBoolModel (i := (0 : Fin 2)) (x := fun _ ↦ false) (b := true)
      (by decide)
    simpa [twoSiteBoolModel_phi] using h
  · rw [phiMin_def, dite_eq_left (seqTransitions_nonempty (by decide) (by decide)),
      Finset.le_inf'_iff]
    intro p _; simp only [twoSiteBoolModel_phi]; split_ifs <;> norm_num

/-- The dynamic range `phiStar twoSiteBoolModel` is `2`. -/
theorem phiStar_twoSiteBoolModel : phiStar twoSiteBoolModel = 2 := by
  rw [phiStar_def, phiMax_twoSiteBoolModel, phiMin_twoSiteBoolModel, div_one]

/-- Exact product-form ISM transition matrix exponential on `twoSiteBoolModel`. -/
theorem exp_smul_ismRateMatrix_twoSiteBoolModel (T : ℝ) (x y : Fin 2 → Bool) :
    NormedSpace.exp (T • ismRateMatrix twoSiteBoolModel) x y =
      ∏ i : Fin 2, NormedSpace.exp (T • ismSiteRateMatrix twoSiteBoolModel i) (x i) (y i) :=
  exp_smul_ismRateMatrix_eq_prod twoSiteBoolModel T x y

end Witness

end ProbabilityTheory
