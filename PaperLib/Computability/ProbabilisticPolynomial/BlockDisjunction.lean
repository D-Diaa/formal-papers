module

public import PaperLib.Computability.ProbabilisticPolynomial.MobiusDisjunction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Probabilistic Polynomials for Hamming Block Disjunction over $\mathbb{F}_2$

This module constructs the $\mathbb{F}_2$ probabilistic polynomial for the asymmetric and symmetric
Hamming block-disjunction predicates, proves its deterministic downward-closed monomial-universe
containment, and establishes the $O(\sqrt{d \log s})$ degree bound and
$s^4 \binom{2 d}{\lfloor e_0 \sqrt{d \log s} \rfloor_+}$ monomial bound when $d > e_0^2 \log s$.

## Main declarations

- `Computability.hammingPairBasePoly`, `Computability.blockDisjBaseDeg`,
  `Computability.blockDisjMonomialUniv`, `Computability.card_blockDisjMonomialUniv_symm_le`:
  pairwise Hamming-threshold base polynomial and deterministic downward-closed monomial universe.
- `Computability.hammingBlockDisjSample`, `Computability.hammingBlockDisjPMF`,
  `Computability.AllBlockPairsGood`, `Computability.card_bad_hammingBlockDisjSample_of_good`:
  multilinearized $\mathbb{Z}/2\mathbb{Z}$ block-disjunction sample and conditional $1/4$ error
  bound.
- `Computability.exists_probabilisticPoly_hammingBlockDisj`: sparse $\mathbb{F}_2$ probabilistic
  polynomial for $(s, s)$ Hamming block disjunction of degree $O(\sqrt{d \log s})$ and error at most
  $1 / 3$.
-/

@[expose] public section

namespace Computability

/-! ### XOR Pair Substitution and Sparse Probabilistic Polynomial for `Hamming-dist_k` -/

/-- Linear variable substitution over $\mathbb{Z}/2\mathbb{Z}$ mapping coordinate $u < d$ to
$X_{\mathrm{inl}(i, u)} + X_{\mathrm{inr}(j, u)}$. -/
noncomputable def xorPairSubst (s₁ s₂ d : ℕ) (i : Fin s₁) (j : Fin s₂) :
    Fin d → MvPolynomial (BlockVar s₁ s₂ d) (ZMod 2) :=
  fun u ↦ MvPolynomial.X (Sum.inl (i, u)) + MvPolynomial.X (Sum.inr (j, u))

private lemma boolBit_xor_zmod2 (b₁ b₂ : Bool) :
    boolBit (ZMod 2) (xor b₁ b₂) = boolBit (ZMod 2) b₁ + boolBit (ZMod 2) b₂ := by
  cases b₁ <;> cases b₂
  · simp [boolBit_false]
  · simp [boolBit_false, boolBit_true]
  · simp [boolBit_false, boolBit_true]
  · simp only [bne_self_eq_false, boolBit_false, boolBit_true]
    exact (CharP.cast_eq_zero (ZMod 2) 2).symm

/-- Evaluating `aeval (xorPairSubst s₁ s₂ d i j) p` at `z` equals evaluating `p` at the
coordinatewise XOR of block `i` and block `j`. -/
lemma evalCube_aeval_xorPairSubst {s₁ s₂ d : ℕ} (i : Fin s₁) (j : Fin s₂)
    (p : MvPolynomial (Fin d) (ZMod 2)) (z : BlockVar s₁ s₂ d → Bool) :
    evalCube (MvPolynomial.aeval (xorPairSubst s₁ s₂ d i j) p) z =
      evalCube p (fun u ↦ xor (z (Sum.inl (i, u))) (z (Sum.inr (j, u)))) := by
  rw [evalCube_def, evalCube_def]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | mul_X q u ih =>
    simp only [map_mul, MvPolynomial.aeval_X, xorPairSubst, map_add, MvPolynomial.eval_X,
      boolPoint_apply] at ih ⊢
    rw [ih, boolBit_xor_zmod2]

private lemma aeval_eq_sum_monomial {σ τ R : Type*} [CommRing R]
    (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    MvPolynomial.aeval f p =
      ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * ∏ u ∈ m.support, (f u) ^ (m u) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  rfl

private lemma totalDegree_X_le_one {τ R : Type*} [CommSemiring R] (u : τ) :
    (MvPolynomial.X u : MvPolynomial τ R).totalDegree ≤ 1 := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (MvPolynomial.X u : MvPolynomial τ R).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_X] at hne
  by_cases heq : Finsupp.single u 1 = m
  · subst heq; simp
  · exact False.elim (hne (ite_eq_right_iff.mpr fun h ↦ absurd h heq))

private lemma totalDegree_pow_le {τ R : Type*} [CommSemiring R]
    (q : MvPolynomial τ R) : (e : ℕ) → (q ^ e).totalDegree ≤ e * q.totalDegree
  | 0 => by simp
  | e + 1 => by
    rw [pow_succ]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have ih := totalDegree_pow_le q e
    nlinarith

/-- `aeval (xorPairSubst s₁ s₂ d i j) p` never increases total degree. -/
lemma totalDegree_aeval_xorPairSubst_le {s₁ s₂ d : ℕ} (i : Fin s₁) (j : Fin s₂)
    (p : MvPolynomial (Fin d) (ZMod 2)) :
    (MvPolynomial.aeval (xorPairSubst s₁ s₂ d i j) p).totalDegree ≤ p.totalDegree := by
  rw [aeval_eq_sum_monomial]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le _ _).trans ?_
  have h1 : ∀ u ∈ m.support, ((xorPairSubst s₁ s₂ d i j u) ^ (m u)).totalDegree ≤ m u := by
    intro u _
    have hdeg1 : (xorPairSubst s₁ s₂ d i j u).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))
    exact (totalDegree_pow_le _ (m u)).trans (by nlinarith)
  calc (∑ u ∈ m.support, ((xorPairSubst s₁ s₂ d i j u) ^ (m u)).totalDegree)
      ≤ ∑ u ∈ m.support, m u := Finset.sum_le_sum h1
    _ = m.sum (fun _ k ↦ k) := rfl
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm

private lemma mem_support_coeff_sum {τ R ι : Type*} [CommRing R]
    {s : Finset ι} {f : ι → MvPolynomial τ R} {μ : τ →₀ ℕ}
    (h : μ ∈ (∑ x ∈ s, f x).support) : ∃ x ∈ s, μ ∈ (f x).support := by
  by_contra hno; push Not at hno
  have h0 : (∑ x ∈ s, f x).coeff μ = 0 := by
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun x hx ↦ MvPolynomial.notMem_support_iff.mp (hno x hx)
  exact MvPolynomial.mem_support_iff.mp h h0

private lemma mem_support_coeff_add {τ R : Type*} [CommRing R]
    {p₁ p₂ : MvPolynomial τ R} {μ : τ →₀ ℕ}
    (h : μ ∈ (p₁ + p₂).support) : μ ∈ p₁.support ∨ μ ∈ p₂.support := by
  by_contra hno; push Not at hno
  have h0 : (p₁ + p₂).coeff μ = 0 := by
    rw [Finsupp.ext_iff.mp (AddMonoidAlgebra.coeff_add p₁ p₂) μ, Finsupp.add_apply,
      MvPolynomial.notMem_support_iff.mp hno.1, MvPolynomial.notMem_support_iff.mp hno.2, add_zero]
  exact MvPolynomial.mem_support_iff.mp h h0

private lemma mem_support_coeff_sub {τ R : Type*} [CommRing R]
    {p₁ p₂ : MvPolynomial τ R} {μ : τ →₀ ℕ}
    (h : μ ∈ (p₁ - p₂).support) : μ ∈ p₁.support ∨ μ ∈ p₂.support := by
  by_contra hno; push Not at hno
  have h0 : (p₁ - p₂).coeff μ = 0 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp hno.1,
      MvPolynomial.notMem_support_iff.mp hno.2, sub_self]
  exact MvPolynomial.mem_support_iff.mp h h0

private lemma mem_support_coeff_mul {τ R : Type*} [CommRing R]
    {p₁ p₂ : MvPolynomial τ R} {μ : τ →₀ ℕ}
    (h : μ ∈ (p₁ * p₂).support) :
    ∃ μ₁ ∈ p₁.support, ∃ μ₂ ∈ p₂.support, μ₁ + μ₂ = μ := by
  classical
  by_contra hno; push Not at hno
  have h0 : (p₁ * p₂).coeff μ = 0 := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = μ := Finset.mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 ∈ p₁.support
    · by_cases h2 : kl.2 ∈ p₂.support
      · exact False.elim (hno kl.1 h1 kl.2 h2 hsum)
      · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
  exact MvPolynomial.mem_support_iff.mp h h0

/-- All variables occurring in `aeval (xorPairSubst s₁ s₂ d i j) p` belong to left block `i` or
right block `j`. -/
lemma mem_support_aeval_xorPairSubst {s₁ s₂ d : ℕ} (i : Fin s₁) (j : Fin s₂)
    (p : MvPolynomial (Fin d) (ZMod 2)) {m : BlockVar s₁ s₂ d →₀ ℕ}
    (hm : m ∈ (MvPolynomial.aeval (xorPairSubst s₁ s₂ d i j) p).support)
    {v : BlockVar s₁ s₂ d} (hv : v ∈ m.support) :
    (∃ u : Fin d, v = Sum.inl (i, u)) ∨ (∃ u : Fin d, v = Sum.inr (j, u)) := by
  classical
  have hpow : ∀ (u : Fin d) (e : ℕ) {μ : BlockVar s₁ s₂ d →₀ ℕ},
      μ ∈ ((xorPairSubst s₁ s₂ d i j u) ^ e).support → ∀ w ∈ μ.support,
        w = Sum.inl (i, u) ∨ w = Sum.inr (j, u) := by
    intro u e
    induction e with
    | zero =>
      intro μ hμ w hw
      rw [pow_zero] at hμ
      have h0 : μ = 0 := by
        by_contra hne
        exact MvPolynomial.mem_support_iff.mp hμ
          (by rw [MvPolynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne])
      subst h0; exact False.elim (Finset.notMem_empty w hw)
    | succ e ih =>
      intro μ hμ w hw
      rw [pow_succ] at hμ
      rcases mem_support_coeff_mul hμ with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with hw1 | hw2
      · exact ih hμ₁ w hw1
      · dsimp only [xorPairSubst] at hμ₂
        rcases mem_support_coeff_add hμ₂ with hxl | hxr
        · have heq : μ₂ = Finsupp.single (Sum.inl (i, u)) 1 := by
            by_contra hne
            exact MvPolynomial.mem_support_iff.mp hxl
              (by rw [MvPolynomial.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne])
          subst heq
          exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset hw2))
        · have heq : μ₂ = Finsupp.single (Sum.inr (j, u)) 1 := by
            by_contra hne
            exact MvPolynomial.mem_support_iff.mp hxr
              (by rw [MvPolynomial.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne])
          subst heq
          exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hw2))
  have hprod : ∀ (S : Finset (Fin d)) (f : Fin d → ℕ) {μ : BlockVar s₁ s₂ d →₀ ℕ},
      μ ∈ (∏ u ∈ S, (xorPairSubst s₁ s₂ d i j u) ^ (f u)).support → ∀ w ∈ μ.support,
        (∃ u : Fin d, w = Sum.inl (i, u)) ∨ (∃ u : Fin d, w = Sum.inr (j, u)) := by
    intro S f
    induction S using Finset.induction with
    | empty =>
      intro μ hμ w hw
      rw [Finset.prod_empty] at hμ
      have h0 : μ = 0 := by
        by_contra hne
        exact MvPolynomial.mem_support_iff.mp hμ
          (by rw [MvPolynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne])
      subst h0; exact False.elim (Finset.notMem_empty w hw)
    | insert u₀ S' hu₀ ih =>
      intro μ hμ w hw
      rw [Finset.prod_insert hu₀] at hμ
      rcases mem_support_coeff_mul hμ with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with hw1 | hw2
      · rcases hpow u₀ (f u₀) hμ₁ w hw1 with h | h
        · exact Or.inl ⟨u₀, h⟩
        · exact Or.inr ⟨u₀, h⟩
      · exact ih hμ₂ w hw2
  rw [aeval_eq_sum_monomial] at hm
  rcases mem_support_coeff_sum hm with ⟨m₀, _, hm_term⟩
  rcases mem_support_coeff_mul hm_term with ⟨μc, hμc, μp, hμp, rfl⟩
  have hμc0 : μc = 0 := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hμc
      (by rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne])
  subst hμc0
  rw [zero_add] at hv
  exact hprod m₀.support (fun u ↦ m₀ u) hμp v hv

/-- Per-pair chain error budget $\delta_0(s_1, s_2) = \frac{1}{8 (s_1 s_2 + 1)}$. -/
noncomputable def blockDisjDelta (s₁ s₂ : ℕ) : ℝ :=
  1 / (8 * ((s₁ * s₂ : ℝ) + 1))

/-- Base single-pair degree bound
$D_0(s_1, s_2, d) = \lfloor 200 \sqrt{d \log(4^{20} / \delta_0(s_1, s_2))} \rfloor_+$. -/
noncomputable def blockDisjBaseDeg (s₁ s₂ d : ℕ) : ℕ :=
  ⌊200 * Real.sqrt ((d : ℝ) * Real.log (4 ^ 20 / blockDisjDelta s₁ s₂))⌋₊

/-- Single-pair $\mathbb{Z}/2\mathbb{Z}$ polynomial testing $\mathrm{wt}(z) \le k$ on `Fin d → Bool`
from a shared subsampling chain `ω`. -/
noncomputable def hammingPairBasePoly (s₁ s₂ d k : ℕ)
    (ω : ChainSpace (subsampleDepth d) d) : MvPolynomial (Fin d) (ZMod 2) :=
  if d ≤ k then 1
  else
    1 - MvPolynomial.map (Int.castRingHom (ZMod 2))
      (chainIntPoly (subsampleDepth d) d ((k + 1 : ℝ) / (d : ℝ)) (blockDisjDelta s₁ s₂) ω)

/-- Definitional unfolding of `Computability.hammingPairBasePoly`. -/
lemma hammingPairBasePoly_def (s₁ s₂ d k : ℕ) (ω : ChainSpace (subsampleDepth d) d) :
    hammingPairBasePoly s₁ s₂ d k ω =
      if d ≤ k then 1
      else
        1 - MvPolynomial.map (Int.castRingHom (ZMod 2))
          (chainIntPoly (subsampleDepth d) d ((k + 1 : ℝ) / (d : ℝ)) (blockDisjDelta s₁ s₂) ω) :=
  rfl

/-- When $d \le k$, `hammingPairBasePoly s₁ s₂ d k ω` simplifies to $1$. -/
@[simp] lemma hammingPairBasePoly_of_le (s₁ s₂ : ℕ) {d k : ℕ} (hdk : d ≤ k)
    (ω : ChainSpace (subsampleDepth d) d) :
    hammingPairBasePoly s₁ s₂ d k ω = 1 := by
  simp [hammingPairBasePoly, hdk]

/-- Candidate $4$-block variable subset $\{i_1, i_2\} \times [d] \sqcup \{j_1, j_2\} \times [d]$ of
cardinality at most $4 d$. -/
def blockQuadVars {s₁ s₂ : ℕ} (d : ℕ) (i₁ i₂ : Fin s₁) (j₁ j₂ : Fin s₂) :
    Finset (BlockVar s₁ s₂ d) :=
  (({i₁, i₂} ×ˢ (Finset.univ : Finset (Fin d))).map
      ⟨Sum.inl, Sum.inl_injective⟩) ∪
    (({j₁, j₂} ×ˢ (Finset.univ : Finset (Fin d))).map
      ⟨Sum.inr, Sum.inr_injective⟩)

/-- `blockQuadVars d i₁ i₂ j₁ j₂` has cardinality at most $4 d$. -/
lemma card_blockQuadVars_le {s₁ s₂ : ℕ} (d : ℕ) (i₁ i₂ : Fin s₁) (j₁ j₂ : Fin s₂) :
    (blockQuadVars d i₁ i₂ j₁ j₂).card ≤ 4 * d := by
  classical
  dsimp only [blockQuadVars]
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_map, Finset.card_map, Finset.card_product, Finset.card_product, Finset.card_univ,
    Fintype.card_fin]
  have hi : ({i₁, i₂} : Finset (Fin s₁)).card ≤ 2 :=
    (Finset.card_insert_le i₁ {i₂}).trans (by simp)
  have hj : ({j₁, j₂} : Finset (Fin s₂)).card ≤ 2 :=
    (Finset.card_insert_le j₁ {j₂}).trans (by simp)
  nlinarith

/-- Deterministic downward-closed monomial universe for `(s₁, s₂)` Hamming block disjunction with
base degree `D₀`. -/
def blockDisjMonomialUniv (s₁ s₂ d D₀ : ℕ) : Finset (Finset (BlockVar s₁ s₂ d)) :=
  if _hs : 0 < s₁ ∧ 0 < s₂ then
    (Finset.univ : Finset (Fin s₁ × Fin s₁ × Fin s₂ × Fin s₂)).biUnion fun pq ↦
      (blockQuadVars d pq.1 pq.2.1 pq.2.2.1 pq.2.2.2).powerset.filter fun S ↦ S.card ≤ 2 * D₀
  else
    ({∅} : Finset (Finset (BlockVar s₁ s₂ d)))

/-- `blockDisjMonomialUniv s₁ s₂ d D₀` is downward-closed. -/
lemma isDownwardClosed_blockDisjMonomialUniv (s₁ s₂ d D₀ : ℕ) :
    IsDownwardClosed (blockDisjMonomialUniv s₁ s₂ d D₀) := by
  intro S T hTS hS
  dsimp only [blockDisjMonomialUniv] at hS ⊢
  split_ifs at hS ⊢ with hs
  · rcases Finset.mem_biUnion.mp hS with ⟨pq, hpq, hSpq⟩
    rcases Finset.mem_filter.mp hSpq with ⟨hSpow, hScard⟩
    refine Finset.mem_biUnion.mpr ⟨pq, hpq, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_powerset.mpr (hTS.trans (Finset.mem_powerset.mp hSpow))
    · exact (Finset.card_le_card hTS).trans hScard
  · have hS0 : S = ∅ := Finset.mem_singleton.mp hS
    subst hS0
    exact Finset.mem_singleton.mpr (Finset.subset_empty.mp hTS)

/-- General cardinality bound on `blockDisjMonomialUniv s₁ s₂ d D₀`. -/
lemma card_blockDisjMonomialUniv_le (s₁ s₂ d D₀ : ℕ) :
    (blockDisjMonomialUniv s₁ s₂ d D₀).card ≤
      max (s₁ ^ 2 * s₂ ^ 2) 1 * ∑ r ∈ Finset.range (2 * D₀ + 1), (4 * d).choose r := by
  dsimp only [blockDisjMonomialUniv]
  split_ifs with hs
  · refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ pq : Fin s₁ × Fin s₁ × Fin s₂ × Fin s₂,
        ((blockQuadVars d pq.1 pq.2.1 pq.2.2.1 pq.2.2.2).powerset.filter
          (fun S ↦ S.card ≤ 2 * D₀)).card ≤
          ∑ r ∈ Finset.range (2 * D₀ + 1), (4 * d).choose r := by
      intro pq
      let Q := blockQuadVars d pq.1 pq.2.1 pq.2.2.1 pq.2.2.2
      have hQ : Q.card ≤ 4 * d := card_blockQuadVars_le d _ _ _ _
      have hbi : Q.powerset.filter (fun S ↦ S.card ≤ 2 * D₀) =
          (Finset.range (2 * D₀ + 1)).biUnion (fun r ↦ Q.powersetCard r) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨S.card, Nat.lt_succ_of_le h2, h1, rfl⟩,
          fun ⟨r, hr, h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
      have hdisj : (Finset.range (2 * D₀ + 1) : Set ℕ).PairwiseDisjoint
          (fun r ↦ Q.powersetCard r) := by
        intro r₁ _ r₂ _ hne
        refine Finset.disjoint_left.mpr fun S h1 h2 ↦ hne ?_
        rw [← (Finset.mem_powersetCard.mp h1).2, (Finset.mem_powersetCard.mp h2).2]
      change (Q.powerset.filter (fun S ↦ S.card ≤ 2 * D₀)).card ≤ _
      rw [hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose r hQ
    calc (∑ pq : Fin s₁ × Fin s₁ × Fin s₂ × Fin s₂,
            ((blockQuadVars d pq.1 pq.2.1 pq.2.2.1 pq.2.2.2).powerset.filter
              (fun S ↦ S.card ≤ 2 * D₀)).card)
        ≤ ∑ _pq : Fin s₁ × Fin s₁ × Fin s₂ × Fin s₂,
            ∑ r ∈ Finset.range (2 * D₀ + 1), (4 * d).choose r :=
          Finset.sum_le_sum fun pq _ ↦ hterm pq
      _ = (s₁ * (s₁ * (s₂ * s₂))) * ∑ r ∈ Finset.range (2 * D₀ + 1), (4 * d).choose r := by
          simp [Fintype.card_prod]
      _ = (s₁ ^ 2 * s₂ ^ 2) * ∑ r ∈ Finset.range (2 * D₀ + 1), (4 * d).choose r := by ring
      _ ≤ max (s₁ ^ 2 * s₂ ^ 2) 1 * ∑ r ∈ Finset.range (2 * D₀ + 1), (4 * d).choose r :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
  · simp only [Finset.card_singleton]
    have h1 : 1 ≤ ∑ r ∈ Finset.range (2 * D₀ + 1), (4 * d).choose r := by
      conv_lhs => rw [← Nat.choose_zero_right (4 * d)]
      exact Finset.single_le_sum (f := fun r ↦ (4 * d).choose r)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos (2 * D₀)))
    calc 1 = 1 * 1 := (mul_one 1).symm
      _ ≤ max (s₁ ^ 2 * s₂ ^ 2) 1 * ∑ r ∈ Finset.range (2 * D₀ + 1), (4 * d).choose r :=
          Nat.mul_le_mul (le_max_right _ _) h1

/-- Multilinearized random-subset parity sample over $\mathbb{Z}/2\mathbb{Z}$ for `(s₁, s₂)` Hamming
block disjunction. -/
noncomputable def hammingBlockDisjSample (s₁ s₂ d k : ℕ)
    (ω : ChainSpace (subsampleDepth d) d × (Fin 2 → Fin s₁ × Fin s₂ → Bool)) :
    MvPolynomial (BlockVar s₁ s₂ d) (ZMod 2) :=
  multilinPoly (zmodTwoDisjPoly
    (fun ij : Fin s₁ × Fin s₂ ↦
      MvPolynomial.aeval (xorPairSubst s₁ s₂ d ij.1 ij.2) (hammingPairBasePoly s₁ s₂ d k ω.1))
    ω.2)

/-- Definitional unfolding of `Computability.hammingBlockDisjSample`. -/
lemma hammingBlockDisjSample_def (s₁ s₂ d k : ℕ)
    (ω : ChainSpace (subsampleDepth d) d × (Fin 2 → Fin s₁ × Fin s₂ → Bool)) :
    hammingBlockDisjSample s₁ s₂ d k ω =
      multilinPoly (zmodTwoDisjPoly
        (fun ij : Fin s₁ × Fin s₂ ↦
          MvPolynomial.aeval (xorPairSubst s₁ s₂ d ij.1 ij.2) (hammingPairBasePoly s₁ s₂ d k ω.1))
        ω.2) := rfl

/-- Total degree of `hammingPairBasePoly s₁ s₂ d k ω` is at most `blockDisjBaseDeg s₁ s₂ d`. -/
lemma totalDegree_hammingPairBasePoly_le (s₁ s₂ d k : ℕ)
    (ω : ChainSpace (subsampleDepth d) d) :
    (hammingPairBasePoly s₁ s₂ d k ω).totalDegree ≤ blockDisjBaseDeg s₁ s₂ d := by
  dsimp only [hammingPairBasePoly]
  split_ifs with hdk
  · simp
  · have hd_pos : 0 < d := by omega
    have hδ0 : 0 < blockDisjDelta s₁ s₂ := by dsimp only [blockDisjDelta]; positivity
    have hδ1 : blockDisjDelta s₁ s₂ ≤ 1 := by
      dsimp only [blockDisjDelta]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (s₁ * s₂ : ℝ) by positivity]
    have hiter := iterSubsampleLen_subsampleDepth_le d
    have hgt := fun t ht ↦ iterSubsampleLen_gt_before_subsampleDepth d t ht
    have hchain := totalDegree_chainIntPoly_le (subsampleDepth d) d hd_pos hδ0 hδ1 hiter hgt
      ((k + 1 : ℝ) / (d : ℝ)) ω
    have hmap : (MvPolynomial.map (Int.castRingHom (ZMod 2))
        (chainIntPoly (subsampleDepth d) d ((k + 1 : ℝ) / (d : ℝ))
          (blockDisjDelta s₁ s₂) ω)).totalDegree ≤
        (chainIntPoly (subsampleDepth d) d ((k + 1 : ℝ) / (d : ℝ))
          (blockDisjDelta s₁ s₂) ω).totalDegree :=
      totalDegree_map_ringHom_le _ _
    have hsub : (1 - MvPolynomial.map (Int.castRingHom (ZMod 2))
        (chainIntPoly (subsampleDepth d) d ((k + 1 : ℝ) / (d : ℝ))
          (blockDisjDelta s₁ s₂) ω)).totalDegree ≤
        (chainIntPoly (subsampleDepth d) d ((k + 1 : ℝ) / (d : ℝ))
          (blockDisjDelta s₁ s₂) ω).totalDegree := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hmap)
      simp
    exact hsub.trans (Nat.le_floor hchain)

/-- Total degree of `hammingBlockDisjSample s₁ s₂ d k ω` is at most
`2 * blockDisjBaseDeg s₁ s₂ d`. -/
lemma totalDegree_hammingBlockDisjSample_le (s₁ s₂ d k : ℕ)
    (ω : ChainSpace (subsampleDepth d) d × (Fin 2 → Fin s₁ × Fin s₂ → Bool)) :
    (hammingBlockDisjSample s₁ s₂ d k ω).totalDegree ≤ 2 * blockDisjBaseDeg s₁ s₂ d := by
  dsimp only [hammingBlockDisjSample]
  refine (totalDegree_multilinPoly_le _).trans ?_
  refine totalDegree_zmodTwoDisjPoly_le _ (fun ij ↦ ?_) ω.2
  exact (totalDegree_aeval_xorPairSubst_le ij.1 ij.2 _).trans
    (totalDegree_hammingPairBasePoly_le s₁ s₂ d k ω.1)

/-- Every exponent support of `hammingBlockDisjSample s₁ s₂ d k ω` belongs to
`blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d)`. -/
lemma mem_blockDisjMonomialUniv_of_mem_support (s₁ s₂ d k : ℕ)
    (ω : ChainSpace (subsampleDepth d) d × (Fin 2 → Fin s₁ × Fin s₂ → Bool))
    {m : BlockVar s₁ s₂ d →₀ ℕ}
    (hm : m ∈ (hammingBlockDisjSample s₁ s₂ d k ω).support) :
    m.support ∈ blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d) := by
  classical
  let P_ij : Fin s₁ × Fin s₂ → MvPolynomial (BlockVar s₁ s₂ d) (ZMod 2) := fun ij ↦
    MvPolynomial.aeval (xorPairSubst s₁ s₂ d ij.1 ij.2) (hammingPairBasePoly s₁ s₂ d k ω.1)
  let Q := zmodTwoDisjPoly P_ij ω.2
  change m ∈ (multilinPoly Q).support at hm
  rw [multilinPoly_def] at hm
  have hex_m0 : ∃ m₀ ∈ Q.support, m = multilinExp m₀ := by
    by_contra hno; push Not at hno
    have h0 :
        (∑ m₀ ∈ Q.support, MvPolynomial.monomial (multilinExp m₀) (Q.coeff m₀)).coeff m = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m₀ hm₀ ↦ ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm (hno m₀ hm₀)]
    exact MvPolynomial.mem_support_iff.mp hm h0
  rcases hex_m0 with ⟨m₀, hm₀Q, rfl⟩
  rw [support_multilinExp]
  have hcard_le : m₀.support.card ≤ 2 * blockDisjBaseDeg s₁ s₂ d := by
    have h1 : m₀.support.card ≤ m₀.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum]
      calc m₀.support.card = ∑ _v ∈ m₀.support, 1 := by simp
        _ ≤ ∑ v ∈ m₀.support, m₀ v := Finset.sum_le_sum fun v hv ↦
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hdegQ : Q.totalDegree ≤ 2 * blockDisjBaseDeg s₁ s₂ d :=
      totalDegree_zmodTwoDisjPoly_le P_ij (fun ij ↦
        (totalDegree_aeval_xorPairSubst_le ij.1 ij.2 _).trans
          (totalDegree_hammingPairBasePoly_le s₁ s₂ d k ω.1)) ω.2
    exact h1.trans ((MvPolynomial.le_totalDegree hm₀Q).trans hdegQ)
  dsimp only [blockDisjMonomialUniv]
  split_ifs with hs
  · -- Expand Q = L_0 + L_1 - L_0 * L_1
    have hQ_eq : Q =
        (∑ ij : Fin s₁ × Fin s₂, if ω.2 0 ij then P_ij ij else 0) +
        (∑ ij : Fin s₁ × Fin s₂, if ω.2 1 ij then P_ij ij else 0) -
        (∑ ij₁ : Fin s₁ × Fin s₂, ∑ ij₂ : Fin s₁ × Fin s₂,
          (if ω.2 0 ij₁ then P_ij ij₁ else 0) * (if ω.2 1 ij₂ then P_ij ij₂ else 0)) := by
      dsimp only [Q]
      rw [zmodTwoDisjPoly_def, Fin.prod_univ_two]
      have hring : ∀ A B : MvPolynomial (BlockVar s₁ s₂ d) (ZMod 2),
          1 - (1 - A) * (1 - B) = A + B - A * B := fun _ _ ↦ by ring
      rw [hring, Finset.sum_mul]
      have hmul : (∑ x : Fin s₁ × Fin s₂,
          (if ω.2 0 x then P_ij x else 0) * ∑ y : Fin s₁ × Fin s₂, if ω.2 1 y then P_ij y else 0) =
          ∑ x : Fin s₁ × Fin s₂, ∑ y : Fin s₁ × Fin s₂,
            (if ω.2 0 x then P_ij x else 0) * (if ω.2 1 y then P_ij y else 0) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
      rw [hmul]
    rw [hQ_eq] at hm₀Q
    have hP_vars : ∀ (ij : Fin s₁ × Fin s₂) {μ : BlockVar s₁ s₂ d →₀ ℕ},
        μ ∈ (P_ij ij).support → ∀ v ∈ μ.support,
          v ∈ blockQuadVars d ij.1 ij.1 ij.2 ij.2 := by
      intro ij μ hμ v hv
      rcases mem_support_aeval_xorPairSubst ij.1 ij.2 _ hμ hv with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨(ij.1, u), Finset.mem_product.mpr ⟨by simp, Finset.mem_univ u⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨(ij.2, u), Finset.mem_product.mpr ⟨by simp, Finset.mem_univ u⟩, rfl⟩)
    rcases mem_support_coeff_sub hm₀Q with hlin | hprod_sum
    · rcases mem_support_coeff_add hlin with hl0 | hl1
      · rcases mem_support_coeff_sum hl0 with ⟨ij, _, hij⟩
        cases hcond : ω.2 0 ij
        · rw [hcond] at hij; simp at hij
        · rw [hcond] at hij; simp only [↓reduceIte] at hij
          refine Finset.mem_biUnion.mpr ⟨(ij.1, ij.1, ij.2, ij.2), Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun v hv ↦ hP_vars ij hij v hv,
              hcard_le⟩⟩
      · rcases mem_support_coeff_sum hl1 with ⟨ij, _, hij⟩
        cases hcond : ω.2 1 ij
        · rw [hcond] at hij; simp at hij
        · rw [hcond] at hij; simp only [↓reduceIte] at hij
          refine Finset.mem_biUnion.mpr ⟨(ij.1, ij.1, ij.2, ij.2), Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun v hv ↦ hP_vars ij hij v hv,
              hcard_le⟩⟩
    · rcases mem_support_coeff_sum hprod_sum with ⟨ij₁, _, hsum2⟩
      rcases mem_support_coeff_sum hsum2 with ⟨ij₂, _, hmul12⟩
      cases hc1 : ω.2 0 ij₁ <;> cases hc2 : ω.2 1 ij₂
      · rw [hc1, hc2] at hmul12; simp at hmul12
      · rw [hc1, hc2] at hmul12; simp at hmul12
      · rw [hc1, hc2] at hmul12; simp at hmul12
      · rw [hc1, hc2] at hmul12; simp only [↓reduceIte] at hmul12
        rcases mem_support_coeff_mul hmul12 with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨(ij₁.1, ij₂.1, ij₁.2, ij₂.2), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard_le⟩⟩
        intro v hv
        rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
        · rcases mem_support_aeval_xorPairSubst ij₁.1 ij₁.2 _ hμ₁ hv1 with ⟨u, rfl⟩ | ⟨u, rfl⟩
          · exact Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨(ij₁.1, u), Finset.mem_product.mpr ⟨by simp, Finset.mem_univ u⟩, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_map.mpr
              ⟨(ij₁.2, u), Finset.mem_product.mpr ⟨by simp, Finset.mem_univ u⟩, rfl⟩)
        · rcases mem_support_aeval_xorPairSubst ij₂.1 ij₂.2 _ hμ₂ hv2 with ⟨u, rfl⟩ | ⟨u, rfl⟩
          · exact Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨(ij₂.1, u), Finset.mem_product.mpr ⟨by simp, Finset.mem_univ u⟩, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_map.mpr
              ⟨(ij₂.2, u), Finset.mem_product.mpr ⟨by simp, Finset.mem_univ u⟩, rfl⟩)
  · have hemp : IsEmpty (Fin s₁ × Fin s₂) := by
      rcases not_and_or.mp hs with h1 | h2
      · have h0 : s₁ = 0 := by omega
        subst h0; infer_instance
      · have h0 : s₂ = 0 := by omega
        subst h0; infer_instance
    have hQ0 : Q = 0 := by
      dsimp only [Q]
      rw [zmodTwoDisjPoly_def]
      simp
    rw [hQ0] at hm₀Q
    exact False.elim (Finset.notMem_empty m₀ hm₀Q)

/-- Nonemptiness of the block-disjunction sample space for every `s₁, s₂, d`. -/
instance instNonemptyBlockDisjOmega (s₁ s₂ d : ℕ) :
    Nonempty (ChainSpace (subsampleDepth d) d × (Fin 2 → Fin s₁ × Fin s₂ → Bool)) := by
  have hc : Nonempty (ChainSpace (subsampleDepth d) d) := by
    by_cases hd : d = 0
    · subst hd
      have h0 : subsampleDepth 0 = 0 := Nat.eq_zero_of_le_zero (subsampleDepth_le_log_two 0)
      rw [h0]; exact ⟨()⟩
    · exact chainSpace_nonempty (subsampleDepth d) d (Or.inr (Nat.pos_of_ne_zero hd))
  exact ⟨(hc.some, fun _ _ ↦ false)⟩

/-- Uniform probability distribution over multilinear $\mathbb{F}_2$ polynomials for
`hammingBlockDisjBool d k s₁ s₂`. -/
noncomputable def hammingBlockDisjPMF (s₁ s₂ d k : ℕ) :
    PMF (MvPolynomial (BlockVar s₁ s₂ d) (ZMod 2)) :=
  uniformSamplePMF (hammingBlockDisjSample s₁ s₂ d k)

/-- Whenever `ω₁` is simultaneously a good chain for all `s₁ * s₂` pair XOR vectors, every pair
polynomial `P_ij` evaluates to the exact indicator `[dist_H(x_i, y_j) ≤ k]` in `ZMod 2`. -/
lemma evalCube_hammingPairBasePoly_of_good {s₁ s₂ d k : ℕ}
    {z : BlockVar s₁ s₂ d → Bool} {ω₁ : ChainSpace (subsampleDepth d) d}
    (i : Fin s₁) (j : Fin s₂)
    (hgood : d ≤ k ∨ IsGoodChain (subsampleDepth d) d (blockDisjDelta s₁ s₂)
      (fun u ↦ xor (z (Sum.inl (i, u))) (z (Sum.inr (j, u)))) ω₁) :
    evalCube (MvPolynomial.aeval (xorPairSubst s₁ s₂ d i j)
      (hammingPairBasePoly s₁ s₂ d k ω₁)) z =
      boolBit (ZMod 2)
        (decide (hammingCubeDist (fun u ↦ z (Sum.inl (i, u)))
          (fun u ↦ z (Sum.inr (j, u))) ≤ k)) := by
  rw [evalCube_aeval_xorPairSubst]
  let wVec : Fin d → Bool := fun u ↦ xor (z (Sum.inl (i, u))) (z (Sum.inr (j, u)))
  have hdist : hammingCubeDist (fun u ↦ z (Sum.inl (i, u))) (fun u ↦ z (Sum.inr (j, u))) =
      BooleanCircuit.hammingWeight wVec := rfl
  rw [hdist]
  dsimp only [hammingPairBasePoly]
  split_ifs with hdk
  · rw [evalCube_one]
    have hle : BooleanCircuit.hammingWeight wVec ≤ k :=
      (BooleanCircuit.hammingWeight_le_card wVec).trans (by simpa using hdk)
    simp [hle]
  · rcases hgood with hbad | hg
    · exact absurd hbad hdk
    · rw [evalCube_sub, evalCube_one, evalCube_map,
        evalCube_chainIntPoly_of_isGoodChain hg ((k + 1 : ℝ) / (d : ℝ))]
      have hd_pos_nat : 0 < d := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
      by_cases hle : BooleanCircuit.hammingWeight wVec ≤ k
      · have hth : realThresholdBool ((k + 1 : ℝ) / (d : ℝ)) wVec = false := by
          rw [realThresholdBool_eq_false_iff, Fintype.card_fin, div_mul_cancel₀ _ hd_pos.ne']
          have hlt : BooleanCircuit.hammingWeight wVec < k + 1 := by omega
          exact_mod_cast hlt
        rw [hth]; simp [hle]
      · have hth : realThresholdBool ((k + 1 : ℝ) / (d : ℝ)) wVec = true := by
          rw [realThresholdBool_eq_true_iff, Fintype.card_fin, div_mul_cancel₀ _ hd_pos.ne']
          have hge : k + 1 ≤ BooleanCircuit.hammingWeight wVec := by omega
          exact_mod_cast hge
        rw [hth]; simp [hle]

/-- Predicate asserting that `ω₁` is simultaneously a good subsampling chain for all `s₁ * s₂`
XOR pair vectors of `z` (or `d ≤ k`). -/
def AllBlockPairsGood (s₁ s₂ d k : ℕ) (z : BlockVar s₁ s₂ d → Bool)
    (ω₁ : ChainSpace (subsampleDepth d) d) : Prop :=
  ∀ ij : Fin s₁ × Fin s₂,
    d ≤ k ∨ IsGoodChain (subsampleDepth d) d (blockDisjDelta s₁ s₂)
      (fun u ↦ xor (z (Sum.inl (ij.1, u))) (z (Sum.inr (ij.2, u)))) ω₁

/-- Classical decidability instance for `AllBlockPairsGood`. -/
noncomputable instance instDecidableAllBlockPairsGood (s₁ s₂ d k : ℕ)
    (z : BlockVar s₁ s₂ d → Bool) (ω₁ : ChainSpace (subsampleDepth d) d) :
    Decidable (AllBlockPairsGood s₁ s₂ d k z ω₁) := by
  classical exact inferInstance

/-- Union-bound estimate showing that `AllBlockPairsGood` fails on at most $1/24$ of
`ChainSpace (subsampleDepth d) d`. -/
lemma card_not_allBlockPairsGood_le (s₁ s₂ d k : ℕ) (z : BlockVar s₁ s₂ d → Bool) :
    ((Finset.univ.filter fun ω₁ : ChainSpace (subsampleDepth d) d ↦
        ¬ AllBlockPairsGood s₁ s₂ d k z ω₁).card : ℝ) ≤
      (1 / 24) * (Fintype.card (ChainSpace (subsampleDepth d) d) : ℝ) := by
  classical
  let Ω₁ := ChainSpace (subsampleDepth d) d
  let BadChain : Finset Ω₁ := Finset.univ.filter fun ω₁ ↦ ¬ AllBlockPairsGood s₁ s₂ d k z ω₁
  change (BadChain.card : ℝ) ≤ (1 / 24) * (Fintype.card Ω₁ : ℝ)
  by_cases hdk : d ≤ k
  · have hempty : BadChain = ∅ := by
      ext ω₁; simp [BadChain, AllBlockPairsGood, hdk]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hd_pos : 0 < d := by omega
    have hδ0 : 0 < blockDisjDelta s₁ s₂ := by dsimp only [blockDisjDelta]; positivity
    have hδ1 : blockDisjDelta s₁ s₂ ≤ 1 := by
      dsimp only [blockDisjDelta]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (s₁ * s₂ : ℝ) by positivity]
    have hiter := iterSubsampleLen_subsampleDepth_le d
    have hgt := fun t ht ↦ iterSubsampleLen_gt_before_subsampleDepth d t ht
    have hsub_union : BadChain ⊆ (Finset.univ : Finset (Fin s₁ × Fin s₂)).biUnion fun ij ↦
        Finset.univ.filter fun ω₁ : Ω₁ ↦
          ¬ IsGoodChain (subsampleDepth d) d (blockDisjDelta s₁ s₂)
              (fun u ↦ xor (z (Sum.inl (ij.1, u))) (z (Sum.inr (ij.2, u)))) ω₁ := by
      intro ω₁ hω₁
      have hnot := (Finset.mem_filter.mp hω₁).2
      simp only [AllBlockPairsGood, not_forall, not_or] at hnot
      rcases hnot with ⟨ij, _, hbad_ij⟩
      exact Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ ij,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ω₁, hbad_ij⟩⟩
    have hnat := (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
    have hcast : (BadChain.card : ℝ) ≤
        ∑ ij : Fin s₁ × Fin s₂,
          ((Finset.univ.filter fun ω₁ : Ω₁ ↦
            ¬ IsGoodChain (subsampleDepth d) d (blockDisjDelta s₁ s₂)
                (fun u ↦ xor (z (Sum.inl (ij.1, u)))
                  (z (Sum.inr (ij.2, u)))) ω₁).card : ℝ) := by
      exact_mod_cast hnat
    refine hcast.trans ?_
    calc (∑ ij : Fin s₁ × Fin s₂,
          ((Finset.univ.filter fun ω₁ : Ω₁ ↦
            ¬ IsGoodChain (subsampleDepth d) d (blockDisjDelta s₁ s₂)
                (fun u ↦ xor (z (Sum.inl (ij.1, u))) (z (Sum.inr (ij.2, u)))) ω₁).card : ℝ))
        ≤ ∑ _ij : Fin s₁ × Fin s₂,
            (blockDisjDelta s₁ s₂ / 3) * (Fintype.card Ω₁ : ℝ) :=
          Finset.sum_le_sum fun ij _ ↦
            badChain_card_le (subsampleDepth d) d hδ0 hδ1 _ hiter hgt
      _ = (s₁ * s₂ : ℝ) * (blockDisjDelta s₁ s₂ / 3) * (Fintype.card Ω₁ : ℝ) := by
          simp [Fintype.card_prod, mul_assoc]
      _ ≤ (1 / 24) * (Fintype.card Ω₁ : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          dsimp only [blockDisjDelta]
          rw [div_div, mul_one_div, div_le_iff₀ (by positivity)]
          linarith [show (0 : ℝ) ≤ (s₁ * s₂ : ℝ) by positivity]

/-- Conditioned on `AllBlockPairsGood s₁ s₂ d k z ω₁`, at most $1/4$ of the random-subset mask
pairs `ω₂` cause `hammingBlockDisjSample` to disagree with `hammingBlockDisjBool` at `z`. -/
lemma card_bad_hammingBlockDisjSample_of_good {s₁ s₂ d k : ℕ}
    {z : BlockVar s₁ s₂ d → Bool} {ω₁ : ChainSpace (subsampleDepth d) d}
    (hg : AllBlockPairsGood s₁ s₂ d k z ω₁) :
    4 * (Finset.univ.filter fun ω₂ : Fin 2 → Fin s₁ × Fin s₂ → Bool ↦
      evalCube (hammingBlockDisjSample s₁ s₂ d k (ω₁, ω₂)) z ≠
        boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card ≤
      Fintype.card (Fin 2 → Fin s₁ × Fin s₂ → Bool) := by
  classical
  let Ω₂ := Fin 2 → Fin s₁ × Fin s₂ → Bool
  let P_ij : Fin s₁ × Fin s₂ → MvPolynomial (BlockVar s₁ s₂ d) (ZMod 2) := fun ij ↦
    MvPolynomial.aeval (xorPairSubst s₁ s₂ d ij.1 ij.2) (hammingPairBasePoly s₁ s₂ d k ω₁)
  have hP_val : ∀ ij : Fin s₁ × Fin s₂, evalCube (P_ij ij) z =
      boolBit (ZMod 2) (decide
        (hammingCubeDist (fun u ↦ z (Sum.inl (ij.1, u)))
          (fun u ↦ z (Sum.inr (ij.2, u))) ≤ k)) :=
    fun ij ↦ evalCube_hammingPairBasePoly_of_good ij.1 ij.2 (hg ij)
  have hsample_eval : ∀ ω₂ : Ω₂,
      evalCube (hammingBlockDisjSample s₁ s₂ d k (ω₁, ω₂)) z =
        evalCube (zmodTwoDisjPoly P_ij ω₂) z :=
    fun ω₂ ↦ evalCube_multilinPoly (zmodTwoDisjPoly P_ij ω₂) z
  by_cases htarget : hammingBlockDisjBool d k s₁ s₂ z = true
  · rcases (hammingBlockDisjBool_eq_true_iff d k s₁ s₂ z).mp htarget with ⟨i₀, j₀, hdist₀⟩
    have ha₀ : evalCube (P_ij (i₀, j₀)) z = 1 := by
      rw [hP_val (i₀, j₀)]; simp [hdist₀]
    have hc := card_bad_zmodTwoDisjPoly P_ij z ha₀ (t := 2)
    have hcard_eq : (Finset.univ.filter fun ω₂ : Ω₂ ↦
        evalCube (hammingBlockDisjSample s₁ s₂ d k (ω₁, ω₂)) z ≠
          boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card =
        (Finset.univ.filter fun R : Fin 2 → Fin s₁ × Fin s₂ → Bool ↦
          evalCube (zmodTwoDisjPoly P_ij R) z ≠ 1).card := by
      congr 1; ext ω₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsample_eval, htarget,
        boolBit_true]
    rw [hcard_eq]
    change 2 ^ 2 * _ ≤ Fintype.card (Fin 2 → Fin s₁ × Fin s₂ → Bool)
    exact hc.le
  · simp only [Bool.not_eq_true] at htarget
    have hall0 : ∀ ij : Fin s₁ × Fin s₂, evalCube (P_ij ij) z = 0 := by
      intro ij
      rw [hP_val ij]
      have hnot_le : ¬ hammingCubeDist (fun u ↦ z (Sum.inl (ij.1, u)))
          (fun u ↦ z (Sum.inr (ij.2, u))) ≤ k := by
        intro hle
        have ht := (hammingBlockDisjBool_eq_true_iff d k s₁ s₂ z).mpr ⟨ij.1, ij.2, hle⟩
        rw [htarget] at ht; exact Bool.false_ne_true ht
      simp [hnot_le]
    have hempty : (Finset.univ.filter fun ω₂ : Ω₂ ↦
        evalCube (hammingBlockDisjSample s₁ s₂ d k (ω₁, ω₂)) z ≠
          boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)) = ∅ := by
      ext ω₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not, hsample_eval, htarget, boolBit_false,
        evalCube_zmodTwoDisjPoly_eq_zero P_ij ω₂ z hall0]
    rw [hempty, Finset.card_empty]
    omega

private lemma choose_mono_le_half {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction r with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := Nat.choose_succ_right_eq n (a + k)
    have hineq : a + k + 1 ≤ n - (a + k) := by omega
    have hmul : n.choose (a + k) * (a + k + 1) ≤ n.choose (a + k + 1) * (a + k + 1) := by
      calc n.choose (a + k) * (a + k + 1)
          ≤ n.choose (a + k) * (n - (a + k)) := Nat.mul_le_mul_left _ hineq
        _ = n.choose (a + k + 1) * (a + k + 1) := hstep.symm
    have hle := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < a + k + 1)
    exact hprev.trans (by simpa [Nat.add_assoc] using hle)

/-- In the symmetric regime $s \ge 2$ with $d > 80000^2 \log s$, the downward-closed monomial
universe has cardinality at most $s^4 \binom{2 d}{\lfloor 80000 \sqrt{d \log s} \rfloor_+}$. -/
lemma card_blockDisjMonomialUniv_symm_le (s d : ℕ) (hs2_ge : 2 ≤ s)
    (hd_gt : (80000 : ℝ) ^ 2 * Real.log (s : ℝ) < (d : ℝ)) :
    (blockDisjMonomialUniv s s d (blockDisjBaseDeg s s d)).card ≤
      s ^ 4 * (2 * d).choose ⌊80000 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ))⌋₊ := by
  have hs_sq1 : 1 ≤ s ^ 2 := by nlinarith
  have hs_pos : 1 ≤ s ^ 2 * s ^ 2 := by nlinarith
  have hcard1 := card_blockDisjMonomialUniv_le s s d (blockDisjBaseDeg s s d)
  rw [max_eq_left hs_pos] at hcard1
  have hpow_eq : s ^ 2 * s ^ 2 = s ^ 4 := by ring
  rw [hpow_eq] at hcard1
  let D₀s := blockDisjBaseDeg s s d
  have harg_le : 4 ^ 20 / blockDisjDelta s s ≤ (s : ℝ) ^ 46 := by
    dsimp only [blockDisjDelta]
    rw [one_div, div_inv_eq_mul]
    have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2_ge
    have h1 : 4 ^ 20 * (8 * ((s * s : ℝ) + 1)) ≤ (2 : ℝ) ^ 44 * (s : ℝ) ^ 2 := by
      have hs_sq : (s * s : ℝ) + 1 ≤ 2 * (s : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h2 : (2 : ℝ) ^ 44 ≤ (s : ℝ) ^ 44 := pow_le_pow_left₀ (by norm_num) hs_r 44
    calc 4 ^ 20 * (8 * ((s * s : ℝ) + 1))
        ≤ (2 : ℝ) ^ 44 * (s : ℝ) ^ 2 := h1
      _ ≤ (s : ℝ) ^ 44 * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (s : ℝ) ^ 46 := by ring
  have hlog_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
  have hD0_le : (D₀s : ℝ) ≤ 1400 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ)) := by
    have hfl : (D₀s : ℝ) ≤
        200 * Real.sqrt ((d : ℝ) * Real.log (4 ^ 20 / blockDisjDelta s s)) :=
      Nat.floor_le (by positivity)
    have hlog_le : Real.log (4 ^ 20 / blockDisjDelta s s) ≤ 46 * Real.log (s : ℝ) := by
      have hpos_arg : 0 < 4 ^ 20 / blockDisjDelta s s := by
        dsimp only [blockDisjDelta]; positivity
      have h := Real.log_le_log hpos_arg harg_le
      rwa [Real.log_pow] at h
    have hsqrt_le : Real.sqrt ((d : ℝ) * Real.log (4 ^ 20 / blockDisjDelta s s)) ≤
        7 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ)) := by
      have h46 : (d : ℝ) * Real.log (4 ^ 20 / blockDisjDelta s s) ≤
          49 * ((d : ℝ) * Real.log (s : ℝ)) := by
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith [mul_le_mul_of_nonneg_left hlog_le hd_nn]
      have hsqrt49 : Real.sqrt (49 : ℝ) = 7 := by
        rw [show (49 : ℝ) = (7 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt ((d : ℝ) * Real.log (4 ^ 20 / blockDisjDelta s s))
          ≤ Real.sqrt (49 * ((d : ℝ) * Real.log (s : ℝ))) := Real.sqrt_le_sqrt h46
        _ = 7 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), hsqrt49]
    linarith
  let K_target := ⌊80000 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ))⌋₊
  have hsq_lt : (80000 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ))) ^ 2 < (d : ℝ) ^ 2 := by
    have hd_pos : 0 < (d : ℝ) := lt_of_le_of_lt (by positivity) hd_gt
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have h80000_lt_d : 80000 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ)) < (d : ℝ) := by
    by_contra hge; push Not at hge
    have hsq_ge : (d : ℝ) ^ 2 ≤ (80000 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hge 2
    linarith
  have h26 : 26 * (2 * D₀s) ≤ d := by
    have hr : (26 * (2 * D₀s) : ℝ) < (d : ℝ) := by
      have h52 : (52 : ℝ) * (D₀s : ℝ) ≤ 72800 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ)) := by
        linarith
      have hnn : 0 ≤ Real.sqrt ((d : ℝ) * Real.log (s : ℝ)) := Real.sqrt_nonneg _
      have hcast : (26 * (2 * D₀s) : ℝ) = (52 : ℝ) * (D₀s : ℝ) := by ring
      linarith
    exact Nat.le_of_lt (by exact_mod_cast hr)
  have h6D0_le_K : 3 * (2 * D₀s) ≤ K_target := by
    refine Nat.le_floor ?_
    have hnn : 0 ≤ Real.sqrt ((d : ℝ) * Real.log (s : ℝ)) := Real.sqrt_nonneg _
    have h6 : ((3 * (2 * D₀s) : ℕ) : ℝ) ≤ 8400 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ)) := by
      push_cast; linarith
    linarith
  have hK_le_d : K_target ≤ d := by
    have hfl : (K_target : ℝ) ≤ 80000 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ)) :=
      Nat.floor_le (by positivity)
    exact Nat.le_of_lt (by exact_mod_cast (lt_of_le_of_lt hfl h80000_lt_d))
  have hbinom1 := sum_choose_four_mul_le_choose_two_mul d (2 * D₀s) h26
  have hbinom2 : (2 * d).choose (3 * (2 * D₀s)) ≤ (2 * d).choose K_target :=
    choose_mono_le_half h6D0_le_K (by omega)
  exact hcard1.trans (Nat.mul_le_mul_left (s ^ 4) (hbinom1.trans hbinom2))

/-- Pointwise correctness and degree/monomial bounds for `hammingBlockDisjPMF`:
1. `hammingBlockDisjPMF s₁ s₂ d k` is a `(2 * blockDisjBaseDeg s₁ s₂ d, 1 / 3)`-probabilistic
   polynomial for `hammingBlockDisjBool d k s₁ s₂` over $\mathbb{Z}/2\mathbb{Z}$.
2. Every sampled polynomial has multilinear support contained in the deterministic downward-closed
   family `blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d)`.
3. In the symmetric regime $s_1 = s_2 = s \ge 2$ with $d > 80000^2 \log s$, the monomial universe
   has cardinality at most $s^4 \binom{2 d}{\lfloor 80000 \sqrt{d \log s} \rfloor_+}$. -/
theorem exists_probabilisticPoly_hammingBlockDisj (s₁ s₂ d k : ℕ) :
    let D₀ := blockDisjBaseDeg s₁ s₂ d
    let U := blockDisjMonomialUniv s₁ s₂ d D₀
    IsProbabilisticPoly (hammingBlockDisjPMF s₁ s₂ d k)
      (hammingBlockDisjBool d k s₁ s₂) (2 * D₀) (1 / 3) ∧
    (∀ p ∈ (hammingBlockDisjPMF s₁ s₂ d k).support,
      HasMultilinearSupport p ∧ (∀ m ∈ p.support, m.support ∈ U) ∧ p.support.card ≤ U.card) ∧
    (∀ s : ℕ, s₁ = s → s₂ = s → 2 ≤ s →
      (80000 : ℝ) ^ 2 * Real.log (s : ℝ) < (d : ℝ) →
      U.card ≤ s ^ 4 * (2 * d).choose ⌊80000 * Real.sqrt ((d : ℝ) * Real.log (s : ℝ))⌋₊) := by
  classical
  intro D₀ U
  refine ⟨?_, ?_, ?_⟩
  · rw [isProbabilisticPoly_def]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases mem_support_uniformSamplePMF_iff.mp hp with ⟨ω, rfl⟩
      exact totalDegree_hammingBlockDisjSample_le s₁ s₂ d k ω
    · intro z
      dsimp only [hammingBlockDisjPMF]
      rw [toReal_toOuterMeasure_uniformSamplePMF,
        div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      let Ω₁ := ChainSpace (subsampleDepth d) d
      let Ω₂ := Fin 2 → Fin s₁ × Fin s₂ → Bool
      let BadAll := Finset.univ.filter fun ω : Ω₁ × Ω₂ ↦
        evalCube (hammingBlockDisjSample s₁ s₂ d k ω) z ≠
          boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)
      let BadChain : Finset Ω₁ := Finset.univ.filter fun ω₁ ↦ ¬ AllBlockPairsGood s₁ s₂ d k z ω₁
      have hbadChain_le : (BadChain.card : ℝ) ≤ (1 / 24) * (Fintype.card Ω₁ : ℝ) :=
        card_not_allBlockPairsGood_le s₁ s₂ d k z
      let BadRSMap (ω₁ : Ω₁) : Finset Ω₂ :=
        if AllBlockPairsGood s₁ s₂ d k z ω₁ then
          Finset.univ.filter fun ω₂ : Ω₂ ↦
            evalCube (hammingBlockDisjSample s₁ s₂ d k (ω₁, ω₂)) z ≠
              boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)
        else ∅
      have hsub_prod : BadAll ⊆ (BadChain ×ˢ (Finset.univ : Finset Ω₂)) ∪
          ((Finset.univ : Finset Ω₁).sigma BadRSMap).map
            ⟨fun p ↦ (p.1, p.2), fun p₁ p₂ h ↦ by
              rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl⟩ := by
        intro ω hω
        have hbad := (Finset.mem_filter.mp hω).2
        by_cases hg : AllBlockPairsGood s₁ s₂ d k z ω.1
        · refine Finset.mem_union_right _ (Finset.mem_map.mpr
            ⟨⟨ω.1, ω.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.eta ω⟩)
          simp [BadRSMap, hg, hbad]
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, Finset.mem_univ _⟩)
      have hnat_bound : BadAll.card ≤ BadChain.card * Fintype.card Ω₂ +
          ∑ ω₁ : Ω₁, (BadRSMap ω₁).card := by
        refine (Finset.card_le_card hsub_prod).trans ((Finset.card_union_le _ _).trans ?_)
        rw [Finset.card_product, Finset.card_univ, Finset.card_map, Finset.card_sigma]
      have hsum_rs : 4 * (∑ ω₁ : Ω₁, (BadRSMap ω₁).card) ≤ Fintype.card Ω₁ * Fintype.card Ω₂ := by
        calc 4 * ∑ ω₁ : Ω₁, (BadRSMap ω₁).card
            = ∑ ω₁ : Ω₁, 4 * (BadRSMap ω₁).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _ω₁ : Ω₁, Fintype.card Ω₂ := by
              refine Finset.sum_le_sum fun ω₁ _ ↦ ?_
              dsimp only [BadRSMap]
              split_ifs with hg
              · exact card_bad_hammingBlockDisjSample_of_good hg
              · simp
          _ = Fintype.card Ω₁ * Fintype.card Ω₂ := by simp
      have hreal_bound : (BadAll.card : ℝ) ≤
          ((1 / 24 : ℝ) + (1 / 4 : ℝ)) * ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ)) := by
        have hc1 : (BadAll.card : ℝ) ≤ (BadChain.card : ℝ) * (Fintype.card Ω₂ : ℝ) +
            ∑ ω₁ : Ω₁, ((BadRSMap ω₁).card : ℝ) := by exact_mod_cast hnat_bound
        have hc2 : 4 * (∑ ω₁ : Ω₁, ((BadRSMap ω₁).card : ℝ)) ≤
            (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) := by exact_mod_cast hsum_rs
        have hc3 : (BadChain.card : ℝ) * (Fintype.card Ω₂ : ℝ) ≤
            (1 / 24) * (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hbadChain_le (Nat.cast_nonneg _)
        linarith
      have hcard_prod : (Fintype.card (Ω₁ × Ω₂) : ℝ) =
          (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) := by
        exact_mod_cast Fintype.card_prod Ω₁ Ω₂
      change (BadAll.card : ℝ) ≤ (1 / 3) * (Fintype.card (Ω₁ × Ω₂) : ℝ)
      rw [hcard_prod]
      linarith [show (0 : ℝ) ≤ (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) by positivity]
  · intro p hp
    rcases mem_support_uniformSamplePMF_iff.mp hp with ⟨ω, rfl⟩
    have hml : HasMultilinearSupport (hammingBlockDisjSample s₁ s₂ d k ω) :=
      hasMultilinearSupport_multilinPoly _
    have hmemU : ∀ m ∈ (hammingBlockDisjSample s₁ s₂ d k ω).support, m.support ∈ U :=
      fun m hm ↦ mem_blockDisjMonomialUniv_of_mem_support s₁ s₂ d k ω hm
    refine ⟨hml, hmemU, ?_⟩
    rw [hasMultilinearSupport_def] at hml
    refine Finset.card_le_card_of_injOn (fun m ↦ m.support) hmemU ?_
    intro m₁ hm₁ m₂ hm₂ heq
    change m₁.support = m₂.support at heq
    ext v
    by_cases hv : v ∈ m₁.support
    · have hv2 : v ∈ m₂.support := by rwa [← heq]
      have h1ne := Finsupp.mem_support_iff.mp hv
      have h2ne := Finsupp.mem_support_iff.mp hv2
      have h1le := hml m₁ hm₁ v
      have h2le := hml m₂ hm₂ v
      omega
    · have hv2 : v ∉ m₂.support := by rwa [← heq]
      rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp hv2]
  · intro s hs1 hs2 hs2_ge hd_gt
    cases hs1; cases hs2
    exact card_blockDisjMonomialUniv_symm_le s₁ d hs2_ge hd_gt

end Computability
