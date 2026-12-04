module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import TauCeti.Combinatorics.Young.Diagram

/-!
# Combinatorial Plethysm Configurations, Raising Operators, and Manivel's Stability

For $d, n \in \mathbb{N}$ and a Young diagram $\mu$ with $\ell(\mu) = \mu.\mathrm{colLen}(0)$, this
module formalizes the combinatorial weight space $W_k(\mu, d, n)$ of $S^d_k(S^n_k(k \oplus T))$ at
weight $(dn - |\mu|, \mu)$, its Leibniz raising-operator kernel $\mathrm{HW}_k(\mu, d, n)$, and
Manivel's monotonicity and stability theorems ($p(\mu, d, n) = p(\mu, |\mu|, |\mu|)$ for
$d, n \ge |\mu|$).

## Main declarations

* `YoungDiagram.TMonomial`, `YoungDiagram.targetWeight`, `YoungDiagram.tDegree`,
  `YoungDiagram.IsPlethysmConfig`, `YoungDiagram.PlethysmConfig`, `YoungDiagram.singleRowDiagram`.
* `YoungDiagram.PlethysmWeightSpace`, `YoungDiagram.decCoord`, `YoungDiagram.shiftCoord`,
  `YoungDiagram.multisetDeriv`, `YoungDiagram.padZeroFinsupp`, `YoungDiagram.raisingOp1`,
  `YoungDiagram.raisingOpT`, `YoungDiagram.PlethysmHW`, `YoungDiagram.plethysmMult`.
* `YoungDiagram.shiftConfig`, `YoungDiagram.shiftWeightLinearMap`, `YoungDiagram.shiftHWLinearMap`,
  `YoungDiagram.finrank_plethysmHW_mono`, `YoungDiagram.plethysmMult_mono`,
  `YoungDiagram.stableConfigEquiv`, `YoungDiagram.stableWeightSpaceLinearEquiv`,
  `YoungDiagram.stableHWLinearEquiv`, `YoungDiagram.plethysmMult_stable`.
-/

public section

namespace YoungDiagram

/-! ### Exponent Vectors, Row-Length Target Weight, and Plethysm Configurations -/

/-- Exponent vector $m : \{0, \dots, \ell(\mu) - 1\} \to \mathbb{N}$ on the rows of $\mu$. -/
abbrev TMonomial (μ : YoungDiagram) : Type := Fin (μ.colLen 0) → ℕ

/-- Target row-length weight vector $w(\mu) = (\mu_0, \dots, \mu_{\ell(\mu) - 1})$ of $\mu$. -/
def targetWeight (μ : YoungDiagram) : TMonomial μ := fun i ↦ μ.rowLen i.1

/-- Definitional formula for the row-length target weight `YoungDiagram.targetWeight`. -/
theorem targetWeight_def (μ : YoungDiagram) : μ.targetWeight = fun i ↦ μ.rowLen i.1 := by rfl

/-- Evaluation of `YoungDiagram.targetWeight` at row index $i$: $w(\mu)_i = \mu_i$. -/
@[simp, grind =] theorem targetWeight_apply (μ : YoungDiagram) (i : Fin (μ.colLen 0)) :
    μ.targetWeight i = μ.rowLen i.1 := by rfl

/-- The target weight vector of the empty Young diagram $\bot$ is zero. -/
@[simp, grind =] theorem targetWeight_bot : (⊥ : YoungDiagram).targetWeight = 0 :=
  funext fun i ↦ Fin.elim0 (Fin.cast (colLen_bot 0) i)

/-- Additive total-degree homomorphism $\deg_T(m) = \sum_{i < \ell(\mu)} m(i)$. -/
def tDegree (μ : YoungDiagram) : TMonomial μ →+ ℕ where
  toFun m := ∑ i : Fin (μ.colLen 0), m i
  map_zero' := Finset.sum_const_zero
  map_add' _ _ := Finset.sum_add_distrib

/-- Evaluation of `YoungDiagram.tDegree` on an exponent vector $m$. -/
@[simp, grind =] theorem tDegree_apply (μ : YoungDiagram) (m : TMonomial μ) :
    μ.tDegree m = ∑ i : Fin (μ.colLen 0), m i := by rfl

/-- An exponent vector has total degree $0$ if and only if it is the zero vector. -/
@[grind =] theorem tDegree_eq_zero_iff {μ : YoungDiagram} {m : TMonomial μ} :
    μ.tDegree m = 0 ↔ m = 0 := by simp [tDegree_apply, Finset.sum_eq_zero_iff, funext_iff]

/-- Every nonzero exponent vector $m \in \mathcal{T}(\mu)$ has positive total degree. -/
theorem pos_tDegree_of_ne_zero {μ : YoungDiagram} {m : TMonomial μ} (hm : m ≠ 0) :
    0 < μ.tDegree m :=
  Nat.pos_of_ne_zero (mt tDegree_eq_zero_iff.mp hm)

/-- Total degree of the row-length weight vector $w(\mu)$ equals the cell cardinality $|\mu|$. -/
@[grind =] theorem tDegree_targetWeight (μ : YoungDiagram) : μ.tDegree μ.targetWeight = μ.card := by
  simp only [tDegree_apply, targetWeight_apply]
  rw [Fin.sum_univ_eq_sum_range μ.rowLen (μ.colLen 0), ← card_eq_sum_range_rowLen μ le_rfl]

private theorem sum_map_tDegree_eq_card {μ : YoungDiagram} {M : Multiset (TMonomial μ)}
    (hsum : M.sum = μ.targetWeight) : (M.map μ.tDegree).sum = μ.card := by
  rw [← map_multiset_sum, hsum, tDegree_targetWeight]

private theorem tDegree_le_card_of_mem_of_sum_eq {μ : YoungDiagram} {M : Multiset (TMonomial μ)}
    (hsum : M.sum = μ.targetWeight) {m : TMonomial μ} (hm : m ∈ M) : μ.tDegree m ≤ μ.card := by
  rw [← sum_map_tDegree_eq_card hsum]
  exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem μ.tDegree hm)

/-- Any $d$-element multiset $M$ of exponent vectors with $\sum_{m \in M} m = w(\mu)$ has at most
$|\mu|$ nonzero members, and therefore contains at least $d - |\mu|$ copies of $0$. -/
theorem replicate_zero_le_of_sum_eq_targetWeight {μ : YoungDiagram} {d : ℕ}
    {M : Multiset (TMonomial μ)} (hcard : M.card = d) (hsum : M.sum = μ.targetWeight) :
    Multiset.replicate (d - μ.card) (0 : TMonomial μ) ≤ M := by
  rw [← Multiset.le_count_iff_replicate_le]
  have hdecomp : M.filter (0 = ·) + M.filter (fun m ↦ ¬ 0 = m) = M :=
    Multiset.filter_add_not (0 = ·) M
  have hsplit : M.card = (M.filter (0 = ·)).card + (M.filter (fun m ↦ ¬ 0 = m)).card := by
    rw [← Multiset.card_add, hdecomp]
  have hcount : (M.filter (0 = ·)).card = M.count 0 :=
    (Multiset.count_eq_card_filter_eq M 0).symm
  have hnonzero : (M.filter (fun m ↦ ¬ 0 = m)).card ≤ μ.card := by
    have hsum_split :
        ((M.filter (fun m ↦ ¬ 0 = m)).map μ.tDegree).sum ≤ (M.map μ.tDegree).sum := by
      have hmap := congrArg (fun N : Multiset (TMonomial μ) ↦ (N.map μ.tDegree).sum) hdecomp
      rw [Multiset.map_add, Multiset.sum_add] at hmap
      omega
    calc
      (M.filter (fun m ↦ ¬ 0 = m)).card
        = ((M.filter (fun m ↦ ¬ 0 = m)).map (fun _ ↦ 1)).sum := by simp
      _ ≤ ((M.filter (fun m ↦ ¬ 0 = m)).map μ.tDegree).sum :=
        Multiset.sum_map_le_sum_map _ _ fun m hm ↦
          pos_tDegree_of_ne_zero (Ne.symm (Multiset.mem_filter.mp hm).2)
      _ ≤ (M.map μ.tDegree).sum := hsum_split
      _ = μ.card := sum_map_tDegree_eq_card hsum
  omega

/-- A multiset $M \in \mathrm{Multiset}(\mathcal{T}(\mu))$ is a plethysm configuration for
$(\mu, d, n)$ if $|M| = d$, $\sum_{m \in M} m = w(\mu)$, and $\deg_T(m) \le n$ for every
$m \in M$. -/
def IsPlethysmConfig (μ : YoungDiagram) (d n : ℕ) (M : Multiset (TMonomial μ)) : Prop :=
  M.card = d ∧ M.sum = μ.targetWeight ∧ ∀ m ∈ M, μ.tDegree m ≤ n

/-- Characterization of `YoungDiagram.IsPlethysmConfig` by cardinality, row-length sum, and member
degree bound. -/
@[simp, grind =] theorem isPlethysmConfig_iff {μ : YoungDiagram} {d n : ℕ}
    {M : Multiset (TMonomial μ)} :
    μ.IsPlethysmConfig d n M ↔
      M.card = d ∧ M.sum = μ.targetWeight ∧ ∀ m ∈ M, μ.tDegree m ≤ n := by rfl

/-- Membership in `YoungDiagram.IsPlethysmConfig` is decidable. -/
instance instDecidablePredIsPlethysmConfig (μ : YoungDiagram) (d n : ℕ) :
    DecidablePred (μ.IsPlethysmConfig d n) :=
  fun _ ↦ decidable_of_iff' _ isPlethysmConfig_iff

/-- Type $\mathcal{C}(\mu, d, n)$ of plethysm configurations for $(\mu, d, n)$. -/
abbrev PlethysmConfig (μ : YoungDiagram) (d n : ℕ) : Type :=
  { M : Multiset (TMonomial μ) // μ.IsPlethysmConfig d n M }

/-- Member degrees of any $M \in \mathcal{C}(\mu, d, n)$ sum to $|\mu|$. -/
@[grind =] theorem sum_tDegree_of_mem_plethysmConfig {μ : YoungDiagram} {d n : ℕ}
    (M : μ.PlethysmConfig d n) : (M.1.map μ.tDegree).sum = μ.card :=
  sum_map_tDegree_eq_card (isPlethysmConfig_iff.mp M.2).2.1

/-- Every member $m \in M$ of $M \in \mathcal{C}(\mu, d, n)$ satisfies $\deg_T(m) \le |\mu|$. -/
theorem tDegree_le_card_of_mem_plethysmConfig {μ : YoungDiagram} {d n : ℕ}
    (M : μ.PlethysmConfig d n) {m : TMonomial μ} (hm : m ∈ M.1) : μ.tDegree m ≤ μ.card :=
  tDegree_le_card_of_mem_of_sum_eq (isPlethysmConfig_iff.mp M.2).2.1 hm

/-- The configuration type `YoungDiagram.PlethysmConfig` is finite for all $\mu$, $d$, and $n$. -/
instance instFintypePlethysmConfig (μ : YoungDiagram) (d n : ℕ) :
    Fintype (μ.PlethysmConfig d n) := by
  let box : Finset (TMonomial μ) :=
    Fintype.piFinset fun i : Fin (μ.colLen 0) ↦ Finset.range (μ.rowLen i.1 + 1)
  refine Fintype.subtype
    ((Finset.univ.image
        (fun f : Fin d → box ↦
          (List.ofFn (fun r ↦ (f r).1) : Multiset (TMonomial μ)))).filter
      (μ.IsPlethysmConfig d n))
    fun M ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hM
  rcases isPlethysmConfig_iff.mp hM with ⟨hcard, hsum, -⟩
  have hmem_M : ∀ m ∈ M, m ∈ box := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle : m i ≤ M.sum i := by
      change (Pi.evalAddMonoidHom (fun _ : Fin (μ.colLen 0) ↦ ℕ) i) m ≤
        (Pi.evalAddMonoidHom (fun _ : Fin (μ.colLen 0) ↦ ℕ) i) M.sum
      rw [map_multiset_sum]
      exact Multiset.le_sum_of_mem
        (Multiset.mem_map_of_mem (Pi.evalAddMonoidHom (fun _ : Fin (μ.colLen 0) ↦ ℕ) i) hm)
    rwa [hsum, targetWeight_apply] at hle
  obtain ⟨l, rfl⟩ := Quotient.exists_rep M
  have hlen : l.length = d := hcard
  have hmem : ∀ m ∈ l, m ∈ box := fun m hm ↦ hmem_M m (Multiset.mem_coe.mpr hm)
  refine ⟨fun r ↦ ⟨l[r.1]'(r.2.trans_eq hlen.symm), hmem _ (List.getElem_mem _)⟩, ?_⟩
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro i hi₁ hi₂
  simp

/-- On the empty Young diagram $\bot$, a multiset $M$ is a $(d, n)$-plethysm configuration if and
only if $M$ consists of $d$ copies of $0$. -/
@[grind =] theorem isPlethysmConfig_bot_iff {d n : ℕ}
    {M : Multiset (TMonomial (⊥ : YoungDiagram))} :
    (⊥ : YoungDiagram).IsPlethysmConfig d n M ↔
      M = Multiset.replicate d (0 : TMonomial (⊥ : YoungDiagram)) := by
  have hsub : Subsingleton (TMonomial (⊥ : YoungDiagram)) :=
    ⟨fun f g ↦ funext fun i ↦ Fin.elim0 (Fin.cast (colLen_bot 0) i)⟩
  rw [isPlethysmConfig_iff]
  constructor
  · rintro ⟨hcard, -, -⟩
    rw [← hcard]
    exact Multiset.eq_replicate_card.mpr fun m _ ↦ Subsingleton.elim m 0
  · rintro rfl
    refine ⟨Multiset.card_replicate d 0, Subsingleton.elim _ _, fun m hm ↦ ?_⟩
    rw [Multiset.eq_of_mem_replicate hm, map_zero]
    exact Nat.zero_le n

/-- Unique $(d, n)$-plethysm configuration on the empty Young diagram $\bot$. -/
def botPlethysmConfig (d n : ℕ) : (⊥ : YoungDiagram).PlethysmConfig d n :=
  ⟨Multiset.replicate d 0, isPlethysmConfig_bot_iff.mpr rfl⟩

@[simp, grind =] theorem botPlethysmConfig_val (d n : ℕ) :
    (botPlethysmConfig d n).1 = Multiset.replicate d (0 : TMonomial (⊥ : YoungDiagram)) := by rfl

/-- On the empty Young diagram $\bot$, `YoungDiagram.PlethysmConfig` has a unique element. -/
instance instUniquePlethysmConfigBot (d n : ℕ) :
    Unique ((⊥ : YoungDiagram).PlethysmConfig d n) where
  default := botPlethysmConfig d n
  uniq M := Subtype.ext ((isPlethysmConfig_bot_iff.mp M.2).trans (botPlethysmConfig_val d n).symm)

/-! ### Single-Row Young Diagram and Nontrivial Separation Witnesses -/

private theorem isLowerSet_singleRowCells (r : ℕ) :
    IsLowerSet ((({0} : Finset ℕ) ×ˢ Finset.range r : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ hmem
  simp only [Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Set.mem_singleton_iff,
    Finset.mem_coe, Finset.mem_range] at hmem ⊢
  omega

/-- Single-row Young diagram $(r)$ with cell set $\{0\} \times \{0, \dots, r - 1\}$. -/
def singleRowDiagram (r : ℕ) : YoungDiagram where
  cells := ({0} : Finset ℕ) ×ˢ Finset.range r
  isLowerSet := isLowerSet_singleRowCells r

@[simp, grind =] theorem cells_singleRowDiagram (r : ℕ) :
    (singleRowDiagram r).cells = ({0} : Finset ℕ) ×ˢ Finset.range r := by rfl

@[simp, grind =] theorem mem_singleRowDiagram_iff {r : ℕ} {c : ℕ × ℕ} :
    c ∈ singleRowDiagram r ↔ c.1 = 0 ∧ c.2 < r := by
  rcases c with ⟨i, j⟩
  simp [← mem_cells, cells_singleRowDiagram, eq_comm, and_comm]

/-- The single-row Young diagram `singleRowDiagram r` has cell cardinality $r$. -/
@[simp, grind =] theorem card_singleRowDiagram (r : ℕ) : (singleRowDiagram r).card = r := by
  simp [YoungDiagram.card, cells_singleRowDiagram]

/-- Positive non-vacuity witness: for the single-row diagram $\mu = (2)$, the two-element multiset
$\{w(\mu), 0\}$ is a valid $(2, 2)$-plethysm configuration. -/
theorem isPlethysmConfig_singleRow_two :
    (singleRowDiagram 2).IsPlethysmConfig 2 2 ({(singleRowDiagram 2).targetWeight, 0}) := by
  have hdeg : (singleRowDiagram 2).tDegree (singleRowDiagram 2).targetWeight = 2 := by
    rw [tDegree_targetWeight, card_singleRowDiagram]
  rw [isPlethysmConfig_iff]
  refine ⟨by simp, by simp, fun m hm ↦ ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact le_of_eq hdeg
  · simp only [map_zero, Nat.zero_le]

/-- `PlethysmConfig` on `singleRowDiagram 2` at $(d, n) = (2, 2)$ is nonempty. -/
theorem nonempty_plethysmConfig_singleRow_two :
    Nonempty ((singleRowDiagram 2).PlethysmConfig 2 2) :=
  ⟨⟨{(singleRowDiagram 2).targetWeight, 0}, isPlethysmConfig_singleRow_two⟩⟩

/-- Negative separation witness: for $\mu = (2)$, the empty multiset $0$ is not a valid
$(2, 2)$-plethysm configuration. -/
theorem not_isPlethysmConfig_singleRow_two_zero :
    ¬ (singleRowDiagram 2).IsPlethysmConfig 2 2 0 := by
  intro h
  have hcard := (isPlethysmConfig_iff.mp h).1
  simp at hcard

/-! ### Weight Spaces, Leibniz Multiset Derivations, Raising Operators, and Highest Weights -/

/-- Free $k$-module $W_k(\mu, d, n) = k^{(\mathcal{C}(\mu, d, n))}$ on plethysm configurations. -/
abbrev PlethysmWeightSpace (k : Type*) [Semiring k] (μ : YoungDiagram) (d n : ℕ) : Type _ :=
  μ.PlethysmConfig d n →₀ k

/-- Single-factor transition $\delta_j(m)$ decrementing coordinate $j$ by $1$ (clamped at $0$). -/
def decCoord (μ : YoungDiagram) (j : Fin (μ.colLen 0)) (m : TMonomial μ) : TMonomial μ :=
  Function.update m j (m j - 1)

/-- Definitional formula for `YoungDiagram.decCoord` via `Function.update`. -/
theorem decCoord_def (μ : YoungDiagram) (j : Fin (μ.colLen 0)) (m : TMonomial μ) :
    μ.decCoord j m = Function.update m j (m j - 1) := by rfl

@[simp, grind =] theorem decCoord_apply_self (μ : YoungDiagram) (j : Fin (μ.colLen 0))
    (m : TMonomial μ) :
    μ.decCoord j m j = m j - 1 := by simp [decCoord]

@[simp, grind =] theorem decCoord_apply_of_ne (μ : YoungDiagram) {j r : Fin (μ.colLen 0)}
    (m : TMonomial μ)
    (hjr : r ≠ j) : μ.decCoord j m r = m r := by simp [decCoord, hjr]

/-- Single-factor exponent transition $\delta_{i, j}(m)$ decrementing coordinate $j$ by $1$
(clamped at $0$) and subsequently incrementing coordinate $i$ by $1$. -/
def shiftCoord (μ : YoungDiagram) (i j : Fin (μ.colLen 0)) (m : TMonomial μ) : TMonomial μ :=
  Function.update (μ.decCoord j m) i ((μ.decCoord j m) i + 1)

/-- Definitional formula for `YoungDiagram.shiftCoord` via `Function.update` and
`YoungDiagram.decCoord`. -/
theorem shiftCoord_def (μ : YoungDiagram) (i j : Fin (μ.colLen 0)) (m : TMonomial μ) :
    μ.shiftCoord i j m = Function.update (μ.decCoord j m) i ((μ.decCoord j m) i + 1) := by rfl

@[simp, grind =] theorem shiftCoord_apply_self (μ : YoungDiagram) (i j : Fin (μ.colLen 0))
    (m : TMonomial μ) :
    μ.shiftCoord i j m i = μ.decCoord j m i + 1 := by simp [shiftCoord]

@[simp, grind =] theorem shiftCoord_apply_of_ne (μ : YoungDiagram) {i j r : Fin (μ.colLen 0)}
    (m : TMonomial μ)
    (hri : r ≠ i) : μ.shiftCoord i j m r = μ.decCoord j m r := by simp [shiftCoord, hri]

/-- Leibniz multiset derivation
$D_{j, \tau}(M) = \sum_{m \in M} m(j) \cdot e_{\{\tau(m)\} \sqcup (M \setminus \{m\})}$ on
multisets of exponent vectors over a commutative ring $k$. -/
noncomputable def multisetDeriv (k : Type*) [CommRing k] {μ : YoungDiagram}
    (j : Fin (μ.colLen 0)) (trans : TMonomial μ → TMonomial μ) (M : Multiset (TMonomial μ)) :
    Multiset (TMonomial μ) →₀ k :=
  (M.map fun m ↦ (m j : k) • Finsupp.single (trans m ::ₘ M.erase m) (1 : k)).sum

/-- Definitional formula for the Leibniz multiset derivation `YoungDiagram.multisetDeriv`. -/
theorem multisetDeriv_def (k : Type*) [CommRing k] {μ : YoungDiagram}
    (j : Fin (μ.colLen 0)) (trans : TMonomial μ → TMonomial μ) (M : Multiset (TMonomial μ)) :
    multisetDeriv k j trans M =
      (M.map fun m ↦ (m j : k) • Finsupp.single (trans m ::ₘ M.erase m) (1 : k)).sum := by rfl

@[simp, grind =] theorem multisetDeriv_zero (k : Type*) [CommRing k] {μ : YoungDiagram}
    (j : Fin (μ.colLen 0)) (trans : TMonomial μ → TMonomial μ) :
    multisetDeriv k j trans (0 : Multiset (TMonomial μ)) = 0 := by simp [multisetDeriv]

@[simp, grind =] theorem multisetDeriv_singleton (k : Type*) [CommRing k] {μ : YoungDiagram}
    (j : Fin (μ.colLen 0)) (trans : TMonomial μ → TMonomial μ) (m : TMonomial μ) :
    multisetDeriv k j trans ({m} : Multiset (TMonomial μ)) =
      Finsupp.single ({trans m} : Multiset (TMonomial μ)) (m j : k) := by simp [multisetDeriv]

/-- Linear map $\iota_r : k^{(\mathrm{Multiset}(\mathcal{T}(\mu)))} \to
k^{(\mathrm{Multiset}(\mathcal{T}(\mu)))}$ adjoining $r$ copies of the zero exponent vector $0$ to
each multiset. -/
noncomputable def padZeroFinsupp (k : Type*) [CommRing k] (μ : YoungDiagram) (r : ℕ) :
    (Multiset (TMonomial μ) →₀ k) →ₗ[k] (Multiset (TMonomial μ) →₀ k) :=
  Finsupp.lmapDomain k k (fun M : Multiset (TMonomial μ) ↦ M + Multiset.replicate r 0)

/-- Definitional formula for `YoungDiagram.padZeroFinsupp` via `Finsupp.lmapDomain`. -/
theorem padZeroFinsupp_def (k : Type*) [CommRing k] (μ : YoungDiagram) (r : ℕ) :
    padZeroFinsupp k μ r =
      Finsupp.lmapDomain k k (fun M : Multiset (TMonomial μ) ↦ M + Multiset.replicate r 0) := by
  rfl

@[simp, grind =] theorem padZeroFinsupp_single (k : Type*) [CommRing k] (μ : YoungDiagram) (r : ℕ)
    (M : Multiset (TMonomial μ)) (c : k) :
    padZeroFinsupp k μ r (Finsupp.single M c) =
      Finsupp.single (M + Multiset.replicate r (0 : TMonomial μ)) c := by simp [padZeroFinsupp]

/-- Adjoining $r$ copies of $0$ via `YoungDiagram.padZeroFinsupp` is injective. -/
theorem padZeroFinsupp_injective (k : Type*) [CommRing k] (μ : YoungDiagram) (r : ℕ) :
    Function.Injective (padZeroFinsupp k μ r) :=
  Finsupp.mapDomain_injective (add_left_injective (Multiset.replicate r (0 : TMonomial μ)))

/-- Adjoining $r$ copies of $0$ to a multiset $M$ intertwines `YoungDiagram.multisetDeriv` with
`YoungDiagram.padZeroFinsupp`. -/
@[simp, grind =] theorem multisetDeriv_add_replicate_zero (k : Type*) [CommRing k]
    {μ : YoungDiagram}
    (j : Fin (μ.colLen 0)) (trans : TMonomial μ → TMonomial μ) (M : Multiset (TMonomial μ))
    (r : ℕ) :
    multisetDeriv k j trans (M + Multiset.replicate r (0 : TMonomial μ)) =
      padZeroFinsupp k μ r (multisetDeriv k j trans M) := by
  classical
  rw [multisetDeriv_def, multisetDeriv_def, Multiset.map_add, Multiset.sum_add]
  have hrep : (Multiset.map (fun m : TMonomial μ ↦
      (m j : k) • Finsupp.single (trans m ::ₘ (M + Multiset.replicate r 0).erase m) (1 : k))
      (Multiset.replicate r 0)).sum = 0 := by
    rw [Multiset.map_replicate, Multiset.sum_replicate]
    simp
  rw [hrep, add_zero, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun m hm ↦ ?_
  rw [Multiset.erase_add_left_pos _ hm]
  simp [padZeroFinsupp]

/-- The $x_1$-raising operator $E_{1, j} : W_k(\mu, d, n) \to
k^{(\mathrm{Multiset}(\mathcal{T}(\mu)))}$ extending `multisetDeriv k j (μ.decCoord j)`
$k$-linearly from basis configurations. -/
noncomputable def raisingOp1 (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ)
    (j : Fin (μ.colLen 0)) : μ.PlethysmWeightSpace k d n →ₗ[k] (Multiset (TMonomial μ) →₀ k) :=
  Finsupp.lsum k fun x : μ.PlethysmConfig d n ↦
    LinearMap.toSpanSingleton k (Multiset (TMonomial μ) →₀ k)
      (multisetDeriv k j (μ.decCoord j) x.1)

/-- Definitional formula for the $x_1$-raising operator `YoungDiagram.raisingOp1` via
`Finsupp.lsum`. -/
theorem raisingOp1_def (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ)
    (j : Fin (μ.colLen 0)) :
    μ.raisingOp1 k d n j =
      Finsupp.lsum k fun x : μ.PlethysmConfig d n ↦
        LinearMap.toSpanSingleton k (Multiset (TMonomial μ) →₀ k)
          (multisetDeriv k j (μ.decCoord j) x.1) := by rfl

@[simp, grind =] theorem raisingOp1_single (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ)
    (j : Fin (μ.colLen 0)) (x : μ.PlethysmConfig d n) (c : k) :
    μ.raisingOp1 k d n j (Finsupp.single x c) = c • multisetDeriv k j (μ.decCoord j) x.1 := by
  simp [raisingOp1]

/-- The $T$-raising operator $E_{i, j} : W_k(\mu, d, n) \to
k^{(\mathrm{Multiset}(\mathcal{T}(\mu)))}$, extending `multisetDeriv k j (μ.shiftCoord i j)`
$k$-linearly when $i < j$ and equal to $0$ when $i \ge j$. -/
noncomputable def raisingOpT (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ)
    (i j : Fin (μ.colLen 0)) : μ.PlethysmWeightSpace k d n →ₗ[k] (Multiset (TMonomial μ) →₀ k) :=
  if i < j then
    Finsupp.lsum k fun x : μ.PlethysmConfig d n ↦
      LinearMap.toSpanSingleton k (Multiset (TMonomial μ) →₀ k)
        (multisetDeriv k j (μ.shiftCoord i j) x.1)
  else 0

/-- Definitional formula for the $T$-raising operator `YoungDiagram.raisingOpT`. -/
theorem raisingOpT_def (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ)
    (i j : Fin (μ.colLen 0)) :
    μ.raisingOpT k d n i j =
      if i < j then
        Finsupp.lsum k fun x : μ.PlethysmConfig d n ↦
          LinearMap.toSpanSingleton k (Multiset (TMonomial μ) →₀ k)
            (multisetDeriv k j (μ.shiftCoord i j) x.1)
      else 0 := by rfl

@[simp, grind =] theorem raisingOpT_single_of_lt (k : Type*) [CommRing k] (μ : YoungDiagram)
    (d n : ℕ)
    {i j : Fin (μ.colLen 0)} (hij : i < j) (x : μ.PlethysmConfig d n) (c : k) :
    μ.raisingOpT k d n i j (Finsupp.single x c) =
      c • multisetDeriv k j (μ.shiftCoord i j) x.1 := by simp [raisingOpT, hij]

@[simp, grind =] theorem raisingOpT_of_ge (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ)
    {i j : Fin (μ.colLen 0)} (hij : j ≤ i) : μ.raisingOpT k d n i j = 0 := by
  rw [raisingOpT_def, ite_eq_right_iff]
  exact fun hlt ↦ absurd hlt (not_lt_of_ge hij)

/-- Combinatorial plethysm highest-weight submodule $\mathrm{HW}_k(\mu, d, n) \le W_k(\mu, d, n)$,
defined as the joint kernel of all raising operators $E_{1, j}$ and $E_{i, j}$. -/
noncomputable def PlethysmHW (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ) :
    Submodule k (μ.PlethysmWeightSpace k d n) :=
  (⨅ j : Fin (μ.colLen 0), LinearMap.ker (μ.raisingOp1 k d n j)) ⊓
    (⨅ i : Fin (μ.colLen 0), ⨅ j : Fin (μ.colLen 0), LinearMap.ker (μ.raisingOpT k d n i j))

/-- Definitional formula for `YoungDiagram.PlethysmHW` as the joint kernel of
`YoungDiagram.raisingOp1` and `YoungDiagram.raisingOpT`. -/
theorem plethysmHW_def (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ) :
    μ.PlethysmHW k d n =
      (⨅ j : Fin (μ.colLen 0), LinearMap.ker (μ.raisingOp1 k d n j)) ⊓
        (⨅ i : Fin (μ.colLen 0), ⨅ j : Fin (μ.colLen 0),
          LinearMap.ker (μ.raisingOpT k d n i j)) := by rfl

/-- Membership characterization for `YoungDiagram.PlethysmHW`: a weight vector is highest-weight if
and only if it is annihilated by all $x_1$- and $T$-raising operators. -/
@[simp, grind =] theorem mem_plethysmHW_iff {k : Type*} [CommRing k] {μ : YoungDiagram} {d n : ℕ}
    {v : μ.PlethysmWeightSpace k d n} :
    v ∈ μ.PlethysmHW k d n ↔
      (∀ j : Fin (μ.colLen 0), μ.raisingOp1 k d n j v = 0) ∧
        (∀ i j : Fin (μ.colLen 0), μ.raisingOpT k d n i j v = 0) := by
  simp [PlethysmHW, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Over any field $K$, the highest-weight subspace $\mathrm{HW}_K(\mu, d, n)$ is
finite-dimensional because `YoungDiagram.PlethysmConfig` is finite. -/
instance instFiniteDimensionalPlethysmHW (K : Type*) [Field K] (μ : YoungDiagram) (d n : ℕ) :
    FiniteDimensional K (μ.PlethysmHW K d n) := inferInstance

/-- On the empty Young diagram $\bot$, the index set `Fin ((⊥ : YoungDiagram).colLen 0)` is empty,
so every weight vector lies in `PlethysmHW`. -/
@[simp, grind =] theorem plethysmHW_bot (k : Type*) [CommRing k] (d n : ℕ) :
    (⊥ : YoungDiagram).PlethysmHW k d n = ⊤ := by
  ext v
  simp only [mem_plethysmHW_iff, Submodule.mem_top, iff_true]
  exact ⟨fun j ↦ Fin.elim0 (Fin.cast (colLen_bot 0) j),
    fun i _ ↦ Fin.elim0 (Fin.cast (colLen_bot 0) i)⟩

/-- Combinatorial plethysm multiplicity
$p(\mu, d, n) = \dim_{\mathbb{Q}} \mathrm{HW}_{\mathbb{Q}}(\mu, d, n)$. -/
noncomputable def plethysmMult (μ : YoungDiagram) (d n : ℕ) : ℕ :=
  Module.finrank ℚ (μ.PlethysmHW ℚ d n)

/-- Definitional formula for `YoungDiagram.plethysmMult` as the $\mathbb{Q}$-dimension of
`YoungDiagram.PlethysmHW`. -/
theorem plethysmMult_def (μ : YoungDiagram) (d n : ℕ) :
    μ.plethysmMult d n = Module.finrank ℚ (μ.PlethysmHW ℚ d n) := by rfl

/-- Non-vacuity computation on $\bot$: for all $d, n \in \mathbb{N}$, $p(\bot, d, n) = 1$. -/
@[simp, grind =] theorem plethysmMult_bot (d n : ℕ) : (⊥ : YoungDiagram).plethysmMult d n = 1 := by
  rw [plethysmMult_def, plethysmHW_bot]
  have hequiv : (⊤ : Submodule ℚ ((⊥ : YoungDiagram).PlethysmWeightSpace ℚ d n)) ≃ₗ[ℚ] ℚ :=
    Submodule.topEquiv.trans (Finsupp.uniqueLinearEquiv ℚ ℚ (botPlethysmConfig d n))
  rw [hequiv.finrank_eq, Module.finrank_self]

/-! ### Zero-Padding Weight Shifts and Manivel's Monotonicity -/

/-- Adjoining $d_2 - d_1$ copies of $0 \in \mathcal{T}(\mu)$ maps any $(d_1, n_1)$-plethysm
configuration to a $(d_2, n_2)$-plethysm configuration whenever $d_1 \le d_2$ and $n_1 \le n_2$. -/
theorem IsPlethysmConfig.shift {μ : YoungDiagram} {d₁ d₂ n₁ n₂ : ℕ}
    (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) {M : Multiset (TMonomial μ)} (hM : μ.IsPlethysmConfig d₁ n₁ M) :
    μ.IsPlethysmConfig d₂ n₂ (M + Multiset.replicate (d₂ - d₁) (0 : TMonomial μ)) := by
  rcases isPlethysmConfig_iff.mp hM with ⟨hcard, hsum, hdeg⟩
  rw [isPlethysmConfig_iff]
  refine ⟨by rw [Multiset.card_add, Multiset.card_replicate, hcard]; omega,
    by rw [Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero, hsum], fun m hm ↦ ?_⟩
  rcases Multiset.mem_add.mp hm with hm' | hm0
  · exact le_trans (hdeg m hm') hn
  · rw [Multiset.eq_of_mem_replicate hm0, map_zero]
    exact Nat.zero_le n₂

/-- Zero-padding injection $\mathcal{C}(\mu, d_1, n_1) \to \mathcal{C}(\mu, d_2, n_2)$ adjoining
$d_2 - d_1$ copies of $0 \in \mathcal{T}(\mu)$ for $d_1 \le d_2$ and $n_1 \le n_2$. -/
def shiftConfig {μ : YoungDiagram} {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂)
    (x : μ.PlethysmConfig d₁ n₁) : μ.PlethysmConfig d₂ n₂ :=
  ⟨x.1 + Multiset.replicate (d₂ - d₁) (0 : TMonomial μ), x.2.shift hd hn⟩

/-- Definitional formula for `YoungDiagram.shiftConfig`. -/
theorem shiftConfig_def {μ : YoungDiagram} {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂)
    (x : μ.PlethysmConfig d₁ n₁) :
    shiftConfig hd hn x =
      ⟨x.1 + Multiset.replicate (d₂ - d₁) (0 : TMonomial μ), x.2.shift hd hn⟩ := by rfl

@[simp, grind =] theorem shiftConfig_val {μ : YoungDiagram} {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂)
    (hn : n₁ ≤ n₂) (x : μ.PlethysmConfig d₁ n₁) :
    (shiftConfig hd hn x).1 = x.1 + Multiset.replicate (d₂ - d₁) (0 : TMonomial μ) := by rfl

/-- Zero-padding on plethysm configurations is injective for $d_1 \le d_2$ and $n_1 \le n_2$. -/
theorem shiftConfig_injective {μ : YoungDiagram} {d₁ d₂ n₁ n₂ : ℕ}
    (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) : Function.Injective (shiftConfig (μ := μ) hd hn) := by
  intro x₁ x₂ h
  have hval := congrArg Subtype.val h
  rw [shiftConfig_val, shiftConfig_val] at hval
  exact Subtype.ext (add_right_cancel hval)

/-- Induced $k$-linear weight-shift map $\sigma : W_k(\mu, d_1, n_1) \to W_k(\mu, d_2, n_2)$
along `YoungDiagram.shiftConfig`. -/
noncomputable def shiftWeightLinearMap (k : Type*) [Semiring k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    μ.PlethysmWeightSpace k d₁ n₁ →ₗ[k] μ.PlethysmWeightSpace k d₂ n₂ :=
  Finsupp.lmapDomain k k (shiftConfig (μ := μ) hd hn)

/-- Definitional formula for `YoungDiagram.shiftWeightLinearMap` via `Finsupp.lmapDomain`. -/
theorem shiftWeightLinearMap_def (k : Type*) [Semiring k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    shiftWeightLinearMap k (μ := μ) hd hn = Finsupp.lmapDomain k k (shiftConfig (μ := μ) hd hn) :=
  by rfl

@[simp, grind =] theorem shiftWeightLinearMap_single (k : Type*) [Semiring k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) (x : μ.PlethysmConfig d₁ n₁) (c : k) :
    shiftWeightLinearMap k hd hn (Finsupp.single x c) = Finsupp.single (shiftConfig hd hn x) c := by
  simp [shiftWeightLinearMap]

/-- The $k$-linear weight-shift map `YoungDiagram.shiftWeightLinearMap` is injective. -/
theorem shiftWeightLinearMap_injective (k : Type*) [Semiring k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    Function.Injective (shiftWeightLinearMap k (μ := μ) hd hn) :=
  Finsupp.mapDomain_injective (shiftConfig_injective hd hn)

/-- Elementwise intertwining of the $x_1$-raising operator $E_{1, j}$ with zero-padding. -/
@[simp, grind =] theorem raisingOp1_shiftWeightLinearMap (k : Type*) [CommRing k]
    {μ : YoungDiagram} {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) (j : Fin (μ.colLen 0))
    (v : μ.PlethysmWeightSpace k d₁ n₁) :
    μ.raisingOp1 k d₂ n₂ j (shiftWeightLinearMap k hd hn v) =
      padZeroFinsupp k μ (d₂ - d₁) (μ.raisingOp1 k d₁ n₁ j v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  | single x c => simp

/-- Operator-level intertwining $E_{1, j} \circ \sigma = \iota_{d_2 - d_1} \circ E_{1, j}$. -/
theorem raisingOp1_comp_shiftWeightLinearMap (k : Type*) [CommRing k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) (j : Fin (μ.colLen 0)) :
    (μ.raisingOp1 k d₂ n₂ j).comp (shiftWeightLinearMap k hd hn) =
      (padZeroFinsupp k μ (d₂ - d₁)).comp (μ.raisingOp1 k d₁ n₁ j) :=
  LinearMap.ext (raisingOp1_shiftWeightLinearMap k hd hn j)

/-- Elementwise intertwining of the $T$-raising operator $E_{i, j}$ with zero-padding. -/
@[simp, grind =] theorem raisingOpT_shiftWeightLinearMap (k : Type*) [CommRing k]
    {μ : YoungDiagram} {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) (i j : Fin (μ.colLen 0))
    (v : μ.PlethysmWeightSpace k d₁ n₁) :
    μ.raisingOpT k d₂ n₂ i j (shiftWeightLinearMap k hd hn v) =
      padZeroFinsupp k μ (d₂ - d₁) (μ.raisingOpT k d₁ n₁ i j v) := by
  by_cases hij : i < j
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
    | single x c =>
      rw [shiftWeightLinearMap_single, raisingOpT_single_of_lt _ _ _ _ hij,
        raisingOpT_single_of_lt _ _ _ _ hij, map_smul, shiftConfig_val,
        multisetDeriv_add_replicate_zero]
  · simp [not_lt.mp hij]

/-- Operator-level intertwining $E_{i, j} \circ \sigma = \iota_{d_2 - d_1} \circ E_{i, j}$. -/
theorem raisingOpT_comp_shiftWeightLinearMap (k : Type*) [CommRing k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) (i j : Fin (μ.colLen 0)) :
    (μ.raisingOpT k d₂ n₂ i j).comp (shiftWeightLinearMap k hd hn) =
      (padZeroFinsupp k μ (d₂ - d₁)).comp (μ.raisingOpT k d₁ n₁ i j) :=
  LinearMap.ext (raisingOpT_shiftWeightLinearMap k hd hn i j)

/-- Exact highest-weight membership preservation under zero-padding:
$\sigma(v) \in \mathrm{HW}_k(\mu, d_2, n_2) \iff v \in \mathrm{HW}_k(\mu, d_1, n_1)$. -/
@[grind =] theorem shiftWeightLinearMap_mem_plethysmHW_iff (k : Type*) [CommRing k]
    {μ : YoungDiagram} {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂)
    (v : μ.PlethysmWeightSpace k d₁ n₁) :
    shiftWeightLinearMap k hd hn v ∈ μ.PlethysmHW k d₂ n₂ ↔ v ∈ μ.PlethysmHW k d₁ n₁ := by
  have hinj := padZeroFinsupp_injective k μ (d₂ - d₁)
  simp only [mem_plethysmHW_iff, raisingOp1_shiftWeightLinearMap,
    raisingOpT_shiftWeightLinearMap, map_eq_zero_iff _ hinj]

/-- Restricted $k$-linear weight-shift injection
$\mathrm{HW}_k(\mu, d_1, n_1) \to \mathrm{HW}_k(\mu, d_2, n_2)$ for $d_1 \le d_2$ and
$n_1 \le n_2$. -/
noncomputable def shiftHWLinearMap (k : Type*) [CommRing k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    μ.PlethysmHW k d₁ n₁ →ₗ[k] μ.PlethysmHW k d₂ n₂ :=
  (shiftWeightLinearMap k (μ := μ) hd hn).restrict
    fun _ hv ↦ (shiftWeightLinearMap_mem_plethysmHW_iff k hd hn _).mpr hv

/-- Definitional formula for `YoungDiagram.shiftHWLinearMap` as the restriction of
`YoungDiagram.shiftWeightLinearMap`. -/
theorem shiftHWLinearMap_def (k : Type*) [CommRing k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    shiftHWLinearMap k (μ := μ) hd hn =
      (shiftWeightLinearMap k (μ := μ) hd hn).restrict
        fun _ hv ↦ (shiftWeightLinearMap_mem_plethysmHW_iff k hd hn _).mpr hv := by rfl

@[simp, grind =] theorem shiftHWLinearMap_apply_coe (k : Type*) [CommRing k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) (v : μ.PlethysmHW k d₁ n₁) :
    (shiftHWLinearMap k hd hn v : μ.PlethysmWeightSpace k d₂ n₂) =
      shiftWeightLinearMap k hd hn v.1 := by rfl

/-- The restricted highest-weight map `YoungDiagram.shiftHWLinearMap` is injective. -/
theorem shiftHWLinearMap_injective (k : Type*) [CommRing k] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    Function.Injective (shiftHWLinearMap k (μ := μ) hd hn) := by
  intro v₁ v₂ h
  have hval := congrArg Subtype.val h
  rw [shiftHWLinearMap_apply_coe, shiftHWLinearMap_apply_coe] at hval
  exact Subtype.ext (shiftWeightLinearMap_injective k hd hn hval)

/-- Single-step outer-degree highest-weight shift
$\mathrm{HW}_k(\mu, d, n) \to \mathrm{HW}_k(\mu, d + 1, n)$ adjoining one copy of $0$. -/
noncomputable def shiftHWDLinearMap (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ) :
    μ.PlethysmHW k d n →ₗ[k] μ.PlethysmHW k (d + 1) n :=
  shiftHWLinearMap k (μ := μ) (Nat.le_succ d) le_rfl

/-- Definitional formula for `YoungDiagram.shiftHWDLinearMap` in terms of
`YoungDiagram.shiftHWLinearMap`. -/
theorem shiftHWDLinearMap_def (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ) :
    μ.shiftHWDLinearMap k d n = shiftHWLinearMap k (μ := μ) (Nat.le_succ d) le_rfl := by rfl

@[simp, grind =] theorem shiftHWDLinearMap_apply_coe (k : Type*) [CommRing k] (μ : YoungDiagram)
    (d n : ℕ) (v : μ.PlethysmHW k d n) :
    (μ.shiftHWDLinearMap k d n v : μ.PlethysmWeightSpace k (d + 1) n) =
      shiftWeightLinearMap k (Nat.le_succ d) le_rfl v.1 := by rfl

/-- The single-step outer-degree shift `YoungDiagram.shiftHWDLinearMap` is injective. -/
theorem shiftHWDLinearMap_injective (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ) :
    Function.Injective (μ.shiftHWDLinearMap k d n) := by
  rw [shiftHWDLinearMap_def]
  exact shiftHWLinearMap_injective k (Nat.le_succ d) le_rfl

/-- Single-step inner-degree highest-weight shift
$\mathrm{HW}_k(\mu, d, n) \to \mathrm{HW}_k(\mu, d, n + 1)$. -/
noncomputable def shiftHWNLinearMap (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ) :
    μ.PlethysmHW k d n →ₗ[k] μ.PlethysmHW k d (n + 1) :=
  shiftHWLinearMap k (μ := μ) le_rfl (Nat.le_succ n)

/-- Definitional formula for `YoungDiagram.shiftHWNLinearMap` in terms of
`YoungDiagram.shiftHWLinearMap`. -/
theorem shiftHWNLinearMap_def (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ) :
    μ.shiftHWNLinearMap k d n = shiftHWLinearMap k (μ := μ) le_rfl (Nat.le_succ n) := by rfl

@[simp, grind =] theorem shiftHWNLinearMap_apply_coe (k : Type*) [CommRing k] (μ : YoungDiagram)
    (d n : ℕ) (v : μ.PlethysmHW k d n) :
    (μ.shiftHWNLinearMap k d n v : μ.PlethysmWeightSpace k d (n + 1)) =
      shiftWeightLinearMap k le_rfl (Nat.le_succ n) v.1 := by rfl

/-- The single-step inner-degree shift `YoungDiagram.shiftHWNLinearMap` is injective. -/
theorem shiftHWNLinearMap_injective (k : Type*) [CommRing k] (μ : YoungDiagram) (d n : ℕ) :
    Function.Injective (μ.shiftHWNLinearMap k d n) := by
  rw [shiftHWNLinearMap_def]
  exact shiftHWLinearMap_injective k le_rfl (Nat.le_succ n)

/-- Manivel's monotonicity over any field $K$: whenever $d_1 \le d_2$ and $n_1 \le n_2$,
$\dim_K \mathrm{HW}_K(\mu, d_1, n_1) \le \dim_K \mathrm{HW}_K(\mu, d_2, n_2)$. -/
theorem finrank_plethysmHW_mono (K : Type*) [Field K] {μ : YoungDiagram}
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    Module.finrank K (μ.PlethysmHW K d₁ n₁) ≤ Module.finrank K (μ.PlethysmHW K d₂ n₂) :=
  LinearMap.finrank_le_finrank_of_injective (shiftHWLinearMap_injective K hd hn)

/-- Manivel's joint monotonicity for the combinatorial plethysm multiplicity: $d_1 \le d_2$ and
$n_1 \le n_2$ imply $p(\mu, d_1, n_1) \le p(\mu, d_2, n_2)$. -/
theorem plethysmMult_mono {μ : YoungDiagram} {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    μ.plethysmMult d₁ n₁ ≤ μ.plethysmMult d₂ n₂ := by
  rw [plethysmMult_def, plethysmMult_def]
  exact finrank_plethysmHW_mono ℚ hd hn

/-- Manivel's monotonicity in the outer degree $d$: $d \mapsto p(\mu, d, n)$ is monotone. -/
theorem plethysmMult_mono_d (μ : YoungDiagram) (n : ℕ) : Monotone (fun d ↦ μ.plethysmMult d n) :=
  fun _ _ hd ↦ plethysmMult_mono hd le_rfl

/-- Manivel's monotonicity in the inner degree $n$: $n \mapsto p(\mu, d, n)$ is monotone. -/
theorem plethysmMult_mono_n (μ : YoungDiagram) (d : ℕ) : Monotone (fun n ↦ μ.plethysmMult d n) :=
  fun _ _ hn ↦ plethysmMult_mono le_rfl hn

/-! ### Stable Range Equivalences and Manivel's Plethysm Stability -/

/-- When $d \ge |\mu|$, stripping $d - |\mu|$ copies of $0$ from any $(d, n)$-plethysm
configuration produces a $(|\mu|, |\mu|)$-plethysm configuration. -/
theorem IsPlethysmConfig.unshift {μ : YoungDiagram} {d n : ℕ} (hd : μ.card ≤ d)
    {M : Multiset (TMonomial μ)} (hM : μ.IsPlethysmConfig d n M) :
    μ.IsPlethysmConfig μ.card μ.card (M - Multiset.replicate (d - μ.card) 0) := by
  rcases isPlethysmConfig_iff.mp hM with ⟨hcard, hsum_M, -⟩
  have hadd : (M - Multiset.replicate (d - μ.card) 0) +
      Multiset.replicate (d - μ.card) (0 : TMonomial μ) = M :=
    tsub_add_cancel_of_le (replicate_zero_le_of_sum_eq_targetWeight hcard hsum_M)
  have hsum : (M - Multiset.replicate (d - μ.card) 0).sum = μ.targetWeight := by
    have hsum_add := congrArg Multiset.sum hadd
    rwa [Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero, hsum_M] at hsum_add
  rw [isPlethysmConfig_iff]
  refine ⟨?_, hsum, fun m hm ↦ tDegree_le_card_of_mem_of_sum_eq hsum hm⟩
  have hcard_add := congrArg Multiset.card hadd
  rw [Multiset.card_add, Multiset.card_replicate, hcard] at hcard_add
  omega

/-- In the stable range $d \ge |\mu|$ and $n \ge |\mu|$, zero-padding by $d - |\mu|$ copies of $0$
is a bijection $\mathcal{C}(\mu, |\mu|, |\mu|) \simeq \mathcal{C}(\mu, d, n)$. -/
def stableConfigEquiv {μ : YoungDiagram} {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n) :
    μ.PlethysmConfig μ.card μ.card ≃ μ.PlethysmConfig d n where
  toFun := shiftConfig hd hn
  invFun x := ⟨x.1 - Multiset.replicate (d - μ.card) 0, x.2.unshift hd⟩
  left_inv x := Subtype.ext (by dsimp only; rw [shiftConfig_val, add_tsub_cancel_right])
  right_inv x := Subtype.ext (by
    rcases isPlethysmConfig_iff.mp x.2 with ⟨hcard, hsum, -⟩
    rw [shiftConfig_val]
    exact tsub_add_cancel_of_le (replicate_zero_le_of_sum_eq_targetWeight hcard hsum))

@[simp, grind =] theorem stableConfigEquiv_apply {μ : YoungDiagram} {d n : ℕ}
    (hd : μ.card ≤ d) (hn : μ.card ≤ n) (x : μ.PlethysmConfig μ.card μ.card) :
    stableConfigEquiv hd hn x = shiftConfig hd hn x := by rfl

@[simp, grind =] theorem stableConfigEquiv_symm_apply_val {μ : YoungDiagram} {d n : ℕ}
    (hd : μ.card ≤ d) (hn : μ.card ≤ n) (x : μ.PlethysmConfig d n) :
    ((stableConfigEquiv hd hn).symm x).1 = x.1 - Multiset.replicate (d - μ.card) 0 := by rfl

/-- In the stable range $d \ge |\mu|$ and $n \ge |\mu|$, `YoungDiagram.shiftWeightLinearMap`
upgrades to a $k$-linear isomorphism $W_k(\mu, |\mu|, |\mu|) \simeq_k W_k(\mu, d, n)$. -/
noncomputable def stableWeightSpaceLinearEquiv (k : Type*) [Semiring k] {μ : YoungDiagram}
    {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n) :
    μ.PlethysmWeightSpace k μ.card μ.card ≃ₗ[k] μ.PlethysmWeightSpace k d n :=
  Finsupp.domLCongr (stableConfigEquiv (μ := μ) hd hn)

@[simp, grind =] theorem stableWeightSpaceLinearEquiv_apply (k : Type*) [Semiring k]
    {μ : YoungDiagram} {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n)
    (v : μ.PlethysmWeightSpace k μ.card μ.card) :
    stableWeightSpaceLinearEquiv k hd hn v = shiftWeightLinearMap k hd hn v := by
  simp only [stableWeightSpaceLinearEquiv, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain, shiftWeightLinearMap_def, Finsupp.lmapDomain_apply]
  rfl

@[simp, grind =] theorem stableWeightSpaceLinearEquiv_symm_apply (k : Type*) [Semiring k]
    {μ : YoungDiagram} {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n)
    (v : μ.PlethysmWeightSpace k d n) :
    (stableWeightSpaceLinearEquiv k hd hn).symm v =
      Finsupp.lmapDomain k k (stableConfigEquiv (μ := μ) hd hn).symm v := by
  simp [stableWeightSpaceLinearEquiv, Finsupp.equivMapDomain_eq_mapDomain]

private theorem stableWeightSpaceLinearEquiv_symm_mem_plethysmHW (k : Type*) [CommRing k]
    {μ : YoungDiagram} {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n) (y : μ.PlethysmHW k d n) :
    (stableWeightSpaceLinearEquiv k hd hn).symm y.1 ∈ μ.PlethysmHW k μ.card μ.card := by
  rw [← shiftWeightLinearMap_mem_plethysmHW_iff k hd hn]
  have hy := (stableWeightSpaceLinearEquiv k hd hn).apply_symm_apply y.1
  rw [stableWeightSpaceLinearEquiv_apply] at hy
  rw [hy]; exact y.2

/-- In the stable range $d \ge |\mu|$ and $n \ge |\mu|$, `YoungDiagram.shiftHWLinearMap` upgrades
to a $k$-linear isomorphism $\mathrm{HW}_k(\mu, |\mu|, |\mu|) \simeq_k \mathrm{HW}_k(\mu, d, n)$. -/
noncomputable def stableHWLinearEquiv (k : Type*) [CommRing k] {μ : YoungDiagram}
    {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n) :
    μ.PlethysmHW k μ.card μ.card ≃ₗ[k] μ.PlethysmHW k d n where
  toFun := shiftHWLinearMap k hd hn
  map_add' := map_add (shiftHWLinearMap k hd hn)
  map_smul' := map_smul (shiftHWLinearMap k hd hn)
  invFun y :=
    ⟨(stableWeightSpaceLinearEquiv k hd hn).symm y.1,
      stableWeightSpaceLinearEquiv_symm_mem_plethysmHW k hd hn y⟩
  left_inv x := Subtype.ext (by
    dsimp only
    rw [shiftHWLinearMap_apply_coe, ← stableWeightSpaceLinearEquiv_apply]
    exact (stableWeightSpaceLinearEquiv k hd hn).symm_apply_apply x.1)
  right_inv y := Subtype.ext (by
    dsimp only
    rw [shiftHWLinearMap_apply_coe, ← stableWeightSpaceLinearEquiv_apply]
    exact (stableWeightSpaceLinearEquiv k hd hn).apply_symm_apply y.1)

@[simp, grind =] theorem stableHWLinearEquiv_apply (k : Type*) [CommRing k] {μ : YoungDiagram}
    {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n) (x : μ.PlethysmHW k μ.card μ.card) :
    stableHWLinearEquiv k hd hn x = shiftHWLinearMap k hd hn x := by rfl

@[simp, grind =] theorem stableHWLinearEquiv_symm_apply_coe (k : Type*) [CommRing k]
    {μ : YoungDiagram} {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n) (y : μ.PlethysmHW k d n) :
    ((stableHWLinearEquiv k hd hn).symm y : μ.PlethysmWeightSpace k μ.card μ.card) =
      (stableWeightSpaceLinearEquiv k hd hn).symm y.1 := by rfl

/-- Manivel's highest-weight dimension stability over any field $K$: for all $d \ge |\mu|$ and
$n \ge |\mu|$, $\dim_K \mathrm{HW}_K(\mu, d, n) = \dim_K \mathrm{HW}_K(\mu, |\mu|, |\mu|)$. -/
theorem finrank_plethysmHW_stable (K : Type*) [Field K] {μ : YoungDiagram}
    {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n) :
    Module.finrank K (μ.PlethysmHW K d n) = Module.finrank K (μ.PlethysmHW K μ.card μ.card) :=
  (stableHWLinearEquiv K hd hn).symm.finrank_eq

/-- Manivel's plethysm stability theorem: for all $d \ge |\mu|$ and $n \ge |\mu|$,
$p(\mu, d, n) = p(\mu, |\mu|, |\mu|)$. -/
theorem plethysmMult_stable {μ : YoungDiagram} {d n : ℕ} (hd : μ.card ≤ d) (hn : μ.card ≤ n) :
    μ.plethysmMult d n = μ.plethysmMult μ.card μ.card := by
  rw [plethysmMult_def, plethysmMult_def]
  exact finrank_plethysmHW_stable ℚ hd hn

end YoungDiagram
