module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Core Bipartite GCD Graph Structures and Overlap Potentials

This module defines the paper-independent combinatorial and analytic objects underlying the
bipartite greatest-common-divisor (GCD) graph iteration of Koukoulopoulos and Maynard:
weighted bipartite GCD graphs `BipartiteGCDGraph` with fixed prime valuation data on a finite
set of primes `primes`, the totient-weighted Duffin–Schaeffer mass `duffinWeight`, the
Pollington–Vaughan overlap cutoff `overlapCutoff`, the prime overlap sum `overlapPrimeSum` and
factor `overlapFactor`, the bipartite densities `leftMass`, `rightMass`, `edgeMass`, `edgeDensity`,
the valuation-difference penalty `valDiffPenalty`, the barrier quality functional `barrierQuality`,
and the prime-valuation subgraph restriction `subGraphAt`.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.BipartiteGCDGraph`:
  weighted bipartite graph on positive integer vertices with fixed `p`-adic valuations on
  a finite set of primes.
- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.duffinWeight`:
  totient-weighted mass $\varphi(q)\,\psi(q)/q$.
- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.overlapCutoff`,
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.overlapPrimeSum`,
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.overlapFactor`:
  the overlap cutoff $D(v, w) = \max(v\,\psi(w), w\,\psi(v)) / \gcd(v, w)$ and the
  Pollington–Vaughan prime sum $\sum_{p \mid vw/\gcd(v,w)^2,\, p > D} 1/p$ with its exponential.
- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.leftMass`,
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.rightMass`,
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.edgeMass`,
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.edgeDensity`,
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.valDiffPenalty`,
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.barrierQuality`:
  vertex/edge masses, bipartite density $\delta(G)$, valuation-difference penalty, and the
  barrier quality functional $q_{\delta_0}(G)$.
- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.subGraphAt`,
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.primePool`,
  `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.mkGCDGraph`:
  subgraph restriction at a prime $p$, ambient prime pool, and initial bipartite GCD graph builder.

## Main results

- Nonnegativity, symmetry, and basic monotonicity/boundedness estimates for `duffinWeight`,
  `overlapCutoff`, `overlapPrimeSum`, `overlapFactor`, `leftMass`, `rightMass`, `edgeMass`,
  `edgeDensity`, `valDiffPenalty`, `barrierQuality`, and `subGraphAt`.

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
- A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin and Schaeffer conjecture*,
  Mathematika 37 (1990), no. 2, 190–200, DOI: `10.1112/S0025579300013012`.
-/

public section

open scoped BigOperators

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

/-- A weighted bipartite GCD graph on finite sets of positive integers `leftVerts` and
`rightVerts`, equipped with a nonnegative vertex weight `weight`, an edge set
`edges ⊆ leftVerts × rightVerts`, and a finite set of primes `primes` on which the `p`-adic
valuations of all left and right vertices are pinned to `leftVal p` and `rightVal p`. -/
@[ext]
structure BipartiteGCDGraph where
  /-- Nonnegative vertex weight function $\mu : \mathbb{N} \to \mathbb{R}_{\ge 0}$. -/
  weight : ℕ → ℝ
  /-- Proof that `weight` is everywhere nonnegative. -/
  weight_nonneg : ∀ q : ℕ, 0 ≤ weight q
  /-- Left vertex set $\mathcal{V} \subseteq \mathbb{N}_{\ge 1}$. -/
  leftVerts : Finset ℕ
  /-- Right vertex set $\mathcal{W} \subseteq \mathbb{N}_{\ge 1}$. -/
  rightVerts : Finset ℕ
  /-- Every left vertex is at least $1$. -/
  left_pos : ∀ v ∈ leftVerts, 1 ≤ v
  /-- Every right vertex is at least $1$. -/
  right_pos : ∀ w ∈ rightVerts, 1 ≤ w
  /-- Edge set $\mathcal{E} \subseteq \mathcal{V} \times \mathcal{W}$. -/
  edges : Finset (ℕ × ℕ)
  /-- Endpoints of every edge lie in `leftVerts` and `rightVerts`. -/
  edges_mem : ∀ e ∈ edges, e.1 ∈ leftVerts ∧ e.2 ∈ rightVerts
  /-- Finite set of primes $\mathcal{P}$ whose valuations are fixed across both parts. -/
  primes : Finset ℕ
  /-- Every element of `primes` is prime. -/
  primes_prime : ∀ p ∈ primes, p.Prime
  /-- Pinned `p`-adic valuation on `leftVerts` for $p \in \mathcal{P}$. -/
  leftVal : ℕ → ℕ
  /-- Pinned `p`-adic valuation on `rightVerts` for $p \in \mathcal{P}$. -/
  rightVal : ℕ → ℕ
  /-- Every left vertex has $v_p(v) = \mathrm{leftVal}(p)$ for $p \in \mathcal{P}$. -/
  left_padicVal : ∀ p ∈ primes, ∀ v ∈ leftVerts, padicValNat p v = leftVal p
  /-- Every right vertex has $v_p(w) = \mathrm{rightVal}(p)$ for $p \in \mathcal{P}$. -/
  right_padicVal : ∀ p ∈ primes, ∀ w ∈ rightVerts, padicValNat p w = rightVal p

/-- Totient-weighted Duffin–Schaeffer mass $\mu_\psi(q) := \varphi(q)\,\psi(q)/q$. -/
@[expose] noncomputable def duffinWeight (ψ : ℕ → ℝ) (q : ℕ) : ℝ :=
  (q.totient : ℝ) * ψ q / (q : ℝ)

lemma duffinWeight_eq (ψ : ℕ → ℝ) (q : ℕ) :
    duffinWeight ψ q = (q.totient : ℝ) * ψ q / (q : ℝ) :=
  rfl

lemma duffinWeight_zero (ψ : ℕ → ℝ) : duffinWeight ψ 0 = 0 := by
  simp [duffinWeight]

@[simp]
lemma duffinWeight_one (ψ : ℕ → ℝ) : duffinWeight ψ 1 = ψ 1 := by
  simp [duffinWeight]

lemma duffinWeight_nonneg {ψ : ℕ → ℝ} {q : ℕ} (hψ : 0 ≤ ψ q) : 0 ≤ duffinWeight ψ q := by
  unfold duffinWeight
  positivity

lemma duffinWeight_le {ψ : ℕ → ℝ} {q : ℕ} (hψ : 0 ≤ ψ q) : duffinWeight ψ q ≤ ψ q := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simpa [duffinWeight_zero] using hψ
  · unfold duffinWeight
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have htot : (q.totient : ℝ) ≤ q := Nat.cast_le.mpr (Nat.totient_le q)
    calc (q.totient : ℝ) * ψ q / (q : ℝ)
        ≤ (q : ℝ) * ψ q / (q : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htot hψ) hq_pos.le
      _ = ψ q := mul_div_cancel_left₀ (ψ q) hq_pos.ne'

/-- The Pollington–Vaughan overlap cutoff
$D_\psi(v, w) := \max(v\,\psi(w), w\,\psi(v)) / \gcd(v, w)$. -/
@[expose] noncomputable def overlapCutoff (ψ : ℕ → ℝ) (v w : ℕ) : ℝ :=
  max ((v : ℝ) * ψ w) ((w : ℝ) * ψ v) / (Nat.gcd v w : ℝ)

lemma overlapCutoff_eq (ψ : ℕ → ℝ) (v w : ℕ) :
    overlapCutoff ψ v w = max ((v : ℝ) * ψ w) ((w : ℝ) * ψ v) / (Nat.gcd v w : ℝ) :=
  rfl

lemma overlapCutoff_comm (ψ : ℕ → ℝ) (v w : ℕ) :
    overlapCutoff ψ v w = overlapCutoff ψ w v := by
  simp only [overlapCutoff, max_comm, Nat.gcd_comm]

lemma overlapCutoff_nonneg {ψ : ℕ → ℝ} {v w : ℕ} (h : 0 ≤ ψ v ∨ 0 ≤ ψ w) :
    0 ≤ overlapCutoff ψ v w := by
  unfold overlapCutoff
  rcases h with hv | hw
  · exact div_nonneg (le_max_of_le_right (mul_nonneg (Nat.cast_nonneg w) hv)) (Nat.cast_nonneg _)
  · exact div_nonneg (le_max_of_le_left (mul_nonneg (Nat.cast_nonneg v) hw)) (Nat.cast_nonneg _)

/-- The prime overlap sum
$L(v, w; D) := \sum_{\substack{p \mid (v/\gcd(v,w))(w/\gcd(v,w)) \\ p > D}} \frac{1}{p}$. -/
@[expose] noncomputable def overlapPrimeSum (v w : ℕ) (D : ℝ) : ℝ :=
  ∑ p ∈ ((v / Nat.gcd v w) * (w / Nat.gcd v w)).primeFactors.filter (fun p : ℕ ↦ D < (p : ℝ)),
    (1 : ℝ) / (p : ℝ)

lemma overlapPrimeSum_eq (v w : ℕ) (D : ℝ) :
    overlapPrimeSum v w D =
      ∑ p ∈ ((v / Nat.gcd v w) * (w / Nat.gcd v w)).primeFactors.filter
          (fun p : ℕ ↦ D < (p : ℝ)),
        (1 : ℝ) / (p : ℝ) :=
  rfl

lemma overlapPrimeSum_comm (v w : ℕ) (D : ℝ) :
    overlapPrimeSum v w D = overlapPrimeSum w v D := by
  simp only [overlapPrimeSum, Nat.gcd_comm, mul_comm]

@[simp]
lemma overlapPrimeSum_self (v : ℕ) (D : ℝ) : overlapPrimeSum v v D = 0 := by
  rcases v.eq_zero_or_pos with rfl | hv
  · simp [overlapPrimeSum]
  · simp [overlapPrimeSum, Nat.gcd_self, Nat.div_self hv]

lemma overlapPrimeSum_nonneg (v w : ℕ) (D : ℝ) : 0 ≤ overlapPrimeSum v w D := by
  unfold overlapPrimeSum
  exact Finset.sum_nonneg fun p _ ↦ by positivity

lemma overlapPrimeSum_anti {v w : ℕ} {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    overlapPrimeSum v w D₂ ≤ overlapPrimeSum v w D₁ := by
  unfold overlapPrimeSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ by positivity)
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, lt_of_le_of_lt hD hp.2⟩

/-- The exponential overlap factor $\exp(L(v, w; D))$. -/
@[expose] noncomputable def overlapFactor (v w : ℕ) (D : ℝ) : ℝ :=
  Real.exp (overlapPrimeSum v w D)

lemma overlapFactor_eq (v w : ℕ) (D : ℝ) :
    overlapFactor v w D = Real.exp (overlapPrimeSum v w D) :=
  rfl

lemma overlapFactor_comm (v w : ℕ) (D : ℝ) : overlapFactor v w D = overlapFactor w v D := by
  simp [overlapFactor, overlapPrimeSum_comm]

@[simp]
lemma overlapFactor_self (v : ℕ) (D : ℝ) : overlapFactor v v D = 1 := by
  simp [overlapFactor]

lemma one_le_overlapFactor (v w : ℕ) (D : ℝ) : 1 ≤ overlapFactor v w D := by
  simpa [overlapFactor] using Real.one_le_exp (overlapPrimeSum_nonneg v w D)

lemma overlapFactor_pos (v w : ℕ) (D : ℝ) : 0 < overlapFactor v w D :=
  Real.exp_pos _

lemma overlapFactor_anti {v w : ℕ} {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    overlapFactor v w D₂ ≤ overlapFactor v w D₁ :=
  Real.exp_le_exp.mpr (overlapPrimeSum_anti hD)

namespace BipartiteGCDGraph

/-- Total vertex weight $\mu(\mathcal{V})$ of the left part. -/
@[expose] def leftMass (G : BipartiteGCDGraph) : ℝ :=
  ∑ v ∈ G.leftVerts, G.weight v

lemma leftMass_eq (G : BipartiteGCDGraph) :
    G.leftMass = ∑ v ∈ G.leftVerts, G.weight v :=
  rfl

/-- Total vertex weight $\mu(\mathcal{W})$ of the right part. -/
@[expose] def rightMass (G : BipartiteGCDGraph) : ℝ :=
  ∑ w ∈ G.rightVerts, G.weight w

lemma rightMass_eq (G : BipartiteGCDGraph) :
    G.rightMass = ∑ w ∈ G.rightVerts, G.weight w :=
  rfl

/-- Total edge weight $\mu(\mathcal{E}) = \sum_{(v, w) \in \mathcal{E}} \mu(v)\,\mu(w)$. -/
@[expose] def edgeMass (G : BipartiteGCDGraph) : ℝ :=
  ∑ e ∈ G.edges, G.weight e.1 * G.weight e.2

lemma edgeMass_eq (G : BipartiteGCDGraph) :
    G.edgeMass = ∑ e ∈ G.edges, G.weight e.1 * G.weight e.2 :=
  rfl

/-- Bipartite edge density
$\delta(G) := \mu(\mathcal{E}) / (\mu(\mathcal{V})\,\mu(\mathcal{W}))$. -/
@[expose] noncomputable def edgeDensity (G : BipartiteGCDGraph) : ℝ :=
  G.edgeMass / (G.leftMass * G.rightMass)

lemma edgeDensity_eq (G : BipartiteGCDGraph) :
    G.edgeDensity = G.edgeMass / (G.leftMass * G.rightMass) :=
  rfl

/-- Valuation-difference penalty factor
$\prod_{p \in \mathcal{P}} p^{\frac{3}{4}|f_L(p) - f_R(p)|}$. -/
@[expose] noncomputable def valDiffPenalty (G : BipartiteGCDGraph) : ℝ :=
  ∏ p ∈ G.primes, (p : ℝ) ^ ((3 / 4 : ℝ) * |((G.leftVal p : ℝ) - (G.rightVal p : ℝ))|)

/-- Barrier quality functional
$q_{\delta_0}(G) := \max(0, \delta(G) - \delta_0 / 2)^4 \cdot \mu(\mathcal{V})\,\mu(\mathcal{W})
\cdot \prod_{p \in \mathcal{P}} p^{\frac{3}{4}|f_L(p) - f_R(p)|}$. -/
@[expose] noncomputable def barrierQuality (G : BipartiteGCDGraph) (δ₀ : ℝ) : ℝ :=
  max 0 (G.edgeDensity - δ₀ / 2) ^ 4 * G.leftMass * G.rightMass * G.valDiffPenalty

lemma barrierQuality_eq (G : BipartiteGCDGraph) (δ₀ : ℝ) :
    G.barrierQuality δ₀ =
      max 0 (G.edgeDensity - δ₀ / 2) ^ 4 * G.leftMass * G.rightMass * G.valDiffPenalty :=
  rfl

lemma leftMass_nonneg (G : BipartiteGCDGraph) : 0 ≤ G.leftMass :=
  Finset.sum_nonneg fun v _ ↦ G.weight_nonneg v

lemma rightMass_nonneg (G : BipartiteGCDGraph) : 0 ≤ G.rightMass :=
  Finset.sum_nonneg fun w _ ↦ G.weight_nonneg w

lemma edgeMass_nonneg (G : BipartiteGCDGraph) : 0 ≤ G.edgeMass :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (G.weight_nonneg e.1) (G.weight_nonneg e.2)

lemma edgeMass_le_leftMass_mul_rightMass (G : BipartiteGCDGraph) :
    G.edgeMass ≤ G.leftMass * G.rightMass := by
  unfold edgeMass leftMass rightMass
  rw [Finset.sum_mul_sum]
  calc ∑ e ∈ G.edges, G.weight e.1 * G.weight e.2
      ≤ ∑ e ∈ G.leftVerts ×ˢ G.rightVerts, G.weight e.1 * G.weight e.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro e he
          exact Finset.mem_product.mpr (G.edges_mem e he)
        · intro e _ _
          exact mul_nonneg (G.weight_nonneg e.1) (G.weight_nonneg e.2)
    _ = ∑ v ∈ G.leftVerts, ∑ w ∈ G.rightVerts, G.weight v * G.weight w := by
        rw [Finset.sum_product]

lemma edgeDensity_nonneg (G : BipartiteGCDGraph) : 0 ≤ G.edgeDensity :=
  div_nonneg G.edgeMass_nonneg (mul_nonneg G.leftMass_nonneg G.rightMass_nonneg)

lemma edgeDensity_le_one (G : BipartiteGCDGraph) : G.edgeDensity ≤ 1 := by
  unfold edgeDensity
  rcases eq_or_lt_of_le (mul_nonneg G.leftMass_nonneg G.rightMass_nonneg) with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr G.edgeMass_le_leftMass_mul_rightMass

lemma one_le_valDiffPenalty (G : BipartiteGCDGraph) : 1 ≤ G.valDiffPenalty := by
  unfold valDiffPenalty
  refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun p hp ↦ ?_
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (G.primes_prime p hp).one_lt.le
  exact Real.one_le_rpow hp1 (by positivity)

lemma valDiffPenalty_pos (G : BipartiteGCDGraph) : 0 < G.valDiffPenalty :=
  lt_of_lt_of_le zero_lt_one G.one_le_valDiffPenalty

lemma barrierQuality_nonneg (G : BipartiteGCDGraph) (δ₀ : ℝ) : 0 ≤ G.barrierQuality δ₀ := by
  unfold barrierQuality
  refine mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_max_left _ _) 4) G.leftMass_nonneg)
    G.rightMass_nonneg) G.valDiffPenalty_pos.le

lemma barrierQuality_pos_iff (G : BipartiteGCDGraph) (δ₀ : ℝ) :
    0 < G.barrierQuality δ₀ ↔ δ₀ / 2 < G.edgeDensity ∧ 0 < G.leftMass ∧ 0 < G.rightMass := by
  unfold barrierQuality
  constructor
  · intro hpos
    have h1 : 0 < max 0 (G.edgeDensity - δ₀ / 2) ^ 4 := by
      by_contra hle
      have h0 : max 0 (G.edgeDensity - δ₀ / 2) ^ 4 = 0 :=
        le_antisymm (not_lt.mp hle) (pow_nonneg (le_max_left _ _) 4)
      simp [h0] at hpos
    have h2 : 0 < G.leftMass := by
      by_contra hle
      have h0 : G.leftMass = 0 := le_antisymm (not_lt.mp hle) G.leftMass_nonneg
      simp [h0] at hpos
    have h3 : 0 < G.rightMass := by
      by_contra hle
      have h0 : G.rightMass = 0 := le_antisymm (not_lt.mp hle) G.rightMass_nonneg
      simp [h0] at hpos
    have hmax : 0 < max 0 (G.edgeDensity - δ₀ / 2) := by
      by_contra hle
      have h0 : max 0 (G.edgeDensity - δ₀ / 2) = 0 := le_antisymm (not_lt.mp hle) (le_max_left _ _)
      simp [h0] at h1
    exact ⟨by rcases lt_max_iff.mp hmax with h | h <;> linarith, h2, h3⟩
  · rintro ⟨hd, hl, hr⟩
    refine mul_pos (mul_pos (mul_pos ?_ hl) hr) G.valDiffPenalty_pos
    exact pow_pos (lt_max_of_lt_right (sub_pos.mpr hd)) 4

/-- Ambient prime pool of a bipartite GCD graph: the union of `G.primes` and all prime factors of
vertices in `G.leftVerts` and `G.rightVerts`. -/
@[expose] def primePool (G : BipartiteGCDGraph) : Finset ℕ :=
  G.primes ∪ G.leftVerts.biUnion Nat.primeFactors ∪ G.rightVerts.biUnion Nat.primeFactors

lemma primePool_eq (G : BipartiteGCDGraph) :
    G.primePool =
      G.primes ∪ G.leftVerts.biUnion Nat.primeFactors ∪ G.rightVerts.biUnion Nat.primeFactors :=
  rfl

lemma prime_of_mem_primePool {G : BipartiteGCDGraph} {p : ℕ} (hp : p ∈ G.primePool) : p.Prime := by
  simp only [primePool, Finset.mem_union, Finset.mem_biUnion, Nat.mem_primeFactors] at hp
  rcases hp with (hp | ⟨v, _, hp, _⟩) | ⟨w, _, hp, _⟩
  · exact G.primes_prime p hp
  · exact hp
  · exact hp

lemma primes_subset_primePool (G : BipartiteGCDGraph) : G.primes ⊆ G.primePool := by
  intro p hp
  simp only [primePool, Finset.mem_union]
  exact Or.inl (Or.inl hp)

/-- Subgraph restriction of `G` obtained by fixing `padicValNat p v = k` on the left and
`padicValNat p w = l` on the right, and adjoining `p` to `primes` (when `p.Prime` and
`p ∉ G.primes`). -/
@[expose] def subGraphAt (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) : BipartiteGCDGraph where
  weight := G.weight
  weight_nonneg := G.weight_nonneg
  leftVerts := G.leftVerts.filter (fun v ↦ padicValNat p v = k)
  rightVerts := G.rightVerts.filter (fun w ↦ padicValNat p w = l)
  left_pos := fun v hv ↦ G.left_pos v (Finset.mem_filter.mp hv).1
  right_pos := fun w hw ↦ G.right_pos w (Finset.mem_filter.mp hw).1
  edges := G.edges.filter (fun e ↦ padicValNat p e.1 = k ∧ padicValNat p e.2 = l)
  edges_mem := fun e he ↦ by
    obtain ⟨heG, hk, hl⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, he2⟩ := G.edges_mem e heG
    exact ⟨Finset.mem_filter.mpr ⟨he1, hk⟩, Finset.mem_filter.mpr ⟨he2, hl⟩⟩
  primes := insert p G.primes
  primes_prime := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hqG
    · exact hp
    · exact G.primes_prime q hqG
  leftVal := Function.update G.leftVal p k
  rightVal := Function.update G.rightVal p l
  left_padicVal := fun q hq v hv ↦ by
    obtain ⟨hvG, hvk⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_insert.mp hq with rfl | hqG
    · simpa [Function.update] using hvk
    · have hne : q ≠ p := fun h ↦ hp_not (h ▸ hqG)
      rw [Function.update_of_ne hne]
      exact G.left_padicVal q hqG v hvG
  right_padicVal := fun q hq w hw ↦ by
    obtain ⟨hwG, hwl⟩ := Finset.mem_filter.mp hw
    rcases Finset.mem_insert.mp hq with rfl | hqG
    · simpa [Function.update] using hwl
    · have hne : q ≠ p := fun h ↦ hp_not (h ▸ hqG)
      rw [Function.update_of_ne hne]
      exact G.right_padicVal q hqG w hwG

lemma valDiffPenalty_subGraphAt (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) :
    (G.subGraphAt p k l hp hp_not).valDiffPenalty =
      (p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) * G.valDiffPenalty := by
  unfold valDiffPenalty subGraphAt
  dsimp only
  rw [Finset.prod_insert hp_not, Function.update_self, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hne : q ≠ p := fun h ↦ hp_not (h ▸ hq)
  simp [Function.update_of_ne hne]

@[simp]
lemma subGraphAt_weight (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) :
    (G.subGraphAt p k l hp hp_not).weight = G.weight :=
  rfl

@[simp]
lemma subGraphAt_leftVerts (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) :
    (G.subGraphAt p k l hp hp_not).leftVerts =
      G.leftVerts.filter (fun v ↦ padicValNat p v = k) :=
  rfl

@[simp]
lemma subGraphAt_rightVerts (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) :
    (G.subGraphAt p k l hp hp_not).rightVerts =
      G.rightVerts.filter (fun w ↦ padicValNat p w = l) :=
  rfl

@[simp]
lemma subGraphAt_edges (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) :
    (G.subGraphAt p k l hp hp_not).edges =
      G.edges.filter (fun e ↦ padicValNat p e.1 = k ∧ padicValNat p e.2 = l) :=
  rfl

@[simp]
lemma subGraphAt_primes (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) :
    (G.subGraphAt p k l hp hp_not).primes = insert p G.primes :=
  rfl

@[simp]
lemma subGraphAt_leftVal (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) :
    (G.subGraphAt p k l hp hp_not).leftVal = Function.update G.leftVal p k :=
  rfl

@[simp]
lemma subGraphAt_rightVal (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) :
    (G.subGraphAt p k l hp hp_not).rightVal = Function.update G.rightVal p l :=
  rfl

lemma valDiffPenalty_eq (G : BipartiteGCDGraph) :
    G.valDiffPenalty =
      ∏ p ∈ G.primes, (p : ℝ) ^ ((3 / 4 : ℝ) * |((G.leftVal p : ℝ) - (G.rightVal p : ℝ))|) :=
  rfl

lemma edgeDensity_mul_mass (G : BipartiteGCDGraph) (hL : 0 < G.leftMass) (hR : 0 < G.rightMass) :
    G.edgeDensity * (G.leftMass * G.rightMass) = G.edgeMass := by
  rw [edgeDensity_eq]
  exact div_mul_cancel₀ _ (mul_pos hL hR).ne'

end BipartiteGCDGraph

/-- Construct the initial bipartite GCD graph on vertex sets `V`, `W` and edge set `E` with
`primes = ∅`. -/
@[expose] def mkGCDGraph (μ : ℕ → ℝ) (hμ : ∀ q, 0 ≤ μ q) (V W : Finset ℕ)
    (hV : ∀ v ∈ V, 1 ≤ v) (hW : ∀ w ∈ W, 1 ≤ w) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ W) : BipartiteGCDGraph where
  weight := μ
  weight_nonneg := hμ
  leftVerts := V
  rightVerts := W
  left_pos := hV
  right_pos := hW
  edges := E
  edges_mem := hE
  primes := ∅
  primes_prime := fun _ h ↦ (Finset.notMem_empty _ h).elim
  leftVal := fun _ ↦ 0
  rightVal := fun _ ↦ 0
  left_padicVal := fun _ h ↦ (Finset.notMem_empty _ h).elim
  right_padicVal := fun _ h ↦ (Finset.notMem_empty _ h).elim

@[simp]
lemma mkGCDGraph_weight (μ : ℕ → ℝ) (hμ : ∀ q, 0 ≤ μ q) (V W : Finset ℕ)
    (hV : ∀ v ∈ V, 1 ≤ v) (hW : ∀ w ∈ W, 1 ≤ w) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ W) :
    (mkGCDGraph μ hμ V W hV hW E hE).weight = μ :=
  rfl

@[simp]
lemma mkGCDGraph_leftVerts (μ : ℕ → ℝ) (hμ : ∀ q, 0 ≤ μ q) (V W : Finset ℕ)
    (hV : ∀ v ∈ V, 1 ≤ v) (hW : ∀ w ∈ W, 1 ≤ w) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ W) :
    (mkGCDGraph μ hμ V W hV hW E hE).leftVerts = V :=
  rfl

@[simp]
lemma mkGCDGraph_rightVerts (μ : ℕ → ℝ) (hμ : ∀ q, 0 ≤ μ q) (V W : Finset ℕ)
    (hV : ∀ v ∈ V, 1 ≤ v) (hW : ∀ w ∈ W, 1 ≤ w) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ W) :
    (mkGCDGraph μ hμ V W hV hW E hE).rightVerts = W :=
  rfl

@[simp]
lemma mkGCDGraph_edges (μ : ℕ → ℝ) (hμ : ∀ q, 0 ≤ μ q) (V W : Finset ℕ)
    (hV : ∀ v ∈ V, 1 ≤ v) (hW : ∀ w ∈ W, 1 ≤ w) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ W) :
    (mkGCDGraph μ hμ V W hV hW E hE).edges = E :=
  rfl

@[simp]
lemma mkGCDGraph_primes (μ : ℕ → ℝ) (hμ : ∀ q, 0 ≤ μ q) (V W : Finset ℕ)
    (hV : ∀ v ∈ V, 1 ≤ v) (hW : ∀ w ∈ W, 1 ≤ w) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ W) :
    (mkGCDGraph μ hμ V W hV hW E hE).primes = ∅ :=
  rfl

@[simp]
lemma valDiffPenalty_mkGCDGraph (μ : ℕ → ℝ) (hμ : ∀ q, 0 ≤ μ q) (V W : Finset ℕ)
    (hV : ∀ v ∈ V, 1 ≤ v) (hW : ∀ w ∈ W, 1 ≤ w) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ W) :
    (mkGCDGraph μ hμ V W hV hW E hE).valDiffPenalty = 1 := by
  simp [BipartiteGCDGraph.valDiffPenalty, mkGCDGraph]

/-- Structural subgraph relation: `H` is a vertex/edge/prime extension of `G`. -/
@[expose] def isSubgraph (H G : BipartiteGCDGraph) : Prop :=
  H.weight = G.weight ∧ H.leftVerts ⊆ G.leftVerts ∧ H.rightVerts ⊆ G.rightVerts ∧
    H.edges ⊆ G.edges ∧ G.primes ⊆ H.primes ∧
    ∀ p ∈ G.primes, H.leftVal p = G.leftVal p ∧ H.rightVal p = G.rightVal p

lemma isSubgraph_refl (G : BipartiteGCDGraph) : isSubgraph G G :=
  ⟨rfl, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
    fun _ _ ↦ ⟨rfl, rfl⟩⟩

lemma isSubgraph_trans {G₁ G₂ G₃ : BipartiteGCDGraph}
    (h₁₂ : isSubgraph G₁ G₂) (h₂₃ : isSubgraph G₂ G₃) : isSubgraph G₁ G₃ := by
  rcases h₁₂ with ⟨hw1, hl1, hr1, he1, hp1, hv1⟩
  rcases h₂₃ with ⟨hw2, hl2, hr2, he2, hp2, hv2⟩
  refine ⟨hw1.trans hw2, hl1.trans hl2, hr1.trans hr2, he1.trans he2, hp2.trans hp1, ?_⟩
  intro p hp
  exact ⟨(hv1 p (hp2 hp)).1.trans (hv2 p hp).1, (hv1 p (hp2 hp)).2.trans (hv2 p hp).2⟩

lemma subGraphAt_isSubgraph (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) : isSubgraph (G.subGraphAt p k l hp hp_not) G := by
  refine ⟨rfl, Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.subset_insert _ _, fun q hq ↦ ?_⟩
  have hne : q ≠ p := fun h ↦ hp_not (h ▸ hq)
  simp [BipartiteGCDGraph.subGraphAt, Function.update_of_ne hne]

lemma subGraphAt_primePool_subset (G : BipartiteGCDGraph) (p k l : ℕ) (hp : p.Prime)
    (hp_not : p ∉ G.primes) (hp_pool : p ∈ G.primePool) :
    (G.subGraphAt p k l hp hp_not).primePool ⊆ G.primePool := by
  intro q hq
  simp only [BipartiteGCDGraph.primePool, BipartiteGCDGraph.subGraphAt, Finset.mem_union,
    Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter] at hq
  rcases hq with ((rfl | hq) | ⟨v, ⟨hv, _⟩, hqv⟩) | ⟨w, ⟨hw, _⟩, hqw⟩
  · exact hp_pool
  · exact G.primes_subset_primePool hq
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, hqv⟩))
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hqw⟩)

/-- Non-degenerate witness verifying positive `barrierQuality` on a $2$-vertex bipartite
GCD graph. -/
example : ∃ G : BipartiteGCDGraph, 0 < G.barrierQuality (1 / 2) ∧ G.valDiffPenalty = 1 := by
  let G := mkGCDGraph (fun q ↦ if q = 2 ∨ q = 3 then 1 else 0) (fun _ ↦ by positivity)
    {2, 3} {2, 3}
    (fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> norm_num)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> norm_num)
    {(2, 2), (2, 3), (3, 2), (3, 3)}
    (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp)
  refine ⟨G, ?_, by simp [G]⟩
  rw [BipartiteGCDGraph.barrierQuality_pos_iff]
  have hl : G.leftMass = 2 := by
    simp only [G, BipartiteGCDGraph.leftMass, mkGCDGraph]
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hr : G.rightMass = 2 := by
    simp only [G, BipartiteGCDGraph.rightMass, mkGCDGraph]
    rw [Finset.sum_pair (by decide)]
    norm_num
  have he : G.edgeMass = 4 := by
    simp only [G, BipartiteGCDGraph.edgeMass, mkGCDGraph]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hd : G.edgeDensity = 1 := by
    simp [BipartiteGCDGraph.edgeDensity, hl, hr, he]
    norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
