module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import Mathlib.RingTheory.Int.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Rankin–Selberg Schur Combinatorics over Dedekind Domains

Unramified Rankin–Selberg Dirichlet and inverse-Euler ("Möbius") coefficients of finite complex
Satake families over a Dedekind domain `R`, their global Schur expansions over prime-indexed Young
diagram tuples, self-dual positivity, dual-partition $L^2$ invariance, and the AM–GM bound:

* **Prime-ideal multiplicity and support (`primeIdealOrd`, `primeIdealSupport`)**: multiplicity
  $\mathrm{ord}_{\mathfrak{p}}(I)$ and finite support on `IsDedekindDomain.HeightOneSpectrum R`,
  multiplicativity, prime-power evaluation, coprime disjointness, and unique factorization.
* **Schur evaluations (`schurEval`, `youngDiagramsOfCard`)**: complex evaluation $s_\mu(\alpha)$,
  sign scaling, conjugation, and local Cauchy and dual Cauchy identities over `youngDiagramsOfCard`.
* **Prime-indexed partition tuples (`idealPartitionTuples`)**: the finite set $\underline{\mu}[I]$
  with $|\mu(\mathfrak{p})| = \mathrm{ord}_{\mathfrak{p}}(I)$ ($\emptyset$ at $\bot$), closed under
  transposition and pairwise disjoint across distinct ideals.
* **Global Schur products and Rankin–Selberg coefficients (`satakeSchurProd`,
  `unramifiedRankinCoeff`, `unramifiedRankinMoebius`)**: Schur and dual-Schur expansions, coprime
  multiplicativity, self-conjugate positivity, dual-partition norm invariance, and the AM–GM bound
  $\|\mu_{A \times B}(I)\| \le \frac{1}{2}(\mathrm{Re}\,\lambda_{A \times \overline{A}}(I) +
  \mathrm{Re}\,\lambda_{B \times \overline{B}}(I))$.
* **Schur-factored bilinear transfer (`sum_norm_sq_satakeSchurProd_le_of_forall_tuple`,
  `sum_norm_sq_unramifiedRankinCoeff_le_of_satakeSchurProd`,
  `sum_norm_sq_unramifiedRankinMoebius_le_of_satakeSchurProd`,
  `sum_norm_sq_unramifiedRankin_le_of_satakeSchurProd`)**: disjointness of $\underline{\mu}[I]$
  across distinct ideals collapses tuple-indexed bilinear $\ell^2$ bounds to both
  $\lambda_{A_i \times B}$ and $\mu_{A_i \times B}$ with self-dual weight
  $\mathrm{Re}\,\lambda_{B \times \overline{B}}(I)$, accompanied by concrete witnesses over
  $\mathbb{Z}$.

## Main declarations

- `AutomorphicForm.primeIdealOrd`, `AutomorphicForm.primeIdealSupport`,
  `AutomorphicForm.primeIdealOrd_mul`, `AutomorphicForm.primeIdealOrd_prime_pow`,
  `AutomorphicForm.mem_primeIdealSupport_iff`, `AutomorphicForm.primeIdealSupport_mul`,
  `AutomorphicForm.disjoint_primeIdealSupport_of_isCoprime`,
  `AutomorphicForm.prod_primeIdealSupport_pow_primeIdealOrd`
- `AutomorphicForm.schurEval`, `AutomorphicForm.schurEval_neg`, `AutomorphicForm.schurEval_star`,
  `AutomorphicForm.youngDiagramsOfCard`, `AutomorphicForm.mem_youngDiagramsOfCard_iff`,
  `AutomorphicForm.transpose_mem_youngDiagramsOfCard`, `AutomorphicForm.sum_schurEval_mul_eq_hsymm`,
  `AutomorphicForm.sum_schurEval_mul_transpose_neg_eq_esymm`
- `AutomorphicForm.idealPartitionTuples`, `AutomorphicForm.mem_idealPartitionTuples_iff`,
  `AutomorphicForm.idealPartitionTuples_top`, `AutomorphicForm.transpose_mem_idealPartitionTuples`,
  `AutomorphicForm.disjoint_idealPartitionTuples_of_ne`
- `AutomorphicForm.satakeSchurProd`, `AutomorphicForm.unramifiedRankinCoeff`,
  `AutomorphicForm.unramifiedRankinMoebius`, `AutomorphicForm.satakeSchurProd_star`,
  `AutomorphicForm.unramifiedRankinCoeff_eq_sum_schur`,
  `AutomorphicForm.unramifiedRankinMoebius_eq_sum_schur_transpose`,
  `AutomorphicForm.unramifiedRankinCoeff_self_star_eq_sum_norm_sq`,
  `AutomorphicForm.unramifiedRankinCoeff_self_star_nonneg`,
  `AutomorphicForm.sum_satakeSchurProd_transpose_neg_norm_sq_eq`,
  `AutomorphicForm.norm_unramifiedRankinMoebius_le_half_add`,
  `AutomorphicForm.unramifiedRankinCoeff_mul_of_isCoprime`,
  `AutomorphicForm.unramifiedRankinMoebius_mul_of_isCoprime`
- `AutomorphicForm.sum_norm_sq_satakeSchurProd_le_of_forall_tuple`,
  `AutomorphicForm.sum_norm_sq_unramifiedRankinCoeff_le_of_satakeSchurProd`,
  `AutomorphicForm.sum_norm_sq_unramifiedRankinMoebius_le_of_satakeSchurProd`,
  `AutomorphicForm.sum_norm_sq_unramifiedRankin_le_of_satakeSchurProd`
- `AutomorphicForm.unramifiedRankinCoeff_int_span_four`,
  `AutomorphicForm.unramifiedRankinMoebius_int_span_four`,
  `AutomorphicForm.exists_nontrivial_rankinSelbergSchur_int`
-/

public section

namespace AutomorphicForm

open Finset IsDedekindDomain MvPolynomial

/-! ### 1. Prime-Ideal Multiplicity and Finite Support over Dedekind Domains -/

section PrimeIdealFactorization

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Multiplicity $\mathrm{ord}_{\mathfrak{p}}(I)$ of a height-one prime ideal `p` in an ideal `I`
of a Dedekind domain `R`, equal to `0` when `I = ⊥` or `I = ⊤`. -/
noncomputable def primeIdealOrd (I : Ideal R) (p : HeightOneSpectrum R) : ℕ :=
  Multiset.count p.asIdeal (UniqueFactorizationMonoid.normalizedFactors I)

theorem primeIdealOrd_def (I : Ideal R) (p : HeightOneSpectrum R) :
    primeIdealOrd I p =
      Multiset.count p.asIdeal (UniqueFactorizationMonoid.normalizedFactors I) := by rfl

@[simp, grind =]
theorem primeIdealOrd_bot (p : HeightOneSpectrum R) : primeIdealOrd (⊥ : Ideal R) p = 0 := by
  rw [primeIdealOrd, ← Submodule.zero_eq_bot, UniqueFactorizationMonoid.normalizedFactors_zero,
    Multiset.count_zero]

@[simp, grind =]
theorem primeIdealOrd_top (p : HeightOneSpectrum R) : primeIdealOrd (⊤ : Ideal R) p = 0 := by
  rw [primeIdealOrd, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one,
    Multiset.count_zero]

/-- Multiplicativity of `AutomorphicForm.primeIdealOrd` on nonzero ideals. -/
theorem primeIdealOrd_mul {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (p : HeightOneSpectrum R) :
    primeIdealOrd (I * J) p = primeIdealOrd I p + primeIdealOrd J p := by
  rw [primeIdealOrd, UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.count_add,
    ← primeIdealOrd, ← primeIdealOrd]

@[simp, grind =]
theorem primeIdealOrd_prime [DecidableEq (HeightOneSpectrum R)] (p q : HeightOneSpectrum R) :
    primeIdealOrd p.asIdeal q = if q = p then 1 else 0 := by
  rw [primeIdealOrd, UniqueFactorizationMonoid.normalizedFactors_irreducible p.irreducible,
    _root_.normalize_eq, Multiset.count_singleton]
  exact if_congr HeightOneSpectrum.ext_iff.symm rfl rfl

/-- Prime-power multiplicity: $\mathrm{ord}_{\mathfrak{q}}(\mathfrak{p}^k) = k$ if
$\mathfrak{q} = \mathfrak{p}$ and $0$ otherwise. -/
@[simp, grind =]
theorem primeIdealOrd_prime_pow [DecidableEq (HeightOneSpectrum R)] (p q : HeightOneSpectrum R)
    (k : ℕ) : primeIdealOrd (p.asIdeal ^ k) q = if q = p then k else 0 := by
  rw [primeIdealOrd, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
    ← primeIdealOrd, primeIdealOrd_prime]
  by_cases h : q = p <;> simp only [h, ↓reduceIte, mul_one, mul_zero]

/-- Finite support of height-one prime ideals dividing a Dedekind-domain ideal `I` with positive
multiplicity (`∅` when `I = ⊥` or `I = ⊤`). -/
noncomputable def primeIdealSupport (I : Ideal R) : Finset (HeightOneSpectrum R) :=
  @Multiset.toFinset _ (Classical.decEq _)
    ((UniqueFactorizationMonoid.normalizedFactors I).attach.map fun P ↦
      HeightOneSpectrum.ofPrime (UniqueFactorizationMonoid.prime_of_normalized_factor P.1 P.2))

theorem primeIdealSupport_def (I : Ideal R) :
    primeIdealSupport I =
      @Multiset.toFinset _ (Classical.decEq _)
        ((UniqueFactorizationMonoid.normalizedFactors I).attach.map fun P ↦
          HeightOneSpectrum.ofPrime
            (UniqueFactorizationMonoid.prime_of_normalized_factor P.1 P.2)) := by rfl

@[simp, grind =]
theorem mem_primeIdealSupport_iff (I : Ideal R) (p : HeightOneSpectrum R) :
    p ∈ primeIdealSupport I ↔ primeIdealOrd I p ≠ 0 := by
  rw [primeIdealSupport, @Multiset.mem_toFinset _ (Classical.decEq _), Multiset.mem_map,
    primeIdealOrd, Multiset.count_ne_zero]
  refine ⟨?_, fun hp ↦ ⟨⟨p.asIdeal, hp⟩, Multiset.mem_attach _ _,
    HeightOneSpectrum.ofPrime_prime p⟩⟩
  rintro ⟨⟨P, hP⟩, _, rfl⟩
  simpa [HeightOneSpectrum.ofPrime_asIdeal] using hP

/-- For a nonzero ideal `I`, `p ∈ primeIdealSupport I` if and only if `I ≤ p.asIdeal`. -/
theorem mem_primeIdealSupport_iff_le {I : Ideal R} (hI : I ≠ ⊥) (p : HeightOneSpectrum R) :
    p ∈ primeIdealSupport I ↔ I ≤ p.asIdeal := by
  rw [mem_primeIdealSupport_iff, primeIdealOrd, Multiset.count_ne_zero,
    Ideal.mem_normalizedFactors_iff hI]
  exact ⟨And.right, fun h ↦ ⟨p.isPrime, h⟩⟩

@[simp, grind =]
theorem primeIdealSupport_bot : primeIdealSupport (⊥ : Ideal R) = ∅ := by ext p; simp

@[simp, grind =]
theorem primeIdealSupport_top : primeIdealSupport (⊤ : Ideal R) = ∅ := by ext p; simp

/-- The prime support of a product of nonzero ideals is the union of their prime supports. -/
theorem primeIdealSupport_mul [DecidableEq (HeightOneSpectrum R)] {I J : Ideal R}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    primeIdealSupport (I * J) = primeIdealSupport I ∪ primeIdealSupport J := by
  ext p
  simp only [mem_primeIdealSupport_iff, primeIdealOrd_mul hI hJ, Finset.mem_union, ne_eq,
    Nat.add_eq_zero_iff]
  tauto

/-- Prime support of a positive prime power $\mathfrak{p}^k$ ($k \neq 0$). -/
theorem primeIdealSupport_prime_pow (p : HeightOneSpectrum R) {k : ℕ} (hk : k ≠ 0) :
    primeIdealSupport (p.asIdeal ^ k) = {p} := by classical ext q; simp [hk]

/-- Coprime ideals ($I \sqcup J = \top$) have disjoint prime-ideal supports. -/
theorem disjoint_primeIdealSupport_of_isCoprime {I J : Ideal R} (hIJ : I ⊔ J = ⊤) :
    Disjoint (primeIdealSupport I) (primeIdealSupport J) := by
  rw [Finset.disjoint_left]
  intro p hpI hpJ
  rcases eq_or_ne I ⊥ with rfl | hI; · simp at hpI
  rcases eq_or_ne J ⊥ with rfl | hJ; · simp at hpJ
  have hle : I ⊔ J ≤ p.asIdeal :=
    sup_le ((mem_primeIdealSupport_iff_le hI p).mp hpI)
      ((mem_primeIdealSupport_iff_le hJ p).mp hpJ)
  exact p.isPrime.ne_top (top_le_iff.mp (hIJ ▸ hle))

/-- Unique prime-ideal factorization in a Dedekind domain: every nonzero ideal `I` equals
$\prod_{\mathfrak{p} \in \mathrm{supp}(I)} \mathfrak{p}^{\mathrm{ord}_{\mathfrak{p}}(I)}$. -/
theorem prod_primeIdealSupport_pow_primeIdealOrd {I : Ideal R} (hI : I ≠ ⊥) :
    ∏ p ∈ primeIdealSupport I, p.asIdeal ^ primeIdealOrd I p = I := by
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal (R := R)) :=
    HeightOneSpectrum.asIdeal_injective
  have hmap : (primeIdealSupport I).map ⟨_, hinj⟩ =
      (UniqueFactorizationMonoid.normalizedFactors I).toFinset := by
    ext P
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_primeIdealSupport_iff,
      primeIdealOrd, Multiset.count_ne_zero, Multiset.mem_toFinset]
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hP ↦ ⟨HeightOneSpectrum.ofPrime
      (UniqueFactorizationMonoid.prime_of_normalized_factor P hP), by simpa using hP, rfl⟩⟩
  calc ∏ p ∈ primeIdealSupport I, p.asIdeal ^ primeIdealOrd I p
      = ∏ P ∈ (primeIdealSupport I).map ⟨_, hinj⟩,
          P ^ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) := by
        rw [Finset.prod_map]; rfl
    _ = (UniqueFactorizationMonoid.normalizedFactors I).prod := by
        rw [hmap, ← Finset.prod_multiset_count]
    _ = I := Ideal.prod_normalizedFactors_eq_self hI

/-- Two nonzero ideals with equal prime-ideal multiplicities at every height-one prime coincide. -/
theorem eq_of_primeIdealOrd_eq {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ p, primeIdealOrd I p = primeIdealOrd J p) : I = J := by
  have hsupp : primeIdealSupport I = primeIdealSupport J := by ext p; simp [h p]
  rw [← prod_primeIdealSupport_pow_primeIdealOrd hI,
    ← prod_primeIdealSupport_pow_primeIdealOrd hJ, hsupp]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [h p]

end PrimeIdealFactorization

/-! ### 2. Schur Polynomial Evaluation on Young Diagrams and Local Cauchy Identities -/

section SchurEvaluation

/-- Complex evaluation $s_\mu(\alpha_0, \ldots, \alpha_{n-1})$ of the Schur polynomial of a Young
diagram `μ` at `α : Fin n → ℂ` (`0` whenever `μ` has strictly more than `n` rows). -/
noncomputable def schurEval (n : ℕ) (α : Fin n → ℂ) (μ : YoungDiagram) : ℂ :=
  aeval α (TauCeti.diagramSchurPoly n ℂ μ)

theorem schurEval_def (n : ℕ) (α : Fin n → ℂ) (μ : YoungDiagram) :
    schurEval n α μ = aeval α (TauCeti.diagramSchurPoly n ℂ μ) := by rfl

/-- `AutomorphicForm.schurEval` agrees with evaluating `TauCeti.schurPoly (Fin n) ℂ` at
`TauCeti.shapePartition μ`. -/
theorem schurEval_eq_aeval_schurPoly (n : ℕ) (α : Fin n → ℂ) (μ : YoungDiagram) :
    schurEval n α μ = aeval α (TauCeti.schurPoly (Fin n) ℂ (TauCeti.shapePartition μ)) := by
  rw [schurEval, TauCeti.schurPoly_fin_shapePartition]

/-- Evaluating `AutomorphicForm.schurEval` on `YoungDiagram.ofPartition lam` agrees with
evaluating `TauCeti.schurPoly (Fin n) ℂ lam`. -/
theorem schurEval_ofPartition (n : ℕ) (α : Fin n → ℂ) {k : ℕ} (lam : k.Partition) :
    schurEval n α (YoungDiagram.ofPartition lam) = aeval α (TauCeti.schurPoly (Fin n) ℂ lam) := by
  rw [schurEval, TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

@[simp, grind =]
theorem schurEval_bot (n : ℕ) (α : Fin n → ℂ) : schurEval n α ⊥ = 1 := by simp [schurEval]

/-- Row-length vanishing: if $\ell(\mu) = \mu.\mathrm{colLen}(0) > n$, then $s_\mu(\alpha) = 0$. -/
theorem schurEval_eq_zero_of_lt_colLen {n : ℕ} (α : Fin n → ℂ) {μ : YoungDiagram}
    (h : n < μ.colLen 0) : schurEval n α μ = 0 := by
  rw [schurEval, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen h, map_zero]

/-- Permutation invariance of `AutomorphicForm.schurEval` in the Satake parameters `α`. -/
theorem schurEval_perm (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (μ : YoungDiagram) :
    schurEval n (α ∘ σ) μ = schurEval n α μ := by
  rw [schurEval, schurEval, ← aeval_rename, TauCeti.isSymmetric_diagramSchurPoly n ℂ μ σ]

/-- Sign scaling under Satake negation: $s_\mu(-\alpha) = (-1)^{|\mu|} s_\mu(\alpha)$. -/
@[simp, grind =]
theorem schurEval_neg (n : ℕ) (α : Fin n → ℂ) (μ : YoungDiagram) :
    schurEval n (-α) μ = (-1 : ℂ) ^ μ.card * schurEval n α μ := by
  have hneg : (-α : Fin n → ℂ) = (-1 : ℂ) • α := by ext j; simp
  rw [schurEval, schurEval, hneg, aeval_eq_eval, aeval_eq_eval,
    TauCeti.isHomogeneous_diagramSchurPoly.eval_smul]

/-- Complex conjugation invariance: $s_\mu(\overline{\alpha}) = \overline{s_\mu(\alpha)}$. -/
theorem schurEval_star (n : ℕ) (α : Fin n → ℂ) (μ : YoungDiagram) :
    schurEval n (fun j ↦ star (α j)) μ = star (schurEval n α μ) := by
  simp only [schurEval, aeval_eq_eval, TauCeti.eval_diagramSchurPoly, star_sum, star_prod,
    star_pow]

private lemma youngDiagram_card_eq_zero_iff {μ : YoungDiagram} : μ.card = 0 ↔ μ = ⊥ := by
  rw [YoungDiagram.card, Finset.card_eq_zero, YoungDiagram.ext_iff, YoungDiagram.cells_bot]

/-- The finite set of all Young diagrams of cell count `k`, constructed as the embedding image of
`Finset.univ : Finset k.Partition` under `YoungDiagram.ofPartition`. -/
def youngDiagramsOfCard (k : ℕ) : Finset YoungDiagram :=
  (Finset.univ : Finset k.Partition).map
    ⟨YoungDiagram.ofPartition, YoungDiagram.ofPartition_injective⟩

theorem youngDiagramsOfCard_def (k : ℕ) :
    youngDiagramsOfCard k =
      (Finset.univ : Finset k.Partition).map
        ⟨YoungDiagram.ofPartition, YoungDiagram.ofPartition_injective⟩ := by rfl

@[simp, grind =]
theorem mem_youngDiagramsOfCard_iff (k : ℕ) (μ : YoungDiagram) :
    μ ∈ youngDiagramsOfCard k ↔ μ.card = k := by
  simp only [youngDiagramsOfCard, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]
  exact ⟨fun ⟨lam, h⟩ ↦ h ▸ YoungDiagram.card_ofPartition lam,
    fun h ↦ ⟨μ.toPartition h, YoungDiagram.ofPartition_toPartition h⟩⟩

@[simp, grind =]
theorem youngDiagramsOfCard_zero : youngDiagramsOfCard 0 = {⊥} := by
  ext μ; rw [mem_youngDiagramsOfCard_iff, youngDiagram_card_eq_zero_iff, Finset.mem_singleton]

/-- Diagram transposition preserves `youngDiagramsOfCard k` since $|\mu^t| = |\mu|$. -/
theorem transpose_mem_youngDiagramsOfCard (k : ℕ) (μ : YoungDiagram) :
    μ.transpose ∈ youngDiagramsOfCard k ↔ μ ∈ youngDiagramsOfCard k := by
  simp [YoungDiagram.card_transpose]

/-- **Local Cauchy identity over `youngDiagramsOfCard k`**:
$\sum_{|\mu| = k} s_\mu(\alpha) s_\mu(\beta) = h_k((\alpha_i \beta_j)_{i, j})$. -/
theorem sum_schurEval_mul_eq_hsymm (n n' k : ℕ) (α : Fin n → ℂ) (β : Fin n' → ℂ) :
    ∑ μ ∈ youngDiagramsOfCard k, schurEval n α μ * schurEval n' β μ =
      aeval (fun p : Fin n × Fin n' ↦ α p.1 * β p.2) (hsymm (Fin n × Fin n') ℂ k) := by
  rw [youngDiagramsOfCard, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, schurEval_ofPartition]
  exact TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly α β k

/-- **Local dual Cauchy identity over `youngDiagramsOfCard k`**:
$\sum_{|\mu| = k} s_\mu(\alpha) s_{\mu^t}(\beta) = e_k((\alpha_i \beta_j)_{i, j})$. -/
theorem sum_schurEval_mul_transpose_eq_esymm (n n' k : ℕ) (α : Fin n → ℂ) (β : Fin n' → ℂ) :
    ∑ μ ∈ youngDiagramsOfCard k, schurEval n α μ * schurEval n' β μ.transpose =
      aeval (fun p : Fin n × Fin n' ↦ α p.1 * β p.2) (esymm (Fin n × Fin n') ℂ k) := by
  rw [youngDiagramsOfCard, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, ← YoungDiagram.ofPartition_conjugate,
    schurEval_ofPartition]
  exact TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate α β k

/-- **Signed local dual Cauchy identity over `youngDiagramsOfCard k`**:
$\sum_{|\mu| = k} s_\mu(\alpha) s_{\mu^t}(-\beta) = (-1)^k e_k((\alpha_i \beta_j)_{i, j})$. -/
theorem sum_schurEval_mul_transpose_neg_eq_esymm (n n' k : ℕ) (α : Fin n → ℂ) (β : Fin n' → ℂ) :
    ∑ μ ∈ youngDiagramsOfCard k, schurEval n α μ * schurEval n' (-β) μ.transpose =
      (-1 : ℂ) ^ k *
        aeval (fun p : Fin n × Fin n' ↦ α p.1 * β p.2) (esymm (Fin n × Fin n') ℂ k) := by
  calc ∑ μ ∈ youngDiagramsOfCard k, schurEval n α μ * schurEval n' (-β) μ.transpose
      = ∑ μ ∈ youngDiagramsOfCard k,
          (-1 : ℂ) ^ k * (schurEval n α μ * schurEval n' β μ.transpose) :=
        Finset.sum_congr rfl fun μ hμ ↦ by
          have hcard : μ.transpose.card = k := by
            rw [YoungDiagram.card_transpose, (mem_youngDiagramsOfCard_iff k μ).mp hμ]
          rw [schurEval_neg, hcard]; ring
    _ = (-1 : ℂ) ^ k * ∑ μ ∈ youngDiagramsOfCard k,
          schurEval n α μ * schurEval n' β μ.transpose := by rw [← Finset.mul_sum]
    _ = _ := by rw [sum_schurEval_mul_transpose_eq_esymm]

end SchurEvaluation

/-! ### 3. Prime-Indexed Partition Tuples over Dedekind Domains -/

private lemma transposeTuple_involutive {ι : Type*} :
    Function.Involutive (fun (μ : ι → YoungDiagram) i ↦ (μ i).transpose) :=
  fun μ ↦ funext fun i ↦ YoungDiagram.transpose_transpose (μ i)

section IdealPartitionTuples

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private noncomputable def extBot (I : Ideal R)
    (g : (p : HeightOneSpectrum R) → p ∈ primeIdealSupport I → YoungDiagram)
    (p : HeightOneSpectrum R) : YoungDiagram :=
  @dite _ (p ∈ primeIdealSupport I) (Classical.dec _) (fun hp ↦ g p hp) (fun _ ↦ ⊥)

private lemma extBot_of_mem {I : Ideal R}
    (g : (p : HeightOneSpectrum R) → p ∈ primeIdealSupport I → YoungDiagram)
    {p : HeightOneSpectrum R} (hp : p ∈ primeIdealSupport I) : extBot I g p = g p hp := by
  unfold extBot; split_ifs; rfl

private lemma extBot_of_notMem {I : Ideal R}
    (g : (p : HeightOneSpectrum R) → p ∈ primeIdealSupport I → YoungDiagram)
    {p : HeightOneSpectrum R} (hp : p ∉ primeIdealSupport I) : extBot I g p = ⊥ := by
  unfold extBot; split_ifs; rfl

private lemma extBot_injective (I : Ideal R) : Function.Injective (extBot I) :=
  fun g₁ g₂ h ↦ funext fun p ↦ funext fun hp ↦ by
    have hp_eq := congrFun h p; rwa [extBot_of_mem g₁ hp, extBot_of_mem g₂ hp] at hp_eq

/-- The finite set $\underline{\mu}[I]$ of prime-indexed Young diagram families satisfying
$|\mu(\mathfrak{p})| = \mathrm{ord}_{\mathfrak{p}}(I)$ for every height-one prime $\mathfrak{p}$
when $I \neq \bot$, and $\emptyset$ when $I = \bot$. -/
noncomputable def idealPartitionTuples (I : Ideal R) :
    Finset (HeightOneSpectrum R → YoungDiagram) :=
  @ite _ (I = ⊥) (Classical.dec _) ∅
    ((@Finset.pi _ _ (Classical.decEq _) (primeIdealSupport I) fun p ↦
      youngDiagramsOfCard (primeIdealOrd I p)).map ⟨extBot I, extBot_injective I⟩)

@[simp, grind =]
theorem idealPartitionTuples_bot : idealPartitionTuples (⊥ : Ideal R) = ∅ := by
  simp [idealPartitionTuples]

/-- For a nonzero ideal `I`, `μ ∈ idealPartitionTuples I` iff `(μ p).card = primeIdealOrd I p`
for every height-one prime `p`. -/
theorem mem_idealPartitionTuples_iff {I : Ideal R} (hI : I ≠ ⊥)
    (μ : HeightOneSpectrum R → YoungDiagram) :
    μ ∈ idealPartitionTuples I ↔ ∀ p, (μ p).card = primeIdealOrd I p := by
  rw [idealPartitionTuples]
  split_ifs with hbot; · exact absurd hbot hI
  simp only [Finset.mem_map, @Finset.mem_pi _ _ (Classical.decEq _), mem_youngDiagramsOfCard_iff,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨g, hg, rfl⟩ p
    by_cases hp : p ∈ primeIdealSupport I
    · rw [extBot_of_mem g hp]; exact hg p hp
    · rw [extBot_of_notMem g hp, youngDiagram_card_eq_zero_iff.mpr rfl]
      exact (not_ne_iff.mp (mt (mem_primeIdealSupport_iff I p).mpr hp)).symm
  · intro hμ
    refine ⟨fun p _ ↦ μ p, fun p _ ↦ hμ p, funext fun p ↦ ?_⟩
    by_cases hp : p ∈ primeIdealSupport I
    · exact extBot_of_mem _ hp
    · rw [extBot_of_notMem _ hp]
      have hp0 : primeIdealOrd I p = 0 := not_ne_iff.mp (mt (mem_primeIdealSupport_iff I p).mpr hp)
      exact (youngDiagram_card_eq_zero_iff.mp ((hμ p).trans hp0)).symm

theorem mem_idealPartitionTuples_iff_ne_bot_and (I : Ideal R)
    (μ : HeightOneSpectrum R → YoungDiagram) :
    μ ∈ idealPartitionTuples I ↔ I ≠ ⊥ ∧ ∀ p, (μ p).card = primeIdealOrd I p := by
  rcases eq_or_ne I ⊥ with rfl | hI; · simp
  simp [hI, mem_idealPartitionTuples_iff hI]

/-- Every tuple `μ ∈ idealPartitionTuples I` equals `⊥` outside `primeIdealSupport I`. -/
theorem apply_eq_bot_of_notMem_primeIdealSupport {I : Ideal R}
    {μ : HeightOneSpectrum R → YoungDiagram} (hμ : μ ∈ idealPartitionTuples I)
    {p : HeightOneSpectrum R} (hp : p ∉ primeIdealSupport I) : μ p = ⊥ := by
  obtain ⟨_, hcard⟩ := (mem_idealPartitionTuples_iff_ne_bot_and I μ).mp hμ
  have hp0 : primeIdealOrd I p = 0 := not_ne_iff.mp (mt (mem_primeIdealSupport_iff I p).mpr hp)
  exact youngDiagram_card_eq_zero_iff.mp ((hcard p).trans hp0)

/-- At `⊤`, `idealPartitionTuples ⊤` consists solely of the constant empty diagram `fun _ ↦ ⊥`. -/
@[simp, grind =]
theorem idealPartitionTuples_top : idealPartitionTuples (⊤ : Ideal R) = {fun _ ↦ ⊥} := by
  ext μ
  rw [mem_idealPartitionTuples_iff top_ne_bot, Finset.mem_singleton, funext_iff]
  simp only [primeIdealOrd_top, youngDiagram_card_eq_zero_iff]

/-- Pointwise diagram transposition preserves `idealPartitionTuples I`. -/
@[simp]
theorem transpose_mem_idealPartitionTuples (I : Ideal R) (μ : HeightOneSpectrum R → YoungDiagram) :
    (fun p ↦ (μ p).transpose) ∈ idealPartitionTuples I ↔ μ ∈ idealPartitionTuples I := by
  simp [mem_idealPartitionTuples_iff_ne_bot_and, YoungDiagram.card_transpose]

/-- Distinct ideals have disjoint sets of prime-indexed partition tuples $\underline{\mu}[I]$ and
$\underline{\mu}[J]$ by unique prime-ideal factorization. -/
theorem disjoint_idealPartitionTuples_of_ne {I J : Ideal R} (hIJ : I ≠ J) :
    Disjoint (idealPartitionTuples I) (idealPartitionTuples J) := by
  rw [Finset.disjoint_left]
  intro μ hμI hμJ
  obtain ⟨hI, hcI⟩ := (mem_idealPartitionTuples_iff_ne_bot_and I μ).mp hμI
  obtain ⟨hJ, hcJ⟩ := (mem_idealPartitionTuples_iff_ne_bot_and J μ).mp hμJ
  exact hIJ (eq_of_primeIdealOrd_eq hI hJ fun p ↦ (hcI p).symm.trans (hcJ p))

/-- Distributing a product over `primeIdealSupport I` of local sums over `youngDiagramsOfCard`
yields the global sum over `idealPartitionTuples I`. -/
theorem prod_sum_youngDiagramsOfCard_eq_sum_idealPartitionTuples {I : Ideal R} (hI : I ≠ ⊥)
    {M : Type*} [CommSemiring M] (F : HeightOneSpectrum R → YoungDiagram → M) :
    ∏ p ∈ primeIdealSupport I, (∑ ν ∈ youngDiagramsOfCard (primeIdealOrd I p), F p ν) =
      ∑ μ ∈ idealPartitionTuples I, ∏ p ∈ primeIdealSupport I, F p (μ p) := by
  rw [@Finset.prod_sum _ _ _ (Classical.decEq _), idealPartitionTuples]
  split_ifs with hbot; · exact absurd hbot hI
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [← Finset.prod_attach (primeIdealSupport I) (fun p ↦ F p (extBot I g p))]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [extBot_of_mem g x.2]

end IdealPartitionTuples

/-! ### 4. Global Schur Products and Unramified Rankin–Selberg Coefficients -/

section RankinSelbergCoefficients

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {n n' : ℕ}

/-- Finite Euler product $\prod_{\mathfrak{p} \mid I} s_{\mu(\mathfrak{p})}(A(\mathfrak{p}))$ of
local Schur polynomial evaluations along `primeIdealSupport I`. -/
noncomputable def satakeSchurProd (I : Ideal R) (A : HeightOneSpectrum R → Fin n → ℂ)
    (μ : HeightOneSpectrum R → YoungDiagram) : ℂ :=
  ∏ p ∈ primeIdealSupport I, schurEval n (A p) (μ p)

theorem satakeSchurProd_def (I : Ideal R) (A : HeightOneSpectrum R → Fin n → ℂ)
    (μ : HeightOneSpectrum R → YoungDiagram) :
    satakeSchurProd I A μ = ∏ p ∈ primeIdealSupport I, schurEval n (A p) (μ p) := by rfl

@[simp, grind =]
theorem satakeSchurProd_top (A : HeightOneSpectrum R → Fin n → ℂ)
    (μ : HeightOneSpectrum R → YoungDiagram) : satakeSchurProd (⊤ : Ideal R) A μ = 1 := by
  simp [satakeSchurProd]

/-- Complex conjugation of Satake parameters conjugates `AutomorphicForm.satakeSchurProd`. -/
theorem satakeSchurProd_star (I : Ideal R) (A : HeightOneSpectrum R → Fin n → ℂ)
    (μ : HeightOneSpectrum R → YoungDiagram) :
    satakeSchurProd I (fun p j ↦ star (A p j)) μ = star (satakeSchurProd I A μ) := by
  simp only [satakeSchurProd, schurEval_star, star_prod]

/-- For `μ ∈ idealPartitionTuples I`, negating all Satake parameters multiplies
`satakeSchurProd I A μ` by $\prod_{\mathfrak{p} \mid I} (-1)^{\mathrm{ord}_{\mathfrak{p}}(I)}$. -/
theorem satakeSchurProd_neg_of_mem {I : Ideal R} {μ : HeightOneSpectrum R → YoungDiagram}
    (hμ : μ ∈ idealPartitionTuples I) (A : HeightOneSpectrum R → Fin n → ℂ) :
    satakeSchurProd I (fun p ↦ -A p) μ =
      (∏ p ∈ primeIdealSupport I, (-1 : ℂ) ^ primeIdealOrd I p) * satakeSchurProd I A μ := by
  obtain ⟨_, hcard⟩ := (mem_idealPartitionTuples_iff_ne_bot_and I μ).mp hμ
  simp only [satakeSchurProd, schurEval_neg, Finset.prod_mul_distrib]
  exact congrArg (· * _) (Finset.prod_congr rfl fun p _ ↦ by rw [hcard p])

/-- Norm invariance of `AutomorphicForm.satakeSchurProd` under Satake negation. -/
@[simp]
theorem norm_satakeSchurProd_neg (I : Ideal R) (A : HeightOneSpectrum R → Fin n → ℂ)
    (μ : HeightOneSpectrum R → YoungDiagram) :
    ‖satakeSchurProd I (fun p ↦ -A p) μ‖ = ‖satakeSchurProd I A μ‖ := by
  simp [satakeSchurProd, norm_prod]

private lemma prod_primeIdealSupport_mul_of_isCoprime {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hIJ : I ⊔ J = ⊤) (f : HeightOneSpectrum R → ℕ → ℂ) :
    ∏ p ∈ primeIdealSupport (I * J), f p (primeIdealOrd (I * J) p) =
      (∏ p ∈ primeIdealSupport I, f p (primeIdealOrd I p)) *
        ∏ p ∈ primeIdealSupport J, f p (primeIdealOrd J p) := by
  classical
  have hdisj := disjoint_primeIdealSupport_of_isCoprime hIJ
  rw [primeIdealSupport_mul hI hJ, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpJ : primeIdealOrd J p = 0 := not_ne_iff.mp
      (mt (mem_primeIdealSupport_iff J p).mpr (Finset.disjoint_left.mp hdisj hp))
    rw [primeIdealOrd_mul hI hJ, hpJ, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpI : primeIdealOrd I p = 0 := not_ne_iff.mp
      (mt (mem_primeIdealSupport_iff I p).mpr (Finset.disjoint_right.mp hdisj hp))
    rw [primeIdealOrd_mul hI hJ, hpI, zero_add]

/-- Unramified Rankin–Selberg Dirichlet coefficient $\lambda_{A \times B}(I)$, defined as the Euler
product of $h_{\mathrm{ord}_{\mathfrak{p}}(I)}((A(\mathfrak{p})_j B(\mathfrak{p})_{j'})_{j, j'})$
over `primeIdealSupport I` (`0` at `I = ⊥`). -/
noncomputable def unramifiedRankinCoeff (A : HeightOneSpectrum R → Fin n → ℂ)
    (B : HeightOneSpectrum R → Fin n' → ℂ) (I : Ideal R) : ℂ :=
  @ite _ (I = ⊥) (Classical.dec _) 0
    (∏ p ∈ primeIdealSupport I,
      aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2)
        (hsymm (Fin n × Fin n') ℂ (primeIdealOrd I p)))

/-- Unramified inverse-Euler ("Rankin–Selberg Möbius") coefficient $\mu_{A \times B}(I)$, defined
as the Euler product of $(-1)^{\mathrm{ord}_{\mathfrak{p}}(I)}
e_{\mathrm{ord}_{\mathfrak{p}}(I)}((A(\mathfrak{p})_j B(\mathfrak{p})_{j'})_{j, j'})$ (`0` at `⊥`).
-/
noncomputable def unramifiedRankinMoebius (A : HeightOneSpectrum R → Fin n → ℂ)
    (B : HeightOneSpectrum R → Fin n' → ℂ) (I : Ideal R) : ℂ :=
  @ite _ (I = ⊥) (Classical.dec _) 0
    (∏ p ∈ primeIdealSupport I,
      (-1 : ℂ) ^ primeIdealOrd I p *
        aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2)
          (esymm (Fin n × Fin n') ℂ (primeIdealOrd I p)))

section Pair

variable (A : HeightOneSpectrum R → Fin n → ℂ) (B : HeightOneSpectrum R → Fin n' → ℂ)

theorem unramifiedRankinCoeff_of_ne_bot {I : Ideal R} (hI : I ≠ ⊥) :
    unramifiedRankinCoeff A B I = ∏ p ∈ primeIdealSupport I,
      aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2)
        (hsymm (Fin n × Fin n') ℂ (primeIdealOrd I p)) := by
  rw [unramifiedRankinCoeff]; split_ifs with h; · exact absurd h hI
  rfl

@[simp, grind =]
theorem unramifiedRankinCoeff_bot : unramifiedRankinCoeff A B (⊥ : Ideal R) = 0 := by
  simp [unramifiedRankinCoeff]

theorem unramifiedRankinCoeff_def (I : Ideal R) [Decidable (I = ⊥)] :
    unramifiedRankinCoeff A B I = if I = ⊥ then 0 else ∏ p ∈ primeIdealSupport I,
      aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2)
        (hsymm (Fin n × Fin n') ℂ (primeIdealOrd I p)) := by
  by_cases hI : I = ⊥; · simp [hI]
  simp only [hI, ↓reduceIte, unramifiedRankinCoeff_of_ne_bot A B hI]

@[simp, grind =]
theorem unramifiedRankinCoeff_top : unramifiedRankinCoeff A B (⊤ : Ideal R) = 1 := by
  rw [unramifiedRankinCoeff_of_ne_bot A B top_ne_bot, primeIdealSupport_top, Finset.prod_empty]

theorem unramifiedRankinMoebius_of_ne_bot {I : Ideal R} (hI : I ≠ ⊥) :
    unramifiedRankinMoebius A B I = ∏ p ∈ primeIdealSupport I, (-1 : ℂ) ^ primeIdealOrd I p *
      aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2)
        (esymm (Fin n × Fin n') ℂ (primeIdealOrd I p)) := by
  rw [unramifiedRankinMoebius]; split_ifs with h; · exact absurd h hI
  rfl

@[simp, grind =]
theorem unramifiedRankinMoebius_bot : unramifiedRankinMoebius A B (⊥ : Ideal R) = 0 := by
  simp [unramifiedRankinMoebius]

theorem unramifiedRankinMoebius_def (I : Ideal R) [Decidable (I = ⊥)] :
    unramifiedRankinMoebius A B I = if I = ⊥ then 0 else ∏ p ∈ primeIdealSupport I,
      (-1 : ℂ) ^ primeIdealOrd I p * aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2)
        (esymm (Fin n × Fin n') ℂ (primeIdealOrd I p)) := by
  by_cases hI : I = ⊥; · simp [hI]
  simp only [hI, ↓reduceIte, unramifiedRankinMoebius_of_ne_bot A B hI]

@[simp, grind =]
theorem unramifiedRankinMoebius_top : unramifiedRankinMoebius A B (⊤ : Ideal R) = 1 := by
  rw [unramifiedRankinMoebius_of_ne_bot A B top_ne_bot, primeIdealSupport_top, Finset.prod_empty]

theorem unramifiedRankinCoeff_prime_pow (p : HeightOneSpectrum R) (k : ℕ) :
    unramifiedRankinCoeff A B (p.asIdeal ^ k) =
      aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2) (hsymm (Fin n × Fin n') ℂ k) := by
  classical
  rcases eq_or_ne k 0 with rfl | hk; · simp [Ideal.one_eq_top]
  rw [unramifiedRankinCoeff_of_ne_bot A B (pow_ne_zero k p.ne_bot),
    primeIdealSupport_prime_pow p hk, Finset.prod_singleton]; simp

theorem unramifiedRankinMoebius_prime_pow (p : HeightOneSpectrum R) (k : ℕ) :
    unramifiedRankinMoebius A B (p.asIdeal ^ k) = (-1 : ℂ) ^ k *
      aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2) (esymm (Fin n × Fin n') ℂ k) := by
  classical
  rcases eq_or_ne k 0 with rfl | hk; · simp [Ideal.one_eq_top]
  rw [unramifiedRankinMoebius_of_ne_bot A B (pow_ne_zero k p.ne_bot),
    primeIdealSupport_prime_pow p hk, Finset.prod_singleton]; simp

/-- Local Euler-factor generating series for `AutomorphicForm.unramifiedRankinMoebius` in
`PowerSeries ℂ`. -/
theorem mk_unramifiedRankinMoebius_prime_pow (p : HeightOneSpectrum R) :
    PowerSeries.mk (fun k ↦ unramifiedRankinMoebius A B (p.asIdeal ^ k)) =
      ∏ j : Fin n, ∏ j' : Fin n', (1 - PowerSeries.C (A p j * B p j') * PowerSeries.X) := by
  have hterm (k : ℕ) : unramifiedRankinMoebius A B (p.asIdeal ^ k) =
      aeval (fun q : Fin n × Fin n' ↦ A p q.1 * (-B p) q.2) (esymm (Fin n × Fin n') ℂ k) := by
    rw [unramifiedRankinMoebius_prime_pow, ← sum_schurEval_mul_transpose_neg_eq_esymm,
      sum_schurEval_mul_transpose_eq_esymm n n' k (A p) (-B p)]
  simp_rw [hterm]
  rw [TauCeti.mk_aeval_esymm_prod_eq_prod_one_add_X (R := ℂ) (A p) (-B p)]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
    simp [Pi.neg_apply, sub_eq_add_neg]

/-- **Global Schur expansion of unramified Rankin–Selberg coefficients**:
$\lambda_{A \times B}(I) = \sum_{\mu \in \underline{\mu}[I]}
(\prod_{\mathfrak{p} \mid I} s_{\mu(\mathfrak{p})}(A(\mathfrak{p})))
(\prod_{\mathfrak{p} \mid I} s_{\mu(\mathfrak{p})}(B(\mathfrak{p})))$. -/
theorem unramifiedRankinCoeff_eq_sum_schur (I : Ideal R) :
    unramifiedRankinCoeff A B I =
      ∑ μ ∈ idealPartitionTuples I, satakeSchurProd I A μ * satakeSchurProd I B μ := by
  rcases eq_or_ne I ⊥ with rfl | hI; · simp
  rw [unramifiedRankinCoeff_of_ne_bot A B hI]
  calc ∏ p ∈ primeIdealSupport I, aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2)
          (hsymm (Fin n × Fin n') ℂ (primeIdealOrd I p))
      = ∏ p ∈ primeIdealSupport I, ∑ ν ∈ youngDiagramsOfCard (primeIdealOrd I p),
          schurEval n (A p) ν * schurEval n' (B p) ν :=
        Finset.prod_congr rfl fun p _ ↦ (sum_schurEval_mul_eq_hsymm ..).symm
    _ = ∑ μ ∈ idealPartitionTuples I,
          ∏ p ∈ primeIdealSupport I, schurEval n (A p) (μ p) * schurEval n' (B p) (μ p) :=
        prod_sum_youngDiagramsOfCard_eq_sum_idealPartitionTuples hI _
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; rfl

/-- **Global dual-Schur expansion of unramified Rankin–Selberg Möbius coefficients**:
$\mu_{A \times B}(I) = \sum_{\mu \in \underline{\mu}[I]}
(\prod_{\mathfrak{p} \mid I} s_{\mu(\mathfrak{p})}(A(\mathfrak{p})))
(\prod_{\mathfrak{p} \mid I} s_{\mu(\mathfrak{p})^t}(-B(\mathfrak{p})))$. -/
theorem unramifiedRankinMoebius_eq_sum_schur_transpose (I : Ideal R) :
    unramifiedRankinMoebius A B I = ∑ μ ∈ idealPartitionTuples I,
      satakeSchurProd I A μ * satakeSchurProd I (fun p ↦ -B p) (fun p ↦ (μ p).transpose) := by
  rcases eq_or_ne I ⊥ with rfl | hI; · simp
  rw [unramifiedRankinMoebius_of_ne_bot A B hI]
  calc ∏ p ∈ primeIdealSupport I, (-1 : ℂ) ^ primeIdealOrd I p *
          aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2)
            (esymm (Fin n × Fin n') ℂ (primeIdealOrd I p))
      = ∏ p ∈ primeIdealSupport I, ∑ ν ∈ youngDiagramsOfCard (primeIdealOrd I p),
          schurEval n (A p) ν * schurEval n' (-B p) ν.transpose :=
        Finset.prod_congr rfl fun p _ ↦ (sum_schurEval_mul_transpose_neg_eq_esymm ..).symm
    _ = ∑ μ ∈ idealPartitionTuples I, ∏ p ∈ primeIdealSupport I,
          schurEval n (A p) (μ p) * schurEval n' (-B p) (μ p).transpose :=
        prod_sum_youngDiagramsOfCard_eq_sum_idealPartitionTuples hI _
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; rfl

/-- Coprime multiplicativity of `AutomorphicForm.unramifiedRankinCoeff` ($I \sqcup J = \top$). -/
theorem unramifiedRankinCoeff_mul_of_isCoprime {I J : Ideal R} (hIJ : I ⊔ J = ⊤) :
    unramifiedRankinCoeff A B (I * J) =
      unramifiedRankinCoeff A B I * unramifiedRankinCoeff A B J := by
  rcases eq_or_ne I ⊥ with rfl | hI; · simp
  rcases eq_or_ne J ⊥ with rfl | hJ; · simp
  rw [unramifiedRankinCoeff_of_ne_bot A B (mul_ne_zero hI hJ),
    unramifiedRankinCoeff_of_ne_bot A B hI, unramifiedRankinCoeff_of_ne_bot A B hJ]
  exact prod_primeIdealSupport_mul_of_isCoprime hI hJ hIJ
    (fun p k ↦ aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2) (hsymm (Fin n × Fin n') ℂ k))

/-- Coprime multiplicativity of `AutomorphicForm.unramifiedRankinMoebius` ($I \sqcup J = \top$). -/
theorem unramifiedRankinMoebius_mul_of_isCoprime {I J : Ideal R} (hIJ : I ⊔ J = ⊤) :
    unramifiedRankinMoebius A B (I * J) =
      unramifiedRankinMoebius A B I * unramifiedRankinMoebius A B J := by
  rcases eq_or_ne I ⊥ with rfl | hI; · simp
  rcases eq_or_ne J ⊥ with rfl | hJ; · simp
  rw [unramifiedRankinMoebius_of_ne_bot A B (mul_ne_zero hI hJ),
    unramifiedRankinMoebius_of_ne_bot A B hI, unramifiedRankinMoebius_of_ne_bot A B hJ]
  exact prod_primeIdealSupport_mul_of_isCoprime hI hJ hIJ (fun p k ↦ (-1 : ℂ) ^ k *
    aeval (fun q : Fin n × Fin n' ↦ A p q.1 * B p q.2) (esymm (Fin n × Fin n') ℂ k))

end Pair

/-- Self-conjugate Rankin–Selberg identity in `ℂ`:
$\lambda_{A \times \overline{A}}(I) = \sum_{\mu \in \underline{\mu}[I]}
\|\prod_{\mathfrak{p} \mid I} s_{\mu(\mathfrak{p})}(A(\mathfrak{p}))\|^2$. -/
theorem unramifiedRankinCoeff_self_star_eq_sum_norm_sq (A : HeightOneSpectrum R → Fin n → ℂ)
    (I : Ideal R) : unramifiedRankinCoeff A (fun p j ↦ star (A p j)) I =
      ((∑ μ ∈ idealPartitionTuples I, ‖satakeSchurProd I A μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [unramifiedRankinCoeff_eq_sum_schur, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [satakeSchurProd_star, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Real part of the self-conjugate Rankin–Selberg coefficient equals the sum of squared norms. -/
theorem unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq (A : HeightOneSpectrum R → Fin n → ℂ)
    (I : Ideal R) : (unramifiedRankinCoeff A (fun p j ↦ star (A p j)) I).re =
      ∑ μ ∈ idealPartitionTuples I, ‖satakeSchurProd I A μ‖ ^ 2 := by
  rw [unramifiedRankinCoeff_self_star_eq_sum_norm_sq, Complex.ofReal_re]

/-- Imaginary part of the self-conjugate Rankin–Selberg coefficient vanishes. -/
theorem unramifiedRankinCoeff_self_star_im (A : HeightOneSpectrum R → Fin n → ℂ) (I : Ideal R) :
    (unramifiedRankinCoeff A (fun p j ↦ star (A p j)) I).im = 0 := by
  rw [unramifiedRankinCoeff_self_star_eq_sum_norm_sq, Complex.ofReal_im]

/-- Self-conjugate Rankin–Selberg positivity:
$\mathrm{Re}\,\lambda_{A \times \overline{A}}(I) \ge 0$. -/
theorem unramifiedRankinCoeff_self_star_nonneg (A : HeightOneSpectrum R → Fin n → ℂ)
    (I : Ideal R) : 0 ≤ (unramifiedRankinCoeff A (fun p j ↦ star (A p j)) I).re := by
  rw [unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Dual-partition norm-square identity**:
$\sum_{\mu \in \underline{\mu}[I]}
\|\prod_{\mathfrak{p} \mid I} s_{\mu(\mathfrak{p})^t}(-B(\mathfrak{p}))\|^2 =
\mathrm{Re}\,\lambda_{B \times \overline{B}}(I)$. -/
theorem sum_satakeSchurProd_transpose_neg_norm_sq_eq (B : HeightOneSpectrum R → Fin n' → ℂ)
    (I : Ideal R) : ∑ μ ∈ idealPartitionTuples I,
      ‖satakeSchurProd I (fun p ↦ -B p) (fun p ↦ (μ p).transpose)‖ ^ 2 =
        (unramifiedRankinCoeff B (fun p j ↦ star (B p j)) I).re := by
  rw [unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq]
  exact Finset.sum_nbij (fun μ p ↦ (μ p).transpose)
    (fun μ hμ ↦ (transpose_mem_idealPartitionTuples I μ).mpr hμ)
    (fun _ _ _ _ h ↦ transposeTuple_involutive.injective h)
    (fun ν hν ↦ ⟨fun p ↦ (ν p).transpose,
      (transpose_mem_idealPartitionTuples I ν).mpr hν, transposeTuple_involutive ν⟩)
    fun _ _ ↦ by rw [norm_satakeSchurProd_neg]

/-- **Dual-partition AM–GM inequality for Rankin–Selberg Möbius coefficients**:
$\|\mu_{A \times B}(I)\| \le \frac{1}{2}(\mathrm{Re}\,\lambda_{A \times \overline{A}}(I) +
\mathrm{Re}\,\lambda_{B \times \overline{B}}(I))$ for every ideal `I` of a Dedekind domain `R`. -/
theorem norm_unramifiedRankinMoebius_le_half_add (A : HeightOneSpectrum R → Fin n → ℂ)
    (B : HeightOneSpectrum R → Fin n' → ℂ) (I : Ideal R) :
    ‖unramifiedRankinMoebius A B I‖ ≤ ((unramifiedRankinCoeff A (fun p j ↦ star (A p j)) I).re +
        (unramifiedRankinCoeff B (fun p j ↦ star (B p j)) I).re) / 2 := by
  rw [unramifiedRankinMoebius_eq_sum_schur_transpose,
    unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq,
    ← sum_satakeSchurProd_transpose_neg_norm_sq_eq]
  calc ‖∑ μ ∈ idealPartitionTuples I, satakeSchurProd I A μ *
          satakeSchurProd I (fun p ↦ -B p) (fun p ↦ (μ p).transpose)‖
      ≤ ∑ μ ∈ idealPartitionTuples I, ‖satakeSchurProd I A μ‖ *
          ‖satakeSchurProd I (fun p ↦ -B p) (fun p ↦ (μ p).transpose)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul])
    _ ≤ ∑ μ ∈ idealPartitionTuples I, (‖satakeSchurProd I A μ‖ ^ 2 +
          ‖satakeSchurProd I (fun p ↦ -B p) (fun p ↦ (μ p).transpose)‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun μ _ ↦ by
          have hsq : 0 ≤ (‖satakeSchurProd I A μ‖ -
              ‖satakeSchurProd I (fun p ↦ -B p) (fun p ↦ (μ p).transpose)‖) ^ 2 := sq_nonneg _
          linarith
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]

end RankinSelbergCoefficients

/-! ### 5. Bilinear Transfer Inequalities for Unramified Rankin–Selberg Families -/

section BilinearTransfer

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {n n' : ℕ} {ι : Type*}
  (F : Finset ι) (A : ι → HeightOneSpectrum R → Fin n → ℂ)
  (B : HeightOneSpectrum R → Fin n' → ℂ) (S : Finset (Ideal R))
  (b : Ideal R → ℂ) (φ : ι → Ideal R → ℂ) {Δ : ℝ}

/-- **Tuple-to-ideal-tuple bilinear collapse**: disjointness of
`AutomorphicForm.idealPartitionTuples` across distinct ideals upgrades a uniform bilinear $\ell^2$
bound indexed solely by partition tuples `d` to any coefficient array `c I μ` depending on both the
ideal `I ∈ S` and the tuple `μ ∈ idealPartitionTuples I`. -/
theorem sum_norm_sq_satakeSchurProd_le_of_forall_tuple
    (h : ∀ d : (HeightOneSpectrum R → YoungDiagram) → ℂ,
      ∑ i ∈ F, ‖∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I,
          d μ * satakeSchurProd I (A i) μ * φ i I‖ ^ 2 ≤
        Δ * ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, ‖d μ‖ ^ 2)
    (c : Ideal R → (HeightOneSpectrum R → YoungDiagram) → ℂ) :
    ∑ i ∈ F, ‖∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I,
        c I μ * satakeSchurProd I (A i) μ * φ i I‖ ^ 2 ≤
      Δ * ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, ‖c I μ‖ ^ 2 := by
  classical
  let d : (HeightOneSpectrum R → YoungDiagram) → ℂ := fun μ ↦
    if hex : ∃ I ∈ S, μ ∈ idealPartitionTuples I then c hex.choose μ else 0
  have hd : ∀ I ∈ S, ∀ μ ∈ idealPartitionTuples I, d μ = c I μ := fun I hI μ hμ ↦ by
    have hmem : ∃ J ∈ S, μ ∈ idealPartitionTuples J := ⟨I, hI, hμ⟩
    have hJ : hmem.choose = I := by_contra fun hne ↦
      Finset.disjoint_left.mp (disjoint_idealPartitionTuples_of_ne hne) hmem.choose_spec.2 hμ
    simp only [d, dite_eq_left, hmem, hJ]
  have hL : ∀ i ∈ F, ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I,
        c I μ * satakeSchurProd I (A i) μ * φ i I =
      ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, d μ * satakeSchurProd I (A i) μ * φ i I :=
    fun _ _ ↦ Finset.sum_congr rfl fun I hI ↦
      Finset.sum_congr rfl fun μ hμ ↦ by rw [hd I hI μ hμ]
  have hR : ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, ‖c I μ‖ ^ 2 =
      ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, ‖d μ‖ ^ 2 :=
    Finset.sum_congr rfl fun I hI ↦ Finset.sum_congr rfl fun μ hμ ↦ by rw [hd I hI μ hμ]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hL i hi], hR]; exact h d

private theorem sum_norm_sq_bilinear_transfer
    (w : Ideal R → (HeightOneSpectrum R → YoungDiagram) → ℂ)
    (h : ∀ c : Ideal R → (HeightOneSpectrum R → YoungDiagram) → ℂ,
      ∑ i ∈ F, ‖∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I,
          c I μ * satakeSchurProd I (A i) μ * φ i I‖ ^ 2 ≤
        Δ * ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, ‖c I μ‖ ^ 2) :
    ∑ i ∈ F, ‖∑ I ∈ S, b I *
        (∑ μ ∈ idealPartitionTuples I, satakeSchurProd I (A i) μ * w I μ) * φ i I‖ ^ 2 ≤
      Δ * ∑ I ∈ S, ‖b I‖ ^ 2 * ∑ μ ∈ idealPartitionTuples I, ‖w I μ‖ ^ 2 := by
  have h1 := h fun I μ ↦ b I * w I μ
  have hL : ∀ i ∈ F, ∑ I ∈ S, b I *
        (∑ μ ∈ idealPartitionTuples I, satakeSchurProd I (A i) μ * w I μ) * φ i I =
      ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I,
        (b I * w I μ) * satakeSchurProd I (A i) μ * φ i I := fun i _ ↦
    Finset.sum_congr rfl fun I _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ ↦ by ring
  have hR : ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, ‖b I * w I μ‖ ^ 2 =
      ∑ I ∈ S, ‖b I‖ ^ 2 * ∑ μ ∈ idealPartitionTuples I, ‖w I μ‖ ^ 2 :=
    Finset.sum_congr rfl fun I _ ↦ by simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hL i hi]]; rwa [hR] at h1

/-- **Schur-factored bilinear transfer for unramified Rankin–Selberg Dirichlet coefficients**:
a uniform Schur-product bilinear $\ell^2$ bound with factor `Δ` over `F` and `S` implies
$\sum_{i \in F} \|\sum_{I \in S} b(I)\,\lambda_{A_i \times B}(I)\,\varphi(i, I)\|^2 \le
\Delta \sum_{I \in S} \|b(I)\|^2\,\mathrm{Re}\,\lambda_{B \times \overline{B}}(I)$. -/
theorem sum_norm_sq_unramifiedRankinCoeff_le_of_satakeSchurProd
    (h : ∀ c : Ideal R → (HeightOneSpectrum R → YoungDiagram) → ℂ,
      ∑ i ∈ F, ‖∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I,
          c I μ * satakeSchurProd I (A i) μ * φ i I‖ ^ 2 ≤
        Δ * ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, ‖c I μ‖ ^ 2) :
    ∑ i ∈ F, ‖∑ I ∈ S, b I * unramifiedRankinCoeff (A i) B I * φ i I‖ ^ 2 ≤
      Δ * ∑ I ∈ S, ‖b I‖ ^ 2 * (unramifiedRankinCoeff B (fun p j ↦ star (B p j)) I).re := by
  simpa only [← unramifiedRankinCoeff_eq_sum_schur,
    ← unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq] using
    sum_norm_sq_bilinear_transfer F A S b φ (fun I μ ↦ satakeSchurProd I B μ) h

/-- **Schur-factored bilinear transfer for unramified Rankin–Selberg Möbius coefficients**:
a uniform Schur-product bilinear $\ell^2$ bound with factor `Δ` over `F` and `S` implies
$\sum_{i \in F} \|\sum_{I \in S} b(I)\,\mu_{A_i \times B}(I)\,\varphi(i, I)\|^2 \le
\Delta \sum_{I \in S} \|b(I)\|^2\,\mathrm{Re}\,\lambda_{B \times \overline{B}}(I)$. -/
theorem sum_norm_sq_unramifiedRankinMoebius_le_of_satakeSchurProd
    (h : ∀ c : Ideal R → (HeightOneSpectrum R → YoungDiagram) → ℂ,
      ∑ i ∈ F, ‖∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I,
          c I μ * satakeSchurProd I (A i) μ * φ i I‖ ^ 2 ≤
        Δ * ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, ‖c I μ‖ ^ 2) :
    ∑ i ∈ F, ‖∑ I ∈ S, b I * unramifiedRankinMoebius (A i) B I * φ i I‖ ^ 2 ≤
      Δ * ∑ I ∈ S, ‖b I‖ ^ 2 * (unramifiedRankinCoeff B (fun p j ↦ star (B p j)) I).re := by
  simpa only [← unramifiedRankinMoebius_eq_sum_schur_transpose,
    sum_satakeSchurProd_transpose_neg_norm_sq_eq] using sum_norm_sq_bilinear_transfer F A S b φ
      (fun I μ ↦ satakeSchurProd I (fun p ↦ -B p) (fun p ↦ (μ p).transpose)) h

/-- **Combined Schur-factored bilinear transfer**: a uniform Schur-product bilinear $\ell^2$ bound
with factor `Δ` over `F` and `S` simultaneously bounds the bilinear forms twisted by both
`unramifiedRankinCoeff (A i) B` and `unramifiedRankinMoebius (A i) B` against the self-dual weight
$\mathrm{Re}\,\lambda_{B \times \overline{B}}(I)$. -/
theorem sum_norm_sq_unramifiedRankin_le_of_satakeSchurProd
    (h : ∀ c : Ideal R → (HeightOneSpectrum R → YoungDiagram) → ℂ,
      ∑ i ∈ F, ‖∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I,
          c I μ * satakeSchurProd I (A i) μ * φ i I‖ ^ 2 ≤
        Δ * ∑ I ∈ S, ∑ μ ∈ idealPartitionTuples I, ‖c I μ‖ ^ 2) :
    (∑ i ∈ F, ‖∑ I ∈ S, b I * unramifiedRankinCoeff (A i) B I * φ i I‖ ^ 2 ≤
      Δ * ∑ I ∈ S, ‖b I‖ ^ 2 * (unramifiedRankinCoeff B (fun p j ↦ star (B p j)) I).re) ∧
    (∑ i ∈ F, ‖∑ I ∈ S, b I * unramifiedRankinMoebius (A i) B I * φ i I‖ ^ 2 ≤
      Δ * ∑ I ∈ S, ‖b I‖ ^ 2 * (unramifiedRankinCoeff B (fun p j ↦ star (B p j)) I).re) :=
  ⟨sum_norm_sq_unramifiedRankinCoeff_le_of_satakeSchurProd F A B S b φ h,
    sum_norm_sq_unramifiedRankinMoebius_le_of_satakeSchurProd F A B S b φ h⟩

end BilinearTransfer

/-! ### 6. Concrete Non-Vacuity Witnesses over `ℤ` -/

section IntWitnesses

private def intPrimeTwo : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(2 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by norm_num)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))
  ne_bot := by simp

private def intPrimeThree : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(3 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by norm_num)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))
  ne_bot := by simp

private lemma span_four_eq_intPrimeTwo_sq : Ideal.span {(4 : ℤ)} = intPrimeTwo.asIdeal ^ 2 := by
  change Ideal.span {(4 : ℤ)} = Ideal.span {(2 : ℤ)} ^ 2; rw [Ideal.span_singleton_pow]; norm_num

private lemma span_nine_eq_intPrimeThree_sq : Ideal.span {(9 : ℤ)} = intPrimeThree.asIdeal ^ 2 := by
  change Ideal.span {(9 : ℤ)} = Ideal.span {(3 : ℤ)} ^ 2; rw [Ideal.span_singleton_pow]; norm_num

private lemma intConstProd :
    (fun q : Fin 2 × Fin 2 ↦ (![1, (1 : ℂ)] q.1) * (![1, (1 : ℂ)] q.2)) = fun _ ↦ (1 : ℂ) := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> norm_num

private lemma unramifiedRankinMoebius_int_prime_sq (p : HeightOneSpectrum ℤ) :
    unramifiedRankinMoebius (fun _ : HeightOneSpectrum ℤ ↦ ![1, (1 : ℂ)])
      (fun _ : HeightOneSpectrum ℤ ↦ ![1, (1 : ℂ)]) (p.asIdeal ^ 2) = 6 := by
  rw [unramifiedRankinMoebius_prime_pow, intConstProd, esymm, map_sum]
  have hcard : #(powersetCard 2 (univ : Finset (Fin 2 × Fin 2))) = 6 := by decide
  have hterm : ∀ t ∈ powersetCard 2 (univ : Finset (Fin 2 × Fin 2)),
      aeval (fun _ : Fin 2 × Fin 2 ↦ (1 : ℂ))
        (∏ q ∈ t, (X q : MvPolynomial (Fin 2 × Fin 2) ℂ)) = 1 :=
    fun _ _ ↦ by rw [map_prod]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard]; norm_num

/-- Explicit evaluation of `unramifiedRankinCoeff` on `R = ℤ`, `n = n' = 2`, at `(4) = (2)^2` for
constant Satake pair `(1, 1)`: $h_2(1, 1, 1, 1) = \binom{5}{2} = 10$. -/
theorem unramifiedRankinCoeff_int_span_four :
    unramifiedRankinCoeff (fun _ : HeightOneSpectrum ℤ ↦ ![1, (1 : ℂ)])
      (fun _ : HeightOneSpectrum ℤ ↦ ![1, (1 : ℂ)]) (Ideal.span {(4 : ℤ)}) = 10 := by
  rw [span_four_eq_intPrimeTwo_sq, unramifiedRankinCoeff_prime_pow, intConstProd,
    TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
  have hcard : #(piAntidiag (univ : Finset (Fin 2 × Fin 2)) 2) = 10 := by decide
  have hterm : ∀ γ ∈ piAntidiag (univ : Finset (Fin 2 × Fin 2)) 2,
      aeval (fun _ : Fin 2 × Fin 2 ↦ (1 : ℂ))
        (∏ q, (X q : MvPolynomial (Fin 2 × Fin 2) ℂ) ^ γ q) = 1 :=
    fun _ _ ↦ by rw [map_prod]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard]; norm_num

/-- Explicit evaluation of `unramifiedRankinMoebius` on `R = ℤ`, `n = n' = 2`, at `(4) = (2)^2`
for constant Satake pair `(1, 1)`: $(-1)^2 e_2(1, 1, 1, 1) = \binom{4}{2} = 6$. -/
theorem unramifiedRankinMoebius_int_span_four :
    unramifiedRankinMoebius (fun _ : HeightOneSpectrum ℤ ↦ ![1, (1 : ℂ)])
      (fun _ : HeightOneSpectrum ℤ ↦ ![1, (1 : ℂ)]) (Ideal.span {(4 : ℤ)}) = 6 := by
  rw [span_four_eq_intPrimeTwo_sq]; exact unramifiedRankinMoebius_int_prime_sq intPrimeTwo

/-- Joint non-vacuity witness over `R = ℤ` (`n = n' = 2`) exhibiting active nonzero Rankin–Selberg
and Möbius values at `(4) = (2)^2`, coprime multiplicativity at `(36) = (4)(9)`, disjointness of
$\underline{\mu}[(4)]$ and $\underline{\mu}[(9)]$, and strict slack in the dual-partition AM–GM
inequality ($6 < 10$). -/
theorem exists_nontrivial_rankinSelbergSchur_int :
    ∃ (A B : HeightOneSpectrum ℤ → Fin 2 → ℂ) (I J : Ideal ℤ),
      I ≠ ⊥ ∧ J ≠ ⊥ ∧ I ≠ J ∧ I ⊔ J = ⊤ ∧
      Disjoint (idealPartitionTuples I) (idealPartitionTuples J) ∧
      unramifiedRankinCoeff A B I = 10 ∧
      unramifiedRankinMoebius A B I = 6 ∧
      unramifiedRankinMoebius A B (I * J) = 36 ∧
      ‖unramifiedRankinMoebius A B I‖ <
        ((unramifiedRankinCoeff A (fun p j ↦ star (A p j)) I).re +
          (unramifiedRankinCoeff B (fun p j ↦ star (B p j)) I).re) / 2 := by
  let A : HeightOneSpectrum ℤ → Fin 2 → ℂ := fun _ ↦ ![1, 1]
  have hne : Ideal.span {(4 : ℤ)} ≠ Ideal.span {(9 : ℤ)} := fun h ↦ by
    have h4 : (4 : ℤ) ∈ Ideal.span {(9 : ℤ)} := h ▸ Ideal.mem_span_singleton_self (4 : ℤ)
    rw [Ideal.mem_span_singleton] at h4; obtain ⟨c, hc⟩ := h4; omega
  have hcop : Ideal.span {(4 : ℤ)} ⊔ Ideal.span {(9 : ℤ)} = ⊤ := by
    rw [span_four_eq_intPrimeTwo_sq, span_nine_eq_intPrimeThree_sq]
    refine (intPrimeTwo.isCoprime_pow_of_ne intPrimeThree (fun h ↦ ?_) 2 2).sup_eq
    have h2mem : (2 : ℤ) ∈ intPrimeTwo.asIdeal := Ideal.mem_span_singleton_self (2 : ℤ)
    have h2 : (2 : ℤ) ∈ intPrimeThree.asIdeal := (congrArg HeightOneSpectrum.asIdeal h) ▸ h2mem
    change (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} at h2
    rw [Ideal.mem_span_singleton] at h2; obtain ⟨c, hc⟩ := h2; omega
  refine ⟨A, A, Ideal.span {(4 : ℤ)}, Ideal.span {(9 : ℤ)}, by simp, by simp, hne, hcop,
    disjoint_idealPartitionTuples_of_ne hne, unramifiedRankinCoeff_int_span_four,
    unramifiedRankinMoebius_int_span_four, ?_, ?_⟩
  · rw [unramifiedRankinMoebius_mul_of_isCoprime A A hcop, unramifiedRankinMoebius_int_span_four,
      span_nine_eq_intPrimeThree_sq, unramifiedRankinMoebius_int_prime_sq]; norm_num
  · have hstar : (fun p : HeightOneSpectrum ℤ ↦ fun j : Fin 2 ↦ star (A p j)) = A := by
      ext p j; fin_cases j <;> simp [A]
    rw [hstar, unramifiedRankinCoeff_int_span_four, unramifiedRankinMoebius_int_span_four]; norm_num

end IntWitnesses

end AutomorphicForm
