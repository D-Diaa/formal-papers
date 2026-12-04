module

public import PaperLib.RepresentationTheory.JacquetShalikaSatakeBounds.UnitarySatakeBound
public import Mathlib.Analysis.Complex.Order
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial

/-!
# Partial Rankin--Selberg Euler Products and Log-Dirichlet Series

This module constructs unramified partial Rankin--Selberg Dirichlet series and Euler products over
a number field `F`, together with the Cauchy--Schwarz bounds for their local and global
logarithmic expansions:

1. **Prime-ideal Schur factorization**: Dedekind-domain prime multiplicities `idealPrimeOrd`, prime
   supports `idealPrimeSupport`, prime-indexed Young diagram families `idealPrimePartitions`,
   `idealSatakeSchurProd`, and `unramifiedRSCoeff`, yielding the Cauchy Schur expansion
   `unramifiedRSCoeff_eq_sum_schur` and self-dual nonnegativity
   `unramifiedRSCoeff_self_star_nonneg`.
2. **Global `TauCeti.EulerProductData` and local Euler factors**: `unramifiedRankinBaseData`,
   `unramifiedRankinEulerData`, `partialRankinDirichlet`, `localRankinEulerFactor`, and
   `partialRankinEulerProd`, with local series identity `hasSum_hsymm_mul_pow_complex` and
   `eulerFactor_unramifiedRankinEulerData_eq`.
3. **Power-sum traces and log-Dirichlet series**: `satakePowerSum`, `localRankinLogTerm`,
   `exp_tsum_localRankinLogTerm_eq`, self-dual positivity `real_log_norm_localRSFactor`, global
   log terms `globalRankinLogTerm` and `globalSelfLogRealTerm`, convergence for $\mathrm{Re}(s) > 2$
   under $\|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$, and Cauchy--Schwarz comparison
   `tsum_norm_globalRankinLogTerm_sq_le`.

## Scope notes

Self-contained under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Upstream
`PaperLib.NumberTheory.AutomorphicForm.RankinSelbergSchur` does not currently build on `v4.36.0`,
so the needed Dedekind-domain prime multiplicity and unramified Rankin--Selberg Schur coefficient
definitions are provided locally inside `namespace JacquetShalika`.
-/

public section

namespace JacquetShalika

open Complex Finset Filter IsDedekindDomain MvPolynomial NumberField
open scoped BigOperators ComplexOrder NNReal Topology nonZeroDivisors

/-! ### Section 1: Prime-Ideal Schur Factorization and Rankin--Selberg Euler Data -/

section PrimeFactorizationSchur

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Multiplicity $\mathrm{ord}_{\mathfrak{p}}(I)$ of a height-one prime ideal `p` in an ideal `I`
of a Dedekind domain `R`, equal to `0` when `I = ⊥` or `I = ⊤`. -/
noncomputable def idealPrimeOrd (I : Ideal R) (p : HeightOneSpectrum R) : ℕ :=
  Multiset.count p.asIdeal (UniqueFactorizationMonoid.normalizedFactors I)

lemma idealPrimeOrd_def (I : Ideal R) (p : HeightOneSpectrum R) :
    idealPrimeOrd I p =
      Multiset.count p.asIdeal (UniqueFactorizationMonoid.normalizedFactors I) := (rfl)

/-- Vanishing of `idealPrimeOrd` at the zero ideal `⊥`. -/
@[simp, grind =]
theorem idealPrimeOrd_bot (p : HeightOneSpectrum R) : idealPrimeOrd (⊥ : Ideal R) p = 0 := by
  rw [idealPrimeOrd, ← Submodule.zero_eq_bot, UniqueFactorizationMonoid.normalizedFactors_zero,
    Multiset.count_zero]

/-- Vanishing of `idealPrimeOrd` at the unit ideal `⊤`. -/
@[simp, grind =]
theorem idealPrimeOrd_top (p : HeightOneSpectrum R) : idealPrimeOrd (⊤ : Ideal R) p = 0 := by
  rw [idealPrimeOrd, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one,
    Multiset.count_zero]

/-- Multiplicativity of `JacquetShalika.idealPrimeOrd` on nonzero ideals. -/
theorem idealPrimeOrd_mul {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (p : HeightOneSpectrum R) :
    idealPrimeOrd (I * J) p = idealPrimeOrd I p + idealPrimeOrd J p := by
  rw [idealPrimeOrd, UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.count_add,
    ← idealPrimeOrd, ← idealPrimeOrd]

/-- Prime ideal evaluation of `idealPrimeOrd`. -/
@[simp, grind =]
theorem idealPrimeOrd_prime [DecidableEq (HeightOneSpectrum R)] (p q : HeightOneSpectrum R) :
    idealPrimeOrd p.asIdeal q = if q = p then 1 else 0 := by
  rw [idealPrimeOrd, UniqueFactorizationMonoid.normalizedFactors_irreducible p.irreducible,
    _root_.normalize_eq, Multiset.count_singleton]
  exact if_congr HeightOneSpectrum.ext_iff.symm rfl rfl

/-- Prime-power evaluation of `idealPrimeOrd`. -/
@[simp, grind =]
theorem idealPrimeOrd_prime_pow [DecidableEq (HeightOneSpectrum R)] (p q : HeightOneSpectrum R)
    (k : ℕ) : idealPrimeOrd (p.asIdeal ^ k) q = if q = p then k else 0 := by
  rw [idealPrimeOrd, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
    ← idealPrimeOrd, idealPrimeOrd_prime]
  by_cases h : q = p <;> simp only [h, ↓reduceIte, mul_one, mul_zero]

/-- Finite support of height-one prime ideals dividing a Dedekind-domain ideal `I` with positive
multiplicity (`∅` when `I = ⊥` or `I = ⊤`). -/
noncomputable def idealPrimeSupport (I : Ideal R) : Finset (HeightOneSpectrum R) :=
  @Multiset.toFinset _ (Classical.decEq _)
    ((UniqueFactorizationMonoid.normalizedFactors I).attach.map fun P ↦
      HeightOneSpectrum.ofPrime (UniqueFactorizationMonoid.prime_of_normalized_factor P.1 P.2))

lemma idealPrimeSupport_def (I : Ideal R) :
    idealPrimeSupport I =
      @Multiset.toFinset _ (Classical.decEq _)
        ((UniqueFactorizationMonoid.normalizedFactors I).attach.map fun P ↦
          HeightOneSpectrum.ofPrime
            (UniqueFactorizationMonoid.prime_of_normalized_factor P.1 P.2)) := (rfl)

/-- Membership in `idealPrimeSupport I` iff `idealPrimeOrd I p ≠ 0`. -/
@[simp, grind =]
theorem mem_idealPrimeSupport_iff (I : Ideal R) (p : HeightOneSpectrum R) :
    p ∈ idealPrimeSupport I ↔ idealPrimeOrd I p ≠ 0 := by
  rw [idealPrimeSupport, @Multiset.mem_toFinset _ (Classical.decEq _), Multiset.mem_map,
    idealPrimeOrd, Multiset.count_ne_zero]
  refine ⟨?_, fun hp ↦ ⟨⟨p.asIdeal, hp⟩, Multiset.mem_attach _ _,
    HeightOneSpectrum.ofPrime_prime p⟩⟩
  rintro ⟨⟨P, hP⟩, _, rfl⟩
  simpa [HeightOneSpectrum.ofPrime_asIdeal] using hP

/-- For nonzero `I`, `p ∈ idealPrimeSupport I` iff `I ≤ p.asIdeal`. -/
theorem mem_idealPrimeSupport_iff_le {I : Ideal R} (hI : I ≠ ⊥) (p : HeightOneSpectrum R) :
    p ∈ idealPrimeSupport I ↔ I ≤ p.asIdeal := by
  rw [mem_idealPrimeSupport_iff, idealPrimeOrd, Multiset.count_ne_zero,
    Ideal.mem_normalizedFactors_iff hI]
  exact ⟨And.right, fun h ↦ ⟨p.isPrime, h⟩⟩

/-- Empty prime support at `⊥`. -/
@[simp, grind =]
theorem idealPrimeSupport_bot : idealPrimeSupport (⊥ : Ideal R) = ∅ := by ext p; simp

/-- Empty prime support at `⊤`. -/
@[simp, grind =]
theorem idealPrimeSupport_top : idealPrimeSupport (⊤ : Ideal R) = ∅ := by ext p; simp

/-- Union law for `idealPrimeSupport` on products of nonzero ideals. -/
theorem idealPrimeSupport_mul [DecidableEq (HeightOneSpectrum R)] {I J : Ideal R}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealPrimeSupport (I * J) = idealPrimeSupport I ∪ idealPrimeSupport J := by
  ext p
  simp only [mem_idealPrimeSupport_iff, idealPrimeOrd_mul hI hJ, Finset.mem_union, ne_eq,
    Nat.add_eq_zero_iff]
  tauto

/-- Singleton prime support of a nontrivial prime power `p.asIdeal ^ k`. -/
theorem idealPrimeSupport_prime_pow (p : HeightOneSpectrum R) {k : ℕ} (hk : k ≠ 0) :
    idealPrimeSupport (p.asIdeal ^ k) = {p} := by
  classical
  ext q
  simp [hk]

/-- Coprime ideals have disjoint `idealPrimeSupport`. -/
theorem disjoint_idealPrimeSupport_of_isRelPrime {I J : Ideal R} (hIJ : IsRelPrime I J) :
    Disjoint (idealPrimeSupport I) (idealPrimeSupport J) := by
  rw [Finset.disjoint_left]
  intro p hpI hpJ
  rcases eq_or_ne I ⊥ with rfl | hI; · simp at hpI
  rcases eq_or_ne J ⊥ with rfl | hJ; · simp at hpJ
  exact (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hI).mp hIJ
    (Ideal.dvd_iff_le.mpr ((mem_idealPrimeSupport_iff_le hI p).mp hpI))
    (Ideal.dvd_iff_le.mpr ((mem_idealPrimeSupport_iff_le hJ p).mp hpJ))
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp p.irreducible)

/-- Unique prime-power factorization of any nonzero ideal `I` over `idealPrimeSupport I`. -/
theorem prod_idealPrimeSupport_pow_idealPrimeOrd {I : Ideal R} (hI : I ≠ ⊥) :
    ∏ p ∈ idealPrimeSupport I, p.asIdeal ^ idealPrimeOrd I p = I := by
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal (R := R)) :=
    HeightOneSpectrum.asIdeal_injective
  have hmap : (idealPrimeSupport I).map ⟨_, hinj⟩ =
      (UniqueFactorizationMonoid.normalizedFactors I).toFinset := by
    ext P
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_idealPrimeSupport_iff,
      idealPrimeOrd, Multiset.count_ne_zero, Multiset.mem_toFinset]
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hP ↦ ⟨HeightOneSpectrum.ofPrime
      (UniqueFactorizationMonoid.prime_of_normalized_factor P hP), by simpa using hP, rfl⟩⟩
  calc ∏ p ∈ idealPrimeSupport I, p.asIdeal ^ idealPrimeOrd I p
      = ∏ P ∈ (idealPrimeSupport I).map ⟨_, hinj⟩,
          P ^ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) := by
        rw [Finset.prod_map]; rfl
    _ = (UniqueFactorizationMonoid.normalizedFactors I).prod := by
        rw [hmap, ← Finset.prod_multiset_count]
    _ = I := Ideal.prod_normalizedFactors_eq_self hI

/-- Two nonzero ideals with equal prime multiplicities are equal. -/
theorem eq_of_idealPrimeOrd_eq {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ p, idealPrimeOrd I p = idealPrimeOrd J p) : I = J := by
  have hsupp : idealPrimeSupport I = idealPrimeSupport J := by ext p; simp [h p]
  rw [← prod_idealPrimeSupport_pow_idealPrimeOrd hI,
    ← prod_idealPrimeSupport_pow_idealPrimeOrd hJ, hsupp]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [h p]

private lemma youngDiagram_card_eq_zero_iff {μ : YoungDiagram} : μ.card = 0 ↔ μ = ⊥ := by
  rw [YoungDiagram.card, Finset.card_eq_zero, YoungDiagram.ext_iff, YoungDiagram.cells_bot]

private noncomputable def extBot (I : Ideal R)
    (g : (p : HeightOneSpectrum R) → p ∈ idealPrimeSupport I → YoungDiagram)
    (p : HeightOneSpectrum R) : YoungDiagram :=
  @dite _ (p ∈ idealPrimeSupport I) (Classical.dec _) (fun hp ↦ g p hp) (fun _ ↦ ⊥)

private lemma extBot_of_mem {I : Ideal R}
    (g : (p : HeightOneSpectrum R) → p ∈ idealPrimeSupport I → YoungDiagram)
    {p : HeightOneSpectrum R} (hp : p ∈ idealPrimeSupport I) : extBot I g p = g p hp := by
  unfold extBot; split_ifs; rfl

private lemma extBot_of_notMem {I : Ideal R}
    (g : (p : HeightOneSpectrum R) → p ∈ idealPrimeSupport I → YoungDiagram)
    {p : HeightOneSpectrum R} (hp : p ∉ idealPrimeSupport I) : extBot I g p = ⊥ := by
  unfold extBot; split_ifs; rfl

private lemma extBot_injective (I : Ideal R) : Function.Injective (extBot I) :=
  fun g₁ g₂ h ↦ funext fun p ↦ funext fun hp ↦ by
    have hp_eq := congrFun h p; rwa [extBot_of_mem g₁ hp, extBot_of_mem g₂ hp] at hp_eq

/-- Finite set of prime-indexed Young diagram families matching the multiplicities of `I`. -/
noncomputable def idealPrimePartitions (I : Ideal R) :
    Finset (HeightOneSpectrum R → YoungDiagram) :=
  @ite _ (I = ⊥) (Classical.dec _) ∅
    ((@Finset.pi _ _ (Classical.decEq _) (idealPrimeSupport I) fun p ↦
      partitionYoungDiagrams (idealPrimeOrd I p)).map ⟨extBot I, extBot_injective I⟩)

/-- Empty partition-tuple set at `⊥`. -/
@[simp, grind =]
theorem idealPrimePartitions_bot : idealPrimePartitions (⊥ : Ideal R) = ∅ := by
  simp [idealPrimePartitions]

/-- Membership characterization for `idealPrimePartitions I` when `I ≠ ⊥`. -/
theorem mem_idealPrimePartitions_iff {I : Ideal R} (hI : I ≠ ⊥)
    (μ : HeightOneSpectrum R → YoungDiagram) :
    μ ∈ idealPrimePartitions I ↔ ∀ p, (μ p).card = idealPrimeOrd I p := by
  rw [idealPrimePartitions]
  split_ifs with hbot; · exact absurd hbot hI
  simp only [Finset.mem_map, @Finset.mem_pi _ _ (Classical.decEq _), mem_partitionYoungDiagrams_iff,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨g, hg, rfl⟩ p
    by_cases hp : p ∈ idealPrimeSupport I
    · rw [extBot_of_mem g hp]; exact hg p hp
    · rw [extBot_of_notMem g hp, youngDiagram_card_eq_zero_iff.mpr rfl]
      exact (not_ne_iff.mp (mt (mem_idealPrimeSupport_iff I p).mpr hp)).symm
  · intro hμ
    refine ⟨fun p _ ↦ μ p, fun p _ ↦ hμ p, funext fun p ↦ ?_⟩
    by_cases hp : p ∈ idealPrimeSupport I
    · exact extBot_of_mem _ hp
    · rw [extBot_of_notMem _ hp]
      have hp0 : idealPrimeOrd I p = 0 := not_ne_iff.mp (mt (mem_idealPrimeSupport_iff I p).mpr hp)
      exact (youngDiagram_card_eq_zero_iff.mp ((hμ p).trans hp0)).symm

private lemma prod_sum_partitionYoungDiagrams_eq_sum_idealPrimePartitions {I : Ideal R} (hI : I ≠ ⊥)
    {M : Type*} [CommSemiring M] (F : HeightOneSpectrum R → YoungDiagram → M) :
    ∏ p ∈ idealPrimeSupport I, (∑ ν ∈ partitionYoungDiagrams (idealPrimeOrd I p), F p ν) =
      ∑ μ ∈ idealPrimePartitions I, ∏ p ∈ idealPrimeSupport I, F p (μ p) := by
  rw [@Finset.prod_sum _ _ _ (Classical.decEq _), idealPrimePartitions]
  split_ifs with hbot; · exact absurd hbot hI
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [← Finset.prod_attach (idealPrimeSupport I) (fun p ↦ F p (extBot I g p))]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [extBot_of_mem g x.2]

/-- Finite Euler product $\prod_{\mathfrak{p} \mid I} s_{\mu(\mathfrak{p})}(A(\mathfrak{p}))$ of
local Schur polynomial evaluations along `idealPrimeSupport I`. -/
noncomputable def idealSatakeSchurProd {n : ℕ} (I : Ideal R) (A : HeightOneSpectrum R → Fin n → ℂ)
    (μ : HeightOneSpectrum R → YoungDiagram) : ℂ :=
  ∏ p ∈ idealPrimeSupport I, satakeSchurEval n (A p) (μ p)

lemma idealSatakeSchurProd_def {n : ℕ} (I : Ideal R) (A : HeightOneSpectrum R → Fin n → ℂ)
    (μ : HeightOneSpectrum R → YoungDiagram) :
    idealSatakeSchurProd I A μ = ∏ p ∈ idealPrimeSupport I, satakeSchurEval n (A p) (μ p) := (rfl)

/-- Normalization of `idealSatakeSchurProd` at the unit ideal `⊤`. -/
@[simp, grind =]
theorem idealSatakeSchurProd_top {n : ℕ} (A : HeightOneSpectrum R → Fin n → ℂ)
    (μ : HeightOneSpectrum R → YoungDiagram) : idealSatakeSchurProd (⊤ : Ideal R) A μ = 1 := by
  simp [idealSatakeSchurProd]

/-- Conjugation compatibility of `idealSatakeSchurProd`. -/
theorem idealSatakeSchurProd_star {n : ℕ} (I : Ideal R) (A : HeightOneSpectrum R → Fin n → ℂ)
    (μ : HeightOneSpectrum R → YoungDiagram) :
    idealSatakeSchurProd I (fun p j ↦ star (A p j)) μ = star (idealSatakeSchurProd I A μ) := by
  simp only [idealSatakeSchurProd, satakeSchurEval_star, star_prod]

private lemma prod_idealPrimeSupport_mul_of_isRelPrime {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hIJ : IsRelPrime I J) (f : HeightOneSpectrum R → ℕ → ℂ) :
    ∏ p ∈ idealPrimeSupport (I * J), f p (idealPrimeOrd (I * J) p) =
      (∏ p ∈ idealPrimeSupport I, f p (idealPrimeOrd I p)) *
        ∏ p ∈ idealPrimeSupport J, f p (idealPrimeOrd J p) := by
  classical
  have hdisj := disjoint_idealPrimeSupport_of_isRelPrime hIJ
  rw [idealPrimeSupport_mul hI hJ, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpJ : idealPrimeOrd J p = 0 := not_ne_iff.mp
      (mt (mem_idealPrimeSupport_iff J p).mpr (Finset.disjoint_left.mp hdisj hp))
    rw [idealPrimeOrd_mul hI hJ, hpJ, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpI : idealPrimeOrd I p = 0 := not_ne_iff.mp
      (mt (mem_idealPrimeSupport_iff I p).mpr (Finset.disjoint_right.mp hdisj hp))
    rw [idealPrimeOrd_mul hI hJ, hpI, zero_add]

/-- Unramified Rankin--Selberg Dirichlet coefficient $\lambda_{A \times B}(I)$ over a Dedekind
domain `R`. -/
noncomputable def unramifiedRSCoeff {n₁ n₂ : ℕ} (A : HeightOneSpectrum R → Fin n₁ → ℂ)
    (B : HeightOneSpectrum R → Fin n₂ → ℂ) (I : Ideal R) : ℂ :=
  @ite _ (I = ⊥) (Classical.dec _) 0
    (∏ p ∈ idealPrimeSupport I,
      aeval (fun q : Fin n₁ × Fin n₂ ↦ A p q.1 * B p q.2)
        (hsymm (Fin n₁ × Fin n₂) ℂ (idealPrimeOrd I p)))

section PairCoeff

variable {n₁ n₂ : ℕ} (A : HeightOneSpectrum R → Fin n₁ → ℂ)
  (B : HeightOneSpectrum R → Fin n₂ → ℂ)

/-- Explicit Euler-coefficient formula for `unramifiedRSCoeff` on nonzero ideals `I ≠ ⊥`. -/
theorem unramifiedRSCoeff_of_ne_bot {I : Ideal R} (hI : I ≠ ⊥) :
    unramifiedRSCoeff A B I = ∏ p ∈ idealPrimeSupport I,
      aeval (fun q : Fin n₁ × Fin n₂ ↦ A p q.1 * B p q.2)
        (hsymm (Fin n₁ × Fin n₂) ℂ (idealPrimeOrd I p)) := by
  rw [unramifiedRSCoeff]; split_ifs with h; · exact absurd h hI
  rfl

/-- Vanishing of `unramifiedRSCoeff` at `⊥`. -/
@[simp, grind =]
theorem unramifiedRSCoeff_bot : unramifiedRSCoeff A B (⊥ : Ideal R) = 0 := by
  simp [unramifiedRSCoeff]

/-- Normalization `unramifiedRSCoeff A B ⊤ = 1` at the unit ideal. -/
@[simp, grind =]
theorem unramifiedRSCoeff_top : unramifiedRSCoeff A B (⊤ : Ideal R) = 1 := by
  rw [unramifiedRSCoeff_of_ne_bot A B top_ne_bot, idealPrimeSupport_top, Finset.prod_empty]

/-- Prime-power evaluation $\lambda_{A \times B}(\mathfrak{p}^k) =
h_k(A(\mathfrak{p}) \otimes B(\mathfrak{p}))$. -/
theorem unramifiedRSCoeff_prime_pow (p : HeightOneSpectrum R) (k : ℕ) :
    unramifiedRSCoeff A B (p.asIdeal ^ k) =
      aeval (fun q : Fin n₁ × Fin n₂ ↦ A p q.1 * B p q.2) (hsymm (Fin n₁ × Fin n₂) ℂ k) := by
  classical
  rcases eq_or_ne k 0 with rfl | hk; · simp [Ideal.one_eq_top]
  rw [unramifiedRSCoeff_of_ne_bot A B (pow_ne_zero k p.ne_bot),
    idealPrimeSupport_prime_pow p hk, Finset.prod_singleton]
  simp

/-- Global Cauchy--Schur expansion $\lambda_{A \times B}(I) =
\sum_{\mu \in \mathcal{P}(I)} S_I(A; \mu) S_I(B; \mu)$. -/
theorem unramifiedRSCoeff_eq_sum_schur (I : Ideal R) :
    unramifiedRSCoeff A B I =
      ∑ μ ∈ idealPrimePartitions I, idealSatakeSchurProd I A μ * idealSatakeSchurProd I B μ := by
  rcases eq_or_ne I ⊥ with rfl | hI; · simp
  rw [unramifiedRSCoeff_of_ne_bot A B hI]
  calc ∏ p ∈ idealPrimeSupport I, aeval (fun q : Fin n₁ × Fin n₂ ↦ A p q.1 * B p q.2)
          (hsymm (Fin n₁ × Fin n₂) ℂ (idealPrimeOrd I p))
      = ∏ p ∈ idealPrimeSupport I, ∑ ν ∈ partitionYoungDiagrams (idealPrimeOrd I p),
          satakeSchurEval n₁ (A p) ν * satakeSchurEval n₂ (B p) ν :=
        Finset.prod_congr rfl fun p _ ↦ (sum_satakeSchurEval_mul_eq_hsymm ..).symm
    _ = ∑ μ ∈ idealPrimePartitions I,
          ∏ p ∈ idealPrimeSupport I,
            satakeSchurEval n₁ (A p) (μ p) * satakeSchurEval n₂ (B p) (μ p) :=
        prod_sum_partitionYoungDiagrams_eq_sum_idealPrimePartitions hI _
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; rfl

/-- Coprime multiplicativity of `unramifiedRSCoeff`. -/
theorem unramifiedRSCoeff_mul_of_isRelPrime {I J : Ideal R} (hIJ : IsRelPrime I J) :
    unramifiedRSCoeff A B (I * J) =
      unramifiedRSCoeff A B I * unramifiedRSCoeff A B J := by
  rcases eq_or_ne I ⊥ with rfl | hI; · simp
  rcases eq_or_ne J ⊥ with rfl | hJ; · simp
  rw [unramifiedRSCoeff_of_ne_bot A B (mul_ne_zero hI hJ),
    unramifiedRSCoeff_of_ne_bot A B hI, unramifiedRSCoeff_of_ne_bot A B hJ]
  exact prod_idealPrimeSupport_mul_of_isRelPrime hI hJ hIJ
    (fun p k ↦ aeval (fun q : Fin n₁ × Fin n₂ ↦ A p q.1 * B p q.2)
      (hsymm (Fin n₁ × Fin n₂) ℂ k))

end PairCoeff

/-- Self-dual sum-of-squares expansion $\lambda_{A \times \overline{A}}(I) =
\sum_{\mu \in \mathcal{P}(I)} \|S_I(A; \mu)\|^2$. -/
theorem unramifiedRSCoeff_self_star_eq_sum_norm_sq {n : ℕ}
    (A : HeightOneSpectrum R → Fin n → ℂ) (I : Ideal R) :
    unramifiedRSCoeff A (fun p j ↦ star (A p j)) I =
      ((∑ μ ∈ idealPrimePartitions I, ‖idealSatakeSchurProd I A μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [unramifiedRSCoeff_eq_sum_schur, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [idealSatakeSchurProd_star, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Nonnegativity $\lambda_{A \times \overline{A}}(I) \ge 0$ in `ComplexOrder`. -/
theorem unramifiedRSCoeff_self_star_nonneg {n : ℕ}
    (A : HeightOneSpectrum R → Fin n → ℂ) (I : Ideal R) :
    0 ≤ unramifiedRSCoeff A (fun p j ↦ star (A p j)) I := by
  rw [unramifiedRSCoeff_self_star_eq_sum_norm_sq, Complex.zero_le_real]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Discrete Cauchy--Schwarz bound $|\lambda_{A \times B}(I)|^2 \le
\lambda_{A \times \overline{A}}(I) \lambda_{B \times \overline{B}}(I)$. -/
theorem norm_unramifiedRSCoeff_sq_le {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum R → Fin n₁ → ℂ) (B : HeightOneSpectrum R → Fin n₂ → ℂ) (I : Ideal R) :
    ‖unramifiedRSCoeff A B I‖ ^ 2 ≤
      (unramifiedRSCoeff A (fun p j ↦ star (A p j)) I).re *
        (unramifiedRSCoeff B (fun p j ↦ star (B p j)) I).re := by
  rw [unramifiedRSCoeff_eq_sum_schur, unramifiedRSCoeff_self_star_eq_sum_norm_sq,
    unramifiedRSCoeff_self_star_eq_sum_norm_sq, Complex.ofReal_re, Complex.ofReal_re]
  have htri : ‖∑ μ ∈ idealPrimePartitions I,
    idealSatakeSchurProd I A μ * idealSatakeSchurProd I B μ‖ ≤
      ∑ μ ∈ idealPrimePartitions I, ‖idealSatakeSchurProd I A μ‖ * ‖idealSatakeSchurProd I B μ‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul])
  calc ‖∑ μ ∈ idealPrimePartitions I, idealSatakeSchurProd I A μ * idealSatakeSchurProd I B μ‖ ^ 2
      ≤ (∑ μ ∈ idealPrimePartitions I,
        ‖idealSatakeSchurProd I A μ‖ * ‖idealSatakeSchurProd I B μ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ μ ∈ idealPrimePartitions I, ‖idealSatakeSchurProd I A μ‖ ^ 2) *
          (∑ μ ∈ idealPrimePartitions I, ‖idealSatakeSchurProd I B μ‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Discrete AM--GM bound $|\lambda_{A \times B}(I)| \le
\frac{1}{2}(\lambda_{A \times \overline{A}}(I) + \lambda_{B \times \overline{B}}(I))$. -/
theorem norm_unramifiedRSCoeff_le_amgm {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum R → Fin n₁ → ℂ) (B : HeightOneSpectrum R → Fin n₂ → ℂ) (I : Ideal R) :
    ‖unramifiedRSCoeff A B I‖ ≤
      (1 / 2 : ℝ) *
        ((unramifiedRSCoeff A (fun p j ↦ star (A p j)) I).re +
          (unramifiedRSCoeff B (fun p j ↦ star (B p j)) I).re) := by
  have hsq := norm_unramifiedRSCoeff_sq_le A B I
  have ha : 0 ≤ (unramifiedRSCoeff A (fun p j ↦ star (A p j)) I).re := by
    simpa using (Complex.le_def.mp (unramifiedRSCoeff_self_star_nonneg A I)).1
  have hb : 0 ≤ (unramifiedRSCoeff B (fun p j ↦ star (B p j)) I).re := by
    simpa using (Complex.le_def.mp (unramifiedRSCoeff_self_star_nonneg B I)).1
  nlinarith [sq_nonneg ((unramifiedRSCoeff A (fun p j ↦ star (A p j)) I).re -
    (unramifiedRSCoeff B (fun p j ↦ star (B p j)) I).re),
    norm_nonneg (unramifiedRSCoeff A B I)]

end PrimeFactorizationSchur

/-! ### Section 2: Global Rankin--Selberg Euler Product Data -/

section GlobalEulerData

variable (F : Type*) [Field F] [NumberField F]

/-- Unramified global Rankin--Selberg `TauCeti.EulerProductData` over `F`. -/
noncomputable def unramifiedRankinBaseData {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ) : TauCeti.EulerProductData F where
  toIdealArithmeticFunction I := unramifiedRSCoeff A B I.1
  isMultiplicative :=
    { map_one := by
        change unramifiedRSCoeff A B (1 : Ideal (𝓞 F)) = 1
        rw [Ideal.one_eq_top]
        exact unramifiedRSCoeff_top A B
      map_mul_of_isRelPrime := fun {I J} hIJ ↦ by
        change unramifiedRSCoeff A B (I.1 * J.1) =
          unramifiedRSCoeff A B I.1 * unramifiedRSCoeff A B J.1
        exact unramifiedRSCoeff_mul_of_isRelPrime A B hIJ }

lemma unramifiedRankinBaseData_apply {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ) (I : (Ideal (𝓞 F))⁰) :
    unramifiedRankinBaseData F A B I = unramifiedRSCoeff A B I.1 := (rfl)

/-- Partial unramified Rankin--Selberg `TauCeti.EulerProductData` away from `S`. -/
noncomputable def unramifiedRankinEulerData {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : TauCeti.EulerProductData F :=
  (unramifiedRankinBaseData F A B).restrictAway (S : Set (HeightOneSpectrum (𝓞 F)))

lemma unramifiedRankinEulerData_def {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    unramifiedRankinEulerData F A B S =
      (unramifiedRankinBaseData F A B).restrictAway (S : Set (HeightOneSpectrum (𝓞 F))) := (rfl)

/-- Evaluation of `unramifiedRankinEulerData` at an integral ideal `I`. -/
theorem unramifiedRankinEulerData_apply {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (I : (Ideal (𝓞 F))⁰) :
    unramifiedRankinEulerData F A B S I =
      @ite _ (Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F))))
        (Classical.dec _) (unramifiedRSCoeff A B I.1) 0 := by
  classical
  rw [unramifiedRankinEulerData_def, TauCeti.EulerProductData.restrictAway_apply,
    unramifiedRankinBaseData_apply]

/-- Nonnegativity of self-dual partial Rankin--Selberg Euler data at each nonzero ideal. -/
theorem unramifiedRankinEulerData_self_star_nonneg {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (I : (Ideal (𝓞 F))⁰) :
    0 ≤ unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S I := by
  rw [unramifiedRankinEulerData_apply]
  split_ifs
  · exact unramifiedRSCoeff_self_star_nonneg A I.1
  · exact le_rfl

/-- Nonnegativity of the rational-integer norm coefficients `TauCeti.normCoeff` of self-dual
partial Rankin--Selberg Euler data. -/
theorem normCoeff_unramifiedRankinEulerData_self_star_nonneg {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∀ m : ℕ, 0 ≤ TauCeti.normCoeff F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction m := by
  intro m
  rw [TauCeti.normCoeff_eq_sum_normFiber]
  exact Finset.sum_nonneg fun I _ ↦ unramifiedRankinEulerData_self_star_nonneg F A S I

/-- Partial Rankin--Selberg Dirichlet series $L^S_{\mathrm{Dir}}(s, A \times B)$. -/
noncomputable def partialRankinDirichlet {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  LSeries (TauCeti.normCoeff F (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction) s

lemma partialRankinDirichlet_def {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    partialRankinDirichlet F A B S s =
      LSeries (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction) s := (rfl)

/-- Local Rankin--Selberg Euler factor $\prod_{i, j} (1 - \alpha_i \beta_j z)^{-1}$. -/
noncomputable def localRankinEulerFactor {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ)
    (β : Fin n₂ → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin n₁, ∏ j : Fin n₂, (1 - α i * β j * z)⁻¹

lemma localRankinEulerFactor_def {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ) (z : ℂ) :
    localRankinEulerFactor α β z = ∏ i : Fin n₁, ∏ j : Fin n₂, (1 - α i * β j * z)⁻¹ := by
  rfl

@[simp, grind =]
lemma localRankinEulerFactor_zero {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ) :
    localRankinEulerFactor α β 0 = 1 := by
  simp [localRankinEulerFactor_def]

@[grind =]
lemma localRankinEulerFactor_self_star {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    localRankinEulerFactor α (fun j ↦ star (α j)) z = localRSFactor α z := by
  rw [localRankinEulerFactor_def, localRSFactor_def]

/-- Partial unramified Rankin--Selberg Euler product away from `S`. -/
noncomputable def partialRankinEulerProd {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  ∏' p : HeightOneSpectrum (𝓞 F),
    @ite _ (p ∈ S) (Classical.dec _) 1
      (localRankinEulerFactor (A p) (B p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))

lemma partialRankinEulerProd_def {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    partialRankinEulerProd F A B S s =
      ∏' p : HeightOneSpectrum (𝓞 F),
        @ite _ (p ∈ S) (Classical.dec _) 1
          (localRankinEulerFactor (A p) (B p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) := (rfl)

private def finSuccPiEquiv' (k : ℕ) : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun γ := (γ 0, Fin.tail γ)
  left_inv p := by ext <;> simp [Fin.tail]
  right_inv γ := by
    ext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp [Fin.tail]

private lemma summable_norm_prod_pow_fin' :
    ∀ (k : ℕ) (h : Fin k → ℝ), (∀ i, 0 ≤ h i) → (∀ i, h i < 1) →
      Summable (fun γ : Fin k → ℕ ↦ ∏ i : Fin k, h i ^ γ i)
  | 0, _, _, _ => (hasSum_unique _).summable
  | k + 1, h, h0, h1 => by
    have hhead : Summable (fun m : ℕ ↦ h 0 ^ m) :=
      summable_geometric_of_lt_one (h0 0) (h1 0)
    have htail : Summable (fun γ : Fin k → ℕ ↦ ∏ i : Fin k, h i.succ ^ γ i) :=
      summable_norm_prod_pow_fin' k (fun i ↦ h i.succ) (fun i ↦ h0 i.succ) (fun i ↦ h1 i.succ)
    have hprod : Summable (fun p : ℕ × (Fin k → ℕ) ↦
        h 0 ^ p.1 * ∏ i : Fin k, h i.succ ^ p.2 i) :=
      hhead.mul_of_nonneg htail (fun m ↦ pow_nonneg (h0 0) m)
        (fun γ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (h0 i.succ) (γ i))
    refine ((Equiv.summable_iff (finSuccPiEquiv' k).symm).mpr hprod).congr fun γ ↦ ?_
    change h 0 ^ γ 0 * ∏ i : Fin k, h i.succ ^ (Fin.tail γ i) = ∏ i : Fin (k + 1), h i ^ γ i
    rw [Fin.prod_univ_succ]
    rfl

private lemma hasSum_prod_pow_fin' :
    ∀ (k : ℕ) (f : Fin k → ℂ), (∀ i, ‖f i‖ < 1) →
      HasSum (fun γ : Fin k → ℕ ↦ ∏ i : Fin k, f i ^ γ i) (∏ i : Fin k, (1 - f i)⁻¹)
  | 0, f, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique _
  | k + 1, f, hf => by
    have hhead : HasSum (fun m : ℕ ↦ f 0 ^ m) (1 - f 0)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hf 0)
    have htail : HasSum (fun γ : Fin k → ℕ ↦ ∏ i : Fin k, f i.succ ^ γ i)
        (∏ i : Fin k, (1 - f i.succ)⁻¹) :=
      hasSum_prod_pow_fin' k (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hhead_norm : Summable (fun m : ℕ ↦ ‖f 0 ^ m‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hf 0)
    have htail_norm : Summable (fun γ : Fin k → ℕ ↦ ‖∏ i : Fin k, f i.succ ^ γ i‖) := by
      simpa [norm_prod, norm_pow] using
        summable_norm_prod_pow_fin' k (fun i ↦ ‖f i.succ‖) (fun _ ↦ norm_nonneg _)
          (fun i ↦ hf i.succ)
    have hprod_norm :
        Summable (fun p : ℕ × (Fin k → ℕ) ↦ ‖f 0 ^ p.1 * ∏ i : Fin k, f i.succ ^ p.2 i‖) := by
      simpa only [norm_mul] using
        hhead_norm.mul_of_nonneg htail_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hmul := HasSum.mul hhead htail hprod_norm.of_norm
    rw [Fin.prod_univ_succ]
    refine ((Equiv.hasSum_iff (finSuccPiEquiv' k).symm).mpr hmul).congr_fun fun γ ↦ ?_
    change ∏ i : Fin (k + 1), f i ^ γ i = f 0 ^ γ 0 * ∏ i : Fin k, f i.succ ^ (Fin.tail γ i)
    rw [Fin.prod_univ_succ]
    rfl

private lemma hasSum_prod_pow_pi' {σ : Type*} [Fintype σ]
    {f : σ → ℂ} (hf : ∀ p : σ, ‖f p‖ < 1) :
    HasSum (fun γ : σ → ℕ ↦ ∏ p : σ, f p ^ γ p) (∏ p : σ, (1 - f p)⁻¹) := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hfin := hasSum_prod_pow_fin' (Fintype.card σ) (f ∘ e.symm) (fun i ↦ hf (e.symm i))
  have hprod : ∏ i : Fin (Fintype.card σ), (1 - f (e.symm i))⁻¹ = ∏ p : σ, (1 - f p)⁻¹ :=
    Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  dsimp [Function.comp_def] at hfin
  rw [hprod] at hfin
  let pe : (σ → ℕ) ≃ (Fin (Fintype.card σ) → ℕ) :=
    { toFun := fun γ i ↦ γ (e.symm i)
      invFun := fun δ p ↦ δ (e p)
      left_inv := fun γ ↦ by ext p; simp
      right_inv := fun δ ↦ by ext i; simp }
  refine ((Equiv.hasSum_iff pe).mpr hfin).congr_fun fun γ ↦ ?_
  exact (Fintype.prod_equiv e.symm (fun i ↦ f (e.symm i) ^ γ (e.symm i))
    (fun p ↦ f p ^ γ p) fun _ ↦ rfl).symm

/-- General local Cauchy series identity for `hsymm (Fin n₁ × Fin n₂) ℂ m`. -/
theorem hasSum_hsymm_mul_pow_complex {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ) {z : ℂ}
    (hb : ∀ i : Fin n₁, ∀ j : Fin n₂, ‖α i * β j * z‖ < 1) :
    HasSum (fun m : ℕ ↦
      aeval (fun q : Fin n₁ × Fin n₂ ↦ α q.1 * β q.2) (hsymm (Fin n₁ × Fin n₂) ℂ m) * z ^ m)
      (localRankinEulerFactor α β z) := by
  classical
  let f : Fin n₁ × Fin n₂ → ℂ := fun p ↦ α p.1 * β p.2 * z
  have hf : ∀ p : Fin n₁ × Fin n₂, ‖f p‖ < 1 := fun p ↦ hb p.1 p.2
  have hpi := (hasSum_prod_pow_pi' hf).tsum_fiberwise (fun γ : Fin n₁ × Fin n₂ → ℕ ↦ ∑ p, γ p)
  have hprod_eq : (∏ p : Fin n₁ × Fin n₂, (1 - f p)⁻¹) = localRankinEulerFactor α β z := by
    rw [localRankinEulerFactor_def, ← Fintype.prod_prod_type']
  rw [hprod_eq] at hpi
  refine hpi.congr_fun fun m ↦ ?_
  have hfib : (fun γ : Fin n₁ × Fin n₂ → ℕ ↦ ∑ p, γ p) ⁻¹' {m} =
      (Finset.piAntidiag (Finset.univ : Finset (Fin n₁ × Fin n₂)) m : Set _) := by
    ext γ
    simp [Finset.mem_piAntidiag]
  have htsum :
      (∑' b : ↥((fun γ : Fin n₁ × Fin n₂ → ℕ ↦ ∑ p, γ p) ⁻¹' {m}),
          ∏ p : Fin n₁ × Fin n₂, f p ^ (b : Fin n₁ × Fin n₂ → ℕ) p) =
        ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n₁ × Fin n₂)) m,
          ∏ p : Fin n₁ × Fin n₂, f p ^ γ p := by
    rw [tsum_congr_set_coe (fun γ : Fin n₁ × Fin n₂ → ℕ ↦ ∏ p, f p ^ γ p) hfib]
    exact Finset.tsum_subtype' (Finset.piAntidiag (Finset.univ : Finset (Fin n₁ × Fin n₂)) m)
      (fun γ : Fin n₁ × Fin n₂ → ℕ ↦ ∏ p, f p ^ γ p)
  rw [htsum, TauCeti.hsymm_eq_sum_piAntidiag ℂ m, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hm : ∑ p : Fin n₁ × Fin n₂, γ p = m := (Finset.mem_piAntidiag.mp hγ).1
  rw [map_prod]
  simp only [map_pow, MvPolynomial.aeval_X]
  calc (∏ p : Fin n₁ × Fin n₂, (α p.1 * β p.2) ^ γ p) * z ^ m
      = (∏ p : Fin n₁ × Fin n₂, (α p.1 * β p.2) ^ γ p) *
          ∏ p : Fin n₁ × Fin n₂, z ^ γ p := by
        rw [← hm, ← Finset.prod_pow_eq_pow_sum]
    _ = ∏ p : Fin n₁ × Fin n₂, f p ^ γ p := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [← mul_pow]

/-- Identification of the local Euler factor of `unramifiedRankinBaseData` with
`localRankinEulerFactor`. -/
theorem eulerFactor_unramifiedRankinBaseData_eq {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (p : HeightOneSpectrum (𝓞 F)) {s : ℂ}
    (hb : ∀ i : Fin n₁, ∀ j : Fin n₂,
      ‖A p i * B p j * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1) :
    (unramifiedRankinBaseData F A B).eulerFactor p s =
      localRankinEulerFactor (A p) (B p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) := by
  rw [TauCeti.EulerProductData.eulerFactor_eq_tsum]
  have hsum := hasSum_hsymm_mul_pow_complex (A p) (B p) hb
  refine HasSum.tsum_eq (hsum.congr_fun fun e ↦ ?_)
  rw [TauCeti.IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg,
    unramifiedRankinBaseData_apply, HeightOneSpectrum.coe_primeIdealPow]
  exact congrArg (· * _) (unramifiedRSCoeff_prime_pow A B p e)

/-- Evaluation of the restricted Euler factor of `unramifiedRankinEulerData` at every prime `p`. -/
theorem eulerFactor_unramifiedRankinEulerData_eq {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (p : HeightOneSpectrum (𝓞 F)) {s : ℂ}
    (hb : p ∉ S → ∀ i : Fin n₁, ∀ j : Fin n₂,
      ‖A p i * B p j * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1) :
    (unramifiedRankinEulerData F A B S).eulerFactor p s =
      @ite _ (p ∈ S) (Classical.dec _) 1
        (localRankinEulerFactor (A p) (B p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) := by
  classical
  by_cases hp : p ∈ S
  · simp only [hp, ↓reduceIte]
    rw [unramifiedRankinEulerData_def,
      TauCeti.EulerProductData.eulerFactor_restrictAway_of_mem
        (unramifiedRankinBaseData F A B) (by simpa using hp) s]
  · simp only [hp, ↓reduceIte]
    rw [unramifiedRankinEulerData_def,
      TauCeti.EulerProductData.eulerFactor_restrictAway_of_notMem
        (unramifiedRankinBaseData F A B) (by simpa using hp) s,
      eulerFactor_unramifiedRankinBaseData_eq F A B p (hb hp)]

/-- Global Euler-product factorization $L^S_{\mathrm{Eu}}(s, A \times B) =
L^S_{\mathrm{Dir}}(s, A \times B)$ under absolute ideal-term convergence and local factor
contraction. -/
theorem hasProd_localRankinEulerFactor_eq_partialRankinDirichlet {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {s : ℂ}
    (hs : Summable (TauCeti.idealTerm F
      (unramifiedRankinEulerData F A B S).toIdealArithmeticFunction s))
    (hb : ∀ p ∉ S, ∀ i : Fin n₁, ∀ j : Fin n₂,
      ‖A p i * B p j * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1) :
    HasProd (fun p : HeightOneSpectrum (𝓞 F) ↦
        @ite _ (p ∈ S) (Classical.dec _) 1
          (localRankinEulerFactor (A p) (B p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))))
      (partialRankinDirichlet F A B S s) ∧
      partialRankinEulerProd F A B S s = partialRankinDirichlet F A B S s := by
  classical
  have hprod := (unramifiedRankinEulerData F A B S).hasProd_eulerFactor hs
  have heq : (fun p ↦ (unramifiedRankinEulerData F A B S).eulerFactor p s) =
      fun p ↦ @ite _ (p ∈ S) (Classical.dec _) 1
        (localRankinEulerFactor (A p) (B p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) :=
    funext fun p ↦ eulerFactor_unramifiedRankinEulerData_eq F A B S p (hb p)
  rw [heq, ← partialRankinDirichlet_def] at hprod
  exact ⟨hprod, by rw [partialRankinEulerProd_def]; exact hprod.tprod_eq⟩

end GlobalEulerData

/-! ### Section 3: Power-Sum Traces and Log-Dirichlet Series -/

section LogDirichletSeries

/-- $m$-th power-sum trace $\mathrm{Tr}(A^m) = \sum_{i=0}^{n-1} \alpha_i^m$. -/
@[expose] def satakePowerSum {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : ℂ :=
  ∑ i : Fin n, α i ^ m

lemma satakePowerSum_def {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    satakePowerSum α m = ∑ i : Fin n, α i ^ m := rfl

@[simp, grind =]
lemma satakePowerSum_zero {n : ℕ} (α : Fin n → ℂ) : satakePowerSum α 0 = n := by
  simp [satakePowerSum]

/-- Complex conjugation compatibility $\mathrm{Tr}(\overline{\alpha}^m) =
\overline{\mathrm{Tr}(\alpha^m)}$. -/
theorem satakePowerSum_star {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    satakePowerSum (fun j ↦ star (α j)) m = star (satakePowerSum α m) := by
  simp [satakePowerSum, star_sum, star_pow]

/-- Triangle-inequality power-sum bound $\|\mathrm{Tr}(\alpha^m)\| \le n R^m$ when
$\|\alpha_i\| \le R$. -/
theorem norm_satakePowerSum_le {n : ℕ} (α : Fin n → ℂ) (m : ℕ) {R : ℝ}
    (hR : ∀ i : Fin n, ‖α i‖ ≤ R) :
    ‖satakePowerSum α m‖ ≤ (n : ℝ) * R ^ m := by
  calc ‖∑ i : Fin n, α i ^ m‖
      ≤ ∑ i : Fin n, ‖α i ^ m‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖α i‖ ^ m := by simp [norm_pow]
    _ ≤ ∑ _i : Fin n, R ^ m := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hR i) m
    _ = (n : ℝ) * R ^ m := by simp

/-- $m$-th local log-Euler series term $\frac{1}{m} \mathrm{Tr}(\alpha^m)\mathrm{Tr}(\beta^m) z^m$.
-/
noncomputable def localRankinLogTerm {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    (m : ℕ) (z : ℂ) : ℂ :=
  (satakePowerSum α m * satakePowerSum β m / (m : ℂ)) * z ^ m

lemma localRankinLogTerm_def {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ) (m : ℕ) (z : ℂ) :
    localRankinLogTerm α β m z =
      (satakePowerSum α m * satakePowerSum β m / (m : ℂ)) * z ^ m := by rfl

@[simp, grind =]
lemma localRankinLogTerm_zero {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ) (z : ℂ) :
    localRankinLogTerm α β 0 z = 0 := by
  simp [localRankinLogTerm_def]

/-- Convergence of the local Rankin--Selberg log-Euler series to the sum of $-\log(1 - \alpha_i
\beta_j z)$. -/
theorem hasSum_localRankinLogTerm {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ) {z : ℂ}
    (hb : ∀ i : Fin n₁, ∀ j : Fin n₂, ‖α i * β j * z‖ < 1) :
    HasSum (fun m : ℕ ↦ localRankinLogTerm α β m z)
      (∑ i : Fin n₁, ∑ j : Fin n₂, -Complex.log (1 - α i * β j * z)) := by
  have hsingle : ∀ p : Fin n₁ × Fin n₂,
      HasSum (fun m : ℕ ↦ (α p.1 * β p.2 * z) ^ m / (m : ℂ))
        (-Complex.log (1 - α p.1 * β p.2 * z)) :=
    fun p ↦ Complex.hasSum_taylorSeries_neg_log (hb p.1 p.2)
  have hsum := hasSum_sum fun (p : Fin n₁ × Fin n₂) (_ : p ∈ Finset.univ) ↦ hsingle p
  rw [← Fintype.sum_prod_type']
  refine hsum.congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Nat.cast_zero, div_zero, Finset.sum_const_zero, localRankinLogTerm_zero]
  · rw [localRankinLogTerm_def, satakePowerSum_def, satakePowerSum_def, Fintype.sum_prod_type,
      Finset.sum_mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exponential of the local log-Euler series equals `localRankinEulerFactor α β z`. -/
theorem exp_tsum_localRankinLogTerm_eq {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ) {z : ℂ}
    (hb : ∀ i : Fin n₁, ∀ j : Fin n₂, ‖α i * β j * z‖ < 1) :
    Complex.exp (∑' m : ℕ, localRankinLogTerm α β m z) = localRankinEulerFactor α β z := by
  rw [(hasSum_localRankinLogTerm α β hb).tsum_eq, Complex.exp_sum, localRankinEulerFactor_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hne : 1 - α i * β j * z ≠ 0 := by
    intro h0
    have h1 : ‖α i * β j * z‖ = 1 := by
      have : α i * β j * z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    exact (hb i j).ne h1
  rw [Complex.exp_neg, Complex.exp_log hne]

/-- Reality of the self-dual local log-Euler term at a real argument `r`. -/
theorem localRankinLogTerm_self_star_ofReal {n : ℕ} (α : Fin n → ℂ) (m : ℕ) (r : ℝ) :
    localRankinLogTerm α (fun j ↦ star (α j)) m (r : ℂ) =
      ((‖satakePowerSum α m‖ ^ 2 / (m : ℝ) * r ^ m : ℝ) : ℂ) := by
  rw [localRankinLogTerm_def, satakePowerSum_star, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Self-dual positivity and logarithmic identity for `localRSFactor α (r : ℂ)` at real $r \ge 0$
indexed over $m \in \mathbb{N}^+$. -/
theorem real_log_norm_localRSFactor {n : ℕ} (α : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ i j : Fin n, ‖α i * star (α j)‖ * r < 1) :
    0 ≤ (∑' m : ℕ+, ‖satakePowerSum α m.1‖ ^ 2 / (m.1 : ℝ) * r ^ m.1) ∧
      1 ≤ (localRSFactor α (r : ℂ)).re ∧
      (localRSFactor α (r : ℂ)).im = 0 ∧
      Real.log ‖localRSFactor α (r : ℂ)‖ =
        ∑' m : ℕ+, ‖satakePowerSum α m.1‖ ^ 2 / (m.1 : ℝ) * r ^ m.1 := by
  have hbc : ∀ i j : Fin n, ‖α i * star (α j) * (r : ℂ)‖ < 1 := fun i j ↦ by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr] using hb i j
  have hHasSum := hasSum_localRankinLogTerm α (fun j ↦ star (α j)) hbc
  have hHasSum_real :
      HasSum (fun m : ℕ ↦ ((‖satakePowerSum α m‖ ^ 2 / (m : ℝ) * r ^ m : ℝ) : ℂ))
        (∑ i : Fin n, ∑ j : Fin n, -Complex.log (1 - α i * star (α j) * (r : ℂ))) :=
    hHasSum.congr_fun fun m ↦ (localRankinLogTerm_self_star_ofReal α m r).symm
  have hHasSum_R :
      HasSum (fun m : ℕ ↦ ‖satakePowerSum α m‖ ^ 2 / (m : ℝ) * r ^ m)
        (∑ i : Fin n, ∑ j : Fin n, -Complex.log (1 - α i * star (α j) * (r : ℂ))).re :=
    (Complex.hasSum_re hHasSum_real).congr_fun fun m ↦ Complex.ofReal_re _
  let L : ℝ := ∑' m : ℕ+, ‖satakePowerSum α m.1‖ ^ 2 / (m.1 : ℝ) * r ^ m.1
  have hL_nn : 0 ≤ L := tsum_nonneg fun m ↦ by
    refine mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg m.1)) (pow_nonneg hr m.1)
  have htsum_nat :
      (∑' m : ℕ, ‖satakePowerSum α m‖ ^ 2 / (m : ℝ) * r ^ m) = L := by
    rw [hHasSum_R.summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, div_zero, zero_mul, zero_add]
    exact (tsum_pnat_eq_tsum_succ (f :=
      fun m : ℕ ↦ ‖satakePowerSum α m‖ ^ 2 / (m : ℝ) * r ^ m)).symm
  have hsum_eq : (∑' m : ℕ, localRankinLogTerm α (fun j ↦ star (α j)) m (r : ℂ)) = (L : ℂ) := by
    rw [hHasSum.tsum_eq]
    have hHasSum_zero :
        HasSum (fun _ : ℕ ↦ (0 : ℝ))
          (∑ i : Fin n, ∑ j : Fin n, -Complex.log (1 - α i * star (α j) * (r : ℂ))).im :=
      (Complex.hasSum_im hHasSum_real).congr_fun fun m ↦
        Complex.ofReal_im (‖satakePowerSum α m‖ ^ 2 / (m : ℝ) * r ^ m)
    have him :
        (∑ i : Fin n, ∑ j : Fin n, -Complex.log (1 - α i * star (α j) * (r : ℂ))).im = 0 :=
      (hasSum_zero.unique hHasSum_zero).symm
    exact Complex.ext (hHasSum_R.tsum_eq.symm.trans htsum_nat) him
  have hexp : localRSFactor α (r : ℂ) = Complex.exp (L : ℂ) := by
    rw [← localRankinEulerFactor_self_star, ← exp_tsum_localRankinLogTerm_eq α _ hbc, hsum_eq]
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos L).le, Real.log_exp]
  exact ⟨hL_nn, Real.one_le_exp hL_nn, rfl, rfl⟩

/-- Global unramified Rankin--Selberg log-Dirichlet term indexed by `({p // p ∉ S} × ℕ+)`. -/
noncomputable def globalRankinLogTerm (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ)
    (pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+) : ℂ :=
  localRankinLogTerm (A pm.1.1) (B pm.1.1) pm.2.1 ((Ideal.absNorm pm.1.1.asIdeal : ℂ) ^ (-s))

lemma globalRankinLogTerm_def (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ)
    (pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+) :
    globalRankinLogTerm F A B S s pm =
      localRankinLogTerm (A pm.1.1) (B pm.1.1) pm.2.1
        ((Ideal.absNorm pm.1.1.asIdeal : ℂ) ^ (-s)) := (rfl)

/-- Real nonnegative self-dual log-Dirichlet term at real abscissa `σ`. -/
noncomputable def globalSelfLogRealTerm (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (σ : ℝ)
    (pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+) : ℝ :=
  ‖satakePowerSum (A pm.1.1) pm.2.1‖ ^ 2 / (pm.2.1 : ℝ) *
    ((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-σ)) ^ pm.2.1

lemma globalSelfLogRealTerm_def (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (σ : ℝ)
    (pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+) :
    globalSelfLogRealTerm F A S σ pm =
      ‖satakePowerSum (A pm.1.1) pm.2.1‖ ^ 2 / (pm.2.1 : ℝ) *
        ((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-σ)) ^ pm.2.1 := (rfl)

lemma globalSelfLogRealTerm_nonneg (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (σ : ℝ)
    (pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+) :
    0 ≤ globalSelfLogRealTerm F A S σ pm := by
  refine mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)

/-- Exact modulus-square factorization $|c_{A \times B}(\mathfrak{p}, m; s)|^2 =
d_A(\mathfrak{p}, m; \mathrm{Re}(s)) d_B(\mathfrak{p}, m; \mathrm{Re}(s))$. -/
theorem norm_globalRankinLogTerm_sq_eq (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ)
    (pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+) :
    ‖globalRankinLogTerm F A B S s pm‖ ^ 2 =
      globalSelfLogRealTerm F A S s.re pm * globalSelfLogRealTerm F B S s.re pm := by
  have hpos : 0 < Ideal.absNorm pm.1.1.asIdeal :=
    lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm pm.1.1)
  have hnorm_cpow : ‖(Ideal.absNorm pm.1.1.asIdeal : ℂ) ^ (-s)‖ =
      (Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  rw [globalRankinLogTerm, localRankinLogTerm_def, norm_mul, norm_div, norm_mul, norm_pow,
    hnorm_cpow, Complex.norm_natCast, mul_pow, div_pow, mul_pow,
    globalSelfLogRealTerm, globalSelfLogRealTerm]
  ring

/-- Finite-sum Cauchy--Schwarz inequality for `globalRankinLogTerm`. -/
theorem sum_norm_globalRankinLogTerm_sq_le (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ)
    (J : Finset ({p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+)) :
    (∑ pm ∈ J, ‖globalRankinLogTerm F A B S s pm‖) ^ 2 ≤
      (∑ pm ∈ J, globalSelfLogRealTerm F A S s.re pm) *
        (∑ pm ∈ J, globalSelfLogRealTerm F B S s.re pm) := by
  have hsqrt : ∀ pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+,
      ‖globalRankinLogTerm F A B S s pm‖ =
        Real.sqrt (globalSelfLogRealTerm F A S s.re pm) *
          Real.sqrt (globalSelfLogRealTerm F B S s.re pm) := fun pm ↦ by
    rw [← Real.sqrt_mul (globalSelfLogRealTerm_nonneg F A S s.re pm),
      ← norm_globalRankinLogTerm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hsqrt]
  calc (∑ pm ∈ J, Real.sqrt (globalSelfLogRealTerm F A S s.re pm) *
          Real.sqrt (globalSelfLogRealTerm F B S s.re pm)) ^ 2
      ≤ (∑ pm ∈ J, Real.sqrt (globalSelfLogRealTerm F A S s.re pm) ^ 2) *
          (∑ pm ∈ J, Real.sqrt (globalSelfLogRealTerm F B S s.re pm) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ pm ∈ J, globalSelfLogRealTerm F A S s.re pm) *
          (∑ pm ∈ J, globalSelfLogRealTerm F B S s.re pm) := by
        congr 1
        · exact Finset.sum_congr rfl fun pm _ ↦
            Real.sq_sqrt (globalSelfLogRealTerm_nonneg F A S s.re pm)
        · exact Finset.sum_congr rfl fun pm _ ↦
            Real.sq_sqrt (globalSelfLogRealTerm_nonneg F B S s.re pm)

private lemma globalSelfLogRealTerm_le_of_satake_bound {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ} {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hA : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (σ : ℝ) (pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+) :
    globalSelfLogRealTerm F A S σ pm ≤
      (n : ℝ) ^ 2 * ((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-(σ - 1))) ^ pm.2.1 := by
  have hp_pos : (0 : ℝ) < (Ideal.absNorm pm.1.1.asIdeal : ℝ) :=
    Nat.cast_pos.mpr
      (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm pm.1.1))
  have hm_ge : (1 : ℝ) ≤ (pm.2.1 : ℝ) := Nat.one_le_cast.mpr pm.2.2
  have htr : ‖satakePowerSum (A pm.1.1) pm.2.1‖ ≤
      (n : ℝ) * ((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ^ pm.2.1 :=
    norm_satakePowerSum_le (A pm.1.1) pm.2.1 (hA pm.1.1 pm.1.2)
  have htr_sq : ‖satakePowerSum (A pm.1.1) pm.2.1‖ ^ 2 ≤
      (n : ℝ) ^ 2 * (Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ pm.2.1 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htr 2
    have h2 : ((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ^ 2 =
        (Ideal.absNorm pm.1.1.asIdeal : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      norm_num
    have hsq : (((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ^ pm.2.1) ^ 2 =
        (Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ pm.2.1 := by
      rw [← pow_mul, mul_comm pm.2.1 2, pow_mul, h2]
    rw [mul_pow, hsq] at hpow
    exact hpow
  have hdiv : ‖satakePowerSum (A pm.1.1) pm.2.1‖ ^ 2 / (pm.2.1 : ℝ) ≤
      (n : ℝ) ^ 2 * (Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ pm.2.1 :=
    (div_le_self (sq_nonneg _) hm_ge).trans htr_sq
  have hmul := mul_le_mul_of_nonneg_right hdiv
    (pow_nonneg (Real.rpow_nonneg hp_pos.le (-σ)) pm.2.1)
  have hbase : (Ideal.absNorm pm.1.1.asIdeal : ℝ) *
      (Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-σ) =
      (Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-(σ - 1)) := by
    rw [show -(σ - 1) = 1 + (-σ) by ring, Real.rpow_add hp_pos, Real.rpow_one]
  have hpow_eq : (Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ pm.2.1 *
      ((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-σ)) ^ pm.2.1 =
      ((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-(σ - 1))) ^ pm.2.1 := by
    rw [← mul_pow, hbase]
  calc globalSelfLogRealTerm F A S σ pm
      ≤ ((n : ℝ) ^ 2 * (Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ pm.2.1) *
          ((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-σ)) ^ pm.2.1 := hmul
    _ = (n : ℝ) ^ 2 * ((Ideal.absNorm pm.1.1.asIdeal : ℝ) ^ (-(σ - 1))) ^ pm.2.1 := by
        rw [mul_assoc, hpow_eq]

/-- Summability of the global self-dual log-Dirichlet series for $\sigma > 2$ under the local
Satake bound $\|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$. -/
theorem summable_globalSelfLogRealTerm_of_two_lt (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hA : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {σ : ℝ} (hσ : 2 < σ) :
    Summable (globalSelfLogRealTerm F A S σ) := by
  classical
  have hprimes : Summable (fun p : HeightOneSpectrum (𝓞 F) ↦
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ - 1))) :=
    TauCeti.summable_absNorm_rpow_primes_of_one_lt (by linarith)
  have hsub : Summable (fun p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} ↦
      (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ - 1))) :=
    hprimes.comp_injective Subtype.coe_injective
  have h2_lt : (1 : ℝ) < (2 : ℝ) ^ (σ - 1) := Real.one_lt_rpow one_lt_two (by linarith)
  have hinv2_lt : (2 : ℝ) ^ (-(σ - 1)) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ h2_lt
  have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (-(σ - 1)) := sub_pos.mpr hinv2_lt
  let C : ℝ := (n : ℝ) ^ 2 / (1 - (2 : ℝ) ^ (-(σ - 1)))
  have hC_nn : 0 ≤ C := by positivity
  refine summable_of_sum_le (c := C * ∑' p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S},
      (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ - 1)))
    (fun pm ↦ globalSelfLogRealTerm_nonneg F A S σ pm) fun J ↦ ?_
  let P0 : Finset {p : HeightOneSpectrum (𝓞 F) // p ∉ S} := J.image Prod.fst
  let K : ℕ := J.sup (fun pm ↦ pm.2.1)
  let emb : ({p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+) ↪
      ({p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ) :=
    ⟨fun pm ↦ (pm.1, pm.2.1), fun a b h ↦ by
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      exact Prod.ext h1 (Subtype.ext h2)⟩
  have hJ_sub : J.map emb ⊆ P0 ×ˢ Finset.Icc 1 K := by
    intro q hq
    rw [Finset.mem_map] at hq
    rcases hq with ⟨pm, hpm, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hpm,
      Finset.mem_Icc.mpr ⟨pm.2.2, Finset.le_sup (f := fun x ↦ x.2.1) hpm⟩⟩
  let g : ({p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ) → ℝ :=
    fun q ↦ (n : ℝ) ^ 2 * ((Ideal.absNorm q.1.1.asIdeal : ℝ) ^ (-(σ - 1))) ^ q.2
  have hg_nn : ∀ q, 0 ≤ g q := fun q ↦ by
    refine mul_nonneg (sq_nonneg _) (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
  have hsum_J : ∑ pm ∈ J, globalSelfLogRealTerm F A S σ pm ≤ ∑ q ∈ P0 ×ˢ Finset.Icc 1 K, g q := by
    calc ∑ pm ∈ J, globalSelfLogRealTerm F A S σ pm
        ≤ ∑ pm ∈ J, g (emb pm) := Finset.sum_le_sum fun pm _ ↦
          globalSelfLogRealTerm_le_of_satake_bound hA σ pm
      _ = ∑ q ∈ J.map emb, g q := (Finset.sum_map J emb g).symm
      _ ≤ ∑ q ∈ P0 ×ˢ Finset.Icc 1 K, g q :=
          Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun q _ _ ↦ hg_nn q
  rw [Finset.sum_product] at hsum_J
  have hrow_le : ∀ p ∈ P0,
      (∑ m ∈ Finset.Icc 1 K, g (p, m)) ≤ C * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ - 1)) := by
    intro p _
    let r : ℝ := (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ - 1))
    have hp_ge2 : (2 : ℝ) ≤ (Ideal.absNorm p.1.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.1
    have hp_pos : 0 < (Ideal.absNorm p.1.asIdeal : ℝ) := by linarith
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
    have hr_le : r ≤ (2 : ℝ) ^ (-(σ - 1)) := by
      dsimp [r]
      rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp_ge2 (by linarith))
    have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le hinv2_lt
    have hgeom : ∑ m ∈ Finset.Icc 1 K, r ^ m ≤ r / (1 - (2 : ℝ) ^ (-(σ - 1))) := by
      have hshift : ∑ m ∈ Finset.Icc 1 K, r ^ m = r * ∑ m ∈ Finset.range K, r ^ m := by
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, mul_add, ← ih]
          ring
      have hrange : ∑ m ∈ Finset.range K, r ^ m ≤ (1 - r)⁻¹ := by
        exact sum_le_hasSum (Finset.range K) (fun m _ ↦ pow_nonneg hr_nn m)
          (hasSum_geometric_of_lt_one hr_nn hr_lt1)
      calc ∑ m ∈ Finset.Icc 1 K, r ^ m
          = r * ∑ m ∈ Finset.range K, r ^ m := hshift
        _ ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hrange hr_nn
        _ ≤ r * (1 - (2 : ℝ) ^ (-(σ - 1)))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hdenom_pos (by linarith)) hr_nn
        _ = r / (1 - (2 : ℝ) ^ (-(σ - 1))) := div_eq_mul_inv r _ |>.symm
    calc ∑ m ∈ Finset.Icc 1 K, g (p, m)
        = (n : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 K, r ^ m := by
          dsimp [g, r]; rw [← Finset.mul_sum]
      _ ≤ (n : ℝ) ^ 2 * (r / (1 - (2 : ℝ) ^ (-(σ - 1)))) :=
          mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
      _ = C * r := by dsimp [C]; ring
  calc ∑ pm ∈ J, globalSelfLogRealTerm F A S σ pm
      ≤ ∑ p ∈ P0, ∑ m ∈ Finset.Icc 1 K, g (p, m) := hsum_J
    _ ≤ ∑ p ∈ P0, C * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ - 1)) :=
        Finset.sum_le_sum hrow_le
    _ = C * ∑ p ∈ P0, (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ - 1)) := (Finset.mul_sum ..).symm
    _ ≤ C * ∑' p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S},
          (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ - 1)) :=
        mul_le_mul_of_nonneg_left
          (hsub.sum_le_tsum P0 (fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)) hC_nn

/-- Absolute summability of mixed `globalRankinLogTerm` from self-dual log-series convergence at
$\mathrm{Re}(s)$. -/
theorem summable_globalRankinLogTerm_of_self_summable (F : Type*) [Field F] [NumberField F]
    {n₁ n₂ : ℕ} (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ)
    (hA : Summable (globalSelfLogRealTerm F A S s.re))
    (hB : Summable (globalSelfLogRealTerm F B S s.re)) :
    Summable (globalRankinLogTerm F A B S s) := by
  refine Summable.of_norm ?_
  let CA := ∑' pm, globalSelfLogRealTerm F A S s.re pm
  let CB := ∑' pm, globalSelfLogRealTerm F B S s.re pm
  have hCA : 0 ≤ CA := tsum_nonneg (globalSelfLogRealTerm_nonneg F A S s.re)
  have hCB : 0 ≤ CB := tsum_nonneg (globalSelfLogRealTerm_nonneg F B S s.re)
  refine summable_of_sum_le (c := Real.sqrt (CA * CB)) (fun _ ↦ norm_nonneg _) fun J ↦ ?_
  have hcs := sum_norm_globalRankinLogTerm_sq_le F A B S s J
  have hleA : ∑ pm ∈ J, globalSelfLogRealTerm F A S s.re pm ≤ CA :=
    hA.sum_le_tsum J (fun pm _ ↦ globalSelfLogRealTerm_nonneg F A S s.re pm)
  have hleB : ∑ pm ∈ J, globalSelfLogRealTerm F B S s.re pm ≤ CB :=
    hB.sum_le_tsum J (fun pm _ ↦ globalSelfLogRealTerm_nonneg F B S s.re pm)
  have hsq_le : (∑ pm ∈ J, ‖globalRankinLogTerm F A B S s pm‖) ^ 2 ≤ CA * CB :=
    hcs.trans (mul_le_mul hleA hleB
      (Finset.sum_nonneg fun pm _ ↦ globalSelfLogRealTerm_nonneg F B S s.re pm) hCA)
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Infinite-sum Cauchy--Schwarz inequality comparing `globalRankinLogTerm` against the product
of self-dual global log sums. -/
theorem tsum_norm_globalRankinLogTerm_sq_le (F : Type*) [Field F] [NumberField F]
    {n₁ n₂ : ℕ} (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ)
    (hA : Summable (globalSelfLogRealTerm F A S s.re))
    (hB : Summable (globalSelfLogRealTerm F B S s.re)) :
    (∑' pm, ‖globalRankinLogTerm F A B S s pm‖) ^ 2 ≤
      (∑' pm, globalSelfLogRealTerm F A S s.re pm) *
        (∑' pm, globalSelfLogRealTerm F B S s.re pm) := by
  have hAB : Summable (fun pm ↦ ‖globalRankinLogTerm F A B S s pm‖) :=
    (summable_globalRankinLogTerm_of_self_summable F A B S s hA hB).norm
  have hCA : 0 ≤ ∑' pm, globalSelfLogRealTerm F A S s.re pm :=
    tsum_nonneg (globalSelfLogRealTerm_nonneg F A S s.re)
  have hCB : 0 ≤ ∑' pm, globalSelfLogRealTerm F B S s.re pm :=
    tsum_nonneg (globalSelfLogRealTerm_nonneg F B S s.re)
  have hbound : ∑' pm, ‖globalRankinLogTerm F A B S s pm‖ ≤
      Real.sqrt ((∑' pm, globalSelfLogRealTerm F A S s.re pm) *
        (∑' pm, globalSelfLogRealTerm F B S s.re pm)) := by
    refine Real.tsum_le_of_sum_le (fun pm ↦ norm_nonneg _) fun J ↦ ?_
    have hcs := sum_norm_globalRankinLogTerm_sq_le F A B S s J
    have hleA : ∑ pm ∈ J, globalSelfLogRealTerm F A S s.re pm ≤
        ∑' pm, globalSelfLogRealTerm F A S s.re pm :=
      hA.sum_le_tsum J (fun pm _ ↦ globalSelfLogRealTerm_nonneg F A S s.re pm)
    have hleB : ∑ pm ∈ J, globalSelfLogRealTerm F B S s.re pm ≤
        ∑' pm, globalSelfLogRealTerm F B S s.re pm :=
      hB.sum_le_tsum J (fun pm _ ↦ globalSelfLogRealTerm_nonneg F B S s.re pm)
    exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul hleA hleB
      (Finset.sum_nonneg fun pm _ ↦ globalSelfLogRealTerm_nonneg F B S s.re pm) hCA))
  have hpow := pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hbound 2
  rwa [Real.sq_sqrt (mul_nonneg hCA hCB)] at hpow

end LogDirichletSeries

end JacquetShalika
