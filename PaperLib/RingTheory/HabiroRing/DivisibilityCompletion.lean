module

public import PaperLib.RingTheory.HabiroRing.Basic

import PaperLib.RingTheory.HabiroRing.Cyclotomic
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# Divisibility-Tower $(X^m - 1)$-Adic Completions and Cofinality Isomorphism

Beyond the sequential limit $\mathcal{H}_A = \varprojlim_{n \in \mathbb{N}} A[X] / ((X; X)_n)$
over finite $q$-Pochhammer ideals, the Habiro ring over a commutative ring `A` admits a canonical
presentation as the projective limit of the $(X^m - 1)$-adic completions
$\widehat{A[X]}_{(X^m - 1)}$ indexed by the divisibility poset $(\mathbb{N}_+, \mid)$.

For each $m \ge 1$ and $k \in \mathbb{N}$, $(X^m - 1)^k \mid (X; X)_{m k}$ induces an
$A[X]$-algebra completion map $\widehat{\pi}_m : \mathcal{H}_A \to_{\mathrm{Alg}}
\widehat{A[X]}_{(X^m - 1)}$, and whenever $m \mid n$, $(X^n - 1) \subseteq (X^m - 1)$ induces a
transition map $\rho_{m, n} : \widehat{A[X]}_{(X^n - 1)} \to_{\mathrm{Alg}}
\widehat{A[X]}_{(X^m - 1)}$ compatible with $\widehat{\pi}_n$ and $\widehat{\pi}_m$. Conversely,
$(X; X)_n \mid (X^{n!} - 1)^n$ assembles coherent divisibility families into Habiro elements,
yielding the canonical $A[X]$-algebra cofinality isomorphism
$\mathcal{H}_A \simeq_{\mathrm{Alg}} \varprojlim_{m \in (\mathbb{N}_+, \mid)}
\widehat{A[X]}_{(X^m - 1)}$. At $m = 1$, $\widehat{A[X]}_{(X^1 - 1)}$ and
$\widehat{A[X]}_{(\Phi_1(X))}$ agree compatibly with $\widehat{\pi}_1$, $\iota_1$, and
`HabiroRing.toPowerSeriesAtOne`.

## Main declarations

- `AdicCompletion.ofIdealLe`, `AdicCompletion.ofIdealEq`: canonical `R`-algebra homomorphisms and
  equivalences between adic completions of a commutative ring `R` along ideal inclusions $I \le J$
  and equalities $I = J$.
- `HabiroRing.powSubOneIdeal`, `HabiroRing.PowSubOneCompletion`: principal ideals
  $J_m(A) = (X^m - 1) \subseteq A[X]$ and $(X^m - 1)$-adic completions $\widehat{A[X]}_{(X^m - 1)}$.
- `HabiroRing.levelToPowSubOnePow`, `HabiroRing.powSubOneCompletionMap`,
  `HabiroRing.powSubOneTransitionMap`: finite-level projections, $(X^m - 1)$-adic completion maps
  $\widehat{\pi}_m$, and divisibility transition maps $\rho_{m, n}$.
- `HabiroRing.divisibilityCompletionSubalgebra`, `HabiroRing.DivisibilityCompletionLimit`,
  `HabiroRing.evalDivisibility`: projective-limit $A[X]$-algebra
  $\varprojlim_{m \in (\mathbb{N}_+, \mid)} \widehat{A[X]}_{(X^m - 1)}$ and coordinate evaluations.
- `HabiroRing.toDivisibilityCompletionLimit`, `HabiroRing.divisibilityLevelMap`,
  `HabiroRing.ofDivisibilityCompletionLimit`, `HabiroRing.divisibilityCompletionAlgEquiv`:
  mutually inverse $A[X]$-algebra homomorphisms and canonical cofinality isomorphism.
- `HabiroRing.cyclotomicCompletionOneAlgEquiv`, `HabiroRing.powSubOneCompletionOneAlgEquiv`,
  `HabiroRing.powSubOneCompletionOneAlgEquiv_powSubOneCompletionMap`,
  `HabiroRing.taylorAdicCompletionAlgEquiv_one_cyclotomicCompletionMap`,
  `HabiroRing.taylorAdicCompletionAlgEquiv_one_powSubOneCompletionMap`: $m = 1$ completion
  identifications and compatibility bridges to `HabiroRing.toPowerSeriesAtOne`.
-/

@[expose] public section

private lemma factorₐ_mk_eq {R : Type*} [CommRing R] {I J : Ideal R} (hIJ : I ≤ J) (r : R) :
    Ideal.Quotient.factorₐ R hIJ (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := rfl

private lemma factorₐ_evalₐ_of_le {R : Type*} [CommRing R] {I : Ideal R} {j k : ℕ} (hjk : j ≤ k)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hjk) (AdicCompletion.evalₐ I k x) =
      AdicCompletion.evalₐ I j x := by
  rw [Ideal.Quotient.factorₐ_apply, AdicCompletion.factor_evalₐ hjk x]

namespace AdicCompletion

section IdealInclusion

variable {R : Type*} [CommRing R]

/-- Projective coherence across exponents $j \le k$ for quotient transition maps along an ideal
inclusion $I \le J$ composed with `AdicCompletion.evalₐ`. -/
lemma factorₐ_evalₐ_coherent {I J : Ideal R} (hIJ : I ≤ J) {j k : ℕ} (hjk : j ≤ k) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hjk)).comp
        ((Ideal.Quotient.factorₐ R (Ideal.pow_right_mono hIJ k)).comp (evalₐ I k)) =
      (Ideal.Quotient.factorₐ R (Ideal.pow_right_mono hIJ j)).comp (evalₐ I j) := by
  ext x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, ← factorₐ_evalₐ_of_le hjk x]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I k x)
  rw [← hr]
  rfl

/-- Canonical `R`-algebra homomorphism between adic completions of a commutative ring `R` along an
ideal inclusion $I \le J$. -/
noncomputable def ofIdealLe {I J : Ideal R} (hIJ : I ≤ J) :
    AdicCompletion I R →ₐ[R] AdicCompletion J R :=
  liftAlgHom J
    (fun n ↦ (Ideal.Quotient.factorₐ R (Ideal.pow_right_mono hIJ n)).comp (evalₐ I n))
    (fun hjk ↦ factorₐ_evalₐ_coherent hIJ hjk)

/-- Explicit unfolding of `AdicCompletion.ofIdealLe` via `AdicCompletion.liftAlgHom`. -/
lemma ofIdealLe_def {I J : Ideal R} (hIJ : I ≤ J) :
    ofIdealLe hIJ =
      liftAlgHom J
        (fun n ↦ (Ideal.Quotient.factorₐ R (Ideal.pow_right_mono hIJ n)).comp (evalₐ I n))
        (fun hjk ↦ factorₐ_evalₐ_coherent hIJ hjk) := rfl

/-- Finite-level evaluation of `AdicCompletion.ofIdealLe` modulo $J^n$. -/
@[simp, grind =] lemma evalₐ_ofIdealLe {I J : Ideal R} (hIJ : I ≤ J)
    (x : AdicCompletion I R) (n : ℕ) :
    evalₐ J n (ofIdealLe hIJ x) =
      Ideal.Quotient.factorₐ R (Ideal.pow_right_mono hIJ n) (evalₐ I n x) := by
  rw [ofIdealLe_def, evalₐ_liftAlgHom, AlgHom.comp_apply]

/-- Reflexivity of `AdicCompletion.ofIdealLe`: the self-inclusion $I \le I$ induces the identity on
`AdicCompletion I R`. -/
@[simp, grind =] lemma ofIdealLe_self_apply {I : Ideal R} (hII : I ≤ I)
    (x : AdicCompletion I R) : ofIdealLe hII x = x := by
  refine ext_evalₐ fun n ↦ ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  rw [evalₐ_ofIdealLe, ← hr, factorₐ_mk_eq]

/-- Functoriality of `AdicCompletion.ofIdealLe` along a chain of ideal inclusions
$I \le J \le K$. -/
@[simp, grind =] lemma ofIdealLe_trans {I J K : Ideal R} (hIJ : I ≤ J) (hJK : J ≤ K)
    (x : AdicCompletion I R) :
    ofIdealLe hJK (ofIdealLe hIJ x) = ofIdealLe (hIJ.trans hJK) x := by
  refine ext_evalₐ fun n ↦ ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  rw [evalₐ_ofIdealLe, evalₐ_ofIdealLe, evalₐ_ofIdealLe, ← hr,
    factorₐ_mk_eq, factorₐ_mk_eq, factorₐ_mk_eq]

/-- Canonical `R`-algebra equivalence between adic completions of a commutative ring `R` along
equal ideals $I = J$. -/
noncomputable def ofIdealEq {I J : Ideal R} (hIJ : I = J) :
    AdicCompletion I R ≃ₐ[R] AdicCompletion J R :=
  AlgEquiv.ofAlgHom (ofIdealLe hIJ.le) (ofIdealLe hIJ.ge)
    (AlgHom.ext fun x ↦ (ofIdealLe_trans hIJ.ge hIJ.le x).trans
      (ofIdealLe_self_apply (le_refl J) x))
    (AlgHom.ext fun x ↦ (ofIdealLe_trans hIJ.le hIJ.ge x).trans
      (ofIdealLe_self_apply (le_refl I) x))

/-- Forward evaluation of `AdicCompletion.ofIdealEq` via `AdicCompletion.ofIdealLe`. -/
lemma ofIdealEq_def {I J : Ideal R} (hIJ : I = J) (x : AdicCompletion I R) :
    ofIdealEq hIJ x = ofIdealLe hIJ.le x := rfl

/-- Finite-level evaluation of `AdicCompletion.ofIdealEq` modulo $J^n$. -/
@[simp, grind =] lemma evalₐ_ofIdealEq {I J : Ideal R} (hIJ : I = J)
    (x : AdicCompletion I R) (n : ℕ) :
    evalₐ J n (ofIdealEq hIJ x) =
      Ideal.Quotient.factorₐ R (Ideal.pow_right_mono hIJ.le n) (evalₐ I n x) := by
  rw [ofIdealEq_def, evalₐ_ofIdealLe]

/-- Symmetry of `AdicCompletion.ofIdealEq`: the inverse of `AdicCompletion.ofIdealEq hIJ` is
`AdicCompletion.ofIdealEq hIJ.symm`. -/
@[simp, grind =] lemma ofIdealEq_symm {I J : Ideal R} (hIJ : I = J) :
    (ofIdealEq hIJ).symm = ofIdealEq hIJ.symm :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Finite-level evaluation of `(AdicCompletion.ofIdealEq hIJ).symm` modulo $I^n$. -/
@[grind =] lemma evalₐ_ofIdealEq_symm {I J : Ideal R} (hIJ : I = J)
    (x : AdicCompletion J R) (n : ℕ) :
    evalₐ I n ((ofIdealEq hIJ).symm x) =
      Ideal.Quotient.factorₐ R (Ideal.pow_right_mono hIJ.ge n) (evalₐ J n x) := by
  rw [ofIdealEq_symm, evalₐ_ofIdealEq]

end IdealInclusion

end AdicCompletion

namespace HabiroRing

open scoped Polynomial

section PowSubOneCompletionMaps

variable (A : Type*) [CommRing A]

/-- The principal ideal $J_m(A) = (X^m - 1) \subseteq A[X]$. -/
noncomputable def powSubOneIdeal (m : ℕ) : Ideal A[X] :=
  Ideal.span {(Polynomial.X : A[X]) ^ m - 1}

/-- Explicit unfolding of `HabiroRing.powSubOneIdeal` as the principal ideal $(X^m - 1)$. -/
lemma powSubOneIdeal_def (m : ℕ) :
    powSubOneIdeal A m = Ideal.span {(Polynomial.X : A[X]) ^ m - 1} := rfl

/-- Divisibility antitonicity of `HabiroRing.powSubOneIdeal`: if $m \mid n$, then
$J_n(A) \subseteq J_m(A)$ in $A[X]$. -/
lemma powSubOneIdeal_le_of_dvd {m n : ℕ} (h : m ∣ n) :
    powSubOneIdeal A n ≤ powSubOneIdeal A m := by
  rw [powSubOneIdeal_def, powSubOneIdeal_def, Ideal.span_singleton_le_span_singleton]
  rcases h with ⟨r, rfl⟩
  exact ⟨QAnalogue.qInt ((Polynomial.X : A[X]) ^ m) r,
    QAnalogue.pow_sub_one_eq_mul_qInt Polynomial.X m r⟩

/-- For $m \ge 1$ and $k \in \mathbb{N}$, $I_{m k}(A) \subseteq J_m(A)^k$ in $A[X]$. -/
lemma pochhammerIdeal_mul_le_powSubOneIdeal_pow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    pochhammerIdeal A (m * k) ≤ powSubOneIdeal A m ^ k := by
  rw [pochhammerIdeal_def, powSubOneIdeal_def, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_span_singleton]
  exact QAnalogue.X_pow_sub_one_pow_dvd_polyQPochhammer A hm (Nat.mul_comm k m).le

/-- Converse factorial cofinality ideal inclusion: $J_{n!}(A)^n \subseteq I_n(A)$ in $A[X]$ for
every $n \in \mathbb{N}$. -/
lemma powSubOneIdeal_factorial_pow_le_pochhammerIdeal (n : ℕ) :
    powSubOneIdeal A n.factorial ^ n ≤ pochhammerIdeal A n := by
  rw [pochhammerIdeal_def, powSubOneIdeal_def, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_span_singleton]
  exact QAnalogue.polyQPochhammer_dvd_X_pow_factorial_sub_one_pow A n

/-- The $(X^m - 1)$-adic completion $\widehat{A[X]}_{(X^m - 1)}$ of $A[X]$. -/
abbrev PowSubOneCompletion (m : ℕ) : Type _ := AdicCompletion (powSubOneIdeal A m) A[X]

/-- Quotient transition $A[X]$-algebra map $Q_{m k}(A) \to_{\mathrm{Alg}} A[X] / (X^m - 1)^k$ for
$m \ge 1$. -/
noncomputable def levelToPowSubOnePow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    LevelQuotient A (m * k) →ₐ[A[X]] A[X] ⧸ powSubOneIdeal A m ^ k :=
  Ideal.Quotient.factorₐ A[X] (pochhammerIdeal_mul_le_powSubOneIdeal_pow A hm k)

/-- Explicit unfolding of `HabiroRing.levelToPowSubOnePow` via `Ideal.Quotient.factorₐ`. -/
lemma levelToPowSubOnePow_def {m : ℕ} (hm : 0 < m) (k : ℕ) :
    levelToPowSubOnePow A hm k =
      Ideal.Quotient.factorₐ A[X] (pochhammerIdeal_mul_le_powSubOneIdeal_pow A hm k) := rfl

/-- Evaluation of `HabiroRing.levelToPowSubOnePow` on a polynomial class `HabiroRing.mkLevel`. -/
@[simp, grind =] lemma levelToPowSubOnePow_mkLevel {m : ℕ} (hm : 0 < m) (k : ℕ) (p : A[X]) :
    levelToPowSubOnePow A hm k (mkLevel A (m * k) p) =
      Ideal.Quotient.mk (powSubOneIdeal A m ^ k) p := rfl

/-- Projective coherence of `HabiroRing.levelToPowSubOnePow` composed with `HabiroRing.evalLevel`
across exponents $j \le k$. -/
lemma levelToPowSubOnePow_coherent {m : ℕ} (hm : 0 < m) {j k : ℕ} (hjk : j ≤ k) :
    (Ideal.Quotient.factorₐ A[X]
        (Ideal.pow_le_pow_right (I := powSubOneIdeal A m) hjk)).comp
        ((levelToPowSubOnePow A hm k).comp (evalLevel A (m * k))) =
      (levelToPowSubOnePow A hm j).comp (evalLevel A (m * j)) := by
  ext f
  simp only [AlgHom.comp_apply]
  have hmul : m * j ≤ m * k := Nat.mul_le_mul_left m hjk
  rw [← transitionMap_evalLevel hmul f]
  obtain ⟨p, hp⟩ := mkLevel_surjective A (m * k) (evalLevel A (m * k) f)
  rw [← hp, transitionMap_mkLevel, levelToPowSubOnePow_mkLevel, levelToPowSubOnePow_mkLevel]
  rfl

/-- Canonical $(X^m - 1)$-adic completion $A[X]$-algebra homomorphism
$\widehat{\pi}_m : \mathcal{H}_A \to_{\mathrm{Alg}} \widehat{A[X]}_{(X^m - 1)}$ for $m \ge 1$. -/
noncomputable def powSubOneCompletionMap {m : ℕ} (hm : 0 < m) :
    HabiroRing A →ₐ[A[X]] PowSubOneCompletion A m :=
  AdicCompletion.liftAlgHom (powSubOneIdeal A m)
    (fun k ↦ (levelToPowSubOnePow A hm k).comp (evalLevel A (m * k)))
    (fun hjk ↦ levelToPowSubOnePow_coherent A hm hjk)

/-- Explicit unfolding of `HabiroRing.powSubOneCompletionMap` via
`AdicCompletion.liftAlgHom`. -/
lemma powSubOneCompletionMap_def {m : ℕ} (hm : 0 < m) :
    powSubOneCompletionMap A hm =
      AdicCompletion.liftAlgHom (powSubOneIdeal A m)
        (fun k ↦ (levelToPowSubOnePow A hm k).comp (evalLevel A (m * k)))
        (fun hjk ↦ levelToPowSubOnePow_coherent A hm hjk) := rfl

/-- Finite-level evaluation of `HabiroRing.powSubOneCompletionMap` modulo $(X^m - 1)^k$. -/
@[simp, grind =] lemma evalₐ_powSubOneCompletionMap {m : ℕ} (hm : 0 < m) (k : ℕ)
    (f : HabiroRing A) :
    AdicCompletion.evalₐ (powSubOneIdeal A m) k (powSubOneCompletionMap A hm f) =
      levelToPowSubOnePow A hm k (evalLevel A (m * k) f) :=
  AdicCompletion.evalₐ_liftAlgHom _ _ _ k f

/-- Action of `HabiroRing.powSubOneCompletionMap` on polynomial elements
$p(q) \in \mathcal{H}_A$. -/
@[grind =] lemma powSubOneCompletionMap_algebraMap_polynomial {m : ℕ} (hm : 0 < m) (p : A[X]) :
    powSubOneCompletionMap A hm (algebraMap A[X] (HabiroRing A) p) =
      algebraMap A[X] (PowSubOneCompletion A m) p :=
  (powSubOneCompletionMap A hm).commutes p

/-- Image of `HabiroRing.q` under `HabiroRing.powSubOneCompletionMap`: $\widehat{\pi}_m(q) = X$. -/
@[simp, grind =] lemma powSubOneCompletionMap_q {m : ℕ} (hm : 0 < m) :
    powSubOneCompletionMap A hm (q A) =
      algebraMap A[X] (PowSubOneCompletion A m) Polynomial.X := by
  rw [q_def, powSubOneCompletionMap_algebraMap_polynomial]

/-- Divisibility transition $A[X]$-algebra homomorphism
$\rho_{m, n} : \widehat{A[X]}_{(X^n - 1)} \to_{\mathrm{Alg}} \widehat{A[X]}_{(X^m - 1)}$ whenever
$m \mid n$. -/
noncomputable def powSubOneTransitionMap {m n : ℕ} (h : m ∣ n) :
    PowSubOneCompletion A n →ₐ[A[X]] PowSubOneCompletion A m :=
  AdicCompletion.ofIdealLe (powSubOneIdeal_le_of_dvd A h)

/-- Explicit unfolding of `HabiroRing.powSubOneTransitionMap` via `AdicCompletion.ofIdealLe`. -/
lemma powSubOneTransitionMap_def {m n : ℕ} (h : m ∣ n) :
    powSubOneTransitionMap A h = AdicCompletion.ofIdealLe (powSubOneIdeal_le_of_dvd A h) := rfl

/-- Finite-level evaluation of `HabiroRing.powSubOneTransitionMap` modulo $(X^m - 1)^k$. -/
@[simp, grind =] lemma evalₐ_powSubOneTransitionMap {m n : ℕ} (h : m ∣ n) (k : ℕ)
    (x : PowSubOneCompletion A n) :
    AdicCompletion.evalₐ (powSubOneIdeal A m) k (powSubOneTransitionMap A h x) =
      Ideal.Quotient.factorₐ A[X]
        (Ideal.pow_right_mono (powSubOneIdeal_le_of_dvd A h) k)
        (AdicCompletion.evalₐ (powSubOneIdeal A n) k x) := by
  rw [powSubOneTransitionMap_def, AdicCompletion.evalₐ_ofIdealLe]

/-- Pointwise reflexivity $\rho_{m, m}(x) = x$ of `HabiroRing.powSubOneTransitionMap`. -/
@[simp, grind =] lemma powSubOneTransitionMap_rfl (m : ℕ) (x : PowSubOneCompletion A m) :
    powSubOneTransitionMap A (dvd_refl m) x = x := by
  rw [powSubOneTransitionMap_def, AdicCompletion.ofIdealLe_self_apply]

/-- Pointwise functoriality $\rho_{d, m}(\rho_{m, n}(x)) = \rho_{d, n}(x)$ of
`HabiroRing.powSubOneTransitionMap` along $d \mid m \mid n$. -/
@[simp, grind =] lemma powSubOneTransitionMap_trans {d m n : ℕ} (hdm : d ∣ m) (hmn : m ∣ n)
    (x : PowSubOneCompletion A n) :
    powSubOneTransitionMap A hdm (powSubOneTransitionMap A hmn x) =
      powSubOneTransitionMap A (dvd_trans hdm hmn) x := by
  rw [powSubOneTransitionMap_def, powSubOneTransitionMap_def, powSubOneTransitionMap_def,
    AdicCompletion.ofIdealLe_trans]

/-- Pointwise compatibility $\rho_{m, n}(\widehat{\pi}_n(f)) = \widehat{\pi}_m(f)$ for $m \mid n$
with $m, n \ge 1$. -/
@[simp, grind =] theorem powSubOneTransitionMap_powSubOneCompletionMap {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (h : m ∣ n) (f : HabiroRing A) :
    powSubOneTransitionMap A h (powSubOneCompletionMap A hn f) =
      powSubOneCompletionMap A hm f := by
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  have hle : m * k ≤ n * k := Nat.mul_le_mul_right k (Nat.le_of_dvd hn h)
  obtain ⟨p, hp⟩ := mkLevel_surjective A (n * k) (evalLevel A (n * k) f)
  have hm_eq : evalLevel A (m * k) f = mkLevel A (m * k) p := by
    rw [← transitionMap_evalLevel hle f, ← hp, transitionMap_mkLevel]
  rw [evalₐ_powSubOneTransitionMap, evalₐ_powSubOneCompletionMap, evalₐ_powSubOneCompletionMap,
    hm_eq, ← hp, levelToPowSubOnePow_mkLevel, levelToPowSubOnePow_mkLevel, factorₐ_mk_eq]

end PowSubOneCompletionMaps

section DivisibilityCompletionLimit

variable (A : Type*) [CommRing A]

/-- The $A[X]$-subalgebra of divisibility-coherent threads in
$\prod_{m : \mathbb{N}_+} \widehat{A[X]}_{(X^m - 1)}$. -/
noncomputable def divisibilityCompletionSubalgebra :
    Subalgebra A[X] (∀ m : ℕ+, PowSubOneCompletion A m.1) where
  carrier := {y | ∀ ⦃m n : ℕ+⦄ (h : m.1 ∣ n.1), powSubOneTransitionMap A h (y n) = y m}
  mul_mem' {y z} hy hz m n h := by
    change powSubOneTransitionMap A h (y n * z n) = y m * z m
    rw [map_mul, hy h, hz h]
  one_mem' _ _ h := map_one (powSubOneTransitionMap A h)
  add_mem' {y z} hy hz m n h := by
    change powSubOneTransitionMap A h (y n + z n) = y m + z m
    rw [map_add, hy h, hz h]
  zero_mem' _ _ h := map_zero (powSubOneTransitionMap A h)
  algebraMap_mem' p _ _ h := by
    simp only [Pi.algebraMap_apply]
    exact (powSubOneTransitionMap A h).commutes p

/-- Explicit carrier formula for `HabiroRing.divisibilityCompletionSubalgebra`. -/
lemma divisibilityCompletionSubalgebra_def :
    (divisibilityCompletionSubalgebra A).carrier =
      {y | ∀ ⦃m n : ℕ+⦄ (h : m.1 ∣ n.1), powSubOneTransitionMap A h (y n) = y m} := rfl

/-- Membership characterization for `HabiroRing.divisibilityCompletionSubalgebra`. -/
@[grind =] lemma mem_divisibilityCompletionSubalgebra
    (y : ∀ m : ℕ+, PowSubOneCompletion A m.1) :
    y ∈ divisibilityCompletionSubalgebra A ↔
      ∀ ⦃m n : ℕ+⦄ (h : m.1 ∣ n.1), powSubOneTransitionMap A h (y n) = y m := Iff.rfl

/-- The divisibility-completion projective limit
$\varprojlim_{m \in (\mathbb{N}_+, \mid)} \widehat{A[X]}_{(X^m - 1)}$ over `A`. -/
def DivisibilityCompletionLimit : Type _ := divisibilityCompletionSubalgebra A

/-- Commutative ring structure on `HabiroRing.DivisibilityCompletionLimit`. -/
noncomputable instance instCommRingDivisibilityCompletionLimit :
    CommRing (DivisibilityCompletionLimit A) := (divisibilityCompletionSubalgebra A).toCommRing

/-- Canonical $A[X]$-algebra structure on `HabiroRing.DivisibilityCompletionLimit`. -/
noncomputable instance instAlgebraPolynomialDivisibilityCompletionLimit :
    Algebra A[X] (DivisibilityCompletionLimit A) := (divisibilityCompletionSubalgebra A).algebra

/-- Canonical $A$-algebra structure on `HabiroRing.DivisibilityCompletionLimit`. -/
noncomputable instance instAlgebraDivisibilityCompletionLimit :
    Algebra A (DivisibilityCompletionLimit A) :=
  RingHom.toAlgebra ((algebraMap A[X] (DivisibilityCompletionLimit A)).comp Polynomial.C)

/-- Scalar tower compatibility $A \to A[X] \to
\varprojlim_{m \in (\mathbb{N}_+, \mid)} \widehat{A[X]}_{(X^m - 1)}$. -/
instance instIsScalarTowerDivisibilityCompletionLimit :
    IsScalarTower A A[X] (DivisibilityCompletionLimit A) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Coordinate projection at $m \in \mathbb{N}_+$ from `HabiroRing.DivisibilityCompletionLimit` to
$\widehat{A[X]}_{(X^m - 1)}$ as an $A[X]$-algebra homomorphism. -/
noncomputable def evalDivisibility (m : ℕ+) :
    DivisibilityCompletionLimit A →ₐ[A[X]] PowSubOneCompletion A m.1 :=
  (Pi.evalAlgHom A[X] (fun k : ℕ+ ↦ PowSubOneCompletion A k.1) m).comp
    (divisibilityCompletionSubalgebra A).val

/-- Explicit coordinate evaluation of `HabiroRing.evalDivisibility`. -/
lemma evalDivisibility_def (y : DivisibilityCompletionLimit A) (m : ℕ+) :
    evalDivisibility A m y = y.1 m := rfl

/-- Divisibility compatibility of `HabiroRing.evalDivisibility` along $m \mid n$. -/
@[simp, grind =] lemma powSubOneTransitionMap_evalDivisibility {m n : ℕ+} (h : m.1 ∣ n.1)
    (y : DivisibilityCompletionLimit A) :
    powSubOneTransitionMap A h (evalDivisibility A n y) = evalDivisibility A m y := y.2 h

end DivisibilityCompletionLimit

section DivisibilityCompletionLimitExt

/-- Extensionality for elements of `HabiroRing.DivisibilityCompletionLimit` across all indices
$m \in \mathbb{N}_+$. -/
@[ext] lemma DivisibilityCompletionLimit.ext {A : Type*} [CommRing A]
    {y₁ y₂ : DivisibilityCompletionLimit A}
    (h : ∀ m : ℕ+, evalDivisibility A m y₁ = evalDivisibility A m y₂) : y₁ = y₂ :=
  Subtype.ext (funext h)

end DivisibilityCompletionLimitExt

section DivisibilityCompletionCofinality

variable (A : Type*) [CommRing A]

/-- Forward $A[X]$-algebra homomorphism
$\Phi_A : \mathcal{H}_A \to_{\mathrm{Alg}}
\varprojlim_{m \in (\mathbb{N}_+, \mid)} \widehat{A[X]}_{(X^m - 1)}$ assembling
`HabiroRing.powSubOneCompletionMap` across $m \in \mathbb{N}_+$. -/
noncomputable def toDivisibilityCompletionLimit :
    HabiroRing A →ₐ[A[X]] DivisibilityCompletionLimit A where
  toFun f := ⟨fun m ↦ powSubOneCompletionMap A m.2 f,
    fun m n h ↦ powSubOneTransitionMap_powSubOneCompletionMap A m.2 n.2 h f⟩
  map_one' := DivisibilityCompletionLimit.ext fun m ↦ map_one (powSubOneCompletionMap A m.2)
  map_mul' f g := DivisibilityCompletionLimit.ext fun m ↦
    map_mul (powSubOneCompletionMap A m.2) f g
  map_zero' := DivisibilityCompletionLimit.ext fun m ↦ map_zero (powSubOneCompletionMap A m.2)
  map_add' f g := DivisibilityCompletionLimit.ext fun m ↦
    map_add (powSubOneCompletionMap A m.2) f g
  commutes' p := DivisibilityCompletionLimit.ext fun m ↦
    (powSubOneCompletionMap A m.2).commutes p

/-- Explicit thread formula for `HabiroRing.toDivisibilityCompletionLimit`. -/
lemma toDivisibilityCompletionLimit_def (f : HabiroRing A) :
    toDivisibilityCompletionLimit A f =
      ⟨fun m ↦ powSubOneCompletionMap A m.2 f,
       fun m n h ↦ powSubOneTransitionMap_powSubOneCompletionMap A m.2 n.2 h f⟩ := rfl

/-- Coordinate projection of `HabiroRing.toDivisibilityCompletionLimit` at $m \in \mathbb{N}_+$. -/
@[simp, grind =] lemma evalDivisibility_toDivisibilityCompletionLimit (m : ℕ+)
    (f : HabiroRing A) :
    evalDivisibility A m (toDivisibilityCompletionLimit A f) =
      powSubOneCompletionMap A m.2 f := rfl

/-- Finite-level projection from `HabiroRing.DivisibilityCompletionLimit` to
`HabiroRing.LevelQuotient` induced by $(X; X)_n \mid (X^{n!} - 1)^n$. -/
noncomputable def divisibilityLevelMap (n : ℕ) :
    DivisibilityCompletionLimit A →ₐ[A[X]] LevelQuotient A n :=
  (Ideal.Quotient.factorₐ A[X] (powSubOneIdeal_factorial_pow_le_pochhammerIdeal A n)).comp
    ((AdicCompletion.evalₐ (powSubOneIdeal A n.factorial) n).comp
      (evalDivisibility A ⟨n.factorial, Nat.factorial_pos n⟩))

/-- Explicit unfolding of `HabiroRing.divisibilityLevelMap`. -/
lemma divisibilityLevelMap_def (n : ℕ) :
    divisibilityLevelMap A n =
      (Ideal.Quotient.factorₐ A[X] (powSubOneIdeal_factorial_pow_le_pochhammerIdeal A n)).comp
        ((AdicCompletion.evalₐ (powSubOneIdeal A n.factorial) n).comp
          (evalDivisibility A ⟨n.factorial, Nat.factorial_pos n⟩)) := rfl

/-- Pointwise evaluation formula for `HabiroRing.divisibilityLevelMap`. -/
@[simp, grind =] lemma divisibilityLevelMap_apply (n : ℕ) (y : DivisibilityCompletionLimit A) :
    divisibilityLevelMap A n y =
      Ideal.Quotient.factorₐ A[X] (powSubOneIdeal_factorial_pow_le_pochhammerIdeal A n)
        (AdicCompletion.evalₐ (powSubOneIdeal A n.factorial) n
          (evalDivisibility A ⟨n.factorial, Nat.factorial_pos n⟩ y)) := rfl

/-- Projective coherence of `HabiroRing.divisibilityLevelMap` across Habiro levels $m \le n$. -/
lemma divisibilityLevelMap_coherent {m n : ℕ} (hle : m ≤ n)
    (y : DivisibilityCompletionLimit A) :
    transitionMap A hle (divisibilityLevelMap A n y) = divisibilityLevelMap A m y := by
  let pm : ℕ+ := ⟨m.factorial, Nat.factorial_pos m⟩
  let pn : ℕ+ := ⟨n.factorial, Nat.factorial_pos n⟩
  have hy := powSubOneTransitionMap_evalDivisibility A (m := pm) (n := pn)
    (Nat.factorial_dvd_factorial hle) y
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (powSubOneIdeal A n.factorial) n (evalDivisibility A pn y))
  have hm_n :
      AdicCompletion.evalₐ (powSubOneIdeal A m.factorial) n (evalDivisibility A pm y) =
        Ideal.Quotient.mk (powSubOneIdeal A m.factorial ^ n) p := by
    rw [← hy, evalₐ_powSubOneTransitionMap, ← hp, factorₐ_mk_eq]
  have hm_m :
      AdicCompletion.evalₐ (powSubOneIdeal A m.factorial) m (evalDivisibility A pm y) =
        Ideal.Quotient.mk (powSubOneIdeal A m.factorial ^ m) p := by
    rw [← factorₐ_evalₐ_of_le hle (evalDivisibility A pm y), hm_n, factorₐ_mk_eq]
  rw [divisibilityLevelMap_apply, divisibilityLevelMap_apply]
  change transitionMap A hle
      (Ideal.Quotient.factorₐ A[X] (powSubOneIdeal_factorial_pow_le_pochhammerIdeal A n)
        (AdicCompletion.evalₐ (powSubOneIdeal A n.factorial) n (evalDivisibility A pn y))) =
    Ideal.Quotient.factorₐ A[X] (powSubOneIdeal_factorial_pow_le_pochhammerIdeal A m)
      (AdicCompletion.evalₐ (powSubOneIdeal A m.factorial) m (evalDivisibility A pm y))
  rw [← hp, hm_m, factorₐ_mk_eq, factorₐ_mk_eq, ← mkLevel_def, ← mkLevel_def, transitionMap_mkLevel]

/-- Inverse $A[X]$-algebra homomorphism
$\Psi_A : \varprojlim_{m \in (\mathbb{N}_+, \mid)} \widehat{A[X]}_{(X^m - 1)} \to_{\mathrm{Alg}}
\mathcal{H}_A$ constructed via factorial cofinality $(X; X)_n \mid (X^{n!} - 1)^n$. -/
noncomputable def ofDivisibilityCompletionLimit :
    DivisibilityCompletionLimit A →ₐ[A[X]] HabiroRing A where
  toFun y := ⟨fun n ↦ divisibilityLevelMap A n y,
    fun _ _ hle ↦ divisibilityLevelMap_coherent A hle y⟩
  map_one' := ext fun n ↦ map_one (divisibilityLevelMap A n)
  map_mul' y z := ext fun n ↦ map_mul (divisibilityLevelMap A n) y z
  map_zero' := ext fun n ↦ map_zero (divisibilityLevelMap A n)
  map_add' y z := ext fun n ↦ map_add (divisibilityLevelMap A n) y z
  commutes' p := ext fun n ↦ (divisibilityLevelMap A n).commutes p

/-- Explicit thread formula for `HabiroRing.ofDivisibilityCompletionLimit`. -/
lemma ofDivisibilityCompletionLimit_def (y : DivisibilityCompletionLimit A) :
    ofDivisibilityCompletionLimit A y =
      ⟨fun n ↦ divisibilityLevelMap A n y,
       fun _ _ hle ↦ divisibilityLevelMap_coherent A hle y⟩ := rfl

/-- Level-$n$ projection of `HabiroRing.ofDivisibilityCompletionLimit`. -/
@[simp, grind =] lemma evalLevel_ofDivisibilityCompletionLimit
    (y : DivisibilityCompletionLimit A) (n : ℕ) :
    evalLevel A n (ofDivisibilityCompletionLimit A y) =
      Ideal.Quotient.factorₐ A[X] (powSubOneIdeal_factorial_pow_le_pochhammerIdeal A n)
        (AdicCompletion.evalₐ (powSubOneIdeal A n.factorial) n
          (evalDivisibility A ⟨n.factorial, Nat.factorial_pos n⟩ y)) := rfl

/-- Left inverse identity $\Psi_A \circ \Phi_A = \mathrm{id}_{\mathcal{H}_A}$ on `HabiroRing`. -/
lemma ofDivisibilityCompletionLimit_comp_to :
    (ofDivisibilityCompletionLimit A).comp (toDivisibilityCompletionLimit A) =
      AlgHom.id A[X] (HabiroRing A) := by
  refine AlgHom.ext fun f ↦ ext_pos fun n _ ↦ ?_
  let pn : ℕ+ := ⟨n.factorial, Nat.factorial_pos n⟩
  rw [AlgHom.comp_apply, AlgHom.id_apply, evalLevel_ofDivisibilityCompletionLimit,
    evalDivisibility_toDivisibilityCompletionLimit A pn f, evalₐ_powSubOneCompletionMap]
  have hle : n ≤ n.factorial * n := Nat.le_mul_of_pos_left n (Nat.factorial_pos n)
  obtain ⟨p, hp⟩ := mkLevel_surjective A (n.factorial * n) (evalLevel A (n.factorial * n) f)
  have hn_eq : evalLevel A n f = mkLevel A n p := by
    rw [← transitionMap_evalLevel hle f, ← hp, transitionMap_mkLevel]
  change Ideal.Quotient.factorₐ A[X] (powSubOneIdeal_factorial_pow_le_pochhammerIdeal A n)
      (levelToPowSubOnePow A (Nat.factorial_pos n) n (evalLevel A (n.factorial * n) f)) =
    evalLevel A n f
  rw [← hp, levelToPowSubOnePow_mkLevel, factorₐ_mk_eq, hn_eq, mkLevel_def]

/-- Right inverse identity $\Phi_A \circ \Psi_A = \mathrm{id}$ on
`HabiroRing.DivisibilityCompletionLimit`. -/
lemma toDivisibilityCompletionLimit_comp_of :
    (toDivisibilityCompletionLimit A).comp (ofDivisibilityCompletionLimit A) =
      AlgHom.id A[X] (DivisibilityCompletionLimit A) := by
  refine AlgHom.ext fun y ↦ DivisibilityCompletionLimit.ext fun m ↦ ?_
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, evalDivisibility_toDivisibilityCompletionLimit,
    evalₐ_powSubOneCompletionMap]
  let N : ℕ := m.1 * k + m.1
  have hmN : m.1 ≤ N := Nat.le_add_left m.1 (m.1 * k)
  have hmkN : m.1 * k ≤ N := Nat.le_add_right (m.1 * k) m.1
  have hkN : k ≤ N := le_trans (Nat.le_mul_of_pos_left k m.2) hmkN
  let pN : ℕ+ := ⟨N.factorial, Nat.factorial_pos N⟩
  have hy := powSubOneTransitionMap_evalDivisibility A (m := m) (n := pN)
    (Nat.dvd_factorial m.2 hmN) y
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (powSubOneIdeal A N.factorial) N (evalDivisibility A pN y))
  have hlevN : evalLevel A N (ofDivisibilityCompletionLimit A y) = mkLevel A N p := by
    rw [evalLevel_ofDivisibilityCompletionLimit]
    change Ideal.Quotient.factorₐ A[X] (powSubOneIdeal_factorial_pow_le_pochhammerIdeal A N)
        (AdicCompletion.evalₐ (powSubOneIdeal A N.factorial) N (evalDivisibility A pN y)) =
      mkLevel A N p
    rw [← hp, factorₐ_mk_eq, mkLevel_def]
  have hlev_mk : evalLevel A (m.1 * k) (ofDivisibilityCompletionLimit A y) =
      mkLevel A (m.1 * k) p := by
    rw [← transitionMap_evalLevel hmkN (ofDivisibilityCompletionLimit A y), hlevN,
      transitionMap_mkLevel]
  have hym_N :
      AdicCompletion.evalₐ (powSubOneIdeal A m.1) N (evalDivisibility A m y) =
        Ideal.Quotient.mk (powSubOneIdeal A m.1 ^ N) p := by
    rw [← hy, evalₐ_powSubOneTransitionMap, ← hp, factorₐ_mk_eq]
  have hym_k :
      AdicCompletion.evalₐ (powSubOneIdeal A m.1) k (evalDivisibility A m y) =
        Ideal.Quotient.mk (powSubOneIdeal A m.1 ^ k) p := by
    rw [← factorₐ_evalₐ_of_le hkN (evalDivisibility A m y), hym_N, factorₐ_mk_eq]
  rw [hlev_mk, levelToPowSubOnePow_mkLevel, hym_k]

/-- Canonical $A[X]$-algebra cofinality isomorphism
$\mathcal{H}_A \simeq_{\mathrm{Alg}}
\varprojlim_{m \in (\mathbb{N}_+, \mid)} \widehat{A[X]}_{(X^m - 1)}$. -/
noncomputable def divisibilityCompletionAlgEquiv :
    HabiroRing A ≃ₐ[A[X]] DivisibilityCompletionLimit A :=
  AlgEquiv.ofAlgHom (toDivisibilityCompletionLimit A) (ofDivisibilityCompletionLimit A)
    (toDivisibilityCompletionLimit_comp_of A) (ofDivisibilityCompletionLimit_comp_to A)

/-- Explicit forward evaluation of `HabiroRing.divisibilityCompletionAlgEquiv`. -/
lemma divisibilityCompletionAlgEquiv_def (f : HabiroRing A) :
    divisibilityCompletionAlgEquiv A f = toDivisibilityCompletionLimit A f := rfl

/-- Explicit inverse evaluation of `HabiroRing.divisibilityCompletionAlgEquiv`. -/
lemma divisibilityCompletionAlgEquiv_symm_def (y : DivisibilityCompletionLimit A) :
    (divisibilityCompletionAlgEquiv A).symm y = ofDivisibilityCompletionLimit A y := rfl

/-- Coordinate projection of `HabiroRing.divisibilityCompletionAlgEquiv` at $m \in \mathbb{N}_+$. -/
@[simp, grind =] lemma evalDivisibility_divisibilityCompletionAlgEquiv (m : ℕ+)
    (f : HabiroRing A) :
    evalDivisibility A m (divisibilityCompletionAlgEquiv A f) =
      powSubOneCompletionMap A m.2 f := rfl

/-- Level-$n$ projection of the inverse of `HabiroRing.divisibilityCompletionAlgEquiv`. -/
@[simp, grind =] lemma evalLevel_divisibilityCompletionAlgEquiv_symm
    (y : DivisibilityCompletionLimit A) (n : ℕ) :
    evalLevel A n ((divisibilityCompletionAlgEquiv A).symm y) =
      Ideal.Quotient.factorₐ A[X] (powSubOneIdeal_factorial_pow_le_pochhammerIdeal A n)
        (AdicCompletion.evalₐ (powSubOneIdeal A n.factorial) n
          (evalDivisibility A ⟨n.factorial, Nat.factorial_pos n⟩ y)) := rfl

end DivisibilityCompletionCofinality

section LevelOneTaylorBridges

variable (A : Type*) [CommRing A]

/-- At $m = 1$, `HabiroRing.powSubOneIdeal` coincides with $(X - C(1)) \subseteq A[X]$. -/
lemma powSubOneIdeal_one_eq_span_X_sub_C_one :
    powSubOneIdeal A 1 = Ideal.span {Polynomial.X - Polynomial.C (1 : A)} := by
  rw [powSubOneIdeal_def, pow_one, map_one]

/-- Canonical $A[X]$-algebra identification between $\widehat{A[X]}_{(\Phi_1(X))}$ and
$\widehat{A[X]}_{(X - C(1))}$. -/
noncomputable def cyclotomicCompletionOneAlgEquiv :
    AdicCompletion (Ideal.span {Polynomial.cyclotomic 1 A}) A[X] ≃ₐ[A[X]]
      AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) A[X] :=
  AdicCompletion.ofIdealEq (by rw [Polynomial.cyclotomic_one, map_one])

/-- Explicit unfolding of `HabiroRing.cyclotomicCompletionOneAlgEquiv` via
`AdicCompletion.ofIdealEq`. -/
lemma cyclotomicCompletionOneAlgEquiv_def :
    cyclotomicCompletionOneAlgEquiv A =
      AdicCompletion.ofIdealEq (by rw [Polynomial.cyclotomic_one, map_one]) := rfl

/-- Explicit unfolding of `(HabiroRing.cyclotomicCompletionOneAlgEquiv A).symm` via
`AdicCompletion.ofIdealEq`. -/
lemma cyclotomicCompletionOneAlgEquiv_symm_def :
    (cyclotomicCompletionOneAlgEquiv A).symm =
      AdicCompletion.ofIdealEq (by rw [Polynomial.cyclotomic_one, map_one]) := by
  rw [cyclotomicCompletionOneAlgEquiv_def, AdicCompletion.ofIdealEq_symm]

/-- Finite-level evaluation of `HabiroRing.cyclotomicCompletionOneAlgEquiv` modulo
$(X - C(1))^n$. -/
@[simp, grind =] lemma evalₐ_cyclotomicCompletionOneAlgEquiv
    (x : AdicCompletion (Ideal.span {Polynomial.cyclotomic 1 A}) A[X]) (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) n
        (cyclotomicCompletionOneAlgEquiv A x) =
      Ideal.Quotient.factorₐ A[X]
        (Ideal.pow_right_mono
          (by rw [Polynomial.cyclotomic_one, map_one] :
            Ideal.span {Polynomial.cyclotomic 1 A} ≤
              Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) n)
        (AdicCompletion.evalₐ (Ideal.span {Polynomial.cyclotomic 1 A}) n x) := by
  rw [cyclotomicCompletionOneAlgEquiv_def, AdicCompletion.evalₐ_ofIdealEq]

/-- Finite-level evaluation of `(HabiroRing.cyclotomicCompletionOneAlgEquiv A).symm` modulo
$(\Phi_1(X))^n$. -/
@[simp, grind =] lemma evalₐ_cyclotomicCompletionOneAlgEquiv_symm
    (x : AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) A[X]) (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {Polynomial.cyclotomic 1 A}) n
        ((cyclotomicCompletionOneAlgEquiv A).symm x) =
      Ideal.Quotient.factorₐ A[X]
        (Ideal.pow_right_mono
          (by rw [Polynomial.cyclotomic_one, map_one] :
            Ideal.span {Polynomial.X - Polynomial.C (1 : A)} ≤
              Ideal.span {Polynomial.cyclotomic 1 A}) n)
        (AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) n x) := by
  rw [cyclotomicCompletionOneAlgEquiv_symm_def, AdicCompletion.evalₐ_ofIdealEq]

/-- Canonical $A[X]$-algebra identification between $\widehat{A[X]}_{(X^1 - 1)}$ and
$\widehat{A[X]}_{(X - C(1))}$. -/
noncomputable def powSubOneCompletionOneAlgEquiv :
    PowSubOneCompletion A 1 ≃ₐ[A[X]]
      AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) A[X] :=
  AdicCompletion.ofIdealEq (powSubOneIdeal_one_eq_span_X_sub_C_one A)

/-- Explicit unfolding of `HabiroRing.powSubOneCompletionOneAlgEquiv` via
`AdicCompletion.ofIdealEq`. -/
lemma powSubOneCompletionOneAlgEquiv_def :
    powSubOneCompletionOneAlgEquiv A =
      AdicCompletion.ofIdealEq (powSubOneIdeal_one_eq_span_X_sub_C_one A) := rfl

/-- Explicit unfolding of `(HabiroRing.powSubOneCompletionOneAlgEquiv A).symm` via
`AdicCompletion.ofIdealEq`. -/
lemma powSubOneCompletionOneAlgEquiv_symm_def :
    (powSubOneCompletionOneAlgEquiv A).symm =
      AdicCompletion.ofIdealEq (powSubOneIdeal_one_eq_span_X_sub_C_one A).symm := by
  rw [powSubOneCompletionOneAlgEquiv_def, AdicCompletion.ofIdealEq_symm]

/-- Finite-level evaluation of `HabiroRing.powSubOneCompletionOneAlgEquiv` modulo
$(X - C(1))^n$. -/
@[simp, grind =] lemma evalₐ_powSubOneCompletionOneAlgEquiv (x : PowSubOneCompletion A 1)
    (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) n
        (powSubOneCompletionOneAlgEquiv A x) =
      Ideal.Quotient.factorₐ A[X]
        (Ideal.pow_right_mono (powSubOneIdeal_one_eq_span_X_sub_C_one A).le n)
        (AdicCompletion.evalₐ (powSubOneIdeal A 1) n x) := by
  rw [powSubOneCompletionOneAlgEquiv_def, AdicCompletion.evalₐ_ofIdealEq]

/-- Finite-level evaluation of `(HabiroRing.powSubOneCompletionOneAlgEquiv A).symm` modulo
$(X^1 - 1)^n$. -/
@[simp, grind =] lemma evalₐ_powSubOneCompletionOneAlgEquiv_symm
    (x : AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) A[X]) (n : ℕ) :
    AdicCompletion.evalₐ (powSubOneIdeal A 1) n
        ((powSubOneCompletionOneAlgEquiv A).symm x) =
      Ideal.Quotient.factorₐ A[X]
        (Ideal.pow_right_mono (powSubOneIdeal_one_eq_span_X_sub_C_one A).ge n)
        (AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) n x) := by
  rw [powSubOneCompletionOneAlgEquiv_symm_def, AdicCompletion.evalₐ_ofIdealEq]

/-- Compatibility at $m = 1$: `HabiroRing.powSubOneCompletionOneAlgEquiv` after
`HabiroRing.powSubOneCompletionMap` ($\widehat{\pi}_1$) agrees with
`HabiroRing.cyclotomicCompletionOneAlgEquiv` after `HabiroRing.cyclotomicCompletionMap`
($\iota_1$). -/
theorem powSubOneCompletionOneAlgEquiv_powSubOneCompletionMap (f : HabiroRing A) :
    powSubOneCompletionOneAlgEquiv A (powSubOneCompletionMap A Nat.one_pos f) =
      cyclotomicCompletionOneAlgEquiv A (cyclotomicCompletionMap A Nat.one_pos f) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨p, hp⟩ := mkLevel_surjective A (1 * n) (evalLevel A (1 * n) f)
  rw [evalₐ_powSubOneCompletionOneAlgEquiv, evalₐ_powSubOneCompletionMap,
    evalₐ_cyclotomicCompletionOneAlgEquiv, evalₐ_cyclotomicCompletionMap, ← hp,
    levelToPowSubOnePow_mkLevel, levelToCyclotomicPow_mkLevel, factorₐ_mk_eq, factorₐ_mk_eq]

private lemma taylorAdicCompletionAlgEquiv_one_eq_toPowerSeriesAtOne (f : HabiroRing A)
    (x : AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) A[X])
    (hx : ∀ (n : ℕ) (p : A[X]), evalLevel A n f = mkLevel A n p →
      AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C (1 : A)}) n x =
        Ideal.Quotient.mk (Ideal.span {Polynomial.X - Polynomial.C (1 : A)} ^ n) p) :
    taylorAdicCompletionAlgEquiv A 1 x = toPowerSeriesAtOne A f := by
  ext d
  obtain ⟨p, hp⟩ := mkLevel_surjective A (d + 1) (evalLevel A (d + 1) f)
  have hmod1 := mk_pow_taylorAdicCompletionAlgEquiv A 1 (d + 1) p x (hx (d + 1) p hp.symm)
  have hmod2 := mk_pow_toPowerSeriesAtOne A (d + 1) p f hp.symm
  have heq := hmod1.trans hmod2.symm
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff] at heq
  have hd := heq d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at hd

/-- Compatibility bridge at $m = 1$: applying `HabiroRing.taylorAdicCompletionAlgEquiv` at $r = 1$
after `HabiroRing.cyclotomicCompletionMap` at $m = 1$ equals `HabiroRing.toPowerSeriesAtOne`. -/
@[simp, grind =] theorem taylorAdicCompletionAlgEquiv_one_cyclotomicCompletionMap
    (f : HabiroRing A) :
    taylorAdicCompletionAlgEquiv A 1
        (cyclotomicCompletionOneAlgEquiv A (cyclotomicCompletionMap A Nat.one_pos f)) =
      toPowerSeriesAtOne A f := by
  refine taylorAdicCompletionAlgEquiv_one_eq_toPowerSeriesAtOne A f _ fun n p hp ↦ ?_
  have hp1 : evalLevel A (1 * n) f = mkLevel A (1 * n) p := by rwa [Nat.one_mul]
  rw [evalₐ_cyclotomicCompletionOneAlgEquiv, evalₐ_cyclotomicCompletionMap, hp1,
    levelToCyclotomicPow_mkLevel, factorₐ_mk_eq]

/-- Compatibility bridge at $m = 1$: applying `HabiroRing.taylorAdicCompletionAlgEquiv` at $r = 1$
after `HabiroRing.powSubOneCompletionMap` at $m = 1$ equals `HabiroRing.toPowerSeriesAtOne`. -/
@[simp, grind =] theorem taylorAdicCompletionAlgEquiv_one_powSubOneCompletionMap
    (f : HabiroRing A) :
    taylorAdicCompletionAlgEquiv A 1
        (powSubOneCompletionOneAlgEquiv A (powSubOneCompletionMap A Nat.one_pos f)) =
      toPowerSeriesAtOne A f := by
  refine taylorAdicCompletionAlgEquiv_one_eq_toPowerSeriesAtOne A f _ fun n p hp ↦ ?_
  have hp1 : evalLevel A (1 * n) f = mkLevel A (1 * n) p := by rwa [Nat.one_mul]
  rw [evalₐ_powSubOneCompletionOneAlgEquiv, evalₐ_powSubOneCompletionMap, hp1,
    levelToPowSubOnePow_mkLevel, factorₐ_mk_eq]

/-- Nontriviality of `HabiroRing.PowSubOneCompletion` at $m = 1$ over any nontrivial commutative
ring `A`. -/
instance instNontrivialPowSubOneCompletionOne [Nontrivial A] :
    Nontrivial (PowSubOneCompletion A 1) :=
  ((taylorAdicCompletionAlgEquiv A 1).toRingHom.comp
    (powSubOneCompletionOneAlgEquiv A).toRingHom).domain_nontrivial

/-- Nontriviality of `HabiroRing.DivisibilityCompletionLimit` over any nontrivial commutative
ring `A`. -/
instance instNontrivialDivisibilityCompletionLimit [Nontrivial A] :
    Nontrivial (DivisibilityCompletionLimit A) :=
  (evalDivisibility A ⟨1, Nat.one_pos⟩).toRingHom.domain_nontrivial

/-- Non-vacuity witness: `HabiroRing.divisibilityCompletionSubalgebra` over $\mathbb{Z}$ contains
a nonzero divisibility-coherent thread. -/
theorem exists_ne_zero_mem_divisibilityCompletionSubalgebra :
    ∃ y : ∀ m : ℕ+, PowSubOneCompletion ℤ m.1,
      y ≠ 0 ∧ y ∈ divisibilityCompletionSubalgebra ℤ :=
  ⟨1, fun h ↦ one_ne_zero (congrFun h ⟨1, Nat.one_pos⟩),
    (divisibilityCompletionSubalgebra ℤ).one_mem⟩

/-- Non-tautology witness: not every family in
$\prod_{m : \mathbb{N}_+} \widehat{\mathbb{Z}[X]}_{(X^m - 1)}$ belongs to
`HabiroRing.divisibilityCompletionSubalgebra`. -/
theorem exists_not_mem_divisibilityCompletionSubalgebra :
    ∃ y : ∀ m : ℕ+, PowSubOneCompletion ℤ m.1, y ∉ divisibilityCompletionSubalgebra ℤ := by
  classical
  let p₁ : ℕ+ := ⟨1, Nat.one_pos⟩
  let p₂ : ℕ+ := ⟨2, by decide⟩
  refine ⟨fun m ↦ if m = p₁ then 0 else 1, fun hy ↦ ?_⟩
  have h12 := (mem_divisibilityCompletionSubalgebra ℤ _).mp hy (m := p₁) (n := p₂) (one_dvd 2)
  have h2ne : p₂ ≠ p₁ := fun h ↦ by cases congrArg Subtype.val h
  rw [ite_eq_right h2ne, ite_eq_left rfl, map_one] at h12
  exact one_ne_zero h12

end LevelOneTaylorBridges

end HabiroRing
