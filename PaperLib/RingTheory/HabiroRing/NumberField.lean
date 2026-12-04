module

public import PaperLib.RingTheory.HabiroRing.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

import PaperLib.RingTheory.HabiroRing.Cyclotomic

/-!
# Arithmetic Specializations of the Habiro Ring, Root-of-Unity Evaluations, and Number Fields

Every root of unity $\zeta$ ($\zeta^m = 1$, $m \ge 1$) in any commutative $A$-algebra $B$ over a
commutative ring `A` induces both an exact finite-sum $A$-algebra evaluation homomorphism
$\mathrm{ev}_\zeta : \mathcal{H}_A \to_{\mathrm{Alg}} B$ and a formal $(q - \zeta)$-adic Taylor
expansion $\tau_\zeta : \mathcal{H}_A \to_{\mathrm{Alg}} B\llbracket T \rrbracket$ sending
$q \mapsto \zeta + T$. Both maps are independent of the chosen exponent $m \ge 1$ satisfying
$\zeta^m = 1$, evaluate infinite Habiro series $\sum_{k = 0}^\infty c_k(q) (q; q)_k$ as finite
polynomial sums of length $m$, and recover `HabiroRing.toPowerSeriesAtOne` at $\zeta = 1 \in A$.
Specializing $\mathrm{ev}_\zeta$ to $\zeta = 1 \in A$ yields the canonical augmentation
$\varepsilon_A : \mathcal{H}_A \to_{\mathrm{Alg}} A$, which splits the scalar algebra map
$A \to \mathcal{H}_A$ and establishes nontriviality of `HabiroRing` whenever `A` is nontrivial.

Complementing pointwise root-of-unity evaluations, composing `HabiroRing.cyclotomicCompletionMap`
with the residue projection modulo $\Phi_m(X)$ gives the universal cyclotomic quotient
specialization $\overline{\iota}_m : \mathcal{H}_A \to_{\mathrm{Alg}} A[X] / (\Phi_m(X))$.

In the arithmetic setting:
- Kontsevich's Pochhammer series $\kappa_A = \sum_{k = 0}^\infty (q; q)_k \in \mathcal{H}_A$
  (`HabiroRing.kontsevichSeries`) evaluates to $1$ at $q = 1$ and to $3$ at $q = -1$, witnessing
  that $\kappa_{\mathbb{Z}}$ does not lie in the image of $\mathbb{Z} \to \mathcal{H}_{\mathbb{Z}}$.
- For a number field `F` with ring of integers $\mathcal{O}_F$ and absolute discriminant
  $\mathrm{discr}(F) \in \mathbb{Z}$, `HabiroRing.IsAdmissibleInversionParam` characterizes integers
  $\Delta \ne 0$ divisible by both $6$ and $\mathrm{discr}(F)$ (with canonical witness
  $\Delta_F = 6 \cdot \mathrm{discr}(F)$). Inverting $\Delta$ in $\mathcal{O}_F$ forms the
  arithmetic base ring $\mathcal{O}_F[1/\Delta]$ (`HabiroRing.NumberFieldBaseRing`, in which $2$,
  $3$, $6$, and $\mathrm{discr}(F)$ become units when $\Delta$ is admissible) and the nontrivial
  number-field Habiro ring $\mathcal{H}_{\mathcal{O}_F[1/\Delta]}$
  (`HabiroRing.NumberFieldHabiroRing`).

## Main declarations

- `HabiroRing.evalAtRoot`, `HabiroRing.augmentation`: root-of-unity $A$-algebra evaluation
  $\mathrm{ev}_\zeta : \mathcal{H}_A \to_{\mathrm{Alg}} B$ and canonical augmentation
  $\varepsilon_A : \mathcal{H}_A \to_{\mathrm{Alg}} A$ at $q = 1$.
- `HabiroRing.algebraMap_injective`, `HabiroRing.augmentation_surjective`,
  `HabiroRing.instNontrivial`: splitting of scalars $A \to \mathcal{H}_A$ and nontriviality of
  $\mathcal{H}_A$.
- `HabiroRing.taylorAtRootStep`, `HabiroRing.taylorAtRoot`: truncated and full formal
  $(q - \zeta)$-adic Taylor expansion $\tau_\zeta : \mathcal{H}_A \to_{\mathrm{Alg}}
  B\llbracket T \rrbracket$ at an $m$-th root of unity $\zeta \in B$.
- `HabiroRing.evalCyclotomicQuotient`: universal cyclotomic quotient specialization
  $\overline{\iota}_m : \mathcal{H}_A \to_{\mathrm{Alg}} A[X] / (\Phi_m(X))$.
- `HabiroRing.kontsevichSeries`, `HabiroRing.kontsevichSeries_not_mem_range_algebraMap`:
  Kontsevich's Pochhammer series $\kappa_A = \sum_{k = 0}^\infty (q; q)_k$ and non-constant series
  witness in $\mathcal{H}_{\mathbb{Z}}$.
- `HabiroRing.IsAdmissibleInversionParam`, `HabiroRing.canonicalInversionParam`,
  `HabiroRing.NumberFieldBaseRing`, `HabiroRing.NumberFieldHabiroRing`: admissible inversion
  parameters $\Delta \in \mathbb{Z}$, canonical parameter $6 \cdot \mathrm{discr}(F)$, localized
  rings of integers $\mathcal{O}_F[1/\Delta]$, and number-field Habiro rings
  $\mathcal{H}_{\mathcal{O}_F[1/\Delta]}$.
-/

@[expose] public section

namespace HabiroRing

section RootOfUnityEvaluation

open scoped Polynomial

variable (A : Type*) [CommRing A] {B : Type*} [CommRing B] [Algebra A B]

/-- If $\zeta \in B$ satisfies $\zeta^m = 1$ with $m \ge 1$, then evaluating any polynomial in the
level-$m$ Habiro ideal `HabiroRing.pochhammerIdeal` at $\zeta$ yields $0$ in $B$. -/
lemma aeval_eq_zero_of_mem_pochhammerIdeal {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    {p : A[X]} (hp : p ∈ pochhammerIdeal A m) :
    Polynomial.aeval ζ p = 0 := by
  have hdvd : Polynomial.X ^ m - 1 ∣ QAnalogue.polyQPochhammer A m := by
    simpa using QAnalogue.X_pow_sub_one_pow_dvd_polyQPochhammer A hm (Nat.one_mul m).le
  rcases (mem_pochhammerIdeal_iff A).mp hp with ⟨g, rfl⟩
  rcases hdvd with ⟨r, hr⟩
  rw [hr, map_mul, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, hζ, sub_self,
    zero_mul, zero_mul]

/-- Canonical $A$-algebra evaluation homomorphism
$\mathrm{ev}_\zeta : \mathcal{H}_A \to_{\mathrm{Alg}} B$ at an $m$-th root of unity $\zeta \in B$
($\zeta^m = 1$, $m \ge 1$). -/
noncomputable def evalAtRoot {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) :
    HabiroRing A →ₐ[A] B :=
  (Ideal.Quotient.liftₐ (pochhammerIdeal A m) (Polynomial.aeval ζ)
    (fun _ hp ↦ aeval_eq_zero_of_mem_pochhammerIdeal A hm hζ hp)).comp
    ((evalLevel A m).restrictScalars A)

/-- Explicit unfolding of `HabiroRing.evalAtRoot` via `Ideal.Quotient.liftₐ` and
`HabiroRing.evalLevel`. -/
lemma evalAtRoot_def {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) :
    evalAtRoot A hm hζ =
      (Ideal.Quotient.liftₐ (pochhammerIdeal A m) (Polynomial.aeval ζ)
        (fun _ hp ↦ aeval_eq_zero_of_mem_pochhammerIdeal A hm hζ hp)).comp
        ((evalLevel A m).restrictScalars A) := rfl

/-- Characterization of `HabiroRing.evalAtRoot` via any level-$m$ polynomial representative. -/
lemma evalAtRoot_eq_of_evalLevel {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    (f : HabiroRing A) (p : A[X]) (hp : evalLevel A m f = mkLevel A m p) :
    evalAtRoot A hm hζ f = Polynomial.aeval ζ p := by
  rw [mkLevel_def] at hp
  rw [evalAtRoot_def]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hp]
  rfl

/-- Action of `HabiroRing.evalAtRoot` on polynomial elements $p(q) \in \mathcal{H}_A$. -/
@[simp, grind =]
lemma evalAtRoot_algebraMap_polynomial {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    (p : A[X]) :
    evalAtRoot A hm hζ (algebraMap A[X] (HabiroRing A) p) = Polynomial.aeval ζ p :=
  evalAtRoot_eq_of_evalLevel A hm hζ _ p (evalLevel_algebraMap_polynomial m p)

/-- Image of `HabiroRing.q` under `HabiroRing.evalAtRoot`: $\mathrm{ev}_\zeta(q) = \zeta$. -/
@[simp, grind =]
lemma evalAtRoot_q {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) :
    evalAtRoot A hm hζ (q A) = ζ := by
  rw [q_def, evalAtRoot_algebraMap_polynomial, Polynomial.aeval_X]

/-- Independence of `HabiroRing.evalAtRoot` from the choice of exponent $m$: if $\zeta^{m_1} = 1$
and $\zeta^{m_2} = 1$ ($m_1, m_2 \ge 1$), then the induced $A$-algebra evaluations on
$\mathcal{H}_A$ coincide. -/
theorem evalAtRoot_congr {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {ζ : B}
    (hζ₁ : ζ ^ m₁ = 1) (hζ₂ : ζ ^ m₂ = 1) :
    evalAtRoot A hm₁ hζ₁ = evalAtRoot A hm₂ hζ₂ := by
  ext f
  let M := max m₁ m₂
  obtain ⟨p, hp⟩ := mkLevel_surjective A M (evalLevel A M f)
  have hp₁ : evalLevel A m₁ f = mkLevel A m₁ p := by
    rw [← transitionMap_evalLevel (le_max_left m₁ m₂) f, ← hp, transitionMap_mkLevel]
  have hp₂ : evalLevel A m₂ f = mkLevel A m₂ p := by
    rw [← transitionMap_evalLevel (le_max_right m₁ m₂) f, ← hp, transitionMap_mkLevel]
  rw [evalAtRoot_eq_of_evalLevel A hm₁ hζ₁ f p hp₁,
    evalAtRoot_eq_of_evalLevel A hm₂ hζ₂ f p hp₂]

/-- Finite-sum evaluation formula for `HabiroRing.series` at an $m$-th root of unity $\zeta$:
$\mathrm{ev}_\zeta\bigl(\sum_{k = 0}^\infty c_k(q) (q; q)_k\bigr) =
\sum_{k = 0}^{m - 1} c_k(\zeta) (\zeta; \zeta)_k$. -/
@[simp, grind =]
theorem evalAtRoot_series {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) (c : ℕ → A[X]) :
    evalAtRoot A hm hζ (series c) =
      ∑ k ∈ Finset.range m, Polynomial.aeval ζ (c k) * QAnalogue.qPochhammer ζ ζ k := by
  rw [evalAtRoot_eq_of_evalLevel A hm hζ (series c) (seriesPartialSum c m) (evalLevel_series c m),
    seriesPartialSum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, QAnalogue.aeval_polyQPochhammer]

/-- Canonical augmentation $\varepsilon_A : \mathcal{H}_A \to_{\mathrm{Alg}} A$ evaluating at
$q = 1$. -/
noncomputable def augmentation : HabiroRing A →ₐ[A] A :=
  evalAtRoot A Nat.one_pos (one_pow 1)

/-- Explicit unfolding of `HabiroRing.augmentation` as `HabiroRing.evalAtRoot` at $\zeta = 1$. -/
lemma augmentation_def : augmentation A = evalAtRoot A Nat.one_pos (one_pow 1) := rfl

/-- Image of `HabiroRing.q` under `HabiroRing.augmentation`: $\varepsilon_A(q) = 1$. -/
@[simp, grind =]
lemma augmentation_q : augmentation A (q A) = 1 :=
  evalAtRoot_q A Nat.one_pos (one_pow 1)

/-- Splitting identity $\varepsilon_A(\eta_A(a)) = a$ on scalar elements $a \in A$. -/
@[grind =]
lemma augmentation_algebraMap (a : A) :
    augmentation A (algebraMap A (HabiroRing A) a) = a :=
  (augmentation A).commutes a

/-- Injectivity of the scalar structure map $A \to \mathcal{H}_A$ (`algebraMap`) for every
commutative ring `A`. -/
theorem algebraMap_injective : Function.Injective (algebraMap A (HabiroRing A)) :=
  Function.LeftInverse.injective (augmentation_algebraMap A)

/-- Surjectivity of `HabiroRing.augmentation` onto `A`. -/
theorem augmentation_surjective : Function.Surjective (augmentation A) :=
  Function.RightInverse.surjective (augmentation_algebraMap A)

/-- `HabiroRing` is nontrivial whenever the base commutative ring `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (HabiroRing A) :=
  (augmentation_surjective A).nontrivial

end RootOfUnityEvaluation

section RootOfUnityTaylorAndCyclotomicEval

open scoped Polynomial

variable (A : Type*) [CommRing A] {B : Type*} [CommRing B] [Algebra A B]

/-- Substituting $X \mapsto \zeta + T$ into any polynomial in the level-$(m k)$ Habiro ideal
`HabiroRing.pochhammerIdeal` for $\zeta^m = 1$ ($m \ge 1$) vanishes modulo $(T)^k$ in
$B\llbracket T \rrbracket$. -/
lemma aeval_taylor_eq_zero_of_mem_pochhammerIdeal {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    (k : ℕ) {p : A[X]} (hp : p ∈ pochhammerIdeal A (m * k)) :
    ((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries B)} ^ k)).comp
        (Polynomial.aeval (PowerSeries.C ζ + PowerSeries.X))) p = 0 := by
  rcases (mem_pochhammerIdeal_iff A).mp hp with ⟨g, rfl⟩
  have hdvd := QAnalogue.X_pow_sub_one_pow_dvd_polyQPochhammer A hm (Nat.mul_comm k m).le
  rcases hdvd with ⟨r, hr⟩
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries B)} ^ k)
      (Polynomial.aeval (PowerSeries.C ζ + PowerSeries.X)
        (QAnalogue.polyQPochhammer A (m * k) * g)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    hr, map_mul, map_mul, map_pow, map_sub, map_pow, Polynomial.aeval_X, map_one]
  have hconst : PowerSeries.constantCoeff ((PowerSeries.C ζ + PowerSeries.X) ^ m - 1) = 0 := by
    simp [hζ]
  have hX : PowerSeries.X ∣ ((PowerSeries.C ζ + PowerSeries.X) ^ m - 1) :=
    PowerSeries.X_dvd_iff.mpr hconst
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX k) _) _

/-- Level-$k$ truncated Taylor $A$-algebra homomorphism
$\mathcal{H}_A \to_{\mathrm{Alg}} B\llbracket T \rrbracket / (T)^k$ at an $m$-th root of unity
$\zeta \in B$ ($\zeta^m = 1$, $m \ge 1$). -/
noncomputable def taylorAtRootStep {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) (k : ℕ) :
    HabiroRing A →ₐ[A] PowerSeries B ⧸ Ideal.span {(PowerSeries.X : PowerSeries B)} ^ k :=
  (Ideal.Quotient.liftₐ (pochhammerIdeal A (m * k))
    ((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries B)} ^ k)).comp
      (Polynomial.aeval (PowerSeries.C ζ + PowerSeries.X)))
    (fun _ hp ↦ aeval_taylor_eq_zero_of_mem_pochhammerIdeal A hm hζ k hp)).comp
    ((evalLevel A (m * k)).restrictScalars A)

/-- Explicit unfolding of `HabiroRing.taylorAtRootStep` via `Ideal.Quotient.liftₐ` and
`HabiroRing.evalLevel`. -/
lemma taylorAtRootStep_def {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) (k : ℕ) :
    taylorAtRootStep A hm hζ k =
      (Ideal.Quotient.liftₐ (pochhammerIdeal A (m * k))
        ((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries B)} ^ k)).comp
          (Polynomial.aeval (PowerSeries.C ζ + PowerSeries.X)))
        (fun _ hp ↦ aeval_taylor_eq_zero_of_mem_pochhammerIdeal A hm hζ k hp)).comp
        ((evalLevel A (m * k)).restrictScalars A) := rfl

/-- Evaluating `HabiroRing.taylorAtRootStep` on a polynomial $p \in A[X]$ returns the residue class
of $p(\zeta + T)$ modulo $(T)^k$. -/
@[simp, grind =]
lemma taylorAtRootStep_algebraMap_polynomial {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    (k : ℕ) (p : A[X]) :
    taylorAtRootStep A hm hζ k (algebraMap A[X] (HabiroRing A) p) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries B)} ^ k)
        (Polynomial.aeval (PowerSeries.C ζ + PowerSeries.X) p) := by
  rw [taylorAtRootStep_def]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, evalLevel_algebraMap_polynomial,
    mkLevel_def]
  rfl

/-- Characterization of `HabiroRing.taylorAtRootStep` on any element represented by $p \in A[X]$
at Habiro level $m k$. -/
lemma taylorAtRootStep_of_mkLevel {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    (k : ℕ) (p : A[X]) (f : HabiroRing A) (hf : evalLevel A (m * k) f = mkLevel A (m * k) p) :
    taylorAtRootStep A hm hζ k f =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries B)} ^ k)
        (Polynomial.aeval (PowerSeries.C ζ + PowerSeries.X) p) := by
  rw [mkLevel_def] at hf
  rw [taylorAtRootStep_def]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hf]
  rfl

/-- Projective coherence of `HabiroRing.taylorAtRootStep` across truncation orders $j \le k$. -/
lemma taylorAtRoot_coherent {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    {j k : ℕ} (hjk : j ≤ k) :
    (Ideal.Quotient.factorₐ A
        (Ideal.pow_le_pow_right (I := Ideal.span {(PowerSeries.X : PowerSeries B)}) hjk)).comp
        (taylorAtRootStep A hm hζ k) =
      taylorAtRootStep A hm hζ j := by
  ext f
  have hmul : m * j ≤ m * k := Nat.mul_le_mul_left m hjk
  obtain ⟨p, hp⟩ := mkLevel_surjective A (m * k) (evalLevel A (m * k) f)
  have hj : evalLevel A (m * j) f = mkLevel A (m * j) p := by
    rw [← transitionMap_evalLevel hmul f, ← hp, transitionMap_mkLevel]
  rw [AlgHom.comp_apply, taylorAtRootStep_of_mkLevel A hm hζ k p f hp.symm,
    taylorAtRootStep_of_mkLevel A hm hζ j p f hj]
  rfl

/-- Formal $(q - \zeta)$-adic Taylor expansion
$\tau_\zeta : \mathcal{H}_A \to_{\mathrm{Alg}} B\llbracket T \rrbracket$ at an $m$-th root of
unity $\zeta \in B$ ($\zeta^m = 1$, $m \ge 1$), sending $q \mapsto \zeta + T$. -/
noncomputable def taylorAtRoot {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) :
    HabiroRing A →ₐ[A] PowerSeries B :=
  IsAdicComplete.liftAlgHom (Ideal.span {(PowerSeries.X : PowerSeries B)})
    (taylorAtRootStep A hm hζ)
    (fun hjk ↦ taylorAtRoot_coherent A hm hζ hjk)

/-- Explicit unfolding of `HabiroRing.taylorAtRoot` via `IsAdicComplete.liftAlgHom` and
`HabiroRing.taylorAtRootStep`. -/
lemma taylorAtRoot_def {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) :
    taylorAtRoot A hm hζ =
      IsAdicComplete.liftAlgHom (Ideal.span {(PowerSeries.X : PowerSeries B)})
        (taylorAtRootStep A hm hζ)
        (fun hjk ↦ taylorAtRoot_coherent A hm hζ hjk) := rfl

/-- Truncation of `HabiroRing.taylorAtRoot` modulo $(T)^k$ agrees with substituting
$X \mapsto \zeta + T$ into any level-$(m k)$ polynomial representative. -/
lemma mk_pow_taylorAtRoot {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    (k : ℕ) (p : A[X]) (f : HabiroRing A) (hf : evalLevel A (m * k) f = mkLevel A (m * k) p) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries B)} ^ k)
        (taylorAtRoot A hm hζ f) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries B)} ^ k)
        (Polynomial.aeval (PowerSeries.C ζ + PowerSeries.X) p) := by
  rw [taylorAtRoot_def, IsAdicComplete.mk_liftAlgHom]
  exact taylorAtRootStep_of_mkLevel A hm hζ k p f hf

/-- Independence of `HabiroRing.taylorAtRoot` from the choice of exponent $m$: if $\zeta^{m_1} = 1$
and $\zeta^{m_2} = 1$ ($m_1, m_2 \ge 1$), then the induced formal Taylor expansions coincide. -/
theorem taylorAtRoot_congr {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {ζ : B}
    (hζ₁ : ζ ^ m₁ = 1) (hζ₂ : ζ ^ m₂ = 1) :
    taylorAtRoot A hm₁ hζ₁ = taylorAtRoot A hm₂ hζ₂ := by
  refine IsAdicComplete.algHom_ext (Ideal.span {(PowerSeries.X : PowerSeries B)}) fun k ↦ ?_
  ext f
  let M := max m₁ m₂
  obtain ⟨p, hp⟩ := mkLevel_surjective A (M * k) (evalLevel A (M * k) f)
  have hp₁ : evalLevel A (m₁ * k) f = mkLevel A (m₁ * k) p := by
    rw [← transitionMap_evalLevel (Nat.mul_le_mul_right k (le_max_left m₁ m₂)) f, ← hp,
      transitionMap_mkLevel]
  have hp₂ : evalLevel A (m₂ * k) f = mkLevel A (m₂ * k) p := by
    rw [← transitionMap_evalLevel (Nat.mul_le_mul_right k (le_max_right m₁ m₂)) f, ← hp,
      transitionMap_mkLevel]
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    mk_pow_taylorAtRoot A hm₁ hζ₁ k p f hp₁, mk_pow_taylorAtRoot A hm₂ hζ₂ k p f hp₂]

/-- Action of `HabiroRing.taylorAtRoot` on polynomial elements $p(q) \in \mathcal{H}_A$:
$\tau_\zeta(p(q)) = p(\zeta + T)$. -/
@[simp, grind =]
theorem taylorAtRoot_algebraMap_polynomial {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    (p : A[X]) :
    taylorAtRoot A hm hζ (algebraMap A[X] (HabiroRing A) p) =
      Polynomial.aeval (PowerSeries.C ζ + PowerSeries.X) p := by
  ext d
  have hmod := mk_pow_taylorAtRoot A hm hζ (d + 1) p
    (algebraMap A[X] (HabiroRing A) p) (evalLevel_algebraMap_polynomial (m * (d + 1)) p)
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff] at hmod
  have hd := hmod d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at hd

/-- Image of `HabiroRing.q` under `HabiroRing.taylorAtRoot`: $\tau_\zeta(q) = \zeta + T$. -/
@[simp, grind =]
theorem taylorAtRoot_q {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1) :
    taylorAtRoot A hm hζ (q A) = PowerSeries.C ζ + PowerSeries.X := by
  rw [q_def, taylorAtRoot_algebraMap_polynomial, Polynomial.aeval_X]

/-- Constant-term compatibility: the constant coefficient of `HabiroRing.taylorAtRoot` recovers
`HabiroRing.evalAtRoot`. -/
@[simp, grind =]
theorem constantCoeff_taylorAtRoot {m : ℕ} (hm : 0 < m) {ζ : B} (hζ : ζ ^ m = 1)
    (f : HabiroRing A) :
    PowerSeries.constantCoeff (taylorAtRoot A hm hζ f) = evalAtRoot A hm hζ f := by
  obtain ⟨p, hp⟩ := mkLevel_surjective A m (evalLevel A m f)
  have hp1 : evalLevel A (m * 1) f = mkLevel A (m * 1) p := by
    rw [Nat.mul_one, ← hp]
  have hmod := mk_pow_taylorAtRoot A hm hζ 1 p f hp1
  rw [pow_one, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at hmod
  rw [hmod, evalAtRoot_eq_of_evalLevel A hm hζ f p hp.symm]
  have hcomp :
      (PowerSeries.constantCoeff.comp
          (Polynomial.aeval (PowerSeries.C ζ + PowerSeries.X)).toRingHom) p =
        (Polynomial.aeval ζ).toRingHom p := by
    congr 1
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, IsScalarTower.algebraMap_apply A B (PowerSeries B)]
      exact PowerSeries.constantCoeff_C (algebraMap A B a)
    · simp
  exact hcomp

/-- At $B = A$, $m = 1$, and $\zeta = 1$, `HabiroRing.taylorAtRoot` agrees with
`HabiroRing.toPowerSeriesAtOne`. -/
@[simp, grind =]
theorem taylorAtRoot_one_eq_toPowerSeriesAtOne :
    taylorAtRoot A Nat.one_pos (one_pow 1 : (1 : A) ^ 1 = 1) = toPowerSeriesAtOne A := by
  have hpoly : ∀ p : A[X],
      Polynomial.aeval (PowerSeries.C (1 : A) + PowerSeries.X) p =
        (Polynomial.taylor 1 p : PowerSeries A) := by
    intro p
    have heq :
        Polynomial.aeval (PowerSeries.C (1 : A) + PowerSeries.X) =
          (Polynomial.coeToPowerSeries.algHom A).comp (Polynomial.taylorAlgHom (1 : A)) := by
      refine Polynomial.algHom_ext ?_
      simp [Polynomial.taylor_apply, add_comm]
    exact AlgHom.congr_fun heq p
  refine IsAdicComplete.algHom_ext (Ideal.span {(PowerSeries.X : PowerSeries A)}) fun k ↦ ?_
  ext f
  obtain ⟨p, hp⟩ := mkLevel_surjective A k (evalLevel A k f)
  have hp1 : evalLevel A (1 * k) f = mkLevel A (1 * k) p := by
    rw [Nat.one_mul, ← hp]
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    mk_pow_taylorAtRoot A Nat.one_pos (one_pow 1) k p f hp1,
    mk_pow_toPowerSeriesAtOne A k p f hp.symm, hpoly p]

/-- Universal cyclotomic quotient specialization
$\overline{\iota}_m : \mathcal{H}_A \to_{\mathrm{Alg}} A[X] / (\Phi_m(X))$ for $m \ge 1$, obtained
by composing `HabiroRing.cyclotomicCompletionMap` with `AdicCompletion.evalOneₐ`. -/
noncomputable def evalCyclotomicQuotient {m : ℕ} (hm : 0 < m) :
    HabiroRing A →ₐ[A[X]] A[X] ⧸ Ideal.span {Polynomial.cyclotomic m A} :=
  (AdicCompletion.evalOneₐ (Ideal.span {Polynomial.cyclotomic m A})).comp
    (cyclotomicCompletionMap A hm)

/-- Explicit unfolding of `HabiroRing.evalCyclotomicQuotient` via `AdicCompletion.evalOneₐ` and
`HabiroRing.cyclotomicCompletionMap`. -/
lemma evalCyclotomicQuotient_def {m : ℕ} (hm : 0 < m) :
    evalCyclotomicQuotient A hm =
      (AdicCompletion.evalOneₐ (Ideal.span {Polynomial.cyclotomic m A})).comp
        (cyclotomicCompletionMap A hm) := rfl

/-- Action of `HabiroRing.evalCyclotomicQuotient` on polynomial elements $p(q) \in \mathcal{H}_A$:
$\overline{\iota}_m(p(q)) = p(X) \bmod \Phi_m(X)$. -/
@[grind =]
lemma evalCyclotomicQuotient_algebraMap_polynomial {m : ℕ} (hm : 0 < m) (p : A[X]) :
    evalCyclotomicQuotient A hm (algebraMap A[X] (HabiroRing A) p) =
      Ideal.Quotient.mk (Ideal.span {Polynomial.cyclotomic m A}) p :=
  (evalCyclotomicQuotient A hm).commutes p

/-- Image of `HabiroRing.q` under `HabiroRing.evalCyclotomicQuotient`:
$\overline{\iota}_m(q) = X \bmod \Phi_m(X)$. -/
@[simp, grind =]
lemma evalCyclotomicQuotient_q {m : ℕ} (hm : 0 < m) :
    evalCyclotomicQuotient A hm (q A) =
      Ideal.Quotient.mk (Ideal.span {Polynomial.cyclotomic m A}) Polynomial.X := by
  rw [q_def, evalCyclotomicQuotient_algebraMap_polynomial]

end RootOfUnityTaylorAndCyclotomicEval

section IntegralAndNumberFieldSpecializations

open scoped Polynomial NumberField

/-- Kontsevich's canonical formal Pochhammer series
$\kappa_A = \sum_{k = 0}^\infty (q; q)_k \in \mathcal{H}_A$ over a commutative ring `A`. -/
noncomputable def kontsevichSeries (A : Type*) [CommRing A] : HabiroRing A :=
  series (fun _ ↦ 1)

/-- Explicit unfolding of `HabiroRing.kontsevichSeries` as `HabiroRing.series` with constant
coefficient $1$. -/
lemma kontsevichSeries_def (A : Type*) [CommRing A] :
    kontsevichSeries A = series (fun _ ↦ 1) := rfl

/-- Evaluating `HabiroRing.kontsevichSeries` under `HabiroRing.augmentation` ($q = 1$) gives $1$. -/
@[simp, grind =]
lemma augmentation_kontsevichSeries (A : Type*) [CommRing A] :
    augmentation A (kontsevichSeries A) = 1 := by
  rw [augmentation_def, kontsevichSeries_def, evalAtRoot_series]
  simp

/-- Evaluating `HabiroRing.kontsevichSeries` at $\zeta = -1$ ($m = 2$, $(-1)^2 = 1$) gives $3$. -/
@[simp, grind =]
lemma evalAtNegOne_kontsevichSeries (A : Type*) [CommRing A] :
    evalAtRoot A (by decide : 0 < 2) (by ring : (-1 : A) ^ 2 = 1) (kontsevichSeries A) = 3 := by
  rw [kontsevichSeries_def, evalAtRoot_series]
  simp [Finset.sum_range_succ]
  ring

/-- Over $\mathbb{Z}$, `HabiroRing.kontsevichSeries` does not lie in the image of the scalar map
$\mathbb{Z} \to \mathcal{H}_{\mathbb{Z}}$ (`algebraMap`): any constant scalar evaluates identically
at $q = 1$ and $q = -1$, whereas $\kappa_{\mathbb{Z}}$ evaluates to $1$ at $q = 1$ and $3$ at
$q = -1$. -/
theorem kontsevichSeries_not_mem_range_algebraMap :
    kontsevichSeries ℤ ∉ Set.range (algebraMap ℤ (HabiroRing ℤ)) := by
  rintro ⟨n, hn⟩
  have h1 : augmentation ℤ (kontsevichSeries ℤ) = n := by
    rw [← hn, augmentation_algebraMap]
  have h2 : evalAtRoot ℤ (by decide : 0 < 2) (by ring : (-1 : ℤ) ^ 2 = 1)
      (kontsevichSeries ℤ) = n := by
    rw [← hn]
    exact (evalAtRoot ℤ (by decide : 0 < 2) (by ring : (-1 : ℤ) ^ 2 = 1)).commutes n
  rw [augmentation_kontsevichSeries] at h1
  rw [evalAtNegOne_kontsevichSeries] at h2
  omega

/-- An integer $\Delta \in \mathbb{Z}$ is an admissible inversion parameter for a number field `F`
if $\Delta \ne 0$, $6 \mid \Delta$, and $\mathrm{discr}(F) \mid \Delta$ in $\mathbb{Z}$. -/
class IsAdmissibleInversionParam (F : Type*) [Field F] [NumberField F] (Δ : ℤ) : Prop where
  /-- Nonvanishing $\Delta \ne 0$ in $\mathbb{Z}$. -/
  ne_zero : Δ ≠ 0
  /-- Divisibility $6 \mid \Delta$ in $\mathbb{Z}$. -/
  six_dvd : (6 : ℤ) ∣ Δ
  /-- Divisibility $\mathrm{discr}(F) \mid \Delta$ in $\mathbb{Z}$. -/
  discr_dvd : NumberField.discr F ∣ Δ

/-- Characterization of `HabiroRing.IsAdmissibleInversionParam` as the conjunction of
$\Delta \ne 0$, $6 \mid \Delta$, and $\mathrm{discr}(F) \mid \Delta$. -/
@[grind =]
lemma isAdmissibleInversionParam_iff (F : Type*) [Field F] [NumberField F] (Δ : ℤ) :
    IsAdmissibleInversionParam F Δ ↔
      Δ ≠ 0 ∧ (6 : ℤ) ∣ Δ ∧ NumberField.discr F ∣ Δ :=
  ⟨fun h ↦ ⟨h.ne_zero, h.six_dvd, h.discr_dvd⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Any nonzero integer multiple of an admissible inversion parameter for `F` remains admissible. -/
theorem IsAdmissibleInversionParam.mul_right (F : Type*) [Field F] [NumberField F]
    {Δ k : ℤ} [IsAdmissibleInversionParam F Δ] (hk : k ≠ 0) :
    IsAdmissibleInversionParam F (Δ * k) where
  ne_zero := mul_ne_zero (IsAdmissibleInversionParam.ne_zero (F := F)) hk
  six_dvd := dvd_mul_of_dvd_left (IsAdmissibleInversionParam.six_dvd (F := F)) k
  discr_dvd := dvd_mul_of_dvd_left (IsAdmissibleInversionParam.discr_dvd (F := F)) k

/-- Canonical admissible inversion parameter $\Delta_F = 6 \cdot \mathrm{discr}(F) \in \mathbb{Z}$
for a number field `F`. -/
noncomputable def canonicalInversionParam (F : Type*) [Field F] [NumberField F] : ℤ :=
  6 * NumberField.discr F

/-- Explicit unfolding of `HabiroRing.canonicalInversionParam` as $6 \cdot \mathrm{discr}(F)$. -/
lemma canonicalInversionParam_def (F : Type*) [Field F] [NumberField F] :
    canonicalInversionParam F = 6 * NumberField.discr F := rfl

/-- Nonvanishing of `HabiroRing.canonicalInversionParam` for every number field `F`. -/
@[simp]
lemma canonicalInversionParam_ne_zero (F : Type*) [Field F] [NumberField F] :
    canonicalInversionParam F ≠ 0 :=
  mul_ne_zero (by decide) (NumberField.discr_ne_zero F)

/-- Divisibility $6 \mid \Delta_F$ for `HabiroRing.canonicalInversionParam`. -/
lemma six_dvd_canonicalInversionParam (F : Type*) [Field F] [NumberField F] :
    (6 : ℤ) ∣ canonicalInversionParam F :=
  ⟨NumberField.discr F, rfl⟩

/-- Divisibility $\mathrm{discr}(F) \mid \Delta_F$ for `HabiroRing.canonicalInversionParam`. -/
lemma discr_dvd_canonicalInversionParam (F : Type*) [Field F] [NumberField F] :
    NumberField.discr F ∣ canonicalInversionParam F :=
  ⟨6, mul_comm _ _⟩

/-- For every number field `F`, `HabiroRing.canonicalInversionParam` is an admissible inversion
parameter (`HabiroRing.IsAdmissibleInversionParam`). -/
instance instIsAdmissibleInversionParamCanonical (F : Type*) [Field F] [NumberField F] :
    IsAdmissibleInversionParam F (canonicalInversionParam F) where
  ne_zero := canonicalInversionParam_ne_zero F
  six_dvd := six_dvd_canonicalInversionParam F
  discr_dvd := discr_dvd_canonicalInversionParam F

/-- For every number field `F`, `HabiroRing.canonicalInversionParam` satisfies
`HabiroRing.IsAdmissibleInversionParam`. -/
theorem isAdmissibleInversionParam_canonical (F : Type*) [Field F] [NumberField F] :
    IsAdmissibleInversionParam F (canonicalInversionParam F) :=
  inferInstance

/-- Negative witness for `HabiroRing.IsAdmissibleInversionParam`: $\Delta = 0$ is never
admissible. -/
theorem not_isAdmissibleInversionParam_zero (F : Type*) [Field F] [NumberField F] :
    ¬ IsAdmissibleInversionParam F 0 :=
  fun h ↦ h.ne_zero rfl

/-- Negative witness for `HabiroRing.IsAdmissibleInversionParam`: $\Delta = 1$ fails $6 \mid 1$. -/
theorem not_isAdmissibleInversionParam_one (F : Type*) [Field F] [NumberField F] :
    ¬ IsAdmissibleInversionParam F 1 := by
  intro h
  rcases h.six_dvd with ⟨k, hk⟩
  omega

/-- Concrete positive witness over $\mathbb{Q}$ for `HabiroRing.IsAdmissibleInversionParam`. -/
theorem exists_admissibleInversionParam_rat : ∃ Δ : ℤ, IsAdmissibleInversionParam ℚ Δ :=
  ⟨canonicalInversionParam ℚ, isAdmissibleInversionParam_canonical ℚ⟩

/-- Concrete negative witness over $\mathbb{Q}$ for `HabiroRing.IsAdmissibleInversionParam`. -/
theorem exists_not_admissibleInversionParam_rat : ∃ Δ : ℤ, ¬ IsAdmissibleInversionParam ℚ Δ :=
  ⟨1, not_isAdmissibleInversionParam_one ℚ⟩

/-- The localized ring of integers $\mathcal{O}_F[1/\Delta]$ (`Localization.Away`) associated to a
field `F` and an integer $\Delta \in \mathbb{Z}$. -/
abbrev NumberFieldBaseRing (F : Type*) [Field F] (Δ : ℤ) : Type _ :=
  Localization.Away (Δ : 𝓞 F)

/-- The Habiro ring $\mathcal{H}_{\mathcal{O}_F[1/\Delta]}$ over
`HabiroRing.NumberFieldBaseRing`. -/
abbrev NumberFieldHabiroRing (F : Type*) [Field F] (Δ : ℤ) : Type _ :=
  HabiroRing (NumberFieldBaseRing F Δ)

/-- Any integer $m \in \mathbb{Z}$ dividing $\Delta$ becomes a unit in
`HabiroRing.NumberFieldBaseRing`. -/
lemma isUnit_intCast_numberFieldBaseRing_of_dvd (F : Type*) [Field F]
    {m Δ : ℤ} (h : m ∣ Δ) :
    IsUnit (m : NumberFieldBaseRing F Δ) := by
  rcases h with ⟨k, hk⟩
  have hu : IsUnit (algebraMap (𝓞 F) (NumberFieldBaseRing F Δ) (Δ : 𝓞 F)) :=
    IsLocalization.Away.algebraMap_isUnit (Δ : 𝓞 F)
  have hcast :
      algebraMap (𝓞 F) (NumberFieldBaseRing F Δ) (Δ : 𝓞 F) =
        (m : NumberFieldBaseRing F Δ) * (k : NumberFieldBaseRing F Δ) := by
    rw [map_intCast, hk, Int.cast_mul]
  rw [hcast] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- For any admissible inversion parameter $\Delta$ of `F`, $6$ is a unit in
`HabiroRing.NumberFieldBaseRing`. -/
theorem isUnit_six_numberFieldBaseRing (F : Type*) [Field F] [NumberField F]
    (Δ : ℤ) [IsAdmissibleInversionParam F Δ] :
    IsUnit (6 : NumberFieldBaseRing F Δ) :=
  isUnit_intCast_numberFieldBaseRing_of_dvd F (IsAdmissibleInversionParam.six_dvd (F := F))

/-- For any admissible inversion parameter $\Delta$ of `F`, $2$ is a unit in
`HabiroRing.NumberFieldBaseRing`. -/
theorem isUnit_two_numberFieldBaseRing (F : Type*) [Field F] [NumberField F]
    (Δ : ℤ) [IsAdmissibleInversionParam F Δ] :
    IsUnit (2 : NumberFieldBaseRing F Δ) :=
  isUnit_intCast_numberFieldBaseRing_of_dvd F
    (dvd_trans (⟨3, rfl⟩ : (2 : ℤ) ∣ 6) (IsAdmissibleInversionParam.six_dvd (F := F)))

/-- For any admissible inversion parameter $\Delta$ of `F`, $3$ is a unit in
`HabiroRing.NumberFieldBaseRing`. -/
theorem isUnit_three_numberFieldBaseRing (F : Type*) [Field F] [NumberField F]
    (Δ : ℤ) [IsAdmissibleInversionParam F Δ] :
    IsUnit (3 : NumberFieldBaseRing F Δ) :=
  isUnit_intCast_numberFieldBaseRing_of_dvd F
    (dvd_trans (⟨2, rfl⟩ : (3 : ℤ) ∣ 6) (IsAdmissibleInversionParam.six_dvd (F := F)))

/-- For any admissible inversion parameter $\Delta$ of `F`, $\mathrm{discr}(F)$ is a unit in
`HabiroRing.NumberFieldBaseRing`. -/
theorem isUnit_discr_numberFieldBaseRing (F : Type*) [Field F] [NumberField F]
    (Δ : ℤ) [IsAdmissibleInversionParam F Δ] :
    IsUnit (NumberField.discr F : NumberFieldBaseRing F Δ) :=
  isUnit_intCast_numberFieldBaseRing_of_dvd F (IsAdmissibleInversionParam.discr_dvd (F := F))

/-- For any number field `F` and nonzero integer $\Delta \ne 0$, `HabiroRing.NumberFieldBaseRing`
embeds into $F$ and is nontrivial; consequently `HabiroRing.NumberFieldHabiroRing` is
nontrivial. -/
theorem nontrivial_numberFieldHabiroRing (F : Type*) [Field F] [NumberField F]
    {Δ : ℤ} (hΔ : Δ ≠ 0) :
    Nontrivial (NumberFieldHabiroRing F Δ) := by
  have hne : ((Δ : 𝓞 F) : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  have hreg : Submonoid.powers (Δ : 𝓞 F) ≤ nonZeroDivisors (𝓞 F) := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hne)
  have hinj : Function.Injective (algebraMap (𝓞 F) (NumberFieldBaseRing F Δ)) :=
    IsLocalization.injective (NumberFieldBaseRing F Δ) hreg
  have : Nontrivial (NumberFieldBaseRing F Δ) := hinj.nontrivial
  exact inferInstance

/-- Whenever $\Delta$ is an admissible inversion parameter for `F`,
`HabiroRing.NumberFieldHabiroRing` is nontrivial. -/
theorem nontrivial_numberFieldHabiroRing_of_admissible (F : Type*) [Field F] [NumberField F]
    (Δ : ℤ) [IsAdmissibleInversionParam F Δ] :
    Nontrivial (NumberFieldHabiroRing F Δ) :=
  nontrivial_numberFieldHabiroRing F (IsAdmissibleInversionParam.ne_zero (F := F))

end IntegralAndNumberFieldSpecializations

end HabiroRing
