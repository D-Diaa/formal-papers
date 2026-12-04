module

public import PaperLib.RingTheory.HabiroRing.Defs
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.RingTheory.HabiroRing.Cyclotomic
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# Cyclotomic Completions and Formal Power-Series Expansions of the Habiro Ring

For a commutative ring `A` and every integer $m \ge 1$, the cyclotomic polynomial power
$\Phi_m(X)^k$ divides the universal Habiro polynomial $(X; X)_{m k}$ in $A[X]$. Consequently, the
Habiro ideals $I_n(A) = ((X; X)_n)$ satisfy $I_{m k}(A) \subseteq (\Phi_m(X))^k$ (and in
particular $I_k(A) \subseteq (X - 1)^k$), inducing a canonical $A[X]$-algebra homomorphism
\[
  \iota_m : \mathcal{H}_A \longrightarrow \widehat{A[X]}_{(\Phi_m(X))}
\]
from the Habiro ring `HabiroRing` into the $(\Phi_m(X))$-adic completion of $A[X]$ sending the
distinguished parameter $q$ to $X$.

Furthermore, polynomial inclusion and coefficient truncation establish a canonical $A$-algebra
isomorphism $\widehat{A[X]}_{(X)} \simeq_{\mathrm{Alg}} A\llbracket T \rrbracket$, and Taylor
translation $p(X) \mapsto p(r + X)$ extends this to an $A$-algebra isomorphism
$\widehat{A[X]}_{(X - r)} \simeq_{\mathrm{Alg}} A\llbracket T \rrbracket$ for every $r \in A$.
At $q = 1$, assembling the level-$k$ Taylor shifts $p(X) \mapsto p(1 + T) \bmod T^k$ yields the
canonical $(q - 1)$-adic formal power-series expansion
$\iota_1^{\mathrm{ps}} : \mathcal{H}_A \to_{\mathrm{Alg}} A\llbracket T \rrbracket$ sending
$p(q) \mapsto p(1 + T)$, $q \mapsto 1 + T$, and $q - 1 \mapsto T$.

## Main declarations

- `HabiroRing.pochhammerIdeal_mul_le_cyclotomic_pow`,
  `HabiroRing.pochhammerIdeal_le_X_sub_one_pow`: cyclotomic ideal inclusions
  $I_{m k}(A) \subseteq (\Phi_m(X))^k$ ($m \ge 1$) and $I_k(A) \subseteq (X - 1)^k$ in $A[X]$.
- `HabiroRing.levelToCyclotomicPow`, `HabiroRing.cyclotomicCompletionMap`: finite-level quotient
  maps $Q_{m k}(A) \to_{\mathrm{Alg}} A[X] / (\Phi_m(X))^k$ and the $m$-th cyclotomic completion
  homomorphism $\iota_m : \mathcal{H}_A \to_{\mathrm{Alg}} \widehat{A[X]}_{(\Phi_m(X))}$.
- `AdicCompletion.quotientLift_evalₐ_coherent`: coherence of quotient-lifted $A$-algebra maps along
  `AdicCompletion.evalₐ`.
- `HabiroRing.adicCompletionXToPowerSeries`, `HabiroRing.powerSeriesTruncQuotientAlgHom`,
  `HabiroRing.powerSeriesToAdicCompletionX`, `HabiroRing.adicCompletionXAlgEquivPowerSeries`:
  mutually inverse $A$-algebra homomorphisms and canonical $A$-algebra isomorphism
  $\widehat{A[X]}_{(X)} \simeq_{\mathrm{Alg}} A\llbracket T \rrbracket$.
- `HabiroRing.taylorShiftToAdicCompletionX`, `HabiroRing.adicCompletionXToTaylorShift`,
  `HabiroRing.taylorAdicCompletionAlgEquiv`: Taylor shift $A$-algebra homomorphisms and canonical
  $A$-algebra isomorphism $\widehat{A[X]}_{(X - r)} \simeq_{\mathrm{Alg}} A\llbracket T \rrbracket$.
- `HabiroRing.toPowerSeriesAtOne`: the $(q - 1)$-adic formal power-series expansion
  $\iota_1^{\mathrm{ps}} : \mathcal{H}_A \to_{\mathrm{Alg}} A\llbracket T \rrbracket$ centered at
  $q = 1$.
-/

@[expose] public section

namespace AdicCompletion

section QuotientLiftCoherent

variable {A S T : Type*} [CommRing A] [CommRing S] [CommRing T] [Algebra A S] [Algebra A T]
  {I : Ideal S} {J : Ideal T}

/-- Coherence across powers $m \le n$ for quotients of an $A$-algebra homomorphism
$\varphi : S \to_{\mathrm{Alg}} T$ sending $I^n$ into $J^n$, precomposed with
`AdicCompletion.evalₐ`. -/
lemma quotientLift_evalₐ_coherent (φ : S →ₐ[A] T)
    (hφ : ∀ n (p : S), p ∈ I ^ n → Ideal.Quotient.mk (J ^ n) (φ p) = 0)
    {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (I := J) hle)).comp
        ((Ideal.Quotient.liftₐ (I ^ n) ((Ideal.Quotient.mkₐ A (J ^ n)).comp φ) (hφ n)).comp
          ((AdicCompletion.evalₐ I n).restrictScalars A)) =
      (Ideal.Quotient.liftₐ (I ^ m) ((Ideal.Quotient.mkₐ A (J ^ m)).comp φ) (hφ m)).comp
        ((AdicCompletion.evalₐ I m).restrictScalars A) := by
  ext x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hm : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) p := by
    rw [← AdicCompletion.factor_evalₐ hle x, ← hp, Ideal.Quotient.factor_mk]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← hp, hm]
  rfl

end QuotientLiftCoherent

end AdicCompletion

namespace HabiroRing

open scoped Polynomial

private lemma mk_span_pow_map_eq_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {u : R} {v : S} (huv : f u = v) (n : ℕ) {p : R} (hp : p ∈ Ideal.span {u} ^ n) :
    Ideal.Quotient.mk (Ideal.span {v} ^ n) (f p) = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
  rcases hp with ⟨g, rfl⟩
  rw [map_mul, map_pow, huv, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact dvd_mul_right (v ^ n) (f g)

private lemma powerSeries_eq_of_mk_span_X_pow_succ_eq {A : Type*} [CommRing A]
    {φ ψ : PowerSeries A}
    (h : ∀ d : ℕ,
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ (d + 1)) φ =
        Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ (d + 1)) ψ) :
    φ = ψ := by
  ext d
  have hd := h d
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff] at hd
  exact sub_eq_zero.mp (by simpa only [map_sub] using hd d (Nat.lt_succ_self d))

section CyclotomicIdealInclusions

variable (A : Type*) [CommRing A]

/-- Divisibility of $(X; X)_{m k}$ by $\Phi_m(X)^k$ for $m \ge 1$, expressed as the ideal inclusion
$I_{m k}(A) \subseteq (\Phi_m(X))^k$ in $A[X]$. -/
theorem pochhammerIdeal_mul_le_cyclotomic_pow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    pochhammerIdeal A (m * k) ≤ Ideal.span {Polynomial.cyclotomic m A} ^ k := by
  rw [pochhammerIdeal_def, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
  exact QAnalogue.cyclotomic_pow_dvd_polyQPochhammer A hm (Nat.mul_comm k m).le

/-- Special case $m = 1$ of `HabiroRing.pochhammerIdeal_mul_le_cyclotomic_pow`:
$I_k(A) \subseteq (X - 1)^k$ in $A[X]$ for every $k \in \mathbb{N}$. -/
theorem pochhammerIdeal_le_X_sub_one_pow (k : ℕ) :
    pochhammerIdeal A k ≤ Ideal.span {(Polynomial.X : A[X]) - 1} ^ k := by
  simpa [Polynomial.cyclotomic_one] using pochhammerIdeal_mul_le_cyclotomic_pow A Nat.one_pos k

end CyclotomicIdealInclusions

section CyclotomicCompletionMap

variable (A : Type*) [CommRing A]

/-- Transition $A[X]$-algebra homomorphism from the Habiro level-$(m k)$ quotient
$Q_{m k}(A) = A[X] / ((X; X)_{m k})$ to the $k$-th cyclotomic power quotient
$A[X] / (\Phi_m(X))^k$ for $m \ge 1$. -/
noncomputable def levelToCyclotomicPow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    LevelQuotient A (m * k) →ₐ[A[X]] A[X] ⧸ Ideal.span {Polynomial.cyclotomic m A} ^ k :=
  Ideal.Quotient.factorₐ A[X] (pochhammerIdeal_mul_le_cyclotomic_pow A hm k)

/-- Explicit unfolding of `HabiroRing.levelToCyclotomicPow` via `Ideal.Quotient.factorₐ`. -/
lemma levelToCyclotomicPow_def {m : ℕ} (hm : 0 < m) (k : ℕ) :
    levelToCyclotomicPow A hm k =
      Ideal.Quotient.factorₐ A[X] (pochhammerIdeal_mul_le_cyclotomic_pow A hm k) := rfl

/-- Evaluating `HabiroRing.levelToCyclotomicPow` on `mkLevel A (m * k) p` returns the residue class
of `p` modulo $(\Phi_m(X))^k$. -/
@[simp, grind =] lemma levelToCyclotomicPow_mkLevel {m : ℕ} (hm : 0 < m) (k : ℕ) (p : A[X]) :
    levelToCyclotomicPow A hm k (mkLevel A (m * k) p) =
      Ideal.Quotient.mk (Ideal.span {Polynomial.cyclotomic m A} ^ k) p := rfl

/-- Projective coherence of `HabiroRing.levelToCyclotomicPow` composed with
`HabiroRing.evalLevel` across exponents $j \le k$. -/
lemma levelToCyclotomicPow_coherent {m : ℕ} (hm : 0 < m) {j k : ℕ} (hjk : j ≤ k) :
    (Ideal.Quotient.factorₐ A[X]
        (Ideal.pow_le_pow_right (I := Ideal.span {Polynomial.cyclotomic m A}) hjk)).comp
        ((levelToCyclotomicPow A hm k).comp (evalLevel A (m * k))) =
      (levelToCyclotomicPow A hm j).comp (evalLevel A (m * j)) := by
  ext f
  simp only [AlgHom.comp_apply]
  have hmul : m * j ≤ m * k := Nat.mul_le_mul_left m hjk
  rw [← transitionMap_evalLevel hmul f]
  obtain ⟨p, hp⟩ := mkLevel_surjective A (m * k) (evalLevel A (m * k) f)
  rw [← hp, transitionMap_mkLevel, levelToCyclotomicPow_mkLevel, levelToCyclotomicPow_mkLevel]
  rfl

/-- The $m$-th cyclotomic completion $A[X]$-algebra homomorphism
$\iota_m : \mathcal{H}_A \to_{\mathrm{Alg}} \widehat{A[X]}_{(\Phi_m(X))}$ for $m \ge 1$. -/
noncomputable def cyclotomicCompletionMap {m : ℕ} (hm : 0 < m) :
    HabiroRing A →ₐ[A[X]] AdicCompletion (Ideal.span {Polynomial.cyclotomic m A}) A[X] :=
  AdicCompletion.liftAlgHom (Ideal.span {Polynomial.cyclotomic m A})
    (fun k ↦ (levelToCyclotomicPow A hm k).comp (evalLevel A (m * k)))
    (fun hjk ↦ levelToCyclotomicPow_coherent A hm hjk)

/-- Explicit unfolding of `HabiroRing.cyclotomicCompletionMap` via `AdicCompletion.liftAlgHom`. -/
lemma cyclotomicCompletionMap_def {m : ℕ} (hm : 0 < m) :
    cyclotomicCompletionMap A hm =
      AdicCompletion.liftAlgHom (Ideal.span {Polynomial.cyclotomic m A})
        (fun k ↦ (levelToCyclotomicPow A hm k).comp (evalLevel A (m * k)))
        (fun hjk ↦ levelToCyclotomicPow_coherent A hm hjk) := rfl

/-- Finite-level evaluation of `HabiroRing.cyclotomicCompletionMap` at power $k$ via
`AdicCompletion.evalₐ`. -/
@[simp, grind =]
lemma evalₐ_cyclotomicCompletionMap {m : ℕ} (hm : 0 < m) (k : ℕ) (f : HabiroRing A) :
    AdicCompletion.evalₐ (Ideal.span {Polynomial.cyclotomic m A}) k
        (cyclotomicCompletionMap A hm f) =
      levelToCyclotomicPow A hm k (evalLevel A (m * k) f) :=
  AdicCompletion.evalₐ_liftAlgHom _ _ _ k f

/-- Action of `HabiroRing.cyclotomicCompletionMap` on polynomial elements
$p(q) \in \mathcal{H}_A$. -/
@[grind =] theorem cyclotomicCompletionMap_algebraMap_polynomial {m : ℕ} (hm : 0 < m) (p : A[X]) :
    cyclotomicCompletionMap A hm (algebraMap A[X] (HabiroRing A) p) =
      algebraMap A[X] (AdicCompletion (Ideal.span {Polynomial.cyclotomic m A}) A[X]) p :=
  (cyclotomicCompletionMap A hm).commutes p

/-- Image of `HabiroRing.q` under `HabiroRing.cyclotomicCompletionMap`: $\iota_m(q) = X$. -/
@[simp, grind =] theorem cyclotomicCompletionMap_q {m : ℕ} (hm : 0 < m) :
    cyclotomicCompletionMap A hm (q A) =
      algebraMap A[X] (AdicCompletion (Ideal.span {Polynomial.cyclotomic m A}) A[X])
        Polynomial.X := by
  rw [q_def, cyclotomicCompletionMap_algebraMap_polynomial]

end CyclotomicCompletionMap

section AdicCompletionPowerSeriesEquiv

variable (A : Type*) [CommRing A]

/-- Inclusion $A[X] \hookrightarrow A\llbracket T \rrbracket$ maps the ideal power $(X)^n$ into
$(T)^n$, hence vanishes modulo $(T)^n$. -/
lemma coeToPowerSeries_mem_pow (n : ℕ) (p : A[X])
    (hp : p ∈ Ideal.span {(Polynomial.X : A[X])} ^ n) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n)
        (Polynomial.coeToPowerSeries.algHom A p) = 0 :=
  mk_span_pow_map_eq_zero (Polynomial.coeToPowerSeries.algHom A).toRingHom Polynomial.coe_X n hp

/-- Canonical $A$-algebra homomorphism
$\widehat{A[X]}_{(X)} \to_{\mathrm{Alg}} A\llbracket T \rrbracket$ sending $X \mapsto T$. -/
noncomputable def adicCompletionXToPowerSeries :
    AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X] →ₐ[A] PowerSeries A :=
  IsAdicComplete.liftAlgHom (Ideal.span {(PowerSeries.X : PowerSeries A)})
    (fun n ↦ (Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : A[X])} ^ n)
      ((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n)).comp
        (Polynomial.coeToPowerSeries.algHom A)) (coeToPowerSeries_mem_pow A n)).comp
        ((AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n).restrictScalars A))
    (fun hle ↦ AdicCompletion.quotientLift_evalₐ_coherent _ (coeToPowerSeries_mem_pow A) hle)

/-- Explicit unfolding of `HabiroRing.adicCompletionXToPowerSeries` via
`IsAdicComplete.liftAlgHom`. -/
lemma adicCompletionXToPowerSeries_def :
    adicCompletionXToPowerSeries A =
      IsAdicComplete.liftAlgHom (Ideal.span {(PowerSeries.X : PowerSeries A)})
        (fun n ↦ (Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : A[X])} ^ n)
          ((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n)).comp
            (Polynomial.coeToPowerSeries.algHom A)) (coeToPowerSeries_mem_pow A n)).comp
            ((AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n).restrictScalars A))
        (fun hle ↦
          AdicCompletion.quotientLift_evalₐ_coherent _ (coeToPowerSeries_mem_pow A) hle) := rfl

private lemma mk_pow_adicCompletionXToPowerSeries (n : ℕ) (p : A[X])
    (x : AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X])
    (hx : AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n x =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n) p) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n)
        (adicCompletionXToPowerSeries A x) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n) (p : PowerSeries A) := by
  rw [adicCompletionXToPowerSeries_def, IsAdicComplete.mk_liftAlgHom]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hx]
  rfl

/-- Action of `HabiroRing.adicCompletionXToPowerSeries` on a polynomial $p \in A[X]$. -/
@[simp, grind =] lemma adicCompletionXToPowerSeries_algebraMap_polynomial (p : A[X]) :
    adicCompletionXToPowerSeries A
        (algebraMap A[X] (AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X]) p) =
      (p : PowerSeries A) :=
  powerSeries_eq_of_mk_span_X_pow_succ_eq fun d ↦
    mk_pow_adicCompletionXToPowerSeries A (d + 1) p _
      ((AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) (d + 1)).commutes p)

private lemma subsingleton_quotient_span_pow_zero (I : Ideal A[X]) :
    Subsingleton (A[X] ⧸ I ^ 0) :=
  Ideal.Quotient.subsingleton_iff.mpr (by simp)

/-- Level-$n$ truncation $A$-algebra homomorphism
$A\llbracket T \rrbracket \to_{\mathrm{Alg}} A[X] / (X)^n$ induced by `PowerSeries.trunc`. -/
noncomputable def powerSeriesTruncQuotientAlgHom (n : ℕ) :
    PowerSeries A →ₐ[A] A[X] ⧸ Ideal.span {(Polynomial.X : A[X])} ^ n where
  toFun φ := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n) (PowerSeries.trunc n φ)
  map_one' := by
    cases n with
    | zero => exact (subsingleton_quotient_span_pow_zero A _).elim _ _
    | succ n => simp
  map_mul' φ ψ := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd, Polynomial.coeff_mul,
      PowerSeries.coeff_mul]
    have hcongr :
        ∑ p ∈ Finset.antidiagonal d, PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ =
          ∑ p ∈ Finset.antidiagonal d,
            (PowerSeries.trunc n φ).coeff p.1 * (PowerSeries.trunc n ψ).coeff p.2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hp
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left (by omega),
        ite_eq_left (by omega)]
    rw [hcongr, sub_self]
  map_zero' := by simp
  map_add' φ ψ := by rw [map_add, map_add]
  commutes' a := by
    cases n with
    | zero => exact (subsingleton_quotient_span_pow_zero A _).elim _ _
    | succ n =>
      change Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) (PowerSeries.C a)) =
        Ideal.Quotient.mk _ (Polynomial.C a)
      rw [PowerSeries.trunc_C]

/-- Explicit function-level unfolding of `HabiroRing.powerSeriesTruncQuotientAlgHom`. -/
lemma powerSeriesTruncQuotientAlgHom_def (n : ℕ) :
    (powerSeriesTruncQuotientAlgHom A n :
        PowerSeries A → A[X] ⧸ Ideal.span {(Polynomial.X : A[X])} ^ n) =
      fun φ ↦ Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n)
        (PowerSeries.trunc n φ) := rfl

/-- Evaluating `HabiroRing.powerSeriesTruncQuotientAlgHom` on a power series `φ` gives the residue
class of `PowerSeries.trunc n φ` modulo $(X)^n$. -/
@[simp, grind =] lemma powerSeriesTruncQuotientAlgHom_apply (n : ℕ) (φ : PowerSeries A) :
    powerSeriesTruncQuotientAlgHom A n φ =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n) (PowerSeries.trunc n φ) := rfl

/-- Compatibility of `HabiroRing.powerSeriesTruncQuotientAlgHom` with quotient transition maps
across exponents $m \le n$. -/
lemma powerSeriesTruncQuotientAlgHom_coherent {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ A
        (Ideal.pow_le_pow_right (I := Ideal.span {(Polynomial.X : A[X])}) hle)).comp
        (powerSeriesTruncQuotientAlgHom A n) =
      powerSeriesTruncQuotientAlgHom A m := by
  ext φ
  rw [AlgHom.comp_apply, powerSeriesTruncQuotientAlgHom_apply,
    powerSeriesTruncQuotientAlgHom_apply, Ideal.Quotient.factorₐ_apply,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
    ite_eq_left (lt_of_lt_of_le hd hle), ite_eq_left hd, sub_self]

/-- Canonical $A$-algebra truncation homomorphism
$A\llbracket T \rrbracket \to_{\mathrm{Alg}} \widehat{A[X]}_{(X)}$. -/
noncomputable def powerSeriesToAdicCompletionX :
    PowerSeries A →ₐ[A] AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X] :=
  AdicCompletion.liftAlgHom (Ideal.span {(Polynomial.X : A[X])}) (powerSeriesTruncQuotientAlgHom A)
    (fun hle ↦ powerSeriesTruncQuotientAlgHom_coherent A hle)

/-- Explicit unfolding of `HabiroRing.powerSeriesToAdicCompletionX` via
`AdicCompletion.liftAlgHom`. -/
lemma powerSeriesToAdicCompletionX_def :
    powerSeriesToAdicCompletionX A =
      AdicCompletion.liftAlgHom (Ideal.span {(Polynomial.X : A[X])})
        (powerSeriesTruncQuotientAlgHom A)
        (fun hle ↦ powerSeriesTruncQuotientAlgHom_coherent A hle) := rfl

/-- Level-$n$ projection of `HabiroRing.powerSeriesToAdicCompletionX` via `PowerSeries.trunc`. -/
@[simp, grind =] lemma evalₐ_powerSeriesToAdicCompletionX (n : ℕ) (φ : PowerSeries A) :
    AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n
        (powerSeriesToAdicCompletionX A φ) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n) (PowerSeries.trunc n φ) := by
  rw [powerSeriesToAdicCompletionX_def, AdicCompletion.evalₐ_liftAlgHom,
    powerSeriesTruncQuotientAlgHom_apply]

/-- Right inverse identity between `HabiroRing.adicCompletionXToPowerSeries` and
`HabiroRing.powerSeriesToAdicCompletionX` on `PowerSeries`. -/
lemma adicCompletionXToPowerSeries_comp_bwd :
    (adicCompletionXToPowerSeries A).comp (powerSeriesToAdicCompletionX A) =
      AlgHom.id A (PowerSeries A) := by
  refine IsAdicComplete.algHom_ext (Ideal.span {(PowerSeries.X : PowerSeries A)}) fun n ↦ ?_
  ext φ
  simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [mk_pow_adicCompletionXToPowerSeries A n (PowerSeries.trunc n φ) _
    (evalₐ_powerSeriesToAdicCompletionX A n φ)]
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff]
  intro d hd
  rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hd, sub_self]

/-- Left inverse identity between `HabiroRing.powerSeriesToAdicCompletionX` and
`HabiroRing.adicCompletionXToPowerSeries` on the $(X)$-adic completion of $A[X]$. -/
lemma powerSeriesToAdicCompletionX_comp_fwd :
    (powerSeriesToAdicCompletionX A).comp (adicCompletionXToPowerSeries A) =
      AlgHom.id A (AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X]) := by
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, evalₐ_powerSeriesToAdicCompletionX]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n x)
  have hmod := mk_pow_adicCompletionXToPowerSeries A n p x hp.symm
  have hdvd : (PowerSeries.X : PowerSeries A) ^ n ∣
      (adicCompletionXToPowerSeries A x - (p : PowerSeries A)) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.Quotient.eq]
    exact hmod
  rw [← hp, Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd]
  have hc0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) d hd
  rwa [map_sub, Polynomial.coeff_coe] at hc0

/-- Canonical $A$-algebra isomorphism between the $(X)$-adic completion of $A[X]$ and the formal
power series algebra `PowerSeries`. -/
noncomputable def adicCompletionXAlgEquivPowerSeries :
    AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X] ≃ₐ[A] PowerSeries A :=
  AlgEquiv.ofAlgHom (adicCompletionXToPowerSeries A) (powerSeriesToAdicCompletionX A)
    (adicCompletionXToPowerSeries_comp_bwd A) (powerSeriesToAdicCompletionX_comp_fwd A)

/-- Explicit forward unfolding of `HabiroRing.adicCompletionXAlgEquivPowerSeries`. -/
lemma adicCompletionXAlgEquivPowerSeries_def
    (x : AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X]) :
    adicCompletionXAlgEquivPowerSeries A x = adicCompletionXToPowerSeries A x := rfl

/-- Explicit inverse unfolding of `HabiroRing.adicCompletionXAlgEquivPowerSeries`. -/
lemma adicCompletionXAlgEquivPowerSeries_symm_def (φ : PowerSeries A) :
    (adicCompletionXAlgEquivPowerSeries A).symm φ = powerSeriesToAdicCompletionX A φ := rfl

/-- Finite-level truncation characterization of `HabiroRing.adicCompletionXAlgEquivPowerSeries`
modulo $T^n$. -/
lemma mk_pow_adicCompletionXAlgEquivPowerSeries (n : ℕ) (p : A[X])
    (x : AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X])
    (hx : AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n x =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n) p) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n)
        (adicCompletionXAlgEquivPowerSeries A x) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n) (p : PowerSeries A) := by
  rw [adicCompletionXAlgEquivPowerSeries_def]
  exact mk_pow_adicCompletionXToPowerSeries A n p x hx

/-- Action of `HabiroRing.adicCompletionXAlgEquivPowerSeries` on a polynomial $p \in A[X]$. -/
@[simp, grind =] theorem adicCompletionXAlgEquivPowerSeries_algebraMap_polynomial (p : A[X]) :
    adicCompletionXAlgEquivPowerSeries A
        (algebraMap A[X] (AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X]) p) =
      (p : PowerSeries A) := by
  rw [adicCompletionXAlgEquivPowerSeries_def, adicCompletionXToPowerSeries_algebraMap_polynomial]

/-- Action of the inverse of `HabiroRing.adicCompletionXAlgEquivPowerSeries` on a coerced
polynomial $p \in A[X]$. -/
@[simp, grind =] lemma adicCompletionXAlgEquivPowerSeries_symm_coe (p : A[X]) :
    (adicCompletionXAlgEquivPowerSeries A).symm (p : PowerSeries A) =
      algebraMap A[X] (AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X]) p :=
  (adicCompletionXAlgEquivPowerSeries A).symm_apply_eq.mpr
    (adicCompletionXAlgEquivPowerSeries_algebraMap_polynomial A p).symm

/-- Action of the inverse of `HabiroRing.adicCompletionXAlgEquivPowerSeries` on the power-series
indeterminate `PowerSeries.X`. -/
@[simp, grind =] lemma adicCompletionXAlgEquivPowerSeries_symm_X :
    (adicCompletionXAlgEquivPowerSeries A).symm PowerSeries.X =
      algebraMap A[X] (AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X]) Polynomial.X := by
  rw [← Polynomial.coe_X, adicCompletionXAlgEquivPowerSeries_symm_coe]

/-- Level-$n$ projection of the inverse of `HabiroRing.adicCompletionXAlgEquivPowerSeries` via
`PowerSeries.trunc`. -/
@[simp, grind =] lemma evalₐ_adicCompletionXAlgEquivPowerSeries_symm (n : ℕ) (φ : PowerSeries A) :
    AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n
        ((adicCompletionXAlgEquivPowerSeries A).symm φ) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n) (PowerSeries.trunc n φ) := by
  rw [adicCompletionXAlgEquivPowerSeries_symm_def, evalₐ_powerSeriesToAdicCompletionX]

end AdicCompletionPowerSeriesEquiv

section TaylorAdicCompletionEquiv

variable (A : Type*) [CommRing A]

/-- Taylor translation $p(X) \mapsto p(r + X)$ sends $(X - r)^n$ into $(X)^n$, hence vanishes
modulo $(X)^n$. -/
lemma taylorAlgHom_mem_X_pow (r : A) (n : ℕ) (p : A[X])
    (hp : p ∈ Ideal.span {Polynomial.X - Polynomial.C r} ^ n) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n) (Polynomial.taylorAlgHom r p) =
      0 :=
  mk_span_pow_map_eq_zero (Polynomial.taylorAlgHom r).toRingHom
    (by change Polynomial.taylor r _ = _; simp [Polynomial.taylor_apply]) n hp

/-- Inverse Taylor translation $p(X) \mapsto p(-r + X)$ sends $(X)^n$ into $(X - r)^n$, hence
vanishes modulo $(X - r)^n$. -/
lemma taylorAlgHom_neg_mem_X_sub_C_pow (r : A) (n : ℕ) (p : A[X])
    (hp : p ∈ Ideal.span {(Polynomial.X : A[X])} ^ n) :
    Ideal.Quotient.mk (Ideal.span {Polynomial.X - Polynomial.C r} ^ n)
        (Polynomial.taylorAlgHom (-r) p) = 0 :=
  mk_span_pow_map_eq_zero (Polynomial.taylorAlgHom (-r)).toRingHom
    (by change Polynomial.taylor (-r) _ = _; simp [Polynomial.taylor_apply, sub_eq_add_neg]) n hp

/-- Forward Taylor shift $A$-algebra homomorphism
$\widehat{A[X]}_{(X - r)} \to_{\mathrm{Alg}} \widehat{A[X]}_{(X)}$ sending $X \mapsto r + X$. -/
noncomputable def taylorShiftToAdicCompletionX (r : A) :
    AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X] →ₐ[A]
      AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X] :=
  AdicCompletion.liftAlgHom (Ideal.span {(Polynomial.X : A[X])})
    (fun n ↦ (Ideal.Quotient.liftₐ (Ideal.span {Polynomial.X - Polynomial.C r} ^ n)
      ((Ideal.Quotient.mkₐ A (Ideal.span {(Polynomial.X : A[X])} ^ n)).comp
        (Polynomial.taylorAlgHom r)) (taylorAlgHom_mem_X_pow A r n)).comp
        ((AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C r}) n).restrictScalars A))
    (fun hle ↦ AdicCompletion.quotientLift_evalₐ_coherent _ (taylorAlgHom_mem_X_pow A r) hle)

/-- Explicit unfolding of `HabiroRing.taylorShiftToAdicCompletionX` via
`AdicCompletion.liftAlgHom`. -/
lemma taylorShiftToAdicCompletionX_def (r : A) :
    taylorShiftToAdicCompletionX A r =
      AdicCompletion.liftAlgHom (Ideal.span {(Polynomial.X : A[X])})
        (fun n ↦ (Ideal.Quotient.liftₐ (Ideal.span {Polynomial.X - Polynomial.C r} ^ n)
          ((Ideal.Quotient.mkₐ A (Ideal.span {(Polynomial.X : A[X])} ^ n)).comp
            (Polynomial.taylorAlgHom r)) (taylorAlgHom_mem_X_pow A r n)).comp
            ((AdicCompletion.evalₐ
              (Ideal.span {Polynomial.X - Polynomial.C r}) n).restrictScalars A))
        (fun hle ↦
          AdicCompletion.quotientLift_evalₐ_coherent _ (taylorAlgHom_mem_X_pow A r) hle) := rfl

private lemma evalₐ_taylorShiftToAdicCompletionX_of_mk (r : A) (n : ℕ) (p : A[X])
    (x : AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X])
    (hx : AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C r}) n x =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X - Polynomial.C r} ^ n) p) :
    AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n
        (taylorShiftToAdicCompletionX A r x) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n) (Polynomial.taylor r p) := by
  rw [taylorShiftToAdicCompletionX_def, AdicCompletion.evalₐ_liftAlgHom]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hx]
  rfl

/-- Action of `HabiroRing.taylorShiftToAdicCompletionX` on a polynomial $p \in A[X]$. -/
@[simp, grind =] lemma taylorShiftToAdicCompletionX_algebraMap_polynomial (r : A) (p : A[X]) :
    taylorShiftToAdicCompletionX A r
        (algebraMap A[X] (AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X]) p) =
      algebraMap A[X] (AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X])
        (Polynomial.taylor r p) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_taylorShiftToAdicCompletionX_of_mk A r n p _
    ((AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C r}) n).commutes p)]
  exact ((AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n).commutes _).symm

/-- Inverse Taylor shift $A$-algebra homomorphism
$\widehat{A[X]}_{(X)} \to_{\mathrm{Alg}} \widehat{A[X]}_{(X - r)}$ sending $X \mapsto X - r$. -/
noncomputable def adicCompletionXToTaylorShift (r : A) :
    AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X] →ₐ[A]
      AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X] :=
  AdicCompletion.liftAlgHom (Ideal.span {Polynomial.X - Polynomial.C r})
    (fun n ↦ (Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : A[X])} ^ n)
      ((Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.X - Polynomial.C r} ^ n)).comp
        (Polynomial.taylorAlgHom (-r))) (taylorAlgHom_neg_mem_X_sub_C_pow A r n)).comp
        ((AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n).restrictScalars A))
    (fun hle ↦
      AdicCompletion.quotientLift_evalₐ_coherent _ (taylorAlgHom_neg_mem_X_sub_C_pow A r) hle)

/-- Explicit unfolding of `HabiroRing.adicCompletionXToTaylorShift` via
`AdicCompletion.liftAlgHom`. -/
lemma adicCompletionXToTaylorShift_def (r : A) :
    adicCompletionXToTaylorShift A r =
      AdicCompletion.liftAlgHom (Ideal.span {Polynomial.X - Polynomial.C r})
        (fun n ↦ (Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : A[X])} ^ n)
          ((Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.X - Polynomial.C r} ^ n)).comp
            (Polynomial.taylorAlgHom (-r))) (taylorAlgHom_neg_mem_X_sub_C_pow A r n)).comp
            ((AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n).restrictScalars A))
        (fun hle ↦
          AdicCompletion.quotientLift_evalₐ_coherent _
            (taylorAlgHom_neg_mem_X_sub_C_pow A r) hle) := rfl

private lemma evalₐ_adicCompletionXToTaylorShift_of_mk (r : A) (n : ℕ) (p : A[X])
    (x : AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X])
    (hx : AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n x =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X])} ^ n) p) :
    AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C r}) n
        (adicCompletionXToTaylorShift A r x) =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X - Polynomial.C r} ^ n)
        (Polynomial.taylor (-r) p) := by
  rw [adicCompletionXToTaylorShift_def, AdicCompletion.evalₐ_liftAlgHom]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hx]
  rfl

/-- Action of `HabiroRing.adicCompletionXToTaylorShift` on a polynomial $p \in A[X]$. -/
@[simp, grind =] lemma adicCompletionXToTaylorShift_algebraMap_polynomial (r : A) (p : A[X]) :
    adicCompletionXToTaylorShift A r
        (algebraMap A[X] (AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X]) p) =
      algebraMap A[X] (AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X])
        (Polynomial.taylor (-r) p) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_adicCompletionXToTaylorShift_of_mk A r n p _
    ((AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n).commutes p)]
  exact ((AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C r}) n).commutes _).symm

/-- Right inverse identity between `HabiroRing.taylorShiftToAdicCompletionX` and
`HabiroRing.adicCompletionXToTaylorShift` on $\widehat{A[X]}_{(X)}$. -/
lemma taylorShift_comp_inv (r : A) :
    (taylorShiftToAdicCompletionX A r).comp (adicCompletionXToTaylorShift A r) =
      AlgHom.id A (AdicCompletion (Ideal.span {(Polynomial.X : A[X])}) A[X]) := by
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : A[X])}) n x)
  rw [AlgHom.comp_apply, AlgHom.id_apply,
    evalₐ_taylorShiftToAdicCompletionX_of_mk A r n (Polynomial.taylor (-r) p) _
      (evalₐ_adicCompletionXToTaylorShift_of_mk A r n p x hp.symm),
    ← hp, Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero]

/-- Left inverse identity between `HabiroRing.adicCompletionXToTaylorShift` and
`HabiroRing.taylorShiftToAdicCompletionX` on $\widehat{A[X]}_{(X - r)}$. -/
lemma inv_comp_taylorShift (r : A) :
    (adicCompletionXToTaylorShift A r).comp (taylorShiftToAdicCompletionX A r) =
      AlgHom.id A (AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X]) := by
  refine AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C r}) n x)
  rw [AlgHom.comp_apply, AlgHom.id_apply,
    evalₐ_adicCompletionXToTaylorShift_of_mk A r n (Polynomial.taylor r p) _
      (evalₐ_taylorShiftToAdicCompletionX_of_mk A r n p x hp.symm),
    ← hp, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]

/-- Taylor shift $A$-algebra isomorphism
$\widehat{A[X]}_{(X - r)} \simeq_{\mathrm{Alg}} A\llbracket T \rrbracket$ sending
$X \mapsto r + T$ (so $X - r \mapsto T$). -/
noncomputable def taylorAdicCompletionAlgEquiv (r : A) :
    AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X] ≃ₐ[A] PowerSeries A :=
  (AlgEquiv.ofAlgHom (taylorShiftToAdicCompletionX A r) (adicCompletionXToTaylorShift A r)
    (taylorShift_comp_inv A r) (inv_comp_taylorShift A r)).trans
    (adicCompletionXAlgEquivPowerSeries A)

/-- Explicit forward unfolding of `HabiroRing.taylorAdicCompletionAlgEquiv`. -/
lemma taylorAdicCompletionAlgEquiv_def (r : A)
    (x : AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X]) :
    taylorAdicCompletionAlgEquiv A r x =
      adicCompletionXAlgEquivPowerSeries A (taylorShiftToAdicCompletionX A r x) := rfl

/-- Explicit inverse unfolding of `HabiroRing.taylorAdicCompletionAlgEquiv`. -/
lemma taylorAdicCompletionAlgEquiv_symm_def (r : A) (φ : PowerSeries A) :
    (taylorAdicCompletionAlgEquiv A r).symm φ =
      adicCompletionXToTaylorShift A r ((adicCompletionXAlgEquivPowerSeries A).symm φ) := rfl

/-- Finite-level truncation characterization of `HabiroRing.taylorAdicCompletionAlgEquiv`
modulo $T^n$. -/
lemma mk_pow_taylorAdicCompletionAlgEquiv (r : A) (n : ℕ) (p : A[X])
    (x : AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X])
    (hx : AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C r}) n x =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X - Polynomial.C r} ^ n) p) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n)
        (taylorAdicCompletionAlgEquiv A r x) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n)
        (Polynomial.taylor r p : PowerSeries A) := by
  rw [taylorAdicCompletionAlgEquiv_def]
  exact mk_pow_adicCompletionXAlgEquivPowerSeries A n (Polynomial.taylor r p) _
    (evalₐ_taylorShiftToAdicCompletionX_of_mk A r n p x hx)

/-- Action of `HabiroRing.taylorAdicCompletionAlgEquiv` on a polynomial $p \in A[X]$. -/
@[simp, grind =] theorem taylorAdicCompletionAlgEquiv_algebraMap_polynomial (r : A) (p : A[X]) :
    taylorAdicCompletionAlgEquiv A r
        (algebraMap A[X] (AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X]) p) =
      (Polynomial.taylor r p : PowerSeries A) := by
  rw [taylorAdicCompletionAlgEquiv_def, taylorShiftToAdicCompletionX_algebraMap_polynomial,
    adicCompletionXAlgEquivPowerSeries_algebraMap_polynomial]

/-- Action of the inverse of `HabiroRing.taylorAdicCompletionAlgEquiv` on the power-series
indeterminate `PowerSeries.X`, sending $T \mapsto X - r$. -/
@[simp, grind =] lemma taylorAdicCompletionAlgEquiv_symm_X (r : A) :
    (taylorAdicCompletionAlgEquiv A r).symm PowerSeries.X =
      algebraMap A[X] (AdicCompletion (Ideal.span {Polynomial.X - Polynomial.C r}) A[X])
        (Polynomial.X - Polynomial.C r) := by
  rw [taylorAdicCompletionAlgEquiv_symm_def, adicCompletionXAlgEquivPowerSeries_symm_X,
    adicCompletionXToTaylorShift_algebraMap_polynomial]
  congr 1
  simp [Polynomial.taylor_apply, sub_eq_add_neg]

/-- Level-$n$ projection of the inverse of `HabiroRing.taylorAdicCompletionAlgEquiv` via
`Polynomial.taylor` and `PowerSeries.trunc`. -/
@[simp, grind =] lemma evalₐ_taylorAdicCompletionAlgEquiv_symm (r : A) (n : ℕ) (φ : PowerSeries A) :
    AdicCompletion.evalₐ (Ideal.span {Polynomial.X - Polynomial.C r}) n
        ((taylorAdicCompletionAlgEquiv A r).symm φ) =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X - Polynomial.C r} ^ n)
        (Polynomial.taylor (-r) (PowerSeries.trunc n φ)) := by
  rw [taylorAdicCompletionAlgEquiv_symm_def]
  exact evalₐ_adicCompletionXToTaylorShift_of_mk A r n (PowerSeries.trunc n φ) _
    (evalₐ_adicCompletionXAlgEquivPowerSeries_symm A n φ)

end TaylorAdicCompletionEquiv

section PowerSeriesExpansionAtOne

variable (A : Type*) [CommRing A]

/-- Taylor shifting at $1$ and coercing into `PowerSeries` maps the level-$k$ Habiro ideal
$I_k(A)$ into $(T)^k$, hence vanishes modulo $(T)^k$. -/
lemma taylor_one_eq_zero_of_mem_pochhammerIdeal (k : ℕ) (p : A[X])
    (hp : p ∈ pochhammerIdeal A k) :
    (((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ k)).comp
        (Polynomial.coeToPowerSeries.algHom A)).comp (Polynomial.taylorAlgHom (1 : A))) p = 0 :=
  mk_span_pow_map_eq_zero
    (((Polynomial.coeToPowerSeries.algHom A).comp (Polynomial.taylorAlgHom (1 : A))).toRingHom)
    (by
      change ((Polynomial.taylor (1 : A) ((Polynomial.X : A[X]) - 1) : A[X]) : PowerSeries A) = _
      simp [Polynomial.taylor_apply])
    k (pochhammerIdeal_le_X_sub_one_pow A k hp)

/-- Projective coherence across levels $m \le n$ of the truncated $(q - 1)$-adic Taylor maps on
`HabiroRing`. -/
lemma toPowerSeriesAtOne_coherent {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ A
        (Ideal.pow_le_pow_right (I := Ideal.span {(PowerSeries.X : PowerSeries A)}) hle)).comp
      ((Ideal.Quotient.liftₐ (pochhammerIdeal A n)
        (((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ n)).comp
          (Polynomial.coeToPowerSeries.algHom A)).comp (Polynomial.taylorAlgHom (1 : A)))
        (taylor_one_eq_zero_of_mem_pochhammerIdeal A n)).comp
          ((evalLevel A n).restrictScalars A)) =
    (Ideal.Quotient.liftₐ (pochhammerIdeal A m)
      (((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ m)).comp
        (Polynomial.coeToPowerSeries.algHom A)).comp (Polynomial.taylorAlgHom (1 : A)))
      (taylor_one_eq_zero_of_mem_pochhammerIdeal A m)).comp
        ((evalLevel A m).restrictScalars A) := by
  ext f
  obtain ⟨p, hp⟩ := mkLevel_surjective A n (evalLevel A n f)
  have hm : evalLevel A m f = Ideal.Quotient.mk (pochhammerIdeal A m) p := by
    rw [← transitionMap_evalLevel hle f, ← hp, transitionMap_mkLevel, mkLevel_def]
  rw [mkLevel_def] at hp
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← hp, hm]
  rfl

/-- Canonical $(q - 1)$-adic Taylor expansion $A$-algebra homomorphism
$\iota_1^{\mathrm{ps}} : \mathcal{H}_A \to_{\mathrm{Alg}} A\llbracket T \rrbracket$ at $q = 1 + T$
(so $q - 1 \mapsto T$). -/
noncomputable def toPowerSeriesAtOne : HabiroRing A →ₐ[A] PowerSeries A :=
  IsAdicComplete.liftAlgHom (Ideal.span {(PowerSeries.X : PowerSeries A)})
    (fun k ↦ (Ideal.Quotient.liftₐ (pochhammerIdeal A k)
      (((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ k)).comp
        (Polynomial.coeToPowerSeries.algHom A)).comp (Polynomial.taylorAlgHom (1 : A)))
      (taylor_one_eq_zero_of_mem_pochhammerIdeal A k)).comp ((evalLevel A k).restrictScalars A))
    (fun hle ↦ toPowerSeriesAtOne_coherent A hle)

/-- Explicit unfolding of `HabiroRing.toPowerSeriesAtOne` via `IsAdicComplete.liftAlgHom`. -/
lemma toPowerSeriesAtOne_def :
    toPowerSeriesAtOne A =
      IsAdicComplete.liftAlgHom (Ideal.span {(PowerSeries.X : PowerSeries A)})
        (fun k ↦ (Ideal.Quotient.liftₐ (pochhammerIdeal A k)
          (((Ideal.Quotient.mkₐ A (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ k)).comp
            (Polynomial.coeToPowerSeries.algHom A)).comp (Polynomial.taylorAlgHom (1 : A)))
          (taylor_one_eq_zero_of_mem_pochhammerIdeal A k)).comp
            ((evalLevel A k).restrictScalars A))
        (fun hle ↦ toPowerSeriesAtOne_coherent A hle) := rfl

/-- Finite-level truncation characterization of `HabiroRing.toPowerSeriesAtOne`: modulo $T^k$,
applying `HabiroRing.toPowerSeriesAtOne` agrees with applying `Polynomial.taylor` at $1$ to any
polynomial representative at level $k$. -/
lemma mk_pow_toPowerSeriesAtOne (k : ℕ) (p : A[X]) (f : HabiroRing A)
    (hf : evalLevel A k f = mkLevel A k p) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ k)
        (toPowerSeriesAtOne A f) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries A)} ^ k)
        (Polynomial.taylor 1 p : PowerSeries A) := by
  rw [mkLevel_def] at hf
  rw [toPowerSeriesAtOne_def, IsAdicComplete.mk_liftAlgHom]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hf]
  rfl

/-- On polynomials $p \in A[X]$, `HabiroRing.toPowerSeriesAtOne` sends $p(q)$ to the shifted
polynomial `Polynomial.taylor` at $1$ viewed as a formal power series in $T = q - 1$. -/
@[simp, grind =] theorem toPowerSeriesAtOne_algebraMap_polynomial (p : A[X]) :
    toPowerSeriesAtOne A (algebraMap A[X] (HabiroRing A) p) =
      (Polynomial.taylor 1 p : PowerSeries A) :=
  powerSeries_eq_of_mk_span_X_pow_succ_eq fun d ↦
    mk_pow_toPowerSeriesAtOne A (d + 1) p (algebraMap A[X] (HabiroRing A) p) rfl

/-- Image of the distinguished element `HabiroRing.q` under `HabiroRing.toPowerSeriesAtOne`:
$\iota_1^{\mathrm{ps}}(q) = 1 + T$. -/
@[simp, grind =] theorem toPowerSeriesAtOne_q :
    toPowerSeriesAtOne A (q A) = 1 + PowerSeries.X := by
  rw [q_def, toPowerSeriesAtOne_algebraMap_polynomial]
  have ht : Polynomial.taylor (1 : A) Polynomial.X = 1 + Polynomial.X := by
    simp [Polynomial.taylor_apply, add_comm]
  rw [ht, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]

/-- Image of $q - 1 \in \mathcal{H}_A$ under `HabiroRing.toPowerSeriesAtOne`:
$\iota_1^{\mathrm{ps}}(q - 1) = T$. -/
@[simp, grind =] theorem toPowerSeriesAtOne_q_sub_one :
    toPowerSeriesAtOne A (q A - 1) = PowerSeries.X := by
  rw [map_sub, map_one, toPowerSeriesAtOne_q, add_sub_cancel_left]

end PowerSeriesExpansionAtOne

end HabiroRing
