module

public import PaperLib.Dynamics.PeriodicPts.SemigroupPreperiodic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# Coordinatewise Polynomial Maps, Affine Krull Dimension, and Dynamical Mordell–Lang

This module develops coordinatewise univariate polynomial maps on affine spaces
$\mathbb{A}^\iota(R) = (\iota \to R)$ and bridges their discrete iterates to endomorphism word
semigroups (`Dynamics.evalWord`, `Dynamics.semigroupOrbit`), proves (under standard Lean axioms)
Krull-dimension
characterizations of `MvPolynomial.zeroLocus` and the unconditional zero-dimensional Dynamical
Mordell–Lang theorem, and formalizes the canonical open Dynamical Mordell–Lang Conjecture
(`Dynamics.DynamicalMordellLangConjecture`) with its diagonal specialization and `[Nontrivial]`
non-vacuity and sharpness witnesses.

## Main declarations

- `Polynomial.coordEval`, `Polynomial.coordComp`, `Polynomial.coordEval_comp`,
  `Polynomial.iterate_coordEval_eq_evalWord`,
  `Polynomial.range_iterate_coordEval_eq_semigroupOrbit`,
  `Polynomial.isPreperiodic_unit_coordEval_iff_finite_range`: coordinatewise polynomial maps,
  composition, and semigroup-orbit bridges.
- `MvPolynomial.finite_zeroLocus_of_ringKrullDim_le_zero`,
  `MvPolynomial.finite_zeroLocus_iff_ringKrullDim_le_zero`,
  `MvPolynomial.infinite_zeroLocus_iff_pos_ringKrullDim`: Krull-dimension finiteness and
  infinitude characterizations for `MvPolynomial.zeroLocus`.
- `Dynamics.finite_zeroLocus_inter_orbit_of_ringKrullDim_le_zero`,
  `Dynamics.finite_zeroLocus_inter_semigroupOrbit_of_ringKrullDim_le_zero`,
  `Dynamics.dynamicalMordellLangConjecture_of_finite`: unconditional zero-dimensional and
  finite-field Dynamical Mordell–Lang results.
- `Dynamics.HasNoPosDimPeriodicSubvariety`, `Dynamics.DynamicalMordellLangConjecture`,
  `MvPolynomial.diagonalIdeal`, `MvPolynomial.mem_zeroLocus_diagonalIdeal_iff`,
  `Dynamics.dynamicalMordellLangConjecture_diagonal_spec`: canonical open conjecture and diagonal
  specialization.
- `MvPolynomial.infinite_zeroLocus_diagonalIdeal`, `MvPolynomial.pos_ringKrullDim_diagonalIdeal`,
  `MvPolynomial.ringKrullDim_quotient_span_range_X`,
  `Dynamics.hasNoPosDimPeriodicSubvariety_diagonal_X_add_one`,
  `Dynamics.not_hasNoPosDimPeriodicSubvariety_diagonal_same`,
  `Dynamics.infinite_zeroLocus_diagonalIdeal_inter_orbit_X_sq`: `[Nontrivial]` non-vacuity and
  sharpness witnesses.
-/

@[expose] public section

section CoordinatePolynomialMaps

namespace Polynomial

section Semiring

variable {R ι : Type*} [Semiring R]

/-- Coordinatewise evaluation of an $\iota$-indexed family $f : \iota \to R[X]$ of univariate
polynomials on $\iota \to R$, sending $x \mapsto (i \mapsto f_i(x_i))$. -/
def coordEval (f : ι → R[X]) (x : ι → R) : ι → R :=
  fun i ↦ (f i).eval (x i)

/-- Definitional equality for `Polynomial.coordEval`. -/
lemma coordEval_def (f : ι → R[X]) (x : ι → R) :
    coordEval f x = fun i ↦ (f i).eval (x i) :=
  rfl

/-- Componentwise evaluation formula for `Polynomial.coordEval`. -/
@[simp, grind =] lemma coordEval_apply (f : ι → R[X]) (x : ι → R) (i : ι) :
    coordEval f x i = (f i).eval (x i) :=
  rfl

/-- Evaluating the coordinatewise identity tuple $i \mapsto X$ fixes every point
$x : \iota \to R$. -/
@[simp] lemma coordEval_const_X (x : ι → R) :
    coordEval (fun _ : ι ↦ (Polynomial.X : R[X])) x = x := by
  ext i
  simp

/-- Coordinatewise composition of two $\iota$-indexed families of univariate polynomials
$f, g : \iota \to R[X]$, defined by $(f \circ_{\mathrm{coord}} g)_i = f_i \circ g_i$. -/
noncomputable def coordComp (f g : ι → R[X]) : ι → R[X] :=
  fun i ↦ (f i).comp (g i)

/-- Definitional equality for `Polynomial.coordComp`. -/
lemma coordComp_def (f g : ι → R[X]) :
    coordComp f g = fun i ↦ (f i).comp (g i) :=
  rfl

/-- Componentwise evaluation formula for `Polynomial.coordComp`. -/
@[simp, grind =] lemma coordComp_apply (f g : ι → R[X]) (i : ι) :
    coordComp f g i = (f i).comp (g i) :=
  rfl

/-- Each coordinate of the $n$-fold iterate `(coordEval f)^[n] x` equals the $n$-fold iterate of
`(f i).eval` at `x i`. -/
theorem iterate_coordEval_apply (f : ι → R[X]) (n : ℕ) (x : ι → R) (i : ι) :
    ((coordEval f)^[n] x) i = ((f i).eval)^[n] (x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coordEval_apply, ih]

/-- The $n$-fold iterate `(coordEval f)^[n]` coincides with `Dynamics.evalWord` along the
length-$n$ constant `Unit` word `List.replicate n ()`. -/
theorem iterate_coordEval_eq_evalWord (f : ι → R[X]) (n : ℕ) :
    (coordEval f)^[n] = Dynamics.evalWord (fun _ : Unit ↦ coordEval f) (List.replicate n ()) :=
  (Dynamics.evalWord_replicate (fun _ : Unit ↦ coordEval f) n ()).symm

/-- Evaluating any word $w : \mathrm{List}\,\mathrm{Unit}$ under `Dynamics.evalWord` for
`coordEval f` yields `(coordEval f)^[w.length]`. -/
theorem evalWord_unit_coordEval (f : ι → R[X]) (w : List Unit) :
    Dynamics.evalWord (fun _ : Unit ↦ coordEval f) w = (coordEval f)^[w.length] := by
  have hw : w = List.replicate w.length () := List.eq_replicate_iff.mpr ⟨rfl, fun _ _ ↦ rfl⟩
  conv_lhs => rw [hw]
  exact Dynamics.evalWord_replicate (fun _ : Unit ↦ coordEval f) w.length ()

/-- The endomorphism semigroup generated by `coordEval f` over `Unit` consists precisely of the
iterates `(coordEval f)^[n]` for $n \in \mathbb{N}$. -/
theorem generatedSemigroup_unit_coordEval (f : ι → R[X]) :
    Dynamics.generatedSemigroup (fun _ : Unit ↦ coordEval f) =
      Set.range (fun n : ℕ ↦ (coordEval f)^[n]) := by
  ext g
  simp only [Dynamics.mem_generatedSemigroup_iff, Set.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.length, (evalWord_unit_coordEval f w).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate n (), (iterate_coordEval_eq_evalWord f n).symm⟩

/-- The length-$n$ stratum `Dynamics.mapsOfLength` of `coordEval f` over `Unit` is the singleton
`{(coordEval f)^[n]}`. -/
theorem mapsOfLength_unit_coordEval (f : ι → R[X]) (n : ℕ) :
    Dynamics.mapsOfLength (fun _ : Unit ↦ coordEval f) n = {(coordEval f)^[n]} := by
  ext g
  simp only [Dynamics.mem_mapsOfLength_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    exact evalWord_unit_coordEval f w
  · intro hg
    exact ⟨List.replicate n (), List.length_replicate,
      (iterate_coordEval_eq_evalWord f n).symm.trans hg.symm⟩

/-- The forward iterate orbit `Set.range (fun n ↦ (coordEval f)^[n] x)` coincides with the
semigroup orbit `Dynamics.semigroupOrbit (fun _ : Unit ↦ coordEval f) x`. -/
theorem range_iterate_coordEval_eq_semigroupOrbit (f : ι → R[X]) (x : ι → R) :
    Set.range (fun n : ℕ ↦ (coordEval f)^[n] x) =
      Dynamics.semigroupOrbit (fun _ : Unit ↦ coordEval f) x := by
  ext y
  simp only [Set.mem_range, Dynamics.mem_semigroupOrbit_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate n (), congrFun (iterate_coordEval_eq_evalWord f n).symm x⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.length, congrFun (evalWord_unit_coordEval f w).symm x⟩

/-- A point $x : \iota \to R$ is semigroup-preperiodic for `fun _ : Unit ↦ coordEval f` if and
only if its forward iterate orbit under `coordEval f` is finite. -/
theorem isPreperiodic_unit_coordEval_iff_finite_range (f : ι → R[X]) (x : ι → R) :
    Dynamics.IsPreperiodic (fun _ : Unit ↦ coordEval f) x ↔
      (Set.range (fun n : ℕ ↦ (coordEval f)^[n] x)).Finite := by
  constructor
  · intro hpre
    rw [Dynamics.isPreperiodic_iff] at hpre
    rcases hpre with ⟨u, v, hv_ne, hfix⟩
    rw [evalWord_unit_coordEval, evalWord_unit_coordEval, ← Function.iterate_add_apply] at hfix
    have hmem : x ∈ Dynamics.singlePreperiodicSet (coordEval f) :=
      (Dynamics.mem_singlePreperiodicSet_iff_exists_pos_add (coordEval f) x).mpr
        ⟨u.length, v.length, List.length_pos_iff.mpr hv_ne, hfix⟩
    exact (Dynamics.mem_singlePreperiodicSet_iff_finite_range (coordEval f) x).mp hmem
  · intro hfin
    exact Dynamics.isPreperiodic_of_mem_singlePreperiodicSet (i := ())
      ((Dynamics.mem_singlePreperiodicSet_iff_finite_range (coordEval f) x).mpr hfin)

end Semiring

section CommSemiring

variable {R ι : Type*} [CommSemiring R]

/-- Over a commutative semiring, `coordEval` turns coordinatewise polynomial composition
`coordComp f g` into function composition at every point $x : \iota \to R$. -/
@[simp] lemma coordEval_comp (f g : ι → R[X]) (x : ι → R) :
    coordEval (coordComp f g) x = coordEval f (coordEval g x) := by
  ext i
  simp [Polynomial.eval_comp]

/-- Function-level equality `coordEval (coordComp f g) = coordEval f ∘ coordEval g` over a
commutative semiring. -/
lemma coordEval_comp_eq (f g : ι → R[X]) :
    coordEval (coordComp f g) = coordEval f ∘ coordEval g :=
  _root_.funext (fun x ↦ coordEval_comp f g x)

end CommSemiring

end Polynomial

end CoordinatePolynomialMaps

section ZeroLocusDimension

namespace MvPolynomial

section AnyField

private lemma vanishingIdeal_singleton_injective {K σ : Type*} [Field K] :
    Function.Injective (fun x : σ → K ↦ (vanishingIdeal K {x} : Ideal (MvPolynomial σ K))) := by
  intro x y hxy
  dsimp only at hxy
  ext i
  have hx : X i - C (x i) ∈ (vanishingIdeal K {x} : Ideal (MvPolynomial σ K)) := by
    simp
  have hy : X i - C (x i) ∈ (vanishingIdeal K {y} : Ideal (MvPolynomial σ K)) := hxy ▸ hx
  rw [mem_vanishingIdeal_singleton_iff, map_sub, aeval_X, aeval_C] at hy
  simpa using (sub_eq_zero.mp hy).symm

variable {K σ : Type*} [Field K] [Finite σ]

/-- Over any field $K$ and finite variable type $\sigma$, if the quotient coordinate ring
$K[X_\sigma] / I$ has Krull dimension at most $0$, then the affine zero locus
`MvPolynomial.zeroLocus K I` is finite. -/
theorem finite_zeroLocus_of_ringKrullDim_le_zero {I : Ideal (MvPolynomial σ K)}
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ I) ≤ 0) :
    (zeroLocus K I).Finite := by
  have hle0 : Ring.KrullDimLE 0 (MvPolynomial σ K ⧸ I) :=
    Ring.krullDimLE_iff.mpr (by simpa using hdim)
  have hmax : ∀ P ∈ I.minimalPrimes, P.IsMaximal :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mp hle0
  have hmin_fin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have himg : ((fun x : σ → K ↦ (vanishingIdeal K {x} : Ideal (MvPolynomial σ K))) ''
      zeroLocus K I) ⊆ I.minimalPrimes := by
    rintro _ ⟨x, hx, rfl⟩
    have hIx : I ≤ (vanishingIdeal K {x} : Ideal (MvPolynomial σ K)) := by
      intro p hp
      exact (mem_vanishingIdeal_singleton_iff x p).mpr (hx p hp)
    obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hIx
    have hPmax : P.IsMaximal := hmax P hP
    have hPeq : P = (vanishingIdeal K {x} : Ideal (MvPolynomial σ K)) :=
      hPmax.eq_of_le Ideal.IsPrime.ne_top' hPx
    simpa only [← hPeq] using hP
  exact (hmin_fin.subset himg).of_finite_image vanishingIdeal_singleton_injective.injOn

end AnyField

section AlgClosed

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- Over an algebraically closed field $K$ and finite variable type $\sigma$, the affine zero locus
`MvPolynomial.zeroLocus K I` is finite if and only if `ringKrullDim (MvPolynomial σ K ⧸ I) ≤ 0`. -/
theorem finite_zeroLocus_iff_ringKrullDim_le_zero (I : Ideal (MvPolynomial σ K)) :
    (zeroLocus K I).Finite ↔ ringKrullDim (MvPolynomial σ K ⧸ I) ≤ 0 := by
  refine ⟨fun hfin ↦ ?_, finite_zeroLocus_of_ringKrullDim_le_zero⟩
  classical
  have hmax : ∀ P ∈ I.minimalPrimes, P.IsMaximal := by
    intro P hP
    have hPprime : P.IsPrime := hP.1.1
    have hIP : I ≤ P := hP.1.2
    have hradP : I.radical ≤ P := hPprime.radical_le_iff.mpr hIP
    have hinf_le : hfin.toFinset.inf
        (fun x : σ → K ↦ (vanishingIdeal K {x} : Ideal (MvPolynomial σ K))) ≤
        vanishingIdeal K (zeroLocus K I) := by
      intro p hp x hx
      have hmem_inf :
          Ideal.span {p} ≤ hfin.toFinset.inf
            (fun y : σ → K ↦ (vanishingIdeal K {y} : Ideal (MvPolynomial σ K))) :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)
      have hmem_x : p ∈ (vanishingIdeal K {x} : Ideal (MvPolynomial σ K)) :=
        (Ideal.span_le.mp (hmem_inf.trans (Finset.inf_le (hfin.mem_toFinset.mpr hx))))
          (Set.mem_singleton p)
      exact (mem_vanishingIdeal_singleton_iff x p).mp hmem_x
    rw [vanishingIdeal_zeroLocus_eq_radical] at hinf_le
    obtain ⟨x, _, hxP⟩ := hPprime.inf_le'.mp (hinf_le.trans hradP)
    exact ((inferInstance : (vanishingIdeal K {x} : Ideal (MvPolynomial σ K)).IsMaximal).eq_of_le
      hPprime.ne_top hxP) ▸ inferInstance
  have hle0 : Ring.KrullDimLE 0 (MvPolynomial σ K ⧸ I) :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr hmax
  simpa using (Ring.krullDimLE_iff (n := 0)).mp hle0

/-- Over an algebraically closed field $K$ and finite variable type $\sigma$, the affine zero locus
`MvPolynomial.zeroLocus K I` is infinite if and only if
`0 < ringKrullDim (MvPolynomial σ K ⧸ I)`. -/
theorem infinite_zeroLocus_iff_pos_ringKrullDim (I : Ideal (MvPolynomial σ K)) :
    (zeroLocus K I).Infinite ↔ 0 < ringKrullDim (MvPolynomial σ K ⧸ I) :=
  (not_congr (finite_zeroLocus_iff_ringKrullDim_le_zero I)).trans not_le

end AlgClosed

end MvPolynomial

end ZeroLocusDimension

section DynamicalMordellLang

namespace Dynamics

open Polynomial MvPolynomial

/-- A coordinatewise polynomial map $f : \mathrm{Fin}\,k \to K[X]$ and an ideal
$I \subseteq K[X_0, \dots, X_{k-1}]$ satisfy `Dynamics.HasNoPosDimPeriodicSubvariety` if no prime
ideal $J \ge I$ with nonempty affine zero locus `MvPolynomial.zeroLocus K J` and positive Krull
dimension `0 < ringKrullDim (MvPolynomial (Fin k) K ⧸ J)` has a positive iterate
`(coordEval f)^[n]` ($n > 0$) mapping `MvPolynomial.zeroLocus K J` into itself. -/
def HasNoPosDimPeriodicSubvariety (K : Type*) [Field K] {k : ℕ} (f : Fin k → K[X])
    (I : Ideal (MvPolynomial (Fin k) K)) : Prop :=
  ∀ J : Ideal (MvPolynomial (Fin k) K),
    J.IsPrime →
    I ≤ J →
    (MvPolynomial.zeroLocus K J).Nonempty →
    0 < ringKrullDim (MvPolynomial (Fin k) K ⧸ J) →
    ¬ ∃ n : ℕ, 0 < n ∧
      Set.MapsTo ((coordEval f)^[n]) (MvPolynomial.zeroLocus K J) (MvPolynomial.zeroLocus K J)

/-- Definitional equality for `Dynamics.HasNoPosDimPeriodicSubvariety`. -/
lemma hasNoPosDimPeriodicSubvariety_def (K : Type*) [Field K] {k : ℕ} (f : Fin k → K[X])
    (I : Ideal (MvPolynomial (Fin k) K)) :
    HasNoPosDimPeriodicSubvariety K f I =
      ∀ J : Ideal (MvPolynomial (Fin k) K), J.IsPrime → I ≤ J →
        (MvPolynomial.zeroLocus K J).Nonempty → 0 < ringKrullDim (MvPolynomial (Fin k) K ⧸ J) →
        ¬ ∃ n : ℕ, 0 < n ∧
          Set.MapsTo ((coordEval f)^[n])
            (MvPolynomial.zeroLocus K J) (MvPolynomial.zeroLocus K J) :=
  rfl

/-- Logical characterization of `Dynamics.HasNoPosDimPeriodicSubvariety`. -/
@[simp, grind =] lemma hasNoPosDimPeriodicSubvariety_iff (K : Type*) [Field K] {k : ℕ}
    (f : Fin k → K[X]) (I : Ideal (MvPolynomial (Fin k) K)) :
    HasNoPosDimPeriodicSubvariety K f I ↔
      ∀ J : Ideal (MvPolynomial (Fin k) K), J.IsPrime → I ≤ J →
        (MvPolynomial.zeroLocus K J).Nonempty → 0 < ringKrullDim (MvPolynomial (Fin k) K ⧸ J) →
        ¬ ∃ n : ℕ, 0 < n ∧
          Set.MapsTo ((coordEval f)^[n])
            (MvPolynomial.zeroLocus K J) (MvPolynomial.zeroLocus K J) :=
  Iff.rfl

/-- Projection from `Dynamics.HasNoPosDimPeriodicSubvariety` rejecting invariance at any positive
iterate $n > 0$. -/
lemma HasNoPosDimPeriodicSubvariety.not_mapsTo_iterate {K : Type*} [Field K] {k : ℕ}
    {f : Fin k → K[X]} {I : Ideal (MvPolynomial (Fin k) K)}
    (h : HasNoPosDimPeriodicSubvariety K f I) {J : Ideal (MvPolynomial (Fin k) K)}
    (hJ : J.IsPrime) (hIJ : I ≤ J) (hne : (MvPolynomial.zeroLocus K J).Nonempty)
    (hdim : 0 < ringKrullDim (MvPolynomial (Fin k) K ⧸ J)) {n : ℕ} (hn : 0 < n) :
    ¬ Set.MapsTo ((coordEval f)^[n]) (MvPolynomial.zeroLocus K J) (MvPolynomial.zeroLocus K J) :=
  fun hmaps ↦ h J hJ hIJ hne hdim ⟨n, hn, hmaps⟩

/-- Monotonicity of `Dynamics.HasNoPosDimPeriodicSubvariety` under ideal enlargement $I \le I'$. -/
lemma HasNoPosDimPeriodicSubvariety.mono {K : Type*} [Field K] {k : ℕ} {f : Fin k → K[X]}
    {I I' : Ideal (MvPolynomial (Fin k) K)} (h : HasNoPosDimPeriodicSubvariety K f I)
    (hII' : I ≤ I') : HasNoPosDimPeriodicSubvariety K f I' :=
  fun J hJ hI'J hne hdim ↦ h J hJ (hII'.trans hI'J) hne hdim

/-- Every zero-dimensional ideal `ringKrullDim (MvPolynomial (Fin k) K ⧸ I) ≤ 0` unconditionally
satisfies `Dynamics.HasNoPosDimPeriodicSubvariety` for any coordinatewise polynomial map. -/
theorem hasNoPosDimPeriodicSubvariety_of_ringKrullDim_le_zero (K : Type*) [Field K] {k : ℕ}
    (f : Fin k → K[X]) {I : Ideal (MvPolynomial (Fin k) K)}
    (hdim : ringKrullDim (MvPolynomial (Fin k) K ⧸ I) ≤ 0) :
    HasNoPosDimPeriodicSubvariety K f I := by
  intro J _ hIJ _ hJdim
  have hle : ringKrullDim (MvPolynomial (Fin k) K ⧸ J) ≤
      ringKrullDim (MvPolynomial (Fin k) K ⧸ I) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIJ)
  exact False.elim (not_lt.mpr (hle.trans hdim) hJdim)

/-- **Zero-dimensional Dynamical Mordell–Lang (unconditional)**: over any field $K$ and any
$k \in \mathbb{N}$, if `ringKrullDim (MvPolynomial (Fin k) K ⧸ I) ≤ 0`, then `zeroLocus K I` has
finite intersection with every forward orbit of `coordEval f`. -/
theorem finite_zeroLocus_inter_orbit_of_ringKrullDim_le_zero {K : Type*} [Field K] {k : ℕ}
    (f : Fin k → K[X]) {I : Ideal (MvPolynomial (Fin k) K)}
    (hdim : ringKrullDim (MvPolynomial (Fin k) K ⧸ I) ≤ 0) (x : Fin k → K) :
    (MvPolynomial.zeroLocus K I ∩ Set.range (fun n : ℕ ↦ (coordEval f)^[n] x)).Finite :=
  (MvPolynomial.finite_zeroLocus_of_ringKrullDim_le_zero hdim).inter_of_left _

/-- **Zero-dimensional Dynamical Mordell–Lang via semigroup orbit (unconditional)**: over any
field $K$, if `ringKrullDim (MvPolynomial (Fin k) K ⧸ I) ≤ 0`, then `zeroLocus K I` has finite
intersection with `Dynamics.semigroupOrbit (fun _ : Unit ↦ coordEval f) x`. -/
theorem finite_zeroLocus_inter_semigroupOrbit_of_ringKrullDim_le_zero {K : Type*} [Field K] {k : ℕ}
    (f : Fin k → K[X]) {I : Ideal (MvPolynomial (Fin k) K)}
    (hdim : ringKrullDim (MvPolynomial (Fin k) K ⧸ I) ≤ 0) (x : Fin k → K) :
    (MvPolynomial.zeroLocus K I ∩
      Dynamics.semigroupOrbit (fun _ : Unit ↦ coordEval f) x).Finite := by
  rw [← Polynomial.range_iterate_coordEval_eq_semigroupOrbit]
  exact finite_zeroLocus_inter_orbit_of_ringKrullDim_le_zero f hdim x

/-- **The Dynamical Mordell–Lang Conjecture** (Ghioca–Tucker) for coordinatewise polynomial
endomorphisms over a field $K$: for every $k \in \mathbb{N}$, every $k$-tuple $f : \mathrm{Fin}\,k
\to K[X]$, and every ideal $I \subseteq K[X_0, \dots, X_{k-1}]$ satisfying
`Dynamics.HasNoPosDimPeriodicSubvariety K f I`, the affine zero locus
`MvPolynomial.zeroLocus K I` has finite intersection with the forward orbit of every
$x \in \mathbb{A}^k(K)$ under `Polynomial.coordEval f`. -/
def DynamicalMordellLangConjecture (K : Type*) [Field K] : Prop :=
  ∀ {k : ℕ} (f : Fin k → K[X]) (I : Ideal (MvPolynomial (Fin k) K)),
    HasNoPosDimPeriodicSubvariety K f I →
    ∀ x : Fin k → K,
      (MvPolynomial.zeroLocus K I ∩ Set.range (fun n : ℕ ↦ (coordEval f)^[n] x)).Finite

/-- Definitional equality for `Dynamics.DynamicalMordellLangConjecture`. -/
lemma dynamicalMordellLangConjecture_def (K : Type*) [Field K] :
    DynamicalMordellLangConjecture K =
      (∀ {k : ℕ} (f : Fin k → K[X]) (I : Ideal (MvPolynomial (Fin k) K)),
        HasNoPosDimPeriodicSubvariety K f I →
        ∀ x : Fin k → K,
          (MvPolynomial.zeroLocus K I ∩ Set.range (fun n : ℕ ↦ (coordEval f)^[n] x)).Finite) :=
  rfl

/-- Logical characterization of `Dynamics.DynamicalMordellLangConjecture`. -/
@[simp, grind =] lemma dynamicalMordellLangConjecture_iff (K : Type*) [Field K] :
    DynamicalMordellLangConjecture K ↔
      ∀ {k : ℕ} (f : Fin k → K[X]) (I : Ideal (MvPolynomial (Fin k) K)),
        HasNoPosDimPeriodicSubvariety K f I →
        ∀ x : Fin k → K,
          (MvPolynomial.zeroLocus K I ∩ Set.range (fun n : ℕ ↦ (coordEval f)^[n] x)).Finite :=
  Iff.rfl

/-- Unconditional validity of `Dynamics.DynamicalMordellLangConjecture` over any finite field. -/
theorem dynamicalMordellLangConjecture_of_finite (K : Type*) [Field K] [Finite K] :
    DynamicalMordellLangConjecture K :=
  fun _ _ _ _ ↦ Set.toFinite _

end Dynamics

end DynamicalMordellLang

section DiagonalAndWitnesses

namespace MvPolynomial

/-- The diagonal ideal $(X_0 - X_1) \subseteq K[X_0, X_1]$ cutting out the diagonal line
$\Delta = \{(t, t)\} \subseteq \mathbb{A}^2(K)$. -/
noncomputable def diagonalIdeal (K : Type*) [CommRing K] : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 1}

/-- Definitional equality for `MvPolynomial.diagonalIdeal`. -/
lemma diagonalIdeal_def (K : Type*) [CommRing K] :
    diagonalIdeal K = Ideal.span {MvPolynomial.X 0 - MvPolynomial.X 1} :=
  rfl

/-- Membership characterization for the affine zero locus of `MvPolynomial.diagonalIdeal`:
$x \in V(X_0 - X_1) \iff x_0 = x_1$. -/
lemma mem_zeroLocus_diagonalIdeal_iff {K : Type*} [Field K] (x : Fin 2 → K) :
    x ∈ zeroLocus K (diagonalIdeal K) ↔ x 0 = x 1 := by
  rw [diagonalIdeal_def, zeroLocus_span]
  simp [sub_eq_zero]

/-- Canonical $K$-algebra isomorphism `MvPolynomial (Fin 2) K ⧸ diagonalIdeal K ≃ₐ[K] K[X]`. -/
noncomputable def quotientDiagonalIdealAlgEquiv (K : Type*) [CommRing K] :
    (MvPolynomial (Fin 2) K ⧸ diagonalIdeal K) ≃ₐ[K] Polynomial K :=
  let φ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval (fun _ : Fin 2 ↦ Polynomial.X)
  have hker : diagonalIdeal K ≤ RingHom.ker φ.toRingHom := by
    rw [diagonalIdeal_def, Ideal.span_le]
    rintro _ rfl
    simp [φ]
  AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ (diagonalIdeal K) φ hker)
    ((Ideal.Quotient.mkₐ K (diagonalIdeal K)).comp (Polynomial.aeval (MvPolynomial.X 0)))
    (by
      apply Polynomial.algHom_ext
      have hcomp := Ideal.Quotient.liftₐ_comp (diagonalIdeal K) φ hker
      simpa [Ideal.Quotient.mkₐ_eq_mk, φ] using AlgHom.congr_fun hcomp (MvPolynomial.X 0))
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      have hcomp := Ideal.Quotient.liftₐ_comp (diagonalIdeal K) φ hker
      have hval : Ideal.Quotient.liftₐ (diagonalIdeal K) φ hker
          (Ideal.Quotient.mk (diagonalIdeal K) (MvPolynomial.X i)) = Polynomial.X := by
        simpa [Ideal.Quotient.mkₐ_eq_mk, φ] using AlgHom.congr_fun hcomp (MvPolynomial.X i)
      dsimp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [hval, Polynomial.aeval_X]
      fin_cases i
      · rfl
      · have hmem : MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) ∈ diagonalIdeal K :=
          Ideal.subset_span (Set.mem_singleton _)
        exact sub_eq_zero.mp (by
          simpa [map_sub] using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem))

/-- Forward evaluation of `MvPolynomial.quotientDiagonalIdealAlgEquiv` on quotient classes. -/
@[simp] lemma quotientDiagonalIdealAlgEquiv_mk (K : Type*) [CommRing K]
    (p : MvPolynomial (Fin 2) K) :
    quotientDiagonalIdealAlgEquiv K (Ideal.Quotient.mk (diagonalIdeal K) p) =
      aeval (fun _ : Fin 2 ↦ Polynomial.X) p :=
  rfl

/-- Inverse evaluation of `MvPolynomial.quotientDiagonalIdealAlgEquiv`. -/
@[simp] lemma quotientDiagonalIdealAlgEquiv_symm_apply (K : Type*) [CommRing K]
    (p : Polynomial K) :
    (quotientDiagonalIdealAlgEquiv K).symm p =
      Ideal.Quotient.mk (diagonalIdeal K) (Polynomial.aeval (MvPolynomial.X 0) p) :=
  rfl

/-- Over any field $K$, `MvPolynomial.diagonalIdeal K` is a prime ideal. -/
theorem isPrime_diagonalIdeal (K : Type*) [Field K] : (diagonalIdeal K).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime (diagonalIdeal K)).mp
    (quotientDiagonalIdealAlgEquiv K).toRingEquiv.isDomain

/-- Over any field $K$, the coordinate ring `MvPolynomial (Fin 2) K ⧸ diagonalIdeal K` has Krull
dimension $1$. -/
theorem ringKrullDim_quotient_diagonalIdeal (K : Type*) [Field K] :
    ringKrullDim (MvPolynomial (Fin 2) K ⧸ diagonalIdeal K) = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (quotientDiagonalIdealAlgEquiv K).toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- Over any field $K$, the diagonal coordinate ring `MvPolynomial (Fin 2) K ⧸ diagonalIdeal K`
has strictly positive Krull dimension. -/
theorem pos_ringKrullDim_diagonalIdeal (K : Type*) [Field K] :
    0 < ringKrullDim (MvPolynomial (Fin 2) K ⧸ diagonalIdeal K) := by
  rw [ringKrullDim_quotient_diagonalIdeal]
  exact WithBot.coe_pos.mpr zero_lt_one

/-- Over any infinite field $K$, the affine diagonal `MvPolynomial.zeroLocus K (diagonalIdeal K)`
is infinite. -/
theorem infinite_zeroLocus_diagonalIdeal (K : Type*) [Field K] [Infinite K] :
    (zeroLocus K (diagonalIdeal K)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : K ↦ (![t, t] : Fin 2 → K))
    (fun s t hst ↦ congrFun hst 0) ?_
  intro t
  rw [mem_zeroLocus_diagonalIdeal_iff]
  rfl

/-- Over any field $K$ and index type $\sigma$, the coordinate ideal generated by all
indeterminates `Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K))` has quotient
ring isomorphic to $K$ and hence Krull dimension $0 \le 0$ (witnessing a nontrivial
zero-dimensional ideal alongside the $1$-dimensional `diagonalIdeal K`). -/
theorem ringKrullDim_quotient_span_range_X (K σ : Type*) [Field K] :
    ringKrullDim (MvPolynomial σ K ⧸ Ideal.span (Set.range (X : σ → MvPolynomial σ K))) = 0 := by
  let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range (X : σ → MvPolynomial σ K))
  let φ : MvPolynomial σ K →+* K := eval (0 : σ → K)
  have hker : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [φ]
  have hsurj : Function.Surjective φ := fun c ↦ ⟨C c, by simp [φ]⟩
  have hsub : ∀ p : MvPolynomial σ K, p - C (φ p) ∈ I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp' hq' =>
      simpa [φ, map_add, sub_add_sub_comm] using I.add_mem hp' hq'
    | mul_X p i _ =>
      have hXi : X i ∈ I := Ideal.subset_span ⟨i, rfl⟩
      simpa [φ, map_mul, eval_X] using I.mul_mem_left p hXi
  have hle : RingHom.ker φ ≤ I := by
    intro p hp
    have hp0 : φ p = 0 := hp
    simpa [hp0] using hsub p
  have heq : I = RingHom.ker φ := le_antisymm hker hle
  have e : (MvPolynomial σ K ⧸ I) ≃+* K :=
    (Ideal.quotEquivOfEq heq).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field]

end MvPolynomial

namespace Dynamics

open Polynomial MvPolynomial

/-- Specialization of `Dynamics.DynamicalMordellLangConjecture` to the affine diagonal line
$V(X_0 - X_1) \subseteq \mathbb{A}^2(K)$. -/
theorem dynamicalMordellLangConjecture_diagonal_spec {K : Type*} [Field K]
    (hDML : DynamicalMordellLangConjecture K) (f : Fin 2 → K[X])
    (hNoPer : HasNoPosDimPeriodicSubvariety K f (diagonalIdeal K)) (x : Fin 2 → K) :
    (MvPolynomial.zeroLocus K (diagonalIdeal K) ∩
      Set.range (fun n : ℕ ↦ (coordEval f)^[n] x)).Finite :=
  hDML f (diagonalIdeal K) hNoPer x

private lemma iterate_eval_X (K : Type*) [CommSemiring K] (n : ℕ) (c : K) :
    ((Polynomial.X : K[X]).eval)^[n] c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.eval_X]

private lemma iterate_eval_X_add_one (K : Type*) [CommSemiring K] (n : ℕ) (c : K) :
    ((Polynomial.X + 1 : K[X]).eval)^[n] c = c + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Nat.cast_succ, add_assoc]

private lemma iterate_eval_X_sq (K : Type*) [CommSemiring K] (n : ℕ) (c : K) :
    ((Polynomial.X ^ 2 : K[X]).eval)^[n] c = c ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul,
      Nat.pow_succ]

/-- **Positive-dimensional non-vacuity witness**: over any field $K$ of characteristic zero, the
affine diagonal `diagonalIdeal K` (of Krull dimension $1 > 0$) contains no positive-dimensional
subvariety periodic under `![Polynomial.X, Polynomial.X + 1]`. -/
theorem hasNoPosDimPeriodicSubvariety_diagonal_X_add_one (K : Type*) [Field K] [CharZero K] :
    HasNoPosDimPeriodicSubvariety K ![Polynomial.X, Polynomial.X + 1] (diagonalIdeal K) := by
  rintro J _ hIJ ⟨x, hxJ⟩ _ ⟨n, hn, hmaps⟩
  have hx_diag : x 0 = x 1 :=
    (mem_zeroLocus_diagonalIdeal_iff x).mp (MvPolynomial.zeroLocus_anti_mono hIJ hxJ)
  have hy_diag : ((coordEval ![Polynomial.X, Polynomial.X + 1])^[n] x) 0 =
      ((coordEval ![Polynomial.X, Polynomial.X + 1])^[n] x) 1 :=
    (mem_zeroLocus_diagonalIdeal_iff _).mp (MvPolynomial.zeroLocus_anti_mono hIJ (hmaps hxJ))
  rw [iterate_coordEval_apply, iterate_coordEval_apply] at hy_diag
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy_diag
  rw [iterate_eval_X, iterate_eval_X_add_one, hx_diag] at hy_diag
  have hn0 : (n : K) = 0 := (add_left_cancel ((add_zero (x 1)).trans hy_diag)).symm
  exact hn.ne' (Nat.cast_eq_zero.mp hn0)

/-- **Negative witness for `HasNoPosDimPeriodicSubvariety`**: over any field $K$ and for any
univariate polynomial $p \in K[X]$, the diagonal map `![p, p]` maps the prime positive-dimensional
diagonal line `diagonalIdeal K` into itself at iterate $1$, refuting
`HasNoPosDimPeriodicSubvariety K ![p, p] (diagonalIdeal K)`. -/
theorem not_hasNoPosDimPeriodicSubvariety_diagonal_same (K : Type*) [Field K] (p : K[X]) :
    ¬ HasNoPosDimPeriodicSubvariety K ![p, p] (diagonalIdeal K) := by
  intro hno
  refine hno (diagonalIdeal K) (isPrime_diagonalIdeal K) le_rfl
    ⟨0, (mem_zeroLocus_diagonalIdeal_iff 0).mpr rfl⟩ (pos_ringKrullDim_diagonalIdeal K)
    ⟨1, Nat.one_pos, fun x hx ↦ ?_⟩
  rw [mem_zeroLocus_diagonalIdeal_iff] at hx ⊢
  rw [Function.iterate_one]
  simp [coordEval_apply, hx]

/-- **Hypothesis-sharpness witness**: over any field $K$ of characteristic zero, the coordinatewise
squaring map `![Polynomial.X ^ 2, Polynomial.X ^ 2]` starting at `![2, 2]` has infinite
intersection with `MvPolynomial.zeroLocus K (diagonalIdeal K)`, demonstrating that
`HasNoPosDimPeriodicSubvariety` is essential in `DynamicalMordellLangConjecture`. -/
theorem infinite_zeroLocus_diagonalIdeal_inter_orbit_X_sq (K : Type*) [Field K] [CharZero K] :
    (MvPolynomial.zeroLocus K (diagonalIdeal K) ∩
      Set.range (fun n : ℕ ↦
        (coordEval ![Polynomial.X ^ 2, Polynomial.X ^ 2])^[n] ![2, 2])).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (coordEval ![Polynomial.X ^ 2, Polynomial.X ^ 2])^[n] ![2, 2]) ?_ ?_
  · intro m n hmn
    have h0 := congrFun hmn 0
    dsimp only at h0
    rw [iterate_coordEval_apply, iterate_coordEval_apply] at h0
    simp only [Matrix.cons_val_zero] at h0
    rw [iterate_eval_X_sq, iterate_eval_X_sq] at h0
    have hnat : ((2 ^ (2 ^ m) : ℕ) : K) = ((2 ^ (2 ^ n) : ℕ) : K) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h0
    have hpow : 2 ^ (2 ^ m) = 2 ^ (2 ^ n) := Nat.cast_injective hnat
    exact Nat.pow_right_injective (by decide : 1 < 2)
      (Nat.pow_right_injective (by decide : 1 < 2) hpow)
  · intro n
    refine ⟨?_, ⟨n, rfl⟩⟩
    rw [mem_zeroLocus_diagonalIdeal_iff, iterate_coordEval_apply, iterate_coordEval_apply]
    simp

end Dynamics

end DiagonalAndWitnesses
