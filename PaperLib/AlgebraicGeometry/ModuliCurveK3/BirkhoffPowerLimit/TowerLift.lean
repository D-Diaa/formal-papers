module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffAlgebra
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalDeform
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Power-Series Inverse Limits and Artinian Birkhoff Basis Lifting

This module develops the inverse-limit and basis-lifting machinery for passing from a flat
Artinian deformation tower over `TruncPoly k n` to a formal power-series Birkhoff--Grothendieck
algebra over `PowerSeries k`:

1. **Power-series inverse limit**: `powerSeriesToTrunc`, coefficient extraction `truncCoeff`,
   compatibility with `truncProj` and `truncToBase`, and bounded-degree polynomial lifting
   `exists_poly_powerSeries_of_compat`.
2. **Artinian basis lifting**: `existsUnique_basis_step` (automatic free-basis lifting across
   each Artinian step `n → n + 1`) and `birkhoffAlgEquivOfFreeBasis`.

## Main declarations

* `AlgebraicGeometry.powerSeriesToTrunc`, `AlgebraicGeometry.powerSeriesToTrunc_C`,
  `AlgebraicGeometry.powerSeriesToTrunc_X`,
  `AlgebraicGeometry.truncProj_comp_powerSeriesToTrunc`,
  `AlgebraicGeometry.truncToBase_comp_powerSeriesToTrunc`: canonical truncation homomorphism
  `PowerSeries R →+* TruncPoly R n` modulo `(X ^ (n + 1))` and its compatibility lemmas.
* `AlgebraicGeometry.truncCoeff`, `AlgebraicGeometry.truncCoeff_mk`,
  `AlgebraicGeometry.truncCoeff_zero`, `AlgebraicGeometry.truncCoeff_powerSeriesToTrunc`,
  `AlgebraicGeometry.truncCoeff_truncProj`, `AlgebraicGeometry.nontrivial_truncPoly`,
  `AlgebraicGeometry.eq_truncEps_pow_mul_truncCoeff`,
  `AlgebraicGeometry.powerSeries_eq_of_toTrunc_eq`: coefficient extraction from `TruncPoly R n`,
  nontriviality witness for `TruncPoly R n`, kernel characterization, and truncation extensionality.
* `AlgebraicGeometry.exists_powerSeries_of_compat`, `AlgebraicGeometry.polynomial_finset_sum_coeff`,
  `AlgebraicGeometry.exists_poly_powerSeries_of_compat`: inverse-limit lifting of compatible
  sequences in `TruncPoly R n` and bounded-degree polynomials over `TruncPoly R n`.
* `AlgebraicGeometry.mem_ideal_map_of_isLocalization_away`,
  `AlgebraicGeometry.aeval_eq_sum_range_of_le`, `AlgebraicGeometry.existsUnique_basis_step`:
  localization ideal membership, bounded-degree `eval₂` expansion, and automatic free-basis
  lifting across a single flat Artinian thickening `n → n + 1`.
* `AlgebraicGeometry.birkhoffAlgEquivOfFreeBasis`,
  `AlgebraicGeometry.birkhoffAlgEquivOfFreeBasis_apply`,
  `AlgebraicGeometry.birkhoffAlgEquivOfFreeBasis_birkhoffT`,
  `AlgebraicGeometry.birkhoffAlgEquivOfFreeBasis_birkhoffGen`,
  `AlgebraicGeometry.birkhoffAlgEquivOfFreeBasis_algebraMap`: ring isomorphism
  `BirkhoffAlg hr c hc ≃+* Q` induced by a free `R[X]`-basis with Birkhoff structure constants `c`
  and its evaluation API.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section PowerSeriesTruncLimit

/-- Canonical truncation homomorphism `R⟦X⟧ →+* TruncPoly R n` modulo `(X ^ (n + 1))`. -/
noncomputable def powerSeriesToTrunc (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries R →+* TruncPoly R n where
  toFun f := Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) f)
  map_one' := by
    change Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) (1 : PowerSeries R)) = 1
    rw [PowerSeries.trunc_one]
    rfl
  map_mul' f g := by
    change Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) (f * g)) =
      Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) f * PowerSeries.trunc (n + 1) g)
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro m hm
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc]
    simp only [hm, ↓reduceIte]
    rw [PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hm, ← Polynomial.coe_mul,
      Polynomial.coeff_coe, sub_self]
  map_zero' := by
    change Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) (0 : PowerSeries R)) = 0
    rw [map_zero, map_zero]
  map_add' f g := by
    change Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) (f + g)) =
      Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) f) +
        Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) g)
    rw [map_add, map_add]

/-- Truncation sends a constant power series `PowerSeries.C a` to `truncC R n a`. -/
@[simp]
theorem powerSeriesToTrunc_C {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    powerSeriesToTrunc R n (PowerSeries.C a) = truncC R n a := by
  change Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) (PowerSeries.C a)) =
    Ideal.Quotient.mk _ (Polynomial.C a)
  rw [PowerSeries.trunc_C]

/-- Truncation sends the power-series indeterminate `PowerSeries.X` to `truncEps R n`. -/
@[simp]
theorem powerSeriesToTrunc_X {R : Type*} [CommRing R] (n : ℕ) :
    powerSeriesToTrunc R n (PowerSeries.X : PowerSeries R) = truncEps R n := by
  cases n with
  | zero =>
    change Ideal.Quotient.mk _ (PowerSeries.trunc 1 (PowerSeries.X : PowerSeries R)) =
      Ideal.Quotient.mk _ (Polynomial.X : R[X])
    rw [PowerSeries.trunc_one_X, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  | succ m =>
    change Ideal.Quotient.mk _ (PowerSeries.trunc (m + 2) (PowerSeries.X : PowerSeries R)) =
      Ideal.Quotient.mk _ (Polynomial.X : R[X])
    rw [PowerSeries.trunc_X]

/-- Composing `truncProj R n` with `powerSeriesToTrunc R (n + 1)` recovers
`powerSeriesToTrunc R n`. -/
@[simp]
theorem truncProj_comp_powerSeriesToTrunc (R : Type*) [CommRing R] (n : ℕ) :
    (truncProj R n).comp (powerSeriesToTrunc R (n + 1)) = powerSeriesToTrunc R n := by
  refine RingHom.ext fun f ↦ ?_
  change Ideal.Quotient.mk _ (PowerSeries.trunc (n + 2) f) =
    Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) f)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  have hm2 : m < n + 2 := by omega
  simp only [hm, hm2, ↓reduceIte, sub_self]

/-- Composing `truncToBase R n` with `powerSeriesToTrunc R n` recovers
`PowerSeries.constantCoeff`. -/
@[simp]
theorem truncToBase_comp_powerSeriesToTrunc (R : Type*) [CommRing R] (n : ℕ) :
    (truncToBase R n).comp (powerSeriesToTrunc R n) = PowerSeries.constantCoeff := by
  refine RingHom.ext fun f ↦ ?_
  change (PowerSeries.trunc (n + 1) f).eval 0 = PowerSeries.constantCoeff f
  rw [← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- Extraction of the `m`-th coefficient (`m ≤ n`) from `TruncPoly R n`. -/
noncomputable def truncCoeff (R : Type*) [CommRing R] (n m : ℕ) (hm : m ≤ n) :
    TruncPoly R n → R :=
  Quotient.lift (fun p : R[X] ↦ p.coeff m) fun p q hpq ↦ by
    have hmem : p - q ∈ Ideal.span {(Polynomial.X : R[X]) ^ (n + 1)} :=
      Ideal.Quotient.eq.mp (Quotient.sound hpq)
    have hc := Polynomial.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hmem) m (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero] at hc
    exact hc

/-- Evaluating `truncCoeff` on the quotient class of a polynomial `p` returns `p.coeff m`. -/
@[simp]
theorem truncCoeff_mk {R : Type*} [CommRing R] (n m : ℕ) (hm : m ≤ n) (p : R[X]) :
    truncCoeff R n m hm (Ideal.Quotient.mk _ p) = p.coeff m :=
  rfl

/-- Every truncated coefficient of `0 : TruncPoly R n` vanishes. -/
@[simp]
theorem truncCoeff_zero {R : Type*} [CommRing R] (n m : ℕ) (hm : m ≤ n) :
    truncCoeff R n m hm 0 = 0 :=
  Polynomial.coeff_zero m

/-- Extracting the `m`-th coefficient (`m ≤ n`) after `powerSeriesToTrunc` recovers
`PowerSeries.coeff m`. -/
@[simp]
theorem truncCoeff_powerSeriesToTrunc {R : Type*} [CommRing R] (n m : ℕ) (hm : m ≤ n)
    (f : PowerSeries R) :
    truncCoeff R n m hm (powerSeriesToTrunc R n f) = PowerSeries.coeff m f := by
  change (PowerSeries.trunc (n + 1) f).coeff m = PowerSeries.coeff m f
  rw [PowerSeries.coeff_trunc]
  have hlt : m < n + 1 := by omega
  simp only [hlt, ↓reduceIte]

/-- Projecting from `TruncPoly R (n + 1)` to `TruncPoly R n` preserves coefficients of degree
`m ≤ n`. -/
@[simp]
theorem truncCoeff_truncProj {R : Type*} [CommRing R] (n m : ℕ) (hm : m ≤ n)
    (x : TruncPoly R (n + 1)) :
    truncCoeff R n m hm (truncProj R n x) =
      truncCoeff R (n + 1) m (Nat.le_succ_of_le hm) x := by
  induction x using Quotient.inductionOn with
  | h p => rfl

/-- Over any nontrivial commutative ring `R`, the truncated polynomial ring `TruncPoly R n` is
nontrivial. -/
theorem nontrivial_truncPoly {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    Nontrivial (TruncPoly R n) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have hc := congrArg (truncCoeff R n 0 (Nat.zero_le n)) h
  have h1 : truncCoeff R n 0 (Nat.zero_le n) 1 = 1 := AddMonoidAlgebra.coeff_one_zero
  rw [h1, truncCoeff_zero] at hc
  exact one_ne_zero hc

/-- Any element in the kernel of `truncProj R n` equals `truncEps R (n + 1) ^ (n + 1)` times its
`(n + 1)`-st coefficient. -/
theorem eq_truncEps_pow_mul_truncCoeff {R : Type*} [CommRing R] (n : ℕ)
    {x : TruncPoly R (n + 1)} (hx : truncProj R n x = 0) :
    x = truncEps R (n + 1) ^ (n + 1) *
      truncC R (n + 1) (truncCoeff R (n + 1) (n + 1) le_rfl x) := by
  obtain ⟨a, rfl⟩ := (truncProj_eq_zero_iff n x).mp hx
  have hc : truncCoeff R (n + 1) (n + 1) le_rfl
      (truncEps R (n + 1) ^ (n + 1) * truncC R (n + 1) a) = a := by
    change (Polynomial.X ^ (n + 1) * Polynomial.C a).coeff (n + 1) = a
    simp
  rw [hc]

/-- Two formal power series with identical truncations at every level `n` are equal. -/
theorem powerSeries_eq_of_toTrunc_eq {R : Type*} [CommRing R] {f g : PowerSeries R}
    (h : ∀ n : ℕ, powerSeriesToTrunc R n f = powerSeriesToTrunc R n g) : f = g := by
  ext n
  rw [← truncCoeff_powerSeriesToTrunc n n le_rfl f,
    ← truncCoeff_powerSeriesToTrunc n n le_rfl g, h n]

/-- Every compatible sequence `x : ∀ n, TruncPoly R n` lifts to a formal power series
`f : PowerSeries R`. -/
theorem exists_powerSeries_of_compat {R : Type*} [CommRing R]
    (x : ∀ n : ℕ, TruncPoly R n)
    (hx : ∀ n : ℕ, truncProj R n (x (n + 1)) = x n) :
    ∃ f : PowerSeries R, ∀ n : ℕ, powerSeriesToTrunc R n f = x n := by
  refine ⟨PowerSeries.mk fun m ↦ truncCoeff R m m le_rfl (x m), fun n ↦ ?_⟩
  have hshift : ∀ k m (hmk : m ≤ k),
      truncCoeff R k m hmk (x k) = truncCoeff R m m le_rfl (x m) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      rfl
    | succ k ih =>
      intro m hmk
      by_cases hle : m ≤ k
      · rw [← truncCoeff_truncProj k m hle (x (k + 1)), hx k, ih m hle]
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        rfl
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x n)
  rw [← hp]
  change Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) _) = Ideal.Quotient.mk _ p
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc]
  simp only [hm, ↓reduceIte, PowerSeries.coeff_mk]
  have hmn : m ≤ n := by omega
  rw [← hshift n m hmn, ← hp, truncCoeff_mk, sub_self]

/-- The `m`-th coefficient of a finite sum of polynomials equals the sum of their `m`-th
coefficients. -/
theorem polynomial_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  change Polynomial.lcoeff R m (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.lcoeff R m (f i)
  exact map_sum (Polynomial.lcoeff R m) f s

/-- Every compatible sequence of polynomials `p n : (TruncPoly R n)[X]` of uniformly bounded
degree `≤ D` lifts to a polynomial `P : (PowerSeries R)[X]` of degree `≤ D`. -/
theorem exists_poly_powerSeries_of_compat {R : Type*} [CommRing R] (D : ℕ)
    (p : ∀ n : ℕ, (TruncPoly R n)[X])
    (hdeg : ∀ n : ℕ, (p n).natDegree ≤ D)
    (hcompat : ∀ n : ℕ, (p (n + 1)).map (truncProj R n) = p n) :
    ∃ P : (PowerSeries R)[X],
      P.natDegree ≤ D ∧ ∀ n : ℕ, P.map (powerSeriesToTrunc R n) = p n := by
  have hcoeff : ∀ j : Fin (D + 1), ∃ f : PowerSeries R,
      ∀ n : ℕ, powerSeriesToTrunc R n f = (p n).coeff j.val := fun j ↦
    exists_powerSeries_of_compat (fun n ↦ (p n).coeff j.val) fun n ↦ by
      rw [← Polynomial.coeff_map, hcompat n]
  choose f hf using hcoeff
  refine ⟨∑ j : Fin (D + 1), Polynomial.monomial j.val (f j), ?_, fun n ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_monomial_le (f j)).trans (by omega)
  · ext m
    rw [Polynomial.coeff_map, polynomial_finset_sum_coeff]
    by_cases hm : m < D + 1
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (D + 1))]
      · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
        exact hf ⟨m, hm⟩ n
      · intro j _ hjm
        have hne : j.val ≠ m := fun h ↦ hjm (Fin.ext h)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have h0 : ∑ j : Fin (D + 1), (Polynomial.monomial j.val (f j)).coeff m = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hne : j.val ≠ m := by omega
          simp [hne]
      rw [h0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg n; omega)]

end PowerSeriesTruncLimit

section BirkhoffTowerLift

/-- If the image of `x : A` in the localization `B` away from `s` lies in
`Ideal.map (algebraMap A B) I`, then `s ^ K * x ∈ I` for some `K : ℕ`. -/
theorem mem_ideal_map_of_isLocalization_away {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (s : A) [IsLocalization.Away s B] (I : Ideal A) (x : A)
    (hx : algebraMap A B x ∈ Ideal.map (algebraMap A B) I) :
    ∃ K : ℕ, s ^ K * x ∈ I := by
  obtain ⟨⟨⟨a, ha⟩, s'⟩, heq⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) B).mp hx
  obtain ⟨K, hK⟩ := s'.2
  dsimp only at hK
  have heq' : algebraMap A B (s ^ K * x) = algebraMap A B a := by
    rw [map_mul, hK, mul_comm]
    exact heq
  obtain ⟨t', hmul⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s) B).mp heq'
  obtain ⟨L, hL⟩ := t'.2
  dsimp only at hL
  refine ⟨L + K, ?_⟩
  have h1 : s ^ (L + K) * x = s ^ L * a := by
    rw [pow_add, mul_assoc, hL]
    exact hmul
  rw [h1]
  exact Ideal.mul_mem_left I (s ^ L) ha

/-- Evaluating a polynomial `p` of degree `≤ D` via `Polynomial.eval₂RingHom` expands as a finite
sum over `Finset.range (D + 1)`. -/
theorem aeval_eq_sum_range_of_le {R A : Type*} [CommRing R] [CommRing A]
    (sc : R →+* A) (t : A) (p : R[X]) {D : ℕ} (hD : p.natDegree ≤ D) :
    Polynomial.eval₂RingHom sc t p =
      ∑ m ∈ Finset.range (D + 1), sc (p.coeff m) * t ^ m := by
  change p.eval₂ sc t = _
  exact Polynomial.eval₂_eq_sum_range' sc (Nat.lt_succ_of_le hD) t

/-- Automatic free-basis lifting step for a single Artinian thickening `n → n + 1`:
given a flat ideal `I_next ⊆ TruncPoly P (n + 1)` over `I_prev` and `I_base`, any lift `b_next`
of a free `(TruncPoly k n)[X]`-basis `b_prev` (reducing to a free `k[X]`-basis `b_base`)
is automatically a free `(TruncPoly k (n + 1))[X]`-basis of `TruncPoly P (n + 1) ⧸ I_next`. -/
theorem existsUnique_basis_step {k : Type*} [Field k] {r d n : ℕ}
    (I_base : Ideal (MvPolynomial (Fin r) k))
    (I_prev : Ideal (TruncPoly (MvPolynomial (Fin r) k) n))
    (I_next : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1)))
    (hproj : Ideal.map (truncProj (MvPolynomial (Fin r) k) n) I_next = I_prev)
    (hexact : ∀ a : MvPolynomial (Fin r) k,
      truncEps (MvPolynomial (Fin r) k) (n + 1) ^ (n + 1) *
        truncC (MvPolynomial (Fin r) k) (n + 1) a ∈ I_next ↔ a ∈ I_base)
    (t : MvPolynomial (Fin r) k)
    (b_base : Fin d → MvPolynomial (Fin r) k ⧸ I_base)
    (b_prev : Fin d → TruncPoly (MvPolynomial (Fin r) k) n ⧸ I_prev)
    (b_next : Fin d → TruncPoly (MvPolynomial (Fin r) k) (n + 1) ⧸ I_next)
    (hb_lift : ∀ i,
      Ideal.quotientMap I_prev (truncProj _ n) (by rw [← hproj]; exact Ideal.le_comap_map)
        (b_next i) = b_prev i)
    (hb_base : ∀ i,
      Ideal.quotientMap I_base (truncToBase _ (n + 1)) (by
        intro f hf
        have hmem : truncEps _ (n + 1) ^ (n + 1) * truncC _ (n + 1) (truncToBase _ (n + 1) f) ∈
            I_next := by
          rw [← truncEps_pow_mul_eq_truncToBase n f]
          exact Ideal.mul_mem_left I_next _ hf
        exact (hexact _).mp hmem) (b_next i) = b_base i)
    (hfree_base : ∀ x : MvPolynomial (Fin r) k ⧸ I_base,
      ∃! p : Fin d → k[X],
        x = ∑ i : Fin d,
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk I_base).comp MvPolynomial.C)
            (Ideal.Quotient.mk I_base t) (p i) * b_base i)
    (hfree_prev : ∀ x : TruncPoly (MvPolynomial (Fin r) k) n ⧸ I_prev,
      ∃! p : Fin d → (TruncPoly k n)[X],
        x = ∑ i : Fin d,
          Polynomial.eval₂RingHom
            ((Ideal.Quotient.mk I_prev).comp (truncMap MvPolynomial.C n))
            (Ideal.Quotient.mk I_prev (truncC _ n t)) (p i) * b_prev i) :
    ∀ x : TruncPoly (MvPolynomial (Fin r) k) (n + 1) ⧸ I_next,
      ∃! p : Fin d → (TruncPoly k (n + 1))[X],
        x = ∑ i : Fin d,
          Polynomial.eval₂RingHom
            ((Ideal.Quotient.mk I_next).comp (truncMap MvPolynomial.C (n + 1)))
            (Ideal.Quotient.mk I_next (truncC _ (n + 1) t)) (p i) * b_next i := by
  classical
  let P := MvPolynomial (Fin r) k
  let Q_base := P ⧸ I_base
  let Q_prev := TruncPoly P n ⧸ I_prev
  let Q_next := TruncPoly P (n + 1) ⧸ I_next
  let sc_base : k →+* Q_base := (Ideal.Quotient.mk I_base).comp MvPolynomial.C
  let sc_prev : TruncPoly k n →+* Q_prev :=
    (Ideal.Quotient.mk I_prev).comp (truncMap MvPolynomial.C n)
  let sc_next : TruncPoly k (n + 1) →+* Q_next :=
    (Ideal.Quotient.mk I_next).comp (truncMap MvPolynomial.C (n + 1))
  let ev_base : k[X] →+* Q_base :=
    Polynomial.eval₂RingHom sc_base (Ideal.Quotient.mk I_base t)
  let ev_prev : (TruncPoly k n)[X] →+* Q_prev :=
    Polynomial.eval₂RingHom sc_prev (Ideal.Quotient.mk I_prev (truncC P n t))
  let ev_next : (TruncPoly k (n + 1))[X] →+* Q_next :=
    Polynomial.eval₂RingHom sc_next (Ideal.Quotient.mk I_next (truncC P (n + 1) t))
  let hle_proj : I_next ≤ Ideal.comap (truncProj P n) I_prev := by
    rw [← hproj]; exact Ideal.le_comap_map
  let π : Q_next →+* Q_prev := Ideal.quotientMap I_prev (truncProj P n) hle_proj
  let hle_base : I_next ≤ Ideal.comap (truncToBase P (n + 1)) I_base := by
    intro f hf
    have hmem : truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) (truncToBase P (n + 1) f) ∈
        I_next := by
      rw [← truncEps_pow_mul_eq_truncToBase n f]
      exact Ideal.mul_mem_left I_next _ hf
    exact (hexact _).mp hmem
  let toBase : Q_next →+* Q_base := Ideal.quotientMap I_base (truncToBase P (n + 1)) hle_base
  have hπ_ev : ∀ p : (TruncPoly k (n + 1))[X],
      π (ev_next p) = ev_prev (p.map (truncProj k n)) := fun p ↦ by
    change π (p.eval₂ sc_next _) = (p.map (truncProj k n)).eval₂ sc_prev _
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
    have h1 : π.comp sc_next = sc_prev.comp (truncProj k n) := by
      refine RingHom.ext fun c ↦ ?_
      change Ideal.Quotient.mk I_prev (truncProj P n (truncMap MvPolynomial.C (n + 1) c)) =
        Ideal.Quotient.mk I_prev (truncMap MvPolynomial.C n (truncProj k n c))
      rw [truncProj_truncMap]
    have h2 : π (Ideal.Quotient.mk I_next (truncC P (n + 1) t)) =
        Ideal.Quotient.mk I_prev (truncC P n t) := by
      change Ideal.Quotient.mk I_prev (truncProj P n (truncC P (n + 1) t)) =
        Ideal.Quotient.mk I_prev (truncC P n t)
      rw [truncProj_truncC]
    rw [h1, h2]
  have hb_lift' : ∀ i : Fin d, π (b_next i) = b_prev i := hb_lift
  have hb_base' : ∀ i : Fin d, toBase (b_next i) = b_base i := hb_base
  let ι_top : Q_base → Q_next :=
    Quotient.lift
      (fun a : P ↦ Ideal.Quotient.mk I_next
        (truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) a))
      (fun a b hab ↦ by
        apply Ideal.Quotient.eq.mpr
        rw [← mul_sub, ← map_sub]
        exact (hexact (a - b)).mpr (Ideal.Quotient.eq.mp (Quotient.sound hab)))
  have hι_mk : ∀ a : P, ι_top (Ideal.Quotient.mk I_base a) =
      Ideal.Quotient.mk I_next (truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) a) :=
    fun _ ↦ rfl
  have hι_zero : ι_top 0 = 0 := by
    change Ideal.Quotient.mk I_next (truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) 0) = 0
    simp
  have hι_add : ∀ x y : Q_base, ι_top (x + y) = ι_top x + ι_top y := fun x y ↦ by
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        change Ideal.Quotient.mk I_next
            (truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) (a + b)) =
          Ideal.Quotient.mk I_next (truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) a) +
            Ideal.Quotient.mk I_next (truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) b)
        rw [map_add, mul_add, map_add]
  have hι_sum : ∀ (s : Finset (Fin d)) (f : Fin d → Q_base),
      ι_top (∑ i ∈ s, f i) = ∑ i ∈ s, ι_top (f i) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hι_zero
    | insert a s ha ih => simp only [Finset.sum_insert ha, hι_add, ih]
  have hι_inj : Function.Injective ι_top := fun x y hxy ↦ by
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        have hmem : truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) (a - b) ∈ I_next := by
          rw [map_sub, mul_sub]
          exact Ideal.Quotient.eq.mp hxy
        exact Ideal.Quotient.eq.mpr ((hexact (a - b)).mp hmem)
  have hι_mul : ∀ (y : Q_base) (z : Q_next), ι_top y * z = ι_top (y * toBase z) :=
    fun y z ↦ by
    induction y using Quotient.inductionOn with
    | h a =>
      induction z using Quotient.inductionOn with
      | h f =>
        change Ideal.Quotient.mk I_next
            ((truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) a) * f) =
          Ideal.Quotient.mk I_next
            (truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) (a * truncToBase P (n + 1) f))
        congr 1
        calc (truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) a) * f
            = (truncEps P (n + 1) ^ (n + 1) * f) * truncC P (n + 1) a := by ring
          _ = (truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) (truncToBase P (n + 1) f)) *
                truncC P (n + 1) a := by rw [truncEps_pow_mul_eq_truncToBase n f]
          _ = truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) (a * truncToBase P (n + 1) f) := by
              rw [map_mul]; ring
  let liftEpsPoly : k[X] → (TruncPoly k (n + 1))[X] := fun q ↦
    Polynomial.C (truncEps k (n + 1) ^ (n + 1)) * q.map (truncC k (n + 1))
  have hev_liftEps : ∀ q : k[X], ev_next (liftEpsPoly q) = ι_top (ev_base q) := fun q ↦ by
    dsimp only [liftEpsPoly]
    rw [map_mul]
    have h1 : ev_next (Polynomial.C (truncEps k (n + 1) ^ (n + 1))) =
        Ideal.Quotient.mk I_next (truncEps P (n + 1) ^ (n + 1)) := by
      change (Polynomial.C (truncEps k (n + 1) ^ (n + 1))).eval₂ sc_next _ = _
      rw [Polynomial.eval₂_C]
      simp only [sc_next, RingHom.comp_apply, map_pow, truncMap_truncEps]
      rfl
    have h2 : ev_next (q.map (truncC k (n + 1))) =
        Ideal.Quotient.mk I_next (truncC P (n + 1) (Polynomial.aeval t q)) := by
      change (q.map (truncC k (n + 1))).eval₂ sc_next _ =
        ((Ideal.Quotient.mk I_next).comp (truncC P (n + 1))) (q.eval₂ MvPolynomial.C t)
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
      have hsc : sc_next.comp (truncC k (n + 1)) =
          ((Ideal.Quotient.mk I_next).comp (truncC P (n + 1))).comp MvPolynomial.C := by
        refine RingHom.ext fun c ↦ ?_
        change Ideal.Quotient.mk I_next (truncMap MvPolynomial.C (n + 1) (truncC k (n + 1) c)) =
          Ideal.Quotient.mk I_next (truncC P (n + 1) (MvPolynomial.C c))
        rw [truncMap_truncC]
      rw [hsc]
      rfl
    have h3 : ev_base q = Ideal.Quotient.mk I_base (Polynomial.aeval t q) := by
      change q.eval₂ sc_base _ = Ideal.Quotient.mk I_base (q.eval₂ MvPolynomial.C t)
      rw [← Polynomial.hom_eval₂]
    rw [h1, h2, h3, hι_mk, ← map_mul]
  intro x
  obtain ⟨p_prev, hp_prev, _⟩ := hfree_prev (π x)
  have hp_prev' : π x = ∑ i : Fin d, ev_prev (p_prev i) * b_prev i := hp_prev
  have hlift_p : ∀ i : Fin d, ∃ p1 : (TruncPoly k (n + 1))[X],
      p1.map (truncProj k n) = p_prev i := fun i ↦
    Polynomial.map_surjective (truncProj k n) (truncProj_surjective k n) (p_prev i)
  choose p1 hp1 using hlift_p
  let rem : Q_next := x - ∑ i : Fin d, ev_next (p1 i) * b_next i
  have hrem_ker : π rem = 0 := by
    simp only [rem, map_sub, map_sum, map_mul, hπ_ev, hp1, hb_lift']
    rw [← hp_prev', sub_self]
  have hrem_ker' :
      Ideal.quotientMap (Ideal.map (truncProj P n) I_next) (truncProj P n)
        Ideal.le_comap_map rem = 0 := by
    have hsub : Ideal.map (truncProj P n) I_next = I_prev := hproj
    subst hsub
    exact hrem_ker
  obtain ⟨a, ha⟩ := (truncProj_quotient_ker I_next rem).mp hrem_ker'
  obtain ⟨q, hq, _⟩ := hfree_base (Ideal.Quotient.mk I_base a)
  have hq' : Ideal.Quotient.mk I_base a = ∑ i : Fin d, ev_base (q i) * b_base i := hq
  refine ⟨fun i ↦ p1 i + liftEpsPoly (q i), ?_, ?_⟩
  · have hrem_eq : rem = ∑ i : Fin d, ev_next (liftEpsPoly (q i)) * b_next i := by
      rw [ha, ← hι_mk a, hq', hι_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hev_liftEps, hι_mul, hb_base' i]
    have hx_eq : x = (∑ i : Fin d, ev_next (p1 i) * b_next i) + rem := by
      simp only [rem]; ring
    rw [hx_eq, hrem_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, add_mul]
  · intro p' hp'
    have hp'' : x = ∑ i : Fin d, ev_next (p' i) * b_next i := hp'
    let p0 : Fin d → (TruncPoly k (n + 1))[X] := fun i ↦ p1 i + liftEpsPoly (q i)
    have hrem_eq : rem = ∑ i : Fin d, ev_next (liftEpsPoly (q i)) * b_next i := by
      rw [ha, ← hι_mk a, hq', hι_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hev_liftEps, hι_mul, hb_base' i]
    have hp0 : x = ∑ i : Fin d, ev_next (p0 i) * b_next i := by
      have hx_eq : x = (∑ i : Fin d, ev_next (p1 i) * b_next i) + rem := by
        simp only [rem]; ring
      rw [hx_eq, hrem_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [p0]; rw [map_add, add_mul]
    let δ : Fin d → (TruncPoly k (n + 1))[X] := fun i ↦ p' i - p0 i
    have hδ_sum : ∑ i : Fin d, ev_next (δ i) * b_next i = 0 := by
      simp only [δ, map_sub, sub_mul, Finset.sum_sub_distrib, ← hp'', ← hp0, sub_self]
    have hδ_proj : ∀ i, (δ i).map (truncProj k n) = 0 := by
      have h0 : (0 : Q_prev) = ∑ i : Fin d, ev_prev ((δ i).map (truncProj k n)) * b_prev i := by
        have h1 := congrArg π hδ_sum
        simpa only [map_sum, map_mul, map_zero, hπ_ev, hb_lift'] using h1.symm
      have hzero : (0 : Q_prev) = ∑ i : Fin d, ev_prev (0 : (TruncPoly k n)[X]) * b_prev i := by
        simp
      obtain ⟨_, _, hu0⟩ := hfree_prev 0
      have heq :=
        (hu0 (fun i ↦ (δ i).map (truncProj k n)) h0).trans (hu0 (fun _ ↦ 0) hzero).symm
      exact fun i ↦ congrFun heq i
    let r_q : Fin d → k[X] := fun i ↦
      ∑ m ∈ Finset.range ((δ i).natDegree + 1),
        Polynomial.monomial m (truncCoeff k (n + 1) (n + 1) le_rfl ((δ i).coeff m))
    have hδ_eq : ∀ i, δ i = liftEpsPoly (r_q i) := fun i ↦ by
      ext m
      have hcm : truncProj k n ((δ i).coeff m) = 0 := by
        rw [← Polynomial.coeff_map, hδ_proj i, Polynomial.coeff_zero]
      rw [eq_truncEps_pow_mul_truncCoeff n hcm]
      dsimp only [liftEpsPoly, r_q]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, polynomial_finset_sum_coeff]
      by_cases hm : m < (δ i).natDegree + 1
      · rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [hjm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · have h0 : (δ i).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hsum0 : ∑ j ∈ Finset.range ((δ i).natDegree + 1),
            (Polynomial.monomial j (truncCoeff k (n + 1) (n + 1) le_rfl ((δ i).coeff j))).coeff m =
            0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hne : j ≠ m := by have := Finset.mem_range.mp hj; omega
            simp [hne]
        rw [h0, truncCoeff_zero, hsum0, map_zero, mul_zero]
    have hr_sum : ι_top (∑ i : Fin d, ev_base (r_q i) * b_base i) = 0 := by
      rw [hι_sum]
      calc ∑ i : Fin d, ι_top (ev_base (r_q i) * b_base i)
          = ∑ i : Fin d, ev_next (liftEpsPoly (r_q i)) * b_next i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hev_liftEps, hι_mul, hb_base' i]
        _ = ∑ i : Fin d, ev_next (δ i) * b_next i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← hδ_eq i]
        _ = 0 := hδ_sum
    have hr_base0 : (0 : Q_base) = ∑ i : Fin d, ev_base (r_q i) * b_base i :=
      (hι_inj (hr_sum.trans hι_zero.symm)).symm
    have hbase0 : (0 : Q_base) = ∑ i : Fin d, ev_base (0 : k[X]) * b_base i := by simp
    obtain ⟨_, _, hub⟩ := hfree_base 0
    have hr0 : r_q = fun _ ↦ 0 := (hub r_q hr_base0).trans (hub (fun _ ↦ 0) hbase0).symm
    funext i
    have hδ0 : δ i = 0 := by
      rw [hδ_eq i, congrFun hr0 i]
      simp [liftEpsPoly]
    exact sub_eq_zero.mp hδ0

/-- Ring isomorphism `BirkhoffAlg hr c hc ≃+* Q` induced by a free `R[X]`-basis `b` of `Q`
with structure constants `c`. -/
noncomputable def birkhoffAlgEquivOfFreeBasis {R Q : Type*} [CommRing R] [CommRing Q]
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c)
    (sc : R →+* Q) (T : Q) (b : Fin (khoslaDegree r s) → Q)
    (hb0 : b ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hfree : ∀ x : Q, ∃! p : Fin (khoslaDegree r s) → R[X],
      x = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (p l) * b l)
    (hmul : ∀ i j : Fin (khoslaDegree r s),
      b i * b j = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (c i j l) * b l) :
    BirkhoffAlg hr c hc ≃+* Q := by
  let evT : R[X] →+* Q := Polynomial.eval₂RingHom sc T
  let φ : BirkhoffAlg hr c hc →+* Q :=
    { toFun := fun x ↦ ∑ l : Fin (khoslaDegree r s), evT (x.coord l) * b l
      map_one' := by
        rw [Finset.sum_eq_single ⟨0, khoslaDegree_pos hr⟩]
        · rw [BirkhoffAlg.one_coord, hb0]
          simp only [↓reduceIte, map_one, mul_one]
        · intro l _ hl
          have hne : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
          rw [BirkhoffAlg.one_coord]
          simp only [hne, ↓reduceIte, map_zero, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      map_mul' := fun x y ↦ by
        symm
        rw [Finset.sum_mul]
        trans ∑ i, ∑ j, (evT (x.coord i) * evT (y.coord j)) * (b i * b j)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · trans ∑ i, ∑ j, ∑ l, evT (x.coord i * y.coord j * c i j l) * b l
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hmul i j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [map_mul]; ring
          · trans ∑ i, ∑ l, ∑ j, evT (x.coord i * y.coord j * c i j l) * b l
            · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [BirkhoffAlg.mul_coord]
              simp only [map_sum, Finset.sum_mul]
      map_zero' := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [BirkhoffAlg.zero_coord, map_zero, zero_mul]
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [BirkhoffAlg.add_coord, map_add, add_mul] }
  refine RingEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨_, _, hu⟩ := hfree (φ y)
    have hcoords : x.coord = y.coord :=
      (hu x.coord hxy.symm).trans (hu y.coord rfl).symm
    exact BirkhoffAlg.ext fun l ↦ congrFun hcoords l
  · obtain ⟨p, hp, _⟩ := hfree q
    exact ⟨⟨p⟩, hp.symm⟩

/-- Formula for `birkhoffAlgEquivOfFreeBasis` applied to an element `x` in terms of its
coordinates. -/
theorem birkhoffAlgEquivOfFreeBasis_apply {R Q : Type*} [CommRing R] [CommRing Q]
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c)
    (sc : R →+* Q) (T : Q) (b : Fin (khoslaDegree r s) → Q)
    (hb0 : b ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hfree : ∀ x : Q, ∃! p : Fin (khoslaDegree r s) → R[X],
      x = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (p l) * b l)
    (hmul : ∀ i j : Fin (khoslaDegree r s),
      b i * b j = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (c i j l) * b l)
    (x : BirkhoffAlg hr c hc) :
    birkhoffAlgEquivOfFreeBasis hr hc sc T b hb0 hfree hmul x =
      ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (x.coord l) * b l :=
  rfl

/-- `birkhoffAlgEquivOfFreeBasis` sends the polynomial indeterminate `birkhoffT` to `T`. -/
@[simp]
theorem birkhoffAlgEquivOfFreeBasis_birkhoffT {R Q : Type*} [CommRing R] [CommRing Q]
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c)
    (sc : R →+* Q) (T : Q) (b : Fin (khoslaDegree r s) → Q)
    (hb0 : b ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hfree : ∀ x : Q, ∃! p : Fin (khoslaDegree r s) → R[X],
      x = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (p l) * b l)
    (hmul : ∀ i j : Fin (khoslaDegree r s),
      b i * b j = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (c i j l) * b l) :
    birkhoffAlgEquivOfFreeBasis hr hc sc T b hb0 hfree hmul (birkhoffT hr hc) = T := by
  rw [birkhoffAlgEquivOfFreeBasis_apply, Finset.sum_eq_single ⟨0, khoslaDegree_pos hr⟩]
  · change Polynomial.eval₂RingHom sc T
      (if (⟨0, khoslaDegree_pos hr⟩ : Fin (khoslaDegree r s)).val = 0 then
        Polynomial.X else 0) *
      b ⟨0, khoslaDegree_pos hr⟩ = T
    rw [hb0]
    simp
  · intro l _ hl
    have hne : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
    change Polynomial.eval₂RingHom sc T (if l.val = 0 then Polynomial.X else 0) * b l = 0
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- `birkhoffAlgEquivOfFreeBasis` sends the `i`-th Birkhoff basis generator `birkhoffGen` to
`b i`. -/
@[simp]
theorem birkhoffAlgEquivOfFreeBasis_birkhoffGen {R Q : Type*} [CommRing R] [CommRing Q]
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c)
    (sc : R →+* Q) (T : Q) (b : Fin (khoslaDegree r s) → Q)
    (hb0 : b ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hfree : ∀ x : Q, ∃! p : Fin (khoslaDegree r s) → R[X],
      x = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (p l) * b l)
    (hmul : ∀ i j : Fin (khoslaDegree r s),
      b i * b j = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (c i j l) * b l)
    (i : Fin (khoslaDegree r s)) :
    birkhoffAlgEquivOfFreeBasis hr hc sc T b hb0 hfree hmul (birkhoffGen hr hc i) = b i := by
  rw [birkhoffAlgEquivOfFreeBasis_apply, Finset.sum_eq_single i]
  · rw [birkhoffGen_coord]
    split_ifs with h
    · simp
    · exact absurd rfl h
  · intro l _ hli
    rw [birkhoffGen_coord]
    split_ifs with h
    · exact absurd h hli
    · simp
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- `birkhoffAlgEquivOfFreeBasis` intertwines `algebraMap R (BirkhoffAlg hr c hc)` with `sc`. -/
@[simp]
theorem birkhoffAlgEquivOfFreeBasis_algebraMap {R Q : Type*} [CommRing R] [CommRing Q]
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c)
    (sc : R →+* Q) (T : Q) (b : Fin (khoslaDegree r s) → Q)
    (hb0 : b ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hfree : ∀ x : Q, ∃! p : Fin (khoslaDegree r s) → R[X],
      x = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (p l) * b l)
    (hmul : ∀ i j : Fin (khoslaDegree r s),
      b i * b j = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (c i j l) * b l)
    (a : R) :
    birkhoffAlgEquivOfFreeBasis hr hc sc T b hb0 hfree hmul
      (algebraMap R (BirkhoffAlg hr c hc) a) = sc a := by
  rw [birkhoffAlgEquivOfFreeBasis_apply, Finset.sum_eq_single ⟨0, khoslaDegree_pos hr⟩]
  · rw [BirkhoffAlg.algebraMap_base_coord, hb0]
    simp
  · intro l _ hl
    have hne : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
    rw [BirkhoffAlg.algebraMap_base_coord]
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

end BirkhoffTowerLift

end AlgebraicGeometry
