module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Kempf–Laksov Determinantal Formula and Brill–Noether Nonvanishing

This module establishes the degree-filtration properties of `deltaPushIter`, proves the
Kempf–Laksov determinantal formula for the iterated homogeneous flag-bundle pushforward via a
bordered polynomial matrix identity, and evaluates the lowest-degree component of
`brillPushDeltaPoly (g + n) f p` at the Brill–Noether Chern roots to prove nonvanishing of its
top intersection number when $n = pq \le g$.

## Main declarations

* `HasMinDegree`, `homogeneousComponent_mul_of_hasMinDegree`,
  `homogeneousComponent_prod_of_hasMinDegree`, `isHomogeneous_symKernPoly`: minimum total degree
  filtration on `MvPolynomial`, multiplicativity of lowest-degree homogeneous components, and
  homogeneity of `symKernPoly`.
* `homPushStep`, `homPushIter`, `hasMinDegree_deltaPushStep`, `homogeneousComponent_deltaPushStep`,
  `hasMinDegree_deltaPushIter`, `homogeneousComponent_deltaPushIter`: the lowest-degree homogeneous
  flag-bundle pushforward operators and their agreement (up to sign) with the lowest-degree
  component of `deltaPushIter`.
* `det_border_eq_sum_powerset`, `hSeries`, `hInt`, `symKernPoly_expand_varT`,
  `homPushIter_prod_varT`: the bordered polynomial matrix identity and the Kempf–Laksov
  determinantal formula for `homPushIter` on monomials in the tautological variables.
* `killF`, `hasMinDegree_brillPushDeltaPoly`, `killF_homogeneousComponent_brillPushDeltaPoly`,
  `brillVal`, `aeval_homogeneousComponent_brillPushDeltaPoly`,
  `topCoeff_aeval_homogeneousComponent_brillPushDeltaPoly_ne_zero`: specialization of the target
  variables to zero, evaluation at the Brill–Noether Chern roots in `EvenCohom g n`, and the
  algebraic nonvanishing theorem for the top intersection number.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly

open scoped BigOperators
open CurvePowerCohom

/-! ### Minimum total degree and lowest-degree homogeneous pushforward -/

/-- `HasMinDegree D P` means every monomial in the support of `P` has total degree at least `D`. -/
def HasMinDegree {σ R : Type*} [CommSemiring R] (D : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ d ∈ P.support, D ≤ d.degree

/-- Unfolding lemma for `HasMinDegree`. -/
lemma hasMinDegree_def {σ R : Type*} [CommSemiring R] (D : ℕ) (P : MvPolynomial σ R) :
    HasMinDegree D P = ∀ d ∈ P.support, D ≤ d.degree := rfl

/-- Characterization of `HasMinDegree`. -/
lemma hasMinDegree_iff {σ R : Type*} [CommSemiring R] (D : ℕ) (P : MvPolynomial σ R) :
    HasMinDegree D P ↔ ∀ d ∈ P.support, D ≤ d.degree := Iff.rfl

/-- The zero polynomial satisfies `HasMinDegree D` for every `D`. -/
lemma hasMinDegree_zero {σ R : Type*} [CommSemiring R] (D : ℕ) :
    HasMinDegree D (0 : MvPolynomial σ R) := by
  intro d hd
  simp at hd

/-- Positive witness: `X 0` has minimum degree `1` in `MvPolynomial (Fin 1) ℤ`. -/
lemma hasMinDegree_X_one : HasMinDegree 1 (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) :=
  fun d hd ↦ by
    have heq : d = Finsupp.single 0 1 := by
      simpa [MvPolynomial.X, MvPolynomial.support_monomial] using hd
    subst heq; simp

/-- Negative witness: `1` does not have minimum degree `1` in `MvPolynomial (Fin 1) ℤ`. -/
lemma not_hasMinDegree_one_one : ¬ HasMinDegree 1 (1 : MvPolynomial (Fin 1) ℤ) := by
  intro h
  have h0 : (0 : Fin 1 →₀ ℕ) ∈ (1 : MvPolynomial (Fin 1) ℤ).support := by simp
  have hle := h 0 h0
  simp at hle

/-- Any homogeneous polynomial of degree `D` satisfies `HasMinDegree D`. -/
lemma hasMinDegree_of_isHomogeneous {σ R : Type*} [CommSemiring R] {D : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous D) : HasMinDegree D P := by
  intro d hd
  have heq : d.degree = D := by
    simpa [Finsupp.degree_apply, Finsupp.sum, Finsupp.weight_apply] using
      hP (MvPolynomial.mem_support_iff.mp hd)
  exact le_of_eq heq.symm

private lemma isHomogeneous_X_pow {σ R : Type*} [CommSemiring R] (v : σ) (k : ℕ) :
    (MvPolynomial.X v ^ k : MvPolynomial σ R).IsHomogeneous k := by
  simpa using (MvPolynomial.isHomogeneous_X R v).pow k

/-- Monotonicity of `HasMinDegree` in the degree lower bound. -/
lemma hasMinDegree_mono {σ R : Type*} [CommSemiring R] {D₁ D₂ : ℕ} {P : MvPolynomial σ R}
    (h12 : D₁ ≤ D₂) (hP : HasMinDegree D₂ P) : HasMinDegree D₁ P :=
  fun d hd ↦ le_trans h12 (hP d hd)

/-- The sum of two polynomials with minimum degree `D` has minimum degree `D`. -/
lemma hasMinDegree_add {σ R : Type*} [CommSemiring R] {D : ℕ} {P Q : MvPolynomial σ R}
    (hP : HasMinDegree D P) (hQ : HasMinDegree D Q) : HasMinDegree D (P + Q) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
  · exact hP d h1
  · exact hQ d h2

/-- Negating a polynomial preserves `HasMinDegree D`. -/
lemma hasMinDegree_neg {σ R : Type*} [CommRing R] {D : ℕ} {P : MvPolynomial σ R}
    (hP : HasMinDegree D P) : HasMinDegree D (-P) := by
  intro d hd
  exact hP d (by simpa [MvPolynomial.mem_support_iff] using hd)

/-- The difference of two polynomials with minimum degree `D` has minimum degree `D`. -/
lemma hasMinDegree_sub {σ R : Type*} [CommRing R] {D : ℕ} {P Q : MvPolynomial σ R}
    (hP : HasMinDegree D P) (hQ : HasMinDegree D Q) : HasMinDegree D (P - Q) := by
  rw [sub_eq_add_neg]
  exact hasMinDegree_add hP (hasMinDegree_neg hQ)

/-- A finite sum of polynomials with minimum degree `D` has minimum degree `D`. -/
lemma hasMinDegree_sum {ι σ R : Type*} [CommSemiring R] {D : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, HasMinDegree D (f i)) :
    HasMinDegree D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMinDegree_zero D
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hasMinDegree_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Scalar multiplication preserves `HasMinDegree D`. -/
lemma hasMinDegree_smul {σ R : Type*} [CommRing R] {D : ℕ} (c : R) {P : MvPolynomial σ R}
    (hP : HasMinDegree D P) : HasMinDegree D (c • P) := by
  intro d hd
  have hne : P.coeff d ≠ 0 := by
    intro h0
    have hsm : (c • P).coeff d = 0 := by
      rw [MvPolynomial.coeff_smul, h0, smul_zero]
    exact MvPolynomial.mem_support_iff.mp hd hsm
  exact hP d (MvPolynomial.mem_support_iff.mpr hne)

/-- Multiplication adds `HasMinDegree` lower bounds: `D₁` and `D₂` give `D₁ + D₂`. -/
lemma hasMinDegree_mul {σ R : Type*} [CommSemiring R] {D₁ D₂ : ℕ} {P Q : MvPolynomial σ R}
    (hP : HasMinDegree D₁ P) (hQ : HasMinDegree D₂ Q) : HasMinDegree (D₁ + D₂) (P * Q) := by
  classical
  intro d hd
  have hne : (P * Q).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 : x.1 ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxne)
  have h2 : x.2 ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxne)
  have hadd : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  rw [← hadd, map_add]
  exact Nat.add_le_add (hP x.1 h1) (hQ x.2 h2)

/-- For polynomials of minimum degrees `D₁` and `D₂`, the degree-`(D₁ + D₂)` homogeneous component
of their product is the product of their lowest-degree homogeneous components. -/
lemma homogeneousComponent_mul_of_hasMinDegree {σ R : Type*} [CommSemiring R] {D₁ D₂ : ℕ}
    {P Q : MvPolynomial σ R} (hP : HasMinDegree D₁ P) (hQ : HasMinDegree D₂ Q) :
    MvPolynomial.homogeneousComponent (D₁ + D₂) (P * Q) =
      MvPolynomial.homogeneousComponent D₁ P * MvPolynomial.homogeneousComponent D₂ Q := by
  classical
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  by_cases hdeg : d.degree = D₁ + D₂
  · rw [ite_eq_left hdeg]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    have hadd : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
    have hsum : x.1.degree + x.2.degree = D₁ + D₂ := by
      rw [← map_add Finsupp.degree, hadd, hdeg]
    by_cases h1 : P.coeff x.1 = 0
    · simp [h1]
    · by_cases h2 : Q.coeff x.2 = 0
      · simp [h2]
      · have hd1 : D₁ ≤ x.1.degree := hP x.1 (MvPolynomial.mem_support_iff.mpr h1)
        have hd2 : D₂ ≤ x.2.degree := hQ x.2 (MvPolynomial.mem_support_iff.mpr h2)
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right hdeg]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply hdeg
      rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2]
    · simp
    · simp
    · simp

/-- A finite product of polynomials with minimum degrees `D i` has minimum degree `∑ i, D i`. -/
lemma hasMinDegree_prod {ι σ R : Type*} [CommSemiring R] (s : Finset ι) (D : ι → ℕ)
    (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, HasMinDegree (D i) (f i)) :
    HasMinDegree (∑ i ∈ s, D i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact hasMinDegree_of_isHomogeneous (MvPolynomial.isHomogeneous_one σ R)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact hasMinDegree_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The lowest-degree homogeneous component of a finite product of polynomials with minimum
degrees `D i` equals the product of their degree-`D i` homogeneous components. -/
lemma homogeneousComponent_prod_of_hasMinDegree {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (D : ι → ℕ) (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, HasMinDegree (D i) (f i)) :
    MvPolynomial.homogeneousComponent (∑ i ∈ s, D i) (∏ i ∈ s, f i) =
      ∏ i ∈ s, MvPolynomial.homogeneousComponent (D i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty,
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one σ R)]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      homogeneousComponent_mul_of_hasMinDegree
        (hf i (Finset.mem_insert_self i s))
        (hasMinDegree_prod s D f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma isHomogeneous_coeff_mul {σ R : Type*} [CommRing R]
    {F G : PowerSeries (MvPolynomial σ R)}
    (hF : ∀ k, (PowerSeries.coeff k F).IsHomogeneous k)
    (hG : ∀ k, (PowerSeries.coeff k G).IsHomogeneous k) :
    ∀ k, (PowerSeries.coeff k (F * G)).IsHomogeneous k := by
  intro k
  rw [PowerSeries.coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx ↦ ?_
  have hmul := (hF x.1).mul (hG x.2)
  rwa [Finset.mem_antidiagonal.mp hx] at hmul

private lemma isHomogeneous_coeff_prod {ι σ R : Type*} [CommRing R] (s : Finset ι)
    (F : ι → PowerSeries (MvPolynomial σ R))
    (hF : ∀ i ∈ s, ∀ k, (PowerSeries.coeff k (F i)).IsHomogeneous k) :
    ∀ k, (PowerSeries.coeff k (∏ i ∈ s, F i)).IsHomogeneous k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk; exact MvPolynomial.isHomogeneous_one σ R
    · exact MvPolynomial.isHomogeneous_zero σ R k
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isHomogeneous_coeff_mul (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- `symKernPoly e f m k` is homogeneous of total degree `k`. -/
lemma isHomogeneous_symKernPoly (e f m k : ℕ) : (symKernPoly e f m k).IsHomogeneous k := by
  rw [symKernPoly_def, symKernSeries_def]
  refine isHomogeneous_coeff_mul ?_ ?_ k
  · refine isHomogeneous_coeff_prod Finset.univ _ fun i _ r ↦ ?_
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    cases r with
    | zero =>
      rw [ite_eq_left rfl, PowerSeries.coeff_zero_X, mul_zero, sub_zero]
      exact MvPolynomial.isHomogeneous_one _ _
    | succ r =>
      cases r with
      | zero =>
        rw [ite_eq_right (Nat.succ_ne_zero 0), PowerSeries.coeff_X, ite_eq_left rfl, mul_one,
          zero_sub, varT_def]
        exact (MvPolynomial.isHomogeneous_X ℤ (.tVar i : FlagVar e f m)).neg
      | succ r =>
        rw [ite_eq_right (Nat.succ_ne_zero _), PowerSeries.coeff_X,
          ite_eq_right (by omega), mul_zero, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _
  · refine isHomogeneous_coeff_prod Finset.univ _ fun j _ r ↦ ?_
    rw [coeff_geomSeries, varE_def]
    exact isHomogeneous_X_pow (.eVar j : FlagVar e f m) r

/-- Lowest-degree homogeneous pushforward step $\mathrm{homPushStep}\, e\, f\, m$: sends
$M \cdot \xi_m^k \mapsto M \cdot \mathrm{symKernPoly}\, e\, f\, m\, (k - (e - 1 - m))$ for
$k \ge e - 1 - m$ and $0$ otherwise. -/
noncomputable def homPushStep (e f m : ℕ) :
    MvPolynomial (FlagVar e f (m + 1)) ℤ →ₗ[ℤ] MvPolynomial (FlagVar e f m) ℤ :=
  ((polyEvalSeq (fun k ↦
      if e - 1 - m ≤ k then symKernPoly e f m (k - (e - 1 - m)) else 0)).restrictScalars ℤ).comp
    (flagSplitEquiv e f m).toLinearMap

/-- Iterated homogeneous pushforward from step $m$ down to step $0$. -/
noncomputable def homPushIter (e f : ℕ) :
    ∀ m : ℕ, MvPolynomial (FlagVar e f m) ℤ →ₗ[ℤ] MvPolynomial (FlagVar e f 0) ℤ
  | 0 => LinearMap.id
  | m + 1 => (homPushIter e f m).comp (homPushStep e f m)

/-- Definitional formula for `homPushStep e f m` via `polyEvalSeq` and `flagSplitEquiv`. -/
lemma homPushStep_def (e f m : ℕ) (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    homPushStep e f m P =
      polyEvalSeq (fun k ↦ if e - 1 - m ≤ k then symKernPoly e f m (k - (e - 1 - m)) else 0)
        (flagSplitEquiv e f m P) := rfl

/-- The $0$-step homogeneous pushforward `homPushIter e f 0` is the identity. -/
@[simp] lemma homPushIter_zero (e f : ℕ) (P : MvPolynomial (FlagVar e f 0) ℤ) :
    homPushIter e f 0 P = P := rfl

/-- Recursive unfolding of `homPushIter e f (m + 1)` into `homPushStep` followed by
`homPushIter e f m`. -/
@[simp] lemma homPushIter_succ (e f m : ℕ) (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    homPushIter e f (m + 1) P = homPushIter e f m (homPushStep e f m P) := rfl

/-- For $m < e$, `deltaPushStep e f m` lowers minimum total degree by at most $e - 1 - m$. -/
lemma hasMinDegree_deltaPushStep {e f m D : ℕ} (hm : m < e)
    {P : MvPolynomial (FlagVar e f (m + 1)) ℤ} (hP : HasMinDegree D P) :
    HasMinDegree (D - (e - 1 - m)) (deltaPushStep e f m P) := by
  rw [P.as_sum, map_sum]
  refine hasMinDegree_sum P.support _ fun d hd ↦ ?_
  have hdD : D ≤ d.degree := hP d hd
  rw [deltaPushStep_eq_polyEvalSeq hm, flagSplitEquiv_monomial, polyEvalSeq_monomial,
    coeff_one_sub_X_pow_mul, Finset.mul_sum]
  refine hasMinDegree_sum (Finset.range (e - 1 - m + 1)) _ fun r hr ↦ ?_
  have hrd : r ≤ e - 1 - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  split_ifs with hrk
  · have hsmul :
        MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
            ((-1 : MvPolynomial (FlagVar e f m) ℤ) ^ r *
              (Nat.choose (e - 1 - m) r : MvPolynomial (FlagVar e f m) ℤ) *
              PowerSeries.coeff (d (.tVar (Fin.last m)) - r) (symKernSeries e f m)) =
          ((-1 : ℤ) ^ r * (Nat.choose (e - 1 - m) r : ℤ)) •
            (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
              symKernPoly e f m (d (.tVar (Fin.last m)) - r)) := by
      rw [symKernPoly_def, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
      ring
    rw [hsmul]
    refine hasMinDegree_smul _ ?_
    have hdeg1 : (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some
        (P.coeff d)).IsHomogeneous
        (d.mapDomain (flagVarSplitEquiv e f m)).some.degree :=
      MvPolynomial.isHomogeneous_monomial _ rfl
    have hdeg2 : (symKernPoly e f m (d (.tVar (Fin.last m)) - r)).IsHomogeneous
        (d (.tVar (Fin.last m)) - r) :=
      isHomogeneous_symKernPoly e f m _
    have htot : (d.mapDomain (flagVarSplitEquiv e f m)).some.degree +
        (d (.tVar (Fin.last m)) - r) = d.degree - r := by
      have hsum := degree_mapDomain_some_add e f m d
      omega
    have hhom := hdeg1.mul hdeg2
    rw [htot] at hhom
    exact hasMinDegree_mono (by omega) (hasMinDegree_of_isHomogeneous hhom)
  · rw [mul_zero]
    exact hasMinDegree_zero _

/-- For $m < e$ and $e - 1 - m \le D$, the degree-$(D - (e - 1 - m))$ component of
`deltaPushStep e f m P` equals $(-1)^{e - 1 - m}$ times `homPushStep e f m` applied to the
degree-$D$ component of $P$. -/
lemma homogeneousComponent_deltaPushStep {e f m D : ℕ} (hm : m < e) (hD : e - 1 - m ≤ D)
    {P : MvPolynomial (FlagVar e f (m + 1)) ℤ} (hP : HasMinDegree D P) :
    MvPolynomial.homogeneousComponent (D - (e - 1 - m)) (deltaPushStep e f m P) =
      (-1 : ℤ) ^ (e - 1 - m) • homPushStep e f m (MvPolynomial.homogeneousComponent D P) := by
  let dm := e - 1 - m
  have hterm : ∀ d ∈ P.support,
      MvPolynomial.homogeneousComponent (D - dm)
          (deltaPushStep e f m (MvPolynomial.monomial d (P.coeff d))) =
        (-1 : ℤ) ^ dm • homPushStep e f m
          (MvPolynomial.homogeneousComponent D (MvPolynomial.monomial d (P.coeff d))) := by
    intro d hd
    have hdD : D ≤ d.degree := hP d hd
    rw [deltaPushStep_eq_polyEvalSeq hm, flagSplitEquiv_monomial, polyEvalSeq_monomial,
      coeff_one_sub_X_pow_mul, Finset.mul_sum, map_sum]
    have hsum_single :
        (∑ r ∈ Finset.range (dm + 1),
          MvPolynomial.homogeneousComponent (D - dm)
            (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
              if r ≤ d (.tVar (Fin.last m)) then
                ((-1 : MvPolynomial (FlagVar e f m) ℤ) ^ r * (Nat.choose dm r : _)) *
                  PowerSeries.coeff (d (.tVar (Fin.last m)) - r) (symKernSeries e f m)
              else 0)) =
        MvPolynomial.homogeneousComponent (D - dm)
          (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
            if dm ≤ d (.tVar (Fin.last m)) then
              ((-1 : MvPolynomial (FlagVar e f m) ℤ) ^ dm * (Nat.choose dm dm : _)) *
                PowerSeries.coeff (d (.tVar (Fin.last m)) - dm) (symKernSeries e f m)
            else 0) := by
      refine Finset.sum_eq_single dm ?_ (fun hnot ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_self dm)) hnot)
      intro r hr hrne
      have hrd : r < dm := by
        have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        omega
      split_ifs with hrk
      · have hmul :
            MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
              (((-1 : MvPolynomial (FlagVar e f m) ℤ) ^ r * (Nat.choose dm r : _)) *
                PowerSeries.coeff (d (.tVar (Fin.last m)) - r) (symKernSeries e f m)) =
            ((-1 : ℤ) ^ r * (Nat.choose dm r : ℤ)) •
              (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
                symKernPoly e f m (d (.tVar (Fin.last m)) - r)) := by
          rw [symKernPoly_def, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
            Int.cast_one, Int.cast_natCast]
          ring
        rw [hmul, LinearMap.map_smul]
        have hdeg1 : (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some
            (P.coeff d)).IsHomogeneous
            (d.mapDomain (flagVarSplitEquiv e f m)).some.degree :=
          MvPolynomial.isHomogeneous_monomial _ rfl
        have hdeg2 : (symKernPoly e f m (d (.tVar (Fin.last m)) - r)).IsHomogeneous
            (d (.tVar (Fin.last m)) - r) :=
          isHomogeneous_symKernPoly e f m _
        have htot : (d.mapDomain (flagVarSplitEquiv e f m)).some.degree +
            (d (.tVar (Fin.last m)) - r) = d.degree - r := by
          have hsum := degree_mapDomain_some_add e f m d
          omega
        have hhom := hdeg1.mul hdeg2
        rw [htot] at hhom
        rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_right (by omega), smul_zero]
      · simp
    rw [hsum_single, Nat.choose_self, Nat.cast_one, mul_one]
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial _ rfl)]
    by_cases hdeq : D = d.degree
    · rw [ite_eq_left hdeq, homPushStep_def, flagSplitEquiv_monomial, polyEvalSeq_monomial]
      split_ifs with hk
      · have hmul :
            MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
              ((-1 : MvPolynomial (FlagVar e f m) ℤ) ^ dm *
                PowerSeries.coeff (d (.tVar (Fin.last m)) - dm) (symKernSeries e f m)) =
            (-1 : ℤ) ^ dm •
              (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
                symKernPoly e f m (d (.tVar (Fin.last m)) - dm)) := by
          rw [symKernPoly_def, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
          ring
        rw [hmul, LinearMap.map_smul]
        have hdeg1 : (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some
            (P.coeff d)).IsHomogeneous
            (d.mapDomain (flagVarSplitEquiv e f m)).some.degree :=
          MvPolynomial.isHomogeneous_monomial _ rfl
        have hdeg2 : (symKernPoly e f m (d (.tVar (Fin.last m)) - dm)).IsHomogeneous
            (d (.tVar (Fin.last m)) - dm) :=
          isHomogeneous_symKernPoly e f m _
        have htot : (d.mapDomain (flagVarSplitEquiv e f m)).some.degree +
            (d (.tVar (Fin.last m)) - dm) = D - dm := by
          have hsum := degree_mapDomain_some_add e f m d
          omega
        have hhom := hdeg1.mul hdeg2
        rw [htot] at hhom
        rw [MvPolynomial.homogeneousComponent_eq_self hhom]
      · simp
    · rw [ite_eq_right hdeq, map_zero, smul_zero]
      split_ifs with hk
      · have hmul :
            MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
              ((-1 : MvPolynomial (FlagVar e f m) ℤ) ^ dm *
                PowerSeries.coeff (d (.tVar (Fin.last m)) - dm) (symKernSeries e f m)) =
            (-1 : ℤ) ^ dm •
              (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some (P.coeff d) *
                symKernPoly e f m (d (.tVar (Fin.last m)) - dm)) := by
          rw [symKernPoly_def, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
          ring
        rw [hmul, LinearMap.map_smul]
        have hdeg1 : (MvPolynomial.monomial (d.mapDomain (flagVarSplitEquiv e f m)).some
            (P.coeff d)).IsHomogeneous
            (d.mapDomain (flagVarSplitEquiv e f m)).some.degree :=
          MvPolynomial.isHomogeneous_monomial _ rfl
        have hdeg2 : (symKernPoly e f m (d (.tVar (Fin.last m)) - dm)).IsHomogeneous
            (d (.tVar (Fin.last m)) - dm) :=
          isHomogeneous_symKernPoly e f m _
        have htot : (d.mapDomain (flagVarSplitEquiv e f m)).some.degree +
            (d (.tVar (Fin.last m)) - dm) = d.degree - dm := by
          have hsum := degree_mapDomain_some_add e f m d
          omega
        have hhom := hdeg1.mul hdeg2
        rw [htot] at hhom
        rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_right (by omega), smul_zero]
      · simp
  conv_lhs => rw [P.as_sum, map_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl hterm

/-- For $m \le e$, `deltaPushIter e f m` lowers minimum total degree by at most
$\sum_{i < m} (e - 1 - i)$. -/
lemma hasMinDegree_deltaPushIter (e f : ℕ) : ∀ (m D : ℕ), m ≤ e →
    ∀ {P : MvPolynomial (FlagVar e f m) ℤ}, HasMinDegree D P →
      HasMinDegree (D - ∑ i : Fin m, (e - 1 - (i : ℕ))) (deltaPushIter e f m P)
  | 0, D, _, P, hP => by simpa [deltaPushIter_zero] using hP
  | m + 1, D, hm, P, hP => by
    have hstep := hasMinDegree_deltaPushStep (f := f) (by omega) hP
    have ih := hasMinDegree_deltaPushIter e f m (D - (e - 1 - m)) (by omega) hstep
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [add_comm (∑ i : Fin m, (e - 1 - (i : ℕ))), ← Nat.sub_sub, deltaPushIter_succ]
    exact ih

/-- For $m \le e$ and $\sum_{i < m} (e - 1 - i) \le D$, the lowest-degree component of
`deltaPushIter e f m P` equals $(-1)^{\sum_{i < m} (e - 1 - i)}$ times `homPushIter e f m`
applied to the degree-$D$ component of $P$. -/
lemma homogeneousComponent_deltaPushIter (e f : ℕ) : ∀ (m D : ℕ), m ≤ e →
    (∑ i : Fin m, (e - 1 - (i : ℕ))) ≤ D →
    ∀ {P : MvPolynomial (FlagVar e f m) ℤ}, HasMinDegree D P →
      MvPolynomial.homogeneousComponent (D - ∑ i : Fin m, (e - 1 - (i : ℕ)))
          (deltaPushIter e f m P) =
        (-1 : ℤ) ^ (∑ i : Fin m, (e - 1 - (i : ℕ))) •
          homPushIter e f m (MvPolynomial.homogeneousComponent D P)
  | 0, D, _, _, P, _ => by simp [deltaPushIter_zero, homPushIter_zero]
  | m + 1, D, hm, hD, P, hP => by
    rw [Fin.sum_univ_castSucc] at hD ⊢
    simp only [Fin.val_castSucc, Fin.val_last] at hD ⊢
    have hdm : e - 1 - m ≤ D := by omega
    have hD' : (∑ i : Fin m, (e - 1 - (i : ℕ))) ≤ D - (e - 1 - m) := by omega
    have hstep_min := hasMinDegree_deltaPushStep (f := f) (by omega) hP
    have hstep_hom := homogeneousComponent_deltaPushStep (f := f) (by omega) hdm hP
    have ih := homogeneousComponent_deltaPushIter e f m (D - (e - 1 - m)) (by omega) hD' hstep_min
    have hsub : D - ((∑ i : Fin m, (e - 1 - (i : ℕ))) + (e - 1 - m)) =
        (D - (e - 1 - m)) - ∑ i : Fin m, (e - 1 - (i : ℕ)) := by omega
    rw [hsub, deltaPushIter_succ, ih, hstep_hom, LinearMap.map_smul, smul_smul, ← pow_add,
      homPushIter_succ]

/-! ### Bordered matrix identity and the Kempf–Laksov determinantal formula -/

private lemma det_unitLowerTriangular {R : Type*} [CommRing R] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) R) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i < j → U i j = 0) : U.det = 1 := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single 1]
  · simp [hdiag]
  · intro σ _ hσ
    have hex : ∃ i : Fin n, σ i < i := by
      by_contra hall
      push Not at hall
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), (i : ℕ) ≤ ((σ i : Fin n) : ℕ) :=
        fun i _ ↦ hall i
      have hsum : (∑ i : Fin n, (i : ℕ)) = ∑ i : Fin n, ((σ i : Fin n) : ℕ) :=
        (Equiv.sum_comp σ (fun i : Fin n ↦ (i : ℕ))).symm
      have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
      apply hσ
      ext i
      exact (heq i (Finset.mem_univ i)).symm
    rcases hex with ⟨i₀, hi₀⟩
    have hprod : (∏ i : Fin n, U (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (hlow (σ i₀) i₀ hi₀)
    rw [hprod, mul_zero]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

private lemma mul_unitLowerBidiag_castSucc {R : Type*} [CommRing R] {m : ℕ}
    (N : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial R)) (i : Fin (m + 1)) (j' : Fin m) :
    (N * Matrix.of fun a b : Fin (m + 1) ↦
      if a.val = b.val then (1 : Polynomial R)
      else if a.val = b.val + 1 then -Polynomial.X else 0) i j'.castSucc =
      N i j'.castSucc + N i j'.succ * (-Polynomial.X) := by
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial R) :=
    Matrix.of fun a b ↦
      if a.val = b.val then 1 else if a.val = b.val + 1 then -Polynomial.X else 0
  change (N * U) i j'.castSucc = _
  rw [Matrix.mul_apply]
  have hne : j'.castSucc ≠ j'.succ := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv
  rw [← Finset.sum_subset (Finset.subset_univ {j'.castSucc, j'.succ})]
  · rw [Finset.sum_pair hne]
    simp only [U, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ, ↓reduceIte, mul_one]
    rw [ite_eq_right (by omega)]
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    have h1 : a.val ≠ j'.val := fun h ↦ ha.1 (Fin.ext h)
    have h2 : a.val ≠ j'.val + 1 := fun h ↦ ha.2 (Fin.ext h)
    simp [U, h1, h2]

private lemma det_submatrix_add_negX_mul {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → ℕ → R) :
    Matrix.det (Matrix.of fun i' j' : Fin m ↦
        (-Polynomial.X) * Polynomial.C (v i' (j'.val + 1)) + Polynomial.C (v i' j'.val)) =
      ∑ S : Finset (Fin m),
        Polynomial.C ((-1 : R) ^ S.card *
          Matrix.det (Matrix.of fun i j : Fin m ↦ if i ∈ S then v i (j.val + 1) else v i j.val)) *
        Polynomial.X ^ S.card := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  have hexp : ∀ σ : Equiv.Perm (Fin m),
      (∏ i' : Fin m,
        ((-Polynomial.X) * Polynomial.C (v i' ((σ i').val + 1)) +
          Polynomial.C (v i' (σ i').val))) =
      ∑ S : Finset (Fin m),
        ((-Polynomial.X) ^ S.card *
          Polynomial.C (∏ i' : Fin m,
            if i' ∈ S then v i' ((σ i').val + 1) else v i' (σ i').val)) := by
    intro σ
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hprod1 :
        (∏ i' ∈ S, (-Polynomial.X) * Polynomial.C (v i' ((σ i').val + 1))) =
          (-Polynomial.X) ^ S.card * Polynomial.C (∏ i' ∈ S, v i' ((σ i').val + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
    rw [hprod1, ← map_prod, mul_assoc, ← map_mul]
    congr 2
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 1
    exact Finset.prod_congr (by ext i'; simp) (fun _ _ ↦ rfl)
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply', map_mul, map_pow, map_neg, map_one, map_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [map_mul, map_intCast, neg_eq_neg_one_mul (Polynomial.X : Polynomial R), mul_pow]
  ring

/-- Elementary polynomial-matrix identity underlying the inductive step of the Kempf–Laksov
determinantal formula. -/
lemma det_border_eq_sum_powerset {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → ℕ → R) (w : ℕ → R) :
    (∑ S : Finset (Fin m), (-1 : R) ^ S.card * w S.card *
      Matrix.det (Matrix.of fun i j : Fin m ↦ if i ∈ S then v i (j.val + 1) else v i j.val)) =
    Matrix.det (Matrix.of fun i j : Fin (m + 1) ↦
      Fin.lastCases (w (m - j.val)) (fun i' ↦ v i' j.val) i) := by
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial R) :=
    Matrix.of fun i j ↦
      Fin.lastCases (Polynomial.X ^ (m - j.val)) (fun i' ↦ Polynomial.C (v i' j.val)) i
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial R) :=
    Matrix.of fun a b ↦
      if a.val = b.val then 1 else if a.val = b.val + 1 then -Polynomial.X else 0
  have hUdet : U.det = 1 :=
    det_unitLowerTriangular U (fun i ↦ by simp [U]) (fun i j hij ↦ by
      have hlt : i.val < j.val := hij
      simp [U, Nat.ne_of_lt hlt, show i.val ≠ j.val + 1 by omega])
  have hNU_last : ∀ j : Fin (m + 1),
      (N * U) (Fin.last m) j = if j = Fin.last m then 1 else 0 := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · rw [ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
      · simp [N, U]
      · intro a _ ha
        have hne : a.val ≠ m := fun h ↦ ha (Fin.ext h)
        simp [U, hne, Nat.ne_of_lt a.isLt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j'
      rw [ite_eq_right (Fin.castSucc_ne_last j'), mul_unitLowerBidiag_castSucc N (Fin.last m) j']
      simp only [N, Matrix.of_apply, Fin.lastCases_last, Fin.val_castSucc, Fin.val_succ]
      rw [mul_neg, ← pow_succ, show m - (j'.val + 1) + 1 = m - j'.val by omega, add_neg_cancel]
  have hNU_det : (N * U).det =
      ∑ S : Finset (Fin m),
        Polynomial.C ((-1 : R) ^ S.card *
          Matrix.det (Matrix.of fun i j : Fin m ↦ if i ∈ S then v i (j.val + 1) else v i j.val)) *
        Polynomial.X ^ S.card := by
    rw [Matrix.det_succ_row (N * U) (Fin.last m), Finset.sum_eq_single (Fin.last m)]
    · rw [hNU_last (Fin.last m), ite_eq_left rfl, Fin.val_last, ← two_mul, pow_mul, neg_one_sq,
        one_pow, mul_one, one_mul]
      have hsub_eq :
          (N * U).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
          Matrix.of fun i' j' : Fin m ↦
            (-Polynomial.X) * Polynomial.C (v i' (j'.val + 1)) + Polynomial.C (v i' j'.val) := by
        refine Matrix.ext fun i' j' ↦ ?_
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.of_apply]
        rw [mul_unitLowerBidiag_castSucc N i'.castSucc j']
        simp only [N, Matrix.of_apply, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_succ]
        ring
      rw [hsub_eq, det_submatrix_add_negX_mul]
    · intro j _ hj; rw [hNU_last j, ite_eq_right hj, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ Fin.lastCases (w (m - j.val)) (fun i' ↦ v i' j.val) i
  have hEval_N : polyEvalSeq w N.det = B.det := by
    rw [Matrix.det_succ_row N (Fin.last m), Matrix.det_succ_row B (Fin.last m), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsubC :
        N.submatrix (Fin.last m).succAbove j.succAbove =
          (Polynomial.C : R →+* Polynomial R).mapMatrix
            (B.submatrix (Fin.last m).succAbove j.succAbove) := by
      ext i' j'; simp [N, B, Matrix.submatrix_apply, Fin.succAbove_last]
    rw [hsubC, ← RingHom.map_det (Polynomial.C : R →+* Polynomial R)]
    have hNj : N (Fin.last m) j = Polynomial.X ^ (m - j.val) := by simp [N]
    have hBj : B (Fin.last m) j = w (m - j.val) := by simp [B]
    rw [hNj, hBj, Fin.val_last,
      show (-1 : Polynomial R) ^ (m + j.val) * Polynomial.X ^ (m - j.val) *
          Polynomial.C (B.submatrix (Fin.last m).succAbove j.succAbove).det =
        Polynomial.C ((-1 : R) ^ (m + j.val) *
            (B.submatrix (Fin.last m).succAbove j.succAbove).det) *
          Polynomial.X ^ (m - j.val) by rw [map_mul, map_pow, map_neg, map_one]; ring,
      polyEvalSeq_C_mul_X_pow]
    ring
  have hEval_NU : polyEvalSeq w (N * U).det =
      ∑ S : Finset (Fin m), (-1 : R) ^ S.card * w S.card *
        Matrix.det (Matrix.of fun i j : Fin m ↦ if i ∈ S then v i (j.val + 1) else v i j.val) := by
    rw [hNU_det, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by rw [polyEvalSeq_C_mul_X_pow]; ring
  rw [← hEval_NU, ← show N.det = (N * U).det by rw [Matrix.det_mul, hUdet, mul_one], hEval_N]

/-- Formal generating series of complete homogeneous symmetric functions $h_k(\Delta_0, \dots,
\Delta_{e-1})$ over the base ring `FlagVar e f 0`. -/
noncomputable def hSeries (e f : ℕ) : PowerSeries (MvPolynomial (FlagVar e f 0) ℤ) :=
  ∏ j : Fin e, geomSeries (varE e f 0 j)

/-- Unfolding lemma for `hSeries`. -/
lemma hSeries_def (e f : ℕ) : hSeries e f = ∏ j : Fin e, geomSeries (varE e f 0 j) := rfl

/-- Integer-indexed complete homogeneous symmetric polynomial $h_z(\Delta_0, \dots, \Delta_{e-1})$,
extended by $0$ for $z < 0$. -/
noncomputable def hInt (e f : ℕ) (z : ℤ) : MvPolynomial (FlagVar e f 0) ℤ :=
  if 0 ≤ z then PowerSeries.coeff z.toNat (hSeries e f) else 0

/-- Unfolding lemma for `hInt`. -/
lemma hInt_def (e f : ℕ) (z : ℤ) :
    hInt e f z = if 0 ≤ z then PowerSeries.coeff z.toNat (hSeries e f) else 0 := rfl

/-- Evaluation of `hInt` at a nonnegative integer index. -/
@[simp] lemma hInt_of_nonneg (e f : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    hInt e f z = PowerSeries.coeff z.toNat (hSeries e f) := by simp [hInt, hz]

/-- Vanishing of `hInt` at a negative integer index. -/
@[simp] lemma hInt_of_neg (e f : ℕ) {z : ℤ} (hz : z < 0) : hInt e f z = 0 := by
  simp [hInt, not_le.mpr hz]

/-- Projection formula for `homPushStep`: `liftStep e f m A` pulls out linearly. -/
lemma homPushStep_liftStep_mul (e f m : ℕ) (A : MvPolynomial (FlagVar e f m) ℤ)
    (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    homPushStep e f m (liftStep e f m A * P) = A * homPushStep e f m P := by
  rw [homPushStep_def, homPushStep_def, map_mul, flagSplitEquiv_liftStep, polyEvalSeq_C_mul]

/-- Iterated projection formula for `homPushIter`: `liftBase e f m A` pulls out linearly. -/
lemma homPushIter_liftBase_mul (e f : ℕ) : ∀ (m : ℕ)
    (A : MvPolynomial (FlagVar e f 0) ℤ) (P : MvPolynomial (FlagVar e f m) ℤ),
    homPushIter e f m (liftBase e f m A * P) = A * homPushIter e f m P
  | 0, A, P => by simp [homPushIter_zero]
  | m + 1, A, P => by
    rw [homPushIter_succ, homPushIter_succ, ← liftStep_comp_liftBase,
      homPushStep_liftStep_mul, homPushIter_liftBase_mul e f m]

/-- Expansion of the shifted kernel symmetric polynomial in the tautological variables `varT`,
with base coefficients given by `hInt`. -/
lemma symKernPoly_expand_varT (e f m k : ℕ) :
    (if e - 1 - m ≤ k then symKernPoly e f m (k - (e - 1 - m)) else 0) =
      ∑ S : Finset (Fin m),
        liftBase e f m (hInt e f ((k : ℤ) - ((e - 1 - m : ℕ) : ℤ) - (S.card : ℤ))) *
          ((-1 : ℤ) ^ S.card • ∏ i ∈ S, varT e f m i) := by
  have hmap : PowerSeries.map (liftBase e f m).toRingHom (hSeries e f) =
      ∏ j : Fin e, geomSeries (varE e f m j) := by
    rw [hSeries, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_geomSeries]
    exact congrArg geomSeries (liftBase_varE e f m j)
  by_cases hk : e - 1 - m ≤ k
  · rw [ite_eq_left hk, symKernPoly_def, symKernSeries_def, ← hmap]
    have hprod :
        (∏ i : Fin m, (1 - PowerSeries.C (varT e f m i) * PowerSeries.X)) =
        ∑ S : Finset (Fin m),
          PowerSeries.C ((-1 : ℤ) ^ S.card • ∏ i ∈ S, varT e f m i) * PowerSeries.X ^ S.card := by
      have hsub : ∀ i : Fin m,
          (1 - PowerSeries.C (varT e f m i) * PowerSeries.X) =
            (-(PowerSeries.C (varT e f m i) * PowerSeries.X)) + 1 := fun i ↦ by ring
      simp_rw [hsub]
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.prod_const_one, mul_one]
      have hneg : ∀ i : Fin m,
          -(PowerSeries.C (varT e f m i) * PowerSeries.X) =
            (PowerSeries.C (-(varT e f m i))) * PowerSeries.X := fun i ↦ by
        rw [map_neg, neg_mul]
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
        Finset.prod_neg, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hprod, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul]
    dsimp only [hInt]
    have hiff : S.card ≤ k - (e - 1 - m) ↔
        0 ≤ (k : ℤ) - ((e - 1 - m : ℕ) : ℤ) - (S.card : ℤ) := by omega
    by_cases hS : S.card ≤ k - (e - 1 - m)
    · rw [ite_eq_left hS, ite_eq_left (hiff.mp hS), PowerSeries.coeff_map, mul_comm]
      have htoNat : ((k : ℤ) - ((e - 1 - m : ℕ) : ℤ) - (S.card : ℤ)).toNat =
          k - (e - 1 - m) - S.card := by omega
      rw [htoNat]
      rfl
    · rw [ite_eq_right hS, ite_eq_right (fun h ↦ hS (hiff.mpr h)), map_zero, zero_mul, mul_zero]
  · rw [ite_eq_right hk]
    symm
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    dsimp only [hInt]
    rw [ite_eq_right (by omega), map_zero, zero_mul]

/-- Kempf–Laksov determinantal formula for the iterated homogeneous flag-bundle pushforward. -/
theorem homPushIter_prod_varT (e f : ℕ) : ∀ (m : ℕ), m ≤ e →
    ∀ (b : Fin m → ℕ),
      homPushIter e f m (∏ i : Fin m, varT e f m i ^ b i) =
        Matrix.det (Matrix.of fun i j : Fin m ↦
          hInt e f ((b i : ℤ) - ((e - 1 - (i : ℕ) : ℕ) : ℤ) + (j : ℤ) - (i : ℤ)))
  | 0, _, _ => by simp [homPushIter_zero]
  | m + 1, hm, b => by
    rw [homPushIter_succ, Fin.prod_univ_castSucc]
    have hsplit :
        (∏ i : Fin m, varT e f (m + 1) i.castSucc ^ b i.castSucc) =
          liftStep e f m (∏ i : Fin m, varT e f m i ^ b i.castSucc) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, liftStep_varT]
    rw [hsplit, homPushStep_liftStep_mul, homPushStep_def, map_pow, flagSplitEquiv_varT_last,
      polyEvalSeq_X_pow, symKernPoly_expand_varT, Finset.mul_sum, map_sum]
    let v : Fin m → ℕ → MvPolynomial (FlagVar e f 0) ℤ := fun i r ↦
      hInt e f ((b i.castSucc : ℤ) - ((e - 1 - (i : ℕ) : ℕ) : ℤ) + (r : ℤ) - (i : ℤ))
    let w : ℕ → MvPolynomial (FlagVar e f 0) ℤ := fun s ↦
      hInt e f ((b (Fin.last m) : ℤ) - ((e - 1 - m : ℕ) : ℤ) - (s : ℤ))
    have hterm : ∀ S : Finset (Fin m),
        homPushIter e f m
          ((∏ i : Fin m, varT e f m i ^ b i.castSucc) *
            (liftBase e f m (w S.card) * ((-1 : ℤ) ^ S.card • ∏ i ∈ S, varT e f m i))) =
        (-1 : MvPolynomial (FlagVar e f 0) ℤ) ^ S.card * w S.card *
          Matrix.det (Matrix.of fun i j : Fin m ↦
            if i ∈ S then v i (j.val + 1) else v i j.val) := by
      intro S
      have hrearr :
          (∏ i : Fin m, varT e f m i ^ b i.castSucc) *
            (liftBase e f m (w S.card) * ((-1 : ℤ) ^ S.card • ∏ i ∈ S, varT e f m i)) =
          (-1 : ℤ) ^ S.card • (liftBase e f m (w S.card) *
            ∏ i : Fin m, varT e f m i ^ (b i.castSucc + if i ∈ S then 1 else 0)) := by
        rw [_root_.mul_smul_comm, _root_.mul_smul_comm]
        congr 1
        rw [mul_left_comm]
        congr 1
        have hprodS : (∏ i ∈ S, varT e f m i) =
            ∏ i : Fin m, varT e f m i ^ (if i ∈ S then 1 else 0) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
          have h1 : (∏ i ∈ Finset.univ.filter (· ∈ S), varT e f m i ^ (if i ∈ S then 1 else 0)) =
              ∏ i ∈ S, varT e f m i := by
            have hfilt : Finset.univ.filter (· ∈ S) = S := by
              ext i; simp
            rw [hfilt]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp [hi]
          have h2 :
              (∏ i ∈ Finset.univ.filter (· ∉ S), varT e f m i ^ (if i ∈ S then 1 else 0)) = 1 := by
            refine Finset.prod_eq_one fun i hi ↦ ?_
            have hnot : i ∉ S := (Finset.mem_filter.mp hi).2
            simp [hnot]
          rw [h1, h2, mul_one]
        rw [hprodS, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← pow_add]
      rw [hrearr, LinearMap.map_smul, homPushIter_liftBase_mul,
        homPushIter_prod_varT e f m (by omega), zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, mul_assoc]
      congr 2
      apply congrArg Matrix.det
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.of_apply, v]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        congr 1
        omega
      · simp only [hi, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun S _ ↦ hterm S, det_border_eq_sum_powerset v w]
    apply congrArg Matrix.det
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.lastCases ?_ ?_ i
    · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.val_last, w]
      congr 1
      have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
      omega
    · intro i'
      simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.val_castSucc, v]

/-! ### Specializing target variables to zero and evaluating at Brill–Noether Chern roots -/

/-- Algebra endomorphism killing the target variables `fVar` while preserving `eVar` and `tVar`. -/
noncomputable def killF (e f m : ℕ) :
    MvPolynomial (FlagVar e f m) ℤ →ₐ[ℤ] MvPolynomial (FlagVar e f m) ℤ :=
  MvPolynomial.aeval fun v ↦ match v with
    | .eVar j => varE e f m j
    | .fVar _ => 0
    | .tVar i => varT e f m i

/-- `killF` fixes each filtration variable `varE`. -/
@[simp] lemma killF_varE (e f m : ℕ) (j : Fin e) : killF e f m (varE e f m j) = varE e f m j := by
  simp [killF, varE_def]

/-- `killF` sends each target variable `varF` to `0`. -/
@[simp] lemma killF_varF (e f m : ℕ) (r : Fin f) : killF e f m (varF e f m r) = 0 := by
  simp [killF, varF_def]

/-- `killF` fixes each tautological variable `varT`. -/
@[simp] lemma killF_varT (e f m : ℕ) (i : Fin m) : killF e f m (varT e f m i) = varT e f m i := by
  simp [killF, varT_def]

/-- `killF` fixes `symKernPoly e f m k` since it involves no target variables `fVar`. -/
lemma killF_symKernPoly (e f m k : ℕ) :
    killF e f m (symKernPoly e f m k) = symKernPoly e f m k := by
  change (killF e f m).toRingHom (symKernPoly e f m k) = symKernPoly e f m k
  rw [symKernPoly_def, ← PowerSeries.coeff_map (f := (killF e f m).toRingHom)]
  congr 1
  rw [symKernSeries_def, map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X]
    exact congrArg (fun z ↦ 1 - PowerSeries.C z * PowerSeries.X) (killF_varT e f m i)
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_geomSeries]
    exact congrArg geomSeries (killF_varE e f m j)

/-- `flagSplitEquiv` intertwines `killF` at step `m + 1` with coefficientwise `killF` at step
`m`. -/
lemma flagSplitEquiv_killF (e f m : ℕ) (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    flagSplitEquiv e f m (killF e f (m + 1) P) =
      (flagSplitEquiv e f m P).map (killF e f m).toRingHom := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp]
    congr 1
    cases v with
    | eVar j =>
      change flagSplitEquiv e f m (killF e f (m + 1) (varE e f (m + 1) j)) =
        (flagSplitEquiv e f m (varE e f (m + 1) j)).map (killF e f m).toRingHom
      rw [killF_varE, flagSplitEquiv_varE, Polynomial.map_C]
      exact congrArg Polynomial.C (killF_varE e f m j).symm
    | fVar r =>
      change flagSplitEquiv e f m (killF e f (m + 1) (varF e f (m + 1) r)) =
        (flagSplitEquiv e f m (varF e f (m + 1) r)).map (killF e f m).toRingHom
      rw [killF_varF, map_zero, flagSplitEquiv_varF, Polynomial.map_C]
      change 0 = Polynomial.C (killF e f m (varF e f m r))
      rw [killF_varF, map_zero]
    | tVar i =>
      refine Fin.lastCases ?_ ?_ i
      · change flagSplitEquiv e f m (killF e f (m + 1) (varT e f (m + 1) (Fin.last m))) =
          (flagSplitEquiv e f m (varT e f (m + 1) (Fin.last m))).map (killF e f m).toRingHom
        rw [killF_varT, flagSplitEquiv_varT_last, Polynomial.map_X]
      · intro k
        change flagSplitEquiv e f m (killF e f (m + 1) (varT e f (m + 1) k.castSucc)) =
          (flagSplitEquiv e f m (varT e f (m + 1) k.castSucc)).map (killF e f m).toRingHom
        rw [killF_varT, flagSplitEquiv_varT_castSucc, Polynomial.map_C]
        exact congrArg Polynomial.C (killF_varT e f m k).symm

/-- `killF` commutes with one-step homogeneous pushforward `homPushStep`. -/
lemma killF_homPushStep (e f m : ℕ) (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    killF e f m (homPushStep e f m P) = homPushStep e f m (killF e f (m + 1) P) := by
  rw [homPushStep_def, homPushStep_def, flagSplitEquiv_killF]
  change (killF e f m).toRingHom _ = _
  rw [map_polyEvalSeq]
  refine congrArg (fun s ↦ polyEvalSeq s _) (funext fun k ↦ ?_)
  split_ifs
  · exact killF_symKernPoly e f m _
  · exact map_zero _

/-- `killF` commutes with iterated homogeneous pushforward `homPushIter`. -/
lemma killF_homPushIter (e f : ℕ) : ∀ (m : ℕ) (P : MvPolynomial (FlagVar e f m) ℤ),
    killF e f 0 (homPushIter e f m P) = homPushIter e f m (killF e f m P)
  | 0, _ => rfl
  | m + 1, P => by
    rw [homPushIter_succ, homPushIter_succ, killF_homPushIter e f m, killF_homPushStep]

/-- Any evaluation map vanishing on all target variables `fVar` agrees before and after applying
`killF e f 0`. -/
lemma aeval_killF {R : Type*} [CommRing R] {e f : ℕ} (val : FlagVar e f 0 → R)
    (hF : ∀ r : Fin f, val (.fVar r) = 0) (P : MvPolynomial (FlagVar e f 0) ℤ) :
    MvPolynomial.aeval val (killF e f 0 P) = MvPolynomial.aeval val P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | eVar j => simp [killF, varE_def]
    | fVar r => simp [killF, hF r]
    | tVar i => exact Fin.elim0 i

private lemma hasMinDegree_one_sub_delta_factor (e f p : ℕ) (i : Fin p) (r : Fin f) :
    HasMinDegree 1 (deltaInv (1 - varT e f p i * varF e f p r)) := by
  rw [map_sub, map_one, map_mul, deltaInv_varT, deltaInv_varF]
  have heq : (1 : MvPolynomial (FlagVar e f p) ℤ) -
      (1 - varT e f p i) * (1 - varF e f p r) =
      varT e f p i + varF e f p r - varT e f p i * varF e f p r := by ring
  rw [heq]
  refine hasMinDegree_sub
    (hasMinDegree_add
      (hasMinDegree_of_isHomogeneous (by
        rw [varT_def]; exact MvPolynomial.isHomogeneous_X ℤ (.tVar i : FlagVar e f p)))
      (hasMinDegree_of_isHomogeneous (by
        rw [varF_def]; exact MvPolynomial.isHomogeneous_X ℤ (.fVar r : FlagVar e f p)))) ?_
  have h2 := (MvPolynomial.isHomogeneous_X ℤ (.tVar i : FlagVar e f p)).mul
    (MvPolynomial.isHomogeneous_X ℤ (.fVar r : FlagVar e f p))
  rw [← varT_def, ← varF_def] at h2
  exact hasMinDegree_mono (by omega) (hasMinDegree_of_isHomogeneous h2)

/-- Degree lower bound for `deltaInv (koszulFlagPoly e f p)`. -/
lemma hasMinDegree_deltaInv_koszulFlagPoly (e f p : ℕ) :
    HasMinDegree (p * f + ∑ i : Fin p, (p - 1 - (i : ℕ)))
      (deltaInv (koszulFlagPoly e f p)) := by
  rw [koszulFlagPoly_def, map_mul, map_prod, map_prod]
  refine hasMinDegree_mul ?_ ?_
  · have hsum : p * f = ∑ _i : Fin p, ∑ _r : Fin f, 1 := by simp
    rw [hsum]
    refine hasMinDegree_prod Finset.univ _ _ fun i _ ↦ ?_
    rw [map_prod]
    exact hasMinDegree_prod Finset.univ _ _ fun r _ ↦ hasMinDegree_one_sub_delta_factor e f p i r
  · refine hasMinDegree_prod Finset.univ _ _ fun i _ ↦ ?_
    rw [map_pow, map_sub, map_one, deltaInv_varT, sub_sub_cancel, varT_def]
    exact hasMinDegree_of_isHomogeneous (isHomogeneous_X_pow (.tVar i : FlagVar e f p) _)

/-- Lowest-degree homogeneous component of `deltaInv (koszulFlagPoly e f p)`. -/
lemma homogeneousComponent_deltaInv_koszulFlagPoly (e f p : ℕ) :
    MvPolynomial.homogeneousComponent (p * f + ∑ i : Fin p, (p - 1 - (i : ℕ)))
        (deltaInv (koszulFlagPoly e f p)) =
      (∏ i : Fin p, ∏ r : Fin f, (varT e f p i + varF e f p r)) *
        ∏ i : Fin p, varT e f p i ^ (p - 1 - (i : ℕ)) := by
  have h1 : HasMinDegree (p * f)
      (deltaInv (∏ i : Fin p, ∏ r : Fin f, (1 - varT e f p i * varF e f p r))) := by
    rw [map_prod]
    have hsum : p * f = ∑ _i : Fin p, ∑ _r : Fin f, 1 := by simp
    rw [hsum]
    refine hasMinDegree_prod Finset.univ _ _ fun i _ ↦ ?_
    rw [map_prod]
    exact hasMinDegree_prod Finset.univ _ _ fun r _ ↦ hasMinDegree_one_sub_delta_factor e f p i r
  have h2 : HasMinDegree (∑ i : Fin p, (p - 1 - (i : ℕ)))
      (deltaInv (∏ i : Fin p, (1 - varT e f p i) ^ (p - 1 - (i : ℕ)))) := by
    rw [map_prod]
    refine hasMinDegree_prod Finset.univ _ _ fun i _ ↦ ?_
    rw [map_pow, map_sub, map_one, deltaInv_varT, sub_sub_cancel, varT_def]
    exact hasMinDegree_of_isHomogeneous (isHomogeneous_X_pow (.tVar i : FlagVar e f p) _)
  rw [koszulFlagPoly_def, map_mul, homogeneousComponent_mul_of_hasMinDegree h1 h2]
  congr 1
  · rw [map_prod]
    have hsum : p * f = ∑ _i : Fin p, ∑ _r : Fin f, 1 := by simp
    rw [hsum, homogeneousComponent_prod_of_hasMinDegree]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_prod, homogeneousComponent_prod_of_hasMinDegree]
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [map_sub, map_one, map_mul, deltaInv_varT, deltaInv_varF]
        have heq : (1 : MvPolynomial (FlagVar e f p) ℤ) -
            (1 - varT e f p i) * (1 - varF e f p r) =
            varT e f p i + varF e f p r - varT e f p i * varF e f p r := by ring
        rw [heq, map_sub, map_add]
        have ht := MvPolynomial.homogeneousComponent_eq_self
          (MvPolynomial.isHomogeneous_X ℤ (.tVar i : FlagVar e f p))
        have hf := MvPolynomial.homogeneousComponent_eq_self
          (MvPolynomial.isHomogeneous_X ℤ (.fVar r : FlagVar e f p))
        have htf := MvPolynomial.homogeneousComponent_of_mem (m := 1)
          ((MvPolynomial.isHomogeneous_X ℤ (.tVar i : FlagVar e f p)).mul
            (MvPolynomial.isHomogeneous_X ℤ (.fVar r : FlagVar e f p)))
        simp only [varT_def, varF_def, ht, hf, htf, show (1 : ℕ) ≠ 1 + 1 by omega, ↓reduceIte,
          sub_zero]
      · exact fun r _ ↦ hasMinDegree_one_sub_delta_factor e f p i r
    · intro i _
      rw [map_prod]
      exact hasMinDegree_prod Finset.univ _ _ fun r _ ↦ hasMinDegree_one_sub_delta_factor e f p i r
  · rw [map_prod, homogeneousComponent_prod_of_hasMinDegree]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, map_sub, map_one, deltaInv_varT, sub_sub_cancel, varT_def]
      exact MvPolynomial.homogeneousComponent_eq_self
        (isHomogeneous_X_pow (.tVar i : FlagVar e f p) _)
    · intro i _
      rw [map_pow, map_sub, map_one, deltaInv_varT, sub_sub_cancel, varT_def]
      exact hasMinDegree_of_isHomogeneous (isHomogeneous_X_pow (.tVar i : FlagVar e f p) _)

private lemma brillDegree_arithmetic {e f p : ℕ} (hpe : p ≤ e) (hefp : e ≤ f + p) :
    (∑ i : Fin p, (e - 1 - (i : ℕ))) + p * (f + p - e) =
      p * f + ∑ i : Fin p, (p - 1 - (i : ℕ)) := by
  have hterm : ∀ i : Fin p,
      (e - 1 - (i : ℕ)) + (f + p - e) = f + (p - 1 - (i : ℕ)) := by
    intro i; omega
  calc
    (∑ i : Fin p, (e - 1 - (i : ℕ))) + p * (f + p - e)
      = ∑ i : Fin p, ((e - 1 - (i : ℕ)) + (f + p - e)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
    _ = ∑ i : Fin p, (f + (p - 1 - (i : ℕ))) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = p * f + ∑ i : Fin p, (p - 1 - (i : ℕ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]

/-- Every monomial in `brillPushDeltaPoly e f p` has total degree at least $p(f + p - e)$. -/
theorem hasMinDegree_brillPushDeltaPoly {e f p : ℕ} (hpe : p ≤ e) (hefp : e ≤ f + p) :
    HasMinDegree (p * (f + p - e)) (brillPushDeltaPoly e f p) := by
  rw [brillPushDeltaPoly_eq_deltaPushIter]
  have hsub : p * (f + p - e) =
      (p * f + ∑ i : Fin p, (p - 1 - (i : ℕ))) - ∑ i : Fin p, (e - 1 - (i : ℕ)) := by
    have harith := brillDegree_arithmetic hpe hefp
    omega
  rw [hsub]
  exact hasMinDegree_deltaPushIter e f p _ hpe (hasMinDegree_deltaInv_koszulFlagPoly e f p)

/-- After killing the target variables `fVar`, the lowest-degree component of
`brillPushDeltaPoly e f p` equals $\pm \det(h_{q + j - i}(\Delta))_{0 \le i, j < p}$ where
$q = f + p - e$. -/
theorem killF_homogeneousComponent_brillPushDeltaPoly {e f p : ℕ} (hpe : p ≤ e)
    (hefp : e ≤ f + p) :
    killF e f 0 (MvPolynomial.homogeneousComponent (p * (f + p - e)) (brillPushDeltaPoly e f p)) =
      (-1 : ℤ) ^ (∑ i : Fin p, (e - 1 - (i : ℕ))) •
        Matrix.det (Matrix.of fun i j : Fin p ↦
          hInt e f (((f + p - e : ℕ) : ℤ) + (j : ℤ) - (i : ℤ))) := by
  have harith := brillDegree_arithmetic hpe hefp
  have hsub : p * (f + p - e) =
      (p * f + ∑ i : Fin p, (p - 1 - (i : ℕ))) - ∑ i : Fin p, (e - 1 - (i : ℕ)) := by omega
  rw [brillPushDeltaPoly_eq_deltaPushIter, hsub,
    homogeneousComponent_deltaPushIter e f p _ hpe (by omega)
      (hasMinDegree_deltaInv_koszulFlagPoly e f p),
    homogeneousComponent_deltaInv_koszulFlagPoly, map_zsmul, killF_homPushIter]
  congr 1
  have hkill :
      killF e f p ((∏ i : Fin p, ∏ r : Fin f, (varT e f p i + varF e f p r)) *
          ∏ i : Fin p, varT e f p i ^ (p - 1 - (i : ℕ))) =
        ∏ i : Fin p, varT e f p i ^ (f + (p - 1 - (i : ℕ))) := by
    rw [map_mul, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod, map_pow, killF_varT]
    have hinner : (∏ r : Fin f, killF e f p (varT e f p i + varF e f p r)) =
        varT e f p i ^ f := by
      have hterm : ∀ r : Fin f, killF e f p (varT e f p i + varF e f p r) = varT e f p i := by
        intro r
        rw [map_add, killF_varT, killF_varF, add_zero]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hinner, ← pow_add]
  rw [hkill, homPushIter_prod_varT e f p hpe]
  apply congrArg Matrix.det
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.of_apply]
  congr 1
  have hi := i.isLt
  omega

/-- Evaluation map sending `eVar j ↦ brillChernRoots g n j` and `fVar r ↦ 0` in
`EvenCohom g n`. -/
noncomputable def brillVal (g n f : ℕ) : FlagVar (g + n) f 0 → EvenCohom g n
  | .eVar j => brillChernRoots g n j
  | .fVar _ => 0
  | .tVar i => Fin.elim0 i

/-- `brillVal` evaluates `eVar j` to `brillChernRoots g n j`. -/
@[simp] lemma brillVal_eVar (g n f : ℕ) (j : Fin (g + n)) :
    brillVal g n f (.eVar j) = brillChernRoots g n j := rfl

/-- `brillVal` evaluates `fVar r` to `0`. -/
@[simp] lemma brillVal_fVar (g n f : ℕ) (r : Fin f) :
    brillVal g n f (.fVar r) = 0 := rfl

/-- Evaluating the degree-$n$ homogeneous component of `brillPushDeltaPoly (g + n) f p` at the
Brill–Noether Chern roots yields $\pm \det(\mathrm{invFactorialMatrix}\, p\, q) \cdot
(-\theta_n)^n$. -/
theorem aeval_homogeneousComponent_brillPushDeltaPoly {g n f p q : ℕ}
    (hp : p ≤ g + n) (hq : g + n + q = f + p) (hn : n = p * q) :
    MvPolynomial.aeval (brillVal g n f)
        (MvPolynomial.homogeneousComponent n (brillPushDeltaPoly (g + n) f p)) =
      ((-1 : ℤ) ^ (∑ i : Fin p, (g + n - 1 - (i : ℕ))) : ℚ) •
        ((invFactorialMatrix p q).det • (-thetaClass g n) ^ n) := by
  have hefp : g + n ≤ f + p := by omega
  have hqeq : f + p - (g + n) = q := by omega
  have hne : n = p * (f + p - (g + n)) := by rw [hqeq, hn]
  have hkill := killF_homogeneousComponent_brillPushDeltaPoly (f := f) hp hefp
  rw [← hne] at hkill
  rw [← aeval_killF (brillVal g n f) (fun r ↦ brillVal_fVar g n f r), hkill, map_zsmul]
  let M : Matrix (Fin p) (Fin p) (MvPolynomial (FlagVar (g + n) f 0) ℤ) :=
    Matrix.of fun i j : Fin p ↦ hInt (g + n) f (((f + p - (g + n) : ℕ) : ℤ) + j - i)
  have hdet : MvPolynomial.aeval (brillVal g n f) M.det =
      ((MvPolynomial.aeval (brillVal g n f)).toRingHom.mapMatrix M).det :=
    RingHom.map_det (MvPolynomial.aeval (brillVal g n f)).toRingHom M
  change ((-1 : ℤ) ^ (∑ i : Fin p, (g + n - 1 - (i : ℕ)))) •
      MvPolynomial.aeval (brillVal g n f) M.det = _
  rw [hdet]
  have hmap_hInt : ∀ z : ℤ,
      (MvPolynomial.aeval (brillVal g n f)).toRingHom (hInt (g + n) f z) =
        if 0 ≤ z then (z.toNat.factorial : ℚ)⁻¹ • (-thetaClass g n) ^ z.toNat else 0 := by
    intro z
    dsimp only [hInt]
    split_ifs with hz
    · rw [← PowerSeries.coeff_map (f := (MvPolynomial.aeval (brillVal g n f)).toRingHom)]
      have hser : PowerSeries.map (MvPolynomial.aeval (brillVal g n f)).toRingHom
          (hSeries (g + n) f) = ∏ j : Fin (g + n), geomSeries (brillChernRoots g n j) := by
        rw [hSeries, map_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [map_geomSeries, varE_def]
        exact congrArg geomSeries (by simp [brillVal_eVar])
      rw [hser, coeff_prod_geomSeries_brillChernRoots, one_div]
    · exact map_zero _
  have hmat :
      ((MvPolynomial.aeval (brillVal g n f)).toRingHom.mapMatrix
        (Matrix.of fun i j : Fin p ↦ hInt (g + n) f (((f + p - (g + n) : ℕ) : ℤ) + j - i))) =
      Matrix.of fun i j : Fin p ↦
        if (i : ℕ) ≤ q + (j : ℕ) then
          (((q + (j : ℕ) - (i : ℕ)).factorial : ℚ)⁻¹ •
            (-thetaClass g n) ^ (q + (j : ℕ) - (i : ℕ)))
        else 0 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hqeq, hmap_hInt]
    have hiff : 0 ≤ (q : ℤ) + (j : ℤ) - (i : ℤ) ↔ (i : ℕ) ≤ q + (j : ℕ) := by omega
    by_cases hij : (i : ℕ) ≤ q + (j : ℕ)
    · rw [ite_eq_left (hiff.mpr hij), ite_eq_left hij]
      have htoNat : ((q : ℤ) + (j : ℤ) - (i : ℤ)).toNat = q + (j : ℕ) - (i : ℕ) := by omega
      rw [htoNat]
    · rw [ite_eq_right (fun h ↦ hij (hiff.mp h)), ite_eq_right hij]
  rw [hmat, det_invFactorial_pow, ← hn]
  have hzsmul : ∀ (k : ℤ) (x : EvenCohom g n), k • x = (k : ℚ) • x := by
    intro k x
    rw [← Int.cast_smul_eq_zsmul ℚ]
  rw [hzsmul]
  push_cast
  rfl

/-- **Main Algebraic Nonvanishing Theorem**: When $n = pq \le g$, $p \le g + n$, and
$g + n + q = f + p$, the top intersection number of the degree-$n$ component of
`brillPushDeltaPoly (g + n) f p` evaluated at the Brill–Noether Chern roots is nonzero. -/
theorem topCoeff_aeval_homogeneousComponent_brillPushDeltaPoly_ne_zero
    {g n f p q : ℕ} (hp : p ≤ g + n) (hq : g + n + q = f + p) (hn : n = p * q) (hng : n ≤ g) :
    topCoeff g n (MvPolynomial.aeval (brillVal g n f)
      (MvPolynomial.homogeneousComponent n (brillPushDeltaPoly (g + n) f p))) ≠ 0 := by
  have hneg : (-thetaClass g n) ^ n = ((-1 : ℚ) ^ n) • (thetaClass g n ^ n) := by
    rw [neg_eq_neg_one_mul (thetaClass g n), mul_pow,
      show (-1 : EvenCohom g n) ^ n = ((-1 : ℚ) ^ n) • (1 : EvenCohom g n) by
        rw [Algebra.smul_def, mul_one, map_pow, map_neg, map_one],
      _root_.smul_mul_assoc, one_mul]
  rw [aeval_homogeneousComponent_brillPushDeltaPoly hp hq hn, hneg, map_smul, map_smul, map_smul,
    topCoeff_thetaClass_pow]
  simp only [smul_eq_mul]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)))
  · exact_mod_cast (show (-1 : ℤ) ^ (∑ i : Fin p, (g + n - 1 - (i : ℕ))) ≠ 0 by
      exact pow_ne_zero _ (by decide))
  · exact ne_of_gt (det_invFactorialMatrix_pos p q)
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hng))

end AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly
