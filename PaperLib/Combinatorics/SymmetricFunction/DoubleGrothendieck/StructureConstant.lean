module

public import PaperLib.Combinatorics.SymmetricFunction.DoubleGrothendieck.Polynomial

/-!
# Double Grothendieck Structure Constants, Left Demazure Recurrences, and Kirillov's Conjecture

Develops the trivariate equivariant structure constants $c_{u, v}^w(t; y) \in \mathcal{B}_R$ for
the product $\mathfrak{G}_u(x; y) \mathfrak{G}_v(x; t)$ of double Grothendieck polynomials in two
independent families of secondary variables over an arbitrary commutative ring $R$, proves their
boundary evaluations, left $\beta$-Demazure recurrences, and $\beta = 0$ specialization to double
Schubert structure constants and skew divided differences, and formalizes Kirillov's skew divided
difference positivity conjecture together with its equivalences and unconditional base cases under
standard Lean axioms:

* **Equivariant structure constants**: `doubleGrothCoeff` ($c_{u, v}^w(t; y)$), support finiteness
  `finite_support_doubleGrothCoeff`, canonical finite expansion
  `doubleGrothendieck_mul_doubleGrothendieck_eq_sum`, and uniqueness of expansion coefficients
  `eq_doubleGrothCoeff_of_expansion` and `doubleGrothCoeff_eq_zero_of_notMem`.
* **Identity boundary evaluations**: `doubleGrothCoeff_one_right`, `doubleGrothCoeff_one_one`, and
  `doubleGrothCoeff_one_left`.
* **Left $\beta$-Demazure recurrences**: recurrence in the left index $u$ via $\varphi_i$
  (`doubleGrothCoeff_simpleReflection_mul_left`, `mul_doubleGrothCoeff_simpleReflection_mul_left`)
  and recurrence in the upper index $w$ via $\varpi_i$
  (`doubleGrothCoeff_simpleReflection_mul_upper`,
  `doubleGrothCoeff_simpleReflection_mul_upper_of_lt`,
  `doubleGrothCoeff_simpleReflection_mul_upper_of_gt`,
  `mul_doubleGrothCoeff_simpleReflection_mul_upper_of_lt`,
  `mul_doubleGrothCoeff_simpleReflection_mul_upper_of_gt`).
* **Cohomology ($\beta = 0$) specialization and skew divided differences**:
  `betaZeroCoeffHom_doubleGrothCoeff`, `skewDivDiff_evalCoeffZero_doubleSchubert`, and the
  single-times-double Schubert expansion `singleSchubert_mul_doubleSchubert_eq_sum`.
* **Kirillov's skew divided difference positivity conjecture**: canonical `Prop` predicates
  `HasKirillovSkewPositivity` and `KirillovSkewPositivityConjecture`, equivalence with
  $y = 0$-specialized double Schubert structure constants
  `hasKirillovSkewPositivity_iff_doubleSchubertCoeff`, conditional corollaries under standard Lean
  axioms `coeff_evalCoeffZero_doubleSchubertCoeff_nonneg_of_kirillov` and
  `kirillovSkewPositivityConjecture_of_doubleSchubertPositivityConjecture`, and unconditional base
  cases `hasKirillovSkewPositivity_of_length_lt`, `hasKirillovSkewPositivity_one_left`, and
  `hasKirillovSkewPositivity_simpleReflection_zero`.

## Main declarations

* `doubleGrothCoeff`, `finite_support_doubleGrothCoeff`,
  `doubleGrothendieck_mul_doubleGrothendieck_eq_sum`, `eq_doubleGrothCoeff_of_expansion`,
  `doubleGrothCoeff_eq_zero_of_notMem`.
* `doubleGrothCoeff_one_right`, `doubleGrothCoeff_one_one`, `doubleGrothCoeff_one_left`.
* `doubleGrothCoeff_simpleReflection_mul_left`,
  `mul_doubleGrothCoeff_simpleReflection_mul_left`,
  `doubleGrothCoeff_simpleReflection_mul_upper`,
  `doubleGrothCoeff_simpleReflection_mul_upper_of_lt`,
  `doubleGrothCoeff_simpleReflection_mul_upper_of_gt`,
  `mul_doubleGrothCoeff_simpleReflection_mul_upper_of_lt`,
  `mul_doubleGrothCoeff_simpleReflection_mul_upper_of_gt`.
* `betaZeroCoeffHom_doubleGrothCoeff`, `skewDivDiff_evalCoeffZero_doubleSchubert`,
  `singleSchubert_mul_doubleSchubert_eq_sum`.
* `HasKirillovSkewPositivity`, `KirillovSkewPositivityConjecture`,
  `hasKirillovSkewPositivity_iff_doubleSchubertCoeff`,
  `coeff_evalCoeffZero_doubleSchubertCoeff_nonneg_of_kirillov`,
  `kirillovSkewPositivityConjecture_of_doubleSchubertPositivityConjecture`,
  `hasKirillovSkewPositivity_of_length_lt`, `hasKirillovSkewPositivity_one_left`,
  `hasKirillovSkewPositivity_simpleReflection_zero`.

## References

* A. S. Buch, *A Littlewood-Richardson rule for the K-theory of Grassmannians*,
  Acta Math. 189(1) (2002), 37–78, DOI `10.1007/bf02392644`.
* A. Knutson and E. Miller, *Gröbner geometry of Schubert polynomials*,
  Ann. of Math. 161(3) (2005), 1245–1318, DOI `10.4007/annals.2005.161.1245`.
* E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*,
  Springer (2005), DOI `10.1007/b138602`.
* A. N. Kirillov, *Notes on Schubert, Grothendieck and Key Polynomials*,
  Symmetry Integrability Geom. Methods Appl. (2016), DOI `10.3842/sigma.2016.034`.
* D. Anderson and W. Fulton, *Equivariant Cohomology in Algebraic Geometry*,
  Cambridge University Press (2023), DOI `10.1017/9781009349994`.
-/

public section

namespace PaperLib.Combinatorics.DoubleGrothendieck

open Combinatorics.DoubleSchubert

/-! ### Double Grothendieck equivariant structure constants -/

section StructureConstants

variable {R : Type*} [CommRing R]

variable (R) in
/-- The double Grothendieck equivariant structure constant $c_{u, v}^w(t; y) \in \mathcal{B}_R$,
defined as the coordinate of $\mathfrak{G}_u(x; y) \mathfrak{G}_v(x; t)$ along
$\mathfrak{G}_w(x; t)$ in the free $\mathcal{B}_R$-module basis `doubleGrothPolyBasis R`. -/
@[expose] noncomputable def doubleGrothCoeff (u v w : SymmInf) : DoubleGrothCoeff R :=
  (doubleGrothPolyBasis R).repr
    (inrSinglePolyHom R (doubleGrothendieck R u) * inlSinglePolyHom R (doubleGrothendieck R v)) w

variable (R) in
lemma doubleGrothCoeff_def (u v w : SymmInf) :
    doubleGrothCoeff R u v w =
      (doubleGrothPolyBasis R).repr
        (inrSinglePolyHom R (doubleGrothendieck R u) *
          inlSinglePolyHom R (doubleGrothendieck R v)) w := rfl

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by simp

private lemma doubleGrothPolyBasis_repr_sum_C_mul (s : Finset SymmInf)
    (c : SymmInf → DoubleGrothCoeff R) (w : SymmInf) [Decidable (w ∈ s)] :
    (doubleGrothPolyBasis R).repr
        (∑ z ∈ s, MvPolynomial.C (c z) * inlSinglePolyHom R (doubleGrothendieck R z)) w =
      if w ∈ s then c w else 0 := by
  classical
  rw [map_sum, finsupp_finset_sum_apply]
  have hterm : ∀ z ∈ s,
      (doubleGrothPolyBasis R).repr
          (MvPolynomial.C (c z) * inlSinglePolyHom R (doubleGrothendieck R z)) w =
        if z = w then c z else 0 := fun z _ ↦ by
    rw [← MvPolynomial.smul_eq_C_mul, ← doubleGrothPolyBasis_apply, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs <;> rfl

/-- Support finiteness: for fixed $u, v \in S_\infty$, only finitely many $w \in S_\infty$ satisfy
$c_{u, v}^w(t; y) \neq 0$. -/
theorem finite_support_doubleGrothCoeff (u v : SymmInf) :
    {w : SymmInf | doubleGrothCoeff R u v w ≠ 0}.Finite := by
  refine (((doubleGrothPolyBasis R).repr
    (inrSinglePolyHom R (doubleGrothendieck R u) *
      inlSinglePolyHom R (doubleGrothendieck R v))).support : Set SymmInf).toFinite.subset ?_
  intro w hw
  rw [Finset.mem_coe, Finsupp.mem_support_iff, ← doubleGrothCoeff_def]
  exact hw

/-- Canonical finite-support expansion of $\mathfrak{G}_u(x; y) \mathfrak{G}_v(x; t)$ in the
$\mathcal{B}_R$-module basis $\{\iota_t(\mathfrak{G}_w(x; t)) \mid w \in S_\infty\}$. -/
theorem doubleGrothendieck_mul_doubleGrothendieck_eq_sum (u v : SymmInf) :
    inrSinglePolyHom R (doubleGrothendieck R u) * inlSinglePolyHom R (doubleGrothendieck R v) =
      ∑ w ∈ ((doubleGrothPolyBasis R).repr
          (inrSinglePolyHom R (doubleGrothendieck R u) *
            inlSinglePolyHom R (doubleGrothendieck R v))).support,
        MvPolynomial.C (doubleGrothCoeff R u v w) *
          inlSinglePolyHom R (doubleGrothendieck R w) := by
  conv_lhs =>
    rw [← (doubleGrothPolyBasis R).linearCombination_repr
      (inrSinglePolyHom R (doubleGrothendieck R u) * inlSinglePolyHom R (doubleGrothendieck R v))]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [doubleGrothPolyBasis_apply, doubleGrothCoeff_def, MvPolynomial.smul_eq_C_mul]

/-- Uniqueness of structure constants: if $\mathfrak{G}_u(x; y) \mathfrak{G}_v(x; t) =
\sum_{w \in s} c(w) \mathfrak{G}_w(x; t)$, then $c(w) = c_{u, v}^w(t; y)$ for all $w \in s$. -/
theorem eq_doubleGrothCoeff_of_expansion {u v : SymmInf} {s : Finset SymmInf}
    {c : SymmInf → DoubleGrothCoeff R}
    (h : inrSinglePolyHom R (doubleGrothendieck R u) *
        inlSinglePolyHom R (doubleGrothendieck R v) =
      ∑ w ∈ s, MvPolynomial.C (c w) * inlSinglePolyHom R (doubleGrothendieck R w))
    {w : SymmInf} (hw : w ∈ s) :
    c w = doubleGrothCoeff R u v w := by
  classical
  have hrepr := congrArg (fun P ↦ (doubleGrothPolyBasis R).repr P w) h
  rw [← doubleGrothCoeff_def, doubleGrothPolyBasis_repr_sum_C_mul, ite_eq_left hw] at hrepr
  exact hrepr.symm

/-- Vanishing outside an expansion support: if $\mathfrak{G}_u(x; y) \mathfrak{G}_v(x; t) =
\sum_{w \in s} c(w) \mathfrak{G}_w(x; t)$, then $c_{u, v}^w(t; y) = 0$ for every $w \notin s$. -/
theorem doubleGrothCoeff_eq_zero_of_notMem {u v : SymmInf} {s : Finset SymmInf}
    {c : SymmInf → DoubleGrothCoeff R}
    (h : inrSinglePolyHom R (doubleGrothendieck R u) *
        inlSinglePolyHom R (doubleGrothendieck R v) =
      ∑ w ∈ s, MvPolynomial.C (c w) * inlSinglePolyHom R (doubleGrothendieck R w))
    {w : SymmInf} (hw : w ∉ s) :
    doubleGrothCoeff R u v w = 0 := by
  classical
  have hrepr := congrArg (fun P ↦ (doubleGrothPolyBasis R).repr P w) h
  rwa [← doubleGrothCoeff_def, doubleGrothPolyBasis_repr_sum_C_mul, ite_eq_right hw] at hrepr

end StructureConstants

/-! ### Identity boundary evaluations -/

section IdentityBoundary

variable {R : Type*} [CommRing R]

/-- Identity boundary evaluation at $w = 1$:
$c_{u, v}^1(t; y) = \delta_{v, 1} \, \mathrm{diag}_t(\mathfrak{G}_u(x; y))$. -/
theorem doubleGrothCoeff_one_right (u v : SymmInf) [Decidable (v = 1)] :
    doubleGrothCoeff R u v 1 =
      if v = 1 then evalDiagPolyHom R (inrSinglePolyHom R (doubleGrothendieck R u)) else 0 := by
  classical
  set F := inrSinglePolyHom R (doubleGrothendieck R u) *
    inlSinglePolyHom R (doubleGrothendieck R v)
  set s := ((doubleGrothPolyBasis R).repr F).support
  have h := congrArg (evalDiagPolyHom R)
    (doubleGrothendieck_mul_doubleGrothendieck_eq_sum (R := R) u v)
  rw [map_mul, evalDiagPolyHom_inlSinglePolyHom_doubleGrothendieck, map_sum] at h
  have hsum :
      ∑ w ∈ s, evalDiagPolyHom R
          (MvPolynomial.C (doubleGrothCoeff R u v w) *
            inlSinglePolyHom R (doubleGrothendieck R w)) =
        doubleGrothCoeff R u v 1 := by
    have hterm : ∀ w ∈ s,
        evalDiagPolyHom R
            (MvPolynomial.C (doubleGrothCoeff R u v w) *
              inlSinglePolyHom R (doubleGrothendieck R w)) =
          if w = 1 then doubleGrothCoeff R u v w else 0 := fun w _ ↦ by
      rw [map_mul, evalDiagPolyHom_C, evalDiagPolyHom_inlSinglePolyHom_doubleGrothendieck,
        mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with h1
    · rfl
    · rw [doubleGrothCoeff_def]; exact (Finsupp.notMem_support_iff.mp h1).symm
  rw [hsum] at h
  rw [← h]; split_ifs <;> simp

/-- Boundary evaluation at $v = w = 1$:
$c_{u, 1}^1(t; y) = \mathrm{diag}_t(\mathfrak{G}_u(x; y))$. -/
theorem doubleGrothCoeff_one_one (u : SymmInf) :
    doubleGrothCoeff R u 1 1 =
      evalDiagPolyHom R (inrSinglePolyHom R (doubleGrothendieck R u)) := by
  have : Decidable ((1 : SymmInf) = 1) := isTrue rfl
  rw [doubleGrothCoeff_one_right, ite_eq_left rfl]

/-- Boundary vanishing at $w = 1$ when $v \neq 1$: $c_{u, v}^1(t; y) = 0$. -/
theorem doubleGrothCoeff_one_right_of_ne {u v : SymmInf} (hv : v ≠ 1) :
    doubleGrothCoeff R u v 1 = 0 := by
  have : Decidable (v = 1) := isFalse hv
  rw [doubleGrothCoeff_one_right, ite_eq_right hv]

/-- Identity evaluation in the left index: $c_{1, v}^w(t; y) = \delta_{v, w}$. -/
theorem doubleGrothCoeff_one_left (v w : SymmInf) [Decidable (v = w)] :
    doubleGrothCoeff R 1 v w = if v = w then 1 else 0 := by
  rw [doubleGrothCoeff_def, doubleGrothendieck_one, map_one, one_mul,
    ← doubleGrothPolyBasis_apply, Module.Basis.repr_self]
  by_cases h : v = w
  · subst h; rw [Finsupp.single_eq_same, ite_eq_left rfl]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), ite_eq_right h]

/-- Identity evaluation at $u = 1$ and $v = w$: $c_{1, v}^v(t; y) = 1$. -/
@[simp, grind =] theorem doubleGrothCoeff_one_left_self (v : SymmInf) :
    doubleGrothCoeff R 1 v v = 1 := by
  have : Decidable (v = v) := isTrue rfl
  rw [doubleGrothCoeff_one_left, ite_eq_left rfl]

/-- Identity vanishing at $u = 1$ when $v \neq w$: $c_{1, v}^w(t; y) = 0$. -/
theorem doubleGrothCoeff_one_left_of_ne {v w : SymmInf} (hvw : v ≠ w) :
    doubleGrothCoeff R 1 v w = 0 := by
  have : Decidable (v = w) := isFalse hvw
  rw [doubleGrothCoeff_one_left, ite_eq_right hvw]

end IdentityBoundary

/-! ### Left $\beta$-Demazure recurrences in $u$ and $w$ -/

section LeftDemazureRecurrences

variable {R : Type*} [CommRing R]

/-- **Left Demazure recurrence in $u$**: if $\ell(s_i u) < \ell(u)$, then
$c_{s_i u, v}^w(t; y) = \varphi_i(c_{u, v}^w(t; y))$. -/
theorem doubleGrothCoeff_simpleReflection_mul_left {u v w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * u) < coxeterLength u) :
    doubleGrothCoeff R (simpleReflection i * u) v w =
      leftDemazureY R i (doubleGrothCoeff R u v w) := by
  classical
  set F := inrSinglePolyHom R (doubleGrothendieck R u) *
    inlSinglePolyHom R (doubleGrothendieck R v)
  set s := ((doubleGrothPolyBasis R).repr F).support
  have hexp := congrArg (leftDemazureYPoly R i)
    (doubleGrothendieck_mul_doubleGrothendieck_eq_sum (R := R) u v)
  rw [leftDemazureYPoly_mul_inlSinglePolyHom,
    leftDemazureYPoly_inrSinglePolyHom_doubleGrothendieck_of_lt h, map_sum] at hexp
  have hsum :
      ∑ z ∈ s, leftDemazureYPoly R i
          (MvPolynomial.C (doubleGrothCoeff R u v z) *
            inlSinglePolyHom R (doubleGrothendieck R z)) =
        ∑ z ∈ s, MvPolynomial.C (leftDemazureY R i (doubleGrothCoeff R u v z)) *
          inlSinglePolyHom R (doubleGrothendieck R z) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [leftDemazureYPoly_mul_inlSinglePolyHom, leftDemazureYPoly_C]
  rw [hsum] at hexp
  by_cases hw : w ∈ s
  · exact (eq_doubleGrothCoeff_of_expansion hexp hw).symm
  · have hw0 : doubleGrothCoeff R u v w = 0 := by
      rw [doubleGrothCoeff_def]; exact Finsupp.notMem_support_iff.mp hw
    rw [doubleGrothCoeff_eq_zero_of_notMem hexp hw, hw0, map_zero]

/-- Cleared-denominator form of the left Demazure recurrence in $u$: if $\ell(s_i u) < \ell(u)$,
then $(y_i - y_{i+1}) c_{s_i u, v}^w = -(1 + \beta y_i) c_{u, v}^w +
(1 + \beta y_{i+1}) s_i^y(c_{u, v}^w)$. -/
theorem mul_doubleGrothCoeff_simpleReflection_mul_left {u v w : SymmInf} {i : ℕ}
    (h : coxeterLength (simpleReflection i * u) < coxeterLength u) :
    (yCoeff R i - yCoeff R (i + 1)) * doubleGrothCoeff R (simpleReflection i * u) v w =
      -(1 + betaCoeff R * yCoeff R i) * doubleGrothCoeff R u v w +
        (1 + betaCoeff R * yCoeff R (i + 1)) *
          swapYCoeffEquiv R i (doubleGrothCoeff R u v w) := by
  rw [doubleGrothCoeff_simpleReflection_mul_left h, mul_leftDemazureY]
  ring

private lemma doubleGrothPolyBasis_repr_leftDemazureTPoly_basis {w : SymmInf} {i : ℕ}
    (hw : coxeterLength w < coxeterLength (simpleReflection i * w)) (z : SymmInf)
    [Decidable (z = simpleReflection i * w)] [Decidable (z = w)] :
    (doubleGrothPolyBasis R).repr
        (leftDemazureTPoly R i (inlSinglePolyHom R (doubleGrothendieck R z))) w =
      (if z = simpleReflection i * w then 1 else 0) +
        (if z = w then -betaCoeff R else 0) := by
  have hne_sw : simpleReflection i * w ≠ w := fun h ↦ (hw.ne' (congrArg coxeterLength h))
  rw [leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck]
  by_cases hzw : z = simpleReflection i * w
  · subst hzw
    have hdesc : coxeterLength (simpleReflection i * (simpleReflection i * w)) <
        coxeterLength (simpleReflection i * w) := by
      simpa only [← mul_assoc, simpleReflection_mul_self, one_mul] using hw
    rw [ite_eq_left hdesc, ← mul_assoc, simpleReflection_mul_self, one_mul,
      ← doubleGrothPolyBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      ite_eq_left rfl, ite_eq_right hne_sw, add_zero]
  · by_cases hz : z = w
    · subst hz
      rw [ite_eq_right (not_lt.mpr hw.le), ← doubleGrothPolyBasis_apply, map_smul,
        Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        ite_eq_right hzw, ite_eq_left rfl, zero_add]
    · rw [ite_eq_right hzw, ite_eq_right hz, add_zero]
      split_ifs with hdesc
      · have hsiz_ne : simpleReflection i * z ≠ w := fun h ↦
          hzw (by simpa only [← mul_assoc, simpleReflection_mul_self, one_mul] using
            congrArg (simpleReflection i * ·) h)
        rw [← doubleGrothPolyBasis_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hsiz_ne.symm]
      · rw [← doubleGrothPolyBasis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne (Ne.symm hz), smul_zero]

private lemma sum_ite_eq_of_notMem {s : Finset SymmInf} {f : SymmInf → DoubleGrothCoeff R}
    {a : SymmInf} [DecidableEq SymmInf] (h0 : a ∉ s → f a = 0) :
    (∑ z ∈ s, if z = a then f z else 0) = f a := by
  rw [Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · exact (h0 ha).symm

/-- **Left Demazure recurrence in $w$**: if $\ell(w) < \ell(s_i w)$, then
$c_{u, v}^{s_i w} = s_i^t(-\varpi_i(c_{u, v}^w) + c_{u, s_i v}^w)$ when $\ell(s_i v) < \ell(v)$
and $c_{u, v}^{s_i w} = s_i^t(-\varpi_i(c_{u, v}^w) - \beta c_{u, v}^w)$ otherwise. -/
theorem doubleGrothCoeff_simpleReflection_mul_upper {u v w : SymmInf} {i : ℕ}
    (hw : coxeterLength w < coxeterLength (simpleReflection i * w)) :
    doubleGrothCoeff R u v (simpleReflection i * w) =
      if coxeterLength (simpleReflection i * v) < coxeterLength v then
        swapTCoeffEquiv R i
          (-leftDemazureT R i (doubleGrothCoeff R u v w) +
            doubleGrothCoeff R u (simpleReflection i * v) w)
      else
        swapTCoeffEquiv R i
          (-leftDemazureT R i (doubleGrothCoeff R u v w) -
            betaCoeff R * doubleGrothCoeff R u v w) := by
  classical
  let _ : CommRing (DoubleGrothCoeff R) := inferInstance
  set d : DoubleGrothCoeff R := tCoeff R i - tCoeff R (i + 1)
  set F : DoubleGrothPoly R :=
    inrSinglePolyHom R (doubleGrothendieck R u) * inlSinglePolyHom R (doubleGrothendieck R v)
  set s := ((doubleGrothPolyBasis R).repr F).support
  have hnotMem : ∀ a ∉ s, doubleGrothCoeff R u v a = 0 := fun a ha ↦ by
    rw [doubleGrothCoeff_def]; exact Finsupp.notMem_support_iff.mp ha
  have hpoly : MvPolynomial.C d * leftDemazureTPoly R i F =
      ∑ z ∈ s,
        (MvPolynomial.C (d * swapTCoeffEquiv R i (doubleGrothCoeff R u v z)) *
            leftDemazureTPoly R i (inlSinglePolyHom R (doubleGrothendieck R z)) -
          MvPolynomial.C ((1 + betaCoeff R * tCoeff R i) *
              (doubleGrothCoeff R u v z - swapTCoeffEquiv R i (doubleGrothCoeff R u v z))) *
            inlSinglePolyHom R (doubleGrothendieck R z)) := by
    conv_lhs => rw [show F = ∑ z ∈ s, MvPolynomial.C (doubleGrothCoeff R u v z) *
      inlSinglePolyHom R (doubleGrothendieck R z) from
        doubleGrothendieck_mul_doubleGrothendieck_eq_sum (R := R) u v]
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ mul_leftDemazureTPoly_C_mul i _ _
  have hrepr := congrArg (fun P ↦ (doubleGrothPolyBasis R).repr P w) hpoly
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, Finsupp.smul_apply, smul_eq_mul] at hrepr
  have hrhs :
      (doubleGrothPolyBasis R).repr
          (∑ z ∈ s,
            (MvPolynomial.C (d * swapTCoeffEquiv R i (doubleGrothCoeff R u v z)) *
                leftDemazureTPoly R i (inlSinglePolyHom R (doubleGrothendieck R z)) -
              MvPolynomial.C ((1 + betaCoeff R * tCoeff R i) *
                  (doubleGrothCoeff R u v z - swapTCoeffEquiv R i (doubleGrothCoeff R u v z))) *
                inlSinglePolyHom R (doubleGrothendieck R z))) w =
        d * (swapTCoeffEquiv R i (doubleGrothCoeff R u v (simpleReflection i * w)) +
          leftDemazureT R i (doubleGrothCoeff R u v w)) := by
    rw [map_sum, finsupp_finset_sum_apply]
    have hterm : ∀ z ∈ s,
        (doubleGrothPolyBasis R).repr
            (MvPolynomial.C (d * swapTCoeffEquiv R i (doubleGrothCoeff R u v z)) *
                leftDemazureTPoly R i (inlSinglePolyHom R (doubleGrothendieck R z)) -
              MvPolynomial.C ((1 + betaCoeff R * tCoeff R i) *
                  (doubleGrothCoeff R u v z - swapTCoeffEquiv R i (doubleGrothCoeff R u v z))) *
                inlSinglePolyHom R (doubleGrothendieck R z)) w =
          (if z = simpleReflection i * w then
              d * swapTCoeffEquiv R i (doubleGrothCoeff R u v z) else 0) +
            (if z = w then
              d * swapTCoeffEquiv R i (doubleGrothCoeff R u v z) * (-betaCoeff R) -
                (1 + betaCoeff R * tCoeff R i) *
                  (doubleGrothCoeff R u v z - swapTCoeffEquiv R i (doubleGrothCoeff R u v z))
            else 0) := fun z _ ↦ by
      rw [map_sub, Finsupp.sub_apply, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
        map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        doubleGrothPolyBasis_repr_leftDemazureTPoly_basis hw z, ← doubleGrothPolyBasis_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      sum_ite_eq_of_notMem (f := fun z ↦ d * swapTCoeffEquiv R i (doubleGrothCoeff R u v z))
        (fun ha ↦ by rw [hnotMem _ ha, map_zero, mul_zero]),
      sum_ite_eq_of_notMem
        (f := fun z ↦ d * swapTCoeffEquiv R i (doubleGrothCoeff R u v z) * (-betaCoeff R) -
          (1 + betaCoeff R * tCoeff R i) *
            (doubleGrothCoeff R u v z - swapTCoeffEquiv R i (doubleGrothCoeff R u v z)))
        (fun ha ↦ by rw [hnotMem _ ha, map_zero]; ring)]
    have hld := mul_leftDemazureT (R := R) i (doubleGrothCoeff R u v w)
    change d * leftDemazureT R i (doubleGrothCoeff R u v w) = _ at hld
    linear_combination -hld
  rw [hrhs] at hrepr
  have hcancel : (doubleGrothPolyBasis R).repr (leftDemazureTPoly R i F) w =
      swapTCoeffEquiv R i (doubleGrothCoeff R u v (simpleReflection i * w)) +
        leftDemazureT R i (doubleGrothCoeff R u v w) :=
    (isRegular_tCoeff_sub (R := R) (show i ≠ i + 1 by omega)).left hrepr
  have hswap : doubleGrothCoeff R u v (simpleReflection i * w) =
      swapTCoeffEquiv R i
        (-leftDemazureT R i (doubleGrothCoeff R u v w) +
          (doubleGrothPolyBasis R).repr (leftDemazureTPoly R i F) w) := by
    have h1 : swapTCoeffEquiv R i (doubleGrothCoeff R u v (simpleReflection i * w)) =
        -leftDemazureT R i (doubleGrothCoeff R u v w) +
          (doubleGrothPolyBasis R).repr (leftDemazureTPoly R i F) w := by
      linear_combination -hcancel
    simpa only [swapTCoeffEquiv_apply_apply] using congrArg (swapTCoeffEquiv R i) h1
  rw [hswap]
  have hlhs : leftDemazureTPoly R i F =
      if coxeterLength (simpleReflection i * v) < coxeterLength v then
        inrSinglePolyHom R (doubleGrothendieck R u) *
          inlSinglePolyHom R (doubleGrothendieck R (simpleReflection i * v))
      else
        (-betaCoeff R) • F := by
    rw [leftDemazureTPoly_inrSinglePolyHom_mul,
      leftDemazureTPoly_inlSinglePolyHom_doubleGrothendieck]
    split_ifs
    · rfl
    · rw [mul_smul_comm]
  rw [hlhs]
  split_ifs
  · rw [← doubleGrothCoeff_def]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← doubleGrothCoeff_def, neg_mul,
      ← sub_eq_add_neg]

/-- Descent branch of the left Demazure recurrence in $w$: if $\ell(w) < \ell(s_i w)$ and
$\ell(s_i v) < \ell(v)$, then
$c_{u, v}^{s_i w} = s_i^t(-\varpi_i(c_{u, v}^w) + c_{u, s_i v}^w)$. -/
theorem doubleGrothCoeff_simpleReflection_mul_upper_of_lt {u v w : SymmInf} {i : ℕ}
    (hw : coxeterLength w < coxeterLength (simpleReflection i * w))
    (hv : coxeterLength (simpleReflection i * v) < coxeterLength v) :
    doubleGrothCoeff R u v (simpleReflection i * w) =
      swapTCoeffEquiv R i
        (-leftDemazureT R i (doubleGrothCoeff R u v w) +
          doubleGrothCoeff R u (simpleReflection i * v) w) := by
  rw [doubleGrothCoeff_simpleReflection_mul_upper hw, ite_eq_left hv]

/-- Ascent branch of the left Demazure recurrence in $w$: if $\ell(w) < \ell(s_i w)$ and
$\ell(v) < \ell(s_i v)$, then
$c_{u, v}^{s_i w} = s_i^t(-\varpi_i(c_{u, v}^w) - \beta c_{u, v}^w)$. -/
theorem doubleGrothCoeff_simpleReflection_mul_upper_of_gt {u v w : SymmInf} {i : ℕ}
    (hw : coxeterLength w < coxeterLength (simpleReflection i * w))
    (hv : coxeterLength v < coxeterLength (simpleReflection i * v)) :
    doubleGrothCoeff R u v (simpleReflection i * w) =
      swapTCoeffEquiv R i
        (-leftDemazureT R i (doubleGrothCoeff R u v w) -
          betaCoeff R * doubleGrothCoeff R u v w) := by
  rw [doubleGrothCoeff_simpleReflection_mul_upper hw, ite_eq_right (not_lt.mpr hv.le)]

private lemma mul_swapTCoeffEquiv_neg_leftDemazureT (i : ℕ) (c : DoubleGrothCoeff R) :
    (tCoeff R i - tCoeff R (i + 1)) * swapTCoeffEquiv R i (-leftDemazureT R i c) =
      -(1 + betaCoeff R * tCoeff R (i + 1)) * swapTCoeffEquiv R i c +
        (1 + betaCoeff R * tCoeff R i) * c := by
  let _ : CommRing (DoubleGrothCoeff R) := inferInstance
  have h := congrArg (swapTCoeffEquiv R i) (mul_leftDemazureT (R := R) i c)
  simp only [map_mul, map_sub, map_neg, map_add, map_one, swapTCoeffEquiv_tCoeff_self,
    swapTCoeffEquiv_tCoeff_succ, swapTCoeffEquiv_betaCoeff, swapTCoeffEquiv_apply_apply] at h
  rw [map_neg]
  linear_combination h

/-- Cleared-denominator descent branch of the recurrence in $w$: if $\ell(w) < \ell(s_i w)$ and
$\ell(s_i v) < \ell(v)$, then $(t_i - t_{i+1}) c_{u, v}^{s_i w} =
-(1 + \beta t_{i+1}) s_i^t(c_{u, v}^w) + (1 + \beta t_i) c_{u, v}^w +
(t_i - t_{i+1}) s_i^t(c_{u, s_i v}^w)$. -/
theorem mul_doubleGrothCoeff_simpleReflection_mul_upper_of_lt {u v w : SymmInf} {i : ℕ}
    (hw : coxeterLength w < coxeterLength (simpleReflection i * w))
    (hv : coxeterLength (simpleReflection i * v) < coxeterLength v) :
    (tCoeff R i - tCoeff R (i + 1)) * doubleGrothCoeff R u v (simpleReflection i * w) =
      -(1 + betaCoeff R * tCoeff R (i + 1)) * swapTCoeffEquiv R i (doubleGrothCoeff R u v w) +
        (1 + betaCoeff R * tCoeff R i) * doubleGrothCoeff R u v w +
        (tCoeff R i - tCoeff R (i + 1)) *
          swapTCoeffEquiv R i (doubleGrothCoeff R u (simpleReflection i * v) w) := by
  rw [doubleGrothCoeff_simpleReflection_mul_upper_of_lt hw hv, map_add, mul_add,
    mul_swapTCoeffEquiv_neg_leftDemazureT]

/-- Cleared-denominator ascent branch of the recurrence in $w$: if $\ell(w) < \ell(s_i w)$ and
$\ell(v) < \ell(s_i v)$, then $(t_i - t_{i+1}) c_{u, v}^{s_i w} =
-(1 + \beta t_i) s_i^t(c_{u, v}^w) + (1 + \beta t_i) c_{u, v}^w$. -/
theorem mul_doubleGrothCoeff_simpleReflection_mul_upper_of_gt {u v w : SymmInf} {i : ℕ}
    (hw : coxeterLength w < coxeterLength (simpleReflection i * w))
    (hv : coxeterLength v < coxeterLength (simpleReflection i * v)) :
    (tCoeff R i - tCoeff R (i + 1)) * doubleGrothCoeff R u v (simpleReflection i * w) =
      -(1 + betaCoeff R * tCoeff R i) * swapTCoeffEquiv R i (doubleGrothCoeff R u v w) +
        (1 + betaCoeff R * tCoeff R i) * doubleGrothCoeff R u v w := by
  let _ : CommRing (DoubleGrothCoeff R) := inferInstance
  rw [doubleGrothCoeff_simpleReflection_mul_upper_of_gt hw hv, map_sub, map_mul,
    swapTCoeffEquiv_betaCoeff, mul_sub, mul_swapTCoeffEquiv_neg_leftDemazureT]
  ring

end LeftDemazureRecurrences

/-! ### Cohomology ($\beta = 0$) specialization and skew divided differences -/

section CohomologySpecialization

variable {R : Type*} [CommRing R]

/-- Compatibility of $\mathrm{ev}_{\beta = 0} : \mathcal{B}_R \to R[t; y]$ with the left
inclusion $\iota_t : \mathcal{A}_R \to \mathcal{B}_R$. -/
@[simp, grind =] theorem betaZeroCoeffHom_inlSingleHom (c : DoubleGrothSingleCoeff R) :
    betaZeroCoeffHom R (inlSingleHom R c) =
      MvPolynomial.map MvPolynomial.C (betaZeroSingleHom R c) :=
  DFunLike.congr_fun (doubleGrothSingleCoeff_ringHom_ext
    (f := (betaZeroCoeffHom R).comp (inlSingleHom R))
    (g := (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial ℕ R)).comp (betaZeroSingleHom R))
    (by simp) (by simp) (fun j ↦ by simp [xPoly_def])) c

/-- Compatibility of $\mathrm{ev}_{\beta = 0} : \mathcal{B}_R \to R[t; y]$ with the right
inclusion $\iota_y : \mathcal{A}_R \to \mathcal{B}_R$. -/
@[simp, grind =] theorem betaZeroCoeffHom_inrSingleHom (c : DoubleGrothSingleCoeff R) :
    betaZeroCoeffHom R (inrSingleHom R c) = MvPolynomial.C (betaZeroSingleHom R c) :=
  DFunLike.congr_fun (doubleGrothSingleCoeff_ringHom_ext
    (f := (betaZeroCoeffHom R).comp (inrSingleHom R))
    (g := (MvPolynomial.C : MvPolynomial ℕ R →+* DoublePoly R).comp (betaZeroSingleHom R))
    (by simp) (by simp) (fun j ↦ by simp [yPoly_def])) c

/-- Compatibility of $\mathrm{ev}_{\beta = 0} : \mathcal{B}_R[x] \to (R[t; y])[x]$ with
$\iota_t : \mathcal{A}_R[x] \to \mathcal{B}_R[x]$. -/
@[simp, grind =] theorem betaZeroPolyHom_inlSinglePolyHom (P : DoubleGrothSinglePoly R) :
    betaZeroPolyHom R (inlSinglePolyHom R P) =
      MvPolynomial.map (MvPolynomial.map MvPolynomial.C) (betaZeroSinglePolyHom R P) := by
  rw [betaZeroPolyHom_def, inlSinglePolyHom_def, betaZeroSinglePolyHom_def,
    MvPolynomial.map_map, MvPolynomial.map_map]
  exact congrArg (fun φ ↦ MvPolynomial.map φ P)
    (RingHom.ext fun c ↦ betaZeroCoeffHom_inlSingleHom c)

/-- Compatibility of $\mathrm{ev}_{\beta = 0} : \mathcal{B}_R[x] \to (R[t; y])[x]$ with
$\iota_y : \mathcal{A}_R[x] \to \mathcal{B}_R[x]$. -/
@[simp, grind =] theorem betaZeroPolyHom_inrSinglePolyHom (P : DoubleGrothSinglePoly R) :
    betaZeroPolyHom R (inrSinglePolyHom R P) =
      MvPolynomial.map MvPolynomial.C (betaZeroSinglePolyHom R P) := by
  rw [betaZeroPolyHom_def, inrSinglePolyHom_def, betaZeroSinglePolyHom_def,
    MvPolynomial.map_map, MvPolynomial.map_map]
  exact congrArg (fun φ ↦ MvPolynomial.map φ P)
    (RingHom.ext fun c ↦ betaZeroCoeffHom_inrSingleHom c)

/-- Setting $y = 0$ then $\beta = 0$ on $\mathcal{B}_R$ commutes with setting $\beta = 0$ then
$y = 0$. -/
@[simp, grind =] theorem betaZeroSingleHom_yZeroHom (c : DoubleGrothCoeff R) :
    betaZeroSingleHom R (yZeroHom R c) = evalCoeffZero R (betaZeroCoeffHom R c) :=
  DFunLike.congr_fun (doubleGrothCoeff_ringHom_ext
    (f := (betaZeroSingleHom R).comp (yZeroHom R))
    (g := (evalCoeffZero R).comp (betaZeroCoeffHom R))
    (by simp) (by simp) (by simp) (by simp)) c

/-- **Cohomology ($\beta = 0$) specialization of structure constants**:
$\mathrm{ev}_{\beta = 0}(c_{u, v}^w(t; y)) = \overline{c}_{v, u}^w(t; y) =
\partial_v^w(\mathfrak{S}_u(t; y))$ (note the convention swap: `doubleGrothCoeff R u v w` is the
coefficient of $\mathfrak{G}_w(x; t)$ in $\mathfrak{G}_u(x; y) \mathfrak{G}_v(x; t)$, whereas
`doubleSchubertCoeff R v u w` is the coefficient of $\mathfrak{S}_w(x; t)$ in
$\mathfrak{S}_v(x; t) \mathfrak{S}_u(x; y)$). -/
theorem betaZeroCoeffHom_doubleGrothCoeff (u v w : SymmInf) :
    betaZeroCoeffHom R (doubleGrothCoeff R u v w) = doubleSchubertCoeff R v u w := by
  classical
  set F := inrSinglePolyHom R (doubleGrothendieck R u) *
    inlSinglePolyHom R (doubleGrothendieck R v)
  set s := ((doubleGrothPolyBasis R).repr F).support
  have h := congrArg (betaZeroPolyHom R)
    (doubleGrothendieck_mul_doubleGrothendieck_eq_sum (R := R) u v)
  rw [map_mul, map_sum, betaZeroPolyHom_inrSinglePolyHom, betaZeroPolyHom_inlSinglePolyHom,
    betaZeroSinglePolyHom_doubleGrothendieck, betaZeroSinglePolyHom_doubleGrothendieck,
    map_doubleSchubert, mul_comm] at h
  have hrepr := congrArg (fun P ↦ (doubleSchubertBasis (MvPolynomial ℕ R)).repr P w) h
  rw [doubleSchubertBasis_repr_apply, evalDiag_divDiff_doubleSchubert_mul_map_C, map_sum] at hrepr
  have hsum :
      (∑ z ∈ s, (doubleSchubertBasis (MvPolynomial ℕ R)).repr
          (betaZeroPolyHom R (MvPolynomial.C (doubleGrothCoeff R u v z) *
            inlSinglePolyHom R (doubleGrothendieck R z)))) w =
        betaZeroCoeffHom R (doubleGrothCoeff R u v w) := by
    rw [finsupp_finset_sum_apply]
    have hterm : ∀ z ∈ s,
        (doubleSchubertBasis (MvPolynomial ℕ R)).repr
            (betaZeroPolyHom R (MvPolynomial.C (doubleGrothCoeff R u v z) *
              inlSinglePolyHom R (doubleGrothendieck R z))) w =
          if z = w then betaZeroCoeffHom R (doubleGrothCoeff R u v z) else 0 := fun z _ ↦ by
      rw [map_mul, betaZeroPolyHom_C, betaZeroPolyHom_inlSinglePolyHom,
        betaZeroSinglePolyHom_doubleGrothendieck, map_doubleSchubert,
        ← MvPolynomial.smul_eq_C_mul, ← doubleSchubertBasis_apply, map_smul,
        Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hws
    · rfl
    · have hw0 : doubleGrothCoeff R u v w = 0 := by
        rw [doubleGrothCoeff_def]; exact Finsupp.notMem_support_iff.mp hws
      rw [hw0, map_zero]
  rw [hsum] at hrepr
  exact hrepr.symm

/-- **Skew divided difference identification**: applying $\partial_v^w$ to the single Schubert
polynomial $\mathfrak{S}_u(x) = \mathrm{ev}_{y = 0}(\mathfrak{S}_u(x; y))$ recovers the
$y = 0$-specialized double Schubert structure constant $\overline{c}_{v, u}^w(x; 0)$. -/
theorem skewDivDiff_evalCoeffZero_doubleSchubert (u v w : SymmInf) :
    skewDivDiff R v w (evalCoeffZero R (doubleSchubert R u)) =
      evalCoeffZero R (doubleSchubertCoeff R v u w) := by
  rw [doubleSchubertCoeff_def, evalCoeffZero_def, map_skewDivDiff]

/-- Combined $y = 0$ and $\beta = 0$ specialization of `doubleGrothCoeff` recovers the skew divided
difference $\partial_v^w(\mathfrak{S}_u(t))$. -/
theorem betaZeroSingleHom_yZeroHom_doubleGrothCoeff (u v w : SymmInf) :
    betaZeroSingleHom R (yZeroHom R (doubleGrothCoeff R u v w)) =
      skewDivDiff R v w (evalCoeffZero R (doubleSchubert R u)) := by
  rw [betaZeroSingleHom_yZeroHom, betaZeroCoeffHom_doubleGrothCoeff,
    skewDivDiff_evalCoeffZero_doubleSchubert]

private lemma evalDiag_map_C (P : MvPolynomial ℕ R) :
    evalDiag R (MvPolynomial.map MvPolynomial.C P) = P := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ _ hp =>
    rw [map_mul, map_mul, MvPolynomial.map_X, hp, evalDiag_def, MvPolynomial.aeval_X]

/-- Coordinate of $\mathfrak{S}_u(x) \mathfrak{S}_v(x; t)$ along $\mathfrak{S}_w(x; t)$ in the
double Schubert basis `doubleSchubertBasis R`. -/
theorem doubleSchubertBasis_repr_singleSchubert_mul_doubleSchubert (u v w : SymmInf) :
    (doubleSchubertBasis R).repr
        (MvPolynomial.map MvPolynomial.C (evalCoeffZero R (doubleSchubert R u)) *
          doubleSchubert R v) w =
      evalCoeffZero R (doubleSchubertCoeff R v u w) := by
  rw [doubleSchubertBasis_repr_apply, mul_comm, evalDiag_divDiff_doubleSchubert_mul,
    ← map_skewDivDiff, evalDiag_map_C, skewDivDiff_evalCoeffZero_doubleSchubert]

/-- Expansion of the product of a single and double Schubert polynomial in `DoublePoly R`:
$\mathfrak{S}_u(x) \mathfrak{S}_v(x; t) = \sum_w \overline{c}_{v, u}^w(t; 0) \mathfrak{S}_w(x; t)$.
-/
theorem singleSchubert_mul_doubleSchubert_eq_sum (u v : SymmInf) :
    MvPolynomial.map MvPolynomial.C (evalCoeffZero R (doubleSchubert R u)) *
        doubleSchubert R v =
      ∑ w ∈ ((doubleSchubertBasis R).repr
          (MvPolynomial.map MvPolynomial.C (evalCoeffZero R (doubleSchubert R u)) *
            doubleSchubert R v)).support,
        MvPolynomial.C (evalCoeffZero R (doubleSchubertCoeff R v u w)) *
          doubleSchubert R w := by
  refine (eq_sum_evalDiag_divDiff_mul_doubleSchubert (R := R) _).trans
    (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [← doubleSchubertBasis_repr_apply,
    doubleSchubertBasis_repr_singleSchubert_mul_doubleSchubert]

end CohomologySpecialization

/-! ### Kirillov's skew divided difference positivity conjecture -/

section KirillovConjecture

/-- The triple $(u, v, w) \in S_\infty^3$ satisfies Kirillov skew positivity: every monomial
coefficient of $\partial_v^w(\mathfrak{S}_u(x)) \in \mathbb{Z}[x]$ is nonnegative. -/
def HasKirillovSkewPositivity (u v w : SymmInf) : Prop :=
  ∀ m : ℕ →₀ ℕ, 0 ≤ (skewDivDiff ℤ v w (evalCoeffZero ℤ (doubleSchubert ℤ u))).coeff m

lemma hasKirillovSkewPositivity_def (u v w : SymmInf) :
    HasKirillovSkewPositivity u v w =
      ∀ m : ℕ →₀ ℕ, 0 ≤ (skewDivDiff ℤ v w (evalCoeffZero ℤ (doubleSchubert ℤ u))).coeff m := by
  rfl

@[grind =] theorem hasKirillovSkewPositivity_iff (u v w : SymmInf) :
    HasKirillovSkewPositivity u v w ↔
      ∀ m : ℕ →₀ ℕ, 0 ≤ (skewDivDiff ℤ v w (evalCoeffZero ℤ (doubleSchubert ℤ u))).coeff m :=
  Iff.rfl

/-- **Kirillov's skew divided difference positivity conjecture**: for all $u, v, w \in S_\infty$,
every monomial coefficient of $\partial_v^w(\mathfrak{S}_u(x)) \in \mathbb{Z}[x]$ is
nonnegative. -/
def KirillovSkewPositivityConjecture : Prop :=
  ∀ u v w : SymmInf, HasKirillovSkewPositivity u v w

theorem kirillovSkewPositivityConjecture_def :
    KirillovSkewPositivityConjecture ↔ ∀ u v w : SymmInf, HasKirillovSkewPositivity u v w :=
  Iff.rfl

/-- Equivalent structure-constant formulation of `HasKirillovSkewPositivity u v w`: every monomial
coefficient of $\mathrm{ev}_{y = 0}(\overline{c}_{v, u}^w(x; y)) \in \mathbb{Z}[x]$ is
nonnegative. -/
theorem hasKirillovSkewPositivity_iff_doubleSchubertCoeff (u v w : SymmInf) :
    HasKirillovSkewPositivity u v w ↔
      ∀ m : ℕ →₀ ℕ, 0 ≤ (evalCoeffZero ℤ (doubleSchubertCoeff ℤ v u w)).coeff m := by
  rw [hasKirillovSkewPositivity_iff, skewDivDiff_evalCoeffZero_doubleSchubert]

/-- Conditional consequence of Kirillov's conjecture (under standard Lean axioms): every monomial
coefficient of $\mathrm{ev}_{y = 0}(\overline{c}_{v, u}^w(x; y))$ is nonnegative. -/
theorem coeff_evalCoeffZero_doubleSchubertCoeff_nonneg_of_kirillov
    (h : KirillovSkewPositivityConjecture) (u v w : SymmInf) (m : ℕ →₀ ℕ) :
    0 ≤ (evalCoeffZero ℤ (doubleSchubertCoeff ℤ v u w)).coeff m :=
  (hasKirillovSkewPositivity_iff_doubleSchubertCoeff u v w).mp (h u v w) m

/-- Triple-wise implication from double Schubert linear-difference positivity to Kirillov skew
positivity. -/
theorem hasKirillovSkewPositivity_of_hasDiffNonnegStructureConstant {u v w : SymmInf}
    (h : HasDiffNonnegStructureConstant v u w) : HasKirillovSkewPositivity u v w :=
  (hasKirillovSkewPositivity_iff_doubleSchubertCoeff u v w).mpr
    (coeff_evalCoeffZero_nonneg_of_mem_diffSubsemiring
      ((hasDiffNonnegStructureConstant_iff v u w).mp h))

/-- The double Schubert positivity conjecture implies Kirillov's skew divided difference positivity
conjecture. -/
theorem kirillovSkewPositivityConjecture_of_doubleSchubertPositivityConjecture
    (h : DoubleSchubertPositivityConjecture) : KirillovSkewPositivityConjecture :=
  fun u v w ↦ hasKirillovSkewPositivity_of_hasDiffNonnegStructureConstant (h v u w)

/-- Unconditional base case: Kirillov skew positivity holds whenever $\ell(w) < \ell(v)$, where
$\partial_v^w(\mathfrak{S}_u(x)) = 0$. -/
theorem hasKirillovSkewPositivity_of_length_lt {u v w : SymmInf}
    (h : coxeterLength w < coxeterLength v) : HasKirillovSkewPositivity u v w := by
  rw [hasKirillovSkewPositivity_iff, skewDivDiff_eq_zero_of_length_lt h, LinearMap.zero_apply]
  intro _; simp

/-- Unconditional base case: Kirillov skew positivity holds at $u = 1$, where
$\partial_v^w(1) = \delta_{v, w}$. -/
theorem hasKirillovSkewPositivity_one_left (v w : SymmInf) :
    HasKirillovSkewPositivity 1 v w := by
  classical
  rw [hasKirillovSkewPositivity_iff, doubleSchubert_one, map_one, skewDivDiff_apply_one]
  intro m
  split_ifs
  · rw [MvPolynomial.coeff_one]; split_ifs <;> omega
  · simp

/-- Unconditional base case: Kirillov skew positivity holds at $u = s_0$, where
$\mathfrak{S}_{s_0}(x) = x_0$. -/
theorem hasKirillovSkewPositivity_simpleReflection_zero (v w : SymmInf) :
    HasKirillovSkewPositivity (simpleReflection 0) v w := by
  rw [hasKirillovSkewPositivity_iff, doubleSchubert_simpleReflection_zero, map_sub,
    evalCoeffZero_xPoly, evalCoeffZero_yPoly, sub_zero]
  by_cases hwv : w = v
  · subst hwv
    rw [skewDivDiff_self, permAlgHom_X]
    intro m; rw [MvPolynomial.coeff_X]; split_ifs <;> omega
  · have hX0 : (MvPolynomial.X 0 : MvPolynomial ℕ ℤ) = MvPolynomial.X 0 - MvPolynomial.C 0 := by
      simp
    rw [hX0]
    by_cases hcov : ∃ q : ℕ, q ≠ 0 ∧ coxeterLength w = coxeterLength v + 1 ∧ w = v * swapPerm 0 q
    · obtain ⟨q, hq0, hlen, rfl⟩ := hcov
      rw [skewDivDiff_mul_swapPerm_apply_X_sub_C hq0 hlen (0 : ℤ),
        ite_eq_left (Nat.pos_of_ne_zero hq0)]
      intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> omega
    · push Not at hcov
      rw [skewDivDiff_apply_X_sub_C_eq_zero (0 : ℤ) hwv hcov]
      intro _; simp

end KirillovConjecture

/-! ### Non-vacuity and nontriviality witnesses -/

section Witnesses

variable {R : Type*} [CommRing R]

/-- Concrete identity witness: $c_{1, 1}^1(t; y) = 1$. -/
theorem doubleGrothCoeff_one_one_one : doubleGrothCoeff R 1 1 1 = 1 :=
  doubleGrothCoeff_one_left_self 1

/-- Over any nontrivial commutative ring $R$, $c_{1, 1}^1(t; y) \neq 0$. -/
theorem doubleGrothCoeff_one_one_one_ne_zero [Nontrivial R] :
    doubleGrothCoeff R 1 1 1 ≠ 0 := by
  rw [doubleGrothCoeff_one_one_one]; exact one_ne_zero

/-- Concrete boundary witness: $c_{s_0, 1}^1(t; y) = t_0 \ominus_\beta y_0$. -/
theorem doubleGrothCoeff_simpleReflection_zero_one_one :
    doubleGrothCoeff R (simpleReflection 0) 1 1 = tSubY R 0 0 := by
  rw [doubleGrothCoeff_one_one, doubleGrothendieck_simpleReflection_zero,
    inrSinglePolyHom_xSubTSingle, evalDiagPolyHom_xSubYGroth]

/-- Over any nontrivial commutative ring $R$, $c_{s_0, 1}^1(t; y) \neq 0$. -/
theorem doubleGrothCoeff_simpleReflection_zero_one_one_ne_zero [Nontrivial R] :
    doubleGrothCoeff R (simpleReflection 0) 1 1 ≠ 0 := by
  rw [doubleGrothCoeff_simpleReflection_zero_one_one]
  intro h
  have hz := congrArg (fun c ↦ MvPolynomial.eval (fun _ ↦ (1 : R))
    (evalCoeffZero R (betaZeroCoeffHom R c))) h
  simp at hz

/-- Concrete vanishing witness: $c_{s_0, s_0}^1(t; y) = 0$. -/
theorem doubleGrothCoeff_simpleReflection_zero_self_one :
    doubleGrothCoeff R (simpleReflection 0) (simpleReflection 0) 1 = 0 := by
  refine doubleGrothCoeff_one_right_of_ne fun h ↦ ?_
  have hl := congrArg coxeterLength h
  simp [coxeterLength_simpleReflection] at hl

/-- Concrete recurrence witness: $c_{s_0, s_0}^{s_0}(t; y) = t_1 \ominus_\beta y_0$. -/
theorem doubleGrothCoeff_simpleReflection_zero_self_self :
    doubleGrothCoeff R (simpleReflection 0) (simpleReflection 0) (simpleReflection 0) =
      tSubY R 1 0 := by
  let _ : CommRing (DoubleGrothCoeff R) := inferInstance
  have hw : coxeterLength (1 : SymmInf) < coxeterLength (simpleReflection 0 * 1) := by
    simp [coxeterLength_simpleReflection]
  have hv : coxeterLength (simpleReflection 0 * simpleReflection 0) <
      coxeterLength (simpleReflection 0) := by
    simp [coxeterLength_simpleReflection]
  have hrec := doubleGrothCoeff_simpleReflection_mul_upper_of_lt (R := R)
    (u := simpleReflection 0) hw hv
  rw [mul_one, simpleReflection_mul_self, doubleGrothCoeff_simpleReflection_zero_self_one,
    doubleGrothCoeff_simpleReflection_zero_one_one, map_zero, neg_zero, zero_add,
    swapTCoeffEquiv_tSubY_self] at hrec
  exact hrec

/-- Concrete upper-ascent witness:
$c_{s_0, 1}^{s_0}(t; y) = 1 + \beta (t_0 \ominus_\beta y_0)$. -/
theorem doubleGrothCoeff_simpleReflection_zero_one_self :
    doubleGrothCoeff R (simpleReflection 0) 1 (simpleReflection 0) =
      1 + betaCoeff R * tSubY R 0 0 := by
  let _ : CommRing (DoubleGrothCoeff R) := inferInstance
  have hw : coxeterLength (1 : SymmInf) < coxeterLength (simpleReflection 0 * 1) := by
    simp [coxeterLength_simpleReflection]
  have hmul := mul_doubleGrothCoeff_simpleReflection_mul_upper_of_gt (R := R)
    (u := simpleReflection 0) hw hw
  rw [mul_one, doubleGrothCoeff_simpleReflection_zero_one_one, swapTCoeffEquiv_tSubY_self] at hmul
  apply (isRegular_tCoeff_sub (R := R) (show (0 : ℕ) ≠ 1 by decide)).left
  dsimp only
  rw [hmul]
  refine (isUnit_one_add_beta_mul_yCoeff R 0).isRegular.right ?_
  dsimp only
  calc (-(1 + betaCoeff R * tCoeff R 0) * tSubY R 1 0 +
          (1 + betaCoeff R * tCoeff R 0) * tSubY R 0 0) * (1 + betaCoeff R * yCoeff R 0)
      = -(1 + betaCoeff R * tCoeff R 0) * (tSubY R 1 0 * (1 + betaCoeff R * yCoeff R 0)) +
          (1 + betaCoeff R * tCoeff R 0) * (tSubY R 0 0 * (1 + betaCoeff R * yCoeff R 0)) := by
        ring
    _ = -(1 + betaCoeff R * tCoeff R 0) * (tCoeff R 1 - yCoeff R 0) +
          (1 + betaCoeff R * tCoeff R 0) * (tCoeff R 0 - yCoeff R 0) := by
        rw [tSubY_mul_one_add, tSubY_mul_one_add]
    _ = (tCoeff R 0 - tCoeff R 1) * (1 + betaCoeff R * tCoeff R 0) := by ring
    _ = (tCoeff R 0 - tCoeff R 1) *
          ((1 + betaCoeff R * tSubY R 0 0) * (1 + betaCoeff R * yCoeff R 0)) := by
        rw [tSubY_def, one_add_beta_mul_fglSub_mul]
    _ = (tCoeff R 0 - tCoeff R 1) * (1 + betaCoeff R * tSubY R 0 0) *
          (1 + betaCoeff R * yCoeff R 0) := by ring

/-- Concrete nontrivial skew divided difference evaluation:
$\partial_1^{s_0}(\mathfrak{S}_{s_0}(x)) = 1$. -/
theorem skewDivDiff_int_one_simpleReflection_zero_evalCoeffZero :
    skewDivDiff ℤ 1 (simpleReflection 0)
        (evalCoeffZero ℤ (doubleSchubert ℤ (simpleReflection 0))) = 1 := by
  rw [doubleSchubert_simpleReflection_zero, map_sub, evalCoeffZero_xPoly, evalCoeffZero_yPoly,
    sub_zero, skewDivDiff_one_left, divDiff_simpleReflection, adjNatDivDiff_X_self]

/-- Concrete nontrivial diagonal skew divided difference evaluation:
$\partial_{s_0}^{s_0}(\mathfrak{S}_{s_0}(x)) = x_1$. -/
theorem skewDivDiff_int_simpleReflection_zero_self_evalCoeffZero :
    skewDivDiff ℤ (simpleReflection 0) (simpleReflection 0)
        (evalCoeffZero ℤ (doubleSchubert ℤ (simpleReflection 0))) = MvPolynomial.X 1 := by
  rw [doubleSchubert_simpleReflection_zero, map_sub, evalCoeffZero_xPoly, evalCoeffZero_yPoly,
    sub_zero, skewDivDiff_self, permAlgHom_X, simpleReflection_apply_self]

/-- Non-vacuity positive witness for `HasKirillovSkewPositivity` with nontrivial nonzero output. -/
theorem hasKirillovSkewPositivity_simpleReflection_zero_one_self :
    HasKirillovSkewPositivity (simpleReflection 0) 1 (simpleReflection 0) :=
  hasKirillovSkewPositivity_simpleReflection_zero 1 (simpleReflection 0)

/-- Negative coefficient-positivity witness on $\mathbb{Z}[x]$: $-x_0$ fails coefficient
nonnegativity. -/
theorem not_forall_coeff_nonneg_neg_X_zero :
    ¬ ∀ m : ℕ →₀ ℕ, 0 ≤ (-MvPolynomial.X 0 : MvPolynomial ℕ ℤ).coeff m := by
  intro h
  have h0 := h (Finsupp.single 0 1)
  simp at h0

/-- Sharpness witness for Kirillov skew positivity: applying $\partial_1^{s_0}$ to the
non-Schubert polynomial $x_1 \in \mathbb{Z}_{\ge 0}[x]$ yields $-1$, which fails coefficient
nonnegativity. -/
theorem not_forall_coeff_nonneg_skewDivDiff_X_one :
    ¬ ∀ m : ℕ →₀ ℕ, 0 ≤ (skewDivDiff ℤ 1 (simpleReflection 0) (MvPolynomial.X 1)).coeff m := by
  intro h
  have h0 := h 0
  rw [skewDivDiff_one_left, divDiff_simpleReflection, adjNatDivDiff_X_succ] at h0
  simp at h0

end Witnesses

end PaperLib.Combinatorics.DoubleGrothendieck
