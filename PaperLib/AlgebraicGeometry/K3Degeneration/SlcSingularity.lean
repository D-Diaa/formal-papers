module

public import PaperLib.AlgebraicGeometry.DuVal.Basic
public import PaperLib.AlgebraicGeometry.DuVal.BlowupChart

/-!
# Semi Log Canonical Surface Singularities and Normal-Form Equations

Normal-form hypersurface equations in three variables, exact formal Jacobian singular loci via
`MvPolynomial.IsSingularAt`, Arnold cusp index arithmetic, and canonical taxonomies for
Gorenstein semi log canonical (slc) surface singularities:

1. **Normal-form hypersurface equations (`AlgebraicGeometry.K3Degeneration`)**:
   `doubleCurvePoly` ($x y$), `triplePointPoly` ($x y z$), `pinchPointPoly` ($x^2 - y^2 z$),
   `e6TildePoly` ($x^3 + y^3 + z^3 + \lambda x y z$), `e7TildePoly`
   ($z^2 - x y (x - y)(x - \lambda y)$), `e8TildePoly` ($z^2 - y (y - x^2)(y - \lambda x^2)$),
   `cuspPoly` ($x^p + y^q + z^r + x y z$), `degenerateCuspPoly` ($x^p + y^q + x y z$), and
   `doubleCuspPoly` ($x^p + x y z$).
2. **Exact Jacobian singularity loci (`MvPolynomial.IsSingularAt`)**:
   exact singular loci of `doubleCurvePoly`, `triplePointPoly`, `pinchPointPoly` (`2 ≠ 0`),
   isolated origin singularity of `e6TildePoly` (`3 ≠ 0`, `lam ^ 3 + 27 ≠ 0`), `e7TildePoly`
   (`2 ≠ 0`, `lam ≠ 0`, `lam ≠ 1`), and `e8TildePoly` (`2 ≠ 0`, `lam ≠ 0`, `lam ≠ 1`), sharpness
   at `lam = 0` (`isSingularAt_e8TildePoly_zero_param_xAxis`), and origin/axis
   singular loci of `cuspPoly`, `degenerateCuspPoly`, and `doubleCuspPoly`.
3. **Cusp index arithmetic (`IsCuspIndex`)**:
   exact equivalence between `q * r + p * r + p * q < p * q * r` (for $p, q, r \ge 2$) and
   $1/p + 1/q + 1/r < 1$ over $\mathbb{Q}$, with positive witnesses $(2,3,7), (2,4,5), (3,3,4)$
   and boundary parabolic negative witnesses $(2,3,6), (2,4,4), (3,3,3)$.
4. **Canonical taxonomies (`SimpleEllipticType`, `SlcSingularityType`)**:
   `SimpleEllipticType` (`e6Tilde`, `e7Tilde`, `e8Tilde`) with `degree` (`3, 2, 1`) and
   `simpleEllipticPoly`, and `SlcSingularityType` (smooth, normal crossings, triple point, pinch
   point, Du Val via `TauCeti.AffineDynkinType`, simple elliptic, cusp, degenerate cusp, elliptic
   Gorenstein) with `IsIsolated`, `IsLogCanonical`, `IsNormal`, and non-vacuity witnesses.

## Main declarations

* `doubleCurvePoly`, `triplePointPoly`, `pinchPointPoly`, `e6TildePoly`, `e7TildePoly`,
  `e8TildePoly`, `cuspPoly`, `degenerateCuspPoly`, `doubleCuspPoly`.
* `isSingularAt_doubleCurvePoly_iff`, `isSingularAt_triplePointPoly_iff`,
  `isSingularAt_pinchPointPoly_iff`, `isSingularAt_e6TildePoly_zero`,
  `isSingularAt_e6TildePoly_iff_eq_zero`, `isSingularAt_e7TildePoly_iff_eq_zero`,
  `isSingularAt_e8TildePoly_iff_eq_zero`, `isSingularAt_e8TildePoly_zero_param_xAxis`,
  `isSingularAt_cuspPoly_zero`,
  `isSingularAt_degenerateCuspPoly_zAxis`, `isSingularAt_doubleCuspPoly_axes`.
* `IsCuspIndex`, `isCuspIndex_iff_rat_sum_lt_one`, `isCuspIndex_witnesses`,
  `not_isCuspIndex_parabolic`.
* `SimpleEllipticType`, `SimpleEllipticType.degree`, `SimpleEllipticType.simpleEllipticPoly`,
  `SlcSingularityType`, `SlcSingularityType.IsIsolated`, `SlcSingularityType.IsLogCanonical`,
  `SlcSingularityType.IsNormal`, `exists_nontrivial_slcSingularity_witnesses`.
-/

@[expose] public section

namespace AlgebraicGeometry.K3Degeneration

open MvPolynomial

/-! ### Section 1: Normal-Form Hypersurface Equations -/

section SemiringPolys

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- Normal-form polynomial $x y \in R[x, y, z]$ of a double normal crossing curve. -/
noncomputable def doubleCurvePoly : MvPolynomial (Fin 3) R := X 0 * X 1

/-- Definitional unfolding of `doubleCurvePoly`. -/
theorem doubleCurvePoly_def : doubleCurvePoly R = X 0 * X 1 := rfl

@[simp, grind =] theorem eval_doubleCurvePoly (v : Fin 3 → R) :
    eval v (doubleCurvePoly R) = v 0 * v 1 := by simp [doubleCurvePoly_def]

variable (R) in
/-- Normal-form polynomial $x y z \in R[x, y, z]$ of a normal crossing triple point. -/
noncomputable def triplePointPoly : MvPolynomial (Fin 3) R := X 0 * X 1 * X 2

/-- Definitional unfolding of `triplePointPoly`. -/
theorem triplePointPoly_def : triplePointPoly R = X 0 * X 1 * X 2 := rfl

@[simp, grind =] theorem eval_triplePointPoly (v : Fin 3 → R) :
    eval v (triplePointPoly R) = v 0 * v 1 * v 2 := by simp [triplePointPoly_def]

/-- Normal-form polynomial $x^3 + y^3 + z^3 + \lambda x y z \in R[x, y, z]$ of a simple
elliptic $\tilde{E}_6$ singularity with modulus parameter `lam : R`. -/
noncomputable def e6TildePoly (lam : R) : MvPolynomial (Fin 3) R :=
  X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 + C lam * X 0 * X 1 * X 2

/-- Definitional unfolding of `e6TildePoly`. -/
theorem e6TildePoly_def (lam : R) :
    e6TildePoly lam = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 + C lam * X 0 * X 1 * X 2 := rfl

@[simp, grind =] theorem eval_e6TildePoly (lam : R) (v : Fin 3 → R) :
    eval v (e6TildePoly lam) = v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 + lam * v 0 * v 1 * v 2 := by
  simp [e6TildePoly_def]

variable (R) in
/-- Normal-form polynomial $x^p + y^q + z^r + x y z \in R[x, y, z]$ of an Arnold hyperbolic
cusp singularity $T_{p, q, r}$. -/
noncomputable def cuspPoly (p q r : ℕ) : MvPolynomial (Fin 3) R :=
  X 0 ^ p + X 1 ^ q + X 2 ^ r + X 0 * X 1 * X 2

/-- Definitional unfolding of `cuspPoly`. -/
theorem cuspPoly_def (p q r : ℕ) :
    cuspPoly R p q r = X 0 ^ p + X 1 ^ q + X 2 ^ r + X 0 * X 1 * X 2 := rfl

@[simp, grind =] theorem eval_cuspPoly (p q r : ℕ) (v : Fin 3 → R) :
    eval v (cuspPoly R p q r) = v 0 ^ p + v 1 ^ q + v 2 ^ r + v 0 * v 1 * v 2 := by
  simp [cuspPoly_def]

variable (R) in
/-- Normal-form polynomial $x^p + y^q + x y z \in R[x, y, z]$ of a degenerate cusp
singularity along the $z$-axis. -/
noncomputable def degenerateCuspPoly (p q : ℕ) : MvPolynomial (Fin 3) R :=
  X 0 ^ p + X 1 ^ q + X 0 * X 1 * X 2

/-- Definitional unfolding of `degenerateCuspPoly`. -/
theorem degenerateCuspPoly_def (p q : ℕ) :
    degenerateCuspPoly R p q = X 0 ^ p + X 1 ^ q + X 0 * X 1 * X 2 := rfl

@[simp, grind =] theorem eval_degenerateCuspPoly (p q : ℕ) (v : Fin 3 → R) :
    eval v (degenerateCuspPoly R p q) = v 0 ^ p + v 1 ^ q + v 0 * v 1 * v 2 := by
  simp [degenerateCuspPoly_def]

variable (R) in
/-- Normal-form polynomial $x^p + x y z \in R[x, y, z]$ of a doubly degenerate cusp
singularity singular along both the $y$-axis and the $z$-axis. -/
noncomputable def doubleCuspPoly (p : ℕ) : MvPolynomial (Fin 3) R :=
  X 0 ^ p + X 0 * X 1 * X 2

/-- Definitional unfolding of `doubleCuspPoly`. -/
theorem doubleCuspPoly_def (p : ℕ) : doubleCuspPoly R p = X 0 ^ p + X 0 * X 1 * X 2 := rfl

@[simp, grind =] theorem eval_doubleCuspPoly (p : ℕ) (v : Fin 3 → R) :
    eval v (doubleCuspPoly R p) = v 0 ^ p + v 0 * v 1 * v 2 := by simp [doubleCuspPoly_def]

end SemiringPolys

section RingPolys

variable {R : Type*} [CommRing R]

variable (R) in
/-- Normal-form polynomial $x^2 - y^2 z \in R[x, y, z]$ of a Whitney pinch point (umbrella). -/
noncomputable def pinchPointPoly : MvPolynomial (Fin 3) R := X 0 ^ 2 - X 1 ^ 2 * X 2

/-- Definitional unfolding of `pinchPointPoly`. -/
theorem pinchPointPoly_def : pinchPointPoly R = X 0 ^ 2 - X 1 ^ 2 * X 2 := rfl

@[simp, grind =] theorem eval_pinchPointPoly (v : Fin 3 → R) :
    eval v (pinchPointPoly R) = v 0 ^ 2 - v 1 ^ 2 * v 2 := by simp [pinchPointPoly_def]

/-- Normal-form polynomial $z^2 - x y (x - y) (x - \lambda y) \in R[x, y, z]$ of a simple
elliptic $\tilde{E}_7$ singularity with cross-ratio parameter `lam : R`. -/
noncomputable def e7TildePoly (lam : R) : MvPolynomial (Fin 3) R :=
  X 2 ^ 2 - X 0 * X 1 * (X 0 - X 1) * (X 0 - C lam * X 1)

/-- Definitional unfolding of `e7TildePoly`. -/
theorem e7TildePoly_def (lam : R) :
    e7TildePoly lam = X 2 ^ 2 - X 0 * X 1 * (X 0 - X 1) * (X 0 - C lam * X 1) := rfl

@[simp, grind =] theorem eval_e7TildePoly (lam : R) (v : Fin 3 → R) :
    eval v (e7TildePoly lam) = v 2 ^ 2 - v 0 * v 1 * (v 0 - v 1) * (v 0 - lam * v 1) := by
  simp [e7TildePoly_def]

/-- Normal-form polynomial $z^2 - y (y - x^2) (y - \lambda x^2) \in R[x, y, z]$ of a simple
elliptic $\tilde{E}_8$ singularity with parameter `lam : R`. -/
noncomputable def e8TildePoly (lam : R) : MvPolynomial (Fin 3) R :=
  X 2 ^ 2 - X 1 * (X 1 - X 0 ^ 2) * (X 1 - C lam * X 0 ^ 2)

/-- Definitional unfolding of `e8TildePoly`. -/
theorem e8TildePoly_def (lam : R) :
    e8TildePoly lam = X 2 ^ 2 - X 1 * (X 1 - X 0 ^ 2) * (X 1 - C lam * X 0 ^ 2) := rfl

@[simp, grind =] theorem eval_e8TildePoly (lam : R) (v : Fin 3 → R) :
    eval v (e8TildePoly lam) = v 2 ^ 2 - v 1 * (v 1 - v 0 ^ 2) * (v 1 - lam * v 0 ^ 2) := by
  simp [e8TildePoly_def]

end RingPolys

/-! ### Section 2: Formal Partial Derivatives and Exact Singular Loci -/

section SingularLoci

private lemma pderiv_doubleCurvePoly {R : Type*} [CommSemiring R] :
    pderiv (0 : Fin 3) (doubleCurvePoly R) = X 1 ∧
      pderiv (1 : Fin 3) (doubleCurvePoly R) = X 0 ∧
      pderiv (2 : Fin 3) (doubleCurvePoly R) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [doubleCurvePoly_def]

private lemma pderiv_triplePointPoly {R : Type*} [CommSemiring R] :
    pderiv (0 : Fin 3) (triplePointPoly R) = X 1 * X 2 ∧
      pderiv (1 : Fin 3) (triplePointPoly R) = X 0 * X 2 ∧
      pderiv (2 : Fin 3) (triplePointPoly R) = X 0 * X 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [triplePointPoly_def] <;> ring

private lemma pderiv_pinchPointPoly {R : Type*} [CommRing R] :
    pderiv (0 : Fin 3) (pinchPointPoly R) = 2 * X 0 ∧
      pderiv (1 : Fin 3) (pinchPointPoly R) = -(2 * X 1 * X 2) ∧
      pderiv (2 : Fin 3) (pinchPointPoly R) = -(X 1 ^ 2) := by
  refine ⟨by simp [pinchPointPoly_def], by simp [pinchPointPoly_def]; ring,
    by simp [pinchPointPoly_def]⟩

private lemma pderiv_e6TildePoly {R : Type*} [CommSemiring R] (lam : R) :
    pderiv (0 : Fin 3) (e6TildePoly lam) = 3 * X 0 ^ 2 + C lam * X 1 * X 2 ∧
      pderiv (1 : Fin 3) (e6TildePoly lam) = 3 * X 1 ^ 2 + C lam * X 0 * X 2 ∧
      pderiv (2 : Fin 3) (e6TildePoly lam) = 3 * X 2 ^ 2 + C lam * X 0 * X 1 := by
  refine ⟨by simp [e6TildePoly_def]; ring, by simp [e6TildePoly_def]; ring,
    by simp [e6TildePoly_def]⟩

private lemma pderiv_e7TildePoly {R : Type*} [CommRing R] (lam : R) :
    pderiv (0 : Fin 3) (e7TildePoly lam) =
        -(X 1 * (X 0 - X 1) * (X 0 - C lam * X 1) +
          X 0 * X 1 * (X 0 - C lam * X 1) + X 0 * X 1 * (X 0 - X 1)) ∧
      pderiv (1 : Fin 3) (e7TildePoly lam) =
        -(X 0 * (X 0 - X 1) * (X 0 - C lam * X 1) -
          X 0 * X 1 * (X 0 - C lam * X 1) - C lam * X 0 * X 1 * (X 0 - X 1)) ∧
      pderiv (2 : Fin 3) (e7TildePoly lam) = 2 * X 2 := by
  refine ⟨by simp [e7TildePoly_def]; ring, by simp [e7TildePoly_def]; ring,
    by simp [e7TildePoly_def]⟩

private lemma pderiv_e8TildePoly {R : Type*} [CommRing R] (lam : R) :
    pderiv (0 : Fin 3) (e8TildePoly lam) =
        2 * X 0 * X 1 * ((X 1 - C lam * X 0 ^ 2) + C lam * (X 1 - X 0 ^ 2)) ∧
      pderiv (1 : Fin 3) (e8TildePoly lam) =
        -((X 1 - X 0 ^ 2) * (X 1 - C lam * X 0 ^ 2) +
          X 1 * (X 1 - C lam * X 0 ^ 2) + X 1 * (X 1 - X 0 ^ 2)) ∧
      pderiv (2 : Fin 3) (e8TildePoly lam) = 2 * X 2 := by
  refine ⟨by simp [e8TildePoly_def]; ring, by simp [e8TildePoly_def]; ring,
    by simp [e8TildePoly_def]⟩

private lemma pderiv_cuspPoly {R : Type*} [CommSemiring R] (p q r : ℕ) :
    pderiv (0 : Fin 3) (cuspPoly R p q r) =
        (p : MvPolynomial (Fin 3) R) * X 0 ^ (p - 1) + X 1 * X 2 ∧
      pderiv (1 : Fin 3) (cuspPoly R p q r) =
        (q : MvPolynomial (Fin 3) R) * X 1 ^ (q - 1) + X 0 * X 2 ∧
      pderiv (2 : Fin 3) (cuspPoly R p q r) =
        (r : MvPolynomial (Fin 3) R) * X 2 ^ (r - 1) + X 0 * X 1 := by
  refine ⟨by simp [cuspPoly_def]; ring, by simp [cuspPoly_def]; ring, by simp [cuspPoly_def]⟩

private lemma pderiv_degenerateCuspPoly {R : Type*} [CommSemiring R] (p q : ℕ) :
    pderiv (0 : Fin 3) (degenerateCuspPoly R p q) =
        (p : MvPolynomial (Fin 3) R) * X 0 ^ (p - 1) + X 1 * X 2 ∧
      pderiv (1 : Fin 3) (degenerateCuspPoly R p q) =
        (q : MvPolynomial (Fin 3) R) * X 1 ^ (q - 1) + X 0 * X 2 ∧
      pderiv (2 : Fin 3) (degenerateCuspPoly R p q) = X 0 * X 1 := by
  refine ⟨by simp [degenerateCuspPoly_def]; ring, by simp [degenerateCuspPoly_def]; ring,
    by simp [degenerateCuspPoly_def]⟩

private lemma pderiv_doubleCuspPoly {R : Type*} [CommSemiring R] (p : ℕ) :
    pderiv (0 : Fin 3) (doubleCuspPoly R p) =
        (p : MvPolynomial (Fin 3) R) * X 0 ^ (p - 1) + X 1 * X 2 ∧
      pderiv (1 : Fin 3) (doubleCuspPoly R p) = X 0 * X 2 ∧
      pderiv (2 : Fin 3) (doubleCuspPoly R p) = X 0 * X 1 := by
  refine ⟨by simp [doubleCuspPoly_def]; ring, by simp [doubleCuspPoly_def]; ring,
    by simp [doubleCuspPoly_def]⟩

/-- Over any commutative semiring `R`, the singular locus of `doubleCurvePoly R` ($x y$) consists
precisely of the $z$-axis `{v | v 0 = 0 ∧ v 1 = 0}`. -/
theorem isSingularAt_doubleCurvePoly_iff {R : Type*} [CommSemiring R] (v : Fin 3 → R) :
    (doubleCurvePoly R).IsSingularAt v ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [isSingularAt_fin3_iff, pderiv_doubleCurvePoly.1, pderiv_doubleCurvePoly.2.1,
    pderiv_doubleCurvePoly.2.2]
  simp only [eval_doubleCurvePoly, eval_X, map_zero, and_true]
  exact ⟨fun ⟨_, h1, h0⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨by simp [h0], h1, h0⟩⟩

/-- Over any commutative semiring `K` that is a domain, the singular locus of `triplePointPoly K`
($x y z$) consists precisely of the union of the three coordinate axes (at least two coordinates
vanish). -/
theorem isSingularAt_triplePointPoly_iff {K : Type*} [CommSemiring K] [IsDomain K]
    (v : Fin 3 → K) :
    (triplePointPoly K).IsSingularAt v ↔
      (v 0 = 0 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 2 = 0) ∨ (v 1 = 0 ∧ v 2 = 0) := by
  rw [isSingularAt_fin3_iff, pderiv_triplePointPoly.1, pderiv_triplePointPoly.2.1,
    pderiv_triplePointPoly.2.2]
  simp only [eval_triplePointPoly, map_mul, eval_X, mul_eq_zero]
  constructor
  · rintro ⟨_, h12, h02, h01⟩
    rcases h01 with h0 | h1
    · rcases h12 with h1' | h2'
      · exact Or.inl ⟨h0, h1'⟩
      · exact Or.inr (Or.inl ⟨h0, h2'⟩)
    · rcases h02 with h0' | h2'
      · exact Or.inl ⟨h0', h1⟩
      · exact Or.inr (Or.inr ⟨h1, h2'⟩)
  · rintro (⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩) <;> simp_all

/-- Over an integral domain `K` with `(2 : K) ≠ 0`, the singular locus of `pinchPointPoly K`
($x^2 - y^2 z$) is precisely the $z$-axis `{v | v 0 = 0 ∧ v 1 = 0}`. -/
theorem isSingularAt_pinchPointPoly_iff {K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) (v : Fin 3 → K) :
    (pinchPointPoly K).IsSingularAt v ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [isSingularAt_fin3_iff, pderiv_pinchPointPoly.1, pderiv_pinchPointPoly.2.1,
    pderiv_pinchPointPoly.2.2]
  simp only [eval_pinchPointPoly, map_neg, map_mul, map_ofNat, map_pow, eval_X, neg_eq_zero]
  refine ⟨fun ⟨_, h0, _, h2p⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
  exact ⟨(mul_eq_zero.mp h0).resolve_left h2, eq_zero_of_pow_eq_zero h2p⟩

/-- For every modulus parameter `lam`, `e6TildePoly lam` is singular at the origin. -/
theorem isSingularAt_e6TildePoly_zero {R : Type*} [CommSemiring R] (lam : R) :
    (e6TildePoly lam).IsSingularAt 0 := by
  rw [isSingularAt_fin3_iff, eval_e6TildePoly, (pderiv_e6TildePoly lam).1,
    (pderiv_e6TildePoly lam).2.1, (pderiv_e6TildePoly lam).2.2]
  simp

/-- Over an integral domain `K` with `(3 : K) ≠ 0` and `lam ^ 3 + 27 ≠ 0`, the origin is the
unique singular point of `e6TildePoly lam` ($x^3 + y^3 + z^3 + \lambda x y z$). -/
theorem isSingularAt_e6TildePoly_iff_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    (h3 : (3 : K) ≠ 0) {lam : K} (hlam : lam ^ 3 + 27 ≠ 0) (v : Fin 3 → K) :
    (e6TildePoly lam).IsSingularAt v ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ hv ▸ isSingularAt_e6TildePoly_zero lam⟩
  rw [isSingularAt_fin3_iff, (pderiv_e6TildePoly lam).1, (pderiv_e6TildePoly lam).2.1,
    (pderiv_e6TildePoly lam).2.2] at h
  simp only [eval_e6TildePoly, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X] at h
  rcases h with ⟨_, h0, h1, h2⟩
  have hprod : (lam ^ 3 + 27) * (v 0 * v 1 * v 2) ^ 2 = 0 := by
    have e0 : 3 * v 0 ^ 2 = -(lam * v 1 * v 2) := eq_neg_of_add_eq_zero_left h0
    have e1 : 3 * v 1 ^ 2 = -(lam * v 0 * v 2) := eq_neg_of_add_eq_zero_left h1
    have e2 : 3 * v 2 ^ 2 = -(lam * v 0 * v 1) := eq_neg_of_add_eq_zero_left h2
    have hmul : (3 * v 0 ^ 2) * (3 * v 1 ^ 2) * (3 * v 2 ^ 2) =
        (-(lam * v 1 * v 2)) * (-(lam * v 0 * v 2)) * (-(lam * v 0 * v 1)) := by rw [e0, e1, e2]
    linear_combination hmul
  have hv_prod : v 0 * v 1 * v 2 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hprod).resolve_left hlam)
  have hall : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    rcases mul_eq_zero.mp hv_prod with h01 | hv2
    · rcases mul_eq_zero.mp h01 with hv0 | hv1
      · simp only [hv0, mul_zero, zero_mul, add_zero] at h1 h2
        exact ⟨hv0, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left h3),
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left h3)⟩
      · simp only [hv1, mul_zero, zero_mul, add_zero] at h0 h2
        exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left h3), hv1,
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left h3)⟩
    · simp only [hv2, mul_zero, add_zero] at h0 h1
      exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left h3),
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left h3), hv2⟩
  funext i; fin_cases i
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2

/-- Over an integral domain `K` with `(2 : K) ≠ 0`, `lam ≠ 0`, and `lam ≠ 1`, the origin is the
unique singular point of `e7TildePoly lam` ($z^2 - x y (x - y)(x - \lambda y)$). -/
theorem isSingularAt_e7TildePoly_iff_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) {lam : K} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (v : Fin 3 → K) :
    (e7TildePoly lam).IsSingularAt v ↔ v = 0 := by
  rw [isSingularAt_fin3_iff, (pderiv_e7TildePoly lam).1, (pderiv_e7TildePoly lam).2.1,
    (pderiv_e7TildePoly lam).2.2]
  simp only [eval_e7TildePoly, map_neg, map_add, map_sub, map_mul, map_ofNat,
    eval_C, eval_X, neg_eq_zero]
  refine ⟨fun ⟨hf, h0, h1, h2p⟩ ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hv2 : v 2 = 0 := (mul_eq_zero.mp h2p).resolve_left h2
  rw [hv2, zero_pow (by norm_num), zero_sub, neg_eq_zero] at hf
  have hxy : v 0 = 0 ∧ v 1 = 0 := by
    rcases mul_eq_zero.mp hf with h01 | hlam_fac
    · rcases mul_eq_zero.mp h01 with h01' | hsub
      · rcases mul_eq_zero.mp h01' with hx | hy
        · rw [hx] at h0
          have hy3 : lam * v 1 ^ 3 = 0 := by linear_combination h0
          exact ⟨hx, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy3).resolve_left hlam0)⟩
        · rw [hy] at h1
          have hx3 : v 0 ^ 3 = 0 := by linear_combination h1
          exact ⟨eq_zero_of_pow_eq_zero hx3, hy⟩
      · have hxeq : v 0 = v 1 := sub_eq_zero.mp hsub
        rw [hxeq] at h0
        have hy3 : (1 - lam) * v 1 ^ 3 = 0 := by linear_combination h0
        have hy : v 1 = 0 :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy3).resolve_left (sub_ne_zero.mpr hlam1.symm))
        exact ⟨hxeq.trans hy, hy⟩
    · have hxeq : v 0 = lam * v 1 := sub_eq_zero.mp hlam_fac
      rw [hxeq] at h0
      have hy3 : lam * (lam - 1) * v 1 ^ 3 = 0 := by linear_combination h0
      have hc : lam * (lam - 1) ≠ 0 := mul_ne_zero hlam0 (sub_ne_zero.mpr hlam1)
      have hy : v 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy3).resolve_left hc)
      exact ⟨by simp [hxeq, hy], hy⟩
  funext i; fin_cases i
  · exact hxy.1
  · exact hxy.2
  · exact hv2

/-- Over an integral domain `K` with `(2 : K) ≠ 0`, `lam ≠ 0`, and `lam ≠ 1`, the origin is the
unique singular point of `e8TildePoly lam` ($z^2 - y (y - x^2)(y - \lambda x^2)$). -/
theorem isSingularAt_e8TildePoly_iff_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) {lam : K} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (v : Fin 3 → K) :
    (e8TildePoly lam).IsSingularAt v ↔ v = 0 := by
  rw [isSingularAt_fin3_iff, (pderiv_e8TildePoly lam).1, (pderiv_e8TildePoly lam).2.1,
    (pderiv_e8TildePoly lam).2.2]
  simp only [eval_e8TildePoly, map_neg, map_add, map_sub, map_mul, map_ofNat, map_pow,
    eval_C, eval_X, neg_eq_zero]
  refine ⟨fun ⟨hf, _, h1, h2p⟩ ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hv2 : v 2 = 0 := (mul_eq_zero.mp h2p).resolve_left h2
  rw [hv2, zero_pow (by norm_num), zero_sub, neg_eq_zero] at hf
  have hxy : v 0 = 0 ∧ v 1 = 0 := by
    rcases mul_eq_zero.mp hf with h01 | hlam_fac
    · rcases mul_eq_zero.mp h01 with hy | hsub
      · rw [hy] at h1
        have hx4 : lam * v 0 ^ 4 = 0 := by linear_combination h1
        exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx4).resolve_left hlam0), hy⟩
      · have hyeq : v 1 = v 0 ^ 2 := sub_eq_zero.mp hsub
        rw [hyeq] at h1
        have hx4 : (1 - lam) * v 0 ^ 4 = 0 := by linear_combination h1
        have hx : v 0 = 0 :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx4).resolve_left (sub_ne_zero.mpr hlam1.symm))
        exact ⟨hx, by simp [hyeq, hx]⟩
    · have hyeq : v 1 = lam * v 0 ^ 2 := sub_eq_zero.mp hlam_fac
      rw [hyeq] at h1
      have hx4 : lam * (lam - 1) * v 0 ^ 4 = 0 := by linear_combination h1
      have hc : lam * (lam - 1) ≠ 0 := mul_ne_zero hlam0 (sub_ne_zero.mpr hlam1)
      have hx : v 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx4).resolve_left hc)
      exact ⟨hx, by simp [hyeq, hx]⟩
  funext i; fin_cases i
  · exact hxy.1
  · exact hxy.2
  · exact hv2

/-- Sharpness of `lam ≠ 0` in `isSingularAt_e8TildePoly_iff_eq_zero`: at `lam = 0`,
`e8TildePoly 0 = z^2 - y^2(y - x^2)` is singular along the entire $x$-axis `![x, 0, 0]`. -/
theorem isSingularAt_e8TildePoly_zero_param_xAxis {R : Type*} [CommRing R] (x : R) :
    (e8TildePoly (0 : R)).IsSingularAt ![x, 0, 0] := by
  rw [isSingularAt_fin3_iff, (pderiv_e8TildePoly (0 : R)).1, (pderiv_e8TildePoly (0 : R)).2.1,
    (pderiv_e8TildePoly (0 : R)).2.2]
  simp

/-- For any exponents $p, q, r \ge 2$, the Arnold cusp polynomial `cuspPoly R p q r` is singular
at the origin. -/
theorem isSingularAt_cuspPoly_zero {R : Type*} [CommSemiring R] {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (cuspPoly R p q r).IsSingularAt 0 := by
  rw [isSingularAt_fin3_iff, eval_cuspPoly, (pderiv_cuspPoly p q r).1,
    (pderiv_cuspPoly p q r).2.1, (pderiv_cuspPoly p q r).2.2]
  simp [zero_pow (by omega : p ≠ 0), zero_pow (by omega : q ≠ 0), zero_pow (by omega : r ≠ 0),
    zero_pow (by omega : p - 1 ≠ 0), zero_pow (by omega : q - 1 ≠ 0),
    zero_pow (by omega : r - 1 ≠ 0)]

/-- For any exponents $p, q \ge 2$, every point `(0, 0, z)` on the $z$-axis is a singular point of
`degenerateCuspPoly R p q` ($x^p + y^q + x y z$). -/
theorem isSingularAt_degenerateCuspPoly_zAxis {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (z : R) :
    (degenerateCuspPoly R p q).IsSingularAt ![0, 0, z] := by
  rw [isSingularAt_fin3_iff, (pderiv_degenerateCuspPoly p q).1,
    (pderiv_degenerateCuspPoly p q).2.1, (pderiv_degenerateCuspPoly p q).2.2]
  simp [zero_pow (by omega : p ≠ 0), zero_pow (by omega : q ≠ 0),
    zero_pow (by omega : p - 1 ≠ 0), zero_pow (by omega : q - 1 ≠ 0)]

/-- For any exponent $p \ge 2$, every point on the $y$-axis `(0, y, 0)` and every point on the
$z$-axis `(0, 0, z)` is a singular point of `doubleCuspPoly R p` ($x^p + x y z$). -/
theorem isSingularAt_doubleCuspPoly_axes {R : Type*} [CommSemiring R] {p : ℕ} (hp : 2 ≤ p)
    (t : R) :
    (doubleCuspPoly R p).IsSingularAt ![0, t, 0] ∧
      (doubleCuspPoly R p).IsSingularAt ![0, 0, t] := by
  constructor <;>
  · rw [isSingularAt_fin3_iff, (pderiv_doubleCuspPoly p).1, (pderiv_doubleCuspPoly p).2.1,
      (pderiv_doubleCuspPoly p).2.2]
    simp [zero_pow (by omega : p ≠ 0), zero_pow (by omega : p - 1 ≠ 0)]

end SingularLoci

/-! ### Section 3: Cusp Index Arithmetic -/

section CuspIndex

/-- A triple `(p, q, r)` of natural numbers is a valid Arnold hyperbolic cusp index if
$p, q, r \ge 2$ and $q r + p r + p q < p q r$ (equivalently $1/p + 1/q + 1/r < 1$). -/
def IsCuspIndex (p q r : ℕ) : Prop :=
  2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧ q * r + p * r + p * q < p * q * r

/-- Definitional unfolding of `IsCuspIndex`. -/
theorem isCuspIndex_def (p q r : ℕ) :
    IsCuspIndex p q r = (2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧ q * r + p * r + p * q < p * q * r) := rfl

@[simp, grind =] theorem isCuspIndex_iff (p q r : ℕ) :
    IsCuspIndex p q r ↔ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧ q * r + p * r + p * q < p * q * r := Iff.rfl

/-- Exact equivalence between `IsCuspIndex p q r` and the rational inequality
$1/p + 1/q + 1/r < 1$ alongside $p, q, r \ge 2$. -/
theorem isCuspIndex_iff_rat_sum_lt_one (p q r : ℕ) :
    IsCuspIndex p q r ↔
      2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧ (1 : ℚ) / p + 1 / q + 1 / r < 1 := by
  rw [isCuspIndex_iff]
  refine and_congr_right fun hp ↦ and_congr_right fun hq ↦ and_congr_right fun hr ↦ ?_
  have hpq : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hqq : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hrq : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have hpqr : (0 : ℚ) < (p : ℚ) * q * r := by positivity
  have hsum : (1 : ℚ) / p + 1 / q + 1 / r =
      ((q : ℚ) * r + p * r + p * q) / ((p : ℚ) * q * r) := by field_simp
  rw [hsum, div_lt_one hpqr]
  exact_mod_cast Iff.rfl

/-- Positive witnesses for `IsCuspIndex`: $(2, 3, 7)$, $(2, 4, 5)$, and $(3, 3, 4)$. -/
theorem isCuspIndex_witnesses :
    IsCuspIndex 2 3 7 ∧ IsCuspIndex 2 4 5 ∧ IsCuspIndex 3 3 4 := by simp [isCuspIndex_iff]

/-- Negative witnesses for `IsCuspIndex`: the parabolic triples $(2, 3, 6)$, $(2, 4, 4)$, and
$(3, 3, 3)$ satisfy $1/p + 1/q + 1/r = 1$ and fail `IsCuspIndex`. -/
theorem not_isCuspIndex_parabolic :
    ¬ IsCuspIndex 2 3 6 ∧ ¬ IsCuspIndex 2 4 4 ∧ ¬ IsCuspIndex 3 3 3 := by simp [isCuspIndex_iff]

end CuspIndex

/-! ### Section 4: Canonical Taxonomies of Simple Elliptic and Slc Surface Singularities -/

section Taxonomy

/-- The three hypersurface simple elliptic surface singularities (Saito's classification in
embedding dimension $3$): $\tilde{E}_6$ (degree $3$), $\tilde{E}_7$ (degree $2$), and
$\tilde{E}_8$ (degree $1$). -/
inductive SimpleEllipticType : Type
  | e6Tilde | e7Tilde | e8Tilde
  deriving DecidableEq, Repr

namespace SimpleEllipticType

/-- The degree $-E^2 \in \{1, 2, 3\}$ of the exceptional elliptic curve $E$ in the minimal
resolution: $3$ for $\tilde{E}_6$, $2$ for $\tilde{E}_7$, and $1$ for $\tilde{E}_8$. -/
def degree : SimpleEllipticType → ℕ
  | .e6Tilde => 3 | .e7Tilde => 2 | .e8Tilde => 1

/-- Definitional unfolding of `SimpleEllipticType.degree`. -/
theorem degree_def (t : SimpleEllipticType) :
    t.degree = match t with | .e6Tilde => 3 | .e7Tilde => 2 | .e8Tilde => 1 := rfl

@[simp, grind =] theorem degree_e6Tilde : e6Tilde.degree = 3 := rfl

@[simp, grind =] theorem degree_e7Tilde : e7Tilde.degree = 2 := rfl

@[simp, grind =] theorem degree_e8Tilde : e8Tilde.degree = 1 := rfl

/-- Canonical normal-form polynomial in `MvPolynomial (Fin 3) R` associated to a hypersurface
simple elliptic singularity type and modulus parameter `lam : R`. -/
noncomputable def simpleEllipticPoly {R : Type*} [CommRing R] (lam : R) :
    SimpleEllipticType → MvPolynomial (Fin 3) R
  | .e6Tilde => e6TildePoly lam | .e7Tilde => e7TildePoly lam | .e8Tilde => e8TildePoly lam

/-- Definitional unfolding of `SimpleEllipticType.simpleEllipticPoly`. -/
theorem simpleEllipticPoly_def {R : Type*} [CommRing R] (lam : R) (t : SimpleEllipticType) :
    t.simpleEllipticPoly lam =
      match t with
      | .e6Tilde => e6TildePoly lam
      | .e7Tilde => e7TildePoly lam
      | .e8Tilde => e8TildePoly lam := rfl

@[simp, grind =] theorem simpleEllipticPoly_e6Tilde {R : Type*} [CommRing R] (lam : R) :
    e6Tilde.simpleEllipticPoly lam = e6TildePoly lam := rfl

@[simp, grind =] theorem simpleEllipticPoly_e7Tilde {R : Type*} [CommRing R] (lam : R) :
    e7Tilde.simpleEllipticPoly lam = e7TildePoly lam := rfl

@[simp, grind =] theorem simpleEllipticPoly_e8Tilde {R : Type*} [CommRing R] (lam : R) :
    e8Tilde.simpleEllipticPoly lam = e8TildePoly lam := rfl

end SimpleEllipticType

/-- Canonical classification of Gorenstein semi log canonical (slc) surface singularities
(Kollár–Shepherd-Barron): smooth points, double normal crossings, triple points, pinch points,
Du Val / rational double points (`TauCeti.AffineDynkinType`), hypersurface simple elliptic
singularities, hyperbolic cusps $T_{p, q, r}$, degenerate cusps, and elliptic Gorenstein
singularities. -/
inductive SlcSingularityType : Type
  | smooth | normalCrossings | triplePoint | pinchPoint
  | duVal (t : TauCeti.AffineDynkinType)
  | simpleElliptic (t : SimpleEllipticType)
  | cusp (p q r : ℕ)
  | degenerateCusp | ellipticGorenstein
  deriving DecidableEq

namespace SlcSingularityType

/-- Whether a Gorenstein slc surface singularity type is isolated (zero-dimensional singular
locus; `smooth` has empty singular locus). -/
def IsIsolated : SlcSingularityType → Prop
  | .duVal _ | .simpleElliptic _ | .cusp _ _ _ | .ellipticGorenstein => True
  | .smooth | .normalCrossings | .triplePoint | .pinchPoint | .degenerateCusp => False

/-- Definitional unfolding of `SlcSingularityType.IsIsolated`. -/
theorem isIsolated_def (s : SlcSingularityType) :
    s.IsIsolated =
      match s with
      | .duVal _ | .simpleElliptic _ | .cusp _ _ _ | .ellipticGorenstein => True
      | .smooth | .normalCrossings | .triplePoint | .pinchPoint | .degenerateCusp => False := rfl

@[simp] theorem isIsolated_smooth : ¬ smooth.IsIsolated := id

@[simp] theorem isIsolated_normalCrossings : ¬ normalCrossings.IsIsolated := id

@[simp] theorem isIsolated_triplePoint : ¬ triplePoint.IsIsolated := id

@[simp] theorem isIsolated_pinchPoint : ¬ pinchPoint.IsIsolated := id

@[simp] theorem isIsolated_duVal (t : TauCeti.AffineDynkinType) : (duVal t).IsIsolated := trivial

@[simp] theorem isIsolated_simpleElliptic (t : SimpleEllipticType) :
    (simpleElliptic t).IsIsolated := trivial

@[simp] theorem isIsolated_cusp (p q r : ℕ) : (cusp p q r).IsIsolated := trivial

@[simp] theorem isIsolated_degenerateCusp : ¬ degenerateCusp.IsIsolated := id

@[simp] theorem isIsolated_ellipticGorenstein : ellipticGorenstein.IsIsolated := trivial

/-- Whether a Gorenstein slc surface singularity type is normal (no codimension-$1$ double
locus). -/
def IsNormal : SlcSingularityType → Prop
  | .smooth | .duVal _ | .simpleElliptic _ | .cusp _ _ _ | .ellipticGorenstein => True
  | .normalCrossings | .triplePoint | .pinchPoint | .degenerateCusp => False

/-- Definitional unfolding of `SlcSingularityType.IsNormal`. -/
theorem isNormal_def (s : SlcSingularityType) :
    s.IsNormal =
      match s with
      | .smooth | .duVal _ | .simpleElliptic _ | .cusp _ _ _ | .ellipticGorenstein => True
      | .normalCrossings | .triplePoint | .pinchPoint | .degenerateCusp => False := rfl

@[simp] theorem isNormal_smooth : smooth.IsNormal := trivial

@[simp] theorem isNormal_normalCrossings : ¬ normalCrossings.IsNormal := id

@[simp] theorem isNormal_triplePoint : ¬ triplePoint.IsNormal := id

@[simp] theorem isNormal_pinchPoint : ¬ pinchPoint.IsNormal := id

@[simp] theorem isNormal_duVal (t : TauCeti.AffineDynkinType) : (duVal t).IsNormal := trivial

@[simp] theorem isNormal_simpleElliptic (t : SimpleEllipticType) :
    (simpleElliptic t).IsNormal := trivial

@[simp] theorem isNormal_cusp (p q r : ℕ) : (cusp p q r).IsNormal := trivial

@[simp] theorem isNormal_degenerateCusp : ¬ degenerateCusp.IsNormal := id

@[simp] theorem isNormal_ellipticGorenstein : ellipticGorenstein.IsNormal := trivial

/-- Whether a Gorenstein slc surface singularity type is log canonical (normal and semi log
canonical, with valid index data for Du Val and cusp types). -/
def IsLogCanonical : SlcSingularityType → Prop
  | .smooth | .simpleElliptic _ | .ellipticGorenstein => True
  | .duVal t => t.Valid
  | .cusp p q r => IsCuspIndex p q r
  | .normalCrossings | .triplePoint | .pinchPoint | .degenerateCusp => False

/-- Definitional unfolding of `SlcSingularityType.IsLogCanonical`. -/
theorem isLogCanonical_def (s : SlcSingularityType) :
    s.IsLogCanonical =
      match s with
      | .smooth | .simpleElliptic _ | .ellipticGorenstein => True
      | .duVal t => t.Valid
      | .cusp p q r => IsCuspIndex p q r
      | .normalCrossings | .triplePoint | .pinchPoint | .degenerateCusp => False := rfl

@[simp] theorem isLogCanonical_smooth : smooth.IsLogCanonical := trivial

@[simp] theorem isLogCanonical_normalCrossings : ¬ normalCrossings.IsLogCanonical := id

@[simp] theorem isLogCanonical_triplePoint : ¬ triplePoint.IsLogCanonical := id

@[simp] theorem isLogCanonical_pinchPoint : ¬ pinchPoint.IsLogCanonical := id

@[simp, grind =] theorem isLogCanonical_duVal (t : TauCeti.AffineDynkinType) :
    (duVal t).IsLogCanonical ↔ t.Valid := Iff.rfl

@[simp] theorem isLogCanonical_simpleElliptic (t : SimpleEllipticType) :
    (simpleElliptic t).IsLogCanonical := trivial

@[simp, grind =] theorem isLogCanonical_cusp (p q r : ℕ) :
    (cusp p q r).IsLogCanonical ↔ IsCuspIndex p q r := Iff.rfl

@[simp] theorem isLogCanonical_degenerateCusp : ¬ degenerateCusp.IsLogCanonical := id

@[simp] theorem isLogCanonical_ellipticGorenstein : ellipticGorenstein.IsLogCanonical := trivial

/-- Every log canonical singularity type is normal. -/
theorem IsLogCanonical.isNormal {s : SlcSingularityType} (h : s.IsLogCanonical) : s.IsNormal := by
  cases s <;> simp_all

/-- Every isolated slc singularity type is normal. -/
theorem IsIsolated.isNormal {s : SlcSingularityType} (h : s.IsIsolated) : s.IsNormal := by
  cases s <;> simp_all

end SlcSingularityType

end Taxonomy

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `SlcSingularityType.IsIsolated`, `IsLogCanonical`,
`IsNormal`, and `MvPolynomial.IsSingularAt` over `ℚ`. -/
theorem exists_nontrivial_slcSingularity_witnesses :
    ((SlcSingularityType.duVal (.A 1)).IsIsolated ∧
      (SlcSingularityType.duVal (.A 1)).IsLogCanonical ∧
      (SlcSingularityType.duVal (.A 1)).IsNormal) ∧
    (¬ SlcSingularityType.pinchPoint.IsIsolated ∧
      ¬ SlcSingularityType.pinchPoint.IsLogCanonical ∧
      ¬ SlcSingularityType.pinchPoint.IsNormal) ∧
    ((SlcSingularityType.simpleElliptic .e7Tilde).IsIsolated ∧
      (SlcSingularityType.cusp 2 3 7).IsLogCanonical ∧
      ¬ (SlcSingularityType.cusp 2 3 6).IsLogCanonical) ∧
    ((e7TildePoly (2 : ℚ)).IsSingularAt 0 ∧
      ¬ (e7TildePoly (2 : ℚ)).IsSingularAt ![1, 0, 0]) ∧
    ((e8TildePoly (2 : ℚ)).IsSingularAt 0 ∧
      ¬ (e8TildePoly (2 : ℚ)).IsSingularAt ![1, 0, 0] ∧
      (e8TildePoly (0 : ℚ)).IsSingularAt ![1, 0, 0]) ∧
    ((e6TildePoly (0 : ℚ)).IsSingularAt 0 ∧
      ¬ (e6TildePoly (0 : ℚ)).IsSingularAt ![1, 0, 0]) := by
  refine ⟨⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩,
    ⟨by simp, by simp [isCuspIndex_iff], by simp [isCuspIndex_iff]⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_, isSingularAt_e8TildePoly_zero_param_xAxis 1⟩, ⟨?_, ?_⟩⟩
  · exact (isSingularAt_e7TildePoly_iff_eq_zero (by norm_num) (by norm_num) (by norm_num) 0).mpr rfl
  · rw [isSingularAt_e7TildePoly_iff_eq_zero (by norm_num) (by norm_num) (by norm_num)]
    intro h; simpa using congrFun h 0
  · exact (isSingularAt_e8TildePoly_iff_eq_zero (by norm_num) (by norm_num) (by norm_num) 0).mpr rfl
  · rw [isSingularAt_e8TildePoly_iff_eq_zero (by norm_num) (by norm_num) (by norm_num)]
    intro h; simpa using congrFun h 0
  · exact isSingularAt_e6TildePoly_zero (0 : ℚ)
  · rw [isSingularAt_e6TildePoly_iff_eq_zero (by norm_num) (by norm_num)]
    intro h; simpa using congrFun h 0

end Witnesses

end AlgebraicGeometry.K3Degeneration
