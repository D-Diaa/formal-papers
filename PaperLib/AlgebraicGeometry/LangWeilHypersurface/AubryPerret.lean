module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.SingularPlaneCurve

/-!
# Aubry--Perret Singular Plane Curve Point-Count Bound

Formalizes the pointwise Aubry--Perret singular plane curve point-count predicate
`MvPolynomial.SatisfiesAubryPerretBound`, its symmetry invariance and comparison inequalities
against the $d^2 \sqrt{q}$ bound and the two-dimensional Cafure--Matera error function
`MvPolynomial.cafureMateraError`, (under standard Lean axioms) base-case witnesses for affine lines
($\deg(f) = 1$)
and the nonlinear parabola $X_0^2 - X_1$, (under standard Lean axioms) reducible-quadratic sharpness
counterexamples
$X_0 (X_0 - 1)$ over every finite field, the universe-polymorphic theorem
`MvPolynomial.aubryPerret_planeCurve_bound` (Aubry--Perret), and its standard consequences
including the scheme-theoretic variety formulation on `AlgebraicGeometry.affineHypersurface`.

## Main declarations

* Under standard Lean axioms, predicate, invariance, and comparison inequalities (`MvPolynomial`):
  `SatisfiesAubryPerretBound`, `satisfiesAubryPerretBound_iff`,
  `satisfiesAubryPerretBound_iff_nat_sub`, `satisfiesAubryPerretBound_rename_equiv_iff`,
  `satisfiesAubryPerretBound_renameEquiv_iff`, `satisfiesAubryPerretBound_map_ringEquiv_iff`,
  `satisfiesAubryPerretBound_mapEquiv_iff`, `satisfiesAubryPerretBound_smul_iff_of_ne_zero`,
  `satisfiesAubryPerretBound_C_mul_iff_of_ne_zero`, `satisfiesAubryPerretBound_neg_iff`,
  `aubryPerretError_le_sq_mul_sqrt`, `aubryPerretError_le_cafureMateraError`,
  `SatisfiesAubryPerretBound.abs_sub_le_sq_mul_sqrt`,
  `SatisfiesAubryPerretBound.abs_sub_le_cafureMateraError`.
* Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples (`MvPolynomial`):
  `satisfiesAubryPerretBound_of_totalDegree_eq_one`, `satisfiesAubryPerretBound_X_zero`,
  `satisfiesAubryPerretBound_X_zero_sq_sub_X_one`,
  `not_satisfiesAubryPerretBound_X_zero_mul_X_zero_sub_one`,
  `exists_nontrivial_not_satisfiesAubryPerretBound`.
* Main theorem (`MvPolynomial`): `aubryPerret_planeCurve_bound`.
* Standard corollaries:
  `MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_aubryPerret`,
  `MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_aubryPerret_nat_sub`,
  `MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_sq_mul_sqrt`,
  `MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_cafureMateraError_fin_two`,
  `AlgebraicGeometry.abs_numberOfRationalPoints_affineHypersurface_sub_card_le_aubryPerret`.
-/

@[expose] public section

universe u

/-! ### 1. standard Lean axioms Aubry--Perret predicate, invariance, comparisons, and witnesses
-/

section StandardAxiomsAubryPerret

namespace MvPolynomial

/-- A bivariate polynomial $f \in F[X_0, X_1]$ over a finite field $F$ of cardinality $q = |F|$
satisfies the **Aubry--Perret plane curve bound** if
$|N_F(f) - q| \le (d - 1)(d - 2)\sqrt{q} + (d - 1)$, where $d = \deg(f)$. -/
def SatisfiesAubryPerretBound (F : Type*) [Field F] [Fintype F]
    (f : MvPolynomial (Fin 2) F) : Prop :=
  |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
    ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
      ((f.totalDegree : ℝ) - 1)

/-- Characterization of `MvPolynomial.SatisfiesAubryPerretBound` by its explicit inequality. -/
@[simp, grind =]
theorem satisfiesAubryPerretBound_iff (F : Type*) [Field F] [Fintype F]
    (f : MvPolynomial (Fin 2) F) :
    SatisfiesAubryPerretBound F f ↔
      |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
        ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
          ((f.totalDegree : ℝ) - 1) :=
  Iff.rfl

/-- For total degree $d \ge 1$, `MvPolynomial.SatisfiesAubryPerretBound` agrees with the
natural-subtraction cast form
$((d - 1 : \mathbb{N}) : \mathbb{R}) ((d - 2 : \mathbb{N}) : \mathbb{R}) \sqrt{q} +
((d - 1 : \mathbb{N}) : \mathbb{R})$. -/
theorem satisfiesAubryPerretBound_iff_nat_sub {F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial (Fin 2) F} (hf : 1 ≤ f.totalDegree) :
    SatisfiesAubryPerretBound F f ↔
      |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
        ((f.totalDegree - 1 : ℕ) : ℝ) * ((f.totalDegree - 2 : ℕ) : ℝ) *
          Real.sqrt (Fintype.card F) + ((f.totalDegree - 1 : ℕ) : ℝ) := by
  rw [satisfiesAubryPerretBound_iff]
  have hsub1 : ((f.totalDegree - 1 : ℕ) : ℝ) = (f.totalDegree : ℝ) - 1 := by
    rw [Nat.cast_sub hf, Nat.cast_one]
  have hprod :
      ((f.totalDegree - 1 : ℕ) : ℝ) * ((f.totalDegree - 2 : ℕ) : ℝ) =
        ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) := by
    rcases eq_or_lt_of_le hf with h1 | h2
    · rw [← h1]
      norm_num
    · rw [hsub1, Nat.cast_sub h2]
      norm_num
  rw [hprod, hsub1]

/-- Renaming variables along a bijection $e : \mathrm{Fin}\, 2 \simeq \mathrm{Fin}\, 2$ preserves
`MvPolynomial.SatisfiesAubryPerretBound`. -/
theorem satisfiesAubryPerretBound_rename_equiv_iff (F : Type*) [Field F] [Fintype F]
    (e : Fin 2 ≃ Fin 2) (f : MvPolynomial (Fin 2) F) :
    SatisfiesAubryPerretBound F (rename e f) ↔ SatisfiesAubryPerretBound F f := by
  have hdeg : (rename e f).totalDegree = f.totalDegree := totalDegree_renameEquiv e f
  simp [hdeg]

/-- Applying `MvPolynomial.renameEquiv` preserves `MvPolynomial.SatisfiesAubryPerretBound`. -/
theorem satisfiesAubryPerretBound_renameEquiv_iff (F : Type*) [Field F] [Fintype F]
    (e : Fin 2 ≃ Fin 2) (f : MvPolynomial (Fin 2) F) :
    SatisfiesAubryPerretBound F (renameEquiv F e f) ↔ SatisfiesAubryPerretBound F f :=
  satisfiesAubryPerretBound_rename_equiv_iff F e f

/-- Coefficient transport along a field isomorphism $e : F \simeq+* K$ preserves
`MvPolynomial.SatisfiesAubryPerretBound`. -/
theorem satisfiesAubryPerretBound_map_ringEquiv_iff {F K : Type*} [Field F] [Field K]
    [Fintype F] [Fintype K] (e : F ≃+* K) (f : MvPolynomial (Fin 2) F) :
    SatisfiesAubryPerretBound K (MvPolynomial.map (e : F →+* K) f) ↔
      SatisfiesAubryPerretBound F f := by
  have hcard : Fintype.card K = Fintype.card F := Fintype.card_congr e.toEquiv.symm
  simp [hcard]

/-- Applying `MvPolynomial.mapEquiv` preserves `MvPolynomial.SatisfiesAubryPerretBound`. -/
theorem satisfiesAubryPerretBound_mapEquiv_iff {F K : Type*} [Field F] [Field K]
    [Fintype F] [Fintype K] (e : F ≃+* K) (f : MvPolynomial (Fin 2) F) :
    SatisfiesAubryPerretBound K (mapEquiv (Fin 2) e f) ↔ SatisfiesAubryPerretBound F f :=
  satisfiesAubryPerretBound_map_ringEquiv_iff e f

/-- Scaling by a nonzero field element preserves `MvPolynomial.SatisfiesAubryPerretBound`. -/
theorem satisfiesAubryPerretBound_smul_iff_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {c : F} (hc : c ≠ 0) (f : MvPolynomial (Fin 2) F) :
    SatisfiesAubryPerretBound F (c • f) ↔ SatisfiesAubryPerretBound F f := by
  simp [hc]

/-- Multiplying by a nonzero constant polynomial preserves
`MvPolynomial.SatisfiesAubryPerretBound`. -/
theorem satisfiesAubryPerretBound_C_mul_iff_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {c : F} (hc : c ≠ 0) (f : MvPolynomial (Fin 2) F) :
    SatisfiesAubryPerretBound F (C c * f) ↔ SatisfiesAubryPerretBound F f := by
  rw [← smul_eq_C_mul, satisfiesAubryPerretBound_smul_iff_of_ne_zero hc]

/-- Negating a polynomial preserves `MvPolynomial.SatisfiesAubryPerretBound`. -/
theorem satisfiesAubryPerretBound_neg_iff {F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial (Fin 2) F) :
    SatisfiesAubryPerretBound F (-f) ↔ SatisfiesAubryPerretBound F f := by
  simp

/-- For all integers $d \ge 1$ and $q \ge 1$,
$(d - 1)(d - 2)\sqrt{q} + (d - 1) \le d^2 \sqrt{q}$. -/
theorem aubryPerretError_le_sq_mul_sqrt {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q + ((d : ℝ) - 1) ≤
      (d : ℝ) ^ 2 * Real.sqrt q := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have hlin : (d : ℝ) - 1 ≤ ((d : ℝ) - 1) * Real.sqrt q :=
    le_mul_of_one_le_right (by linarith) hsqrt1
  have hquad : ((d : ℝ) - 1) * ((d : ℝ) - 2) + ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by nlinarith
  calc
    ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q + ((d : ℝ) - 1)
      ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q + ((d : ℝ) - 1) * Real.sqrt q := by
        linarith
    _ = (((d : ℝ) - 1) * ((d : ℝ) - 2) + ((d : ℝ) - 1)) * Real.sqrt q := by ring
    _ ≤ (d : ℝ) ^ 2 * Real.sqrt q := mul_le_mul_of_nonneg_right hquad (Real.sqrt_nonneg q)

/-- For every natural number $q$ and every degree $d \ge 1$, the Aubry--Perret error term is
bounded above by the two-dimensional Cafure--Matera error term $E_{\mathrm{CM}}(q, 2, d)$. -/
theorem aubryPerretError_le_cafureMateraError {d q : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q + ((d : ℝ) - 1) ≤
      cafureMateraError q 2 d := by
  rw [cafureMateraError_of_two_le (by norm_num)]
  have hpow0 : (q : ℝ) ^ (2 - 2) = 1 := by norm_num
  rw [hpow0, one_mul, mul_one]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrpow : (d : ℝ) ≤ (d : ℝ) ^ ((13 : ℝ) / 3) := by
    conv_lhs => rw [← Real.rpow_one (d : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hpos : (0 : ℝ) ≤ (d : ℝ) ^ ((13 : ℝ) / 3) := by positivity
  linarith

/-- Any bivariate polynomial of total degree $d \ge 1$ satisfying
`MvPolynomial.SatisfiesAubryPerretBound` satisfies $|N_F(f) - |F|| \le d^2 \sqrt{|F|}$. -/
theorem SatisfiesAubryPerretBound.abs_sub_le_sq_mul_sqrt {F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial (Fin 2) F} (hf : 1 ≤ f.totalDegree)
    (hAP : SatisfiesAubryPerretBound F f) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
      (f.totalDegree : ℝ) ^ 2 * Real.sqrt (Fintype.card F) :=
  ((satisfiesAubryPerretBound_iff F f).mp hAP).trans
    (aubryPerretError_le_sq_mul_sqrt hf (Nat.one_le_of_lt Fintype.one_lt_card))

/-- Any bivariate polynomial of total degree $d \ge 1$ satisfying
`MvPolynomial.SatisfiesAubryPerretBound` satisfies the two-dimensional Cafure--Matera bound
$|N_F(f) - |F|| \le E_{\mathrm{CM}}(|F|, 2, d)$. -/
theorem SatisfiesAubryPerretBound.abs_sub_le_cafureMateraError {F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial (Fin 2) F} (hf : 1 ≤ f.totalDegree)
    (hAP : SatisfiesAubryPerretBound F f) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
      cafureMateraError (Fintype.card F) 2 f.totalDegree :=
  ((satisfiesAubryPerretBound_iff F f).mp hAP).trans
    (aubryPerretError_le_cafureMateraError hf)

/-- **Affine Line Base Case ($d = 1$)**: over any finite field $F$, every bivariate polynomial $f$
of total degree $1$ satisfies `MvPolynomial.SatisfiesAubryPerretBound` with zero deviation. -/
theorem satisfiesAubryPerretBound_of_totalDegree_eq_one {F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial (Fin 2) F} (hf : f.totalDegree = 1) :
    SatisfiesAubryPerretBound F f := by
  rw [satisfiesAubryPerretBound_iff, affineHypersurfaceCard_of_totalDegree_eq_one hf, hf]
  simp

/-- Positive coordinate-line witness for `MvPolynomial.SatisfiesAubryPerretBound` over any finite
field $F$. -/
theorem satisfiesAubryPerretBound_X_zero (F : Type*) [Field F] [Fintype F] :
    SatisfiesAubryPerretBound F (X 0 : MvPolynomial (Fin 2) F) :=
  satisfiesAubryPerretBound_of_totalDegree_eq_one (totalDegree_X 0)

/-- **Nonlinear Parabola Base Case ($d = 2$)**: over every finite field $F$, the geometrically
irreducible parabola $X_0^2 - X_1$ satisfies `MvPolynomial.SatisfiesAubryPerretBound` with exact
rational point count $N_F(X_0^2 - X_1) = |F|$. -/
theorem satisfiesAubryPerretBound_X_zero_sq_sub_X_one (F : Type*) [Field F] [Fintype F] :
    SatisfiesAubryPerretBound F (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) F) := by
  rw [satisfiesAubryPerretBound_iff, affineHypersurfaceCard_X_zero_sq_sub_X_one,
    totalDegree_X_zero_sq_sub_X_one]
  norm_num

/-- **Reducible Quadratic Counterexample**: over every finite field $F$, the reducible degree-$2$
curve $X_0 (X_0 - 1) = 0$ (with $N_F(f) = 2 |F|$) violates
`MvPolynomial.SatisfiesAubryPerretBound` since $|2 |F| - |F|| = |F| \ge 2 > 1$, showing that
geometric irreducibility cannot be omitted. -/
theorem not_satisfiesAubryPerretBound_X_zero_mul_X_zero_sub_one (F : Type*) [Field F]
    [Fintype F] :
    ¬ SatisfiesAubryPerretBound F (X 0 * (X 0 - 1) : MvPolynomial (Fin 2) F) := by
  rw [satisfiesAubryPerretBound_iff, affineHypersurfaceCard_X_zero_mul_X_zero_sub_one,
    totalDegree_X_zero_mul_X_zero_sub_one]
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hsub :
      ((2 * Fintype.card F : ℕ) : ℝ) - (Fintype.card F : ℝ) = (Fintype.card F : ℝ) := by
    push_cast
    ring
  rw [hsub, abs_of_nonneg (Nat.cast_nonneg _)]
  norm_num
  omega

/-- Unconditional negative witness showing that `MvPolynomial.SatisfiesAubryPerretBound` is
nontrivial and fails without geometric irreducibility. -/
theorem exists_nontrivial_not_satisfiesAubryPerretBound :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (f : MvPolynomial (Fin 2) F),
      ¬ SatisfiesAubryPerretBound F f :=
  ⟨ZMod 2, inferInstance, inferInstance, X 0 * (X 0 - 1),
    not_satisfiesAubryPerretBound_X_zero_mul_X_zero_sub_one (ZMod 2)⟩

end MvPolynomial

end StandardAxiomsAubryPerret

/-! ### 2. Aubry--Perret singular plane curve point-count theorem -/

section AubryPerretTheorem

namespace MvPolynomial

/-- **Aubry--Perret Singular Plane Curve Point-Count Theorem**: for every finite field $F$ of
cardinality $q = |F|$ and every geometrically irreducible bivariate polynomial $f \in F[X_0, X_1]$
of total degree $d = \deg(f)$, the affine rational point count satisfies
$|N_F(f) - q| \le (d - 1)(d - 2)\sqrt{q} + (d - 1)$. -/
theorem aubryPerret_planeCurve_bound {F : Type u} [Field F] [Fintype F]
    {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) :
    SatisfiesAubryPerretBound F f :=
  (satisfiesAubryPerretBound_iff F f).mpr
    (abs_affineHypersurfaceCard_sub_card_le_aubryPerret_of_isAbsolutelyIrreducible hf)

end MvPolynomial

end AubryPerretTheorem

/-! ### 3. Corollaries of the Aubry--Perret singular plane curve bound -/

section AubryPerretCorollaries

namespace MvPolynomial

/-- Direct inequality form of the Aubry--Perret singular plane curve point-count bound: for every
finite field $F$ and every geometrically irreducible $f \in F[X_0, X_1]$,
$|N_F(f) - |F|| \le (\deg(f) - 1)(\deg(f) - 2)\sqrt{|F|} + (\deg(f) - 1)$. -/
theorem abs_affineHypersurfaceCard_sub_card_le_aubryPerret {F : Type u} [Field F] [Fintype F]
    {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
        ((f.totalDegree : ℝ) - 1) :=
  (satisfiesAubryPerretBound_iff F f).mp (aubryPerret_planeCurve_bound hf)

/-- Natural-subtraction cast form of the Aubry--Perret singular plane curve bound for every
geometrically irreducible $f \in F[X_0, X_1]$ over a finite field $F$. -/
theorem abs_affineHypersurfaceCard_sub_card_le_aubryPerret_nat_sub {F : Type u} [Field F]
    [Fintype F] {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
      ((f.totalDegree - 1 : ℕ) : ℝ) * ((f.totalDegree - 2 : ℕ) : ℝ) *
        Real.sqrt (Fintype.card F) + ((f.totalDegree - 1 : ℕ) : ℝ) :=
  (satisfiesAubryPerretBound_iff_nat_sub hf.totalDegree_pos).mp (aubryPerret_planeCurve_bound hf)

/-- Simplified quadratic-degree Weil bound for singular plane curves: for every finite field $F$
and every geometrically irreducible $f \in F[X_0, X_1]$ of total degree $d = \deg(f)$,
$|N_F(f) - |F|| \le d^2 \sqrt{|F|}$. -/
theorem abs_affineHypersurfaceCard_sub_card_le_sq_mul_sqrt {F : Type u} [Field F] [Fintype F]
    {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
      (f.totalDegree : ℝ) ^ 2 * Real.sqrt (Fintype.card F) :=
  (aubryPerret_planeCurve_bound hf).abs_sub_le_sq_mul_sqrt hf.totalDegree_pos

/-- Two-dimensional Cafure--Matera inequality deduced from the Aubry--Perret singular plane curve
bound: for every finite field $F$ and every geometrically irreducible $f \in F[X_0, X_1]$,
$|N_F(f) - |F|| \le E_{\mathrm{CM}}(|F|, 2, \deg(f))$. -/
theorem abs_affineHypersurfaceCard_sub_card_le_cafureMateraError_fin_two {F : Type u} [Field F]
    [Fintype F] {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
      cafureMateraError (Fintype.card F) 2 f.totalDegree :=
  (aubryPerret_planeCurve_bound hf).abs_sub_le_cafureMateraError hf.totalDegree_pos

end MvPolynomial

namespace AlgebraicGeometry

/-- **Scheme-theoretic Aubry--Perret singular plane curve bound**: for every finite field $F$ and
every nonzero bivariate polynomial $f \in F[X_0, X_1]$ whose affine curve scheme
$V(f) \to \mathrm{Spec}(F)$ is a geometrically integral algebraic variety over $F$,
$||V(f)(F)| - |F|| \le (\deg(f) - 1)(\deg(f) - 2)\sqrt{|F|} + (\deg(f) - 1)$. -/
theorem abs_numberOfRationalPoints_affineHypersurface_sub_card_le_aubryPerret
    {F : Type} [Field F] [Fintype F] {f : MvPolynomial (Fin 2) F} (hf : f ≠ 0)
    (hvar : (affineHypersurface f).IsGeometricallyIntegralVarietyOver F) :
    |((affineHypersurface f ↘ Spec (.of F)).numberOfRationalPoints F : ℝ) -
        (Fintype.card F : ℝ)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
        ((f.totalDegree : ℝ) - 1) := by
  rw [affineHypersurface.numberOfRationalPoints_eq_affineHypersurfaceCard]
  exact MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_aubryPerret
    ((affineHypersurface.isGeometricallyIntegralVarietyOver_iff hf).mp hvar)

end AlgebraicGeometry

end AubryPerretCorollaries
