module

public import PaperLib.Dynamics.Polynomial.BakerDeMarco
public import PaperLib.Dynamics.Polynomial.EigensystemHeight
public import PaperLib.Dynamics.Polynomial.HomogeneousResultant

import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Kawaguchi Projective Eigensystem Canonical Heights on $\mathbb{P}^1$

This module develops the naive logarithmic Weil height `P1.absLogHeight` on the projective line
$\mathbb{P}^1(L)$, extension-valued projective evaluation `Dynamics.RatMap.evalP1Ext` of rational
morphisms $g_i \in \mathrm{Rat}_{d_i}(K)$, bivariate homogeneous Nullstellensatz cofactors for
coprime rational map pairs (`Polynomial.IsRationalMapPair.exists_homogenize_cofactor`), and
Kawaguchi's dynamical eigensystem canonical height (`NumberField.projEigensystemCanonicalHeight`)
for finite families of rational maps $g : \forall i : \iota,\, \mathrm{Rat}_{d_i}(K)$ of degrees
$d_i \ge 1$ with $\#\iota < \sum_{i \in \iota} d_i$ over any characteristic-zero
$\mathbb{Q}$-algebraic field $K$ (including number fields and $\overline{\mathbb{Q}}$).

## Main declarations

- `P1.IsAlgebraic`, `P1.absLogHeight`, `P1.absLogHeight_finite`, `P1.absLogHeight_infty`,
  `P1.absLogHeight_mkHom`: $\mathbb{Q}$-algebraicity and naive logarithmic Weil height on
  $\mathbb{P}^1(L)$.
- `Dynamics.RatMap.evalP1Ext`, `Dynamics.RatMap.map`, `Dynamics.projWordEval`: extension-valued
  projective evaluation, field-homomorphism base change on `Dynamics.RatMap`, and projective
  semigroup word evaluation.
- `Polynomial.IsRationalMapPair.exists_homogenize_cofactor`,
  `NumberField.exists_abs_absLogHeight_evalP1Ext_sub_le`: bivariate homogeneous Nullstellensatz
  cofactors and uniform projective Weil height quasi-scaling for rational morphisms of degree
  $d \ge 1$.
- `NumberField.projEigensystemHeightOp`, `NumberField.projEigensystemHeightApprox`,
  `NumberField.projEigensystemCanonicalHeight`: projective eigensystem averaging operator,
  approximants, and canonical height on $\mathbb{P}^1(L)$.
- `NumberField.tendsto_projEigensystemHeightApprox`,
  `NumberField.exists_abs_projEigensystemCanonicalHeight_sub_le`,
  `NumberField.projEigensystemCanonicalHeight_nonneg`,
  `NumberField.sum_projEigensystemCanonicalHeight_evalP1Ext`,
  `NumberField.sum_projEigensystemCanonicalHeight_projWordEval`,
  `NumberField.eq_projEigensystemCanonicalHeight_of_sum_eq_and_bdd`,
  `NumberField.existsUnique_projEigensystemCanonicalHeight`,
  `NumberField.projEigensystemCanonicalHeight_eq_zero_iff`,
  `NumberField.projEigensystemCanonicalHeight_pos_iff`: Kawaguchi's projective eigensystem
  canonical height theorem over any characteristic-zero $\mathbb{Q}$-algebraic base field $K$
  (including $\overline{\mathbb{Q}}$).
- `NumberField.projEigensystemCanonicalHeight_ofPoly_finite`,
  `NumberField.projEigensystemCanonicalHeight_ofPoly_infty`,
  `NumberField.projEigensystemCanonicalHeight_sq_invSq_eq`,
  `NumberField.projEigensystemCanonicalHeight_quadRat_pos_infty`: compatibility with polynomial
  eigensystem canonical heights via `Dynamics.RatMap.ofPoly` and concrete non-polynomial rational
  witnesses on $\mathbb{P}^1(\mathbb{Q})$ (including $(X^2 + 1) / X^2$ at $\infty$).
-/

public section

open Filter Topology Polynomial

/-! ### Part 1: Projective algebraicity, naive Weil height, and extension evaluation -/

namespace P1

section Height

variable {L M : Type*} [Field L] [CharZero L]

/-- A point $z \in \mathbb{P}^1(L)$ is algebraic over $\mathbb{Q}$ if both coordinates of its
canonical representative `P1.toVec` are algebraic over $\mathbb{Q}$. -/
@[expose]
def IsAlgebraic (z : P1 L) : Prop :=
  ∀ i : Fin 2, _root_.IsAlgebraic ℚ (z.toVec i)

/-- Unfolding formula for `P1.IsAlgebraic`. -/
lemma isAlgebraic_def (z : P1 L) :
    z.IsAlgebraic = ∀ i : Fin 2, _root_.IsAlgebraic ℚ (z.toVec i) := rfl

/-- Equivalence characterization of `P1.IsAlgebraic`. -/
lemma isAlgebraic_iff (z : P1 L) :
    z.IsAlgebraic ↔ ∀ i : Fin 2, _root_.IsAlgebraic ℚ (z.toVec i) := Iff.rfl

/-- Over any characteristic-zero field $L$, $\infty \in \mathbb{P}^1(L)$ satisfies
`P1.IsAlgebraic`. -/
@[simp] lemma isAlgebraic_infty : (P1.infty : P1 L).IsAlgebraic := by
  intro i
  fin_cases i
  · simpa using _root_.isAlgebraic_one (R := ℚ) (A := L)
  · simpa using _root_.isAlgebraic_zero (R := ℚ) (A := L)

/-- Over any characteristic-zero field $L$, an affine point $\iota(x) \in \mathbb{P}^1(L)$
satisfies `P1.IsAlgebraic` if and only if $x$ is algebraic over $\mathbb{Q}$. -/
@[simp] lemma isAlgebraic_finite_iff (x : L) :
    (P1.finite x).IsAlgebraic ↔ _root_.IsAlgebraic ℚ x := by
  refine ⟨fun h ↦ h 0, fun hx i ↦ ?_⟩
  fin_cases i
  · exact hx
  · simpa using _root_.isAlgebraic_one (R := ℚ) (A := L)

/-- Every point of $\mathbb{P}^1(L)$ is algebraic over $\mathbb{Q}$ when $L / \mathbb{Q}$ is an
algebraic field extension. -/
lemma isAlgebraic_of_isAlgebraic [Algebra.IsAlgebraic ℚ L] (z : P1 L) :
    z.IsAlgebraic :=
  fun i ↦ Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (z.toVec i)

/-- Absolute logarithmic Weil height on $\mathbb{P}^1(L)$ over a characteristic-zero field $L$,
defined as $\log H_{\mathrm{abs}}(\mathbf{v}(z))$. -/
@[expose]
noncomputable def absLogHeight (z : P1 L) : ℝ :=
  Real.log (TauCeti.absoluteProjectiveTupleHeight z.toVec)

/-- Unfolding formula for `P1.absLogHeight`. -/
lemma absLogHeight_def (z : P1 L) :
    z.absLogHeight = Real.log (TauCeti.absoluteProjectiveTupleHeight z.toVec) := rfl

/-- `P1.absLogHeight` is nonnegative for every $z \in \mathbb{P}^1(L)$. -/
lemma absLogHeight_nonneg (z : P1 L) : 0 ≤ z.absLogHeight :=
  Real.log_nonneg (TauCeti.one_le_absoluteProjectiveTupleHeight z.toVec)

/-- At $\infty \in \mathbb{P}^1(L)$, `P1.absLogHeight` vanishes. -/
@[simp] lemma absLogHeight_infty : (P1.infty : P1 L).absLogHeight = 0 := by
  have hswap : (P1.infty : P1 L).toVec = ![(0 : L), 1] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [absLogHeight_def, hswap, TauCeti.absoluteProjectiveTupleHeight_comp_equiv,
    ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight, NumberField.absMulHeight₁_zero,
    Real.log_one]

/-- On an affine point $\iota(x) \in \mathbb{P}^1(L)$, `P1.absLogHeight` coincides with
`NumberField.absLogHeight₁ x`. -/
@[simp] lemma absLogHeight_finite (x : L) :
    (P1.finite x).absLogHeight = NumberField.absLogHeight₁ x := by
  rw [absLogHeight_def, toVec_finite, NumberField.absLogHeight₁,
    TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight]

/-- `P1.absLogHeight` is invariant under field homomorphisms in characteristic zero. -/
@[simp] lemma absLogHeight_map [Field M] [CharZero M] (σ : L →+* M) (z : P1 L) :
    (P1.map σ z).absLogHeight = z.absLogHeight := by
  cases z with
  | finite x => simp
  | infty => simp

/-- For any nonzero algebraic pair $(u, v) \in L^2 \setminus \{(0, 0)\}$, the naive height of
$[u : v] \in \mathbb{P}^1(L)$ equals $\log H_{\mathrm{abs}}(u, v)$. -/
lemma absLogHeight_mkHom {u v : L} (huv : u ≠ 0 ∨ v ≠ 0)
    (hu : _root_.IsAlgebraic ℚ u) (hv : _root_.IsAlgebraic ℚ v) :
    (P1.mkHom u v).absLogHeight = Real.log (TauCeti.absoluteProjectiveTupleHeight ![u, v]) := by
  by_cases hv0 : v = 0
  · subst hv0
    have hu0 : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
    have hsmul : (![u, (0 : L)] : Fin 2 → L) = u • ![(1 : L), 0] := by
      ext i; fin_cases i <;> simp
    rw [mkHom_zero_right, absLogHeight_infty, hsmul,
      TauCeti.absoluteProjectiveTupleHeight_smul _ hu0 hu, ← toVec_infty, ← absLogHeight_def,
      absLogHeight_infty]
  · have hsmul : (![u, v] : Fin 2 → L) = v • ![u / v, (1 : L)] := by
      ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hv0]
    rw [mkHom_of_ne_zero u hv0, absLogHeight_def, toVec_finite, hsmul,
      TauCeti.absoluteProjectiveTupleHeight_smul _ hv0 hv]

end Height

end P1

namespace Polynomial

section MapRationalPair

variable {K E : Type*} [Field K] [Field E]

/-- `Polynomial.IsRationalMapPair` is preserved and reflected under any field homomorphism
$\sigma : K \to E$. -/
theorem isRationalMapPair_map_iff {d : ℕ} (σ : K →+* E) (p q : K[X]) :
    IsRationalMapPair d (p.map σ) (q.map σ) ↔ IsRationalMapPair d p q := by
  rw [isRationalMapPair_iff, isRationalMapPair_iff, Polynomial.map_ne_zero_iff σ.injective,
    Polynomial.map_ne_zero_iff σ.injective, Polynomial.natDegree_map σ, Polynomial.natDegree_map σ,
    Polynomial.isCoprime_map σ]

/-- Pushing forward a rational map pair along a field homomorphism preserves formal degree $d$. -/
lemma IsRationalMapPair.map {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) (σ : K →+* E) :
    IsRationalMapPair d (p.map σ) (q.map σ) :=
  (isRationalMapPair_map_iff σ p q).mpr h

end MapRationalPair

section BivariateCofactor

variable {K : Type*} [Field K]

private lemma homogenize_eq_mvComp_reflect {d : ℕ} {f : K[X]} (hf : f.natDegree ≤ d) :
    f.homogenize d =
      MvPolynomial.mvComp ((reflect d f).homogenize d) (MvPolynomial.X 1) (MvPolynomial.X 0) := by
  refine homogenize_eq_of_isHomogeneous
    (by
      simpa using (isHomogeneous_homogenize (n := d) (reflect d f)).mvComp
        (MvPolynomial.isHomogeneous_X K 1) (MvPolynomial.isHomogeneous_X K 0)) ?_
  rw [MvPolynomial.aeval_mvComp]
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [aeval_homogenize_eq_homComp, homComp_def]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hrev : revAt d (d - i) = i := by
    rw [revAt_le (Nat.sub_le d i)]; omega
  rw [one_pow, mul_one, Nat.add_sub_cancel, Nat.sub_sub_self hi_le, coeff_reflect, hrev]

private lemma exists_homogenize_cofactor_X_one {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) :
    ∃ A B : MvPolynomial (Fin 2) K, A.IsHomogeneous (d - 1) ∧ B.IsHomogeneous (d - 1) ∧
      A * p.homogenize d + B * q.homogenize d = MvPolynomial.X 1 ^ (d - 1 + d) := by
  have ⟨hp, hq, hres⟩ := (isRationalMapPair_iff_resultant_ne_zero hd p q).mp h
  obtain ⟨u, v, hu, hv, huv⟩ := exists_mul_add_mul_eq_C_resultant p q hp hq (Or.inl (by omega))
  have hu' : u.natDegree ≤ d - 1 := by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · exact Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hu0).mpr hu)
  have hv' : v.natDegree ≤ d - 1 := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hv0).mpr hv)
  let r := resultant p q d d
  refine ⟨MvPolynomial.C r⁻¹ * u.homogenize (d - 1),
    MvPolynomial.C r⁻¹ * v.homogenize (d - 1),
    (isHomogeneous_homogenize u).C_mul r⁻¹,
    (isHomogeneous_homogenize v).C_mul r⁻¹, ?_⟩
  have hhom := congrArg (fun g : K[X] ↦ g.homogenize (d + (d - 1))) huv
  rw [homogenize_add, homogenize_mul p u hp hu', homogenize_mul q v hq hv', homogenize_C] at hhom
  have hmul := congrArg (MvPolynomial.C r⁻¹ * ·) hhom
  rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hres, MvPolynomial.C_1, one_mul,
    Nat.add_comm d (d - 1)] at hmul
  linear_combination hmul

/-- **Bivariate homogeneous Nullstellensatz cofactors** for a coprime rational map pair $(p, q)$
of formal degree $d \ge 1$ over a field $K$: there exist homogeneous bivariate polynomials
$Q_{k, j}$ of degree $d - 1$ such that
$\sum_j Q_{k, j} (p^{\mathrm{hom}, d}, q^{\mathrm{hom}, d})_j = X_k^{2 d - 1}$ for each
$k \in \mathrm{Fin}\,2$. -/
theorem IsRationalMapPair.exists_homogenize_cofactor {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) :
    ∃ Q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K,
      (∀ a, (Q a).IsHomogeneous (d - 1)) ∧
      ∀ k : Fin 2,
        ∑ j : Fin 2, Q (k, j) * ![p.homogenize d, q.homogenize d] j =
          MvPolynomial.X k ^ (d - 1 + d) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, h1⟩ := exists_homogenize_cofactor_X_one hd h
  obtain ⟨A₀, B₀, hA₀, hB₀, h0⟩ := exists_homogenize_cofactor_X_one hd h.reflect_swap
  let A₀' := MvPolynomial.mvComp B₀ (MvPolynomial.X 1) (MvPolynomial.X 0)
  let B₀' := MvPolynomial.mvComp A₀ (MvPolynomial.X 1) (MvPolynomial.X 0)
  have hA₀' : A₀'.IsHomogeneous (d - 1) := by
    simpa using hB₀.mvComp (MvPolynomial.isHomogeneous_X K 1) (MvPolynomial.isHomogeneous_X K 0)
  have hB₀' : B₀'.IsHomogeneous (d - 1) := by
    simpa using hA₀.mvComp (MvPolynomial.isHomogeneous_X K 1) (MvPolynomial.isHomogeneous_X K 0)
  have h0' : A₀' * p.homogenize d + B₀' * q.homogenize d = MvPolynomial.X 0 ^ (d - 1 + d) := by
    have hswap := congrArg (fun P ↦ MvPolynomial.mvComp P (MvPolynomial.X 1) (MvPolynomial.X 0)) h0
    simp only [MvPolynomial.mvComp_add, MvPolynomial.mvComp_mul, MvPolynomial.mvComp_pow,
      MvPolynomial.mvComp_X_one, ← homogenize_eq_mvComp_reflect h.natDegree_right_le,
      ← homogenize_eq_mvComp_reflect h.natDegree_left_le] at hswap
    dsimp only [A₀', B₀']
    linear_combination hswap
  refine ⟨fun ⟨k, j⟩ ↦ if k = 0 then ![A₀', B₀'] j else ![A₁, B₁] j, fun ⟨k, j⟩ ↦ ?_, fun k ↦ ?_⟩
  · fin_cases k <;> fin_cases j <;> simp [hA₀', hB₀', hA₁, hB₁]
  · fin_cases k <;> simp [Fin.sum_univ_two, h0', h1]

end BivariateCofactor

end Polynomial

namespace Dynamics

section ExtensionEval

variable {K E L : Type*} [Field K] {d : ℕ}

namespace RatMap

/-- Projective evaluation $\mathbb{P}^1(L) \to \mathbb{P}^1(L)$ of a rational map
$f \in \mathrm{Rat}_d(K)$ over any field extension $L / K$. -/
@[expose]
noncomputable def evalP1Ext (L : Type*) [Field L] [Algebra K L] (f : RatMap d K) : P1 L → P1 L :=
  Quotient.liftOn f (fun pq ↦ Polynomial.evalP1 L d pq.1.1 pq.1.2) fun pq₁ _ ⟨u, hp, hq⟩ ↦ by
    funext z; rw [hp, hq, Polynomial.evalP1_C_mul d pq₁.1.1 pq₁.1.2 u.ne_zero z]

/-- Evaluating `RatMap.mkPair p q h` on $\mathbb{P}^1(L)$ agrees with
`Polynomial.evalP1 L d p q`. -/
@[simp, grind =] lemma evalP1Ext_mkPair [Field L] [Algebra K L] (p q : K[X])
    (h : IsRationalMapPair d p q) (z : P1 L) :
    (mkPair p q h).evalP1Ext L z = Polynomial.evalP1 L d p q z := rfl

/-- Over the base field $K$ itself, `RatMap.evalP1Ext K` coincides definitionally with
`RatMap.evalP1`. -/
@[simp] lemma evalP1Ext_self (f : RatMap d K) : f.evalP1Ext K = f.evalP1 := rfl

/-- Extension-valued projective evaluation commutes with `RatMap.iterate`. -/
@[simp] theorem evalP1Ext_iterate (L : Type*) [Field L] [Algebra K L] (f : RatMap d K) (n : ℕ) :
    (f.iterate n).evalP1Ext L = (f.evalP1Ext L)^[n] := by
  induction f using RatMap.induction_on with | mk p q h =>
  funext z; exact Polynomial.evalP1_iterate h n z

/-- Extension-valued projective evaluation of `RatMap.ofPoly` on an affine point $\iota(x) \in
\mathbb{P}^1(L)$ equals $\iota(\mathrm{aeval}\, x\, f)$. -/
@[simp] lemma evalP1Ext_ofPoly_finite [Field L] [Algebra K L] (f : K[X]) (hf : 1 ≤ f.natDegree)
    (x : L) :
    (ofPoly f hf).evalP1Ext L (P1.finite x) = P1.finite (Polynomial.aeval x f) := by
  rw [ofPoly_def, evalP1Ext_mkPair, Polynomial.evalP1_one_right_finite le_rfl]

/-- Extension-valued projective evaluation of `RatMap.ofPoly` fixes $\infty \in \mathbb{P}^1(L)$. -/
@[simp] lemma evalP1Ext_ofPoly_infty [Field L] [Algebra K L] (f : K[X]) (hf : 1 ≤ f.natDegree) :
    (ofPoly f hf).evalP1Ext L P1.infty = P1.infty := by
  have h1 : (1 : K[X]).coeff f.natDegree = 0 := by
    rw [Polynomial.coeff_one, ite_eq_right_iff]; omega
  rw [ofPoly_def, evalP1Ext_mkPair, Polynomial.evalP1_infty, h1, map_zero, P1.mkHom_zero_right]

/-- Functorial base change $\mathrm{Rat}_d(K) \to \mathrm{Rat}_d(E)$ along a field homomorphism
$\sigma : K \to E$. -/
@[expose]
noncomputable def map [Field E] (σ : K →+* E) (f : RatMap d K) : RatMap d E :=
  Quotient.liftOn f (fun pq ↦ mkPair (pq.1.1.map σ) (pq.1.2.map σ) (pq.2.map σ))
    fun pq₁ _ ⟨u, hp, hq⟩ ↦ (mkPair_eq_mkPair_iff _ _).mpr
      ⟨Units.map σ.toMonoidHom u,
        by rw [hp, Polynomial.map_mul, Polynomial.map_C]; rfl,
        by rw [hq, Polynomial.map_mul, Polynomial.map_C]; rfl⟩

/-- Base-changing `RatMap.mkPair p q h` along $\sigma$ applies `Polynomial.map σ` to $(p, q)$. -/
@[simp] lemma map_mkPair [Field E] (σ : K →+* E) (p q : K[X]) (h : IsRationalMapPair d p q) :
    (mkPair p q h).map σ = mkPair (p.map σ) (q.map σ) (h.map σ) := rfl

private lemma aeval_homogenize_map [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] (p : K[X]) (v : Fin 2 → L) :
    MvPolynomial.aeval v ((p.map (algebraMap K E)).homogenize d) =
      MvPolynomial.aeval v (p.homogenize d) := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, Polynomial.aeval_homogenize_eq_sum, Polynomial.aeval_homogenize_eq_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Polynomial.coeff_map, IsScalarTower.algebraMap_eq K E L, RingHom.comp_apply]

/-- In a scalar tower $K \to E \to L$, base-changing $f \in \mathrm{Rat}_d(K)$ to
$\mathrm{Rat}_d(E)$ leaves `evalP1Ext L` unchanged. -/
@[simp] lemma evalP1Ext_map [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] (f : RatMap d K) (z : P1 L) :
    (f.map (algebraMap K E)).evalP1Ext L z = f.evalP1Ext L z := by
  induction f using RatMap.induction_on with | mk p q h =>
  rw [map_mkPair, evalP1Ext_mkPair, evalP1Ext_mkPair, Polynomial.evalP1_def, Polynomial.evalP1_def,
    MvPolynomial.homEvalP1_def, MvPolynomial.homEvalP1_def, aeval_homogenize_map,
    aeval_homogenize_map]

/-- Any intermediate field $F \subseteq L$ over $K$ containing the coordinates of $\mathbf{v}(z)$
also contains the coordinates of $\mathbf{v}(f(z))$ for every $f \in \mathrm{Rat}_d(K)$. -/
lemma toVec_evalP1Ext_mem_intermediateField [Field L] [Algebra K L] (f : RatMap d K)
    (F : IntermediateField K L) {z : P1 L} (hz : ∀ j : Fin 2, z.toVec j ∈ F) (j : Fin 2) :
    (f.evalP1Ext L z).toVec j ∈ F := by
  induction f using RatMap.induction_on with | mk p q h =>
  rw [evalP1Ext_mkPair, Polynomial.evalP1_def, MvPolynomial.homEvalP1_def]
  have hmem (P : MvPolynomial (Fin 2) K) : MvPolynomial.aeval z.toVec P ∈ F := by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C]; exact F.algebraMap_mem a
    | add f₁ f₂ h₁ h₂ => rw [map_add]; exact F.add_mem h₁ h₂
    | mul_X f₁ i h₁ => rw [map_mul, MvPolynomial.aeval_X]; exact F.mul_mem h₁ (hz i)
  have hu := hmem (p.homogenize d)
  have hv := hmem (q.homogenize d)
  by_cases hv0 : MvPolynomial.aeval z.toVec (q.homogenize d) = 0
  · rw [hv0, P1.mkHom_zero_right]
    fin_cases j <;> simp [F.one_mem, F.zero_mem]
  · rw [P1.mkHom_of_ne_zero _ hv0]
    fin_cases j <;> simp [F.div_mem hu hv, F.one_mem]

/-- Over a characteristic-zero $\mathbb{Q}$-algebraic base field $K$, `RatMap.evalP1Ext` preserves
`P1.IsAlgebraic`. -/
lemma isAlgebraic_evalP1Ext [CharZero K] [Algebra.IsAlgebraic ℚ K] [Field L] [CharZero L]
    [Algebra K L] (f : RatMap d K) {z : P1 L} (hz : z.IsAlgebraic) :
    (f.evalP1Ext L z).IsAlgebraic := by
  have : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (map_ratCast (algebraMap K L) q).symm
  let F : IntermediateField K L := IntermediateField.adjoin K (Set.range z.toVec)
  have hfd : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i, rfl⟩; exact (_root_.IsAlgebraic.tower_top (K := ℚ) K (hz i)).isIntegral)
  have halgF : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.trans ℚ K F
  have hzF : ∀ i : Fin 2, z.toVec i ∈ F :=
    fun i ↦ IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
  intro j
  let e : F := ⟨(f.evalP1Ext L z).toVec j, toVec_evalP1Ext_mem_intermediateField f F hzF j⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (IsScalarTower.toAlgHom ℚ F L)

end RatMap

end ExtensionEval

section ProjWordEval

variable {ι K L : Type*} [Field K] [Field L] [Algebra K L] {d : ι → ℕ}

/-- Projective semigroup word evaluation on $\mathbb{P}^1(L)$ associated to a word
$w : \mathrm{Fin}\,n \to \iota$ in a family $g : \forall i : \iota,\, \mathrm{Rat}_{d_i}(K)$. -/
@[expose]
noncomputable def projWordEval (g : ∀ i : ι, RatMap (d i) K) :
    ∀ n : ℕ, (Fin n → ι) → P1 L → P1 L
  | 0, _, z => z
  | n + 1, w, z => (g (w 0)).evalP1Ext L (projWordEval g n (w ∘ Fin.succ) z)

@[simp, grind =] lemma projWordEval_zero (g : ∀ i : ι, RatMap (d i) K) (w : Fin 0 → ι)
    (z : P1 L) : projWordEval g 0 w z = z := rfl

@[simp, grind =] lemma projWordEval_succ (g : ∀ i : ι, RatMap (d i) K) (n : ℕ)
    (w : Fin (n + 1) → ι) (z : P1 L) :
    projWordEval g (n + 1) w z = (g (w 0)).evalP1Ext L (projWordEval g n (w ∘ Fin.succ) z) := rfl

/-- `Dynamics.projWordEval` coincides with `Dynamics.evalWord` on `List.ofFn w`. -/
lemma projWordEval_eq_evalWord_ofFn (g : ∀ i : ι, RatMap (d i) K) (n : ℕ) (w : Fin n → ι)
    (z : P1 L) :
    projWordEval g n w z = evalWord (fun i ↦ (g i).evalP1Ext L) (List.ofFn w) z := by
  induction n with
  | zero => rw [projWordEval_zero, List.ofFn_zero, evalWord_nil_apply]
  | succ n ih =>
    rw [projWordEval_succ, ih (w ∘ Fin.succ), List.ofFn_succ, evalWord_cons_apply]
    rfl

/-- Right-step unfolding of `Dynamics.projWordEval` via `Fin.snoc`. -/
lemma projWordEval_snoc (g : ∀ i : ι, RatMap (d i) K) (n : ℕ) (u : Fin n → ι) (i : ι) (z : P1 L) :
    projWordEval g (n + 1) (Fin.snoc u i) z = projWordEval g n u ((g i).evalP1Ext L z) := by
  induction n with
  | zero => simp [Fin.snoc]
  | succ m ih =>
    have h0 : Fin.snoc (α := fun _ ↦ ι) u i 0 = u 0 := by simp
    have htail : (Fin.snoc (α := fun _ ↦ ι) u i) ∘ Fin.succ =
        Fin.snoc (α := fun _ ↦ ι) (u ∘ Fin.succ) i := by
      ext k
      induction k using Fin.lastCases with
      | last =>
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
        simp only [Function.comp_apply, hlast, Fin.snoc_last]
      | cast j =>
        have hcast : j.castSucc.succ = j.succ.castSucc := (Fin.castSucc_succ j).symm
        simp only [Function.comp_apply, hcast, Fin.snoc_castSucc]
    rw [projWordEval_succ, h0, htail, ih (u ∘ Fin.succ), projWordEval_succ]

/-- Every `projWordEval` point belongs to the projective semigroup orbit of $z$. -/
lemma projWordEval_mem_semigroupOrbit (g : ∀ i : ι, RatMap (d i) K) (n : ℕ) (w : Fin n → ι)
    (z : P1 L) : projWordEval g n w z ∈ semigroupOrbit (fun i ↦ (g i).evalP1Ext L) z := by
  rw [projWordEval_eq_evalWord_ofFn]
  exact evalWord_apply_mem_semigroupOrbit (fun i ↦ (g i).evalP1Ext L) (List.ofFn w) z

/-- The projective semigroup orbit equals the union over all word lengths $n$ and words
$w : \mathrm{Fin}\,n \to \iota$ of `projWordEval g n w z`. -/
theorem semigroupOrbit_evalP1Ext_eq_iUnion (g : ∀ i : ι, RatMap (d i) K) (z : P1 L) :
    semigroupOrbit (fun i ↦ (g i).evalP1Ext L) z =
      ⋃ (n : ℕ) (w : Fin n → ι), {projWordEval g n w z} := by
  ext y
  simp only [mem_semigroupOrbit_iff, Set.mem_iUnion, Set.mem_singleton_iff]
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨l.length, l.get, ?_⟩, fun ⟨n, w, hw⟩ ↦ ⟨List.ofFn w, ?_⟩⟩
  · rw [projWordEval_eq_evalWord_ofFn, List.ofFn_get, hl]
  · rw [← projWordEval_eq_evalWord_ofFn, hw]

end ProjWordEval

end Dynamics

/-! ### Part 2: Kawaguchi projective eigensystem canonical height -/

namespace NumberField

section ProjectiveQuasiScaling

private lemma isAlgebraic_mvAeval_of_numberField {K L : Type*} [Field K] [NumberField K]
    [Field L] [CharZero L] [Algebra K L] (P : MvPolynomial (Fin 2) K) {z : P1 L}
    (hz : z.IsAlgebraic) : _root_.IsAlgebraic ℚ (MvPolynomial.aeval z.toVec P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact _root_.IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ K L)
      (Algebra.IsAlgebraic.isAlgebraic a)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hz i)

/-- Over a number field $K$, every rational map pair $(p, q)$ of formal degree $d \ge 1$ satisfies
a uniform projective Weil height quasi-scaling bound across all characteristic-zero extensions
$L / K$ and all $\mathbb{Q}$-algebraic points $z \in \mathbb{P}^1(L)$. -/
theorem exists_abs_absLogHeight_evalP1_sub_le {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : Type*} [Field L] [CharZero L] [Algebra K L] {z : P1 L},
      z.IsAlgebraic → |(Polynomial.evalP1 L d p q z).absLogHeight - d * z.absLogHeight| ≤ C := by
  obtain ⟨Q, hQ, hpq⟩ := h.exists_homogenize_cofactor hd
  let P : Fin 2 → MvPolynomial (Fin 2) K := ![p.homogenize d, q.homogenize d]
  have hP : ∀ j : Fin 2, (P j).IsHomogeneous d := fun j ↦ by
    fin_cases j <;> exact Polynomial.isHomogeneous_homogenize _
  refine ⟨mvPolyTwoSidedConst P Q, mvPolyTwoSidedConst_nonneg P Q, fun {L _ _ _ z} hz ↦ ?_⟩
  have hne : MvPolynomial.aeval z.toVec (p.homogenize d) ≠ 0 ∨
      MvPolynomial.aeval z.toVec (q.homogenize d) ≠ 0 :=
    (h.hasNoCommonProjRoot (L := L)).aeval_toVec_ne_zero z
  have heq : (Polynomial.evalP1 L d p q z).absLogHeight =
      Real.log
        (TauCeti.absoluteProjectiveTupleHeight fun j ↦ MvPolynomial.aeval z.toVec (P j)) := by
    rw [Polynomial.evalP1_def, MvPolynomial.homEvalP1_def,
      P1.absLogHeight_mkHom hne (isAlgebraic_mvAeval_of_numberField (p.homogenize d) hz)
        (isAlgebraic_mvAeval_of_numberField (q.homogenize d) hz)]
    congr 2; ext j; fin_cases j <;> rfl
  rw [heq, P1.absLogHeight_def]
  exact abs_log_absoluteProjectiveTupleHeight_aeval_sub_le hP hQ hpq (z.isAlgebraic_iff.mp hz)

/-- Over a number field $K$, every rational map $f \in \mathrm{Rat}_d(K)$ of formal degree $d \ge 1$
satisfies a uniform projective Weil height quasi-scaling bound across all characteristic-zero
extensions $L / K$. -/
theorem exists_abs_absLogHeight_evalP1Ext_sub_le_of_numberField {K : Type*} [Field K]
    [NumberField K] {d : ℕ} (hd : 1 ≤ d) (f : Dynamics.RatMap d K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : Type*} [Field L] [CharZero L] [Algebra K L] {z : P1 L},
      z.IsAlgebraic → |(f.evalP1Ext L z).absLogHeight - d * z.absLogHeight| ≤ C := by
  induction f using Dynamics.RatMap.induction_on with | mk p q h =>
  simpa only [Dynamics.RatMap.evalP1Ext_mkPair] using exists_abs_absLogHeight_evalP1_sub_le hd h

end ProjectiveQuasiScaling

section ProjectiveDefs

variable {ι K L : Type*} [Fintype ι] [Field K] [Field L] [CharZero L] [Algebra K L] {d : ι → ℕ}

omit [CharZero L] in
/-- Projective eigensystem averaging operator
$(T_g h)(z) = (\sum_{i \in \iota} d_i)^{-1} \sum_{i \in \iota} h(g_i(z))$ on functions
$h : \mathbb{P}^1(L) \to \mathbb{R}$. -/
@[expose]
noncomputable def projEigensystemHeightOp (g : ∀ i : ι, Dynamics.RatMap (d i) K)
    (h : P1 L → ℝ) (z : P1 L) : ℝ :=
  (∑ i : ι, h ((g i).evalP1Ext L z)) / (∑ i : ι, d i : ℝ)

omit [CharZero L] in
/-- Unfolding formula for `NumberField.projEigensystemHeightOp`. -/
lemma projEigensystemHeightOp_def (g : ∀ i : ι, Dynamics.RatMap (d i) K) (h : P1 L → ℝ)
    (z : P1 L) :
    projEigensystemHeightOp g h z =
      (∑ i : ι, h ((g i).evalP1Ext L z)) / (∑ i : ι, d i : ℝ) := rfl

/-- The $n$-th normalized projective eigensystem height approximant on $\mathbb{P}^1(L)$. -/
@[expose]
noncomputable def projEigensystemHeightApprox (g : ∀ i : ι, Dynamics.RatMap (d i) K) (n : ℕ)
    (z : P1 L) : ℝ :=
  ((projEigensystemHeightOp (L := L) g)^[n] P1.absLogHeight) z

/-- Unfolding formula for `NumberField.projEigensystemHeightApprox`. -/
lemma projEigensystemHeightApprox_def (g : ∀ i : ι, Dynamics.RatMap (d i) K) (n : ℕ) (z : P1 L) :
    projEigensystemHeightApprox g n z =
      ((projEigensystemHeightOp (L := L) g)^[n] P1.absLogHeight) z := rfl

@[simp, grind =] lemma projEigensystemHeightApprox_zero (g : ∀ i : ι, Dynamics.RatMap (d i) K)
    (z : P1 L) : projEigensystemHeightApprox g 0 z = z.absLogHeight := rfl

lemma projEigensystemHeightApprox_succ (g : ∀ i : ι, Dynamics.RatMap (d i) K) (n : ℕ) (z : P1 L) :
    projEigensystemHeightApprox g (n + 1) z =
      (∑ i : ι, projEigensystemHeightApprox g n ((g i).evalP1Ext L z)) / (∑ i : ι, d i : ℝ) := by
  rw [projEigensystemHeightApprox_def, Function.iterate_succ_apply', projEigensystemHeightOp_def]
  rfl

/-- Word-sum representation of `NumberField.projEigensystemHeightApprox`. -/
theorem projEigensystemHeightApprox_eq_sum_div (g : ∀ i : ι, Dynamics.RatMap (d i) K) (n : ℕ)
    (z : P1 L) :
    projEigensystemHeightApprox g n z =
      (∑ w : Fin n → ι, (Dynamics.projWordEval g n w z).absLogHeight) /
        (∑ i : ι, d i : ℝ) ^ n := by
  induction n generalizing z with
  | zero =>
    simp only [projEigensystemHeightApprox_zero, pow_zero, div_one]
    rw [Finset.univ_unique, Finset.sum_singleton, Dynamics.projWordEval_zero]
  | succ n ih =>
    rw [projEigensystemHeightApprox_succ]
    simp_rw [ih]
    rw [← Finset.sum_div, div_div, ← pow_succ]
    congr 1
    let e : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) :=
      { toFun := fun p ↦ Fin.snoc p.2 p.1
        invFun := fun w ↦ (w (Fin.last n), Fin.init w)
        left_inv := fun ⟨i, u⟩ ↦ by simp only [Fin.snoc_last, Fin.init_snoc]
        right_inv := fun w ↦ Fin.snoc_init_self w }
    symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Dynamics.projWordEval_snoc]

/-- `NumberField.projEigensystemHeightApprox` is nonnegative for all $n \in \mathbb{N}$ and
$z \in \mathbb{P}^1(L)$. -/
lemma projEigensystemHeightApprox_nonneg (g : ∀ i : ι, Dynamics.RatMap (d i) K) (n : ℕ)
    (z : P1 L) : 0 ≤ projEigensystemHeightApprox g n z := by
  rw [projEigensystemHeightApprox_eq_sum_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ P1.absLogHeight_nonneg _)
    (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) n)

/-- **Kawaguchi projective eigensystem canonical height**
$\hat{h}_g(z) = \lim_{n \to \infty} h_{g, n}(z)$ on $\mathbb{P}^1(L)$. -/
@[expose]
noncomputable def projEigensystemCanonicalHeight (g : ∀ i : ι, Dynamics.RatMap (d i) K)
    (z : P1 L) : ℝ :=
  limUnder atTop (fun n ↦ projEigensystemHeightApprox g n z)

/-- Unfolding formula for `NumberField.projEigensystemCanonicalHeight`. -/
lemma projEigensystemCanonicalHeight_def (g : ∀ i : ι, Dynamics.RatMap (d i) K) (z : P1 L) :
    projEigensystemCanonicalHeight g z =
      limUnder atTop (fun n ↦ projEigensystemHeightApprox g n z) := rfl

end ProjectiveDefs

section NumberFieldCore

variable {ι K L : Type*} [Fintype ι] [Field K] [NumberField K]
  [Field L] [CharZero L] [Algebra K L] {d : ι → ℕ}

private lemma projDegSum_pos {d : ι → ℕ} (hD : Fintype.card ι < ∑ i : ι, d i) :
    (0 : ℝ) < (∑ i : ι, d i : ℝ) := by
  exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hD

private lemma projRatio_lt_one {d : ι → ℕ} (hD : Fintype.card ι < ∑ i : ι, d i) :
    (Fintype.card ι : ℝ) / (∑ i : ι, d i : ℝ) < 1 :=
  (div_lt_one (projDegSum_pos hD)).mpr (by exact_mod_cast hD)

private theorem exists_proj_family_const (hd : ∀ i : ι, 1 ≤ d i)
    (g : ∀ i : ι, Dynamics.RatMap (d i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : Type*} [Field M] [CharZero M] [Algebra K M] {y : P1 M},
      y.IsAlgebraic →
      |(∑ i : ι, ((g i).evalP1Ext M y).absLogHeight) -
        (∑ i : ι, d i : ℝ) * y.absLogHeight| ≤ C := by
  choose c hc_nonneg hc_bd using fun i ↦
    exists_abs_absLogHeight_evalP1Ext_sub_le_of_numberField (hd i) (g i)
  refine ⟨∑ i : ι, c i, Finset.sum_nonneg fun i _ ↦ hc_nonneg i, fun {M _ _ _ y} hy ↦ ?_⟩
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hc_bd i hy)

private theorem tendsto_and_bdd_of_numberField (hd : ∀ i : ι, 1 ≤ d i)
    (hD : Fintype.card ι < ∑ i : ι, d i) (g : ∀ i : ι, Dynamics.RatMap (d i) K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {M : Type*} [Field M] [CharZero M] [Algebra K M] {z : P1 M},
      z.IsAlgebraic →
      Tendsto (fun n ↦ projEigensystemHeightApprox g n z) atTop
        (𝓝 (projEigensystemCanonicalHeight g z)) ∧
      |projEigensystemCanonicalHeight g z - z.absLogHeight| ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_proj_family_const hd g
  set D : ℝ := (∑ i : ι, d i : ℝ)
  set r : ℝ := (Fintype.card ι : ℝ) / D
  have hDpos : 0 < D := projDegSum_pos hD
  have hr_lt : r < 1 := projRatio_lt_one hD
  have hsub_pos : 0 < D - Fintype.card ι :=
    sub_pos.mpr (by dsimp only [D]; exact_mod_cast hD)
  refine ⟨C / (D - Fintype.card ι), div_nonneg hC0 hsub_pos.le, fun {M _ _ _ z} hz ↦ ?_⟩
  have hstep : ∀ (n : ℕ) {y : P1 M}, y.IsAlgebraic →
      |projEigensystemHeightApprox g (n + 1) y - projEigensystemHeightApprox g n y| ≤
        (C / D) * r ^ n := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [projEigensystemHeightApprox_succ, projEigensystemHeightApprox_zero, pow_zero, mul_one]
      simp_rw [projEigensystemHeightApprox_zero]
      rw [show (∑ i : ι, ((g i).evalP1Ext M y).absLogHeight) / D - y.absLogHeight =
          ((∑ i : ι, ((g i).evalP1Ext M y).absLogHeight) - D * y.absLogHeight) / D by
        rw [sub_div, mul_div_cancel_left₀ _ hDpos.ne'], abs_div, abs_of_pos hDpos]
      exact div_le_div_of_nonneg_right (hC hy) hDpos.le
    | succ m ih =>
      intro y hy
      rw [projEigensystemHeightApprox_succ g (m + 1), projEigensystemHeightApprox_succ g m,
        ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hDpos]
      calc |∑ i : ι, (projEigensystemHeightApprox g (m + 1) ((g i).evalP1Ext M y) -
              projEigensystemHeightApprox g m ((g i).evalP1Ext M y))| / D
          ≤ (∑ i : ι, |projEigensystemHeightApprox g (m + 1) ((g i).evalP1Ext M y) -
              projEigensystemHeightApprox g m ((g i).evalP1Ext M y)|) / D :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hDpos.le
        _ ≤ (∑ _ : ι, (C / D) * r ^ m) / D :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun i _ ↦ ih ((g i).isAlgebraic_evalP1Ext hy)) hDpos.le
        _ = (C / D) * r ^ (m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
            dsimp only [r]; ring
  have hcauchy : CauchySeq (fun n ↦ projEigensystemHeightApprox g n z) :=
    cauchySeq_of_le_geometric r (C / D) hr_lt fun n ↦ by
      rw [Real.dist_eq, abs_sub_comm]; exact hstep n hz
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htend : Tendsto (fun n ↦ projEigensystemHeightApprox g n z) atTop
      (𝓝 (projEigensystemCanonicalHeight g z)) := by
    rw [projEigensystemCanonicalHeight_def, ha.limUnder_eq]; exact ha
  refine ⟨htend, ?_⟩
  have hdist := dist_le_of_le_geometric_of_tendsto r (C / D) hr_lt
    (fun m ↦ by rw [Real.dist_eq, abs_sub_comm]; exact hstep m hz) htend 0
  rw [Real.dist_eq, projEigensystemHeightApprox_zero, pow_zero, mul_one, abs_sub_comm] at hdist
  refine hdist.trans_eq ?_
  dsimp only [r]
  field_simp [hDpos.ne', hsub_pos.ne']

end NumberFieldCore

section AlgebraicBaseField

section Descent

variable {ι E K L : Type*} [Fintype ι] [Field E] [Field K] [Field L] [CharZero L]
  [Algebra E K] [Algebra K L] [Algebra E L] [IsScalarTower E K L] {d : ι → ℕ}

omit [Fintype ι] [CharZero L] in
private lemma projWordEval_map (g₀ : ∀ i : ι, Dynamics.RatMap (d i) E) (n : ℕ) (w : Fin n → ι)
    (z : P1 L) :
    Dynamics.projWordEval (fun i ↦ (g₀ i).map (algebraMap E K)) n w z =
      Dynamics.projWordEval g₀ n w z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [Dynamics.projWordEval_succ, ih (w ∘ Fin.succ), Dynamics.RatMap.evalP1Ext_map]

private lemma projEigensystemHeightApprox_map (g₀ : ∀ i : ι, Dynamics.RatMap (d i) E) (n : ℕ)
    (z : P1 L) :
    projEigensystemHeightApprox (fun i ↦ (g₀ i).map (algebraMap E K)) n z =
      projEigensystemHeightApprox g₀ n z := by
  rw [projEigensystemHeightApprox_eq_sum_div, projEigensystemHeightApprox_eq_sum_div]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ by rw [projWordEval_map]

private lemma projEigensystemCanonicalHeight_map (g₀ : ∀ i : ι, Dynamics.RatMap (d i) E)
    (z : P1 L) :
    projEigensystemCanonicalHeight (fun i ↦ (g₀ i).map (algebraMap E K)) z =
      projEigensystemCanonicalHeight g₀ z := by
  simp_rw [projEigensystemCanonicalHeight_def, projEigensystemHeightApprox_map]

omit [CharZero L] [Fintype ι] in
private lemma semigroupOrbit_ratMap_map (g₀ : ∀ i : ι, Dynamics.RatMap (d i) E) (z : P1 L) :
    Dynamics.semigroupOrbit (fun i ↦ ((g₀ i).map (algebraMap E K)).evalP1Ext L) z =
      Dynamics.semigroupOrbit (fun i ↦ (g₀ i).evalP1Ext L) z := by
  have hfun : (fun i ↦ ((g₀ i).map (algebraMap E K)).evalP1Ext L) =
      fun i ↦ (g₀ i).evalP1Ext L :=
    funext fun i ↦ funext fun y ↦ Dynamics.RatMap.evalP1Ext_map (g₀ i) y
  rw [hfun]

end Descent

private lemma exists_ratMap_family_lift {ι K : Type*} [Finite ι] [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {d : ι → ℕ} (g : ∀ i : ι, Dynamics.RatMap (d i) K) :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E) (g₀ : ∀ i : ι, Dynamics.RatMap (d i) E),
      g = fun i ↦ (g₀ i).map (algebraMap E K) := by
  classical
  cases nonempty_fintype ι
  have hex : ∀ i : ι, ∃ p q : K[X], ∃ h : IsRationalMapPair (d i) p q,
      g i = Dynamics.RatMap.mkPair p q h := fun i ↦ by
    induction g i using Dynamics.RatMap.induction_on with | mk p q h => exact ⟨p, q, h, rfl⟩
  choose p q hpq hg_eq using hex
  let fam : ι ⊕ ι → K[X] := Sum.elim p q
  let S : Finset K := Finset.univ.biUnion fun s ↦ (fam s).support.image (fam s).coeff
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S : Set K)
  have hfd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun c _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral
  have hnf : NumberField E := {}
  have hcoeff : ∀ (s : ι ⊕ ι) (n : ℕ), (fam s).coeff n ∈ E := fun s n ↦ by
    rcases eq_or_ne ((fam s).coeff n) 0 with h0 | hne
    · rw [h0]; exact E.zero_mem
    · exact IntermediateField.subset_adjoin ℚ (S : Set K)
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
          Finset.mem_image.mpr ⟨n, Polynomial.mem_support_iff.mpr hne, rfl⟩⟩))
  let fam₀ : ι ⊕ ι → E[X] := fun s ↦
    ∑ n ∈ (fam s).support, Polynomial.monomial n ⟨(fam s).coeff n, hcoeff s n⟩
  have hmap : ∀ s : ι ⊕ ι, (fam₀ s).map (algebraMap E K) = fam s := fun s ↦ by
    rw [Polynomial.map_sum]
    exact (Finset.sum_congr rfl fun n _ ↦ by simp).trans (fam s).as_sum_support.symm
  have hpq₀ : ∀ i : ι, IsRationalMapPair (d i) (fam₀ (.inl i)) (fam₀ (.inr i)) := fun i ↦ by
    rw [← Polynomial.isRationalMapPair_map_iff (algebraMap E K), hmap (.inl i), hmap (.inr i)]
    exact hpq i
  refine ⟨E, hnf, fun i ↦ Dynamics.RatMap.mkPair (fam₀ (.inl i)) (fam₀ (.inr i)) (hpq₀ i),
    funext fun i ↦ ?_⟩
  rw [Dynamics.RatMap.map_mkPair, hg_eq i]
  exact (Dynamics.RatMap.mkPair_eq_mkPair_iff _ _).mpr
    ⟨1, by simp [hmap (.inl i), fam], by simp [hmap (.inr i), fam]⟩

variable {ι K L : Type*} [Fintype ι] [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Field L] [CharZero L] [Algebra K L] {d : ι → ℕ}

omit [Fintype ι] in
/-- Uniform projective Weil height quasi-scaling for any degree-$d \ge 1$ rational map over a
characteristic-zero $\mathbb{Q}$-algebraic base field $K$ (including $\overline{\mathbb{Q}}$). -/
theorem exists_abs_absLogHeight_evalP1Ext_sub_le {m : ℕ} (hm : 1 ≤ m) (f : Dynamics.RatMap m K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : Type*} [Field M] [CharZero M] [Algebra K M] {z : P1 M},
      z.IsAlgebraic → |(f.evalP1Ext M z).absLogHeight - m * z.absLogHeight| ≤ C := by
  obtain ⟨E, _, g₀, hg⟩ := exists_ratMap_family_lift (fun _ : Unit ↦ f)
  obtain ⟨C, hC0, hC⟩ := exists_abs_absLogHeight_evalP1Ext_sub_le_of_numberField hm (g₀ ())
  refine ⟨C, hC0, fun {M _ _ _ z} hz ↦ ?_⟩
  have hf_eq : f = (g₀ ()).map (algebraMap E K) := congrFun hg ()
  rw [hf_eq, Dynamics.RatMap.evalP1Ext_map]
  exact hC hz

/-- **Convergence of Kawaguchi's projective eigensystem height approximants** on $\mathbb{P}^1(L)$
for any finite family $g : \forall i : \iota,\, \mathrm{Rat}_{d_i}(K)$ of degrees $d_i \ge 1$ with
$\#\iota < \sum_{i \in \iota} d_i$ over a characteristic-zero $\mathbb{Q}$-algebraic base field $K$
(including $\overline{\mathbb{Q}}$). -/
theorem tendsto_projEigensystemHeightApprox (hd : ∀ i : ι, 1 ≤ d i)
    (hD : Fintype.card ι < ∑ i : ι, d i) (g : ∀ i : ι, Dynamics.RatMap (d i) K) {z : P1 L}
    (hz : z.IsAlgebraic) :
    Tendsto (fun n ↦ projEigensystemHeightApprox g n z) atTop
      (𝓝 (projEigensystemCanonicalHeight g z)) := by
  obtain ⟨E, _, g₀, rfl⟩ := exists_ratMap_family_lift g
  simp_rw [projEigensystemHeightApprox_map, projEigensystemCanonicalHeight_map]
  exact (tendsto_and_bdd_of_numberField hd hD g₀).choose_spec.2 hz |>.1

/-- **Uniform naive-height comparison** $|\hat{h}_g(z) - h(z)| \le C$ on $\mathbb{P}^1(L)$ across
all characteristic-zero extensions $L / K$ for a finite rational map family $g$ over a
$\mathbb{Q}$-algebraic base field $K$. -/
theorem exists_abs_projEigensystemCanonicalHeight_sub_le (hd : ∀ i : ι, 1 ≤ d i)
    (hD : Fintype.card ι < ∑ i : ι, d i) (g : ∀ i : ι, Dynamics.RatMap (d i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : Type*} [Field M] [CharZero M] [Algebra K M] {z : P1 M},
      z.IsAlgebraic → |projEigensystemCanonicalHeight g z - z.absLogHeight| ≤ C := by
  obtain ⟨E, _, g₀, rfl⟩ := exists_ratMap_family_lift g
  obtain ⟨B, hB0, hB⟩ := tendsto_and_bdd_of_numberField hd hD g₀
  refine ⟨B, hB0, fun {M _ _ _ z} hz ↦ ?_⟩
  rw [projEigensystemCanonicalHeight_map]
  exact (hB hz).2

/-- **Nonnegativity** $\hat{h}_g(z) \ge 0$ of Kawaguchi's projective eigensystem canonical height on
$\mathbb{P}^1(L)$. -/
theorem projEigensystemCanonicalHeight_nonneg (hd : ∀ i : ι, 1 ≤ d i)
    (hD : Fintype.card ι < ∑ i : ι, d i) (g : ∀ i : ι, Dynamics.RatMap (d i) K) {z : P1 L}
    (hz : z.IsAlgebraic) :
    0 ≤ projEigensystemCanonicalHeight g z :=
  ge_of_tendsto (tendsto_projEigensystemHeightApprox hd hD g hz)
    (Eventually.of_forall fun n ↦ projEigensystemHeightApprox_nonneg g n z)

/-- **Exact eigenfunction sum identity** $\sum_{i \in \iota} \hat{h}_g(g_i(z)) =
(\sum_{i \in \iota} d_i)\, \hat{h}_g(z)$ on $\mathbb{P}^1(L)$. -/
theorem sum_projEigensystemCanonicalHeight_evalP1Ext (hd : ∀ i : ι, 1 ≤ d i)
    (hD : Fintype.card ι < ∑ i : ι, d i) (g : ∀ i : ι, Dynamics.RatMap (d i) K) {z : P1 L}
    (hz : z.IsAlgebraic) :
    ∑ i : ι, projEigensystemCanonicalHeight g ((g i).evalP1Ext L z) =
      (∑ i : ι, d i : ℝ) * projEigensystemCanonicalHeight g z := by
  have hDpos : (0 : ℝ) < (∑ i : ι, d i : ℝ) := projDegSum_pos hD
  have hlim_lhs : Tendsto
      (fun n ↦ ∑ i : ι, projEigensystemHeightApprox g n ((g i).evalP1Ext L z))
      atTop (𝓝 (∑ i : ι, projEigensystemCanonicalHeight g ((g i).evalP1Ext L z))) := by
    have haux : ∀ s : Finset ι, Tendsto
        (fun n ↦ ∑ i ∈ s, projEigensystemHeightApprox g n ((g i).evalP1Ext L z))
        atTop (𝓝 (∑ i ∈ s, projEigensystemCanonicalHeight g ((g i).evalP1Ext L z))) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simpa [Finset.sum_insert ha] using
          (tendsto_projEigensystemHeightApprox hd hD g ((g a).isAlgebraic_evalP1Ext hz)).add ih
    exact haux Finset.univ
  have hlim_shift : Tendsto
      (fun n ↦ (∑ i : ι, projEigensystemHeightApprox g n ((g i).evalP1Ext L z)) /
        (∑ i : ι, d i : ℝ)) atTop (𝓝 (projEigensystemCanonicalHeight g z)) := by
    simpa only [projEigensystemHeightApprox_succ] using
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_projEigensystemHeightApprox hd hD g hz)
  have heq := tendsto_nhds_unique (hlim_lhs.div_const _) hlim_shift
  rwa [div_eq_iff hDpos.ne', mul_comm] at heq

/-- Word-sum iteration of the projective eigensystem canonical height identity:
$\sum_{w : \mathrm{Fin}\,n \to \iota} \hat{h}_g(g_w(z)) = (\sum_i d_i)^n \hat{h}_g(z)$. -/
theorem sum_projEigensystemCanonicalHeight_projWordEval (hd : ∀ i : ι, 1 ≤ d i)
    (hD : Fintype.card ι < ∑ i : ι, d i) (g : ∀ i : ι, Dynamics.RatMap (d i) K) (n : ℕ)
    {z : P1 L} (hz : z.IsAlgebraic) :
    ∑ w : Fin n → ι, projEigensystemCanonicalHeight g (Dynamics.projWordEval g n w z) =
      (∑ i : ι, d i : ℝ) ^ n * projEigensystemCanonicalHeight g z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, one_mul, Finset.univ_unique, Finset.sum_singleton, Dynamics.projWordEval_zero]
  | succ n ih =>
    let e : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) :=
      { toFun := fun p ↦ Fin.snoc p.2 p.1
        invFun := fun w ↦ (w (Fin.last n), Fin.init w)
        left_inv := fun ⟨i, u⟩ ↦ by simp only [Fin.snoc_last, Fin.init_snoc]
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hstep : ∀ i : ι,
        ∑ u : Fin n → ι,
          projEigensystemCanonicalHeight g (Dynamics.projWordEval g (n + 1) (e (i, u)) z) =
        (∑ j : ι, d j : ℝ) ^ n * projEigensystemCanonicalHeight g ((g i).evalP1Ext L z) := by
      intro i
      simp only [e, Equiv.coe_fn_mk, Dynamics.projWordEval_snoc]
      exact ih ((g i).isAlgebraic_evalP1Ext hz)
    simp_rw [hstep, ← Finset.mul_sum,
      sum_projEigensystemCanonicalHeight_evalP1Ext hd hD g hz]
    ring

/-- **Uniqueness of Kawaguchi's projective eigensystem canonical height**: any function
$H : \mathbb{P}^1(L) \to \mathbb{R}$ within $O(1)$ of `P1.absLogHeight` on $\mathbb{Q}$-algebraic
points satisfying $\sum_i H(g_i(y)) = (\sum_i d_i) H(y)$ coincides with
`projEigensystemCanonicalHeight g` on every $\mathbb{Q}$-algebraic $z \in \mathbb{P}^1(L)$. -/
theorem eq_projEigensystemCanonicalHeight_of_sum_eq_and_bdd (hd : ∀ i : ι, 1 ≤ d i)
    (hD : Fintype.card ι < ∑ i : ι, d i) (g : ∀ i : ι, Dynamics.RatMap (d i) K) {H : P1 L → ℝ}
    (hbdd : ∃ M : ℝ, ∀ y : P1 L, y.IsAlgebraic → |H y - y.absLogHeight| ≤ M)
    (hsum : ∀ y : P1 L, y.IsAlgebraic →
      ∑ i : ι, H ((g i).evalP1Ext L y) = (∑ i : ι, d i : ℝ) * H y)
    {z : P1 L} (hz : z.IsAlgebraic) :
    H z = projEigensystemCanonicalHeight g z := by
  obtain ⟨M, hM⟩ := hbdd
  set D : ℝ := (∑ i : ι, d i : ℝ)
  have hDpos : 0 < D := projDegSum_pos hD
  have hstep : ∀ (n : ℕ) {y : P1 L}, y.IsAlgebraic →
      |H y - projEigensystemHeightApprox g n y| ≤ M * ((Fintype.card ι : ℝ) / D) ^ n := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simpa only [projEigensystemHeightApprox_zero, pow_zero, mul_one] using hM y hy
    | succ m ih =>
      intro y hy
      have hHy : H y = (∑ i : ι, H ((g i).evalP1Ext L y)) / D := by
        rw [hsum y hy, mul_div_cancel_left₀ _ hDpos.ne']
      rw [hHy, projEigensystemHeightApprox_succ, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
        abs_of_pos hDpos]
      calc |∑ i : ι, (H ((g i).evalP1Ext L y) -
              projEigensystemHeightApprox g m ((g i).evalP1Ext L y))| / D
          ≤ (∑ i : ι, |H ((g i).evalP1Ext L y) -
              projEigensystemHeightApprox g m ((g i).evalP1Ext L y)|) / D :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hDpos.le
        _ ≤ (∑ _ : ι, M * ((Fintype.card ι : ℝ) / D) ^ m) / D :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun i _ ↦ ih ((g i).isAlgebraic_evalP1Ext hy)) hDpos.le
        _ = M * ((Fintype.card ι : ℝ) / D) ^ (m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]; ring
  have hlim_lhs : Tendsto (fun n ↦ |H z - projEigensystemHeightApprox g n z|) atTop
      (𝓝 |H z - projEigensystemCanonicalHeight g z|) :=
    (tendsto_const_nhds.sub (tendsto_projEigensystemHeightApprox hd hD g hz)).abs
  have hlim_rhs : Tendsto (fun n ↦ M * ((Fintype.card ι : ℝ) / D) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (Nat.cast_nonneg _) hDpos.le) (projRatio_lt_one hD)).const_mul M
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ hstep n hz)))

omit [Fintype ι] in
private lemma isAlgebraic_projWordEval (g : ∀ i : ι, Dynamics.RatMap (d i) K) (n : ℕ)
    (w : Fin n → ι) {z : P1 L} (hz : z.IsAlgebraic) :
    (Dynamics.projWordEval g n w z).IsAlgebraic := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih => exact (g (w 0)).isAlgebraic_evalP1Ext (ih (w ∘ Fin.succ) hz)

/-- **Northcott vanishing criterion** for Kawaguchi's projective eigensystem canonical height on
$\mathbb{P}^1(L)$: for a finite family $g : \forall i : \iota,\, \mathrm{Rat}_{d_i}(K)$ of degrees
$d_i \ge 1$ with $\#\iota < \sum_i d_i$ over a characteristic-zero $\mathbb{Q}$-algebraic base field
$K$ and a $\mathbb{Q}$-algebraic point $z \in \mathbb{P}^1(L)$, $\hat{h}_g(z) = 0$ if and only if
the projective semigroup orbit of $z$ under $g$ is finite. -/
theorem projEigensystemCanonicalHeight_eq_zero_iff (hd : ∀ i : ι, 1 ≤ d i)
    (hD : Fintype.card ι < ∑ i : ι, d i) (g : ∀ i : ι, Dynamics.RatMap (d i) K) {z : P1 L}
    (hz : z.IsAlgebraic) :
    projEigensystemCanonicalHeight g z = 0 ↔
      (Dynamics.semigroupOrbit (fun i ↦ (g i).evalP1Ext L) z).Finite := by
  have hDpos : (0 : ℝ) < (∑ i : ι, d i : ℝ) := projDegSum_pos hD
  constructor
  · intro h0
    obtain ⟨E₀, _, g₀, rfl⟩ := exists_ratMap_family_lift g
    have : IsScalarTower ℚ E₀ L :=
      IsScalarTower.of_algebraMap_eq fun q ↦ (map_ratCast (algebraMap E₀ L) q).symm
    rw [semigroupOrbit_ratMap_map]
    rw [projEigensystemCanonicalHeight_map] at h0
    obtain ⟨B, _, hB⟩ := exists_abs_projEigensystemCanonicalHeight_sub_le hd hD g₀
    let F : IntermediateField E₀ L := IntermediateField.adjoin E₀ (Set.range z.toVec)
    have hfdE₀ : FiniteDimensional E₀ F := IntermediateField.finiteDimensional_adjoin
      (by rintro _ ⟨i, rfl⟩; exact (_root_.IsAlgebraic.tower_top (K := ℚ) E₀ (hz i)).isIntegral)
    have hfdQ : FiniteDimensional ℚ F := Module.Finite.trans (R := ℚ) E₀ F
    have hmemF : ∀ (n : ℕ) (w : Fin n → ι) (j : Fin 2),
        (Dynamics.projWordEval g₀ n w z).toVec j ∈ F := by
      intro n
      induction n with
      | zero => intro _ j; exact IntermediateField.subset_adjoin E₀ _ (Set.mem_range_self j)
      | succ n ih =>
        intro w j
        exact (g₀ (w 0)).toVec_evalP1Ext_mem_intermediateField F (ih (w ∘ Fin.succ)) j
    let S_fin : Set (P1 L) := {P1.infty} ∪ P1.finite ''
      {x : L | _root_.IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ Module.finrank ℚ F ∧
        absMulHeight₁ x ≤ Real.exp B}
    have hS_fin : S_fin.Finite :=
      (Set.finite_singleton P1.infty).union
        ((TauCeti.finite_setOf_absMulHeight₁_le (F := L) (Module.finrank ℚ F)
          (Real.exp B)).image P1.finite)
    refine hS_fin.subset fun y hy ↦ ?_
    rw [Dynamics.semigroupOrbit_evalP1Ext_eq_iUnion] at hy
    rcases Set.mem_iUnion.mp hy with ⟨n, hy'⟩
    rcases Set.mem_iUnion.mp hy' with ⟨w, rfl⟩
    have hsum0 : ∑ u : Fin n → ι,
        projEigensystemCanonicalHeight g₀ (Dynamics.projWordEval g₀ n u z) = 0 := by
      rw [sum_projEigensystemCanonicalHeight_projWordEval hd hD g₀ n hz, h0, mul_zero]
    have hcan0 : projEigensystemCanonicalHeight g₀ (Dynamics.projWordEval g₀ n w z) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        projEigensystemCanonicalHeight_nonneg hd hD g₀ (isAlgebraic_projWordEval g₀ n u hz)).mp
        hsum0 w (Finset.mem_univ w)
    have hlog_le : (Dynamics.projWordEval g₀ n w z).absLogHeight ≤ B := by
      have hbd := hB (isAlgebraic_projWordEval g₀ n w hz)
      rw [hcan0, zero_sub, abs_neg, abs_of_nonneg (P1.absLogHeight_nonneg _)] at hbd
      exact hbd
    cases hpt : Dynamics.projWordEval g₀ n w z with
    | infty => exact Or.inl rfl
    | finite x =>
      refine Or.inr ⟨x, ?_, rfl⟩
      have hxF : x ∈ F := by
        have h0F := hmemF n w 0; rwa [hpt, P1.toVec_finite, Matrix.cons_val_zero] at h0F
      let e : F := ⟨x, hxF⟩
      have hx_alg : _root_.IsAlgebraic ℚ x :=
        (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (IsScalarTower.toAlgHom ℚ F L)
      have hmin_eq : minpoly ℚ x = minpoly ℚ e :=
        minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ F L) (algebraMap F L).injective e
      have hdeg_le : (minpoly ℚ x).natDegree ≤ Module.finrank ℚ F := by
        rw [hmin_eq, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) e)]
        exact Submodule.finrank_le (IntermediateField.adjoin ℚ ({e} : Set F)).toSubmodule
      rw [hpt, P1.absLogHeight_finite] at hlog_le
      have hmul_le : absMulHeight₁ x ≤ Real.exp B := by
        rw [← Real.exp_log (zero_lt_one.trans_le (one_le_absMulHeight₁ x))]
        exact Real.exp_le_exp.mpr hlog_le
      exact ⟨hx_alg, hdeg_le, hmul_le⟩
  · intro hfin
    let M : ℝ := ∑ y ∈ hfin.toFinset, y.absLogHeight
    have hle_M : ∀ y ∈ Dynamics.semigroupOrbit (fun i ↦ (g i).evalP1Ext L) z, y.absLogHeight ≤ M :=
      fun y hy ↦ Finset.single_le_sum (fun u _ ↦ P1.absLogHeight_nonneg u)
        (hfin.mem_toFinset.mpr hy)
    have happrox_le : ∀ n : ℕ, projEigensystemHeightApprox g n z ≤
        M * ((Fintype.card ι : ℝ) / (∑ i : ι, d i : ℝ)) ^ n := by
      intro n
      rw [projEigensystemHeightApprox_eq_sum_div]
      calc (∑ w : Fin n → ι, (Dynamics.projWordEval g n w z).absLogHeight) /
              (∑ i : ι, d i : ℝ) ^ n
          ≤ (∑ _ : Fin n → ι, M) / (∑ i : ι, d i : ℝ) ^ n :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun w _ ↦
                hle_M _ (Dynamics.projWordEval_mem_semigroupOrbit g n w z))
              (pow_nonneg hDpos.le n)
        _ = M * ((Fintype.card ι : ℝ) / (∑ i : ι, d i : ℝ)) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, div_pow]; ring
    have hlim_rhs : Tendsto
        (fun n ↦ M * ((Fintype.card ι : ℝ) / (∑ i : ι, d i : ℝ)) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (Nat.cast_nonneg _) hDpos.le) (projRatio_lt_one hD)).const_mul M
    exact le_antisymm
      (le_of_tendsto_of_tendsto (tendsto_projEigensystemHeightApprox hd hD g hz) hlim_rhs
        (Eventually.of_forall happrox_le))
      (projEigensystemCanonicalHeight_nonneg hd hD g hz)

/-- Strict positivity criterion $0 < \hat{h}_g(z)$ iff the projective semigroup orbit of $z$ under
$g$ is infinite. -/
theorem projEigensystemCanonicalHeight_pos_iff (hd : ∀ i : ι, 1 ≤ d i)
    (hD : Fintype.card ι < ∑ i : ι, d i) (g : ∀ i : ι, Dynamics.RatMap (d i) K) {z : P1 L}
    (hz : z.IsAlgebraic) :
    0 < projEigensystemCanonicalHeight g z ↔
      (Dynamics.semigroupOrbit (fun i ↦ (g i).evalP1Ext L) z).Infinite := by
  rw [Set.Infinite, ← projEigensystemCanonicalHeight_eq_zero_iff hd hD g hz]
  exact ⟨fun h h0 ↦ h.ne' h0,
    fun hne ↦ lt_of_le_of_ne (projEigensystemCanonicalHeight_nonneg hd hD g hz) (Ne.symm hne)⟩

/-- **Existence and uniqueness of Kawaguchi's projective eigensystem canonical height** on
$\mathbb{P}^1(L)$ over any $\mathbb{Q}$-algebraic field extension $L / K$ (including
$K = L = \overline{\mathbb{Q}}$): `projEigensystemCanonicalHeight (L := L) g` is the unique function
$H : \mathbb{P}^1(L) \to \mathbb{R}$ within $O(1)$ of `P1.absLogHeight` satisfying
$\sum_{i \in \iota} H(g_i(z)) = (\sum_{i \in \iota} d_i) H(z)$ for all $z \in \mathbb{P}^1(L)$, and
moreover it is nonnegative and vanishes at $z$ iff the semigroup orbit of $z$ is finite. -/
theorem existsUnique_projEigensystemCanonicalHeight [Algebra.IsAlgebraic ℚ L]
    (hd : ∀ i : ι, 1 ≤ d i) (hD : Fintype.card ι < ∑ i : ι, d i)
    (g : ∀ i : ι, Dynamics.RatMap (d i) K) :
    ∃! H : P1 L → ℝ,
      (∃ C : ℝ, ∀ z : P1 L, |H z - z.absLogHeight| ≤ C) ∧
      ∀ z : P1 L, ∑ i : ι, H ((g i).evalP1Ext L z) = (∑ i : ι, d i : ℝ) * H z := by
  refine ⟨projEigensystemCanonicalHeight (L := L) g, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨C, _, hC⟩ := exists_abs_projEigensystemCanonicalHeight_sub_le hd hD g
    exact ⟨C, fun z ↦ hC (P1.isAlgebraic_of_isAlgebraic z)⟩
  · exact fun z ↦ sum_projEigensystemCanonicalHeight_evalP1Ext hd hD g
      (P1.isAlgebraic_of_isAlgebraic z)
  · rintro H ⟨⟨C, hC⟩, hsum⟩
    funext z
    exact eq_projEigensystemCanonicalHeight_of_sum_eq_and_bdd hd hD g
      ⟨C, fun y _ ↦ hC y⟩ (fun y _ ↦ hsum y) (P1.isAlgebraic_of_isAlgebraic z)

end AlgebraicBaseField

/-! ### Part 3: Polynomial specialization and non-polynomial rational witnesses on $\mathbb{P}^1$ -/

section PolynomialBridgeAndWitnesses

/-- Embedding a finite polynomial family $f : \iota \to K[X]$ ($1 \le \deg f_i$) via
`Dynamics.RatMap.ofPoly` recovers `NumberField.eigensystemCanonicalHeight` on every affine point
$\iota(x) \in \mathbb{P}^1(L)$. -/
theorem projEigensystemCanonicalHeight_ofPoly_finite {ι K L : Type*} [Fintype ι]
    [Field K] [Field L] [CharZero L] [Algebra K L] {f : ι → K[X]}
    (hf : ∀ i : ι, 1 ≤ (f i).natDegree) (x : L) :
    projEigensystemCanonicalHeight (fun i ↦ Dynamics.RatMap.ofPoly (f i) (hf i)) (P1.finite x) =
      eigensystemCanonicalHeight f x := by
  have hword : ∀ (n : ℕ) (w : Fin n → ι) (y : L),
      Dynamics.projWordEval (fun i ↦ Dynamics.RatMap.ofPoly (f i) (hf i)) n w (P1.finite y) =
        P1.finite (Polynomial.aeval y (Polynomial.wordIter f n w)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro w y
      rw [Dynamics.projWordEval_succ, ih (w ∘ Fin.succ), Dynamics.RatMap.evalP1Ext_ofPoly_finite,
        Polynomial.wordIter_succ, Polynomial.aeval_comp]
      rfl
  have happrox : ∀ n : ℕ,
      projEigensystemHeightApprox (fun i ↦ Dynamics.RatMap.ofPoly (f i) (hf i)) n (P1.finite x) =
        eigensystemHeightApprox f n x := by
    intro n
    rw [projEigensystemHeightApprox_eq_sum_div, eigensystemHeightApprox_eq_sum_div,
      Polynomial.eigensystemDegSum_def, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun w _ ↦ by rw [hword, P1.absLogHeight_finite]
  simp_rw [projEigensystemCanonicalHeight_def, eigensystemCanonicalHeight_def, happrox]

/-- Embedding a finite polynomial family $f : \iota \to K[X]$ ($1 \le \deg f_i$) via
`Dynamics.RatMap.ofPoly` assigns canonical height $0$ to the fixed point $\infty$. -/
@[simp] theorem projEigensystemCanonicalHeight_ofPoly_infty {ι K L : Type*} [Fintype ι]
    [Field K] [Field L] [CharZero L] [Algebra K L] {f : ι → K[X]}
    (hf : ∀ i : ι, 1 ≤ (f i).natDegree) :
    projEigensystemCanonicalHeight (L := L) (fun i ↦ Dynamics.RatMap.ofPoly (f i) (hf i))
      P1.infty = 0 := by
  have hword : ∀ (n : ℕ) (w : Fin n → ι),
      Dynamics.projWordEval (L := L) (fun i ↦ Dynamics.RatMap.ofPoly (f i) (hf i)) n w P1.infty =
        P1.infty := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro w
      rw [Dynamics.projWordEval_succ, ih (w ∘ Fin.succ), Dynamics.RatMap.evalP1Ext_ofPoly_infty]
  have happrox : ∀ n : ℕ,
      projEigensystemHeightApprox (L := L) (fun i ↦ Dynamics.RatMap.ofPoly (f i) (hf i)) n
        P1.infty = 0 := by
    intro n; rw [projEigensystemHeightApprox_eq_sum_div]; simp [hword]
  simp_rw [projEigensystemCanonicalHeight_def, happrox]
  exact tendsto_const_nhds.limUnder_eq

/-- The degree-$2$ reciprocal square pair $(1, X^2)$ over $\mathbb{Q}$ satisfies
`Polynomial.IsRationalMapPair 2`. -/
lemma isRationalMapPair_one_X_sq : IsRationalMapPair 2 (1 : ℚ[X]) (X ^ 2) :=
  ⟨Or.inl one_ne_zero, by simp, isCoprime_one_left⟩

/-- Non-polynomial rational witness $g = ([X^2 : 1]_2, [1 : X^2]_2)$ ($z \mapsto z^2$ and
$z \mapsto 1/z^2$) on $\mathbb{P}^1(\mathbb{Q})$: its projective eigensystem canonical height equals
the naive Weil height `P1.absLogHeight` everywhere on $\mathbb{P}^1(\mathbb{Q})$ (so
$\hat{h}_g(\iota(2)) = \log 2$ and $\hat{h}_g(\infty) = 0$). -/
theorem projEigensystemCanonicalHeight_sq_invSq_eq (z : P1 ℚ) :
    projEigensystemCanonicalHeight
      (![Dynamics.ratMapSq,
        Dynamics.RatMap.mkPair (1 : ℚ[X]) (X ^ 2) isRationalMapPair_one_X_sq] :
        Fin 2 → Dynamics.RatMap 2 ℚ) z = z.absLogHeight := by
  symm
  refine eq_projEigensystemCanonicalHeight_of_sum_eq_and_bdd (d := fun _ : Fin 2 ↦ 2)
    (fun _ ↦ by decide) (by decide) _ ⟨0, fun y _ ↦ by simp⟩ (fun y _ ↦ ?_)
    (P1.isAlgebraic_of_isAlgebraic z)
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Dynamics.RatMap.evalP1Ext_self]
  cases y with
  | infty =>
    rw [Dynamics.evalP1_ratMapSq_infty, Dynamics.RatMap.evalP1_mkPair, Polynomial.evalP1_infty]
    simp [Polynomial.coeff_one]
  | finite x =>
    rw [Dynamics.evalP1_ratMapSq_finite, P1.absLogHeight_finite, absLogHeight₁_pow,
      Dynamics.RatMap.evalP1_mkPair,
      Polynomial.evalP1_finite (by simp) (Polynomial.natDegree_X_pow_le 2)]
    by_cases hx : x = 0
    · subst hx; simp
    · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      simp only [map_one, map_pow, aeval_X, P1.mkHom_of_ne_zero _ hx2, P1.absLogHeight_finite,
        one_div, absLogHeight₁_inv, absLogHeight₁_pow]
      ring

/-- Genuine non-polynomial rational witness
$g = ([X^2 + 1 : X^2]_2, [X^2 + 1 : 1]_2)$ ($z \mapsto (z^2 + 1)/z^2$ and $z \mapsto z^2 + 1$) on
$\mathbb{P}^1(\mathbb{Q})$: unlike any polynomial semigroup, the point at infinity $\infty \in
\mathbb{P}^1(\mathbb{Q})$ has an infinite semigroup orbit and strictly positive projective
eigensystem canonical height $\hat{h}_g(\infty) > 0$. -/
theorem projEigensystemCanonicalHeight_quadRat_pos_infty :
    let g : Fin 2 → Dynamics.RatMap 2 ℚ :=
      ![Dynamics.RatMap.mkPair (X ^ 2 + 1 : ℚ[X]) (X ^ 2) isRationalMapPair_X_sq_add_one_X_sq,
        Dynamics.ratMapSqAddOne]
    (Dynamics.semigroupOrbit (fun i ↦ (g i).evalP1Ext ℚ) P1.infty).Infinite ∧
      0 < projEigensystemCanonicalHeight g (P1.infty : P1 ℚ) := by
  intro g
  have hinf : (Dynamics.semigroupOrbit (fun i ↦ (g i).evalP1Ext ℚ) P1.infty).Infinite := by
    have hprep := Dynamics.notMem_singlePreperiodicSet_ratMapSqAddOne_finite (1 : ℚ)
    rw [Dynamics.mem_singlePreperiodicSet_iff_finite_range] at hprep
    refine Set.Infinite.mono ?_ hprep
    rintro _ ⟨n, rfl⟩
    refine ⟨List.replicate n (1 : Fin 2) ++ [0], ?_⟩
    dsimp only
    rw [Dynamics.evalWord_append_apply, Dynamics.evalWord_singleton_apply,
      Dynamics.evalWord_replicate_apply]
    simp only [g, Dynamics.RatMap.evalP1Ext_self, Matrix.cons_val_zero, Matrix.cons_val_one,
      Dynamics.RatMap.evalP1_mkPair, evalP1_X_sq_add_one_div_X_sq_infty]
  exact ⟨hinf, (projEigensystemCanonicalHeight_pos_iff (d := fun _ : Fin 2 ↦ 2)
    (fun _ ↦ by decide) (by decide) g (P1.isAlgebraic_infty (L := ℚ))).mpr hinf⟩

end PolynomialBridgeAndWitnesses

end NumberField
