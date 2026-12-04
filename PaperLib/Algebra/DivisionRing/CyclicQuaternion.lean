module

public import PaperLib.Algebra.DivisionRing.KaplanskyCentralPower
public import Mathlib.FieldTheory.RatFunc.Degree

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# The Characteristic-Two Cyclic Quaternion Division Algebra

This module constructs the noncommutative characteristic-$2$ cyclic quaternion division algebra
$Q_2 = (\mathbb{F}_4(X)/\mathbb{F}_2(X), \sigma, X)$ inside $M_2(\mathbb{F}_4(X))$ and establishes
its structural and centralizer witness properties:
1. **Coefficient field $\mathbb{F}_4$ and rational-function Frobenius involution**: irreducibility
   of $T^2 + T + 1 \in \mathbb{F}_2[T]$ (`CharTwoNoncommDivRing.irredPoly`), characteristic $2$ and
   involutive Frobenius endomorphism on $\mathbb{F}_4 = \mathbb{F}_2[T]/(T^2 + T + 1)$, and the
   degree-preserving coefficientwise Frobenius involution `CharTwoNoncommDivRing.ratFuncConj` on
   $\mathbb{F}_4(X)$ fixing $X$.
2. **Cyclic quaternion matrix subring and division ring structure**: $2 \times 2$ cyclic matrices
   `CharTwoNoncommDivRing.mkMatrix`, the matrix subring `CharTwoNoncommDivRing.matrixSubring`,
   reduced-norm parity nonvanishing (`CharTwoNoncommDivRing.norm_ne_zero`), and the carrier
   `CharTwoNoncommDivRing` with its canonical `DivisionRing` and `CharP _ 2` instances and injective
   matrix embedding `CharTwoNoncommDivRing.toMatrix`.
3. **Noncommutativity, Kaplansky, and centralizer-density witnesses**: the non-central diagonal
   generator `CharTwoNoncommDivRing.diagRoot`, the off-diagonal basis element
   `CharTwoNoncommDivRing.offDiag`, commutativity of the singleton centralizer subfield
   `Subfield.setCentralizer {diagRoot}`
   (`CharTwoNoncommDivRing.instIsMulCommutativeCentralizerDiagRoot`),
   and noncommutativity, infinitude, non-central $k$-th powers, and non-torsion powers on
   `CharTwoNoncommDivRing`.

## Main declarations
- `CharTwoNoncommDivRing.irredPoly`, `CharTwoNoncommDivRing.ratFuncConj`: irreducible quadratic
  polynomial over `ZMod 2` and coefficientwise Frobenius involution on $\mathbb{F}_4(X)$.
- `CharTwoNoncommDivRing.mkMatrix`, `CharTwoNoncommDivRing.matrixSubring`, `CharTwoNoncommDivRing`,
  `CharTwoNoncommDivRing.instDivisionRing`, `CharTwoNoncommDivRing.toMatrix`,
  `CharTwoNoncommDivRing.instCharPTwo`: cyclic quaternion division ring of characteristic $2$ and
  its embedding into $M_2(\mathbb{F}_4(X))$.
- `CharTwoNoncommDivRing.diagRoot`, `CharTwoNoncommDivRing.offDiag`,
  `CharTwoNoncommDivRing.diagRoot_not_mem_center`,
  `CharTwoNoncommDivRing.instIsMulCommutativeCentralizerDiagRoot`: diagonal and off-diagonal
  generators and commutativity of the centralizer subfield of `diagRoot`.
- `CharTwoNoncommDivRing.not_isMulCommutative`, `CharTwoNoncommDivRing.infinite`,
  `CharTwoNoncommDivRing.not_forall_pow_mem_center`,
  `CharTwoNoncommDivRing.exists_ne_zero_pow_ne_one`: characteristic-$2$ noncommutativity,
  infinitude, central-power, and finite-exponent witnesses.
-/

@[expose] public section

section CyclicQuaternionConstruction

open Polynomial

namespace CharTwoNoncommDivRing

/-- Irreducible quadratic polynomial $X^2 + X + 1 \in \mathbb{F}_2[X]$ used to construct
$\mathbb{F}_4$. -/
noncomputable def irredPoly : (ZMod 2)[X] := X ^ 2 + X + 1

/-- Definitional unfolding of `CharTwoNoncommDivRing.irredPoly`. -/
lemma irredPoly_def : irredPoly = X ^ 2 + X + 1 := rfl

/-- The polynomial $X^2 + X + 1 \in \mathbb{F}_2[X]$ is irreducible over `ZMod 2`. -/
lemma fact_irreducible_irredPoly : Fact (Irreducible irredPoly) := ⟨by
  have hdeg : irredPoly.natDegree = 2 := by rw [irredPoly_def]; compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x ↦ ?_
  rcases (by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl] : x = 0 ∨ x = 1) with rfl | rfl
  · simp [irredPoly_def, IsRoot]
  · simp only [irredPoly_def, IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
    decide⟩

attribute [local instance] fact_irreducible_irredPoly

/-- The quotient field $\mathbb{F}_4 = \mathbb{F}_2[X]/(X^2 + X + 1)$ has characteristic $2$. -/
lemma charP_adjoinRoot : CharP (AdjoinRoot irredPoly) 2 :=
  charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) (AdjoinRoot irredPoly))) 2

attribute [local instance] charP_adjoinRoot

/-- The adjoined root $\omega \in \mathbb{F}_4$ of `CharTwoNoncommDivRing.irredPoly` satisfies
$\omega^2 = \omega + 1$. -/
lemma root_sq : (AdjoinRoot.root irredPoly) ^ 2 = AdjoinRoot.root irredPoly + 1 := by
  have h : (AdjoinRoot.root irredPoly) ^ 2 + AdjoinRoot.root irredPoly + 1 = 0 := by
    have hmk : AdjoinRoot.mk irredPoly (X ^ 2 + X + 1) = 0 := AdjoinRoot.mk_self
    simpa only [map_add, map_pow, AdjoinRoot.mk_X, map_one] using hmk
  rw [add_assoc] at h
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

/-- The Frobenius endomorphism $c \mapsto c^2$ on $\mathbb{F}_4$ is involutive. -/
lemma frobenius_involutive : Function.Involutive (frobenius (AdjoinRoot irredPoly) 2) := by
  have hhom : (frobenius (AdjoinRoot irredPoly) 2).comp (frobenius (AdjoinRoot irredPoly) 2) =
      RingHom.id (AdjoinRoot irredPoly) := by
    apply AdjoinRoot.ringHom_ext
    · refine RingHom.ext fun c ↦ ?_
      rcases (by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl] : c = 0 ∨ c = 1) with
        rfl | rfl <;> simp
    · simp only [RingHom.comp_apply, RingHom.id_apply, frobenius_def, root_sq]
      rw [add_pow_char, one_pow, root_sq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact DFunLike.congr_fun hhom

/-- Coefficientwise Frobenius involution on the rational function field $\mathbb{F}_4(X)$ fixing
the indeterminate $X$. -/
noncomputable def ratFuncConj :
    RatFunc (AdjoinRoot irredPoly) →+* RatFunc (AdjoinRoot irredPoly) :=
  RatFunc.liftRingHom
    ((algebraMap (AdjoinRoot irredPoly)[X] (RatFunc (AdjoinRoot irredPoly))).comp
      (Polynomial.mapRingHom (frobenius (AdjoinRoot irredPoly) 2)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((RatFunc.algebraMap_injective (AdjoinRoot irredPoly)).comp
        (Polynomial.map_injective _ frobenius_involutive.injective)))

/-- Definitional unfolding of `CharTwoNoncommDivRing.ratFuncConj`. -/
lemma ratFuncConj_def :
    ratFuncConj = RatFunc.liftRingHom
      ((algebraMap (AdjoinRoot irredPoly)[X] (RatFunc (AdjoinRoot irredPoly))).comp
        (Polynomial.mapRingHom (frobenius (AdjoinRoot irredPoly) 2)))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        ((RatFunc.algebraMap_injective (AdjoinRoot irredPoly)).comp
          (Polynomial.map_injective _ frobenius_involutive.injective))) := rfl

/-- Action of `CharTwoNoncommDivRing.ratFuncConj` on polynomials embedded in $\mathbb{F}_4(X)$. -/
@[simp, grind =]
lemma ratFuncConj_algebraMap (p : (AdjoinRoot irredPoly)[X]) :
    ratFuncConj (algebraMap (AdjoinRoot irredPoly)[X] (RatFunc (AdjoinRoot irredPoly)) p) =
      algebraMap (AdjoinRoot irredPoly)[X] (RatFunc (AdjoinRoot irredPoly))
        (p.map (frobenius (AdjoinRoot irredPoly) 2)) :=
  RatFunc.liftRingHom_algebraMap _ _ p

/-- The involution `CharTwoNoncommDivRing.ratFuncConj` fixes the indeterminate $X$. -/
@[simp, grind =]
lemma ratFuncConj_X : ratFuncConj (RatFunc.X : RatFunc (AdjoinRoot irredPoly)) = RatFunc.X := by
  simpa using ratFuncConj_algebraMap Polynomial.X

/-- The Frobenius endomorphism `CharTwoNoncommDivRing.ratFuncConj` on $\mathbb{F}_4(X)$ is
involutive. -/
lemma ratFuncConj_involutive : Function.Involutive ratFuncConj := fun x ↦ by
  rw [← RatFunc.num_div_denom x, map_div₀ ratFuncConj, map_div₀ ratFuncConj,
    ratFuncConj_algebraMap, ratFuncConj_algebraMap, ratFuncConj_algebraMap, ratFuncConj_algebraMap]
  have hhom : (frobenius (AdjoinRoot irredPoly) 2).comp (frobenius (AdjoinRoot irredPoly) 2) =
      RingHom.id (AdjoinRoot irredPoly) := RingHom.ext fun z ↦ frobenius_involutive z
  have hmap : ∀ p : (AdjoinRoot irredPoly)[X],
      (p.map (frobenius (AdjoinRoot irredPoly) 2)).map (frobenius (AdjoinRoot irredPoly) 2) = p :=
    fun p ↦ by rw [Polynomial.map_map, hhom, Polynomial.map_id]
  rw [hmap, hmap]

/-- The involution `CharTwoNoncommDivRing.ratFuncConj` preserves `RatFunc.intDegree`. -/
@[simp, grind =]
lemma intDegree_ratFuncConj (x : RatFunc (AdjoinRoot irredPoly)) :
    (ratFuncConj x).intDegree = x.intDegree := by
  by_cases hx : x = 0
  · simp [hx]
  have hinj := frobenius_involutive.injective
  have hnum' : algebraMap (AdjoinRoot irredPoly)[X] (RatFunc (AdjoinRoot irredPoly))
      (x.num.map (frobenius (AdjoinRoot irredPoly) 2)) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).mpr
      ((Polynomial.map_ne_zero_iff hinj).mpr (RatFunc.num_ne_zero hx))
  have hden' : algebraMap (AdjoinRoot irredPoly)[X] (RatFunc (AdjoinRoot irredPoly))
      (x.denom.map (frobenius (AdjoinRoot irredPoly) 2)) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).mpr
      ((Polynomial.map_ne_zero_iff hinj).mpr x.denom_ne_zero)
  conv_lhs => rw [← RatFunc.num_div_denom x, map_div₀ ratFuncConj, ratFuncConj_algebraMap,
    ratFuncConj_algebraMap]
  rw [RatFunc.intDegree_div hnum' hden', RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.natDegree_map_eq_of_injective hinj, RatFunc.intDegree]

/-- The rational function field $\mathbb{F}_4(X)$ has prime characteristic $2$. -/
lemma charP_ratFunc : CharP (RatFunc (AdjoinRoot irredPoly)) 2 :=
  charP_of_injective_ringHom (RatFunc.C_injective (K := AdjoinRoot irredPoly)) 2

attribute [local instance] charP_ratFunc

/-- Explicit $2 \times 2$ cyclic-algebra matrix $\begin{pmatrix} a & b \\ X \sigma(b) & \sigma(a)
\end{pmatrix}$ over $\mathbb{F}_4(X)$. -/
noncomputable def mkMatrix (a b : RatFunc (AdjoinRoot irredPoly)) :
    Matrix (Fin 2) (Fin 2) (RatFunc (AdjoinRoot irredPoly)) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then RatFunc.X * ratFuncConj b else ratFuncConj a)

/-- Definitional unfolding of `CharTwoNoncommDivRing.mkMatrix`. -/
lemma mkMatrix_def (a b : RatFunc (AdjoinRoot irredPoly)) :
    mkMatrix a b = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then a else b)
      else (if j = 0 then RatFunc.X * ratFuncConj b else ratFuncConj a) := rfl

/-- The $(0, 0)$ entry of `CharTwoNoncommDivRing.mkMatrix a b` is $a$. -/
@[simp, grind =]
lemma mkMatrix_apply_zero_zero (a b : RatFunc (AdjoinRoot irredPoly)) : mkMatrix a b 0 0 = a := rfl

/-- The $(0, 1)$ entry of `CharTwoNoncommDivRing.mkMatrix a b` is $b$. -/
@[simp, grind =]
lemma mkMatrix_apply_zero_one (a b : RatFunc (AdjoinRoot irredPoly)) : mkMatrix a b 0 1 = b := rfl

/-- The $(1, 0)$ entry of `CharTwoNoncommDivRing.mkMatrix a b` is $X \sigma(b)$. -/
@[simp, grind =]
lemma mkMatrix_apply_one_zero (a b : RatFunc (AdjoinRoot irredPoly)) :
    mkMatrix a b 1 0 = RatFunc.X * ratFuncConj b := rfl

/-- The $(1, 1)$ entry of `CharTwoNoncommDivRing.mkMatrix a b` is $\sigma(a)$. -/
@[simp, grind =]
lemma mkMatrix_apply_one_one (a b : RatFunc (AdjoinRoot irredPoly)) :
    mkMatrix a b 1 1 = ratFuncConj a := rfl

/-- `CharTwoNoncommDivRing.mkMatrix 1 0` equals the $2 \times 2$ identity matrix. -/
lemma mkMatrix_one : mkMatrix 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every matrix satisfying $M_{1,1} = \sigma(M_{0,0})$ and $M_{1,0} = X \sigma(M_{0,1})$ equals
`mkMatrix (M 0 0) (M 0 1)`. -/
lemma eq_mkMatrix_of_mem {M : Matrix (Fin 2) (Fin 2) (RatFunc (AdjoinRoot irredPoly))}
    (hM : M 1 1 = ratFuncConj (M 0 0) ∧ M 1 0 = RatFunc.X * ratFuncConj (M 0 1)) :
    M = mkMatrix (M 0 0) (M 0 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2]

/-- Multiplication law for $2 \times 2$ cyclic-algebra matrices over $\mathbb{F}_4(X)$. -/
lemma mkMatrix_mul_mkMatrix (a b c d : RatFunc (AdjoinRoot irredPoly)) :
    mkMatrix a b * mkMatrix c d =
      mkMatrix (a * c + RatFunc.X * b * ratFuncConj d) (a * d + b * ratFuncConj c) := by
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  · rw [Matrix.mul_apply, Fin.sum_univ_two, mkMatrix_apply_zero_zero, mkMatrix_apply_zero_one,
      mkMatrix_apply_zero_zero, mkMatrix_apply_one_zero, mkMatrix_apply_zero_zero]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, mkMatrix_apply_zero_zero, mkMatrix_apply_zero_one,
      mkMatrix_apply_zero_one, mkMatrix_apply_one_one, mkMatrix_apply_zero_one]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, mkMatrix_apply_one_zero, mkMatrix_apply_one_one,
      mkMatrix_apply_zero_zero, mkMatrix_apply_one_zero, mkMatrix_apply_one_zero, map_add, map_mul,
      map_mul, ratFuncConj_involutive c]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, mkMatrix_apply_one_zero, mkMatrix_apply_one_one,
      mkMatrix_apply_zero_one, mkMatrix_apply_one_one, mkMatrix_apply_one_one, map_add, map_mul,
      map_mul, map_mul, ratFuncConj_X, ratFuncConj_involutive d]
    ring

/-- The cyclic quaternion subring of $M_2(\mathbb{F}_4(X))$ consisting of matrices
$\begin{pmatrix} a & b \\ X \sigma(b) & \sigma(a) \end{pmatrix}$. -/
noncomputable def matrixSubring :
    Subring (Matrix (Fin 2) (Fin 2) (RatFunc (AdjoinRoot irredPoly))) where
  carrier := {M | M 1 1 = ratFuncConj (M 0 0) ∧ M 1 0 = RatFunc.X * ratFuncConj (M 0 1)}
  mul_mem' {M N} hM hN := by
    rw [eq_mkMatrix_of_mem hM, eq_mkMatrix_of_mem hN, mkMatrix_mul_mkMatrix]
    exact ⟨mkMatrix_apply_one_one _ _, mkMatrix_apply_one_zero _ _⟩
  one_mem' := by simp
  add_mem' {M N} hM hN := ⟨by simp [hM.1, hN.1], by simp [hM.2, hN.2, mul_add]⟩
  zero_mem' := by simp
  neg_mem' {M} hM := ⟨by simp [hM.1], by simp [hM.2]⟩

/-- Underlying carrier set of `CharTwoNoncommDivRing.matrixSubring`. -/
lemma matrixSubring_def :
    (matrixSubring : Set (Matrix (Fin 2) (Fin 2) (RatFunc (AdjoinRoot irredPoly)))) =
      {M | M 1 1 = ratFuncConj (M 0 0) ∧ M 1 0 = RatFunc.X * ratFuncConj (M 0 1)} := rfl

/-- Membership characterization for `CharTwoNoncommDivRing.matrixSubring`. -/
@[simp, grind =]
lemma mem_matrixSubring_iff {M : Matrix (Fin 2) (Fin 2) (RatFunc (AdjoinRoot irredPoly))} :
    M ∈ matrixSubring ↔
      M 1 1 = ratFuncConj (M 0 0) ∧ M 1 0 = RatFunc.X * ratFuncConj (M 0 1) := Iff.rfl

/-- Every matrix `CharTwoNoncommDivRing.mkMatrix a b` lies in `matrixSubring`. -/
lemma mkMatrix_mem (a b : RatFunc (AdjoinRoot irredPoly)) : mkMatrix a b ∈ matrixSubring :=
  ⟨mkMatrix_apply_one_one a b, mkMatrix_apply_one_zero a b⟩

/-- Reduced-norm nonvanishing: $a \sigma(a) + X b \sigma(b) \ne 0$ whenever $a \ne 0$ or $b \ne 0$
in $\mathbb{F}_4(X)$. -/
lemma norm_ne_zero {a b : RatFunc (AdjoinRoot irredPoly)} (hab : a ≠ 0 ∨ b ≠ 0) :
    a * ratFuncConj a + RatFunc.X * b * ratFuncConj b ≠ 0 := by
  have hX0 : (RatFunc.X : RatFunc (AdjoinRoot irredPoly)) ≠ 0 := RatFunc.X_ne_zero
  by_cases ha : a = 0
  · rcases hab with ha' | hb
    · exact False.elim (ha' ha)
    · have hσb : ratFuncConj b ≠ 0 := (map_ne_zero_iff _ ratFuncConj_involutive.injective).mpr hb
      simpa [ha] using mul_ne_zero (mul_ne_zero hX0 hb) hσb
  · by_cases hb : b = 0
    · have hσa : ratFuncConj a ≠ 0 := (map_ne_zero_iff _ ratFuncConj_involutive.injective).mpr ha
      simpa [hb] using mul_ne_zero ha hσa
    · intro hsum
      have heq : a * ratFuncConj a = RatFunc.X * b * ratFuncConj b := by
        rw [eq_neg_of_add_eq_zero_left hsum, CharTwo.neg_eq]
      have hσa : ratFuncConj a ≠ 0 := (map_ne_zero_iff _ ratFuncConj_involutive.injective).mpr ha
      have hσb : ratFuncConj b ≠ 0 := (map_ne_zero_iff _ ratFuncConj_involutive.injective).mpr hb
      have hdeg := congrArg RatFunc.intDegree heq
      rw [RatFunc.intDegree_mul ha hσa, RatFunc.intDegree_mul (mul_ne_zero hX0 hb) hσb,
        RatFunc.intDegree_mul hX0 hb, RatFunc.intDegree_X, intDegree_ratFuncConj,
        intDegree_ratFuncConj] at hdeg
      omega

end CharTwoNoncommDivRing

/-- Explicit noncommutative division ring of characteristic $2$, realized as the cyclic quaternion
algebra $(\mathbb{F}_4(X)/\mathbb{F}_2(X), \sigma, X)$ inside $M_2(\mathbb{F}_4(X))$. -/
def CharTwoNoncommDivRing : Type := ↥CharTwoNoncommDivRing.matrixSubring

namespace CharTwoNoncommDivRing

attribute [local instance] fact_irreducible_irredPoly charP_adjoinRoot charP_ratFunc

/- `CharTwoNoncommDivRing` is a semireducible `def` with no prior algebraic instances; this is its
canonical `DivisionRing` structure. -/
/-- Canonical division ring structure on `CharTwoNoncommDivRing`. -/
noncomputable instance instDivisionRing : DivisionRing CharTwoNoncommDivRing := by
  let rInst : Ring CharTwoNoncommDivRing := matrixSubring.toRing
  let nInst : Nontrivial CharTwoNoncommDivRing :=
    ⟨⟨⟨0, matrixSubring.zero_mem⟩, ⟨1, matrixSubring.one_mem⟩, fun h ↦
      zero_ne_one (α := RatFunc (AdjoinRoot irredPoly))
        (congrArg (fun x : CharTwoNoncommDivRing ↦ x.1 0 0) h)⟩⟩
  refine @DivisionRing.ofIsUnitOrEqZero CharTwoNoncommDivRing nInst rInst fun x ↦ ?_
  rcases x with ⟨M, hM⟩
  by_cases h0 : M 0 0 = 0 ∧ M 0 1 = 0
  · refine Or.inr (Subtype.ext (show M = 0 from ?_))
    ext i j; fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2, h0.1, h0.2]
  · refine Or.inl ?_
    let a := M 0 0
    let b := M 0 1
    let Δ := a * ratFuncConj a + RatFunc.X * b * ratFuncConj b
    have hΔ0 : Δ ≠ 0 := norm_ne_zero (by tauto : a ≠ 0 ∨ b ≠ 0)
    have hσΔ : ratFuncConj Δ = Δ := by
      simp only [Δ, map_add, map_mul, ratFuncConj_X, ratFuncConj_involutive _]
      ring
    have ha : M 0 0 = a := rfl
    have hb : M 0 1 = b := rfl
    let N := mkMatrix (ratFuncConj a / Δ) (b / Δ)
    have hMN : M * N = 1 := by
      rw [eq_mkMatrix_of_mem hM, ha, hb]
      dsimp only [N]
      rw [mkMatrix_mul_mkMatrix, map_div₀, map_div₀, hσΔ, ratFuncConj_involutive]
      have h1 : a * (ratFuncConj a / Δ) + RatFunc.X * b * (ratFuncConj b / Δ) = 1 := by
        rw [show a * (ratFuncConj a / Δ) + RatFunc.X * b * (ratFuncConj b / Δ) = Δ / Δ by
          dsimp only [Δ]; ring, div_self hΔ0]
      have h2 : a * (b / Δ) + b * (a / Δ) = 0 := by
        rw [show a * (b / Δ) + b * (a / Δ) = (a * b + a * b) / Δ by ring,
          CharTwo.add_self_eq_zero, zero_div]
      rw [h1, h2, mkMatrix_one]
    have hNM : N * M = 1 := by
      rw [eq_mkMatrix_of_mem hM, ha, hb]
      dsimp only [N]
      rw [mkMatrix_mul_mkMatrix]
      have h1 : ratFuncConj a / Δ * a + RatFunc.X * (b / Δ) * ratFuncConj b = 1 := by
        rw [show ratFuncConj a / Δ * a + RatFunc.X * (b / Δ) * ratFuncConj b = Δ / Δ by
          dsimp only [Δ]; ring, div_self hΔ0]
      have h2 : ratFuncConj a / Δ * b + b / Δ * ratFuncConj a = 0 := by
        rw [show ratFuncConj a / Δ * b + b / Δ * ratFuncConj a =
          (ratFuncConj a * b + ratFuncConj a * b) / Δ by ring,
          CharTwo.add_self_eq_zero, zero_div]
      rw [h1, h2, mkMatrix_one]
    exact ⟨@Units.mk _ rInst.toMonoid ⟨M, hM⟩ ⟨N, mkMatrix_mem _ _⟩
      (Subtype.ext hMN) (Subtype.ext hNM), rfl⟩

/-- Canonical injective ring homomorphism embedding `CharTwoNoncommDivRing` into
$M_2(\mathbb{F}_4(X))$. -/
noncomputable def toMatrix :
    CharTwoNoncommDivRing →+* Matrix (Fin 2) (Fin 2) (RatFunc (AdjoinRoot irredPoly)) where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `CharTwoNoncommDivRing.toMatrix`. -/
lemma toMatrix_def :
    toMatrix =
      { toFun := fun x ↦ x.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl } := rfl

/-- Applying `CharTwoNoncommDivRing.toMatrix` extracts the underlying $2 \times 2$ matrix. -/
@[simp, grind =]
lemma toMatrix_apply (x : CharTwoNoncommDivRing) : toMatrix x = x.1 := rfl

/-- The matrix embedding `CharTwoNoncommDivRing.toMatrix` is injective. -/
lemma toMatrix_injective : Function.Injective toMatrix :=
  fun _ _ h ↦ Subtype.ext (by simpa only [toMatrix_apply] using h)

/- `CharTwoNoncommDivRing` inherits characteristic `2` via its injective ring embedding into
$M_2(\mathbb{F}_4(X))$. -/
/-- `CharTwoNoncommDivRing` has prime characteristic $2$. -/
instance instCharPTwo : CharP CharTwoNoncommDivRing 2 := by
  refine ⟨fun n ↦ ?_⟩
  rw [← toMatrix_injective.eq_iff, map_natCast, map_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrArg (fun M ↦ M 0 0) h
    simp only [Matrix.natCast_apply, ↓reduceIte, Matrix.zero_apply] at h00
    exact (CharP.cast_eq_zero_iff (RatFunc (AdjoinRoot irredPoly)) 2 n).mp h00
  · have hn : (n : RatFunc (AdjoinRoot irredPoly)) = 0 :=
      (CharP.cast_eq_zero_iff (RatFunc (AdjoinRoot irredPoly)) 2 n).mpr h
    ext i j
    simp [Matrix.natCast_apply, hn]

/-- The non-central diagonal element
$\begin{pmatrix} \omega & 0 \\ 0 & \sigma(\omega) \end{pmatrix}$ of `CharTwoNoncommDivRing`, where
$\omega \in \mathbb{F}_4$ satisfies $\omega^2 = \omega + 1$. -/
noncomputable def diagRoot : CharTwoNoncommDivRing :=
  ⟨mkMatrix (RatFunc.C (AdjoinRoot.root irredPoly)) 0, mkMatrix_mem _ _⟩

/-- Definitional unfolding of `CharTwoNoncommDivRing.diagRoot`. -/
lemma diagRoot_def :
    diagRoot = ⟨mkMatrix (RatFunc.C (AdjoinRoot.root irredPoly)) 0, mkMatrix_mem _ _⟩ := rfl

/-- Matrix image of `CharTwoNoncommDivRing.diagRoot`. -/
lemma toMatrix_diagRoot :
    toMatrix diagRoot = mkMatrix (RatFunc.C (AdjoinRoot.root irredPoly)) 0 := rfl

/-- The off-diagonal basis element $\begin{pmatrix} 0 & 1 \\ X & 0 \end{pmatrix}$ of
`CharTwoNoncommDivRing`. -/
noncomputable def offDiag : CharTwoNoncommDivRing := ⟨mkMatrix 0 1, mkMatrix_mem 0 1⟩

/-- Definitional unfolding of `CharTwoNoncommDivRing.offDiag`. -/
lemma offDiag_def : offDiag = ⟨mkMatrix 0 1, mkMatrix_mem 0 1⟩ := rfl

/-- Matrix image of `CharTwoNoncommDivRing.offDiag`. -/
lemma toMatrix_offDiag : toMatrix offDiag = mkMatrix 0 1 := rfl

/-- The off-diagonal element `CharTwoNoncommDivRing.offDiag` is nonzero. -/
theorem offDiag_ne_zero : offDiag ≠ 0 := by
  intro h
  have h01 := congrArg (fun x ↦ toMatrix x 0 1) h
  rw [toMatrix_offDiag, map_zero, mkMatrix_apply_zero_one, Matrix.zero_apply] at h01
  exact one_ne_zero h01

/-- The off-diagonal element `CharTwoNoncommDivRing.offDiag` is distinct from $1$. -/
theorem offDiag_ne_one : offDiag ≠ 1 := by
  intro h
  have h00 := congrArg (fun x ↦ toMatrix x 0 0) h
  rw [toMatrix_offDiag, map_one, mkMatrix_apply_zero_zero, Matrix.one_apply_eq] at h00
  exact zero_ne_one h00

/-- The diagonal element `CharTwoNoncommDivRing.diagRoot` does not lie in the center of
`CharTwoNoncommDivRing`. -/
theorem diagRoot_not_mem_center : diagRoot ∉ Subring.center CharTwoNoncommDivRing := by
  intro hmem
  let ω := AdjoinRoot.root irredPoly
  have huv := congrArg (fun x ↦ toMatrix x 0 1) (Subring.mem_center_iff.mp hmem offDiag)
  rw [map_mul, map_mul, toMatrix_diagRoot, toMatrix_offDiag] at huv
  have hC : ratFuncConj (RatFunc.C ω) = RatFunc.C (frobenius (AdjoinRoot irredPoly) 2 ω) := by
    simpa using ratFuncConj_algebraMap (Polynomial.C ω)
  rw [mkMatrix_mul_mkMatrix, mkMatrix_mul_mkMatrix, mkMatrix_apply_zero_one,
    mkMatrix_apply_zero_one, hC] at huv
  simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at huv
  have hω := RatFunc.C_injective huv
  rw [frobenius_def, root_sq] at hω
  exact one_ne_zero (add_eq_left.mp hω)

/-- Every element commuting with `CharTwoNoncommDivRing.diagRoot` has vanishing $(0, 1)$ matrix
entry. -/
lemma toMatrix_zero_one_eq_zero_of_mem_centralizer_diagRoot {x : CharTwoNoncommDivRing}
    (hx : x ∈ Subfield.setCentralizer ({diagRoot} : Set CharTwoNoncommDivRing)) :
    toMatrix x 0 1 = 0 := by
  let ω := AdjoinRoot.root irredPoly
  have hcomm : diagRoot * x = x * diagRoot :=
    Subfield.mem_setCentralizer_iff.mp hx diagRoot (Set.mem_singleton _)
  have h01 := congrArg (fun z ↦ toMatrix z 0 1) hcomm
  have hxM : toMatrix x = mkMatrix (toMatrix x 0 0) (toMatrix x 0 1) := eq_mkMatrix_of_mem x.2
  rw [map_mul, map_mul, toMatrix_diagRoot, hxM] at h01
  have hC : ratFuncConj (RatFunc.C ω) = RatFunc.C ω + 1 := by
    have h1 : ratFuncConj (RatFunc.C ω) = RatFunc.C (frobenius (AdjoinRoot irredPoly) 2 ω) := by
      simpa using ratFuncConj_algebraMap (Polynomial.C ω)
    rw [h1, frobenius_def, root_sq, map_add, map_one]
  rw [mkMatrix_mul_mkMatrix, mkMatrix_mul_mkMatrix, mkMatrix_apply_zero_one,
    mkMatrix_apply_zero_one, hC] at h01
  simp only [zero_mul, mul_zero, add_zero, zero_add] at h01
  dsimp only [ω] at h01
  linear_combination -h01

/- Elements commuting with `CharTwoNoncommDivRing.diagRoot` have vanishing $(0, 1)$ entry and hence
are diagonal matrices over the commutative rational function field $\mathbb{F}_4(X)$. -/
/-- The centralizer subfield of `CharTwoNoncommDivRing.diagRoot` in `CharTwoNoncommDivRing` is
multiplicatively commutative. -/
scoped instance instIsMulCommutativeCentralizerDiagRoot :
    IsMulCommutative (Subfield.setCentralizer ({diagRoot} : Set CharTwoNoncommDivRing)) :=
  isMulCommutative_iff.mpr fun x y ↦ Subtype.ext <| toMatrix_injective <| by
    have hx0 := toMatrix_zero_one_eq_zero_of_mem_centralizer_diagRoot x.2
    have hy0 := toMatrix_zero_one_eq_zero_of_mem_centralizer_diagRoot y.2
    have hxM : toMatrix x.1 = mkMatrix (toMatrix x.1 0 0) 0 := by
      rw [← hx0]; exact eq_mkMatrix_of_mem x.1.2
    have hyM : toMatrix y.1 = mkMatrix (toMatrix y.1 0 0) 0 := by
      rw [← hy0]; exact eq_mkMatrix_of_mem y.1.2
    rw [Subfield.coe_mul, Subfield.coe_mul, map_mul, map_mul, hxM, hyM,
      mkMatrix_mul_mkMatrix, mkMatrix_mul_mkMatrix]
    simp [mul_comm]

/-- `CharTwoNoncommDivRing` is not multiplicatively commutative. -/
theorem not_isMulCommutative : ¬ IsMulCommutative CharTwoNoncommDivRing := fun h ↦
  diagRoot_not_mem_center
    (Subring.mem_center_iff.mpr fun x ↦ isMulCommutative_iff.mp h x diagRoot)

/-- `CharTwoNoncommDivRing` is infinite. -/
theorem infinite : Infinite CharTwoNoncommDivRing :=
  DivisionRing.infinite_of_not_isMulCommutative not_isMulCommutative

/-- For every $k \ge 1$, not every $k$-th power in `CharTwoNoncommDivRing` lies in the center. -/
theorem not_forall_pow_mem_center {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ x : CharTwoNoncommDivRing, x ^ k ∈ Subring.center CharTwoNoncommDivRing :=
  mt (DivisionRing.isMulCommutative_of_pow_mem_center hk) not_isMulCommutative

/-- For every $k \ge 1$, `CharTwoNoncommDivRing` admits a nonzero element $x$ with $x^k \ne 1$. -/
theorem exists_ne_zero_pow_ne_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : CharTwoNoncommDivRing, x ≠ 0 ∧ x ^ k ≠ 1 :=
  DivisionRing.exists_ne_zero_pow_ne_one_of_not_isMulCommutative not_isMulCommutative hk

end CharTwoNoncommDivRing

end CyclicQuaternionConstruction
