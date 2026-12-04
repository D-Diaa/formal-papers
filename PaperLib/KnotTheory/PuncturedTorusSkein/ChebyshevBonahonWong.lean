module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.LatticeTorus
public import PaperLib.KnotTheory.PuncturedTorusSkein.ChebyshevBasis
public import PaperLib.LowDimTopology.QuantumInvariant.QuantumSkeinTQFT

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chebyshev–Frobenius Homomorphisms and Bonahon–Wong Quantum Trace on $K_A(\Sigma_{1,1})$

This module develops the classical character-ring specialization, quantum-torus embeddings,
Bonahon–Wong quantum trace, miraculous root-of-unity Chebyshev cancellation, and injective
Chebyshev–Frobenius central homomorphisms for the Kauffman bracket skein algebras of $T^2$ and
$\Sigma_{1,1}$ under standard Lean axioms:

1. **Classical Limit $K_{-1}(\Sigma_{1,1})$ and $\mathrm{SL}_2(R)$ Character Evaluation**:
   `PuncturedTorusSkein R (-1)` is commutative, isomorphic to `MvPolynomial (Fin 3) R`, and admits
   Bullock's conjugation-invariant trace evaluation `evalSl2Pair` on $\mathrm{SL}_2(R)^2$.
2. **Frohman–Gelca Weyl Quantum Torus Embedding of $K_A(T^2)$**:
   `torusToWeylAlgHom` embeds `TorusSkein R A` split-$R$-linearly into `WeylQuantumTorus R A`,
   yielding `IsDomain (TorusSkein R A)` and injectivity of `QuantumSkein.chebyshevFrobeniusHom`.
3. **Chekhov–Fock Quantum Teichmüller Algebra and Bonahon–Wong Quantum Trace**:
   `quantumTrace R ω : PuncturedTorusSkein R (ω ^ 2) →ₐ[R] ChekhovFockTorus R ω` intertwines
   `uTwist`, maps `boundaryLoop` to $E(2,2,2) + E(-2,-2,-2)$, and is unconditionally injective.
4. **Miraculous Cancellation and Punctured-Torus Chebyshev–Frobenius Central Homomorphism**:
   When $\omega^8$ is a primitive $N$-th root of unity ($N \ge 1$) over a domain $R$, Chebyshev
   polynomials $C_N$ exhibit miraculous cancellation on `quantumTraceX/Y/Z`, inducing the injective
   map `puncturedTorusChebyshevFrobenius`, compatible with `fillPunctureAlgHom`, threading
   `boundaryLoop` by $C_N$, and central when $\omega^{4N} = 1$ (witnessed at $N = 3$).

## Main declarations

* `PaperLib.KnotTheory.PuncturedTorusSkein.instCommRingNegOne`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.classicalSkeinAlgEquivMvPoly`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.evalSl2Pair`: classical limit and $\mathrm{SL}_2(R)$
  evaluation.
* `PaperLib.KnotTheory.PuncturedTorusSkein.WeylQuantumTorus`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.torusToWeylAlgHom`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.torusToWeylAlgHom_injective`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.isDomain_torusSkein`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.torusChebyshevFrobenius_injective`: Weyl embedding of
  $K_A(T^2)$.
* `PaperLib.KnotTheory.PuncturedTorusSkein.chekhovFockForm`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.ChekhovFockTorus`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.chekhovFockTwist`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.quantumTrace`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.quantumTrace_injective`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.isDomain_puncturedTorusSkein_sq`: Bonahon–Wong quantum
  trace.
* `PaperLib.KnotTheory.PuncturedTorusSkein.congrParam`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.cfScaleHom`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.miraculousCancellation_x`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.puncturedTorusChebyshevFrobenius`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.puncturedTorusChebyshevFrobenius_injective`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.fillPunctureAlgHom_puncturedTorusChebyshevFrobenius`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.puncturedTorusChebyshevFrobenius_boundaryLoop`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.puncturedTorusChebyshevFrobenius_mem_center`,
  `PaperLib.KnotTheory.PuncturedTorusSkein.bonahon_wong_cubic_root_witness`: punctured-torus
  Frobenius map.
-/

public section

open QuantumTorus KnotTheory KnotTheory.PuncturedTorusSkein

namespace PaperLib.KnotTheory.PuncturedTorusSkein

/-! ### 1. Classical Limit $K_{-1}(\Sigma_{1,1})$ and $\mathrm{SL}_2(R)$ Character Evaluation -/

section ClassicalLimit

variable {R : Type*} [CommRing R]

private lemma neg_one_unit_sq : ((-1 : Rˣ) ^ 2 : Rˣ) = 1 := Units.ext (by norm_num)
private lemma neg_one_unit_zpow_neg_two : ((-1 : Rˣ) ^ (-2 : ℤ) : Rˣ) = 1 :=
  Units.ext (by simp [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg])
private lemma neg_one_unit_inv : ((-1 : Rˣ)⁻¹ : Rˣ) = -1 :=
  inv_eq_of_mul_eq_one_right (Units.ext (by norm_num))

/-- At the classical parameter `A = -1`, the quantum difference `qDiffSq (-1)` vanishes. -/
@[simp, grind =] theorem qDiffSq_neg_one : qDiffSq (-1 : Rˣ) = 0 := by
  rw [qDiffSq_def, neg_one_unit_sq, neg_one_unit_zpow_neg_two, sub_self]

private lemma comm_of_qCommutator_neg_one {B : Type*} [Ring B] [Algebra R B] {u v : B}
    (h : qCommutator (-1 : Rˣ) u v = 0) : u * v = v * u := by
  rwa [qCommutator_def, neg_one_unit_inv, Units.val_neg, Units.val_one, neg_one_smul, neg_one_smul,
    sub_neg_eq_add, neg_add_eq_zero] at h
private lemma qCommutator_neg_one_of_comm {B : Type*} [CommRing B] [Algebra R B] (u v c : B) :
    qCommutator (-1 : Rˣ) u v = qDiffSq (-1 : Rˣ) • c := by
  rw [qCommutator_def, qDiffSq_neg_one, zero_smul, neg_one_unit_inv, Units.val_neg, Units.val_one,
    neg_one_smul, neg_one_smul, mul_comm v u, sub_self]
private lemma comm_all_of_comm_xyz {u : PuncturedTorusSkein R (-1)}
    (hx : u * x (-1) = x (-1) * u) (hy : u * y (-1) = y (-1) * u)
    (hz : u * z (-1) = z (-1) * u) (v : PuncturedTorusSkein R (-1)) : u * v = v * u := by
  induction v using induction with
  | grade0 r => exact (Algebra.commutes r u).symm
  | hx => exact hx
  | hy => exact hy
  | hz => exact hz
  | add _ _ ha hb => rw [mul_add, add_mul, ha, hb]
  | mul _ _ ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

/-- At `A = -1`, multiplication in `PuncturedTorusSkein R (-1)` is commutative over any `R`. -/
theorem mul_comm_neg_one (a b : PuncturedTorusSkein R (-1)) : a * b = b * a := by
  have hxy : x (R := R) (-1) * y (-1) = y (-1) * x (-1) :=
    comm_of_qCommutator_neg_one (by rw [qCommutator_x_y, qDiffSq_neg_one, zero_smul])
  have hzx : z (R := R) (-1) * x (-1) = x (-1) * z (-1) :=
    comm_of_qCommutator_neg_one (by rw [qCommutator_z_x, qDiffSq_neg_one, zero_smul])
  have hyz : y (R := R) (-1) * z (-1) = z (-1) * y (-1) :=
    comm_of_qCommutator_neg_one (by rw [qCommutator_y_z, qDiffSq_neg_one, zero_smul])
  induction a using induction with
  | grade0 r => exact Algebra.commutes r b
  | hx => exact comm_all_of_comm_xyz rfl hxy hzx.symm b
  | hy => exact comm_all_of_comm_xyz hxy.symm rfl hyz b
  | hz => exact comm_all_of_comm_xyz hzx hyz.symm rfl b
  | add _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | mul _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- Commutative ring structure on `PuncturedTorusSkein R (-1)`. -/
noncomputable instance instCommRingNegOne : CommRing (PuncturedTorusSkein R (-1)) :=
  { (inferInstance : Ring (PuncturedTorusSkein R (-1))) with mul_comm := mul_comm_neg_one }

end ClassicalLimit

section ClassicalEval
/-- **Bullock–Przytycki Classical Punctured-Torus Isomorphism**: `PuncturedTorusSkein R (-1)` is
canonically isomorphic as an `R`-algebra to `MvPolynomial (Fin 3) R`. -/
noncomputable def classicalSkeinAlgEquivMvPoly (R : Type*) [CommRing R] :
    PuncturedTorusSkein R (-1) ≃ₐ[R] MvPolynomial (Fin 3) R :=
  let toPoly : PuncturedTorusSkein R (-1) →ₐ[R] MvPolynomial (Fin 3) R :=
    liftOfTriple (-1 : Rˣ) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
      (qCommutator_neg_one_of_comm _ _ _) (qCommutator_neg_one_of_comm _ _ _)
      (qCommutator_neg_one_of_comm _ _ _)
  let ofPoly : MvPolynomial (Fin 3) R →ₐ[R] PuncturedTorusSkein R (-1) :=
    MvPolynomial.aeval ![x (-1), y (-1), z (-1)]
  AlgEquiv.ofAlgHom toPoly ofPoly
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [toPoly, ofPoly])
    (hom_ext (by simp [toPoly, ofPoly]) (by simp [toPoly, ofPoly]) (by simp [toPoly, ofPoly]))

/-- Image of `x (-1)` under `classicalSkeinAlgEquivMvPoly`. -/
@[simp, grind =] theorem classicalSkeinAlgEquivMvPoly_x (R : Type*) [CommRing R] :
    classicalSkeinAlgEquivMvPoly R (x (-1)) = MvPolynomial.X 0 := by
  simp [classicalSkeinAlgEquivMvPoly]
/-- Image of `y (-1)` under `classicalSkeinAlgEquivMvPoly`. -/
@[simp, grind =] theorem classicalSkeinAlgEquivMvPoly_y (R : Type*) [CommRing R] :
    classicalSkeinAlgEquivMvPoly R (y (-1)) = MvPolynomial.X 1 := by
  simp [classicalSkeinAlgEquivMvPoly]
/-- Image of `z (-1)` under `classicalSkeinAlgEquivMvPoly`. -/
@[simp, grind =] theorem classicalSkeinAlgEquivMvPoly_z (R : Type*) [CommRing R] :
    classicalSkeinAlgEquivMvPoly R (z (-1)) = MvPolynomial.X 2 := by
  simp [classicalSkeinAlgEquivMvPoly]

/-- Bullock's signed $\mathrm{SL}_2(R)$ representation evaluation homomorphism on
`PuncturedTorusSkein R (-1)` sending `(x, y, z) ↦ (-tr M, -tr N, -tr(M N))`. -/
noncomputable def evalSl2Pair (R : Type*) [CommRing R]
    (M N : Matrix.SpecialLinearGroup (Fin 2) R) : PuncturedTorusSkein R (-1) →ₐ[R] R :=
  liftOfTriple (-1 : Rˣ) (-CharacterVariety.sl2Trace M)
    (-CharacterVariety.sl2Trace N) (-CharacterVariety.sl2Trace (M * N))
    (qCommutator_neg_one_of_comm _ _ _)
    (qCommutator_neg_one_of_comm _ _ _) (qCommutator_neg_one_of_comm _ _ _)
/-- Evaluation of `evalSl2Pair` on `x (-1)`. -/
@[simp, grind =] theorem evalSl2Pair_x (R : Type*) [CommRing R]
    (M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    evalSl2Pair R M N (x (-1)) = -CharacterVariety.sl2Trace M := by simp [evalSl2Pair]
/-- Evaluation of `evalSl2Pair` on `y (-1)`. -/
@[simp, grind =] theorem evalSl2Pair_y (R : Type*) [CommRing R]
    (M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    evalSl2Pair R M N (y (-1)) = -CharacterVariety.sl2Trace N := by simp [evalSl2Pair]
/-- Evaluation of `evalSl2Pair` on `z (-1)`. -/
@[simp, grind =] theorem evalSl2Pair_z (R : Type*) [CommRing R]
    (M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    evalSl2Pair R M N (z (-1)) = -CharacterVariety.sl2Trace (M * N) := by
  simp [evalSl2Pair]

/-- Evaluation of `evalSl2Pair` on `zAlt (-1)` recovers `-tr(M N⁻¹)`. -/
@[simp, grind =]
theorem evalSl2Pair_zAlt (R : Type*) [CommRing R] (M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    evalSl2Pair R M N (zAlt (-1)) = -CharacterVariety.sl2Trace (M * N⁻¹) := by
  rw [zAlt_eq, map_sub, map_smul, map_smul, map_mul, evalSl2Pair_x, evalSl2Pair_y, evalSl2Pair_z,
    neg_one_unit_sq, Units.val_neg, Units.val_one, smul_eq_mul, smul_eq_mul]
  linear_combination CharacterVariety.sl2Trace_mul_add_mul_inv M N

/-- Evaluation of `evalSl2Pair` on `boundaryLoop (-1)` recovers `-tr(M N M⁻¹ N⁻¹)`. -/
@[simp, grind =]
theorem evalSl2Pair_boundaryLoop (R : Type*) [CommRing R]
    (M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    evalSl2Pair R M N (boundaryLoop (-1)) =
      -CharacterVariety.sl2Trace (M * N * M⁻¹ * N⁻¹) := by
  rw [boundaryLoop_eq, w_def, map_sub, map_smul, map_one, map_casimirExpr, casimirExpr_def,
    evalSl2Pair_x, evalSl2Pair_y, evalSl2Pair_z, neg_one_unit_sq, neg_one_unit_zpow_neg_two,
    Units.val_neg, Units.val_one]
  simp only [smul_eq_mul]
  linear_combination CharacterVariety.sl2Trace_commutator M N

/-- Simultaneous conjugation in `SL₂(R)` leaves `evalSl2Pair` invariant. -/
theorem evalSl2Pair_conj (R : Type*) [CommRing R] (g M N : Matrix.SpecialLinearGroup (Fin 2) R) :
    evalSl2Pair R (g * M * g⁻¹) (g * N * g⁻¹) = evalSl2Pair R M N := by
  refine hom_ext (by simp) (by simp) ?_
  simp only [evalSl2Pair_z, show g * M * g⁻¹ * (g * N * g⁻¹) = g * (M * N) * g⁻¹ by group,
    CharacterVariety.sl2Trace_conj]

end ClassicalEval

/-! ### 2. Frohman–Gelca Weyl Quantum Torus Embedding and Torus Frobenius Injectivity -/

section WeylEmbedding

/-- The rank-2 Weyl quantum torus `LatticeTorus stdSymplecticFinTwo A⁻¹`. -/
abbrev WeylQuantumTorus (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  LatticeTorus LatticeTorus.stdSymplecticFinTwo A⁻¹

/-- Symmetric Weyl curve element `E(m, l) + E(-m, -l)` in `WeylQuantumTorus R A`. -/
noncomputable def weylCurve (R : Type*) [CommRing R] (A : Rˣ) (m l : ℤ) : WeylQuantumTorus R A :=
  LatticeTorus.monomial ![m, l] + LatticeTorus.monomial ![-m, -l]

private lemma vec2_add (m l u v : ℤ) : (![m, l] : Fin 2 → ℤ) + ![u, v] = ![m + u, l + v] := by
  ext i; fin_cases i <;> rfl
private lemma weylCurve_neg (R : Type*) [CommRing R] (A : Rˣ) (m l : ℤ) :
    weylCurve R A (-m) (-l) = weylCurve R A m l := by simp [weylCurve, add_comm]
private lemma weylCurve_zero_zero (R : Type*) [CommRing R] (A : Rˣ) :
    weylCurve R A 0 0 = (2 : R) • (1 : WeylQuantumTorus R A) := by
  have hz : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
  simp [weylCurve, hz, LatticeTorus.one_def, two_smul]
private lemma weylCurve_mul (R : Type*) [CommRing R] (A : Rˣ) (m l u v : ℤ) :
    weylCurve R A m l * weylCurve R A u v =
      (A ^ (m * v - u * l) : Rˣ) • weylCurve R A (m + u) (l + v) +
        (A ^ (-(m * v - u * l)) : Rˣ) • weylCurve R A (m - u) (l - v) := by
  have hexp (a b c d : ℤ) :
      (A⁻¹ ^ (-LatticeTorus.stdSymplecticFinTwo ![a, b] ![c, d]) : Rˣ) = A ^ (a * d - c * b) := by
    rw [inv_zpow', neg_neg, LatticeTorus.stdSymplecticFinTwo_apply]; congr 1; simp; ring
  rw [weylCurve, weylCurve, weylCurve, weylCurve, add_mul, mul_add, mul_add,
    LatticeTorus.monomial_mul_monomial, LatticeTorus.monomial_mul_monomial,
    LatticeTorus.monomial_mul_monomial, LatticeTorus.monomial_mul_monomial,
    hexp, hexp, hexp, hexp, vec2_add, vec2_add, vec2_add, vec2_add,
    show (-m) * (-v) - (-u) * (-l) = m * v - u * l by ring,
    show m * (-v) - (-u) * l = -(m * v - u * l) by ring,
    show (-m) * v - u * (-l) = -(m * v - u * l) by ring,
    show (![-m + -u, -l + -v] : Fin 2 → ℤ) = ![-(m + u), -(l + v)] by
      ext i; fin_cases i <;> (simp; omega),
    show (![m + -u, l + -v] : Fin 2 → ℤ) = ![m - u, l - v] by
      ext i; fin_cases i <;> (simp; omega),
    show (![-m + u, -l + v] : Fin 2 → ℤ) = ![-(m - u), -(l - v)] by
      ext i; fin_cases i <;> (simp; omega),
    Units.smul_def, Units.smul_def, smul_add, smul_add]
  abel

/-- **Frohman–Gelca Weyl Quantum Torus Homomorphism** `TorusSkein R A →ₐ[R] WeylQuantumTorus R A`.
-/
noncomputable def torusToWeylAlgHom (R : Type*) [CommRing R] (A : Rˣ) :
    TorusSkein R A →ₐ[R] WeylQuantumTorus R A :=
  let φ : TorusSkein R A →ₗ[R] WeylQuantumTorus R A :=
    TorusSkein.liftLinear (R := R) (q := A) 1 (weylCurve R A)
      (weylCurve_neg R A) (weylCurve_zero_zero R A)
  AlgHom.ofLinearMap φ (by rw [← TorusSkein.emptyLink_eq_one]; simp [φ]) fun x y ↦ by
    let lhs : TorusSkein R A →ₗ[R] TorusSkein R A →ₗ[R] WeylQuantumTorus R A :=
      LinearMap.compr₂ (TorusSkein.mulBilin R A) φ
    let rhs : TorusSkein R A →ₗ[R] TorusSkein R A →ₗ[R] WeylQuantumTorus R A :=
      (LinearMap.mul R (WeylQuantumTorus R A)).comp φ |>.compl₂ φ
    suffices h : lhs = rhs from DFunLike.congr_fun (DFunLike.congr_fun h x) y
    refine TorusSkein.linearMap_ext
      (TorusSkein.linearMap_ext (by simp [lhs, rhs, φ]) fun u v ↦ by simp [lhs, rhs, φ])
      fun m l ↦ TorusSkein.linearMap_ext (by simp [lhs, rhs, φ]) fun u v ↦ ?_
    simp only [lhs, rhs, LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LinearMap.mul_apply', ← TorusSkein.mul_def, TorusSkein.curve_mul_curve, map_add]
    rw [Units.smul_def, Units.smul_def, map_smul, map_smul, ← Units.smul_def, ← Units.smul_def]
    simp only [φ, TorusSkein.liftLinear_curve]
    exact (weylCurve_mul R A m l u v).symm

/-- Action of `torusToWeylAlgHom` on curve generators `(m, l)_T`. -/
@[simp, grind =] theorem torusToWeylAlgHom_curve (R : Type*) [CommRing R] (A : Rˣ) (m l : ℤ) :
    torusToWeylAlgHom R A (TorusSkein.curve R A m l) = weylCurve R A m l :=
  TorusSkein.liftLinear_curve (q := A) 1 (weylCurve R A) (weylCurve_neg R A)
    (weylCurve_zero_zero R A) m l

/-- Explicit `R`-linear left inverse to `torusToWeylAlgHom` over arbitrary commutative rings. -/
noncomputable def weylRetractLinear (R : Type*) [CommRing R] (A : Rˣ) :
    WeylQuantumTorus R A →ₗ[R] TorusSkein R A :=
  (LatticeTorus.basisMonomials LatticeTorus.stdSymplecticFinTwo A⁻¹).constr R fun p ↦
    if p 0 = 0 ∧ p 1 = 0 then 1
    else if 0 < p 0 ∨ (p 0 = 0 ∧ 0 < p 1) then TorusSkein.curve R A (p 0) (p 1) else 0

private lemma weylRetractLinear_monomial (R : Type*) [CommRing R] (A : Rˣ) (m l : ℤ) :
    weylRetractLinear R A (LatticeTorus.monomial ![m, l]) =
      if m = 0 ∧ l = 0 then 1
      else if 0 < m ∨ (m = 0 ∧ 0 < l) then TorusSkein.curve R A m l else 0 := by
  rw [weylRetractLinear, ← LatticeTorus.basisMonomials_apply, Module.Basis.constr_basis]; simp

/-- `weylRetractLinear R A` splits `torusToWeylAlgHom R A` as an `R`-linear map. -/
theorem weylRetractLinear_comp_torusToWeyl (R : Type*) [CommRing R] (A : Rˣ) :
    (weylRetractLinear R A).comp (torusToWeylAlgHom R A).toLinearMap = LinearMap.id := by
  apply TorusSkein.linearMap_ext
  · have hz : (1 : WeylQuantumTorus R A) = LatticeTorus.monomial ![0, 0] := by
      rw [LatticeTorus.one_def]; congr 1; ext i; fin_cases i <;> rfl
    simp [TorusSkein.emptyLink_eq_one, hz, weylRetractLinear_monomial]
  · intro m l
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, torusToWeylAlgHom_curve,
      weylCurve, map_add, weylRetractLinear_monomial, LinearMap.id_apply]
    by_cases h0 : m = 0 ∧ l = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp [TorusSkein.emptyLink_eq_one, two_smul]
    · rw [ite_eq_right h0, ite_eq_right (by omega : ¬ (-m = 0 ∧ -l = 0))]
      by_cases hpos : 0 < m ∨ (m = 0 ∧ 0 < l)
      · rw [ite_eq_left hpos, ite_eq_right (by omega : ¬ (0 < -m ∨ (-m = 0 ∧ 0 < -l))), add_zero]
      · rw [ite_eq_right hpos, ite_eq_left (by omega : 0 < -m ∨ (-m = 0 ∧ 0 < -l)), zero_add,
          TorusSkein.curve_neg]

/-- **Unconditional Injectivity of the Frohman–Gelca Homomorphism** over any commutative ring `R`.
-/
theorem torusToWeylAlgHom_injective (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Injective (torusToWeylAlgHom R A) := fun x y hxy ↦ by
  have hx := DFunLike.congr_fun (weylRetractLinear_comp_torusToWeyl R A) x
  have hy := DFunLike.congr_fun (weylRetractLinear_comp_torusToWeyl R A) y
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- Over any commutative domain `R`, `TorusSkein R A` is a domain (`IsDomain`). -/
theorem isDomain_torusSkein (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    IsDomain (TorusSkein R A) := by
  let _ : IsDomain (WeylQuantumTorus R A) :=
    LatticeTorus.isDomain_fin LatticeTorus.isAlternatingForm_stdSymplecticFinTwo A⁻¹
  exact Function.Injective.isDomain (torusToWeylAlgHom R A).toRingHom
    (torusToWeylAlgHom_injective R A)

/-- Lattice-scaling `R`-algebra homomorphism on `WeylQuantumTorus` sending `E(p) ↦ E(N • p)`. -/
noncomputable def weylScaleHom (R : Type*) [CommRing R] (A : Rˣ) (N : ℤ) :
    WeylQuantumTorus R (A ^ (N ^ 2)) →ₐ[R] WeylQuantumTorus R A :=
  LatticeTorus.liftMonomialAlgHom (fun p ↦ LatticeTorus.monomial (N • p))
    (by simp [LatticeTorus.one_def]) fun a b ↦ by
      rw [LatticeTorus.monomial_mul_monomial, smul_add]; congr 2
      rw [inv_zpow', inv_zpow', neg_neg, neg_neg, ← zpow_mul,
        LatticeTorus.stdSymplecticFinTwo_apply, LatticeTorus.stdSymplecticFinTwo_apply]
      congr 1; simp; ring

private lemma weylScaleHom_injective (R : Type*) [CommRing R] (A : Rˣ) {N : ℤ} (hN : N ≠ 0) :
    Function.Injective (weylScaleHom R A N) := by
  have hsmul_inj : Function.Injective (fun p : Fin 2 → ℤ ↦ N • p) := fun p q hpq ↦ by
    ext i; exact mul_left_cancel₀ hN (congrFun hpq i)
  have hcoeff : ∀ (x : WeylQuantumTorus R (A ^ (N ^ 2))) (a : Fin 2 → ℤ),
      LatticeTorus.coeff (N • a) (weylScaleHom R A N x) = LatticeTorus.coeff a x := fun x a ↦ by
    induction x using LatticeTorus.induction_on with
    | zero => simp
    | add u w hu hw => rw [map_add, map_add, map_add, hu, hw]
    | monomial_smul b r =>
      classical
      rw [map_smul, weylScaleHom, LatticeTorus.liftMonomialAlgHom_monomial, map_smul, map_smul,
        LatticeTorus.coeff_monomial, LatticeTorus.coeff_monomial]
      simp only [hsmul_inj.eq_iff]
  rw [injective_iff_map_eq_zero]
  intro x hx; ext a; have hc := hcoeff x a; rw [hx, map_zero] at hc; exact hc.symm

/-- **Unconditional Injectivity of the Closed-Torus Chebyshev–Frobenius Homomorphism** for `N ≠ 0`.
-/
theorem torusChebyshevFrobenius_injective (R : Type*) [CommRing R] (A : Rˣ) {N : ℤ}
    (hN : N ≠ 0) : Function.Injective (QuantumSkein.chebyshevFrobeniusHom R A N) := by
  have hcomm : (torusToWeylAlgHom R A).comp (QuantumSkein.chebyshevFrobeniusHom R A N) =
      (weylScaleHom R A N).comp (torusToWeylAlgHom R (A ^ (N ^ 2))) :=
    TorusSkein.algHom_ext fun m l ↦ by
      simp only [AlgHom.comp_apply, QuantumSkein.chebyshevFrobeniusHom_curve,
        torusToWeylAlgHom_curve, weylCurve, map_add, weylScaleHom,
        LatticeTorus.liftMonomialAlgHom_monomial]
      congr 2 <;> (ext i; fin_cases i <;> simp)
  intro x y hxy
  apply torusToWeylAlgHom_injective R (A ^ (N ^ 2))
  apply weylScaleHom_injective R A hN
  have h1 := DFunLike.congr_fun hcomm x; have h2 := DFunLike.congr_fun hcomm y
  simp only [AlgHom.comp_apply] at h1 h2; rw [← h1, ← h2, hxy]

end WeylEmbedding

/-! ### 3. Chekhov–Fock Quantum Teichmüller Algebra and Bonahon–Wong Quantum Trace -/

section QuantumTrace

/-- The alternating Chekhov–Fock ideal-triangulation intersection form on `Fin 3 → ℤ`. -/
def chekhovFockForm : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) →ₗ[ℤ] ℤ where
  toFun a :=
    { toFun := fun b ↦
        2 * (a 0 * b 1 - a 1 * b 0 + a 1 * b 2 - a 2 * b 1 + a 2 * b 0 - a 0 * b 2)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  map_add' _ _ := by ext b; simp; ring
  map_smul' _ _ := by ext b; simp; ring

/-- `chekhovFockForm` is alternating (`chekhovFockForm a a = 0`). -/
theorem isAlternatingForm_chekhovFockForm : IsAlternatingForm chekhovFockForm := fun a ↦ by
  change 2 * (a 0 * a 1 - a 1 * a 0 + a 1 * a 2 - a 2 * a 1 + a 2 * a 0 - a 0 * a 2) = 0; ring

/-- The Chekhov–Fock quantum Teichmüller algebra `LatticeTorus chekhovFockForm ω` of $\Sigma_{1,1}$.
-/
abbrev ChekhovFockTorus (R : Type*) [CommRing R] (ω : Rˣ) : Type _ :=
  LatticeTorus chekhovFockForm ω

@[simp]
private lemma cfForm_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℤ) :
    chekhovFockForm ![a₀, a₁, a₂] ![b₀, b₁, b₂] =
      2 * (a₀ * b₁ - a₁ * b₀ + a₁ * b₂ - a₂ * b₁ + a₂ * b₀ - a₀ * b₂) := rfl

private lemma vec3_add (a₀ a₁ a₂ b₀ b₁ b₂ : ℤ) :
    (![a₀, a₁, a₂] : Fin 3 → ℤ) + ![b₀, b₁, b₂] = ![a₀ + b₀, a₁ + b₁, a₂ + b₂] := by
  ext i; fin_cases i <;> rfl

private def edgeShiftEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun a := ![a 1, a 2, a 0]
  invFun a := ![a 2, a 0, a 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv a := by ext i; fin_cases i <;> rfl

private lemma chekhovFockForm_edgeShift (a b : Fin 3 → ℤ) :
    chekhovFockForm (edgeShiftEquiv a) (edgeShiftEquiv b) = chekhovFockForm a b := by
  change chekhovFockForm ![a 1, a 2, a 0] ![b 1, b 2, b 0] = _; rw [cfForm_vec3]
  change _ = 2 * (a 0 * b 1 - a 1 * b 0 + a 1 * b 2 - a 2 * b 1 + a 2 * b 0 - a 0 * b 2); ring

/-- Order-three `R`-algebra automorphism of `ChekhovFockTorus R ω` rotating the three ideal edges.
-/
noncomputable def chekhovFockTwist (R : Type*) [CommRing R] (ω : Rˣ) :
    ChekhovFockTorus R ω ≃ₐ[R] ChekhovFockTorus R ω :=
  LatticeTorus.congrAlgEquiv ω edgeShiftEquiv chekhovFockForm_edgeShift

/-- Quantum trace polynomial `E(1, 1, 0) + E(-1, -1, 0) + E(1, -1, 0)` of `x`. -/
noncomputable def quantumTraceX (R : Type*) [CommRing R] (ω : Rˣ) : ChekhovFockTorus R ω :=
  LatticeTorus.monomial ![1, 1, 0] + LatticeTorus.monomial ![-1, -1, 0] +
    LatticeTorus.monomial ![1, -1, 0]

/-- Quantum trace polynomial `E(0, 1, 1) + E(0, -1, -1) + E(0, 1, -1)` of `y`. -/
noncomputable def quantumTraceY (R : Type*) [CommRing R] (ω : Rˣ) : ChekhovFockTorus R ω :=
  LatticeTorus.monomial ![0, 1, 1] + LatticeTorus.monomial ![0, -1, -1] +
    LatticeTorus.monomial ![0, 1, -1]

/-- Quantum trace polynomial `E(1, 0, 1) + E(-1, 0, -1) + E(-1, 0, 1)` of `z`. -/
noncomputable def quantumTraceZ (R : Type*) [CommRing R] (ω : Rˣ) : ChekhovFockTorus R ω :=
  LatticeTorus.monomial ![1, 0, 1] + LatticeTorus.monomial ![-1, 0, -1] +
    LatticeTorus.monomial ![-1, 0, 1]

private lemma edgeShift_vec3 (a b c : ℤ) : edgeShiftEquiv ![a, b, c] = ![b, c, a] := by
  ext i; fin_cases i <;> rfl

private lemma chekhovFockTwist_X (R : Type*) [CommRing R] (ω : Rˣ) :
    chekhovFockTwist R ω (quantumTraceX R ω) = quantumTraceZ R ω := by
  simp [chekhovFockTwist, quantumTraceX, quantumTraceZ, edgeShift_vec3]

private lemma chekhovFockTwist_Y (R : Type*) [CommRing R] (ω : Rˣ) :
    chekhovFockTwist R ω (quantumTraceY R ω) = quantumTraceX R ω := by
  simp [chekhovFockTwist, quantumTraceY, quantumTraceX, edgeShift_vec3]

private lemma chekhovFockTwist_Z (R : Type*) [CommRing R] (ω : Rˣ) :
    chekhovFockTwist R ω (quantumTraceZ R ω) = quantumTraceY R ω := by
  simp [chekhovFockTwist, quantumTraceZ, quantumTraceY, edgeShift_vec3]

private lemma qCommutator_quantumTrace_xy (R : Type*) [CommRing R] (ω : Rˣ) :
    qCommutator (ω ^ 2) (quantumTraceX R ω) (quantumTraceY R ω) =
      qDiffSq (ω ^ 2) • quantumTraceZ R ω := by
  rw [qCommutator_def, qDiffSq_def,
    show ((ω ^ 2 : Rˣ) : R) = (ω ^ (2 : ℤ) : Rˣ).val by simp,
    show ((↑(ω ^ 2)⁻¹ : R)) = (ω ^ (-2 : ℤ) : Rˣ).val by
      rw [show (ω ^ 2)⁻¹ = ω ^ (-2 : ℤ) by group],
    show (((ω ^ 2) ^ 2 : Rˣ) : R) = (ω ^ (4 : ℤ) : Rˣ).val by
      rw [show (ω ^ 2) ^ 2 = ω ^ (4 : ℤ) by group],
    show (((ω ^ 2) ^ (-2 : ℤ) : Rˣ) : R) = (ω ^ (-4 : ℤ) : Rˣ).val by
      rw [show (ω ^ 2) ^ (-2 : ℤ) = ω ^ (-4 : ℤ) by group],
    quantumTraceX, quantumTraceY, quantumTraceZ]
  simp only [add_mul, mul_add, smul_add, sub_smul, smul_smul, LatticeTorus.monomial_mul_monomial,
    vec3_add, cfForm_vec3, ← Units.val_mul, ← zpow_add]
  ext v; apply (ω ^ (12 : ℤ)).isUnit.mul_left_cancel
  simp only [map_add, map_sub, map_smul, smul_eq_mul, mul_add, mul_sub, ← mul_assoc]
  norm_num only; simp only [← Units.val_mul, ← zpow_add]; norm_num only
  simp only [zpow_ofNat, Units.val_pow_eq_pow_val]; ring

private lemma qCommutator_quantumTrace_zx (R : Type*) [CommRing R] (ω : Rˣ) :
    qCommutator (ω ^ 2) (quantumTraceZ R ω) (quantumTraceX R ω) =
      qDiffSq (ω ^ 2) • quantumTraceY R ω := by
  have h := congrArg (chekhovFockTwist R ω).toAlgHom (qCommutator_quantumTrace_xy R ω)
  rw [map_qCommutator, map_smul] at h
  change qCommutator (ω ^ 2) (chekhovFockTwist R ω (quantumTraceX R ω))
      (chekhovFockTwist R ω (quantumTraceY R ω)) =
    qDiffSq (ω ^ 2) • chekhovFockTwist R ω (quantumTraceZ R ω) at h
  rwa [chekhovFockTwist_X, chekhovFockTwist_Y, chekhovFockTwist_Z] at h

private lemma qCommutator_quantumTrace_yz (R : Type*) [CommRing R] (ω : Rˣ) :
    qCommutator (ω ^ 2) (quantumTraceY R ω) (quantumTraceZ R ω) =
      qDiffSq (ω ^ 2) • quantumTraceX R ω := by
  have h := congrArg (chekhovFockTwist R ω).toAlgHom (qCommutator_quantumTrace_zx R ω)
  rw [map_qCommutator, map_smul] at h
  change qCommutator (ω ^ 2) (chekhovFockTwist R ω (quantumTraceZ R ω))
      (chekhovFockTwist R ω (quantumTraceX R ω)) =
    qDiffSq (ω ^ 2) • chekhovFockTwist R ω (quantumTraceY R ω) at h
  rwa [chekhovFockTwist_Z, chekhovFockTwist_X, chekhovFockTwist_Y] at h

/-- **Bonahon–Wong Quantum Trace Homomorphism**
`PuncturedTorusSkein R (ω ^ 2) →ₐ[R] ChekhovFockTorus R ω`. -/
noncomputable def quantumTrace (R : Type*) [CommRing R] (ω : Rˣ) :
    PuncturedTorusSkein R (ω ^ 2) →ₐ[R] ChekhovFockTorus R ω :=
  liftOfTriple (ω ^ 2) (quantumTraceX R ω) (quantumTraceY R ω) (quantumTraceZ R ω)
    (qCommutator_quantumTrace_xy R ω) (qCommutator_quantumTrace_zx R ω)
    (qCommutator_quantumTrace_yz R ω)

/-- Image of `x (ω ^ 2)` under `quantumTrace`. -/
@[simp, grind =]
theorem quantumTrace_x (R : Type*) [CommRing R] (ω : Rˣ) :
    quantumTrace R ω (x (ω ^ 2)) = quantumTraceX R ω := by simp [quantumTrace]

/-- Image of `y (ω ^ 2)` under `quantumTrace`. -/
@[simp, grind =]
theorem quantumTrace_y (R : Type*) [CommRing R] (ω : Rˣ) :
    quantumTrace R ω (y (ω ^ 2)) = quantumTraceY R ω := by simp [quantumTrace]

/-- Image of `z (ω ^ 2)` under `quantumTrace`. -/
@[simp, grind =]
theorem quantumTrace_z (R : Type*) [CommRing R] (ω : Rˣ) :
    quantumTrace R ω (z (ω ^ 2)) = quantumTraceZ R ω := by simp [quantumTrace]

/-- `quantumTrace R ω` intertwines `uTwist (ω ^ 2)` with `chekhovFockTwist R ω`. -/
theorem quantumTrace_uTwist (R : Type*) [CommRing R] (ω : Rˣ)
    (u : PuncturedTorusSkein R (ω ^ 2)) :
    quantumTrace R ω (uTwist (ω ^ 2) u) = chekhovFockTwist R ω (quantumTrace R ω u) :=
  DFunLike.congr_fun
    (hom_ext (by simp [chekhovFockTwist_X]) (by simp [chekhovFockTwist_Y])
      (by simp [chekhovFockTwist_Z]) :
      (quantumTrace R ω).comp (uTwist (ω ^ 2)).toAlgHom =
        (chekhovFockTwist R ω).toAlgHom.comp (quantumTrace R ω)) u

/-- `quantumTrace R ω` maps `boundaryLoop (ω ^ 2)` to `E(2, 2, 2) + E(-2, -2, -2)`. -/
@[simp, grind =]
theorem quantumTrace_boundaryLoop (R : Type*) [CommRing R] (ω : Rˣ) :
    quantumTrace R ω (boundaryLoop (ω ^ 2)) =
      LatticeTorus.monomial ![2, 2, 2] + LatticeTorus.monomial ![-2, -2, -2] := by
  rw [boundaryLoop_eq, w_def, map_sub, map_smul, map_one, map_casimirExpr, casimirExpr_def,
    quantumTrace_x, quantumTrace_y, quantumTrace_z,
    show ((ω ^ 2 : Rˣ) : R) = (ω ^ (2 : ℤ) : Rˣ).val by simp,
    show (((ω ^ 2) ^ 2 : Rˣ) : R) = (ω ^ (4 : ℤ) : Rˣ).val by
      rw [show (ω ^ 2) ^ 2 = ω ^ (4 : ℤ) by group],
    show (((ω ^ 2) ^ (-2 : ℤ) : Rˣ) : R) = (ω ^ (-4 : ℤ) : Rˣ).val by
      rw [show (ω ^ 2) ^ (-2 : ℤ) = ω ^ (-4 : ℤ) by group],
    show (1 : ChekhovFockTorus R ω) = LatticeTorus.monomial ![0, 0, 0] by
      rw [LatticeTorus.one_def]; congr 1; ext i; fin_cases i <;> rfl,
    sq, sq, sq, quantumTraceX, quantumTraceY, quantumTraceZ]
  simp only [add_mul, mul_add, smul_add, smul_mul_assoc, smul_smul,
    LatticeTorus.monomial_mul_monomial, vec3_add, cfForm_vec3, ← Units.val_mul, ← zpow_add]
  ext v; apply (ω ^ (12 : ℤ)).isUnit.mul_left_cancel
  simp only [map_add, map_sub, map_smul, smul_eq_mul, mul_add, mul_sub, ← mul_assoc]
  norm_num only; simp only [← Units.val_mul, ← zpow_add]; norm_num only
  simp only [zpow_ofNat, Units.val_pow_eq_pow_val]; ring

private def shearSum (u : Fin 3 → ℤ) : ℤ := u 0 + u 1 + u 2
private lemma shearSum_add (u v : Fin 3 → ℤ) : shearSum (u + v) = shearSum u + shearSum v := by
  dsimp [shearSum]; ring
private def shearBelow (R : Type*) [CommRing R] (ω : Rˣ) (k : ℤ) :
    Submodule R (ChekhovFockTorus R ω) where
  carrier := {f | ∀ u ∈ f.toFinsupp.support, shearSum u ≤ k}
  zero_mem' := by simp
  add_mem' {f g} hf hg u hu := by
    rw [LatticeTorus.toFinsupp_add] at hu
    exact (Finset.mem_union.mp (Finsupp.support_add hu)).elim (hf u) (hg u)
  smul_mem' _ {_} hf u hu := by
    rw [LatticeTorus.toFinsupp_smul] at hu; exact hf u (Finsupp.support_smul hu)
private lemma shearBelow_mono {R : Type*} [CommRing R] {ω : Rˣ} {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    shearBelow R ω k₁ ≤ shearBelow R ω k₂ := fun _ hf u hu ↦ (hf u hu).trans h
private lemma monomial_mem_shearBelow {R : Type*} [CommRing R] {ω : Rˣ} {u : Fin 3 → ℤ} {k : ℤ}
    (hu : shearSum u ≤ k) :
    (LatticeTorus.monomial u : ChekhovFockTorus R ω) ∈ shearBelow R ω k := by
  intro v hv; rw [LatticeTorus.monomial_def] at hv
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hv) with rfl; exact hu
private lemma mul_mem_shearBelow {R : Type*} [CommRing R] {ω : Rˣ} {k₁ k₂ : ℤ}
    {f g : ChekhovFockTorus R ω} (hf : f ∈ shearBelow R ω k₁) (hg : g ∈ shearBelow R ω k₂) :
    f * g ∈ shearBelow R ω (k₁ + k₂) := by
  rw [LatticeTorus.eq_sum_toFinsupp f, LatticeTorus.eq_sum_toFinsupp g, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun v hv ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, LatticeTorus.monomial_mul_monomial, smul_smul, smul_smul]
  exact Submodule.smul_mem _ _
    (monomial_mem_shearBelow (by rw [shearSum_add]; exact add_le_add (hf u hu) (hg v hv)))
private lemma coeff_eq_zero_of_mem_shearBelow {R : Type*} [CommRing R] {ω : Rˣ} {k : ℤ}
    {f : ChekhovFockTorus R ω} (hf : f ∈ shearBelow R ω k) {u : Fin 3 → ℤ} (hu : k < shearSum u) :
    LatticeTorus.coeff u f = 0 := by
  rw [LatticeTorus.coeff_def]; by_contra hnz
  exact not_le_of_gt hu (hf u (Finsupp.mem_support_iff.mpr hnz))
private def HasShearLead {R : Type*} [CommRing R] (ω : Rˣ) (f : ChekhovFockTorus R ω)
    (u : Fin 3 → ℤ) (k : ℤ) : Prop :=
  shearSum u = k ∧ f ∈ shearBelow R ω k ∧
    ∃ ξ : Rˣ, f - ξ.val • LatticeTorus.monomial u ∈ shearBelow R ω (k - 1)
private lemma hasShearLead_one {R : Type*} [CommRing R] (ω : Rˣ) : HasShearLead ω 1 0 0 :=
  ⟨rfl, by rw [LatticeTorus.one_def]; exact monomial_mem_shearBelow (by decide),
    1, by simp [LatticeTorus.one_def]⟩

private lemma hasShearLead_mul {R : Type*} [CommRing R] {ω : Rˣ} {f g : ChekhovFockTorus R ω}
    {u v : Fin 3 → ℤ} {k₁ k₂ : ℤ} (hf : HasShearLead ω f u k₁) (hg : HasShearLead ω g v k₂) :
    HasShearLead ω (f * g) (u + v) (k₁ + k₂) := by
  rcases hf with ⟨hu, hf_mem, ξ₁, hf_err⟩; rcases hg with ⟨hv, hg_mem, ξ₂, hg_err⟩
  refine ⟨by rw [shearSum_add, hu, hv], mul_mem_shearBelow hf_mem hg_mem,
    ξ₁ * ξ₂ * ω ^ (-chekhovFockForm u v), ?_⟩
  have hdec : f * g - (ξ₁ * ξ₂ * ω ^ (-chekhovFockForm u v)).val • LatticeTorus.monomial (u + v) =
      (f - ξ₁.val • LatticeTorus.monomial u) * g +
      (ξ₁.val • LatticeTorus.monomial u) * (g - ξ₂.val • LatticeTorus.monomial v) := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm (ξ₂.val), smul_mul_assoc,
      LatticeTorus.monomial_mul_monomial, smul_smul, smul_smul, mul_comm ξ₂.val ξ₁.val,
      Units.val_mul, Units.val_mul, mul_assoc]
    abel
  rw [hdec]
  have hp1 := mul_mem_shearBelow hf_err hg_mem
  have hp2 := mul_mem_shearBelow
    (Submodule.smul_mem _ ξ₁.val (monomial_mem_shearBelow (le_of_eq hu))) hg_err
  rw [show k₁ - 1 + k₂ = k₁ + k₂ - 1 by ring] at hp1
  rw [show k₁ + (k₂ - 1) = k₁ + k₂ - 1 by ring] at hp2
  exact Submodule.add_mem _ hp1 hp2

private lemma hasShearLead_pow {R : Type*} [CommRing R] {ω : Rˣ} {f : ChekhovFockTorus R ω}
    {u : Fin 3 → ℤ} (hf : HasShearLead ω f u 2) (n : ℕ) :
    HasShearLead ω (f ^ n) ((n : ℤ) • u) (2 * (n : ℤ)) := by
  induction n with
  | zero => simpa using hasShearLead_one ω
  | succ m ih =>
    rw [pow_succ, Nat.cast_add_one, add_zsmul, one_zsmul,
      show 2 * ((m : ℤ) + 1) = 2 * (m : ℤ) + 2 by ring]
    exact hasShearLead_mul ih hf

private lemma hasShearLead_pbwMonomial {R : Type*} [CommRing R] (ω : Rˣ) (a b c : ℕ) :
    HasShearLead ω (quantumTrace R ω (pbwMonomial (ω ^ 2) (a, b, c)))
      ![(a : ℤ) + c, (a : ℤ) + b, (b : ℤ) + c] (2 * ((a : ℤ) + b + c)) := by
  have htr (e m₁ m₂ : Fin 3 → ℤ) (he : shearSum e = 2) (hm₁ : shearSum m₁ ≤ 0)
      (hm₂ : shearSum m₂ ≤ 0) :
      HasShearLead ω (LatticeTorus.monomial e + LatticeTorus.monomial m₁ +
        LatticeTorus.monomial m₂) e 2 := by
    have hm_sum : (LatticeTorus.monomial m₁ + LatticeTorus.monomial m₂ : ChekhovFockTorus R ω) ∈
        shearBelow R ω 0 :=
      Submodule.add_mem _ (monomial_mem_shearBelow hm₁) (monomial_mem_shearBelow hm₂)
    have herr : (LatticeTorus.monomial e + LatticeTorus.monomial m₁ +
        LatticeTorus.monomial m₂ : ChekhovFockTorus R ω) -
        (1 : Rˣ).val • LatticeTorus.monomial e ∈ shearBelow R ω 0 := by
      rw [Units.val_one, one_smul,
        show (LatticeTorus.monomial e + LatticeTorus.monomial m₁ +
          LatticeTorus.monomial m₂ : ChekhovFockTorus R ω) - LatticeTorus.monomial e =
          LatticeTorus.monomial m₁ + LatticeTorus.monomial m₂ by abel]
      exact hm_sum
    refine ⟨he, ?_, 1, shearBelow_mono (by decide) herr⟩
    rw [show (LatticeTorus.monomial e + LatticeTorus.monomial m₁ +
        LatticeTorus.monomial m₂ : ChekhovFockTorus R ω) =
        LatticeTorus.monomial e + (LatticeTorus.monomial m₁ + LatticeTorus.monomial m₂) by abel]
    exact Submodule.add_mem _ (monomial_mem_shearBelow (le_of_eq he))
      (shearBelow_mono (by decide) hm_sum)
  have hx := hasShearLead_pow
    (htr ![1, 1, 0] ![-1, -1, 0] ![1, -1, 0] (by decide) (by decide) (by decide)) a
  have hy := hasShearLead_pow
    (htr ![0, 1, 1] ![0, -1, -1] ![0, 1, -1] (by decide) (by decide) (by decide)) b
  have hz := hasShearLead_pow
    (htr ![1, 0, 1] ![-1, 0, -1] ![-1, 0, 1] (by decide) (by decide) (by decide)) c
  have hxyz := hasShearLead_mul (hasShearLead_mul hx hy) hz
  rw [pbwMonomial_def, map_mul, map_mul, map_pow, map_pow, map_pow,
    quantumTrace_x, quantumTrace_y, quantumTrace_z]
  have hv : ((a : ℤ) • (![1, 1, 0] : Fin 3 → ℤ) + (b : ℤ) • ![0, 1, 1]) +
      (c : ℤ) • ![1, 0, 1] = ![(a : ℤ) + c, (a : ℤ) + b, (b : ℤ) + c] := by
    ext i; fin_cases i <;> simp
  have hk : 2 * (a : ℤ) + 2 * (b : ℤ) + 2 * (c : ℤ) = 2 * ((a : ℤ) + b + c) := by ring
  simpa only [quantumTraceX, quantumTraceY, quantumTraceZ, hv, hk] using hxyz

/-- **Unconditional Injectivity of the Bonahon–Wong Quantum Trace** over every commutative ring `R`.
-/
theorem quantumTrace_injective (R : Type*) [CommRing R] (ω : Rˣ) :
    Function.Injective (quantumTrace R ω) := by
  classical
  rw [injective_iff_map_eq_zero]; intro u hu; by_contra hu0
  let rep := (pbwBasis R (ω ^ 2)).repr u
  have hrep0 : rep ≠ 0 := fun h0 ↦ hu0 ((pbwBasis R (ω ^ 2)).repr.map_eq_zero_iff.mp h0)
  obtain ⟨⟨a₀, b₀, c₀⟩, hm₀, hmax⟩ :=
    rep.support.exists_max_image (fun m : ℕ × ℕ × ℕ ↦ m.1 + m.2.1 + m.2.2)
      (Finsupp.support_nonempty_iff.mpr hrep0)
  let L₀ : Fin 3 → ℤ := ![(a₀ : ℤ) + c₀, (a₀ : ℤ) + b₀, (b₀ : ℤ) + c₀]
  have hL₀_sum : shearSum L₀ = 2 * ((a₀ : ℤ) + b₀ + c₀) := by dsimp [shearSum, L₀]; ring
  have hexp : u = ∑ m ∈ rep.support, rep m • pbwMonomial (ω ^ 2) m := by
    conv_lhs => rw [← (pbwBasis R (ω ^ 2)).linearCombination_repr u]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [pbwBasis_apply]
  have hcoeff0 : LatticeTorus.coeff L₀ (quantumTrace R ω u) = 0 := by rw [hu, map_zero]
  rw [hexp, map_sum, map_sum] at hcoeff0
  obtain ⟨_, _, ξ₀, hsub₀⟩ := hasShearLead_pbwMonomial (R := R) ω a₀ b₀ c₀
  have hmain : LatticeTorus.coeff L₀
      (quantumTrace R ω (pbwMonomial (ω ^ 2) (a₀, b₀, c₀))) = ξ₀.val := by
    have herr0 := coeff_eq_zero_of_mem_shearBelow hsub₀ (u := L₀) (by omega)
    rwa [map_sub, map_smul, LatticeTorus.coeff_monomial_self, smul_eq_mul, mul_one,
      sub_eq_zero] at herr0
  have hother : ∀ m ∈ rep.support, m ≠ (a₀, b₀, c₀) →
      LatticeTorus.coeff L₀ (quantumTrace R ω (rep m • pbwMonomial (ω ^ 2) m)) = 0 := by
    rintro ⟨a, b, c⟩ hm hne
    rw [map_smul, map_smul, smul_eq_mul]
    have hle : a + b + c ≤ a₀ + b₀ + c₀ := hmax (a, b, c) hm
    obtain ⟨_, hmem, ξ, hsub⟩ := hasShearLead_pbwMonomial (R := R) ω a b c
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [coeff_eq_zero_of_mem_shearBelow hmem (by omega), mul_zero]
    · have hL_ne : (![(a : ℤ) + c, (a : ℤ) + b, (b : ℤ) + c] : Fin 3 → ℤ) ≠ L₀ := fun hEq ↦ by
        have h0 := congrFun hEq 0; have h1 := congrFun hEq 1; have h2 := congrFun hEq 2
        simp only [L₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
        exact hne (by ext <;> dsimp <;> omega)
      have herr0 := coeff_eq_zero_of_mem_shearBelow hsub (u := L₀) (by omega)
      rw [map_sub, map_smul, LatticeTorus.coeff_monomial_of_ne hL_ne, smul_zero, sub_zero] at herr0
      rw [herr0, mul_zero]
  rw [Finset.sum_eq_single (a₀, b₀, c₀) hother (fun hnot ↦ absurd hm₀ hnot),
    map_smul, map_smul, smul_eq_mul, hmain] at hcoeff0
  exact (Finsupp.mem_support_iff.mp hm₀)
    (by simpa [mul_assoc, Units.mul_inv] using congrArg (· * (↑ξ₀⁻¹ : R)) hcoeff0)

/-- Over any commutative domain `R` and unit `ω : Rˣ`, `PuncturedTorusSkein R (ω ^ 2)` is a domain.
-/
theorem isDomain_puncturedTorusSkein_sq (R : Type*) [CommRing R] [IsDomain R] (ω : Rˣ) :
    IsDomain (PuncturedTorusSkein R (ω ^ 2)) := by
  let _ : IsDomain (ChekhovFockTorus R ω) :=
    LatticeTorus.isDomain_fin isAlternatingForm_chekhovFockForm ω
  exact Function.Injective.isDomain (quantumTrace R ω).toRingHom (quantumTrace_injective R ω)

end QuantumTrace

/-! ### 4. Miraculous Cancellation and Punctured-Torus Chebyshev–Frobenius Embedding -/

section MiraculousCancellation

/-- Parameter-congruence `R`-algebra equivalence on `PuncturedTorusSkein` induced by `A₁ = A₂`. -/
noncomputable def congrParam {R : Type*} [CommRing R] {A₁ A₂ : Rˣ} (h : A₁ = A₂) :
    PuncturedTorusSkein R A₁ ≃ₐ[R] PuncturedTorusSkein R A₂ :=
  h ▸ AlgEquiv.refl

@[simp] private lemma congrParam_x {R : Type*} [CommRing R] {A₁ A₂ : Rˣ} (h : A₁ = A₂) :
    congrParam h (x (R := R) A₁) = x A₂ := by subst h; rfl

@[simp] private lemma congrParam_y {R : Type*} [CommRing R] {A₁ A₂ : Rˣ} (h : A₁ = A₂) :
    congrParam h (y (R := R) A₁) = y A₂ := by subst h; rfl

@[simp] private lemma congrParam_z {R : Type*} [CommRing R] {A₁ A₂ : Rˣ} (h : A₁ = A₂) :
    congrParam h (z (R := R) A₁) = z A₂ := by subst h; rfl

@[simp] private lemma congrParam_boundaryLoop {R : Type*} [CommRing R] {A₁ A₂ : Rˣ} (h : A₁ = A₂) :
    congrParam h (boundaryLoop (R := R) A₁) = boundaryLoop A₂ := by subst h; rfl

/-- Lattice-scaling `R`-algebra homomorphism on `ChekhovFockTorus` sending `E(u) ↦ E(N • u)`. -/
noncomputable def cfScaleHom (R : Type*) [CommRing R] (ω : Rˣ) (N : ℤ) :
    ChekhovFockTorus R (ω ^ (N ^ 2)) →ₐ[R] ChekhovFockTorus R ω :=
  LatticeTorus.liftMonomialAlgHom (fun u ↦ LatticeTorus.monomial (N • u))
    (by simp [LatticeTorus.one_def]) fun a b ↦ by
      rw [LatticeTorus.monomial_mul_monomial, smul_add]
      congr 2; rw [← zpow_mul]; congr 1; dsimp [chekhovFockForm]; simp; ring

/-- `cfScaleHom R ω N` is injective over every commutative ring `R` whenever `N ≠ 0`. -/
theorem cfScaleHom_injective (R : Type*) [CommRing R] (ω : Rˣ) {N : ℤ} (hN : N ≠ 0) :
    Function.Injective (cfScaleHom R ω N) := by
  have hsmul_inj : Function.Injective (fun u : Fin 3 → ℤ ↦ N • u) := fun u v huv ↦ by
    ext i; exact mul_left_cancel₀ hN (congrFun huv i)
  have hcoeff : ∀ (x : ChekhovFockTorus R (ω ^ (N ^ 2))) (a : Fin 3 → ℤ),
      LatticeTorus.coeff (N • a) (cfScaleHom R ω N x) = LatticeTorus.coeff a x := fun x a ↦ by
    induction x using LatticeTorus.induction_on with
    | zero => simp
    | add u w hu hw => rw [map_add, map_add, map_add, hu, hw]
    | monomial_smul b r =>
      classical
      rw [map_smul, cfScaleHom, LatticeTorus.liftMonomialAlgHom_monomial, map_smul, map_smul,
        LatticeTorus.coeff_monomial, LatticeTorus.coeff_monomial]
      simp only [hsmul_inj.eq_iff]
  rw [injective_iff_map_eq_zero]
  intro x hx; ext a; have hc := hcoeff x a; rw [hx, map_zero] at hc; exact hc.symm

private abbrev UAlg (R : Type*) [CommRing R] : Type _ :=
  LatticeTorus (0 : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) →ₗ[ℤ] ℤ) (1 : Rˣ)
private noncomputable def uMon {R : Type*} [CommRing R] (a : ℤ) : UAlg R :=
  LatticeTorus.monomial ![a]
private lemma uMon_mul {R : Type*} [CommRing R] (a b : ℤ) :
    (uMon a : UAlg R) * uMon b = uMon (a + b) := by
  rw [uMon, uMon, LatticeTorus.monomial_mul_monomial]
  simp only [LinearMap.zero_apply, neg_zero, zpow_zero, Units.val_one, one_smul]
  congr 1; ext i; fin_cases i; rfl
private lemma uMon_zero {R : Type*} [CommRing R] : (uMon 0 : UAlg R) = 1 := by
  rw [uMon, LatticeTorus.one_def]; congr 1; ext i; fin_cases i; rfl
private lemma aeval_chebyshev_C_uMon {R : Type*} [CommRing R] (n : ℕ) :
    Polynomial.aeval (uMon 1 + uMon (-1) : UAlg R) (Polynomial.Chebyshev.C R (n : ℤ)) =
      uMon (n : ℤ) + uMon (-(n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · rw [Nat.cast_zero, Polynomial.Chebyshev.C_zero, neg_zero, uMon_zero, map_ofNat,
        ← one_add_one_eq_two]
    · simp
    · have hcast : (((m + 2 : ℕ) : ℤ)) = (m : ℤ) + 2 := by push_cast; ring
      have hcast1 : (((m + 1 : ℕ) : ℤ)) = (m : ℤ) + 1 := by push_cast; ring
      rw [hcast, Polynomial.Chebyshev.C_add_two, map_sub, map_mul, Polynomial.aeval_X,
        ← hcast1, ih (m + 1) (by omega), ih m (by omega), add_mul, mul_add, mul_add,
        uMon_mul, uMon_mul, uMon_mul, uMon_mul,
        show 1 + ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring,
        show 1 + -(((m + 1 : ℕ) : ℤ)) = -(m : ℤ) by push_cast; ring,
        show -1 + ((m + 1 : ℕ) : ℤ) = (m : ℤ) by push_cast; ring,
        show -1 + -(((m + 1 : ℕ) : ℤ)) = -((m : ℤ) + 2) by push_cast; ring]
      abel
private noncomputable def uEmbed (R : Type*) [CommRing R] (ω : Rˣ) :
    UAlg R →ₐ[R] ChekhovFockTorus R ω :=
  LatticeTorus.liftMonomialAlgHom (fun a ↦ LatticeTorus.monomial ![a 0, a 0, 0])
    (by rw [LatticeTorus.one_def]; congr 1; ext i; fin_cases i <;> rfl) fun a b ↦ by
      rw [LatticeTorus.monomial_mul_monomial, vec3_add, cfForm_vec3,
        show 2 * (a 0 * b 0 - a 0 * b 0 + a 0 * 0 - 0 * b 0 + 0 * b 0 - a 0 * 0) = 0 by ring]
      simp
private noncomputable def uShiftAlgHom (R : Type*) [CommRing R] (q : Rˣ) (k : ℤ) :
    UAlg R →ₐ[R] UAlg R :=
  LatticeTorus.liftMonomialAlgHom
    (fun a ↦ ((q ^ (-k * a 0) : Rˣ) : R) • LatticeTorus.monomial a)
    (by simp [LatticeTorus.one_def]) fun a b ↦ by
      rw [smul_mul_assoc, mul_smul_comm, LatticeTorus.monomial_mul_monomial, smul_smul, smul_smul]
      simp only [LinearMap.zero_apply, neg_zero, zpow_zero, Units.val_one, mul_one, one_smul,
        Pi.add_apply]
      rw [← Units.val_mul, ← zpow_add]; congr 3; ring
private lemma cfV_pow (R : Type*) [CommRing R] (ω : Rˣ) (k : ℕ) :
    (LatticeTorus.monomial ![1, -1, 0] : ChekhovFockTorus R ω) ^ k =
      LatticeTorus.monomial ![(k : ℤ), -(k : ℤ), 0] := by
  induction k with
  | zero => rw [pow_zero, LatticeTorus.one_def]; congr 1; ext i; fin_cases i <;> rfl
  | succ m ih =>
    rw [pow_succ, ih, LatticeTorus.monomial_mul_monomial, vec3_add, cfForm_vec3,
      show 2 * ((m : ℤ) * (-1) - -(m : ℤ) * 1 + -(m : ℤ) * 0 - 0 * (-1) + 0 * 1 -
        (m : ℤ) * 0) = 0 by ring, neg_zero, zpow_zero, Units.val_one, one_smul]
    congr 1; ext i; fin_cases i <;> simp; ring

private lemma cfV_pow_mul_uEmbed (R : Type*) [CommRing R] (ω : Rˣ) (k : ℕ) (p : UAlg R) :
    (LatticeTorus.monomial ![1, -1, 0] : ChekhovFockTorus R ω) ^ k * uEmbed R ω p =
      uEmbed R ω (uShiftAlgHom R (ω ^ 8) (k : ℤ) p) *
        (LatticeTorus.monomial ![1, -1, 0] : ChekhovFockTorus R ω) ^ k := by
  induction p using LatticeTorus.induction_on with
  | zero => simp
  | add g h hg hh => rw [map_add, mul_add, hg, hh, map_add, map_add, add_mul]
  | monomial_smul a r =>
    rw [map_smul, mul_smul_comm, map_smul, map_smul, smul_mul_assoc]; congr 1
    rw [cfV_pow, uEmbed, uShiftAlgHom, LatticeTorus.liftMonomialAlgHom_monomial,
      LatticeTorus.liftMonomialAlgHom_monomial, map_smul, smul_mul_assoc,
      LatticeTorus.liftMonomialAlgHom_monomial, LatticeTorus.monomial_mul_monomial,
      LatticeTorus.monomial_mul_monomial, vec3_add, vec3_add, cfForm_vec3, cfForm_vec3,
      smul_smul, ← Units.val_mul,
      show (![(k : ℤ) + a 0, -(k : ℤ) + a 0, 0 + 0] : Fin 3 → ℤ) =
        ![a 0 + (k : ℤ), a 0 + -(k : ℤ), 0 + 0] by ext i; fin_cases i <;> simp <;> ring]
    congr 2; rw [show (ω ^ 8 : Rˣ) = ω ^ (8 : ℤ) by simp, ← zpow_mul, ← zpow_add]; congr 1; ring

private lemma coeff_uEmbed_mul_cfV_pow (R : Type*) [CommRing R] (ω : Rˣ) (p : UAlg R)
    (a : ℤ) (k m : ℕ) :
    LatticeTorus.coeff ![a + (m : ℤ), a - (m : ℤ), 0]
        (uEmbed R ω p * (LatticeTorus.monomial ![1, -1, 0] : ChekhovFockTorus R ω) ^ k) =
      if k = m then ((ω ^ (4 * a * (k : ℤ)) : Rˣ) : R) * LatticeTorus.coeff ![a] p else 0 := by
  induction p using LatticeTorus.induction_on with
  | zero => simp
  | add g h hg hh => rw [map_add, add_mul, map_add, hg, hh, map_add]; split_ifs <;> ring
  | monomial_smul b r =>
    classical
    rw [map_smul, smul_mul_assoc, cfV_pow, uEmbed, LatticeTorus.liftMonomialAlgHom_monomial,
      LatticeTorus.monomial_mul_monomial, vec3_add, cfForm_vec3, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, map_smul, smul_eq_mul, LatticeTorus.coeff_monomial, LatticeTorus.coeff_monomial,
      show -(2 * (b 0 * -(k : ℤ) - b 0 * (k : ℤ) + b 0 * 0 - 0 * -(k : ℤ) + 0 * (k : ℤ) -
        b 0 * 0)) = 4 * b 0 * (k : ℤ) by ring]
    by_cases hkm : k = m
    · subst hkm
      by_cases hba : b 0 = a
      · have hb_eq : b = ![a] := by ext i; fin_cases i; exact hba
        have hv_eq : (![b 0 + (k : ℤ), b 0 + -(k : ℤ), 0 + 0] : Fin 3 → ℤ) =
            ![a + (k : ℤ), a - (k : ℤ), 0] := by ext i; fin_cases i <;> simp [hba]; ring
        rw [ite_eq_left rfl, ite_eq_left hv_eq, ite_eq_left hb_eq, hba]; ring
      · have hb_ne : b ≠ ![a] := fun h ↦ hba (congrFun h 0)
        have hv_ne : (![b 0 + (k : ℤ), b 0 + -(k : ℤ), 0 + 0] : Fin 3 → ℤ) ≠
            ![a + (k : ℤ), a - (k : ℤ), 0] := fun h ↦ hba (by simpa using congrFun h 0)
        rw [ite_eq_left rfl, ite_eq_right hv_ne, ite_eq_right hb_ne]; ring
    · have hv_ne : (![b 0 + (k : ℤ), b 0 + -(k : ℤ), 0 + 0] : Fin 3 → ℤ) ≠
          ![a + (m : ℤ), a - (m : ℤ), 0] := fun h ↦ by
        have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
      rw [ite_eq_right hkm, ite_eq_right hv_ne]; ring

private def vDegAbove (R : Type*) [CommRing R] (ω : Rˣ) (d : ℤ) :
    Submodule R (ChekhovFockTorus R ω) where
  carrier := {t | ∀ u ∈ t.toFinsupp.support, d ≤ u 0 - u 1}
  zero_mem' := by simp
  add_mem' {f g} hf hg u hu := by
    rw [LatticeTorus.toFinsupp_add] at hu
    exact (Finset.mem_union.mp (Finsupp.support_add hu)).elim (hf u) (hg u)
  smul_mem' _ {_} hf u hu := by
    rw [LatticeTorus.toFinsupp_smul] at hu; exact hf u (Finsupp.support_smul hu)

private lemma monomial_mem_vDegAbove {R : Type*} [CommRing R] {ω : Rˣ} {u : Fin 3 → ℤ} {d : ℤ}
    (hu : d ≤ u 0 - u 1) : (LatticeTorus.monomial u : ChekhovFockTorus R ω) ∈ vDegAbove R ω d := by
  intro v hv; rw [LatticeTorus.monomial_def] at hv
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hv) with rfl; exact hu

private lemma mul_mem_vDegAbove {R : Type*} [CommRing R] {ω : Rˣ} {d₁ d₂ : ℤ}
    {f g : ChekhovFockTorus R ω} (hf : f ∈ vDegAbove R ω d₁) (hg : g ∈ vDegAbove R ω d₂) :
    f * g ∈ vDegAbove R ω (d₁ + d₂) := by
  rw [LatticeTorus.eq_sum_toFinsupp f, LatticeTorus.eq_sum_toFinsupp g, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun v hv ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, LatticeTorus.monomial_mul_monomial, smul_smul, smul_smul]
  refine Submodule.smul_mem _ _ (monomial_mem_vDegAbove ?_)
  have h1 := hf u hu; have h2 := hg v hv; simp only [Pi.add_apply]; omega

private lemma chebyshev_quantumTraceX_expansion {R : Type*} [CommRing R] (ω : Rˣ) (n : ℕ) :
    ∃ c : ℕ → UAlg R,
      c 0 = uMon (n : ℤ) + uMon (-(n : ℤ)) ∧ (1 ≤ n → c n = 1) ∧ (∀ k, n < k → c k = 0) ∧
      Polynomial.aeval (quantumTraceX R ω) (Polynomial.Chebyshev.C R (n : ℤ)) =
        ∑ k ∈ Finset.range (n + 1),
          uEmbed R ω (c k) * (LatticeTorus.monomial ![1, -1, 0] : ChekhovFockTorus R ω) ^ k := by
  let V : ChekhovFockTorus R ω := LatticeTorus.monomial ![1, -1, 0]
  have hX : quantumTraceX R ω = uEmbed R ω (uMon 1 + uMon (-1)) + V := by
    simp [quantumTraceX, uEmbed, uMon, V]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · refine ⟨fun k ↦ if k = 0 then uMon 0 + uMon 0 else 0, by simp, fun h ↦ by omega,
        fun k hk ↦ ite_eq_right (by omega), ?_⟩
      simp [Polynomial.Chebyshev.C_zero, uMon_zero, ← one_add_one_eq_two]
    · refine ⟨fun k ↦ if k = 0 then uMon 1 + uMon (-1) else if k = 1 then 1 else 0,
        by simp, fun _ ↦ by simp,
        fun k hk ↦ by dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)], ?_⟩
      simp [Finset.sum_range_succ, hX, V]
    · obtain ⟨c1, hc1_0, hc1_top, hc1_gt, hc1_eq⟩ := ih (m + 1) (by omega)
      obtain ⟨c0, hc0_0, _, hc0_gt, hc0_eq⟩ := ih m (by omega)
      let Yp : UAlg R := uMon 1 + uMon (-1)
      let c2 : ℕ → UAlg R := fun k ↦
        Yp * c1 k + (if k = 0 then 0 else uShiftAlgHom R (ω ^ 8) 1 (c1 (k - 1))) - c0 k
      refine ⟨c2, ?_, fun _ ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · change Yp * c1 0 + (if (0 : ℕ) = 0 then 0 else _) - c0 0 = _
        rw [hc1_0, hc0_0, ite_eq_left rfl, add_zero]; dsimp only [Yp]
        rw [add_mul, mul_add, mul_add, uMon_mul, uMon_mul, uMon_mul, uMon_mul,
          show 1 + ((m + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
          show 1 + -(((m + 1 : ℕ) : ℤ)) = -(m : ℤ) by push_cast; ring,
          show -1 + ((m + 1 : ℕ) : ℤ) = (m : ℤ) by push_cast; ring,
          show -1 + -(((m + 1 : ℕ) : ℤ)) = -(((m + 2 : ℕ) : ℤ)) by push_cast; ring]
        abel
      · change Yp * c1 (m + 2) + (if m + 2 = 0 then 0 else _) - c0 (m + 2) = 1
        rw [hc1_gt (m + 2) (by omega), hc0_gt (m + 2) (by omega), mul_zero, zero_add, sub_zero,
          ite_eq_right (by omega), show m + 2 - 1 = m + 1 by omega, hc1_top (by omega), map_one]
      · change Yp * c1 k + (if k = 0 then 0 else _) - c0 k = 0
        rw [hc1_gt k (by omega), hc0_gt k (by omega), ite_eq_right (by omega),
          hc1_gt (k - 1) (by omega), mul_zero, map_zero, add_zero, sub_zero]
      · have hcast : (((m + 2 : ℕ) : ℤ)) = (m : ℤ) + 2 := by push_cast; ring
        have hcast1 : (((m + 1 : ℕ) : ℤ)) = (m : ℤ) + 1 := by push_cast; ring
        rw [hcast, Polynomial.Chebyshev.C_add_two, map_sub, map_mul, Polynomial.aeval_X,
          ← hcast1, hc1_eq, hc0_eq, hX]
        dsimp only [V] at *
        have hs1 : uEmbed R ω Yp *
            (∑ k ∈ Finset.range (m + 2),
              uEmbed R ω (c1 k) * LatticeTorus.monomial ![1, -1, 0] ^ k) =
            ∑ k ∈ Finset.range (m + 3),
              uEmbed R ω (Yp * c1 k) * LatticeTorus.monomial ![1, -1, 0] ^ k := by
          rw [Finset.sum_range_succ _ (m + 2), hc1_gt (m + 2) (by omega), mul_zero, map_zero,
            zero_mul, add_zero, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul]
        have hs2 : LatticeTorus.monomial ![1, -1, 0] *
            (∑ k ∈ Finset.range (m + 2),
              uEmbed R ω (c1 k) * LatticeTorus.monomial ![1, -1, 0] ^ k) =
            ∑ k ∈ Finset.range (m + 3),
              uEmbed R ω (if k = 0 then 0 else uShiftAlgHom R (ω ^ 8) 1 (c1 (k - 1))) *
                LatticeTorus.monomial ![1, -1, 0] ^ k := by
          rw [Finset.mul_sum, Finset.sum_range_succ' _ (m + 2)]
          simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.add_one_ne_zero,
            Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hv1 : (LatticeTorus.monomial ![1, -1, 0] : ChekhovFockTorus R ω) *
              (uEmbed R ω (c1 k) * LatticeTorus.monomial ![1, -1, 0] ^ k) =
              (LatticeTorus.monomial ![1, -1, 0] ^ 1 * uEmbed R ω (c1 k)) *
                LatticeTorus.monomial ![1, -1, 0] ^ k := by rw [pow_one, mul_assoc]
          rw [hv1, cfV_pow_mul_uEmbed R ω 1 (c1 k), Nat.cast_one, pow_one, mul_assoc, ← pow_succ']
        have hs0 : (∑ k ∈ Finset.range (m + 1),
            uEmbed R ω (c0 k) * LatticeTorus.monomial ![1, -1, 0] ^ k) =
            ∑ k ∈ Finset.range (m + 3),
              uEmbed R ω (c0 k) * LatticeTorus.monomial ![1, -1, 0] ^ k := by
          simp [Finset.sum_range_succ, hc0_gt (m + 1) (by omega), hc0_gt (m + 2) (by omega)]
        change (uEmbed R ω Yp + _) * _ - _ = _
        rw [add_mul, hs1, hs2, hs0, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [c2]; rw [map_sub, sub_mul, map_add, add_mul (_ : ChekhovFockTorus R ω)]

/-- **Bonahon–Wong Miraculous Cancellation** for `quantumTraceX` when `(ω ^ 8 : R)` is a primitive
`N`-th root of unity (`1 ≤ N`) over an integral domain `R`. -/
theorem miraculousCancellation_x {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) {N : ℕ}
    (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N) :
    Polynomial.aeval (quantumTraceX R ω) (Polynomial.Chebyshev.C R (N : ℤ)) =
      LatticeTorus.monomial ![(N : ℤ), (N : ℤ), 0] +
        LatticeTorus.monomial ![-(N : ℤ), -(N : ℤ), 0] +
        LatticeTorus.monomial ![(N : ℤ), -(N : ℤ), 0] := by
  let _ : IsDomain (UAlg R) := LatticeTorus.isDomain_fin IsAlternatingForm.zero (1 : Rˣ)
  have hqN : (ω ^ 8 : Rˣ) ^ N = 1 :=
    Units.ext (by simpa [Units.val_pow_eq_pow_val] using hq.pow_eq_one)
  let V : ChekhovFockTorus R ω := LatticeTorus.monomial ![1, -1, 0]
  let Yp : UAlg R := uMon 1 + uMon (-1)
  let Y0 : ChekhovFockTorus R ω := uEmbed R ω Yp
  let d : ℕ → UAlg R := fun k ↦
    ((((ω ^ 8) ^ (-(k : ℤ)) : Rˣ) : R) - 1) • uMon 1 +
      ((((ω ^ 8) ^ (k : ℤ) : Rˣ) : R) - 1) • uMon (-1)
  have hd_ne : ∀ j : ℕ, 1 ≤ j → j < N → d j ≠ 0 := fun j _ hjN hd0 ↦ by
    have hc := congrArg (LatticeTorus.coeff ![-1]) hd0
    rw [map_zero] at hc; dsimp [d, uMon] at hc
    have hne : (![(1 : ℤ)] : Fin 1 → ℤ) ≠ ![-1] := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    rw [map_add, map_smul, map_smul, LatticeTorus.coeff_monomial_of_ne hne,
      LatticeTorus.coeff_monomial_self, smul_zero, zero_add, smul_eq_mul, mul_one,
      sub_eq_zero, zpow_natCast, Units.val_pow_eq_pow_val] at hc
    exact hq.pow_ne_one_of_pos_of_lt (by omega) hjN hc
  let prodD : ℕ → ℕ → UAlg R := fun m s ↦ ∏ r ∈ Finset.range m, d (s + r)
  have hprodD_succ : ∀ m s : ℕ, prodD (m + 1) s = d s * prodD m (s + 1) := fun m s ↦ by
    dsimp [prodD]; rw [Finset.prod_range_succ', add_zero, mul_comm]; congr 1
    exact Finset.prod_congr rfl fun r _ ↦ by congr 1; omega
  let g : ℕ → UAlg R := fun k ↦ (-1 : UAlg R) ^ k * prodD (N - 1 - k) (k + 1)
  have hg0_ne : g 0 ≠ 0 := by
    dsimp [g, prodD]; rw [pow_zero, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun r hr ↦
      hd_ne (1 + r) (by omega) (by have := Finset.mem_range.mp hr; omega)
  have hg_rec : ∀ m : ℕ, m < N - 1 → g (m + 1) * d (m + 1) + g m = 0 := fun m hm ↦ by
    dsimp [g]; rw [show N - 1 - m = (N - 1 - (m + 1)) + 1 by omega, hprodD_succ, pow_succ]; ring
  let G : ChekhovFockTorus R ω := ∑ k ∈ Finset.range N, uEmbed R ω (g k) * V ^ k
  have hGX : G * quantumTraceX R ω - Y0 * G ∈ vDegAbove R ω (2 * (N : ℤ)) := by
    have hX : quantumTraceX R ω = Y0 + V := by simp [quantumTraceX, Y0, Yp, uEmbed, uMon, V]
    have hGY0 : G * Y0 - Y0 * G =
        ∑ m ∈ Finset.range (N - 1), uEmbed R ω (g (m + 1) * d (m + 1)) * V ^ (m + 1) := by
      dsimp [G, Y0]; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ k : ℕ,
          uEmbed R ω (g k) * V ^ k * uEmbed R ω Yp - uEmbed R ω Yp * (uEmbed R ω (g k) * V ^ k) =
            uEmbed R ω (g k * d k) * V ^ k := fun k ↦ by
        rw [mul_assoc (uEmbed R ω (g k)), cfV_pow_mul_uEmbed R ω k Yp,
          ← mul_assoc (uEmbed R ω (g k)), ← mul_assoc (uEmbed R ω Yp), ← map_mul, ← map_mul,
          ← sub_mul, ← map_sub]; congr 2
        have hsh : uShiftAlgHom R (ω ^ 8) (k : ℤ) Yp - Yp = d k := by
          dsimp [Yp, d, uMon, uShiftAlgHom]
          simp only [map_add, LatticeTorus.liftMonomialAlgHom_monomial, Matrix.cons_val_zero,
            mul_one, mul_neg, neg_neg]
          rw [sub_smul, sub_smul, one_smul, one_smul]; abel
        rw [← hsh]; ring
      simp_rw [hterm]
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
      have hd0 : d 0 = 0 := by simp [d]
      rw [hd0, mul_zero, map_zero, zero_mul, add_zero]
    have hGV : G * V = (∑ m ∈ Finset.range (N - 1), uEmbed R ω (g m) * V ^ (m + 1)) +
        uEmbed R ω (g (N - 1)) * V ^ N := by
      dsimp [G]; rw [Finset.sum_mul]
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
      simp only [mul_assoc, ← pow_succ]; rw [show N - 1 + 1 = N by omega]
    have hstep : G * quantumTraceX R ω - Y0 * G = uEmbed R ω (g (N - 1)) * V ^ N := by
      rw [hX, mul_add, add_sub_right_comm, hGY0, hGV, ← add_assoc, ← Finset.sum_add_distrib,
        Finset.sum_eq_zero fun m hm ↦ by
          rw [← add_mul, ← map_add, hg_rec m (Finset.mem_range.mp hm), map_zero, zero_mul],
        zero_add]
    rw [hstep]
    have hu_mem : uEmbed R ω (g (N - 1)) ∈ vDegAbove R ω 0 := by
      induction (g (N - 1)) using LatticeTorus.induction_on with
      | zero => exact Submodule.zero_mem _
      | add x₁ x₂ hx₁ hx₂ => rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
      | monomial_smul a r =>
        rw [map_smul, uEmbed, LatticeTorus.liftMonomialAlgHom_monomial]
        exact Submodule.smul_mem _ _ (monomial_mem_vDegAbove (by simp))
    have hV_mem : V ^ N ∈ vDegAbove R ω (2 * (N : ℤ)) := by
      dsimp [V]; rw [cfV_pow]; exact monomial_mem_vDegAbove (by simp; omega)
    simpa only [zero_add] using mul_mem_vDegAbove hu_mem hV_mem
  have hX_mem : quantumTraceX R ω ∈ vDegAbove R ω 0 := by
    rw [quantumTraceX]
    exact Submodule.add_mem _ (Submodule.add_mem _ (monomial_mem_vDegAbove (by simp))
      (monomial_mem_vDegAbove (by simp))) (monomial_mem_vDegAbove (by simp))
  have hpow : ∀ r : ℕ, G * quantumTraceX R ω ^ r - Y0 ^ r * G ∈ vDegAbove R ω (2 * (N : ℤ)) := by
    intro r; induction r with
    | zero => simp
    | succ r ihr =>
      rw [show G * quantumTraceX R ω ^ (r + 1) - Y0 ^ (r + 1) * G =
          (G * quantumTraceX R ω ^ r - Y0 ^ r * G) * quantumTraceX R ω +
            Y0 ^ r * (G * quantumTraceX R ω - Y0 * G) by
        simp only [pow_succ, mul_sub, sub_mul, mul_assoc]; abel]
      have hY0_mem : Y0 ^ r ∈ vDegAbove R ω 0 := by
        dsimp [Y0]; rw [← map_pow]
        induction (Yp ^ r) using LatticeTorus.induction_on with
        | zero => exact Submodule.zero_mem _
        | add x₁ x₂ hx₁ hx₂ => rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
        | monomial_smul a s =>
          rw [map_smul, uEmbed, LatticeTorus.liftMonomialAlgHom_monomial]
          exact Submodule.smul_mem _ _ (monomial_mem_vDegAbove (by simp))
      have hp1 := mul_mem_vDegAbove ihr hX_mem; have hp2 := mul_mem_vDegAbove hY0_mem hGX
      rw [add_zero] at hp1; rw [zero_add] at hp2; exact Submodule.add_mem _ hp1 hp2
  have hpoly : ∀ P : Polynomial R,
      G * Polynomial.aeval (quantumTraceX R ω) P - Polynomial.aeval Y0 P * G ∈
        vDegAbove R ω (2 * (N : ℤ)) := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      rw [map_add, map_add, mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h₁ h₂
    | monomial r c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_assoc G,
        ← Algebra.commutes c G, mul_assoc (algebraMap R _ c) G,
        mul_assoc (algebraMap R _ c) (Y0 ^ r), ← mul_sub, ← Algebra.smul_def]
      exact Submodule.smul_mem _ c (hpow r)
  have hY0_cheb : Polynomial.aeval Y0 (Polynomial.Chebyshev.C R (N : ℤ)) =
      uEmbed R ω (uMon (N : ℤ) + uMon (-(N : ℤ))) := by
    dsimp [Y0]; rw [Polynomial.aeval_algHom_apply, aeval_chebyshev_C_uMon]
  have hUN_comm_G : uEmbed R ω (uMon (N : ℤ) + uMon (-(N : ℤ))) * G =
      G * uEmbed R ω (uMon (N : ℤ) + uMon (-(N : ℤ))) := by
    dsimp [G]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp1 : (ω ^ 8 : Rˣ) ^ (-(k : ℤ) * (N : ℤ)) = 1 := by
      rw [show -(k : ℤ) * (N : ℤ) = (N : ℤ) * (-(k : ℤ)) by ring, zpow_mul,
        zpow_natCast (ω ^ 8) N, hqN, one_zpow]
    have hp2 : (ω ^ 8 : Rˣ) ^ (-(k : ℤ) * -(N : ℤ)) = 1 := by
      rw [show -(k : ℤ) * -(N : ℤ) = (N : ℤ) * (k : ℤ) by ring, zpow_mul,
        zpow_natCast (ω ^ 8) N, hqN, one_zpow]
    have hshN : uShiftAlgHom R (ω ^ 8) (k : ℤ) (uMon (N : ℤ) + uMon (-(N : ℤ))) =
        uMon (N : ℤ) + uMon (-(N : ℤ)) := by
      rw [map_add, uShiftAlgHom, uMon, uMon, LatticeTorus.liftMonomialAlgHom_monomial,
        LatticeTorus.liftMonomialAlgHom_monomial]
      dsimp only [Matrix.cons_val_zero]; rw [hp1, hp2, Units.val_one, one_smul, one_smul]
    rw [mul_assoc (uEmbed R ω (g k)), cfV_pow_mul_uEmbed R ω k, hshN, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, mul_comm (uMon (N : ℤ) + uMon (-(N : ℤ))) (g k)]
  obtain ⟨c, hc0, hcN, _, hc_eq⟩ := chebyshev_quantumTraceX_expansion ω N
  let δ : ℕ → UAlg R := fun k ↦ if k = 0 then 0 else c k
  let Δ : ChekhovFockTorus R ω := ∑ k ∈ Finset.range (N + 1), uEmbed R ω (δ k) * V ^ k
  have hΔ_eq : Polynomial.aeval (quantumTraceX R ω) (Polynomial.Chebyshev.C R (N : ℤ)) -
      uEmbed R ω (uMon (N : ℤ) + uMon (-(N : ℤ))) = Δ := by
    rw [hc_eq, Finset.sum_range_succ' _ N, hc0, pow_zero, mul_one, add_sub_cancel_right]
    dsimp [Δ, δ, V]; rw [Finset.sum_range_succ' _ N]; simp
  have hGΔ : G * Δ ∈ vDegAbove R ω (2 * (N : ℤ)) := by
    have hp := hpoly (Polynomial.Chebyshev.C R (N : ℤ))
    rwa [hY0_cheb, hUN_comm_G, ← mul_sub, hΔ_eq] at hp
  have hδ_zero : ∀ k : ℕ, k < N → δ k = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hkN
      by_cases hk0 : k = 0
      · subst hk0; simp [δ]
      · have hprod_zero : g 0 * uShiftAlgHom R (ω ^ 8) 0 (δ k) = 0 := by
          ext a; rw [map_zero]
          have hcGΔ : LatticeTorus.coeff ![a 0 + (k : ℤ), a 0 - (k : ℤ), 0] (G * Δ) = 0 := by
            rw [LatticeTorus.coeff_def]; by_contra hnz
            have hge := hGΔ _ (Finsupp.mem_support_iff.mpr hnz); simp at hge; omega
          dsimp [G, Δ] at hcGΔ; rw [Finset.sum_mul, map_sum] at hcGΔ
          have houter : ∀ i ∈ Finset.range N,
              LatticeTorus.coeff ![a 0 + (k : ℤ), a 0 - (k : ℤ), 0]
                (uEmbed R ω (g i) * V ^ i * ∑ j ∈ Finset.range (N + 1), uEmbed R ω (δ j) * V ^ j) =
              if i = 0 then ((ω ^ (4 * a 0 * (k : ℤ)) : Rˣ) : R) *
                LatticeTorus.coeff ![a 0] (g 0 * uShiftAlgHom R (ω ^ 8) 0 (δ k))
              else 0 := fun i _ ↦ by
            rw [Finset.mul_sum, map_sum]
            have hinner : ∀ j ∈ Finset.range (N + 1),
                LatticeTorus.coeff ![a 0 + (k : ℤ), a 0 - (k : ℤ), 0]
                  (uEmbed R ω (g i) * V ^ i * (uEmbed R ω (δ j) * V ^ j)) =
                if i + j = k then ((ω ^ (4 * a 0 * (k : ℤ)) : Rˣ) : R) *
                  LatticeTorus.coeff ![a 0] (g i * uShiftAlgHom R (ω ^ 8) (i : ℤ) (δ j))
                else 0 := fun j _ ↦ by
              have hassoc : uEmbed R ω (g i) * V ^ i * (uEmbed R ω (δ j) * V ^ j) =
                  uEmbed R ω (g i * uShiftAlgHom R (ω ^ 8) (i : ℤ) (δ j)) * V ^ (i + j) := by
                dsimp only [V]
                rw [← mul_assoc (uEmbed R ω (g i) * _), mul_assoc (uEmbed R ω (g i)),
                  cfV_pow_mul_uEmbed R ω i (δ j), ← mul_assoc, ← map_mul, mul_assoc, ← pow_add]
              rw [hassoc]
              have hc := coeff_uEmbed_mul_cfV_pow R ω
                (g i * uShiftAlgHom R (ω ^ 8) (i : ℤ) (δ j)) (a 0) (i + j) k
              dsimp only [V]; rw [hc]; split_ifs with hij <;> [rw [hij]; rfl]
            rw [Finset.sum_congr rfl hinner]
            by_cases hi0 : i = 0
            · subst hi0
              rw [ite_eq_left rfl, Finset.sum_eq_single k
                (fun j _ hjk ↦ by rw [zero_add, ite_eq_right hjk])
                (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
              simp
            · rw [ite_eq_right hi0]; refine Finset.sum_eq_zero fun j _ ↦ ?_
              by_cases hij : i + j = k
              · rw [ihk j (by omega) (by omega), map_zero, mul_zero, map_zero, mul_zero,
                  ite_eq_left hij]
              · exact ite_eq_right hij
          rw [Finset.sum_congr rfl houter, Finset.sum_eq_single 0
            (fun i _ hi0 ↦ ite_eq_right hi0)
            (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot), ite_eq_left rfl] at hcGΔ
          have hunit_cancel := (ω ^ (4 * a 0 * (k : ℤ))).isUnit.mul_left_cancel
            (hcGΔ.trans (mul_zero _).symm)
          rwa [show (![a 0] : Fin 1 → ℤ) = a by ext t; fin_cases t; rfl] at hunit_cancel
        have hid : uShiftAlgHom R (ω ^ 8) 0 = AlgHom.id R (UAlg R) := by ext b; simp [uShiftAlgHom]
        rw [hid, AlgHom.id_apply] at hprod_zero
        exact (mul_eq_zero.mp hprod_zero).resolve_left hg0_ne
  have hΔ_val : Δ = V ^ N := by
    dsimp [Δ]; rw [Finset.sum_range_succ _ N, Finset.sum_eq_zero fun k hk ↦ by
      rw [hδ_zero k (Finset.mem_range.mp hk), map_zero, zero_mul]]
    dsimp [δ]; rw [zero_add, ite_eq_right (by omega), hcN hN, map_one, one_mul]
  rw [eq_add_of_sub_eq hΔ_eq, hΔ_val, show uEmbed R ω (uMon (N : ℤ) + uMon (-(N : ℤ))) =
      LatticeTorus.monomial ![(N : ℤ), (N : ℤ), 0] +
        LatticeTorus.monomial ![-(N : ℤ), -(N : ℤ), 0] by simp [uEmbed, uMon], cfV_pow R ω N]
  abel

/-- Miraculous Chebyshev cancellation for `quantumTraceZ`. -/
theorem miraculousCancellation_z {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) {N : ℕ}
    (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N) :
    Polynomial.aeval (quantumTraceZ R ω) (Polynomial.Chebyshev.C R (N : ℤ)) =
      LatticeTorus.monomial ![(N : ℤ), 0, (N : ℤ)] +
        LatticeTorus.monomial ![-(N : ℤ), 0, -(N : ℤ)] +
        LatticeTorus.monomial ![-(N : ℤ), 0, (N : ℤ)] := by
  let φ : ChekhovFockTorus R ω →ₐ[R] ChekhovFockTorus R ω := (chekhovFockTwist R ω).toAlgHom
  have h := congrArg φ (miraculousCancellation_x ω hN hq)
  rw [← Polynomial.aeval_algHom_apply φ] at h
  change Polynomial.aeval (chekhovFockTwist R ω (quantumTraceX R ω)) _ =
    chekhovFockTwist R ω _ at h
  rw [chekhovFockTwist_X] at h
  simpa [chekhovFockTwist, edgeShift_vec3] using h

/-- Miraculous Chebyshev cancellation for `quantumTraceY`. -/
theorem miraculousCancellation_y {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) {N : ℕ}
    (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N) :
    Polynomial.aeval (quantumTraceY R ω) (Polynomial.Chebyshev.C R (N : ℤ)) =
      LatticeTorus.monomial ![0, (N : ℤ), (N : ℤ)] +
        LatticeTorus.monomial ![0, -(N : ℤ), -(N : ℤ)] +
        LatticeTorus.monomial ![0, (N : ℤ), -(N : ℤ)] := by
  let φ : ChekhovFockTorus R ω →ₐ[R] ChekhovFockTorus R ω := (chekhovFockTwist R ω).toAlgHom
  have h := congrArg φ (miraculousCancellation_z ω hN hq)
  rw [← Polynomial.aeval_algHom_apply φ] at h
  change Polynomial.aeval (chekhovFockTwist R ω (quantumTraceZ R ω)) _ =
    chekhovFockTwist R ω _ at h
  rw [chekhovFockTwist_Z] at h
  simpa [chekhovFockTwist, edgeShift_vec3] using h

private lemma zsmul_vec3 (N a b c : ℤ) :
    N • (![a, b, c] : Fin 3 → ℤ) = ![N * a, N * b, N * c] := by
  ext i; fin_cases i <;> simp
private lemma cfScaleHom_quantumTraceX {R : Type*} [CommRing R] (ω : Rˣ) (N : ℕ) :
    cfScaleHom R ω (N : ℤ) (quantumTraceX R (ω ^ ((N : ℤ) ^ 2))) =
      LatticeTorus.monomial ![(N : ℤ), (N : ℤ), 0] +
        LatticeTorus.monomial ![-(N : ℤ), -(N : ℤ), 0] +
        LatticeTorus.monomial ![(N : ℤ), -(N : ℤ), 0] := by
  rw [quantumTraceX, map_add, map_add, cfScaleHom, LatticeTorus.liftMonomialAlgHom_monomial,
    LatticeTorus.liftMonomialAlgHom_monomial, LatticeTorus.liftMonomialAlgHom_monomial,
    zsmul_vec3, zsmul_vec3, zsmul_vec3]
  simp
private lemma cfScaleHom_quantumTraceY {R : Type*} [CommRing R] (ω : Rˣ) (N : ℕ) :
    cfScaleHom R ω (N : ℤ) (quantumTraceY R (ω ^ ((N : ℤ) ^ 2))) =
      LatticeTorus.monomial ![0, (N : ℤ), (N : ℤ)] +
        LatticeTorus.monomial ![0, -(N : ℤ), -(N : ℤ)] +
        LatticeTorus.monomial ![0, (N : ℤ), -(N : ℤ)] := by
  rw [quantumTraceY, map_add, map_add, cfScaleHom, LatticeTorus.liftMonomialAlgHom_monomial,
    LatticeTorus.liftMonomialAlgHom_monomial, LatticeTorus.liftMonomialAlgHom_monomial,
    zsmul_vec3, zsmul_vec3, zsmul_vec3]
  simp
private lemma cfScaleHom_quantumTraceZ {R : Type*} [CommRing R] (ω : Rˣ) (N : ℕ) :
    cfScaleHom R ω (N : ℤ) (quantumTraceZ R (ω ^ ((N : ℤ) ^ 2))) =
      LatticeTorus.monomial ![(N : ℤ), 0, (N : ℤ)] +
        LatticeTorus.monomial ![-(N : ℤ), 0, -(N : ℤ)] +
        LatticeTorus.monomial ![-(N : ℤ), 0, (N : ℤ)] := by
  rw [quantumTraceZ, map_add, map_add, cfScaleHom, LatticeTorus.liftMonomialAlgHom_monomial,
    LatticeTorus.liftMonomialAlgHom_monomial, LatticeTorus.liftMonomialAlgHom_monomial,
    zsmul_vec3, zsmul_vec3, zsmul_vec3]
  simp
private lemma sq_zpow_sq {R : Type*} [CommRing R] (ω : Rˣ) (N : ℕ) :
    (ω ^ 2) ^ ((N : ℤ) ^ 2) = (ω ^ ((N : ℤ) ^ 2)) ^ 2 := by
  rw [← zpow_natCast ω 2, ← zpow_natCast (ω ^ ((N : ℤ) ^ 2)) 2, ← zpow_mul, ← zpow_mul]
  congr 1; ring

/-- **Bonahon–Wong Punctured-Torus Chebyshev–Frobenius Homomorphism**
`PuncturedTorusSkein R ((ω ^ 2) ^ (N ^ 2)) →ₐ[R] PuncturedTorusSkein R (ω ^ 2)`. -/
noncomputable def puncturedTorusChebyshevFrobenius {R : Type*} [CommRing R] [IsDomain R]
    (ω : Rˣ) {N : ℕ} (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N) :
    PuncturedTorusSkein R ((ω ^ 2) ^ ((N : ℤ) ^ 2)) →ₐ[R] PuncturedTorusSkein R (ω ^ 2) :=
  let ωN : Rˣ := ω ^ ((N : ℤ) ^ 2)
  let xN := Polynomial.aeval (x (R := R) (ω ^ 2)) (Polynomial.Chebyshev.C R (N : ℤ))
  let yN := Polynomial.aeval (y (R := R) (ω ^ 2)) (Polynomial.Chebyshev.C R (N : ℤ))
  let zN := Polynomial.aeval (z (R := R) (ω ^ 2)) (Polynomial.Chebyshev.C R (N : ℤ))
  have htrx : quantumTrace R ω xN = cfScaleHom R ω (N : ℤ) (quantumTrace R ωN (x (ωN ^ 2))) := by
    dsimp [xN, ωN]; rw [← Polynomial.aeval_algHom_apply, quantumTrace_x, quantumTrace_x,
      miraculousCancellation_x ω hN hq, cfScaleHom_quantumTraceX]
  have htry : quantumTrace R ω yN = cfScaleHom R ω (N : ℤ) (quantumTrace R ωN (y (ωN ^ 2))) := by
    dsimp [yN, ωN]; rw [← Polynomial.aeval_algHom_apply, quantumTrace_y, quantumTrace_y,
      miraculousCancellation_y ω hN hq, cfScaleHom_quantumTraceY]
  have htrz : quantumTrace R ω zN = cfScaleHom R ω (N : ℤ) (quantumTrace R ωN (z (ωN ^ 2))) := by
    dsimp [zN, ωN]; rw [← Polynomial.aeval_algHom_apply, quantumTrace_z, quantumTrace_z,
      miraculousCancellation_z ω hN hq, cfScaleHom_quantumTraceZ]
  have hqrel {u v w u' v' w' : PuncturedTorusSkein R (ω ^ 2)}
      {u0 v0 w0 : PuncturedTorusSkein R (ωN ^ 2)}
      (hu : quantumTrace R ω u = cfScaleHom R ω (N : ℤ) (quantumTrace R ωN u0))
      (hv : quantumTrace R ω v = cfScaleHom R ω (N : ℤ) (quantumTrace R ωN v0))
      (hw : quantumTrace R ω w = cfScaleHom R ω (N : ℤ) (quantumTrace R ωN w0))
      (h0 : qCommutator (ωN ^ 2) u0 v0 = qDiffSq (ωN ^ 2) • w0) :
      qCommutator ((ω ^ 2) ^ ((N : ℤ) ^ 2)) u v = qDiffSq ((ω ^ 2) ^ ((N : ℤ) ^ 2)) • w := by
    rw [sq_zpow_sq ω N]
    exact quantumTrace_injective R ω (by
      rw [map_qCommutator, map_smul, hu, hv, hw, ← map_qCommutator, ← map_qCommutator, h0,
        map_smul, map_smul])
  liftOfTriple ((ω ^ 2) ^ ((N : ℤ) ^ 2)) xN yN zN
    (hqrel (u' := xN) (v' := yN) (w' := zN) htrx htry htrz (qCommutator_x_y _))
    (hqrel (u' := zN) (v' := xN) (w' := yN) htrz htrx htry (qCommutator_z_x _))
    (hqrel (u' := yN) (v' := zN) (w' := xN) htry htrz htrx (qCommutator_y_z _))

/-- Image of `x` under `puncturedTorusChebyshevFrobenius`. -/
@[simp, grind =]
theorem puncturedTorusChebyshevFrobenius_x {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    {N : ℕ} (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N) :
    puncturedTorusChebyshevFrobenius ω hN hq (x ((ω ^ 2) ^ ((N : ℤ) ^ 2))) =
      Polynomial.aeval (x (ω ^ 2)) (Polynomial.Chebyshev.C R (N : ℤ)) := by
  simp [puncturedTorusChebyshevFrobenius]

/-- Image of `y` under `puncturedTorusChebyshevFrobenius`. -/
@[simp, grind =]
theorem puncturedTorusChebyshevFrobenius_y {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    {N : ℕ} (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N) :
    puncturedTorusChebyshevFrobenius ω hN hq (y ((ω ^ 2) ^ ((N : ℤ) ^ 2))) =
      Polynomial.aeval (y (ω ^ 2)) (Polynomial.Chebyshev.C R (N : ℤ)) := by
  simp [puncturedTorusChebyshevFrobenius]

/-- Image of `z` under `puncturedTorusChebyshevFrobenius`. -/
@[simp, grind =]
theorem puncturedTorusChebyshevFrobenius_z {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    {N : ℕ} (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N) :
    puncturedTorusChebyshevFrobenius ω hN hq (z ((ω ^ 2) ^ ((N : ℤ) ^ 2))) =
      Polynomial.aeval (z (ω ^ 2)) (Polynomial.Chebyshev.C R (N : ℤ)) := by
  simp [puncturedTorusChebyshevFrobenius]

/-- `quantumTrace R ω` intertwines `puncturedTorusChebyshevFrobenius` with `cfScaleHom R ω N`. -/
theorem quantumTrace_puncturedTorusChebyshevFrobenius {R : Type*} [CommRing R] [IsDomain R]
    (ω : Rˣ) {N : ℕ} (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N)
    (u : PuncturedTorusSkein R ((ω ^ 2) ^ ((N : ℤ) ^ 2))) :
    quantumTrace R ω (puncturedTorusChebyshevFrobenius ω hN hq u) =
      cfScaleHom R ω (N : ℤ)
        (quantumTrace R (ω ^ ((N : ℤ) ^ 2))
          (congrParam (by
            rw [← zpow_natCast ω 2, ← zpow_natCast (ω ^ ((N : ℤ) ^ 2)) 2, ← zpow_mul, ← zpow_mul]
            congr 1; ring) u)) :=
  DFunLike.congr_fun
    (hom_ext
      (by simp [← Polynomial.aeval_algHom_apply, miraculousCancellation_x ω hN hq,
        cfScaleHom_quantumTraceX])
      (by simp [← Polynomial.aeval_algHom_apply, miraculousCancellation_y ω hN hq,
        cfScaleHom_quantumTraceY])
      (by simp [← Polynomial.aeval_algHom_apply, miraculousCancellation_z ω hN hq,
        cfScaleHom_quantumTraceZ]) :
      (quantumTrace R ω).comp (puncturedTorusChebyshevFrobenius ω hN hq) =
        (cfScaleHom R ω (N : ℤ)).comp
          ((quantumTrace R (ω ^ ((N : ℤ) ^ 2))).comp (congrParam _).toAlgHom)) u

/-- **Injectivity of `puncturedTorusChebyshevFrobenius`**. -/
theorem puncturedTorusChebyshevFrobenius_injective {R : Type*} [CommRing R] [IsDomain R]
    (ω : Rˣ) {N : ℕ} (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N) :
    Function.Injective (puncturedTorusChebyshevFrobenius ω hN hq) := fun u v huv ↦ by
  apply (congrParam (sq_zpow_sq ω N)).injective
  apply quantumTrace_injective R (ω ^ ((N : ℤ) ^ 2))
  apply cfScaleHom_injective R ω (by omega : (N : ℤ) ≠ 0)
  rw [← quantumTrace_puncturedTorusChebyshevFrobenius ω hN hq u,
    ← quantumTrace_puncturedTorusChebyshevFrobenius ω hN hq v, huv]

/-- Puncture-filling `fillPunctureAlgHom` intertwines `puncturedTorusChebyshevFrobenius` with
`QuantumSkein.chebyshevFrobeniusHom`. -/
theorem fillPunctureAlgHom_puncturedTorusChebyshevFrobenius {R : Type*} [CommRing R] [IsDomain R]
    (ω : Rˣ) {N : ℕ} (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N)
    (u : PuncturedTorusSkein R ((ω ^ 2) ^ ((N : ℤ) ^ 2))) :
    fillPunctureAlgHom (ω ^ 2) (puncturedTorusChebyshevFrobenius ω hN hq u) =
      QuantumSkein.chebyshevFrobeniusHom R (ω ^ 2) (N : ℤ)
        (fillPunctureAlgHom ((ω ^ 2) ^ ((N : ℤ) ^ 2)) u) :=
  DFunLike.congr_fun
    (hom_ext (by simp [← Polynomial.aeval_algHom_apply])
      (by simp [← Polynomial.aeval_algHom_apply]) (by simp [← Polynomial.aeval_algHom_apply]) :
      (fillPunctureAlgHom (ω ^ 2)).comp (puncturedTorusChebyshevFrobenius ω hN hq) =
        (QuantumSkein.chebyshevFrobeniusHom R (ω ^ 2) (N : ℤ)).comp
          (fillPunctureAlgHom ((ω ^ 2) ^ ((N : ℤ) ^ 2)))) u

/-- `puncturedTorusChebyshevFrobenius` threads `boundaryLoop` by `Polynomial.Chebyshev.C R N`. -/
theorem puncturedTorusChebyshevFrobenius_boundaryLoop {R : Type*} [CommRing R] [IsDomain R]
    (ω : Rˣ) {N : ℕ} (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N) :
    puncturedTorusChebyshevFrobenius ω hN hq (boundaryLoop ((ω ^ 2) ^ ((N : ℤ) ^ 2))) =
      Polynomial.aeval (boundaryLoop (ω ^ 2)) (Polynomial.Chebyshev.C R (N : ℤ)) := by
  apply quantumTrace_injective R ω
  rw [quantumTrace_puncturedTorusChebyshevFrobenius, congrParam_boundaryLoop,
    quantumTrace_boundaryLoop, ← Polynomial.aeval_algHom_apply (quantumTrace R ω),
    quantumTrace_boundaryLoop]
  let bEmbed : UAlg R →ₐ[R] ChekhovFockTorus R ω :=
    LatticeTorus.liftMonomialAlgHom (fun a ↦ LatticeTorus.monomial ![2 * a 0, 2 * a 0, 2 * a 0])
      (by rw [LatticeTorus.one_def]; congr 1; ext i; fin_cases i <;> simp) fun a b ↦ by
        rw [LatticeTorus.monomial_mul_monomial, vec3_add, cfForm_vec3,
          show 2 * (2 * a 0 * (2 * b 0) - 2 * a 0 * (2 * b 0) + 2 * a 0 * (2 * b 0) -
            2 * a 0 * (2 * b 0) + 2 * a 0 * (2 * b 0) - 2 * a 0 * (2 * b 0)) = 0 by ring,
          neg_zero, zpow_zero, Units.val_one, one_smul]
        simp only [LinearMap.zero_apply, neg_zero, zpow_zero, Units.val_one, one_smul]
        congr 1; ext i; fin_cases i <;> simp <;> ring
  have hb1 : (LatticeTorus.monomial ![2, 2, 2] +
      LatticeTorus.monomial ![-2, -2, -2] : ChekhovFockTorus R ω) =
      bEmbed (uMon 1 + uMon (-1)) := by simp [bEmbed, uMon]
  rw [hb1, Polynomial.aeval_algHom_apply, aeval_chebyshev_C_uMon]
  simp only [bEmbed, uMon, map_add, LatticeTorus.liftMonomialAlgHom_monomial, cfScaleHom]
  congr 2 <;> (ext i; fin_cases i <;> simp <;> ring)

/-- **Bonahon–Wong Central Image Theorem on $K_{\omega^2}(\Sigma_{1,1})$**: when
`ω ^ (4 * (N : ℤ)) = 1`, the image of `puncturedTorusChebyshevFrobenius ω hN hq` lies in
`Subalgebra.center R (PuncturedTorusSkein R (ω ^ 2))`. -/
theorem puncturedTorusChebyshevFrobenius_mem_center {R : Type*} [CommRing R] [IsDomain R]
    (ω : Rˣ) {N : ℕ} (hN : 1 ≤ N) (hq : IsPrimitiveRoot ((ω ^ 8 : Rˣ) : R) N)
    (hω4 : ω ^ (4 * (N : ℤ)) = 1)
    (u : PuncturedTorusSkein R ((ω ^ 2) ^ ((N : ℤ) ^ 2))) :
    puncturedTorusChebyshevFrobenius ω hN hq u ∈
      Subalgebra.center R (PuncturedTorusSkein R (ω ^ 2)) := by
  have hcf_comm : ∀ (a b : Fin 3 → ℤ),
      (LatticeTorus.monomial ((N : ℤ) • a) : ChekhovFockTorus R ω) * LatticeTorus.monomial b =
        LatticeTorus.monomial b * LatticeTorus.monomial ((N : ℤ) • a) := fun a b ↦ by
    rw [LatticeTorus.monomial_comm isAlternatingForm_chekhovFockForm]
    set eps : ℤ := a 0 * b 1 - a 1 * b 0 + a 1 * b 2 - a 2 * b 1 + a 2 * b 0 - a 0 * b 2
    have hform : -2 * chekhovFockForm ((N : ℤ) • a) b = (4 * (N : ℤ)) * (-eps) := by
      dsimp [chekhovFockForm, eps]; simp; ring
    rw [hform, zpow_mul, hω4, one_zpow, Units.val_one, one_smul]
  have hscale_comm : ∀ (f : ChekhovFockTorus R (ω ^ ((N : ℤ) ^ 2))) (g : ChekhovFockTorus R ω),
      cfScaleHom R ω (N : ℤ) f * g = g * cfScaleHom R ω (N : ℤ) f := fun f g ↦ by
    induction f using LatticeTorus.induction_on with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ => rw [map_add, add_mul, mul_add, hf₁, hf₂]
    | monomial_smul a r =>
      rw [map_smul, smul_mul_assoc, mul_smul_comm]; congr 1
      rw [cfScaleHom, LatticeTorus.liftMonomialAlgHom_monomial]
      induction g using LatticeTorus.induction_on with
      | zero => simp
      | add g₁ g₂ hg₁ hg₂ => rw [mul_add, add_mul, hg₁, hg₂]
      | monomial_smul b s => rw [mul_smul_comm, smul_mul_assoc, hcf_comm a b]
  rw [Subalgebra.mem_center_iff]
  intro v; apply quantumTrace_injective R ω
  rw [map_mul, map_mul, quantumTrace_puncturedTorusChebyshevFrobenius]
  exact (hscale_comm _ _).symm

/-- Non-vacuity witness at `N = 3` and `ω = exp(π i / 6)`: `(ω ^ 8)` is a primitive cube root of
unity, `ω ^ (4 * 3) = 1`, `(ω ^ 2) ^ (3 ^ 2) = -1`, and `puncturedTorusChebyshevFrobenius` embeds
`PuncturedTorusSkein ℂ (-1)` injectively into the center of `PuncturedTorusSkein ℂ (ω ^ 2)`. -/
theorem bonahon_wong_cubic_root_witness :
    ∃ ω : ℂˣ,
      ∃ (hq : IsPrimitiveRoot ((ω ^ 8 : ℂˣ) : ℂ) 3),
        ω ^ (4 * (3 : ℤ)) = 1 ∧
        ((ω ^ 2) ^ ((3 : ℤ) ^ 2) : ℂˣ) = -1 ∧
        Function.Injective (puncturedTorusChebyshevFrobenius ω (by decide : 1 ≤ 3) hq) ∧
        ∀ u : PuncturedTorusSkein ℂ ((ω ^ 2) ^ ((3 : ℤ) ^ 2)),
          puncturedTorusChebyshevFrobenius ω (by decide : 1 ≤ 3) hq u ∈
            Subalgebra.center ℂ (PuncturedTorusSkein ℂ (ω ^ 2)) := by
  have hprim12 : IsPrimitiveRoot (TuraevViro.turaevViroRoot 6) 12 := by
    simpa using TuraevViro.isPrimitiveRoot_turaevViroRoot (by decide : 2 ≤ 6)
  let ω : ℂˣ :=
    Units.mk0 (TuraevViro.turaevViroRoot 6) (hprim12.ne_zero (by decide))
  have hω6 : (ω : ℂ) ^ 6 = -1 := TuraevViro.turaevViroRoot_pow_self (by decide : 2 ≤ 6)
  have hω12 : ω ^ (4 * (3 : ℤ)) = 1 := Units.ext hprim12.pow_eq_one
  have hq : IsPrimitiveRoot ((ω ^ 8 : ℂˣ) : ℂ) 3 := by
    have hcube : (((ω ^ 8 : ℂˣ) : ℂ)) ^ 3 = 1 := by
      change (TuraevViro.turaevViroRoot 6 ^ 8) ^ 3 = 1
      calc (TuraevViro.turaevViroRoot 6 ^ 8) ^ 3
          = (TuraevViro.turaevViroRoot 6 ^ 12) ^ 2 := by ring
        _ = 1 := by rw [hprim12.pow_eq_one, one_pow]
    have hne1 : ((ω ^ 8 : ℂˣ) : ℂ) ≠ 1 :=
      hprim12.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hne2 : (((ω ^ 8 : ℂˣ) : ℂ)) ^ 2 ≠ 1 := by
      change (TuraevViro.turaevViroRoot 6 ^ 8) ^ 2 ≠ 1
      rw [show (TuraevViro.turaevViroRoot 6 ^ 8) ^ 2 =
          TuraevViro.turaevViroRoot 6 ^ 12 *
            TuraevViro.turaevViroRoot 6 ^ 4 by ring,
        hprim12.pow_eq_one, one_mul]
      exact hprim12.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    refine (IsPrimitiveRoot.iff_def _ 3).mpr ⟨hcube, fun l hl ↦ ?_⟩
    rw [show l = 3 * (l / 3) + l % 3 from (Nat.div_add_mod l 3).symm,
      pow_add, pow_mul, hcube, one_pow, one_mul] at hl
    have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
    interval_cases hr : l % 3
    · exact Nat.dvd_of_mod_eq_zero hr
    · rw [pow_one] at hl; exact absurd hl hne1
    · exact absurd hl hne2
  have hneg1 : ((ω ^ 2) ^ ((3 : ℤ) ^ 2) : ℂˣ) = -1 := by
    apply Units.ext
    have hval : (((ω ^ 2) ^ ((3 : ℤ) ^ 2) : ℂˣ) : ℂ) = ((ω : ℂ) ^ 6) ^ 3 := by
      simp only [show (3 : ℤ) ^ 2 = ((9 : ℕ) : ℤ) by norm_num, zpow_natCast,
        Units.val_pow_eq_pow_val]
      ring
    rw [hval, hω6]; norm_num
  exact ⟨ω, hq, hω12, hneg1, puncturedTorusChebyshevFrobenius_injective ω (by decide) hq,
    puncturedTorusChebyshevFrobenius_mem_center ω (by decide) hq hω12⟩

end MiraculousCancellation

end PaperLib.KnotTheory.PuncturedTorusSkein
