module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Self-Adjoint Homogeneous Positivity Cones and Arithmetic Minimum Hypersurfaces
Matrix geometry and arithmetic minimum theory of self-adjoint homogeneous positivity cones of
Archimedean signature `(r₁, r₂)` and rank `N ≥ 2`, following M. Koecher, Amer. J. Math. **79**
(1957), 575–596, Math. Ann. **141** (1960), 384–432, and A. Ash, Math. Ann. **225** (1977), 69–76,
Section 2 and Theorem on p. 71 (`PositConePoint`, `IsPositConePoint`, `posDef_trace_sq_pos`,
`normedEval`, `coneMin`, `minVectorSet`, `radialRetract`, `realQuadEval_norm_sq_bound`).
-/

@[expose] public section

namespace Algebra.KTheory.KoecherPositCone

open scoped Matrix ComplexOrder

/-! ### §1. Positivity Cone Carrier, Trace Pairing, and Koecher Congruence Action -/

/-- Total Archimedean degree `d = r₁ + 2 r₂` of a number-field signature `(r₁, r₂)`. -/
def signatureDegree (r₁ r₂ : ℕ) : ℕ := r₁ + 2 * r₂
/-- Ambient signature-`(r₁, r₂)` rank-`N` Archimedean matrix point. -/
structure PositConePoint (N r₁ r₂ : ℕ) where
  /-- Real `N × N` matrix components indexed by the `r₁` real places. -/
  realFactor : Fin r₁ → Matrix (Fin N) (Fin N) ℝ
  /-- Complex `N × N` matrix components indexed by the `r₂` complex places. -/
  complexFactor : Fin r₂ → Matrix (Fin N) (Fin N) ℂ
/-- Self-adjointness predicate requiring symmetric real factors and Hermitian complex factors. -/
def IsSelfAdjointPoint {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) : Prop :=
  (∀ i : Fin r₁, (P.realFactor i).IsSymm) ∧ (∀ j : Fin r₂, (P.complexFactor j).IsHermitian)
/-- Membership in the self-adjoint positivity cone `C_N(F)` (`2 ≤ N`, `1 ≤ r₁ + 2 r₂`). -/
def IsPositConePoint {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) : Prop :=
  2 ≤ N ∧ 1 ≤ signatureDegree r₁ r₂ ∧
    (∀ i : Fin r₁, (P.realFactor i).PosDef) ∧ (∀ j : Fin r₂, (P.complexFactor j).PosDef)
/-- Pointwise matrix addition of two ambient Archimedean matrix points. -/
noncomputable def coneAdd {N r₁ r₂ : ℕ} (P Q : PositConePoint N r₁ r₂) :
    PositConePoint N r₁ r₂ :=
  ⟨fun i ↦ P.realFactor i + Q.realFactor i, fun j ↦ P.complexFactor j + Q.complexFactor j⟩
/-- Uniform real scalar multiplication on an ambient Archimedean matrix point. -/
noncomputable def coneScale {N r₁ r₂ : ℕ} (c : ℝ) (P : PositConePoint N r₁ r₂) :
    PositConePoint N r₁ r₂ :=
  ⟨fun i ↦ c • P.realFactor i, fun j ↦ c • P.complexFactor j⟩
/-- Central `(ℝ_{>0})^{r₁ + r₂}` placewise homothetic scaling on `PositConePoint N r₁ r₂`. -/
noncomputable def centralHomothety {N r₁ r₂ : ℕ} (t : Fin r₁ → ℝ) (s : Fin r₂ → ℝ)
    (P : PositConePoint N r₁ r₂) : PositConePoint N r₁ r₂ :=
  ⟨fun i ↦ t i • P.realFactor i, fun j ↦ s j • P.complexFactor j⟩
/-- Koecher trace pairing `⟨X, Y⟩ = ∑ᵢ tr(Xᵢ Yᵢ) + ∑ⱼ Re(tr(Xⱼ Yⱼ))`. -/
noncomputable def coneTracePairing {N r₁ r₂ : ℕ} (X Y : PositConePoint N r₁ r₂) : ℝ :=
  (∑ i : Fin r₁, ((X.realFactor i) * (Y.realFactor i)).trace) +
    (∑ j : Fin r₂, ((X.complexFactor j) * (Y.complexFactor j)).trace.re)
/-- Signature-`(r₁, r₂)` rank-`N` Archimedean congruence transformation family. -/
structure CongruenceOperator (N r₁ r₂ : ℕ) where
  /-- Real `N × N` operator factors at the `r₁` real places. -/
  realMat : Fin r₁ → Matrix (Fin N) (Fin N) ℝ
  /-- Complex `N × N` operator factors at the `r₂` complex places. -/
  complexMat : Fin r₂ → Matrix (Fin N) (Fin N) ℂ
/-- Placewise matrix composition of two Archimedean congruence operators. -/
noncomputable def operatorComp {N r₁ r₂ : ℕ} (g h : CongruenceOperator N r₁ r₂) :
    CongruenceOperator N r₁ r₂ :=
  ⟨fun i ↦ g.realMat i * h.realMat i, fun j ↦ g.complexMat j * h.complexMat j⟩
/-- Nonsingularity predicate requiring unit determinants at all places. -/
def IsNonsingularOperator {N r₁ r₂ : ℕ} (g : CongruenceOperator N r₁ r₂) : Prop :=
  (∀ i : Fin r₁, IsUnit (g.realMat i).det) ∧ (∀ j : Fin r₂, IsUnit (g.complexMat j).det)
/-- Archimedean norm-determinant `(∏ᵢ |det gᵢ|) · (∏ⱼ |det gⱼ|²)` of a congruence operator. -/
noncomputable def operatorAbsDet {N r₁ r₂ : ℕ} (g : CongruenceOperator N r₁ r₂) : ℝ :=
  (∏ i : Fin r₁, |(g.realMat i).det|) * (∏ j : Fin r₂, Complex.normSq (g.complexMat j).det)
/-- Unimodularity predicate requiring nonsingularity and unit Archimedean norm-determinant. -/
def IsUnimodularOperator {N r₁ r₂ : ℕ} (g : CongruenceOperator N r₁ r₂) : Prop :=
  IsNonsingularOperator g ∧ operatorAbsDet g = 1
/-- Koecher congruence action `(g, P) ↦ (gᵢ Pᵢ gᵢᵀ, gⱼ Pⱼ gⱼᴴ)` on `PositConePoint N r₁ r₂`. -/
noncomputable def congruenceAct {N r₁ r₂ : ℕ} (g : CongruenceOperator N r₁ r₂)
    (P : PositConePoint N r₁ r₂) : PositConePoint N r₁ r₂ :=
  ⟨fun i ↦ g.realMat i * P.realFactor i * (g.realMat i)ᵀ,
   fun j ↦ g.complexMat j * P.complexFactor j * (g.complexMat j)ᴴ⟩
/-- Diagonal arithmetic congruence action of an integral matrix `γ ∈ M_N(ℤ)` across all places. -/
noncomputable def intCongruenceAct {N r₁ r₂ : ℕ} (γ : Matrix (Fin N) (Fin N) ℤ)
    (P : PositConePoint N r₁ r₂) : PositConePoint N r₁ r₂ :=
  ⟨fun i ↦ (γ.map Int.cast) * P.realFactor i * (γ.map Int.cast)ᵀ,
   fun j ↦ (γ.map Int.cast) * P.complexFactor j * (γ.map Int.cast)ᴴ⟩
private theorem positConePoint_ext {N r₁ r₂ : ℕ} : ∀ {P Q : PositConePoint N r₁ r₂},
    P.realFactor = Q.realFactor → P.complexFactor = Q.complexFactor → P = Q
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
private theorem single_ne_zero_of_ne {N : ℕ} {α : Type*} [DecidableEq (Fin N)] [Zero α]
    (i : Fin N) {a : α} (ha : a ≠ 0) : (Pi.single i a : Fin N → α) ≠ 0 :=
  fun h0 ↦ ha (by simpa using congrFun h0 i)
/-- Real place evaluation of `coneAdd` reduces to matrix addition. -/
@[scoped simp]
theorem coneAdd_realFactor {N r₁ r₂ : ℕ} (P Q : PositConePoint N r₁ r₂) (i : Fin r₁) :
    (coneAdd P Q).realFactor i = P.realFactor i + Q.realFactor i := rfl
/-- Real place evaluation of `coneScale` reduces to real scalar multiplication. -/
@[scoped simp]
theorem coneScale_realFactor {N r₁ r₂ : ℕ} (c : ℝ) (P : PositConePoint N r₁ r₂) (i : Fin r₁) :
    (coneScale c P).realFactor i = c • P.realFactor i := rfl
/-- Every point of the positivity cone `C_N(F)` is self-adjoint at all real and complex places. -/
theorem isPositConePoint_imp_selfAdjoint {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) : IsSelfAdjointPoint P := by
  refine ⟨fun i ↦ ?_, fun j ↦ (hP.2.2.2 j).isHermitian⟩
  simpa [Matrix.IsSymm, Matrix.IsHermitian] using (hP.2.2.1 i).isHermitian
private theorem coneScale_one {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) : coneScale 1 P = P :=
  positConePoint_ext (funext fun i ↦ one_smul ℝ (P.realFactor i))
    (funext fun j ↦ one_smul ℝ (P.complexFactor j))
private theorem coneScale_mul {N r₁ r₂ : ℕ} (a b : ℝ) (P : PositConePoint N r₁ r₂) :
    coneScale (a * b) P = coneScale a (coneScale b P) :=
  positConePoint_ext (funext fun i ↦ mul_smul a b (P.realFactor i))
    (funext fun j ↦ mul_smul a b (P.complexFactor j))
private theorem isPositConePoint_coneAdd {N r₁ r₂ : ℕ} {P Q : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) (hQ : IsPositConePoint Q) : IsPositConePoint (coneAdd P Q) :=
  ⟨hP.1, hP.2.1, fun i ↦ (hP.2.2.1 i).add (hQ.2.2.1 i), fun j ↦ (hP.2.2.2 j).add (hQ.2.2.2 j)⟩
private theorem posDef_real_smul_real {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosDef) (c : ℝ) (hc : 0 < c) : (c • M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨Matrix.ext fun r s ↦ by simpa using congrArg (c * ·) (Matrix.IsHermitian.apply hM.1 r s),
    fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ ((c • M) *ᵥ x) = c * (star x ⬝ᵥ (M *ᵥ x)) by
    simp [Matrix.smul_mulVec, dotProduct_smul]]
  exact mul_pos hc (hM.2 hx)
private theorem posDef_real_smul_complex {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.PosDef) (c : ℝ) (hc : 0 < c) : (c • M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨Matrix.ext fun r s ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : star (M s r) = M r s := Matrix.IsHermitian.apply hM.1 r s
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul]
    rw [star_mul, h1, Complex.star_def, Complex.conj_ofReal, mul_comm]
  · have hpos : 0 < star x ⬝ᵥ (M *ᵥ x) := hM.2 hx
    rw [show star x ⬝ᵥ ((c • M) *ᵥ x) = (c : ℂ) * (star x ⬝ᵥ (M *ᵥ x)) by
      simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]]
    rw [Complex.lt_def] at hpos ⊢
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpos ⊢
    refine ⟨mul_pos hc hpos.1, by simp [← hpos.2]⟩
/-- Positive real scaling preserves the positivity cone `C_N(F)`. -/
theorem isPositConePoint_coneScale {N r₁ r₂ : ℕ} (c : ℝ) (hc : 0 < c)
    {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P) :
    IsPositConePoint (coneScale c P) :=
  ⟨hP.1, hP.2.1, fun i ↦ posDef_real_smul_real (hP.2.2.1 i) c hc,
    fun j ↦ posDef_real_smul_complex (hP.2.2.2 j) c hc⟩
/-- Convex-cone closure of `C_N(F)`: for `0 < a` and `0 < b`, `a • P + b • Q` lies in `C_N(F)`. -/
theorem isPositConePoint_convex_comb {N r₁ r₂ : ℕ} (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {P Q : PositConePoint N r₁ r₂} (hP : IsPositConePoint P) (hQ : IsPositConePoint Q) :
    IsPositConePoint (coneAdd (coneScale a P) (coneScale b Q)) :=
  isPositConePoint_coneAdd (isPositConePoint_coneScale a ha hP)
    (isPositConePoint_coneScale b hb hQ)
/-- Central `(ℝ_{>0})^{r₁ + r₂}` homothetic scaling preserves `C_N(F)`. -/
theorem isPositConePoint_centralHomothety {N r₁ r₂ : ℕ} (t : Fin r₁ → ℝ) (s : Fin r₂ → ℝ)
    (ht : ∀ i : Fin r₁, 0 < t i) (hs : ∀ j : Fin r₂, 0 < s j)
    {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P) :
    IsPositConePoint (centralHomothety t s P) :=
  ⟨hP.1, hP.2.1, fun i ↦ posDef_real_smul_real (hP.2.2.1 i) (t i) (ht i),
    fun j ↦ posDef_real_smul_complex (hP.2.2.2 j) (s j) (hs j)⟩
/-- Symmetry of the Koecher trace pairing `coneTracePairing X Y = coneTracePairing Y X`. -/
theorem coneTracePairing_comm {N r₁ r₂ : ℕ} (X Y : PositConePoint N r₁ r₂) :
    coneTracePairing X Y = coneTracePairing Y X := by
  unfold coneTracePairing
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ Matrix.trace_mul_comm (X.realFactor i) (Y.realFactor i))
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.trace_mul_comm (X.complexFactor j) (Y.complexFactor j)]
/-- Strict positivity `0 < tr(A²)` for any real positive-definite `N × N` matrix with `2 ≤ N`. -/
theorem posDef_trace_sq_pos {N : ℕ} (hN : 2 ≤ N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) : 0 < (A * A).trace := by
  let i0 : Fin N := ⟨0, by omega⟩
  have ha00 : 0 < A i0 i0 := by
    simpa [i0] using hA.dotProduct_mulVec_pos (single_ne_zero_of_ne i0 (one_ne_zero : (1 : ℝ) ≠ 0))
  rw [show (A * A).trace = ∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show A j i = A i j by simpa using Matrix.IsHermitian.apply hA.isHermitian i j, sq]]
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) ⟨i0, by simp, ?_⟩
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i0, by simp, sq_pos_of_pos ha00⟩
private theorem complex_posDef_re_trace_sq_pos {N : ℕ} (hN : 2 ≤ N)
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.PosDef) : 0 < (B * B).trace.re := by
  let i0 : Fin N := ⟨0, by omega⟩
  have hb00 : B i0 i0 ≠ 0 := fun hz ↦ by
    have hp := hB.re_dotProduct_pos (single_ne_zero_of_ne i0 (one_ne_zero : (1 : ℂ) ≠ 0))
    simp [i0, hz] at hp
  rw [show (B * B).trace.re = ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (B i j) by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.IsHermitian.apply hB.isHermitian j i]
    simp [Complex.normSq_apply]]
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨i0, by simp, ?_⟩
  exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨i0, by simp, Complex.normSq_pos.mpr hb00⟩
/-- Strict self-positivity `0 < ⟨P, P⟩` of the Koecher trace pairing on `C_N(F)`. -/
theorem coneTracePairing_self_pos {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) : 0 < coneTracePairing P P := by
  unfold coneTracePairing
  have hR : ∀ i, 0 < ((P.realFactor i) * (P.realFactor i)).trace :=
    fun i ↦ posDef_trace_sq_pos hP.1 (hP.2.2.1 i)
  have hC : ∀ j, 0 < ((P.complexFactor j) * (P.complexFactor j)).trace.re :=
    fun j ↦ complex_posDef_re_trace_sq_pos hP.1 (hP.2.2.2 j)
  have hdeg : 1 ≤ r₁ + 2 * r₂ := hP.2.1
  rcases Nat.eq_zero_or_pos r₁ with hr₁ | hr₁
  · subst hr₁
    simpa using Finset.sum_pos (fun j _ ↦ hC j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  · linarith [Finset.sum_pos (fun i _ ↦ hR i) ⟨⟨0, hr₁⟩, Finset.mem_univ _⟩,
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ le_of_lt (hC j)]
/-- Multiplicativity of `operatorAbsDet` under operator composition. -/
theorem operatorAbsDet_comp {N r₁ r₂ : ℕ} (g h : CongruenceOperator N r₁ r₂) :
    operatorAbsDet (operatorComp g h) = operatorAbsDet g * operatorAbsDet h := by
  unfold operatorAbsDet operatorComp
  rw [show (∏ i : Fin r₁, |(g.realMat i * h.realMat i).det|) =
      (∏ i : Fin r₁, |(g.realMat i).det|) * (∏ i : Fin r₁, |(h.realMat i).det|) by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Matrix.det_mul, abs_mul],
    show (∏ j : Fin r₂, Complex.normSq (g.complexMat j * h.complexMat j).det) =
      (∏ j : Fin r₂, Complex.normSq (g.complexMat j).det) *
        (∏ j : Fin r₂, Complex.normSq (h.complexMat j).det) by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Matrix.det_mul, map_mul]]
  ring
/-- Koecher congruence invariance of `C_N(F)`: nonsingular operators preserve `IsPositConePoint`. -/
theorem isPositConePoint_congruenceAct {N r₁ r₂ : ℕ} {g : CongruenceOperator N r₁ r₂}
    (hg : IsNonsingularOperator g) {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P) :
    IsPositConePoint (congruenceAct g P) := by
  refine ⟨hP.1, hP.2.1, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp [congruenceAct]
    have hUnit : IsUnit (g.realMat i) := (Matrix.isUnit_iff_isUnit_det _).mpr (hg.1 i)
    have hpd := (hP.2.2.1 i).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hUnit)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
  · dsimp [congruenceAct]
    have hUnit : IsUnit (g.complexMat j) := (Matrix.isUnit_iff_isUnit_det _).mpr (hg.2 j)
    exact (hP.2.2.2 j).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hUnit)
/-- Nonsingular integral matrices (`IsUnit γ.det`, i.e. `γ ∈ GL_N(ℤ)`) preserve `C_N(F)`. -/
theorem isPositConePoint_intCongruenceAct {N r₁ r₂ : ℕ} {γ : Matrix (Fin N) (Fin N) ℤ}
    (hγ : IsUnit γ.det) {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P) :
    IsPositConePoint (intCongruenceAct γ P) := by
  have hdetR : ((γ.map (Int.cast : ℤ → ℝ)).det) = (γ.det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) γ).symm
  have hdetC : ((γ.map (Int.cast : ℤ → ℂ)).det) = (γ.det : ℂ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℂ) γ).symm
  exact isPositConePoint_congruenceAct
    (g := ⟨fun _ ↦ γ.map Int.cast, fun _ ↦ γ.map Int.cast⟩)
    ⟨fun _ ↦ hdetR.symm ▸ hγ.map (Int.castRingHom ℝ),
     fun _ ↦ hdetC.symm ▸ hγ.map (Int.castRingHom ℂ)⟩ hP

/-! ### §2. Normed Arithmetic Evaluation, Homogeneity, and Chordal Superadditivity -/

/-- Real quadratic form evaluation `xᵀ A x = x ⬝ᵥ (A *ᵥ x)` on `ℝ^N`. -/
def realQuadEval {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)
/-- Real-part Hermitian form evaluation `Re(x̄ᵀ A x) = (star z ⬝ᵥ (A *ᵥ z)).re` on `ℂ^N`. -/
noncomputable def complexHermEval {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : Fin N → ℂ) : ℝ :=
  (star z ⬝ᵥ (A *ᵥ z)).re
/-- Canonical embedding of an integral lattice vector `x ∈ ℤ^N` into `ℝ^N`. -/
def intVecReal {N : ℕ} (x : Fin N → ℤ) : Fin N → ℝ := fun k ↦ (x k : ℝ)
/-- Nonzero integral lattice `ℤ^N \ {0}`. -/
def nonzeroLatticeSet (N : ℕ) : Set (Fin N → ℤ) := {x : Fin N → ℤ | x ≠ 0}
/-- Ash–Koecher normed evaluation `Q_norm(P, x) = (∏ᵢ xᵀ Pᵢ x) · (∏ⱼ Re(x̄ᵀ Pⱼ x)²)` on `ℤ^N`. -/
noncomputable def normedEval {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) (x : Fin N → ℤ) : ℝ :=
  (∏ i : Fin r₁, realQuadEval (P.realFactor i) (intVecReal x)) *
    (∏ j : Fin r₂, (complexHermEval (P.complexFactor j) (fun k ↦ (x k : ℂ))) ^ 2)
/-- Degree-`1` normalized arithmetic evaluation `Q_norm(P, x) ^ (1 / (r₁ + 2 r₂))`. -/
noncomputable def degOneEval {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) (x : Fin N → ℤ) : ℝ :=
  (normedEval P x) ^ (1 / (signatureDegree r₁ r₂ : ℝ))
/-- `GL_N(ℤ)`-invariant degree-`1` minimum `μ(P) = inf_{0 ≠ x ∈ ℤ^N} degOneEval(P, x)`. -/
noncomputable def coneMin {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) : ℝ :=
  sInf ((degOneEval P) '' nonzeroLatticeSet N)
private theorem realQuadEval_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    {x : Fin N → ℝ} (hx : x ≠ 0) : 0 < realQuadEval A x := by
  simpa [realQuadEval] using hA.dotProduct_mulVec_pos hx
/-- Strict positivity of `complexHermEval A z` for positive-definite `A` and `z ≠ 0`. -/
theorem complexHermEval_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef)
    {z : Fin N → ℂ} (hz : z ≠ 0) : 0 < complexHermEval A z := by
  simpa [complexHermEval] using hA.re_dotProduct_pos hz
private theorem intVecReal_ne_zero {N : ℕ} {x : Fin N → ℤ} (hx : x ≠ 0) : intVecReal x ≠ 0 :=
  fun h0 ↦ hx (funext fun k ↦ Int.cast_eq_zero.mp (congrFun h0 k))
private theorem intVecComplex_ne_zero {N : ℕ} {x : Fin N → ℤ} (hx : x ≠ 0) :
    (fun k : Fin N ↦ (x k : ℂ)) ≠ 0 :=
  fun h0 ↦ hx (funext fun k ↦ Int.cast_eq_zero.mp (congrFun h0 k))
private theorem intVecReal_norm_ge_one {N : ℕ} {x : Fin N → ℤ} (hx : x ≠ 0) :
    1 ≤ ‖intVecReal x‖ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin N, x k ≠ 0 := Function.ne_iff.mp hx
  have h1R : (1 : ℝ) ≤ |(x k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  exact le_trans h1R
    (by simpa [intVecReal, Real.norm_eq_abs] using norm_le_pi_norm (intVecReal x) k)
/-- Strict positivity `0 < Q_norm(P, x)` on every nonzero lattice vector `x ∈ ℤ^N \ {0}`. -/
theorem normedEval_pos {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P)
    {x : Fin N → ℤ} (hx : x ≠ 0) : 0 < normedEval P x :=
  mul_pos (Finset.prod_pos fun i _ ↦ realQuadEval_pos (hP.2.2.1 i) (intVecReal_ne_zero hx))
    (Finset.prod_pos fun j _ ↦
      sq_pos_of_pos (complexHermEval_pos (hP.2.2.2 j) (intVecComplex_ne_zero hx)))
private theorem degOneEval_pos {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P)
    {x : Fin N → ℤ} (hx : x ≠ 0) : 0 < degOneEval P x :=
  Real.rpow_pos_of_pos (normedEval_pos hP hx) _
/-- Degree-`d` homogeneity `Q_norm(t · P, x) = t^{r₁ + 2 r₂} Q_norm(P, x)`. -/
theorem normedEval_coneScale {N r₁ r₂ : ℕ} (t : ℝ) (P : PositConePoint N r₁ r₂)
    (x : Fin N → ℤ) :
    normedEval (coneScale t P) x = t ^ (signatureDegree r₁ r₂) * normedEval P x := by
  unfold normedEval coneScale signatureDegree
  have htermR : ∀ i : Fin r₁, realQuadEval (t • P.realFactor i) (intVecReal x) =
      t * realQuadEval (P.realFactor i) (intVecReal x) := fun i ↦ by
    simp [realQuadEval, Matrix.smul_mulVec, dotProduct_smul]
  have htermC : ∀ j : Fin r₂,
      (complexHermEval (t • P.complexFactor j) (fun k ↦ (x k : ℂ))) ^ 2 =
        (t ^ 2) * (complexHermEval (P.complexFactor j) (fun k ↦ (x k : ℂ))) ^ 2 := fun j ↦ by
    rw [show complexHermEval (t • P.complexFactor j) (fun k ↦ (x k : ℂ)) =
        t * complexHermEval (P.complexFactor j) (fun k ↦ (x k : ℂ)) by
      simp [complexHermEval, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]]
    ring
  rw [Finset.prod_congr rfl fun i _ ↦ htermR i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_congr rfl fun j _ ↦ htermC j, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin, ← pow_mul t 2 r₂,
    pow_add]
  ring
/-- Degree-`1` positive homogeneity `degOneEval (t · P) x = t * degOneEval P x` (`0 < t`). -/
theorem degOneEval_coneScale {N r₁ r₂ : ℕ} (t : ℝ) (ht : 0 < t)
    (hd : 1 ≤ signatureDegree r₁ r₂) {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P)
    {x : Fin N → ℤ} (hx : x ≠ 0) :
    degOneEval (coneScale t P) x = t * degOneEval P x := by
  unfold degOneEval
  have ht0 : 0 ≤ t := le_of_lt ht
  have hd_pos : 0 < (signatureDegree r₁ r₂ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  rw [normedEval_coneScale, Real.mul_rpow (pow_nonneg ht0 _) (le_of_lt (normedEval_pos hP hx)),
    ← Real.rpow_natCast t (signatureDegree r₁ r₂), ← Real.rpow_mul ht0,
    mul_one_div_cancel (ne_of_gt hd_pos), Real.rpow_one]
private theorem degOneEval_intCongruenceAct {N r₁ r₂ : ℕ} (γ : Matrix (Fin N) (Fin N) ℤ)
    (P : PositConePoint N r₁ r₂) (x : Fin N → ℤ) :
    degOneEval (intCongruenceAct γ P) x = degOneEval P (γᵀ *ᵥ x) := by
  have hR_vec : intVecReal (γᵀ *ᵥ x) = intVecReal x ᵥ* (γ.map Int.cast) :=
    funext fun k ↦ by simp [intVecReal, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have hR_tr : (γ.map Int.cast)ᵀ *ᵥ intVecReal x = intVecReal x ᵥ* (γ.map Int.cast) :=
    funext fun k ↦ by simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have hC_vec : (fun k : Fin N ↦ ((γᵀ *ᵥ x) k : ℂ)) =
      (γ.map Int.cast)ᴴ *ᵥ (fun k : Fin N ↦ (x k : ℂ)) :=
    funext fun k ↦ by simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  unfold degOneEval normedEval
  congr 1
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  · dsimp only [intCongruenceAct, realQuadEval]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hR_vec, hR_tr]
  · congr 1
    dsimp only [intCongruenceAct, complexHermEval]
    rw [hC_vec, show star ((γ.map (Int.cast : ℤ → ℂ))ᴴ *ᵥ (fun k : Fin N ↦ (x k : ℂ))) =
        star (fun k : Fin N ↦ (x k : ℂ)) ᵥ* (γ.map (Int.cast : ℤ → ℂ)) by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose],
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
private theorem mem_nonzeroLatticeSet_single {N : ℕ} (hN : 2 ≤ N) :
    Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℤ) ∈ nonzeroLatticeSet N :=
  single_ne_zero_of_ne ⟨0, by omega⟩ (one_ne_zero : (1 : ℤ) ≠ 0)
/-- Any unimodular integral matrix `γ ∈ GL_N(ℤ)` maps `nonzeroLatticeSet N` bijectively onto
itself via `x ↦ γᵀ *ᵥ x`. -/
theorem unimodular_bij_nonzeroLatticeSet {N : ℕ} {γ : Matrix (Fin N) (Fin N) ℤ}
    (hγ : IsUnit γ.det) :
    (fun x : Fin N → ℤ ↦ γᵀ *ᵥ x) '' nonzeroLatticeSet N = nonzeroLatticeSet N := by
  have hUnitT : IsUnit γᵀ := (Matrix.isUnit_iff_isUnit_det γᵀ).mpr (by rwa [Matrix.det_transpose])
  have hinj : Function.Injective γᵀ.mulVec := Matrix.mulVec_injective_of_isUnit hUnitT
  rcases hUnitT with ⟨u, hu⟩
  ext y
  simp only [Set.mem_image, nonzeroLatticeSet, Set.mem_ofPred_eq]
  refine ⟨?_, fun hy ↦ ⟨(↑u⁻¹ : Matrix (Fin N) (Fin N) ℤ) *ᵥ y, fun h0 ↦ hy ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩ hy0
    exact hx (hinj (by simpa [Matrix.mulVec_zero] using hy0))
  · have hmul : γᵀ *ᵥ ((↑u⁻¹ : Matrix (Fin N) (Fin N) ℤ) *ᵥ y) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec] at hmul
  · rw [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]
/-- Unimodular `GL_N(ℤ)` congruence invariance of `coneMin`: `μ(γ · P) = μ(P)`. -/
theorem coneMin_intCongruenceAct {N r₁ r₂ : ℕ} {γ : Matrix (Fin N) (Fin N) ℤ}
    (hγ : IsUnit γ.det) (P : PositConePoint N r₁ r₂) :
    coneMin (intCongruenceAct γ P) = coneMin P := by
  unfold coneMin
  rw [show (degOneEval (intCongruenceAct γ P)) '' nonzeroLatticeSet N =
      (degOneEval P) '' ((fun x : Fin N → ℤ ↦ γᵀ *ᵥ x) '' nonzeroLatticeSet N) by
    rw [← Set.image_comp]
    exact Set.image_congr fun x _ ↦ degOneEval_intCongruenceAct γ P x,
    unimodular_bij_nonzeroLatticeSet hγ]
private theorem degOneEval_superadditive {N r₁ r₂ : ℕ} {P Q : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) (hQ : IsPositConePoint Q) {x : Fin N → ℤ} (hx : x ≠ 0) :
    degOneEval P x + degOneEval Q x ≤ degOneEval (coneAdd P Q) x := by
  have hPQ : IsPositConePoint (coneAdd P Q) := isPositConePoint_coneAdd hP hQ
  have hCpos : 0 < degOneEval (coneAdd P Q) x := degOneEval_pos hPQ hx
  have hQCpos : 0 < normedEval (coneAdd P Q) x := normedEval_pos hPQ hx
  let w : Fin r₁ ⊕ Fin r₂ → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
  have hw0 : ∀ v ∈ (Finset.univ : Finset (Fin r₁ ⊕ Fin r₂)), 0 ≤ w v :=
    fun v _ ↦ Sum.rec (fun _ ↦ by norm_num [w]) (fun _ ↦ by norm_num [w]) v
  have hw_sum : (∑ v : Fin r₁ ⊕ Fin r₂, w v) = (signatureDegree r₁ r₂ : ℝ) := by
    simp [w, signatureDegree]
    ring
  have hd_pos : 0 < (signatureDegree r₁ r₂ : ℝ) := Nat.cast_pos.mpr hP.2.1
  have hw_pos : 0 < ∑ v : Fin r₁ ⊕ Fin r₂, w v := by rwa [hw_sum]
  let val : PositConePoint N r₁ r₂ → Fin r₁ ⊕ Fin r₂ → ℝ := fun R ↦
    Sum.elim (fun i ↦ realQuadEval (R.realFactor i) (intVecReal x))
      (fun j ↦ complexHermEval (R.complexFactor j) (fun k ↦ (x k : ℂ)))
  have hval_pos : ∀ R, IsPositConePoint R → ∀ v, 0 < val R v := fun R hR v ↦
    Sum.rec (fun i ↦ realQuadEval_pos (hR.2.2.1 i) (intVecReal_ne_zero hx))
      (fun j ↦ complexHermEval_pos (hR.2.2.2 j) (intVecComplex_ne_zero hx)) v
  have hratio : ∀ R, IsPositConePoint R → degOneEval R x / degOneEval (coneAdd P Q) x ≤
      (∑ v, w v * (val R v / val (coneAdd P Q) v)) / (signatureDegree r₁ r₂ : ℝ) := by
    intro R hR
    have hz : ∀ v ∈ (Finset.univ : Finset (Fin r₁ ⊕ Fin r₂)),
        0 ≤ val R v / val (coneAdd P Q) v :=
      fun v _ ↦ div_nonneg (le_of_lt (hval_pos R hR v)) (le_of_lt (hval_pos _ hPQ v))
    have hgm := Real.geom_mean_le_arith_mean Finset.univ w
      (fun v ↦ val R v / val (coneAdd P Q) v) hw0 hw_pos hz
    have hprod : (∏ v, (val R v / val (coneAdd P Q) v) ^ w v) =
        normedEval R x / normedEval (coneAdd P Q) x := by
      rw [Fintype.prod_sum_type]
      have hsq : ∀ j : Fin r₂, (val R (Sum.inr j) / val (coneAdd P Q) (Sum.inr j)) ^ (2 : ℝ) =
          val R (Sum.inr j) ^ 2 / val (coneAdd P Q) (Sum.inr j) ^ 2 := fun j ↦ by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
      simp only [w, Sum.elim_inl, Sum.elim_inr, Real.rpow_one, Finset.prod_div_distrib]
      simp_rw [hsq]
      rw [Finset.prod_div_distrib, div_mul_div_comm]
      rfl
    rwa [hprod, hw_sum, ← one_div,
      Real.div_rpow (le_of_lt (normedEval_pos hR hx)) (le_of_lt hQCpos)] at hgm
  have hunit : ∀ v, w v * (val P v / val (coneAdd P Q) v) +
      w v * (val Q v / val (coneAdd P Q) v) = w v := fun v ↦ by
    have hadd : val P v + val Q v = val (coneAdd P Q) v :=
      Sum.rec (fun _ ↦ by simp [val, coneAdd, realQuadEval, Matrix.add_mulVec, dotProduct_add])
        (fun _ ↦ by simp [val, coneAdd, complexHermEval, Matrix.add_mulVec, dotProduct_add]) v
    rw [← mul_add, ← add_div, hadd, div_self (ne_of_gt (hval_pos _ hPQ v)), mul_one]
  have hsum_one : (∑ v, w v * (val P v / val (coneAdd P Q) v)) / (signatureDegree r₁ r₂ : ℝ) +
      (∑ v, w v * (val Q v / val (coneAdd P Q) v)) / (signatureDegree r₁ r₂ : ℝ) = 1 := by
    rw [← add_div, ← Finset.sum_add_distrib]
    simp_rw [hunit]
    rw [hw_sum, div_self (ne_of_gt hd_pos)]
  have hdiv_le : (degOneEval P x + degOneEval Q x) / degOneEval (coneAdd P Q) x ≤ 1 := by
    rw [add_div]
    linarith [hratio P hP, hratio Q hQ]
  rwa [div_le_one hCpos] at hdiv_le

/-! ### §3. Quadratic Norm Bounds, Local Finiteness, Minimal Vectors, and `K₁` Retraction -/

/-- Set of minimal lattice vectors `M(P) = {0 ≠ x ∈ ℤ^N : degOneEval(P, x) = μ(P)}`. -/
def minVectorSet {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) : Set (Fin N → ℤ) :=
  {x : Fin N → ℤ | x ≠ 0 ∧ degOneEval P x = coneMin P}
/-- Sublevel lattice shell `{0 ≠ x ∈ ℤ^N : degOneEval(P, x) ≤ bound}` at threshold `bound`. -/
def sublevelLatticeShell {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) (bound : ℝ) :
    Set (Fin N → ℤ) :=
  {x : Fin N → ℤ | x ≠ 0 ∧ degOneEval P x ≤ bound}
/-- Unit-minimum hypersurface predicate `K₁ = {P ∈ C_N(F) : μ(P) = 1}`. -/
def IsUnitMinPoint {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) : Prop :=
  IsPositConePoint P ∧ coneMin P = 1
/-- Superunit convex region predicate `K_{≥ 1} = {P ∈ C_N(F) : 1 ≤ μ(P)}`. -/
def IsSuperUnitPoint {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) : Prop :=
  IsPositConePoint P ∧ 1 ≤ coneMin P
/-- Ash radial retraction `π_{K₁}(P) = μ(P)⁻¹ · P` projecting `C_N(F)` onto `K₁`. -/
noncomputable def radialRetract {N r₁ r₂ : ℕ} (P : PositConePoint N r₁ r₂) :
    PositConePoint N r₁ r₂ := coneScale (coneMin P)⁻¹ P
/-- Supporting half-space predicate `{P : 1 ≤ degOneEval(P, x)}` associated with `0 ≠ x ∈ ℤ^N`. -/
def IsSupportingHalfspacePoint {N r₁ r₂ : ℕ} (x : Fin N → ℤ)
    (P : PositConePoint N r₁ r₂) : Prop := x ≠ 0 ∧ 1 ≤ degOneEval P x
/-- Boundary facet membership predicate `{P ∈ K_{≥ 1} : degOneEval(P, x) = 1}` for `0 ≠ x ∈ ℤ^N`. -/
def IsBoundaryFacetPoint {N r₁ r₂ : ℕ} (x : Fin N → ℤ)
    (P : PositConePoint N r₁ r₂) : Prop := IsSuperUnitPoint P ∧ x ≠ 0 ∧ degOneEval P x = 1
/-- Uniform positive lower bound `c * ‖x‖² ≤ realQuadEval A x` on `ℝ^N` (`2 ≤ N`). -/
theorem realQuadEval_norm_sq_bound {N : ℕ} (hN : 2 ≤ N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ x : Fin N → ℝ, c * ‖x‖ ^ 2 ≤ realQuadEval A x := by
  let e0 : Fin N → ℝ := Pi.single ⟨0, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0, Pi.norm_single]
  have hcont : Continuous (realQuadEval A) := by
    unfold realQuadEval
    simp only [dotProduct, Matrix.mulVec]
    continuity
  obtain ⟨u, huS, hmin⟩ := (isCompact_sphere (0 : Fin N → ℝ) 1).exists_isMinOn
    ⟨e0, by simpa using he0_norm⟩ hcont.continuousOn
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hu_norm : ‖u‖ = 1 := by simpa using huS
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  refine ⟨realQuadEval A u, realQuadEval_pos hA hu_ne, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp [realQuadEval]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxn2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxn
    have hle : realQuadEval A u ≤ (‖x‖ ^ 2)⁻¹ * realQuadEval A x := by
      have hv : realQuadEval A u ≤ realQuadEval A ((‖x‖⁻¹) • x) :=
        hmin (by simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hxn)])
      rwa [show realQuadEval A ((‖x‖⁻¹) • x) = (‖x‖ ^ 2)⁻¹ * realQuadEval A x by
        unfold realQuadEval
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring] at hv
    calc
      realQuadEval A u * ‖x‖ ^ 2 ≤ ((‖x‖ ^ 2)⁻¹ * realQuadEval A x) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hxn2)
      _ = realQuadEval A x := by field_simp [ne_of_gt hxn2]
private theorem complexHermEval_real_vec {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℝ) :
    complexHermEval B (fun k ↦ (v k : ℂ)) = realQuadEval (Matrix.of fun r s ↦ (B r s).re) v := by
  simp [complexHermEval, realQuadEval, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.mul_re]
private theorem posDef_re_matrix {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.PosDef) :
    (Matrix.of fun r s ↦ (B r s).re).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.ext fun r s ↦
      by simpa using congrArg Complex.re (Matrix.IsHermitian.apply hB.isHermitian r s),
    fun v hv ↦ ?_⟩
  have hp := complexHermEval_pos hB
    (fun h0 ↦ hv (funext fun k ↦ Complex.ofReal_eq_zero.mp (congrFun h0 k)))
  rw [complexHermEval_real_vec B v, realQuadEval] at hp
  simpa using hp
/-- Uniform quadratic coercivity `c * ‖intVecReal x‖² ≤ degOneEval P x` across all `x ∈ ℤ^N`. -/
theorem degOneEval_norm_sq_lower_bound {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin N → ℤ, c * ‖intVecReal x‖ ^ 2 ≤ degOneEval P x := by
  classical
  choose cR hcR_pos hcR_le using fun i ↦ realQuadEval_norm_sq_bound hP.1 (hP.2.2.1 i)
  choose cC hcC_pos hcC_le using
    fun j ↦ realQuadEval_norm_sq_bound hP.1 (posDef_re_matrix (hP.2.2.2 j))
  let Cprod : ℝ := (∏ i : Fin r₁, cR i) * (∏ j : Fin r₂, (cC j) ^ 2)
  have hCprod_pos : 0 < Cprod := mul_pos (Finset.prod_pos fun i _ ↦ hcR_pos i)
    (Finset.prod_pos fun j _ ↦ sq_pos_of_pos (hcC_pos j))
  refine ⟨Cprod ^ (1 / (signatureDegree r₁ r₂ : ℝ)), Real.rpow_pos_of_pos hCprod_pos _, fun x ↦ ?_⟩
  let nx2 : ℝ := ‖intVecReal x‖ ^ 2
  have hnx2 : 0 ≤ nx2 := sq_nonneg _
  have h1 : (∏ i : Fin r₁, cR i) * nx2 ^ r₁ ≤
      ∏ i : Fin r₁, realQuadEval (P.realFactor i) (intVecReal x) := by
    rw [show (∏ i : Fin r₁, cR i) * nx2 ^ r₁ = ∏ i : Fin r₁, (cR i * nx2) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (le_of_lt (hcR_pos i)) hnx2)
      (fun i _ ↦ hcR_le i (intVecReal x))
  have h2 : (∏ j : Fin r₂, (cC j) ^ 2) * nx2 ^ (2 * r₂) ≤
      ∏ j : Fin r₂, (complexHermEval (P.complexFactor j) (fun k ↦ (x k : ℂ))) ^ 2 := by
    have hterm : ∀ j : Fin r₂, (cC j * nx2) ^ 2 = (cC j) ^ 2 * nx2 ^ 2 := fun _ ↦ by ring
    rw [show (∏ j : Fin r₂, (cC j) ^ 2) * nx2 ^ (2 * r₂) = ∏ j : Fin r₂, (cC j * nx2) ^ 2 by
      rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_mul nx2 2 r₂]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_
    have hj := hcC_le j (intVecReal x)
    rw [← complexHermEval_real_vec (P.complexFactor j) (intVecReal x)] at hj
    exact pow_le_pow_left₀ (mul_nonneg (le_of_lt (hcC_pos j)) hnx2) hj 2
  have hmul := mul_le_mul h1 h2
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (pow_nonneg hnx2 _))
    (Finset.prod_nonneg fun i _ ↦
      le_trans (mul_nonneg (le_of_lt (hcR_pos i)) hnx2) (hcR_le i (intVecReal x)))
  rw [show ((∏ i : Fin r₁, cR i) * nx2 ^ r₁) * ((∏ j : Fin r₂, (cC j) ^ 2) * nx2 ^ (2 * r₂)) =
      Cprod * nx2 ^ (signatureDegree r₁ r₂) by
    dsimp [Cprod, signatureDegree]
    rw [pow_add]
    ring] at hmul
  have hd_pos : 0 < (signatureDegree r₁ r₂ : ℝ) := Nat.cast_pos.mpr hP.2.1
  have hrpow := Real.rpow_le_rpow (mul_nonneg (le_of_lt hCprod_pos) (pow_nonneg hnx2 _)) hmul
    (show (0 : ℝ) ≤ 1 / (signatureDegree r₁ r₂ : ℝ) by positivity)
  rwa [Real.mul_rpow (le_of_lt hCprod_pos) (pow_nonneg hnx2 _),
    ← Real.rpow_natCast nx2 (signatureDegree r₁ r₂), ← Real.rpow_mul hnx2,
    mul_one_div_cancel (ne_of_gt hd_pos), Real.rpow_one] at hrpow
/-- Local finiteness of sublevel lattice shells `sublevelLatticeShell P bound` for `P ∈ C_N(F)`. -/
theorem sublevelLatticeShell_finite {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) (bound : ℝ) :
    (sublevelLatticeShell P bound).Finite := by
  obtain ⟨c, hc_pos, hcoerc⟩ := degOneEval_norm_sq_lower_bound hP
  by_cases hb : bound < 0
  · exact Set.Finite.subset Set.finite_empty fun x hx ↦ by linarith [degOneEval_pos hP hx.1, hx.2]
  · push Not at hb
    let R : ℕ := Nat.ceil (Real.sqrt (bound / c))
    refine (Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)).finite_toSet.subset
      fun x hx ↦ ?_
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro k
    have hle3 : ‖intVecReal x‖ ≤ Real.sqrt (bound / c) := by
      rw [← Real.sqrt_sq (norm_nonneg (intVecReal x))]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hc_pos).mpr (by linarith [hcoerc x, hx.2]))
    have hk_abs : |(x k : ℝ)| ≤ (R : ℝ) := le_trans
      (by simpa [intVecReal, Real.norm_eq_abs] using norm_le_pi_norm (intVecReal x) k)
      (le_trans hle3 (Nat.le_ceil _))
    exact abs_le.mp (by exact_mod_cast hk_abs)
/-- Strict positivity `0 < coneMin P` of the arithmetic minimum on `C_N(F)`. -/
theorem coneMin_pos {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P) :
    0 < coneMin P := by
  have hN : 2 ≤ N := hP.1
  obtain ⟨c, hc_pos, hcoerc⟩ := degOneEval_norm_sq_lower_bound hP
  refine lt_of_lt_of_le hc_pos (le_csInf ⟨degOneEval P (Pi.single ⟨0, by omega⟩ 1),
    ⟨Pi.single ⟨0, by omega⟩ 1, mem_nonzeroLatticeSet_single hN, rfl⟩⟩ ?_)
  rintro y ⟨x, hx, rfl⟩
  have h1sq : 1 ≤ ‖intVecReal x‖ ^ 2 := by nlinarith [intVecReal_norm_ge_one hx]
  linarith [mul_le_mul_of_nonneg_left h1sq (le_of_lt hc_pos), hcoerc x]
private theorem coneMin_le_degOneEval {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) {x : Fin N → ℤ} (hx : x ≠ 0) :
    coneMin P ≤ degOneEval P x := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro y ⟨z, hz, rfl⟩
  exact le_of_lt (degOneEval_pos hP hz)
/-- Attainment and finiteness: `minVectorSet P` is nonempty and finite for every `P ∈ C_N(F)`. -/
theorem minVectorSet_nonempty_and_finite {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) :
    (minVectorSet P).Nonempty ∧ (minVectorSet P).Finite := by
  refine ⟨?_, (sublevelLatticeShell_finite hP (coneMin P)).subset fun _ hx ↦ ⟨hx.1, le_of_eq hx.2⟩⟩
  classical
  have hN : 2 ≤ N := hP.1
  let e0 : Fin N → ℤ := Pi.single ⟨0, by omega⟩ 1
  have he0 : e0 ≠ 0 := mem_nonzeroLatticeSet_single hN
  have hfin := sublevelLatticeShell_finite hP (degOneEval P e0)
  have he0F : e0 ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr ⟨he0, le_rfl⟩
  obtain ⟨x0, hx0F, hmin⟩ := Finset.exists_min_image hfin.toFinset (degOneEval P) ⟨e0, he0F⟩
  have hx0S := (Set.Finite.mem_toFinset hfin).mp hx0F
  refine ⟨x0, hx0S.1, le_antisymm (le_csInf ⟨degOneEval P e0, ⟨e0, he0, rfl⟩⟩ ?_)
    (coneMin_le_degOneEval hP hx0S.1)⟩
  rintro y ⟨x, hx, rfl⟩
  by_cases hxle : degOneEval P x ≤ degOneEval P e0
  · exact hmin x ((Set.Finite.mem_toFinset hfin).mpr ⟨hx, hxle⟩)
  · exact le_trans (hmin e0 he0F) (le_of_not_ge hxle)
/-- Degree-`1` positive homogeneity `coneMin (coneScale t P) = t * coneMin P` for `0 < t`. -/
theorem coneMin_coneScale {N r₁ r₂ : ℕ} (t : ℝ) (ht : 0 < t)
    {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P) :
    coneMin (coneScale t P) = t * coneMin P := by
  have htP : IsPositConePoint (coneScale t P) := isPositConePoint_coneScale t ht hP
  obtain ⟨x0, hx0_ne, hx0_eq⟩ := (minVectorSet_nonempty_and_finite hP).1
  obtain ⟨y0, hy0_ne, hy0_eq⟩ := (minVectorSet_nonempty_and_finite htP).1
  refine le_antisymm ?_ ?_
  · linarith [coneMin_le_degOneEval htP hx0_ne, degOneEval_coneScale t ht hP.2.1 hP hx0_ne,
      congrArg (t * ·) hx0_eq]
  · linarith [mul_le_mul_of_nonneg_left (coneMin_le_degOneEval hP hy0_ne) (le_of_lt ht),
      degOneEval_coneScale t ht hP.2.1 hP hy0_ne, hy0_eq]
/-- Contragredient equivariance `M(γ · P) = (γ⁻¹)ᵀ M(P)` under any unimodular `γ ∈ GL_N(ℤ)`. -/
theorem minVectorSet_intCongruenceAct {N r₁ r₂ : ℕ} {γ : Matrix (Fin N) (Fin N) ℤ}
    (hγ : IsUnit γ.det) (P : PositConePoint N r₁ r₂) :
    minVectorSet (intCongruenceAct γ P) =
      (fun y : Fin N → ℤ ↦ (γ⁻¹)ᵀ *ᵥ y) '' minVectorSet P := by
  have hmul_inv : γ * γ⁻¹ = 1 := Matrix.mul_nonsing_inv γ hγ
  have hinv_mul : γ⁻¹ * γ = 1 := Matrix.nonsing_inv_mul γ hγ
  ext x
  simp only [minVectorSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hx, heq⟩
    have hleft : (γ⁻¹)ᵀ *ᵥ (γᵀ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hmul_inv, Matrix.transpose_one,
        Matrix.one_mulVec]
    refine ⟨γᵀ *ᵥ x, ⟨fun h0 ↦ hx ?_, ?_⟩, hleft⟩
    · rw [← hleft, h0, Matrix.mulVec_zero]
    · rw [← degOneEval_intCongruenceAct, heq, coneMin_intCongruenceAct hγ]
  · rintro ⟨y, ⟨hy, heq⟩, rfl⟩
    have hprod : γᵀ *ᵥ ((γ⁻¹)ᵀ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hinv_mul, Matrix.transpose_one,
        Matrix.one_mulVec]
    refine ⟨fun h0 ↦ hy ?_, ?_⟩
    · rw [← hprod, h0, Matrix.mulVec_zero]
    · rw [degOneEval_intCongruenceAct, hprod, coneMin_intCongruenceAct hγ, heq]
/-- Chordal superadditivity `coneMin P + coneMin Q ≤ coneMin (coneAdd P Q)` on `C_N(F)`. -/
theorem coneMin_superadditive {N r₁ r₂ : ℕ} {P Q : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) (hQ : IsPositConePoint Q) :
    coneMin P + coneMin Q ≤ coneMin (coneAdd P Q) := by
  have hPQ := isPositConePoint_coneAdd hP hQ
  obtain ⟨x0, hx0_ne, hx0_eq⟩ := (minVectorSet_nonempty_and_finite hPQ).1
  linarith [coneMin_le_degOneEval hP hx0_ne, coneMin_le_degOneEval hQ hx0_ne,
    degOneEval_superadditive hP hQ hx0_ne, hx0_eq]
/-- Radial retraction maps every point of `C_N(F)` into the unit-minimum hypersurface `K₁`. -/
theorem isUnitMinPoint_radialRetract {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) : IsUnitMinPoint (radialRetract P) := by
  have hμ : 0 < coneMin P := coneMin_pos hP
  refine ⟨isPositConePoint_coneScale (coneMin P)⁻¹ (inv_pos.mpr hμ) hP, ?_⟩
  unfold radialRetract
  rw [coneMin_coneScale (coneMin P)⁻¹ (inv_pos.mpr hμ) hP, inv_mul_cancel₀ (ne_of_gt hμ)]
/-- Homothety invariance `π_{K₁}(t · P) = π_{K₁}(P)` of radial retraction for `0 < t`. -/
theorem radialRetract_coneScale {N r₁ r₂ : ℕ} (t : ℝ) (ht : 0 < t)
    {P : PositConePoint N r₁ r₂} (hP : IsPositConePoint P) :
    radialRetract (coneScale t P) = radialRetract P := by
  have hμ : 0 < coneMin P := coneMin_pos hP
  unfold radialRetract
  rw [coneMin_coneScale t ht hP, mul_inv, ← coneScale_mul,
    show (t⁻¹ * (coneMin P)⁻¹) * t = (coneMin P)⁻¹ by field_simp [ne_of_gt ht, ne_of_gt hμ]]
/-- Radial retraction restricts to the identity on the unit-minimum hypersurface `K₁`. -/
theorem radialRetract_eq_self_of_unitMin {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsUnitMinPoint P) : radialRetract P = P := by
  unfold radialRetract
  rw [hP.2, inv_one, coneScale_one]
/-- `GL_N(ℤ)`-equivariance of radial retraction onto `K₁`. -/
theorem radialRetract_intCongruenceAct {N r₁ r₂ : ℕ} {γ : Matrix (Fin N) (Fin N) ℤ}
    (hγ : IsUnit γ.det) (P : PositConePoint N r₁ r₂) :
    radialRetract (intCongruenceAct γ P) = intCongruenceAct γ (radialRetract P) := by
  unfold radialRetract
  rw [coneMin_intCongruenceAct hγ]
  exact positConePoint_ext
    (funext fun i ↦ by simp [coneScale, intCongruenceAct])
    (funext fun j ↦ by simp [coneScale, intCongruenceAct])
/-- Strict `GL_N(ℤ)`-invariance of the unit-minimum hypersurface `K₁`. -/
theorem isUnitMinPoint_intCongruenceAct {N r₁ r₂ : ℕ} {γ : Matrix (Fin N) (Fin N) ℤ}
    (hγ : IsUnit γ.det) {P : PositConePoint N r₁ r₂} (hP : IsUnitMinPoint P) :
    IsUnitMinPoint (intCongruenceAct γ P) := by
  refine ⟨isPositConePoint_intCongruenceAct hγ hP.1, ?_⟩
  rw [coneMin_intCongruenceAct hγ, hP.2]
/-- Strict `GL_N(ℤ)`-invariance of the superunit region `K_{≥ 1}`. -/
theorem isSuperUnitPoint_intCongruenceAct {N r₁ r₂ : ℕ} {γ : Matrix (Fin N) (Fin N) ℤ}
    (hγ : IsUnit γ.det) {P : PositConePoint N r₁ r₂} (hP : IsSuperUnitPoint P) :
    IsSuperUnitPoint (intCongruenceAct γ P) := by
  refine ⟨isPositConePoint_intCongruenceAct hγ hP.1, ?_⟩
  rw [coneMin_intCongruenceAct hγ]
  exact hP.2
/-- Convexity of the superunit region `K_{≥ 1}` under convex combinations. -/
theorem isSuperUnitPoint_convex_comb {N r₁ r₂ : ℕ} (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {P Q : PositConePoint N r₁ r₂}
    (hP : IsSuperUnitPoint P) (hQ : IsSuperUnitPoint Q) :
    IsSuperUnitPoint (coneAdd (coneScale a P) (coneScale b Q)) := by
  refine ⟨isPositConePoint_convex_comb a b ha hb hP.1 hQ.1, ?_⟩
  have hsup := coneMin_superadditive (isPositConePoint_coneScale a ha hP.1)
    (isPositConePoint_coneScale b hb hQ.1)
  rw [coneMin_coneScale a ha hP.1, coneMin_coneScale b hb hQ.1] at hsup
  nlinarith [hP.2, hQ.2, hab]
/-- Every point of `K_{≥ 1}` satisfies `IsSupportingHalfspacePoint x P` for all `0 ≠ x ∈ ℤ^N`. -/
theorem isSuperUnitPoint_supporting_halfspaces {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsSuperUnitPoint P) {x : Fin N → ℤ} (hx : x ≠ 0) :
    IsSupportingHalfspacePoint x P :=
  ⟨hx, le_trans hP.2 (coneMin_le_degOneEval hP.1 hx)⟩
/-- Polyhedral supporting-inequality characterization of `K_{≥ 1}` inside `C_N(F)`. -/
theorem superUnit_iff_forall_supporting_halfspace {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsPositConePoint P) :
    IsSuperUnitPoint P ↔ ∀ x : Fin N → ℤ, x ≠ 0 → IsSupportingHalfspacePoint x P := by
  refine ⟨fun hS x hx ↦ isSuperUnitPoint_supporting_halfspaces hS hx, fun hall ↦ ?_⟩
  obtain ⟨x0, hx0_ne, hx0_eq⟩ := (minVectorSet_nonempty_and_finite hP).1
  refine ⟨hP, ?_⟩
  rw [← hx0_eq]
  exact (hall x0 hx0_ne).2
/-- Every point on the boundary hypersurface `K₁` lies on at least one supporting facet. -/
theorem unitMin_attains_boundaryFacet {N r₁ r₂ : ℕ} {P : PositConePoint N r₁ r₂}
    (hP : IsUnitMinPoint P) : ∃ x : Fin N → ℤ, IsBoundaryFacetPoint x P := by
  obtain ⟨x0, hx0_ne, hx0_eq⟩ := (minVectorSet_nonempty_and_finite hP.1).1
  refine ⟨x0, ⟨hP.1, le_of_eq hP.2.symm⟩, hx0_ne, ?_⟩
  rw [hx0_eq, hP.2]

/-! ### §4. Closed Non-Scalar Ground Realizations (`A₂`, `A₃`, Hermitian, and Multi-Place) -/

/-- Single-matrix lattice minimum `inf_{0 ≠ x ∈ ℤ^N} xᵀ A x` on `Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def matrixLatticeMin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  sInf ((fun x : Fin N → ℤ ↦ realQuadEval A (intVecReal x)) '' nonzeroLatticeSet N)
/-- Minimal-vector set `{0 ≠ x ∈ ℤ^N : xᵀ A x = matrixLatticeMin A}` of a real `N × N` matrix. -/
def matrixMinVectors {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Set (Fin N → ℤ) :=
  {x : Fin N → ℤ | x ≠ 0 ∧ realQuadEval A (intVecReal x) = matrixLatticeMin A}
/-- Integral congruence `γ A γᵀ` on a single real `N × N` matrix. -/
def matIntCongruence {N : ℕ} (γ : Matrix (Fin N) (Fin N) ℤ)
    (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (γ.map Int.cast) * A * (γ.map Int.cast)ᵀ
/-- Non-diagonal hexagonal `A₂` Gram matrix `[[2, 1], [1, 2]]` over `ℝ`. -/
def hexRootMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
/-- Tridiagonal `A₃` root-lattice Cartan matrix `[[2, -1, 0], [-1, 2, -1], [0, -1, 2]]` over `ℝ`. -/
def tridiagRootMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else if (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) then -1 else 0
/-- Off-diagonal positive-definite Hermitian matrix `[[2, 1 + i], [1 - i, 2]]` over `ℂ`. -/
noncomputable def hermitianOffDiagMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 2 else if i.1 = 0 then 1 + Complex.I else 1 - Complex.I
/-- Unimodular upper-triangular shear matrix `[[1, 1], [0, 1]] ∈ SL₂(ℤ)`. -/
def upperShearInt2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.1 = 0 then 1 else 0
/-- Explicit `6`-element `Finset` of `A₂` minimal vectors `±(1, 0), ±(0, 1), ±(1, -1)`. -/
def hexMinimalFinset : Finset (Fin 2 → ℤ) :=
  {fun k ↦ if k.1 = 0 then 1 else 0, fun k ↦ if k.1 = 0 then -1 else 0,
   fun k ↦ if k.1 = 0 then 0 else 1, fun k ↦ if k.1 = 0 then 0 else -1,
   fun k ↦ if k.1 = 0 then 1 else -1, fun k ↦ if k.1 = 0 then -1 else 1}
/-- Ground producer 1 for `PositConePoint`: non-constant rank-`2` signature-`(2, 2)` root point. -/
noncomputable def rootSigConePoint2 : PositConePoint 2 2 2 :=
  ⟨fun i ↦ if i.1 = 0 then hexRootMatrix else Matrix.of fun r s ↦ if r = s then 2 else -1,
   fun j ↦ if j.1 = 0 then hermitianOffDiagMatrix
     else Matrix.of fun r s ↦
       if r = s then 2 else if r.1 = 0 then -1 - Complex.I else -1 + Complex.I⟩
/-- Ground producer 2 for `PositConePoint`: non-constant rank-`2` anisotropic cone point. -/
noncomputable def anisoSigConePoint2 : PositConePoint 2 2 2 :=
  ⟨fun i ↦ if i.1 = 0 then Matrix.of fun r s ↦ if r = s then 4 else 1
     else Matrix.of fun r s ↦ if r = s then 4 else -1,
   fun j ↦ if j.1 = 0 then Matrix.of fun r s ↦
       if r = s then 4 else if r.1 = 0 then 1 + Complex.I else 1 - Complex.I
     else Matrix.of fun r s ↦
       if r = s then 4 else if r.1 = 0 then -1 + Complex.I else -1 - Complex.I⟩
/-- Ground producer 3 for `PositConePoint`: non-constant rank-`3` tridiagonal cone point. -/
noncomputable def tridiagSigConePoint3 : PositConePoint 3 2 2 :=
  ⟨fun i ↦ if i.1 = 0 then tridiagRootMatrix
     else Matrix.of fun r s ↦
       if r = s then 2 else if (r.1 + 1 = s.1) ∨ (s.1 + 1 = r.1) then 1 else 0,
   fun j ↦ if j.1 = 0 then Matrix.of fun r s ↦
       if r = s then 2 else if r.1 = 0 ∧ s.1 = 1 then Complex.I
       else if r.1 = 1 ∧ s.1 = 0 then -Complex.I else 0
     else Matrix.of fun r s ↦
       if r = s then 2 else if r.1 = 0 ∧ s.1 = 2 then Complex.I
       else if r.1 = 2 ∧ s.1 = 0 then -Complex.I else 0⟩
/-- Ground producer 1 for `CongruenceOperator`: non-constant rank-`2` unimodular shear operator. -/
noncomputable def shearCongruenceOp2 : CongruenceOperator 2 2 2 :=
  ⟨fun i ↦ if i.1 = 0 then Matrix.of fun r s ↦ if r = s then 1 else if r.1 = 0 then 1 else 0
     else Matrix.of fun r s ↦ if r = s then 1 else if r.1 = 1 then 1 else 0,
   fun j ↦ if j.1 = 0 then Matrix.of fun r s ↦ if r = s then 1 else if r.1 = 0 then Complex.I else 0
     else Matrix.of fun r s ↦ if r = s then 1 else if r.1 = 1 then Complex.I else 0⟩
/-- Ground producer 2 for `CongruenceOperator`: non-constant rank-`2` double-shear operator. -/
noncomputable def doubleShearCongruenceOp2 : CongruenceOperator 2 2 2 :=
  ⟨fun i ↦ if i.1 = 0 then Matrix.of fun r s ↦ if r = s then 1 else if r.1 = 0 then 2 else 0
     else Matrix.of fun r s ↦ if r = s then 1 else if r.1 = 0 then -1 else 0,
   fun j ↦ if j.1 = 0 then Matrix.of fun r s ↦
       if r = s then 1 else if r.1 = 0 then 2 * Complex.I else 0
     else Matrix.of fun r s ↦ if r = s then 1 else if r.1 = 0 then -Complex.I else 0⟩
/-- Ground producer 3 for `CongruenceOperator`: non-constant rank-`3` unipotent operator. -/
noncomputable def unipotentCongruenceOp3 : CongruenceOperator 3 2 2 :=
  ⟨fun i ↦ if i.1 = 0 then Matrix.of fun r s ↦ if r = s then 1 else if r.1 < s.1 then 1 else 0
     else Matrix.of fun r s ↦ if r = s then 1 else if s.1 < r.1 then 1 else 0,
   fun j ↦ if j.1 = 0 then Matrix.of fun r s ↦
       if r = s then 1 else if r.1 = 0 ∧ s.1 = 1 then Complex.I else 0
     else Matrix.of fun r s ↦
       if r = s then 1 else if r.1 = 0 ∧ s.1 = 2 then Complex.I else 0⟩
private theorem vec2_ne_zero_iff {α : Type*} [Zero α] (x : Fin 2 → α) :
    x ≠ 0 ↔ x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  rw [ne_eq, funext_iff, Fin.forall_fin_two, not_and_or]
  rfl
private theorem vec3_ne_zero_iff {α : Type*} [Zero α] (x : Fin 3 → α) :
    x ≠ 0 ↔ x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
  rw [ne_eq, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two, not_and_or, not_and_or]
  rfl
private theorem fin2_mat_ext {α : Type*} (A B : Matrix (Fin 2) (Fin 2) α)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩)
private theorem fin3_mat_ext {α : Type*} (A B : Matrix (Fin 3) (Fin 3) α)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B :=
  Matrix.ext (Fin.forall_fin_succ.mpr
    ⟨Fin.forall_fin_succ.mpr ⟨h00, Fin.forall_fin_two.mpr ⟨h01, h02⟩⟩,
     Fin.forall_fin_two.mpr
       ⟨Fin.forall_fin_succ.mpr ⟨h10, Fin.forall_fin_two.mpr ⟨h11, h12⟩⟩,
        Fin.forall_fin_succ.mpr ⟨h20, Fin.forall_fin_two.mpr ⟨h21, h22⟩⟩⟩⟩)
private theorem posDef_symm_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hs : A 1 0 = A 0 1)
    (hd0 : 0 < A 0 0) (hdet : (A 0 1) ^ 2 < A 0 0 * A 1 1) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fin2_mat_ext _ _ rfl (by simpa using hs) (by simpa using hs.symm) rfl, fun x hx ↦ ?_⟩
  have hexp : A 0 0 * (star x ⬝ᵥ (A *ᵥ x)) =
      (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + (A 0 0 * A 1 1 - (A 0 1) ^ 2) * (x 1) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hs]
    ring
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := ((vec2_ne_zero_iff x).mp hx).resolve_right (not_not.mpr h1)
    rw [show star x ⬝ᵥ (A *ᵥ x) = A 0 0 * (x 0) ^ 2 by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1]
      ring]
    exact mul_pos hd0 (sq_pos_of_ne_zero h0)
  · have hp := mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero h1)
    nlinarith [sq_nonneg (A 0 0 * x 0 + A 0 1 * x 1)]
private theorem posDef_herm_fin2 {M : Matrix (Fin 2) (Fin 2) ℂ} (h10 : M 1 0 = star (M 0 1))
    (hi0 : (M 0 0).im = 0) (hi1 : (M 1 1).im = 0) (hd0 : 0 < (M 0 0).re)
    (hdet : (M 0 1).re ^ 2 + (M 0 1).im ^ 2 < (M 0 0).re * (M 1 1).re) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fin2_mat_ext _ _ (Complex.ext (by simp) (by simp [hi0]))
      (by simpa using congrArg star h10) (by simp [h10])
      (Complex.ext (by simp) (by simp [hi1])), fun z hz ↦ ?_⟩
  rw [Complex.lt_def, Complex.zero_re, Complex.zero_im]
  have him : (star z ⬝ᵥ (M *ᵥ z)).im = 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, hi0, hi1]
    ring
  have hre : (M 0 0).re * (star z ⬝ᵥ (M *ᵥ z)).re =
      ((M 0 0).re * (z 0).re + (M 0 1).re * (z 1).re - (M 0 1).im * (z 1).im) ^ 2 +
        ((M 0 0).re * (z 0).im + (M 0 1).re * (z 1).im + (M 0 1).im * (z 1).re) ^ 2 +
        ((M 0 0).re * (M 1 1).re - ((M 0 1).re ^ 2 + (M 0 1).im ^ 2)) *
          ((z 1).re ^ 2 + (z 1).im ^ 2) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, hi0, hi1]
    ring
  refine ⟨?_, him.symm⟩
  by_cases h1 : z 1 = 0
  · have h0 : z 0 ≠ 0 := ((vec2_ne_zero_iff z).mp hz).resolve_right (not_not.mpr h1)
    have hnsq : 0 < (z 0).re ^ 2 + (z 0).im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr h0
    rw [show (star z ⬝ᵥ (M *ᵥ z)).re = (M 0 0).re * ((z 0).re ^ 2 + (z 0).im ^ 2) by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, hi0]
      ring]
    exact mul_pos hd0 hnsq
  · have hnsq1 : 0 < (z 1).re ^ 2 + (z 1).im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr h1
    have hp := mul_pos (sub_pos.mpr hdet) hnsq1
    nlinarith [sq_nonneg ((M 0 0).re * (z 0).re + (M 0 1).re * (z 1).re - (M 0 1).im * (z 1).im),
      sq_nonneg ((M 0 0).re * (z 0).im + (M 0 1).re * (z 1).im + (M 0 1).im * (z 1).re)]
private theorem posDef_tridiag3 (s : ℝ) (hs : s ^ 2 = 1) :
    (Matrix.of fun i j : Fin 3 ↦
      if i = j then 2 else if (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) then s else 0).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fin3_mat_ext _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ ((Matrix.of fun i j : Fin 3 ↦
        if i = j then 2 else if (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) then s else 0) *ᵥ x) =
      (x 0) ^ 2 + (s * x 0 + x 1) ^ 2 + (s * x 1 + x 2) ^ 2 + (x 2) ^ 2 +
        (1 - s ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring, hs, sub_self, zero_mul, add_zero]
  rcases (vec3_ne_zero_iff x).mp hx with h0 | h1 | h2
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (s * x 0 + x 1), sq_nonneg (s * x 1 + x 2),
      sq_nonneg (x 2)]
  · by_cases h0 : x 0 = 0
    · have hd : s * x 0 + x 1 ≠ 0 := by simpa [h0] using h1
      nlinarith [sq_pos_of_ne_zero hd, sq_nonneg (x 0), sq_nonneg (s * x 1 + x 2), sq_nonneg (x 2)]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (s * x 0 + x 1), sq_nonneg (s * x 1 + x 2),
        sq_nonneg (x 2)]
  · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0), sq_nonneg (s * x 0 + x 1),
      sq_nonneg (s * x 1 + x 2)]
/-- Positive-definiteness of the hexagonal `A₂` Gram matrix `hexRootMatrix`. -/
theorem posDef_hexRootMatrix : Matrix.PosDef hexRootMatrix :=
  posDef_symm_fin2 (by norm_num [hexRootMatrix]) (by norm_num [hexRootMatrix])
    (by norm_num [hexRootMatrix])
/-- Positive-definiteness and determinant `det(tridiagRootMatrix) = 4` of the `A₃` matrix. -/
theorem posDef_and_det_tridiagRootMatrix :
    Matrix.PosDef tridiagRootMatrix ∧ Matrix.det tridiagRootMatrix = 4 :=
  ⟨posDef_tridiag3 (-1) (by norm_num), by norm_num [Matrix.det_fin_three, tridiagRootMatrix]⟩
/-- Positive-definiteness of the non-real off-diagonal Hermitian matrix `hermitianOffDiagMatrix`. -/
theorem posDef_hermitianOffDiagMatrix : Matrix.PosDef hermitianOffDiagMatrix :=
  posDef_herm_fin2 (by simp [hermitianOffDiagMatrix, sub_eq_add_neg])
    (by norm_num [hermitianOffDiagMatrix]) (by norm_num [hermitianOffDiagMatrix])
    (by norm_num [hermitianOffDiagMatrix]) (by norm_num [hermitianOffDiagMatrix])
/-- Unimodular congruence invariance `matrixLatticeMin (γ A γᵀ) = matrixLatticeMin A`. -/
theorem matrixLatticeMin_matIntCongruence {N : ℕ} {γ : Matrix (Fin N) (Fin N) ℤ}
    (hγ : IsUnit γ.det) (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixLatticeMin (matIntCongruence γ A) = matrixLatticeMin A := by
  unfold matrixLatticeMin
  have hcov : ∀ x : Fin N → ℤ, realQuadEval (matIntCongruence γ A) (intVecReal x) =
      realQuadEval A (intVecReal (γᵀ *ᵥ x)) := fun x ↦ by
    have hR_vec : intVecReal (γᵀ *ᵥ x) = intVecReal x ᵥ* (γ.map Int.cast) :=
      funext fun k ↦ by simp [intVecReal, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    have hR_tr : (γ.map Int.cast)ᵀ *ᵥ intVecReal x = intVecReal x ᵥ* (γ.map Int.cast) :=
      funext fun k ↦ by simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    unfold realQuadEval matIntCongruence
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hR_vec, hR_tr]
  rw [show ((fun x : Fin N → ℤ ↦ realQuadEval (matIntCongruence γ A) (intVecReal x)) ''
      nonzeroLatticeSet N) = (fun y : Fin N → ℤ ↦ realQuadEval A (intVecReal y)) ''
        ((fun x : Fin N → ℤ ↦ γᵀ *ᵥ x) '' nonzeroLatticeSet N) by
    rw [← Set.image_comp]
    exact Set.image_congr fun x _ ↦ hcov x, unimodular_bij_nonzeroLatticeSet hγ]
private theorem sq_ge_one_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 ≤ z ^ 2 := by
  nlinarith [Int.one_le_abs hz, sq_abs z]
private theorem hex_quad_int_ge_two {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
  rcases (vec2_ne_zero_iff x).mp hx with h0 | h1
  · nlinarith [sq_ge_one_of_ne_zero h0, sq_nonneg (x 0 + 2 * x 1)]
  · nlinarith [sq_ge_one_of_ne_zero h1, sq_nonneg (2 * x 0 + x 1)]
private theorem neg_hex_quad_int_ge_two {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
  let y : Fin 2 → ℤ := fun k ↦ if k.1 = 0 then x 0 else -x 1
  have hy : y ≠ 0 := ((vec2_ne_zero_iff x).mp hx).elim
    (fun h0 ↦ (vec2_ne_zero_iff y).mpr (Or.inl h0))
    (fun h1 ↦ (vec2_ne_zero_iff y).mpr (Or.inr (neg_ne_zero.mpr h1)))
  have h := hex_quad_int_ge_two hy
  rwa [show (y 0) ^ 2 + (y 1) ^ 2 + (y 0 + y 1) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 by
    change (x 0) ^ 2 + (-x 1) ^ 2 + (x 0 + -x 1) ^ 2 = _
    ring] at h
private theorem matrixLatticeMin_eq_of_attained {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (m : ℝ) (x0 : Fin N → ℤ) (hx0 : x0 ≠ 0) (heval0 : realQuadEval A (intVecReal x0) = m)
    (hlb : ∀ x : Fin N → ℤ, x ≠ 0 → m ≤ realQuadEval A (intVecReal x)) :
    matrixLatticeMin A = m := by
  unfold matrixLatticeMin
  have hmem : ∀ y ∈ (fun x : Fin N → ℤ ↦ realQuadEval A (intVecReal x)) ''
      nonzeroLatticeSet N, m ≤ y := by
    rintro y ⟨x, hx, rfl⟩
    exact hlb x hx
  refine le_antisymm ?_ (le_csInf ⟨m, ⟨x0, hx0, heval0⟩⟩ hmem)
  rw [← heval0]
  exact csInf_le ⟨m, hmem⟩ ⟨x0, hx0, rfl⟩
private theorem hexRoot_eval_ge_two {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    2 ≤ realQuadEval hexRootMatrix (intVecReal x) := by
  rw [show realQuadEval hexRootMatrix (intVecReal x) =
      (((x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 : ℤ) : ℝ) by
    simp [realQuadEval, hexRootMatrix, intVecReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring]
  exact_mod_cast hex_quad_int_ge_two hx
private theorem negHexRoot_eval_ge_two {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    2 ≤ realQuadEval (Matrix.of fun r s : Fin 2 ↦ if r = s then 2 else -1) (intVecReal x) := by
  rw [show realQuadEval (Matrix.of fun r s : Fin 2 ↦ if r = s then 2 else -1) (intVecReal x) =
      (((x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 : ℤ) : ℝ) by
    simp [realQuadEval, intVecReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring]
  exact_mod_cast neg_hex_quad_int_ge_two hx
/-- Exact lattice minimum `matrixLatticeMin hexRootMatrix = 2` for the `A₂` hexagonal matrix. -/
theorem matrixLatticeMin_hexRoot : matrixLatticeMin hexRootMatrix = 2 :=
  matrixLatticeMin_eq_of_attained hexRootMatrix 2 (Pi.single 0 1)
    (mem_nonzeroLatticeSet_single (by decide))
    (by simp [realQuadEval, hexRootMatrix, intVecReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    fun _ hx ↦ hexRoot_eval_ge_two hx
/-- Exact lattice minimum `matrixLatticeMin tridiagRootMatrix = 2` for the `A₃` root matrix. -/
theorem matrixLatticeMin_tridiagRoot : matrixLatticeMin tridiagRootMatrix = 2 := by
  refine matrixLatticeMin_eq_of_attained tridiagRootMatrix 2 (Pi.single 0 1)
    (mem_nonzeroLatticeSet_single (by decide)) ?_ fun x hx ↦ ?_
  · simp [realQuadEval, tridiagRootMatrix, intVecReal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · rw [show realQuadEval tridiagRootMatrix (intVecReal x) =
        (((x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2) ^ 2 : ℤ) : ℝ) by
      simp [realQuadEval, tridiagRootMatrix, intVecReal, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      ring]
    have hint : (2 : ℤ) ≤ (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2) ^ 2 := by
      by_cases h1 : x 1 = 0
      · simp only [h1, sub_zero, zero_sub, even_two.neg_pow]
        rcases (vec3_ne_zero_iff x).mp hx with h0 | hc | h2
        · nlinarith [sq_ge_one_of_ne_zero h0, sq_nonneg (x 2)]
        · exact absurd h1 hc
        · nlinarith [sq_ge_one_of_ne_zero h2, sq_nonneg (x 0)]
      · by_cases h20 : 2 * x 0 - x 1 = 0
        · have h0 : x 0 ≠ 0 := fun hz ↦ h1 (by omega)
          nlinarith [sq_ge_one_of_ne_zero h0, sq_nonneg (x 1 - 2 * x 2)]
        · have h3 : 3 ≤ 2 * ((x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2) ^ 2) := by
            nlinarith [sq_ge_one_of_ne_zero h1, sq_ge_one_of_ne_zero h20, sq_nonneg (x 1 - 2 * x 2)]
          omega
    exact_mod_cast hint
/-- The minimal vectors of `hexRootMatrix` are precisely the `6` roots in `hexMinimalFinset`. -/
theorem matrixMinVectors_hexRoot_eq_and_card :
    matrixMinVectors hexRootMatrix = (hexMinimalFinset : Set (Fin 2 → ℤ)) ∧
      hexMinimalFinset.card = 6 := by
  refine ⟨?_, by decide⟩
  ext x
  simp only [matrixMinVectors, matrixLatticeMin_hexRoot, Set.mem_ofPred_eq, Finset.mem_coe]
  rw [show realQuadEval hexRootMatrix (intVecReal x) =
      (((x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 : ℤ) : ℝ) by
    simp [realQuadEval, hexRootMatrix, intVecReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring]
  constructor
  · rintro ⟨_, h2R⟩
    have h2 : (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 = 2 := by exact_mod_cast h2R
    let B : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-1) 1
    have hxB : x ∈ B := by
      simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, Fin.forall_fin_two]
      exact ⟨⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)],
        by nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]⟩,
        ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)],
         by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]⟩⟩
    exact (show ∀ v ∈ B, (v 0) ^ 2 + (v 1) ^ 2 + (v 0 + v 1) ^ 2 = 2 → v ∈ hexMinimalFinset
      by decide) x hxB h2
  · intro hx
    have hp := (show ∀ v ∈ hexMinimalFinset, v ≠ 0 ∧ (v 0) ^ 2 + (v 1) ^ 2 + (v 0 + v 1) ^ 2 = 2
      by decide) x hx
    exact ⟨hp.1, by exact_mod_cast hp.2⟩
/-- Non-constant distinctness of both real and complex factors in `rootSigConePoint2`. -/
theorem rootSigConePoint2_factors_nonconst :
    rootSigConePoint2.realFactor 0 ≠ rootSigConePoint2.realFactor 1 ∧
      rootSigConePoint2.complexFactor 0 ≠ rootSigConePoint2.complexFactor 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have he : rootSigConePoint2.realFactor 0 0 1 = rootSigConePoint2.realFactor 1 0 1 := by rw [h]
    norm_num [rootSigConePoint2, hexRootMatrix] at he
  · have he : (rootSigConePoint2.complexFactor 0 0 1).re =
        (rootSigConePoint2.complexFactor 1 0 1).re := by rw [h]
    norm_num [rootSigConePoint2, hermitianOffDiagMatrix] at he
/-- Ground witness 1: `rootSigConePoint2` belongs to the positivity cone `C₂(F)`. -/
theorem isPositConePoint_rootSig2 : IsPositConePoint rootSigConePoint2 := by
  refine ⟨by decide, by decide, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact posDef_hexRootMatrix
    · exact posDef_symm_fin2 (by norm_num [rootSigConePoint2]) (by norm_num [rootSigConePoint2])
        (by norm_num [rootSigConePoint2])
  · fin_cases j
    · exact posDef_hermitianOffDiagMatrix
    · exact posDef_herm_fin2 (by simp [rootSigConePoint2, sub_eq_add_neg])
        (by norm_num [rootSigConePoint2]) (by norm_num [rootSigConePoint2])
        (by norm_num [rootSigConePoint2]) (by norm_num [rootSigConePoint2])
/-- Exact arithmetic minimum `coneMin rootSigConePoint2 = 2`. -/
theorem coneMin_rootSig2 : coneMin rootSigConePoint2 = 2 := by
  unfold coneMin
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  have he0 : e0 ∈ nonzeroLatticeSet 2 := mem_nonzeroLatticeSet_single (by decide)
  have heval0 : degOneEval rootSigConePoint2 e0 = 2 := by
    unfold degOneEval normedEval rootSigConePoint2 signatureDegree
    rw [show (∏ i : Fin 2, realQuadEval
        (if i.1 = 0 then hexRootMatrix else Matrix.of fun r s ↦ if r = s then 2 else -1)
        (intVecReal e0)) * (∏ j : Fin 2, (complexHermEval
          (if j.1 = 0 then hermitianOffDiagMatrix else Matrix.of fun r s ↦
            if r = s then 2 else if r.1 = 0 then -1 - Complex.I else -1 + Complex.I)
          (fun k ↦ (e0 k : ℂ))) ^ 2) = (2 : ℝ) ^ (6 : ℕ) by
      simp [e0, Fin.prod_univ_two, realQuadEval, complexHermEval, hexRootMatrix,
        hermitianOffDiagMatrix, intVecReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num, show (2 + 2 * 2 : ℕ) = 6 from rfl, ← Real.rpow_natCast (2 : ℝ) 6,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlb : ∀ y ∈ (degOneEval rootSigConePoint2) '' nonzeroLatticeSet 2, (2 : ℝ) ≤ y := by
    rintro y ⟨x, hx, rfl⟩
    have hf0 := hexRoot_eval_ge_two hx
    have hf1 := negHexRoot_eval_ge_two hx
    let M1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r s ↦
      if r = s then 2 else if r.1 = 0 then -1 - Complex.I else -1 + Complex.I
    have hc0 : 2 ≤ complexHermEval hermitianOffDiagMatrix (fun k ↦ (x k : ℂ)) := by
      have heq := fin2_mat_ext (Matrix.of fun r s ↦ (hermitianOffDiagMatrix r s).re) hexRootMatrix
        (by norm_num [hermitianOffDiagMatrix, hexRootMatrix])
        (by norm_num [hermitianOffDiagMatrix, hexRootMatrix])
        (by norm_num [hermitianOffDiagMatrix, hexRootMatrix])
        (by norm_num [hermitianOffDiagMatrix, hexRootMatrix])
      have hv := complexHermEval_real_vec hermitianOffDiagMatrix (intVecReal x)
      dsimp [intVecReal] at hv
      rwa [hv, heq]
    have hc1 : 2 ≤ complexHermEval M1 (fun k ↦ (x k : ℂ)) := by
      have heq := fin2_mat_ext (Matrix.of fun r s ↦ (M1 r s).re)
        (Matrix.of fun r s ↦ if r = s then 2 else -1)
        (by norm_num [M1]) (by norm_num [M1]) (by norm_num [M1]) (by norm_num [M1])
      have hv := complexHermEval_real_vec M1 (intVecReal x)
      dsimp [intVecReal] at hv
      rwa [hv, heq]
    have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ normedEval rootSigConePoint2 x := by
      unfold normedEval rootSigConePoint2
      simp only [Fin.prod_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      change (2 : ℝ) ^ (6 : ℕ) ≤ (realQuadEval hexRootMatrix (intVecReal x) *
        realQuadEval (Matrix.of fun r s ↦ if r = s then 2 else -1) (intVecReal x)) *
        (complexHermEval hermitianOffDiagMatrix (fun k ↦ (x k : ℂ)) ^ 2 *
          complexHermEval M1 (fun k ↦ (x k : ℂ)) ^ 2)
      have hR : 4 ≤ realQuadEval hexRootMatrix (intVecReal x) *
          realQuadEval (Matrix.of fun r s ↦ if r = s then 2 else -1) (intVecReal x) := by nlinarith
      have hC : 16 ≤ complexHermEval hermitianOffDiagMatrix (fun k ↦ (x k : ℂ)) ^ 2 *
          complexHermEval M1 (fun k ↦ (x k : ℂ)) ^ 2 := by
        nlinarith [show 4 ≤ complexHermEval hermitianOffDiagMatrix (fun k ↦ (x k : ℂ)) ^ 2 by
          nlinarith, show 4 ≤ complexHermEval M1 (fun k ↦ (x k : ℂ)) ^ 2 by nlinarith]
      nlinarith
    have hr := Real.rpow_le_rpow (by positivity) h64
      (show (0 : ℝ) ≤ 1 / (signatureDegree 2 2 : ℝ) by positivity)
    rwa [show ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / (signatureDegree 2 2 : ℝ)) = 2 by
      rw [show signatureDegree 2 2 = 6 from rfl, ← Real.rpow_natCast (2 : ℝ) 6,
        ← Real.rpow_mul (by norm_num)]
      norm_num] at hr
  refine le_antisymm ?_ (le_csInf ⟨2, ⟨e0, he0, heval0⟩⟩ hlb)
  rw [← heval0]
  exact csInf_le ⟨2, hlb⟩ ⟨e0, he0, rfl⟩
/-- Ground superunit witness: `rootSigConePoint2` lies in `K_{≥ 1}`. -/
theorem isSuperUnitPoint_rootSig2 : IsSuperUnitPoint rootSigConePoint2 := by
  refine ⟨isPositConePoint_rootSig2, ?_⟩
  rw [coneMin_rootSig2]
  norm_num
/-- Unimodular shear `upperShearInt2` preserves both `hexRootMatrix` and `rootSigConePoint2`
lattice minima. -/
theorem shear_invariance_hexRoot_and_rootSig2 :
    matrixLatticeMin (matIntCongruence upperShearInt2 hexRootMatrix) = 2 ∧
      coneMin (intCongruenceAct upperShearInt2 rootSigConePoint2) = 2 := by
  have hu : IsUnit upperShearInt2.det := by
    rw [show upperShearInt2.det = 1 by
      rw [Matrix.det_fin_two]
      norm_num [upperShearInt2]]
    exact isUnit_one
  refine ⟨?_, ?_⟩
  · rw [matrixLatticeMin_matIntCongruence hu, matrixLatticeMin_hexRoot]
  · rw [coneMin_intCongruenceAct hu, coneMin_rootSig2]
/-- Ground witness 2: `anisoSigConePoint2` belongs to the positivity cone `C₂(F)`. -/
theorem isPositConePoint_anisoSig2 : IsPositConePoint anisoSigConePoint2 :=
  ⟨by decide, by decide,
    Fin.forall_fin_two.mpr
      ⟨posDef_symm_fin2 (by norm_num [anisoSigConePoint2]) (by norm_num [anisoSigConePoint2])
         (by norm_num [anisoSigConePoint2]),
       posDef_symm_fin2 (by norm_num [anisoSigConePoint2]) (by norm_num [anisoSigConePoint2])
         (by norm_num [anisoSigConePoint2])⟩,
    Fin.forall_fin_two.mpr
      ⟨posDef_herm_fin2 (by simp [anisoSigConePoint2, sub_eq_add_neg])
         (by norm_num [anisoSigConePoint2]) (by norm_num [anisoSigConePoint2])
         (by norm_num [anisoSigConePoint2]) (by norm_num [anisoSigConePoint2]),
       posDef_herm_fin2 (by simp [anisoSigConePoint2, sub_eq_add_neg])
         (by norm_num [anisoSigConePoint2]) (by norm_num [anisoSigConePoint2])
         (by norm_num [anisoSigConePoint2]) (by norm_num [anisoSigConePoint2])⟩⟩
private theorem posDef_herm3_off (B : Matrix (Fin 3) (Fin 3) ℂ) (c1 c2 : ℝ)
    (hc : c1 ^ 2 + c2 ^ 2 ≤ 1)
    (hB : (Matrix.of fun r s : Fin 3 ↦
      if r = s then (2 : ℂ) else if r.1 = 0 ∧ s.1 = 1 then (c1 : ℂ) * Complex.I
      else if r.1 = 1 ∧ s.1 = 0 then -(c1 : ℂ) * Complex.I
      else if r.1 = 0 ∧ s.1 = 2 then (c2 : ℂ) * Complex.I
      else if r.1 = 2 ∧ s.1 = 0 then -(c2 : ℂ) * Complex.I else 0) = B) : B.PosDef := by
  rw [← hB, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fin3_mat_ext _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), fun z hz ↦ ?_⟩
  rw [Complex.lt_def, Complex.zero_re, Complex.zero_im]
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r s : Fin 3 ↦
    if r = s then (2 : ℂ) else if r.1 = 0 ∧ s.1 = 1 then (c1 : ℂ) * Complex.I
    else if r.1 = 1 ∧ s.1 = 0 then -(c1 : ℂ) * Complex.I
    else if r.1 = 0 ∧ s.1 = 2 then (c2 : ℂ) * Complex.I
    else if r.1 = 2 ∧ s.1 = 0 then -(c2 : ℂ) * Complex.I else 0
  have him : (star z ⬝ᵥ (M *ᵥ z)).im = 0 := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hre : (star z ⬝ᵥ (M *ᵥ z)).re =
      ((z 0).re - c1 * (z 1).im - c2 * (z 2).im) ^ 2 +
        ((z 0).im + c1 * (z 1).re + c2 * (z 2).re) ^ 2 +
        (c1 * (z 2).re - c2 * (z 1).re) ^ 2 + (c1 * (z 2).im - c2 * (z 1).im) ^ 2 +
        (1 - (c1 ^ 2 + c2 ^ 2)) * ((z 1).re ^ 2 + (z 1).im ^ 2 + (z 2).re ^ 2 + (z 2).im ^ 2) +
        ((z 0).re ^ 2 + (z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 +
          (z 2).re ^ 2 + (z 2).im ^ 2) := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨?_, him.symm⟩
  change 0 < (star z ⬝ᵥ (M *ᵥ z)).re
  rw [hre]
  have hsum_pos : 0 < (z 0).re ^ 2 + (z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 +
      (z 2).re ^ 2 + (z 2).im ^ 2 := by
    rcases (vec3_ne_zero_iff z).mp hz with h0 | h1 | h2
    · have hp : 0 < (z 0).re ^ 2 + (z 0).im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr h0
      nlinarith [sq_nonneg (z 1).re, sq_nonneg (z 1).im, sq_nonneg (z 2).re, sq_nonneg (z 2).im]
    · have hp : 0 < (z 1).re ^ 2 + (z 1).im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr h1
      nlinarith [sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 2).re, sq_nonneg (z 2).im]
    · have hp : 0 < (z 2).re ^ 2 + (z 2).im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr h2
      nlinarith [sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]
  have hrem : 0 ≤ (1 - (c1 ^ 2 + c2 ^ 2)) *
      ((z 1).re ^ 2 + (z 1).im ^ 2 + (z 2).re ^ 2 + (z 2).im ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith [sq_nonneg ((z 0).re - c1 * (z 1).im - c2 * (z 2).im),
    sq_nonneg ((z 0).im + c1 * (z 1).re + c2 * (z 2).re),
    sq_nonneg (c1 * (z 2).re - c2 * (z 1).re), sq_nonneg (c1 * (z 2).im - c2 * (z 1).im)]
/-- Ground witness 3: `tridiagSigConePoint3` belongs to the rank-`3` positivity cone `C₃(F)`. -/
theorem isPositConePoint_tridiagSig3 : IsPositConePoint tridiagSigConePoint3 :=
  ⟨by decide, by decide,
    Fin.forall_fin_two.mpr ⟨posDef_and_det_tridiagRootMatrix.1, posDef_tridiag3 1 (by norm_num)⟩,
    Fin.forall_fin_two.mpr
      ⟨posDef_herm3_off (tridiagSigConePoint3.complexFactor 0) 1 0 (by norm_num) (fin3_mat_ext _ _
         (by simp [tridiagSigConePoint3]) (by simp [tridiagSigConePoint3])
         (by simp [tridiagSigConePoint3]) (by simp [tridiagSigConePoint3])
         (by simp [tridiagSigConePoint3]) (by simp [tridiagSigConePoint3])
         (by simp [tridiagSigConePoint3]) (by simp [tridiagSigConePoint3])
         (by simp [tridiagSigConePoint3])),
       posDef_herm3_off (tridiagSigConePoint3.complexFactor 1) 0 1 (by norm_num) (fin3_mat_ext _ _
         (by simp [tridiagSigConePoint3]) (by simp [tridiagSigConePoint3])
         (by simp [tridiagSigConePoint3]) (by simp [tridiagSigConePoint3])
         (by simp [tridiagSigConePoint3]) (by simp [tridiagSigConePoint3])
         (by simp [tridiagSigConePoint3]) (by simp [tridiagSigConePoint3])
         (by simp [tridiagSigConePoint3]))⟩⟩
private theorem isUnit_det_fin2 {R : Type*} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R}
    (h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) : IsUnit M.det := by
  rw [Matrix.det_fin_two, h]
  exact isUnit_one
private theorem isUnit_det_fin3 {R : Type*} [CommRing R] {M : Matrix (Fin 3) (Fin 3) R}
    (h : M.det = 1) : IsUnit M.det := h ▸ isUnit_one
/-- Ground operator witness 1: `shearCongruenceOp2` is nonsingular. -/
theorem isNonsingularOperator_shear2 : IsNonsingularOperator shearCongruenceOp2 :=
  ⟨Fin.forall_fin_two.mpr ⟨isUnit_det_fin2 (by norm_num [shearCongruenceOp2]),
     isUnit_det_fin2 (by norm_num [shearCongruenceOp2])⟩,
   Fin.forall_fin_two.mpr ⟨isUnit_det_fin2 (by norm_num [shearCongruenceOp2]),
     isUnit_det_fin2 (by norm_num [shearCongruenceOp2])⟩⟩
/-- Ground unimodularity of `shearCongruenceOp2`. -/
theorem isUnimodularOperator_shear2 : IsUnimodularOperator shearCongruenceOp2 := by
  refine ⟨isNonsingularOperator_shear2, ?_⟩
  unfold operatorAbsDet shearCongruenceOp2
  simp [Fin.prod_univ_two, Matrix.det_fin_two]
/-- Ground unimodularity of `doubleShearCongruenceOp2`. -/
theorem isUnimodularOperator_doubleShear2 : IsUnimodularOperator doubleShearCongruenceOp2 := by
  refine ⟨⟨Fin.forall_fin_two.mpr ⟨isUnit_det_fin2 (by norm_num [doubleShearCongruenceOp2]),
     isUnit_det_fin2 (by norm_num [doubleShearCongruenceOp2])⟩,
   Fin.forall_fin_two.mpr ⟨isUnit_det_fin2 (by norm_num [doubleShearCongruenceOp2]),
     isUnit_det_fin2 (by norm_num [doubleShearCongruenceOp2])⟩⟩, ?_⟩
  unfold operatorAbsDet doubleShearCongruenceOp2
  simp [Fin.prod_univ_two, Matrix.det_fin_two]
/-- Ground unimodularity of `unipotentCongruenceOp3`. -/
theorem isUnimodularOperator_unipotent3 : IsUnimodularOperator unipotentCongruenceOp3 := by
  refine ⟨⟨Fin.forall_fin_two.mpr
      ⟨isUnit_det_fin3 (by simp [Matrix.det_fin_three, unipotentCongruenceOp3]),
       isUnit_det_fin3 (by simp [Matrix.det_fin_three, unipotentCongruenceOp3])⟩,
    Fin.forall_fin_two.mpr
      ⟨isUnit_det_fin3 (by simp [Matrix.det_fin_three, unipotentCongruenceOp3]),
       isUnit_det_fin3 (by simp [Matrix.det_fin_three, unipotentCongruenceOp3])⟩⟩, ?_⟩
  unfold operatorAbsDet unipotentCongruenceOp3
  simp [Fin.prod_univ_two, Matrix.det_fin_three]

/-! ### §5. Hypothesis-Sharpness Counterexamples -/

/-- Infimum `inf_{0 ≠ q ∈ ℚ^N} qᵀ A q` over the dense nonzero rational vector space `ℚ^N \ {0}`. -/
noncomputable def rationalQuadInf {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  sInf ((fun q : Fin N → ℚ ↦ realQuadEval A (fun k ↦ (q k : ℝ))) '' {q : Fin N → ℚ | q ≠ 0})
/-- Sharpness 1 (degenerate singular symmetric matrix): dropping positive-definiteness to the
singular matrix `[[1, 1], [1, 1]]` admits `0 ≠ x ∈ ℤ²` with `xᵀ A x = 0` and
`matrixLatticeMin A ≤ 0`. -/
theorem sharpness_degenerate_cone_breaks_positivity :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ A ≠ 0 ∧
      (∃ x : Fin 2 → ℤ, x ≠ 0 ∧ realQuadEval A (intVecReal x) = 0) ∧
      matrixLatticeMin A ≤ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let v : Fin 2 → ℤ := fun k ↦ if k.1 = 0 then 1 else -1
  have hv_ne : v ≠ 0 := (vec2_ne_zero_iff v).mpr (by simp [v])
  have hv_eval : realQuadEval A (intVecReal v) = 0 := by
    simp [realQuadEval, A, intVecReal, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbdd : BddBelow ((fun x : Fin 2 → ℤ ↦ realQuadEval A (intVecReal x)) ''
      nonzeroLatticeSet 2) := by
    refine ⟨0, ?_⟩
    rintro y ⟨x, _, rfl⟩
    dsimp only
    rw [show realQuadEval A (intVecReal x) = ((x 0 : ℝ) + (x 1 : ℝ)) ^ 2 by
      simp [realQuadEval, A, intVecReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring]
    exact sq_nonneg _
  refine ⟨A, Matrix.ext fun i j ↦ by simp [A],
    fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0, ⟨v, hv_ne, hv_eval⟩, ?_⟩
  unfold matrixLatticeMin
  rw [← hv_eval]
  exact csInf_le hbdd ⟨v, hv_ne, rfl⟩
/-- Sharpness 2 (non-unimodular integral congruence): there exist a positive-definite `A` with
`matrixLatticeMin A = 2` and `γ ∈ M₂(ℤ)` (`|det γ| = 2`) with `matrixLatticeMin (γ A γᵀ) = 3`. -/
theorem sharpness_nonunimodular_breaks_k1_invariance :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (γ : Matrix (Fin 2) (Fin 2) ℤ),
      A.PosDef ∧ |(γ.det : ℝ)| = 2 ∧ matrixLatticeMin A = 2 ∧
      matrixLatticeMin (matIntCongruence γ A) = 3 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i.1 = 0 then 2 else 3) else 1
  let γ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = j then (if i.1 = 0 then 2 else 1) else if i.1 = 0 then 1 else 0
  have hminA : matrixLatticeMin A = 2 := by
    refine matrixLatticeMin_eq_of_attained A 2 (Pi.single 0 1)
      (mem_nonzeroLatticeSet_single (by decide))
      (by simp [realQuadEval, A, intVecReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      fun x hx ↦ ?_
    rw [show realQuadEval A (intVecReal x) =
        (((x 0 + x 1) ^ 2 + (x 0) ^ 2 + 2 * (x 1) ^ 2 : ℤ) : ℝ) by
      simp [realQuadEval, A, intVecReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring]
    have hint : (2 : ℤ) ≤ (x 0 + x 1) ^ 2 + (x 0) ^ 2 + 2 * (x 1) ^ 2 := by
      rcases (vec2_ne_zero_iff x).mp hx with h0 | h1
      · nlinarith [sq_ge_one_of_ne_zero h0, sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 1)]
      · nlinarith [sq_ge_one_of_ne_zero h1, sq_nonneg (2 * x 0 + x 1)]
    exact_mod_cast hint
  have hminγA : matrixLatticeMin (matIntCongruence γ A) = 3 := by
    let e1 : Fin 2 → ℤ := fun k ↦ if k.1 = 0 then 0 else 1
    refine matrixLatticeMin_eq_of_attained (matIntCongruence γ A) 3 e1
      ((vec2_ne_zero_iff e1).mpr (by simp [e1]))
      (by simp [realQuadEval, matIntCongruence, γ, A, intVecReal, e1, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two]) fun x hx ↦ ?_
    rw [show realQuadEval (matIntCongruence γ A) (intVecReal x) =
        (((3 * x 0 + x 1) ^ 2 + 4 * (x 0) ^ 2 + 2 * (x 0 + x 1) ^ 2 : ℤ) : ℝ) by
      simp [realQuadEval, matIntCongruence, γ, A, intVecReal, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring]
    have hint : (3 : ℤ) ≤ (3 * x 0 + x 1) ^ 2 + 4 * (x 0) ^ 2 + 2 * (x 0 + x 1) ^ 2 := by
      rcases (vec2_ne_zero_iff x).mp hx with h0 | h1
      · nlinarith [sq_ge_one_of_ne_zero h0, sq_nonneg (3 * x 0 + x 1), sq_nonneg (x 0 + x 1)]
      · by_cases h0 : x 0 = 0
        · nlinarith [sq_ge_one_of_ne_zero h1]
        · nlinarith [sq_ge_one_of_ne_zero h0, sq_nonneg (3 * x 0 + x 1), sq_nonneg (x 0 + x 1)]
    exact_mod_cast hint
  refine ⟨A, γ, posDef_symm_fin2 (by norm_num [A]) (by norm_num [A]) (by norm_num [A]),
    by norm_num [Matrix.det_fin_two, γ], hminA, hminγA⟩
/-- Vanishing `rationalQuadInf A = 0` of the dense rational quadratic infimum (`2 ≤ N`). -/
theorem rationalQuadInf_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    rationalQuadInf A = 0 := by
  have hpos_q : ∀ q : Fin N → ℚ, q ≠ 0 → 0 < realQuadEval A (fun k ↦ (q k : ℝ)) := fun q hq ↦
    realQuadEval_pos hA fun h0 ↦ hq (funext fun k ↦ Rat.cast_eq_zero.mp (congrFun h0 k))
  let S : Set ℝ :=
    (fun q : Fin N → ℚ ↦ realQuadEval A (fun k ↦ (q k : ℝ))) '' {q : Fin N → ℚ | q ≠ 0}
  change sInf S = 0
  let e0 : Fin N → ℚ := Pi.single ⟨0, by omega⟩ 1
  have he0_ne : e0 ≠ 0 := single_ne_zero_of_ne ⟨0, by omega⟩ (one_ne_zero : (1 : ℚ) ≠ 0)
  have hlb : ∀ y ∈ S, (0 : ℝ) ≤ y := by
    rintro y ⟨q, hq, rfl⟩
    exact le_of_lt (hpos_q q hq)
  refine le_antisymm ?_ (le_csInf ⟨realQuadEval A (fun k ↦ (e0 k : ℝ)), ⟨e0, he0_ne, rfl⟩⟩ hlb)
  by_contra hgt
  push Not at hgt
  let V0 : ℝ := realQuadEval A (fun k ↦ (e0 k : ℝ))
  obtain ⟨m, hm⟩ := exists_nat_gt (V0 / sInf S)
  let D : ℚ := (m : ℚ) + 1
  have hD_pos : (0 : ℚ) < D := by positivity
  let qm : Fin N → ℚ := fun k ↦ D⁻¹ * e0 k
  have hqm_ne : qm ≠ 0 := fun h0 ↦ he0_ne (funext fun k ↦
    (mul_eq_zero.mp (congrFun h0 k)).resolve_left (inv_ne_zero (ne_of_gt hD_pos)))
  have hqm_eval : realQuadEval A (fun k ↦ (qm k : ℝ)) = ((D : ℝ) ^ 2)⁻¹ * V0 := by
    rw [show (fun k : Fin N ↦ (qm k : ℝ)) = ((D : ℝ)⁻¹) • (fun k : Fin N ↦ (e0 k : ℝ)) from
      funext fun k ↦ by simp [qm]]
    dsimp only [realQuadEval, V0]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_dotProduct, smul_eq_mul]
    ring
  have hle_inf : sInf S ≤ ((D : ℝ) ^ 2)⁻¹ * V0 := by
    rw [← hqm_eval]
    exact csInf_le ⟨0, hlb⟩ ⟨qm, hqm_ne, rfl⟩
  have hD2_gt : V0 / sInf S < (D : ℝ) ^ 2 := by
    have hDm : (D : ℝ) = (m : ℝ) + 1 := by simp [D]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg ((D : ℝ) - 1)]
  have hD2_pos : 0 < (D : ℝ) ^ 2 := by positivity
  have h1 := (div_lt_iff₀ hgt).mp hD2_gt
  have hlt_inf : ((D : ℝ) ^ 2)⁻¹ * V0 < sInf S := calc
    ((D : ℝ) ^ 2)⁻¹ * V0 < ((D : ℝ) ^ 2)⁻¹ * ((D : ℝ) ^ 2 * sInf S) :=
      mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hD2_pos)
    _ = sInf S := by field_simp [ne_of_gt hD2_pos]
  linarith
/-- Sharpness 3 (dense rational evaluation): replacing discrete `ℤ^N \ {0}` by dense `ℚ^N \ {0}`
forces `rationalQuadInf A = 0` for every positive-definite `A` (`2 ≤ N`) and prevents attainment. -/
theorem sharpness_dense_rational_infimum_zero {N : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    rationalQuadInf A = 0 ∧
      ∀ q : Fin N → ℚ, q ≠ 0 → realQuadEval A (fun k ↦ (q k : ℝ)) ≠ rationalQuadInf A := by
  have hinf : rationalQuadInf A = 0 := rationalQuadInf_eq_zero hN hA
  refine ⟨hinf, fun q hq ↦ ?_⟩
  rw [hinf]
  exact ne_of_gt
    (realQuadEval_pos hA fun h0 ↦ hq (funext fun k ↦ Rat.cast_eq_zero.mp (congrFun h0 k)))

end Algebra.KTheory.KoecherPositCone
