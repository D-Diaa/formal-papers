/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.BellaicheChenevier.CayleyHamiltonTrace
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.BiquadraticSimilitudeDescent
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.FrobeniusTraceRationality
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedPairingDescent
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PseudorepMatrixLift
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SolvableBaseChange

import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Chenevier Continuous Determinants, Congruence Patching, and Even-Rank Polarized Descent

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module builds the
Chenevier (2014) and Chenevier--Harris (2013, §§2--3) theory of continuous $n$-dimensional
characteristic-polynomial laws, Taylor--Rouquier--Chenevier semisimple matrix reconstruction,
uniform $\ell$-adic congruence limits on Chebotarev-dense Frobenius loci, and the even-rank
conjugate-self-dual character-twisting trick.

## Source correspondence (`ChenevierDeterminantLift.tex`, `\label{sec:pra-cdl-overview}`)
- `\label{def:pra-cdl-law}`: `ContinuousCharPolyLaw` (`ext`, `coeff_eq_zero_of_lt`, `traceFun`,
  `continuous_traceFun`, `traceFun_one`, `detFun`, `detFun_one`, `detChar`, `continuous_detChar`,
  `toPseudorep`, `toPseudorep_trace_single`, `map`, `ofGLRep`, `ofGLRep_trace_det_toPseudorep`,
  `ofGLRep_scalar_mul`, `ofGLRep_blockDiagonal`).
- `\label{thm:pra-cdl-ops}`: `directSum`, `directSum_trace_det_toPseudorep`, `twist`, `twist_coeff`,
  `twist_trace_det`, `ofGLRep_twistMatrixRep`, `dual`, `dual_properties`,
  `ofGLRep_dual_eq_reciprocal`, `conj`, `ofGLRep_conj`, `IsPolarized`,
  `isPolarized_directSum_and_twist`, `isPolarized_ofGLRep_iff_isConjugateSelfDualWith`,
  `continuous_padicInt_to_padicAlgCl`, `isPolarized_ofGLRep_tateTwist_iff`.
- `\label{thm:pra-cdl-reconstruction}`: `newtonCoeff`, `newtonCoeff_zero`, `newtonCoeff_succ`,
  `newtonCoeff_glMonoidAlgebraPseudorep`, `IsTaylorDeterminantTrace`,
  `isTaylorDeterminantTrace_glMonoidAlgebraPseudorep`, `isTaylorDeterminantTrace_of_tendsto`,
  `finiteDimensional_kerQuotient_of_isTaylorDeterminantTrace`,
  `isSemisimpleRing_kerQuotient_of_isTaylorDeterminantTrace`,
  `exists_semisimple_glRep_of_isTaylorDeterminantTrace`.
- `\label{thm:pra-cdl-congruence-even}`: `existsUnique_uniformLimit_continuousCharPolyLaw_of_dense`,
  `chenevierHarris_congruence_limit_polarized_galois_lift`,
  `chenevierHarris_evenRank_charTwist_polarizedSpace`,
  `chenevierHarris_evenRank_charTwist_unramifiedSatake`.
- `\label{thm:pra-cdl-witnesses}`: `dihedral_evenRank_charTwist_realization`,
  `cm_cyclotomic_congruence_limit_realization`,
  `exists_nonSemisimple_same_charPolyLaw_not_equiv_sharpness`.
-/
public noncomputable section
open Complex Filter IsDedekindDomain Matrix NumberField Polynomial PaperLib.AutomorphicForm
open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
open CharacterPeeling ConjugateDual PolarizedPairing SimilitudeShimura
open PaperLib.NumberTheory.BellaicheChenevier PaperLib.GaloisRepresentation
open scoped BigOperators MatrixGroups NumberField Topology
namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-! ### 1. Continuous Characteristic-Polynomial Laws and $\mathrm{GL}_n$ Producers -/
section PolyHelpers
variable {R : Type*} [CommRing R]

private lemma coeff_comp_C_mul_X (P : R[X]) (c : R) (k : ℕ) :
    (P.comp (C c * X)).coeff k = c ^ k * P.coeff k := by
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp_rw [show ∀ m, (C (P.coeff m) * (C c * X) ^ m).coeff k =
      if k = m then c ^ m * P.coeff m else 0 from fun m ↦ by
    rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp [mul_comm]]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h.symm]) (absurd hk ·)]; simp
  · rw [Finset.sum_eq_zero (fun m hm ↦ by simp [show k ≠ m from fun h ↦ hk (h ▸ hm)]),
      Polynomial.notMem_support_iff.mp hk, mul_zero]
private lemma coeff_mul_add_of_natDegree_le {P Q : R[X]} {n₁ n₂ : ℕ}
    (hP : P.natDegree ≤ n₁) (hQ : Q.natDegree ≤ n₂) :
    (P * Q).coeff (n₁ + n₂) = P.coeff n₁ * Q.coeff n₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (n₁, n₂) (fun x hx hne ↦ by
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (fun h1 : x.1 = n₁ ↦ hne (Prod.ext h1 (by omega))) with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (by omega)), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hgt), zero_mul])
    (absurd (Finset.mem_antidiagonal.mpr rfl) ·)]
private lemma coeff_sum_range_C_mul_X_pow (c : ℕ → R) (n r : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (c k) * X ^ k).coeff r = if r < n + 1 then c r else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [show ∀ k, (C (c k) * X ^ k).coeff r = if r = k then c k else 0 from fun k ↦ by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp]
  split_ifs with hr
  · rw [Finset.sum_eq_single r (fun _ _ h ↦ by simp [h.symm]) (absurd (Finset.mem_range.mpr hr) ·)]
    simp
  · exact Finset.sum_eq_zero fun k hk ↦ by
      simp [show r ≠ k by have := Finset.mem_range.mp hk; omega]
end PolyHelpers
/-- A **Chenevier--Taylor continuous $n$-dimensional characteristic-polynomial law** on `G` over
`R` (Chenevier 2014, §1; Chenevier--Harris 2013, §2). -/
structure ContinuousCharPolyLaw (G R : Type*) [Group G] [TopologicalSpace G]
    [CommRing R] [TopologicalSpace R] (n : ℕ) where
  /-- Reversed characteristic polynomial $P_g(X) \in R[X]$. -/
  charPoly : G → R[X]
  /-- Degree bound $\deg P_g \le n$. -/
  natDegree_le : ∀ g : G, (charPoly g).natDegree ≤ n
  /-- Constant-term normalization $\mathrm{coeff}_0(P_g) = 1$. -/
  coeff_zero : ∀ g : G, (charPoly g).coeff 0 = 1
  /-- Identity normalization $P_1(X) = (1 - X)^n$. -/
  charPoly_one : charPoly 1 = (1 - X : R[X]) ^ n
  /-- Central symmetry $P_{gh} = P_{hg}$. -/
  charPoly_mul_comm : ∀ g h : G, charPoly (g * h) = charPoly (h * g)
  /-- Multiplicativity of the degree-$n$ determinant coefficient $(-1)^n \mathrm{coeff}_n(P_g)$. -/
  det_mul : ∀ g h : G, (-1 : R) ^ n * (charPoly (g * h)).coeff n =
    ((-1 : R) ^ n * (charPoly g).coeff n) * ((-1 : R) ^ n * (charPoly h).coeff n)
  /-- Continuity of every polynomial coefficient $g \mapsto \mathrm{coeff}_k(P_g)$. -/
  continuous_coeff : ∀ k : ℕ, Continuous fun g : G ↦ (charPoly g).coeff k

namespace ContinuousCharPolyLaw
variable {G R S : Type*} [Group G] [TopologicalSpace G] [CommRing R] [TopologicalSpace R]
  [CommRing S] [TopologicalSpace S] {n : ℕ}
/-- Extensionality for `ContinuousCharPolyLaw`. -/
@[ext] theorem ext {P₁ P₂ : ContinuousCharPolyLaw G R n}
    (h : ∀ g : G, P₁.charPoly g = P₂.charPoly g) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only [mk.injEq]; exact funext h
/-- Coefficients vanish strictly above degree `n`. -/
theorem coeff_eq_zero_of_lt (P : ContinuousCharPolyLaw G R n) (g : G) {k : ℕ} (hk : n < k) :
    (P.charPoly g).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((P.natDegree_le g).trans_lt hk)
/-- Trace function $t_P(g) := -\mathrm{coeff}_1(P_g)$. -/
@[expose] def traceFun (P : ContinuousCharPolyLaw G R n) (g : G) : R := -(P.charPoly g).coeff 1
/-- Continuity of `P.traceFun`. -/
theorem continuous_traceFun [ContinuousNeg R] (P : ContinuousCharPolyLaw G R n) :
    Continuous P.traceFun := (P.continuous_coeff 1).neg
/-- Identity trace `P.traceFun 1 = (n : R)`. -/
@[simp] theorem traceFun_one (P : ContinuousCharPolyLaw G R n) : P.traceFun 1 = (n : R) := by
  rw [traceFun, P.charPoly_one, show (1 - X : R[X]) ^ n = (1 : Matrix (Fin n) (Fin n) R).charpolyRev
      by rw [PaperLib.GaloisRep.charpolyRev_one, Finset.prod_const, Finset.card_fin],
    (PaperLib.trace_and_det_of_charpolyRev _).2.2.1, Matrix.trace_one, Fintype.card_fin]
/-- Determinant function $\det_P(g) := (-1)^n \mathrm{coeff}_n(P_g)$. -/
@[expose] def detFun (P : ContinuousCharPolyLaw G R n) (g : G) : R :=
  (-1 : R) ^ n * (P.charPoly g).coeff n
/-- Identity determinant `P.detFun 1 = 1`. -/
@[simp] theorem detFun_one (P : ContinuousCharPolyLaw G R n) : P.detFun 1 = 1 := by
  rw [detFun, P.charPoly_one, show (1 - X : R[X]) ^ n = (1 : Matrix (Fin n) (Fin n) R).charpolyRev
      by rw [PaperLib.GaloisRep.charpolyRev_one, Finset.prod_const, Finset.card_fin],
    (PaperLib.trace_and_det_of_charpolyRev _).2.2.2.2, Matrix.det_one]
/-- Unit-valued determinant character $\det_P : G \to^* R^\times$. -/
def detChar (P : ContinuousCharPolyLaw G R n) : G →* Rˣ where
  toFun g := ⟨P.detFun g, P.detFun g⁻¹,
    by rw [detFun, detFun, ← P.det_mul, mul_inv_cancel, ← detFun, detFun_one],
    by rw [detFun, detFun, ← P.det_mul, inv_mul_cancel, ← detFun, detFun_one]⟩
  map_one' := Units.ext P.detFun_one; map_mul' g h := Units.ext (P.det_mul g h)
/-- Continuity of `P.detChar`. -/
theorem continuous_detChar [IsTopologicalGroup G] [ContinuousMul R]
    (P : ContinuousCharPolyLaw G R n) : Continuous P.detChar :=
  Units.isInducing_embedProduct.continuous_iff.mpr <|
    (continuous_const.mul (P.continuous_coeff n)).prodMk (MulOpposite.continuous_op.comp
      ((continuous_const.mul (P.continuous_coeff n)).comp continuous_inv))
/-- Canonical group-algebra central trace functional `Pseudorep R (MonoidAlgebra R G)`. -/
@[expose] def toPseudorep (P : ContinuousCharPolyLaw G R n) : Pseudorep R (MonoidAlgebra R G) where
  trace := (Finsupp.lsum R fun g : G ↦ LinearMap.mulRight R (P.traceFun g)).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  dim := n
  trace_one := by
    rw [MonoidAlgebra.one_def]; change (Finsupp.lsum R _) (Finsupp.single 1 1) = _
    rw [Finsupp.lsum_single]; change (1 : R) * P.traceFun 1 = _; rw [one_mul, traceFun_one]
  trace_mul_comm x y := by
    have hs : ∀ (g : G) (r : R), ((Finsupp.lsum R fun h : G ↦ LinearMap.mulRight R (P.traceFun h)
        ).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap) (MonoidAlgebra.single g r) =
        r * P.traceFun g := fun g r ↦ by
      change (Finsupp.lsum R _) (Finsupp.single g r) = _; rw [Finsupp.lsum_single]; rfl
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ hx₁ hx₂ => rw [add_mul, mul_add, map_add, map_add, hx₁, hx₂]
    | single g r => induction y using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ hy₁ hy₂ => rw [mul_add, add_mul, map_add, map_add, hy₁, hy₂]
      | single h s =>
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hs, hs, mul_comm r s,
          traceFun, traceFun, P.charPoly_mul_comm]
/-- Evaluation of `P.toPseudorep` on `MonoidAlgebra.single g r`. -/
@[simp] theorem toPseudorep_trace_single (P : ContinuousCharPolyLaw G R n) (g : G) (r : R) :
    P.toPseudorep.trace (MonoidAlgebra.single g r) = r * P.traceFun g := by
  change (Finsupp.lsum R fun h ↦ LinearMap.mulRight R (P.traceFun h)) (Finsupp.single g r) = _
  rw [Finsupp.lsum_single]; rfl
/-- Pushforward of `P` along continuous `f : R →+* S`. -/
@[expose] def map (f : R →+* S) (hf : Continuous f) (P : ContinuousCharPolyLaw G R n) :
    ContinuousCharPolyLaw G S n where
  charPoly g := (P.charPoly g).map f; charPoly_mul_comm g h := by rw [P.charPoly_mul_comm]
  natDegree_le g := (Polynomial.natDegree_map_le (f := f)).trans (P.natDegree_le g)
  coeff_zero g := by rw [Polynomial.coeff_map, P.coeff_zero, map_one]
  charPoly_one := by rw [P.charPoly_one]; simp
  det_mul g h := by
    simpa only [Polynomial.coeff_map, map_mul, map_pow, map_neg, map_one] using
      congrArg f (P.det_mul g h)
  continuous_coeff k := by simp_rw [Polynomial.coeff_map]; exact hf.comp (P.continuous_coeff k)

section OfGLRep
variable [IsTopologicalRing R]
/-- Canonical `ContinuousCharPolyLaw G R n` attached to continuous `ρ : G →* GL (Fin n) R`. -/
@[expose] def ofGLRep (ρ : G →* GL (Fin n) R) (hρ : Continuous fun g ↦ (ρ g).val) :
    ContinuousCharPolyLaw G R n where
  charPoly g := (ρ g).val.charpolyRev
  natDegree_le g := by simpa [Fintype.card_fin] using Matrix.natDegree_charpolyRev_le (ρ g).val
  coeff_zero g := Matrix.coeff_charpolyRev_zero (ρ g).val
  charPoly_one := by
    rw [map_one, Units.val_one, PaperLib.GaloisRep.charpolyRev_one, Finset.prod_const,
      Finset.card_fin]
  charPoly_mul_comm g h := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.charpolyRev_mul_comm]
  det_mul g h := by
    simp_rw [(PaperLib.trace_and_det_of_charpolyRev _).2.2.2.2, map_mul, Units.val_mul,
      Matrix.det_mul]
  continuous_coeff k := by
    rw [show (fun g ↦ (ρ g).val.charpolyRev.coeff k) = fun g ↦ (-1 : R) ^ k *
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((ρ g).val.submatrix (Subtype.val : s → Fin n) Subtype.val).det from
      funext fun g ↦ Matrix.coeff_charpolyRev (ρ g).val k]
    exact continuous_const.mul (continuous_finsetSum _ fun s _ ↦ Continuous.matrix_det
      (continuous_matrix fun i j ↦ (continuous_apply j.1).comp ((continuous_apply i.1).comp hρ)))
/-- Trace, determinant, and pseudorepresentation formulas for `ofGLRep ρ hρ`. -/
theorem ofGLRep_trace_det_toPseudorep (ρ : G →* GL (Fin n) R) (hρ : Continuous fun g ↦ (ρ g).val) :
    (∀ g, (ofGLRep ρ hρ).traceFun g = matrixTraceFun ρ g) ∧
      (∀ g, (ofGLRep ρ hρ).detFun g = (ρ g).val.det) ∧
      (ofGLRep ρ hρ).toPseudorep = glMonoidAlgebraPseudorep ρ := by
  have htr : ∀ g, (ofGLRep ρ hρ).traceFun g = matrixTraceFun ρ g := fun g ↦
    (PaperLib.trace_and_det_of_charpolyRev (ρ g).val).2.2.1
  refine ⟨htr, fun g ↦ (PaperLib.trace_and_det_of_charpolyRev (ρ g).val).2.2.2.2,
    Pseudorep.ext (LinearMap.ext fun x ↦ ?_) (glMonoidAlgebraPseudorep_dim ρ).symm⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]
  | single g r => simp [glMonoidAlgebraPseudorep_trace_single, htr, matrixTraceFun_apply]
/-- Scalar-matrix multiplicativity: if $\rho(z) = c \cdot I_n$, then $P_{zg}(X) = P_g(c X)$. -/
theorem ofGLRep_scalar_mul (ρ : G →* GL (Fin n) R) (hρ : Continuous fun g ↦ (ρ g).val) {z : G}
    {c : R} (hz : (ρ z).val = c • (1 : Matrix (Fin n) (Fin n) R)) (g : G) :
    (ofGLRep ρ hρ).charPoly (z * g) = ((ofGLRep ρ hρ).charPoly g).comp (C c * X) := by
  change (ρ (z * g)).val.charpolyRev = ((ρ g).val.charpolyRev).comp (C c * X)
  rw [map_mul, Units.val_mul, hz, Matrix.smul_mul, Matrix.one_mul,
    PaperLib.GaloisRep.charpolyRev_comp, Matrix.charpolyRev]
  congr 1; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_mul]; rw [mul_left_comm, mul_assoc]
/-- Block-diagonal multiplicativity on direct-sum representations. -/
theorem ofGLRep_blockDiagonal {n₁ n₂ : ℕ} {ρ₁ : G →* GL (Fin n₁) R} {ρ₂ : G →* GL (Fin n₂) R}
    {ρ : G →* GL (Fin (n₁ + n₂)) R} (hρ₁ : Continuous fun g ↦ (ρ₁ g).val)
    (hρ₂ : Continuous fun g ↦ (ρ₂ g).val) (hρ : Continuous fun g ↦ (ρ g).val)
    (hblock : ∀ g : G, (ρ g).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ₁ g).val 0 0 (ρ₂ g).val)) (g : G) :
    (ofGLRep ρ hρ).charPoly g = (ofGLRep ρ₁ hρ₁).charPoly g * (ofGLRep ρ₂ hρ₂).charPoly g := by
  change (ρ g).val.charpolyRev = _
  rw [hblock g, Matrix.charpolyRev_reindex, Matrix.charpolyRev_fromBlocks_zero₂₁]; rfl
end OfGLRep
end ContinuousCharPolyLaw

/-! ### 2. Algebraic Operations on Characteristic-Polynomial Laws and Polarized Rigidity -/
section AlgebraicOperationsAndPolarization
namespace ContinuousCharPolyLaw
variable {G R : Type*} [Group G] [TopologicalSpace G] [CommRing R] [TopologicalSpace R]
/-- **Direct sum** $P_1 \oplus P_2$ defined pointwise by $P_1(g) \cdot P_2(g)$. -/
@[expose] def directSum [IsTopologicalRing R] {n₁ n₂ : ℕ}
    (P₁ : ContinuousCharPolyLaw G R n₁) (P₂ : ContinuousCharPolyLaw G R n₂) :
    ContinuousCharPolyLaw G R (n₁ + n₂) where
  charPoly g := P₁.charPoly g * P₂.charPoly g; charPoly_mul_comm g h := by
    rw [P₁.charPoly_mul_comm, P₂.charPoly_mul_comm]
  natDegree_le g :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (P₁.natDegree_le g) (P₂.natDegree_le g))
  coeff_zero g := by rw [Polynomial.mul_coeff_zero, P₁.coeff_zero, P₂.coeff_zero, mul_one]
  charPoly_one := by rw [P₁.charPoly_one, P₂.charPoly_one, ← pow_add]
  det_mul g h := by
    have hm : ∀ x, (-1 : R) ^ (n₁ + n₂) * (P₁.charPoly x * P₂.charPoly x).coeff (n₁ + n₂) =
        P₁.detFun x * P₂.detFun x := fun x ↦ by
      rw [coeff_mul_add_of_natDegree_le (P₁.natDegree_le x) (P₂.natDegree_le x), pow_add, detFun,
        detFun]; ring
    rw [hm (g * h), hm g, hm h, show P₁.detFun (g * h) = P₁.detFun g * P₁.detFun h from P₁.det_mul g
      h, show P₂.detFun (g * h) = P₂.detFun g * P₂.detFun h from P₂.det_mul g h]; ring
  continuous_coeff k := by
    rw [show (fun g ↦ (P₁.charPoly g * P₂.charPoly g).coeff k) = fun g ↦
        ∑ p ∈ Finset.antidiagonal k, (P₁.charPoly g).coeff p.1 * (P₂.charPoly g).coeff p.2 from
      funext fun g ↦ Polynomial.coeff_mul _ _ k]
    exact continuous_finsetSum _ fun p _ ↦ (P₁.continuous_coeff p.1).mul (P₂.continuous_coeff p.2)
/-- Trace, determinant, and pseudorepresentation formulas for `directSum`. -/
theorem directSum_trace_det_toPseudorep [IsTopologicalRing R] {n₁ n₂ : ℕ}
    (P₁ : ContinuousCharPolyLaw G R n₁) (P₂ : ContinuousCharPolyLaw G R n₂) :
    (∀ g : G, (P₁.directSum P₂).traceFun g = P₁.traceFun g + P₂.traceFun g) ∧
      (P₁.directSum P₂).detChar = P₁.detChar * P₂.detChar ∧
      (P₁.directSum P₂).toPseudorep = P₁.toPseudorep.addSum P₂.toPseudorep := by
  have htr : ∀ g : G, (P₁.directSum P₂).traceFun g = P₁.traceFun g + P₂.traceFun g := fun g ↦ by
    change -((P₁.charPoly g * P₂.charPoly g).coeff 1) = _
    rw [Polynomial.coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide), P₁.coeff_zero, P₂.coeff_zero, one_mul, mul_one, traceFun,
      traceFun]; ring
  refine ⟨htr, ?_, Pseudorep.ext (LinearMap.ext fun x ↦ ?_) rfl⟩
  · ext g; change (-1 : R) ^ (n₁ + n₂) * (P₁.charPoly g * P₂.charPoly g).coeff (n₁ + n₂) = _
    rw [coeff_mul_add_of_natDegree_le (P₁.natDegree_le g) (P₂.natDegree_le g), pow_add]
    change _ = P₁.detFun g * P₂.detFun g; rw [detFun, detFun]; ring
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]
    | single g r => simp [htr g, Pseudorep.addSum_trace_apply, mul_add]
/-- **Character twist** $P(\chi \cdot X)$ by continuous `χ : G →* Rˣ`. -/
@[expose] def twist [ContinuousMul R] {n : ℕ} (χ : G →* Rˣ) (hχ : Continuous χ)
    (P : ContinuousCharPolyLaw G R n) : ContinuousCharPolyLaw G R n where
  charPoly g := (P.charPoly g).comp (C (χ g : R) * X)
  natDegree_le g := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_comp_C_mul_X, P.coeff_eq_zero_of_lt g hk, mul_zero]
  coeff_zero g := by rw [coeff_comp_C_mul_X, pow_zero, one_mul, P.coeff_zero]
  charPoly_one := by
    rw [P.charPoly_one, map_one, Units.val_one, map_one, one_mul, Polynomial.comp_X]
  charPoly_mul_comm g h := by
    rw [show (χ (g * h) : R) = (χ (h * g) : R) by rw [map_mul, map_mul, mul_comm],
      P.charPoly_mul_comm]
  det_mul g h := by
    rw [coeff_comp_C_mul_X, coeff_comp_C_mul_X, coeff_comp_C_mul_X, map_mul, Units.val_mul, mul_pow]
    linear_combination (χ g : R) ^ n * (χ h : R) ^ n * P.det_mul g h
  continuous_coeff k := by
    rw [show (fun g ↦ ((P.charPoly g).comp (C (χ g : R) * X)).coeff k) =
      fun g ↦ (χ g : R) ^ k * (P.charPoly g).coeff k from funext fun g ↦ coeff_comp_C_mul_X _ _ k]
    exact ((Units.continuous_val.comp hχ).pow k).mul (P.continuous_coeff k)
/-- Explicit coefficient formula for `P.twist χ hχ`. -/
@[simp] theorem twist_coeff [ContinuousMul R] {n : ℕ} (χ : G →* Rˣ) (hχ : Continuous χ)
    (P : ContinuousCharPolyLaw G R n) (g : G) (k : ℕ) :
    ((P.twist χ hχ).charPoly g).coeff k = (χ g : R) ^ k * (P.charPoly g).coeff k :=
  coeff_comp_C_mul_X (P.charPoly g) (χ g : R) k
/-- Trace and determinant scaling under `ContinuousCharPolyLaw.twist`. -/
theorem twist_trace_det [ContinuousMul R] {n : ℕ} (χ : G →* Rˣ) (hχ : Continuous χ)
    (P : ContinuousCharPolyLaw G R n) :
    (∀ g : G, (P.twist χ hχ).traceFun g = (χ g : R) * P.traceFun g) ∧
      (P.twist χ hχ).detChar = χ ^ n * P.detChar :=
  ⟨fun g ↦ by rw [traceFun, twist_coeff, pow_one, traceFun, mul_neg], by
    ext g; change (-1 : R) ^ n * ((P.twist χ hχ).charPoly g).coeff n = (χ g : R) ^ n * P.detFun g
    rw [twist_coeff, detFun]; ring⟩
/-- `ofGLRep` commutes with `twistMatrixRep χ ρ`. -/
theorem ofGLRep_twistMatrixRep [IsTopologicalRing R] {n : ℕ} (χ : G →* Rˣ) (hχ : Continuous χ)
    (ρ : G →* GL (Fin n) R) (hρ : Continuous fun g ↦ (ρ g).val) :
    ofGLRep (twistMatrixRep χ ρ) ((Units.continuous_val.comp hχ).smul hρ) =
      (ofGLRep ρ hρ).twist χ hχ := ext fun g ↦ PaperLib.charpolyRev_twistMatrixRep χ ρ g
/-- **Dual / contragredient** $P^\vee$ defined by $P^\vee_g(X) = P_{g^{-1}}(X)$. -/
@[expose] def dual [IsTopologicalGroup G] {n : ℕ} (P : ContinuousCharPolyLaw G R n) :
    ContinuousCharPolyLaw G R n where
  charPoly g := P.charPoly g⁻¹; natDegree_le g := P.natDegree_le g⁻¹
  coeff_zero g := P.coeff_zero g⁻¹; charPoly_one := by rw [inv_one, P.charPoly_one]
  charPoly_mul_comm g h := by rw [_root_.mul_inv_rev, P.charPoly_mul_comm, ← _root_.mul_inv_rev]
  det_mul g h := by rw [_root_.mul_inv_rev, P.det_mul, mul_comm]
  continuous_coeff k := (P.continuous_coeff k).comp continuous_inv
/-- Involutivity and compatibility of `dual` with `directSum` and `twist`. -/
theorem dual_properties [IsTopologicalGroup G] [IsTopologicalRing R] {n n₁ n₂ : ℕ}
    (P : ContinuousCharPolyLaw G R n) (P₁ : ContinuousCharPolyLaw G R n₁)
    (P₂ : ContinuousCharPolyLaw G R n₂) (χ : G →* Rˣ) (hχ : Continuous χ) :
    P.dual.dual = P ∧ (P₁.directSum P₂).dual = P₁.dual.directSum P₂.dual ∧
      (P.twist χ hχ).dual = P.dual.twist χ⁻¹ (continuous_inv.comp hχ) :=
  ⟨ext fun g ↦ by change P.charPoly g⁻¹⁻¹ = P.charPoly g; rw [inv_inv], ext fun _ ↦ rfl,
    ext fun g ↦ by
      change (P.charPoly g⁻¹).comp (C (χ g⁻¹ : R) * X) =
        (P.charPoly g⁻¹).comp (C ((χ⁻¹ g : Rˣ) : R) * X); rw [map_inv, MonoidHom.inv_apply]⟩
/-- **Reciprocal Polynomial Identity for Contragredient Laws**:
`(ofGLRep ρ hρ).dual.charPoly g = C (u⁻¹) * ((ofGLRep ρ hρ).charPoly g).reflect n`
for $u = (-1)^n \det(\rho(g))$. -/
theorem ofGLRep_dual_eq_reciprocal [IsTopologicalGroup G] [IsTopologicalRing R] {n : ℕ}
    (ρ : G →* GL (Fin n) R) (hρ : Continuous fun g ↦ (ρ g).val) (g : G) :
    let u : Rˣ := (-1 : Rˣ) ^ n * (ofGLRep ρ hρ).detChar g
    (ofGLRep ρ hρ).dual.charPoly g =
      C ((u⁻¹ : Rˣ) : R) * ((ofGLRep ρ hρ).charPoly g).reflect n := by
  intro u; let M := ρ g; let MX : GL (Fin n) R[X] := Matrix.GeneralLinearGroup.map C M
  have hdet := congrArg Matrix.det (show MX.val * (1 - (X : R[X]) • (MX⁻¹).val) =
    MX.val - (X : R[X]) • 1 by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Units.mul_inv])
  rw [Matrix.det_mul, show MX.val.det = C M.val.det by simpa [MX] using (RingHom.map_det C _).symm,
    show (1 - (X : R[X]) • (MX⁻¹).val).det = (M⁻¹).val.charpolyRev from rfl,
    show (MX.val - (X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])).det =
      (-1 : R[X]) ^ n * M.val.charpoly by
        rw [show MX.val - (X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) =
          -(Matrix.scalar (Fin n) X - M.val.map C) by
            ext i j; by_cases hij : i = j <;> simp [MX, hij], Matrix.det_neg, Fintype.card_fin]
        rfl] at hdet
  have hu : (u : R) = (-1 : R) ^ n * M.val.det := by
    simp only [u, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    exact congrArg ((-1 : R) ^ n * ·) ((ofGLRep_trace_det_toPseudorep ρ hρ).2.1 g)
  have hmul := congrArg (C ((u⁻¹ : Rˣ) : R) * ·)
    (show C (u : R) * (M⁻¹).val.charpolyRev = M.val.charpolyRev.reflect n by
      rw [hu, map_mul, map_pow, map_neg, map_one, mul_assoc, hdet, ← mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_mul, PaperLib.reflect_charpolyRev_matrix])
  rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul
  simpa only [dual, ofGLRep, M, map_inv] using hmul
/-- **Outer / CM conjugation** $P^\tau(g) := P(\tau(g))$. -/
@[expose] def conj {n : ℕ} (τ : G →* G) (hτ : Continuous τ) (P : ContinuousCharPolyLaw G R n) :
    ContinuousCharPolyLaw G R n where
  charPoly g := P.charPoly (τ g); natDegree_le g := P.natDegree_le (τ g)
  coeff_zero g := P.coeff_zero (τ g); charPoly_one := by rw [map_one, P.charPoly_one]
  charPoly_mul_comm g h := by rw [map_mul, map_mul, P.charPoly_mul_comm]
  det_mul g h := by rw [map_mul, P.det_mul]
  continuous_coeff k := (P.continuous_coeff k).comp hτ
/-- `ofGLRep` commutes with outer conjugation `ρ.comp τ`. -/
theorem ofGLRep_conj [IsTopologicalRing R] {n : ℕ} (τ : G →* G) (hτ : Continuous τ)
    (ρ : G →* GL (Fin n) R) (hρ : Continuous fun g ↦ (ρ g).val) :
    ofGLRep (ρ.comp τ) (hρ.comp hτ) = (ofGLRep ρ hρ).conj τ hτ := ext fun _ ↦ rfl
/-- Polarization predicate $P^\tau = P^\vee \otimes \mu$ on `ContinuousCharPolyLaw`. -/
@[expose] def IsPolarized [IsTopologicalGroup G] [ContinuousMul R] {n : ℕ}
    (τ : G →* G) (hτ : Continuous τ) (μ : G →* Rˣ) (hμ : Continuous μ)
    (P : ContinuousCharPolyLaw G R n) : Prop := P.conj τ hτ = P.dual.twist μ hμ
/-- Polarization stability under direct sums and character twists. -/
theorem isPolarized_directSum_and_twist [IsTopologicalGroup G] [IsTopologicalRing R] {n₁ n₂ : ℕ}
    {τ : G →* G} {hτ : Continuous τ} {μ χ : G →* Rˣ} {hμ : Continuous μ} {hχ : Continuous χ}
    {P₁ : ContinuousCharPolyLaw G R n₁} {P₂ : ContinuousCharPolyLaw G R n₂}
    (h₁ : P₁.IsPolarized τ hτ μ hμ) (h₂ : P₂.IsPolarized τ hτ μ hμ) :
    (P₁.directSum P₂).IsPolarized τ hτ μ hμ ∧
      (P₁.twist χ hχ).IsPolarized τ hτ (μ * (χ * χ.comp τ)) (hμ.mul (hχ.mul (hχ.comp hτ))) := by
  refine ⟨ext fun g ↦ ?_, ext fun g ↦ ?_⟩
  · change P₁.charPoly (τ g) * P₂.charPoly (τ g) =
      (P₁.charPoly g⁻¹ * P₂.charPoly g⁻¹).comp (C (μ g : R) * X)
    rw [Polynomial.mul_comp]
    exact congrArg₂ (· * ·) (congrArg (·.charPoly g) h₁) (congrArg (·.charPoly g) h₂)
  · have hL : P₁.charPoly (τ g) = (P₁.charPoly g⁻¹).comp (C (μ g : R) * X) :=
      congrArg (fun L ↦ L.charPoly g) h₁
    change (P₁.charPoly (τ g)).comp (C (χ (τ g) : R) * X) =
      ((P₁.charPoly g⁻¹).comp (C (χ g⁻¹ : R) * X)).comp (C ((μ * (χ * χ.comp τ)) g : R) * X)
    rw [hL, Polynomial.comp_assoc, Polynomial.comp_assoc]; congr 1
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul]
    congr 2; simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul, map_inv]
    linear_combination -((μ g : R) * (χ (τ g) : R)) * Units.inv_mul (χ g)
end ContinuousCharPolyLaw

section SemisimplePolarization
variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
private lemma isSemisimple_conjRep_of_surjective {τ : G →* G} (hτ : Function.Surjective τ)
    {ρ : Representation K G V} (hss : ρ.IsSemisimpleRepresentation) :
    (conjRep τ ρ).IsSemisimpleRepresentation := by
  have _ := hss; exact (OrderIso.complementedLattice_iff
    { toFun W := ⟨W.toSubmodule, fun g _ hv ↦ W.2 (τ g) hv⟩
      invFun W := ⟨W.toSubmodule, fun g _ hv ↦ by obtain ⟨x, rfl⟩ := hτ g; exact W.2 x hv⟩
      left_inv _ := Subrepresentation.ext rfl, right_inv _ := Subrepresentation.ext rfl,
      map_rel_iff' := Iff.rfl }).mp inferInstance
private lemma isSemisimple_dual_of_fd [FiniteDimensional K V] {ρ : Representation K G V}
    (hss : ρ.IsSemisimpleRepresentation) : ρ.dual.IsSemisimpleRepresentation := by
  have _ := hss; exact (OrderIso.complementedLattice_iff
    { toFun := fun W : (Subrepresentation ρ)ᵒᵈ ↦
        ⟨(OrderDual.ofDual W).toSubmodule.dualAnnihilator, fun g φ hφ ↦
          (Submodule.mem_dualAnnihilator _).mpr fun v hv ↦ (Submodule.mem_dualAnnihilator φ).mp hφ
            (ρ g⁻¹ v) ((OrderDual.ofDual W).apply_mem_toSubmodule g⁻¹ hv)⟩
      invFun := fun Φ : Subrepresentation ρ.dual ↦ OrderDual.toDual
        ⟨Φ.toSubmodule.dualCoannihilator, fun g v hv ↦ (Submodule.mem_dualCoannihilator _).mpr
          fun φ hφ ↦ by simpa [Representation.dual_apply, Module.Dual.transpose_apply] using
            (Submodule.mem_dualCoannihilator v).mp hv (ρ.dual g⁻¹ φ) (Φ.2 g⁻¹ hφ)⟩
      left_inv _ := Subrepresentation.ext Subspace.dualAnnihilator_dualCoannihilator_eq,
      right_inv _ := Subrepresentation.ext Subspace.dualCoannihilator_dualAnnihilator_eq,
      map_rel_iff' := Subspace.dualAnnihilator_le_dualAnnihilator_iff }).mp inferInstance
private lemma isSemisimple_charTwist_iff (μ : G →* Kˣ) (ρ : Representation K G V) :
    (ConjugateDual.charTwist μ ρ).IsSemisimpleRepresentation ↔
      ρ.IsSemisimpleRepresentation := by
  rw [show ConjugateDual.charTwist μ ρ = Representation.charTwist μ ρ by
    ext g v; simp]
  exact OrderIso.complementedLattice_iff (Representation.subrepresentationCharTwistOrderIso μ ρ)
/-- **Polarized Law vs Semisimple Conjugate-Self-Duality Equivalence**: over a characteristic-zero
topological field `K`, for continuous semisimple `ρ` and surjective continuous `τ`,
$P_\rho^\tau = P_\rho^\vee \otimes \mu \iff \rho^\tau \cong \rho^\vee \otimes \mu$. -/
theorem isPolarized_ofGLRep_iff_isConjugateSelfDualWith [TopologicalSpace G] [IsTopologicalGroup G]
    [CharZero K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ} {τ : G →* G}
    (hτ : Continuous τ) (hτs : Function.Surjective τ) {μ : G →* Kˣ} (hμ : Continuous μ)
    {ρ : G →* GL (Fin n) K} (hρ : Continuous fun g ↦ (ρ g).val)
    (hss : (matrixToLinRep ρ).IsSemisimpleRepresentation) :
    (ContinuousCharPolyLaw.ofGLRep ρ hρ).IsPolarized τ hτ μ hμ ↔
      IsConjugateSelfDualWith τ μ (matrixToLinRep ρ) := by
  constructor
  · intro hpol; have _ := isSemisimple_conjRep_of_surjective hτs hss
    have _ : (ConjugateDual.charTwist μ
        (matrixToLinRep ρ).dual).IsSemisimpleRepresentation :=
      (isSemisimple_charTwist_iff μ _).mpr (isSemisimple_dual_of_fd hss)
    refine ⟨(Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _
      (funext fun g ↦ ?_)).some⟩
    have htr := congrArg (fun L : ContinuousCharPolyLaw G K n ↦ L.traceFun g) hpol
    rw [ContinuousCharPolyLaw.traceFun, ContinuousCharPolyLaw.conj,
      ((ContinuousCharPolyLaw.ofGLRep ρ hρ).dual.twist_trace_det μ hμ).1 g] at htr
    change LinearMap.trace K (Fin n → K) (matrixToLinRep ρ (τ g)) =
      LinearMap.trace K (Module.Dual K (Fin n → K)) ((μ g : K) • (matrixToLinRep ρ).dual g)
    rw [trace_matrixToLinRep, map_smul, smul_eq_mul, Representation.dual_apply,
      LinearMap.trace_transpose', trace_matrixToLinRep]
    have hof := (ContinuousCharPolyLaw.ofGLRep_trace_det_toPseudorep ρ hρ).1
    simpa only [ContinuousCharPolyLaw.dual, ContinuousCharPolyLaw.traceFun, ← hof (τ g),
      ← hof g⁻¹] using htr
  · rintro ⟨e⟩; refine ContinuousCharPolyLaw.ext fun g ↦ ?_
    let χdual := ConjugateDual.charTwist μ (matrixToLinRep ρ).dual
    have hproj := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id K)
      (θ' := RingHom.id K) e.toLinearEquiv
      (show ∀ v, χdual g (e.toLinearEquiv v) = e.toLinearEquiv ((conjRep τ (matrixToLinRep ρ) g) v)
        from fun v ↦ by simpa [χdual] using (LinearMap.congr_fun (e.isIntertwining' g) v).symm)
    rw [Polynomial.map_id, conjRep_apply,
      (PaperLib.projectiveCharpolyRev_matrixToLinRep_bridge ρ (τ g)).1] at hproj
    let b := Pi.basisFun K (Fin n)
    have hmat : LinearMap.toMatrix b.dualBasis b.dualBasis (χdual g) = (μ g : K) • (ρ g⁻¹).valᵀ :=
      Matrix.ext fun i j ↦ by
        simp [b, χdual, LinearMap.toMatrix_apply, Representation.dual_apply,
          Module.Dual.transpose_apply, matrixToLinRep_apply, Matrix.mulVec_single]
    refine hproj.symm.trans ?_
    rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b.dualBasis, hmat]
    change ((μ g : K) • (ρ g⁻¹).valᵀ).charpolyRev = ((ρ g⁻¹).val.charpolyRev).comp (C (μ g : K) * X)
    rw [← Matrix.charpolyRev_transpose (ρ g⁻¹).val, PaperLib.GaloisRep.charpolyRev_comp,
      Matrix.charpolyRev]
    congr 1; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_mul]; rw [mul_left_comm, mul_assoc]
end SemisimplePolarization

/-- Continuity of `algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)`. -/
theorem continuous_padicInt_to_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) :=
  (AddMonoidHomClass.isometry_of_norm _ fun x ↦
    (congrArg norm (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ) x)).trans
      (PadicAlgCl.norm_extends ℓ (x : ℚ_[ℓ]))).continuous
/-- **CM Tate-Twist Specialization (`P^c = P^∨(m) ↔ ρ^c ≅ ρ^∨(m)`)** (in particular $m = 1 - n$). -/
theorem isPolarized_ofGLRep_tateTwist_iff {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (m : ℤ)
    {ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hρ : Continuous fun σ ↦ (ρ σ).val) (hss : (matrixToLinRep ρ).IsSemisimpleRepresentation) :
    let cmEquiv := TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv
    let μ := TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m
    (ContinuousCharPolyLaw.ofGLRep ρ hρ).IsPolarized cmEquiv.toMonoidHom cmEquiv.continuous μ
        (TauCeti.continuous_cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ)
          (continuous_padicInt_to_padicAlgCl ℓ) m) ↔
      Nonempty ((matrixToLinRep (ρ.comp cmEquiv.toMonoidHom)).Equiv
        (Representation.tateTwist ℓ m (matrixToLinRep ρ).dual)) := by
  intro cmEquiv μ
  rw [isPolarized_ofGLRep_iff_isConjugateSelfDualWith cmEquiv.continuous cmEquiv.surjective
    (TauCeti.continuous_cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ)
      (continuous_padicInt_to_padicAlgCl ℓ) m) hρ hss, isConjugateSelfDualWith_iff,
    show ConjugateDual.charTwist μ (matrixToLinRep ρ).dual =
      Representation.tateTwist ℓ m (matrixToLinRep ρ).dual from
        MonoidHom.ext fun g ↦ LinearMap.ext fun f ↦ LinearMap.ext fun v ↦ by simp [μ]]; rfl
end AlgebraicOperationsAndPolarization

/-! ### 3. Taylor--Rouquier--Chenevier Semisimple Matrix Reconstruction -/
section TaylorRouquierChenevierReconstruction
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private def repAlgHom {G R : Type*} [Monoid G] [CommRing R] {n : ℕ} (ρ : G →* GL (Fin n) R) :
    MonoidAlgebra R G →ₐ[R] Matrix (Fin n) (Fin n) R :=
  MonoidAlgebra.lift R (Matrix (Fin n) (Fin n) R) G ((Units.coeHom _).comp ρ)
private lemma glMonoidAlgebraPseudorep_trace_eq {G R : Type*} [Monoid G] [CommRing R] {n : ℕ}
    (ρ : G →* GL (Fin n) R) (a : MonoidAlgebra R G) :
    (glMonoidAlgebraPseudorep ρ).trace a = (repAlgHom ρ a).trace := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx hy => simp [hx, hy]
  | single g r =>
    rw [glMonoidAlgebraPseudorep_trace_single, repAlgHom, MonoidAlgebra.lift_single,
      Matrix.trace_smul, smul_eq_mul]; rfl
/-- Universal characteristic-zero Newton recurrence coefficient $c_r(T, a)$. -/
@[expose] def newtonCoeff (T : Pseudorep K A) (a : A) : ℕ → K
  | 0 => 1
  | k + 1 => -(((k + 1 : ℕ) : K))⁻¹ *
      ∑ j ∈ Finset.range (k + 1), newtonCoeff T a (k - j) * T.trace (a ^ (j + 1))
/-- Base case `newtonCoeff T a 0 = 1`. -/
@[simp] theorem newtonCoeff_zero (T : Pseudorep K A) (a : A) : newtonCoeff T a 0 = 1 := by
  rw [newtonCoeff]
/-- Inductive recurrence for `newtonCoeff T a (r + 1)`. -/
theorem newtonCoeff_succ (T : Pseudorep K A) (a : A) (r : ℕ) :
    newtonCoeff T a (r + 1) = -(((r + 1 : ℕ) : K))⁻¹ *
      ∑ j ∈ Finset.range (r + 1), newtonCoeff T a (r - j) * T.trace (a ^ (j + 1)) := by
  rw [newtonCoeff]
private lemma newtonCoeff_repAlgHom {G : Type*} [Monoid G] [CharZero K] {n : ℕ}
    (ρ : G →* GL (Fin n) K) (a : MonoidAlgebra K G) (r : ℕ) :
    newtonCoeff (glMonoidAlgebraPseudorep ρ) a r = (repAlgHom ρ a).charpolyRev.coeff r := by
  induction r using Nat.strong_induction_on with | ind r ih => cases r with
    | zero => rw [newtonCoeff_zero, Matrix.coeff_charpolyRev_zero]
    | succ k =>
      rw [newtonCoeff_succ, show ∑ j ∈ Finset.range (k + 1), newtonCoeff (glMonoidAlgebraPseudorep
          ρ) a (k - j) * (glMonoidAlgebraPseudorep ρ).trace (a ^ (j + 1)) =
          ∑ j ∈ Finset.range (k + 1), (repAlgHom ρ a).charpolyRev.coeff (k + 1 - (j + 1)) *
            (repAlgHom ρ a ^ (j + 1)).trace from Finset.sum_congr rfl fun j _ ↦ by
        rw [ih (k - j) (by omega), Nat.succ_sub_succ, glMonoidAlgebraPseudorep_trace_eq, map_pow],
        neg_mul, ← mul_neg, ← Matrix.mul_coeff_charpolyRev_eq_neg_sum (repAlgHom ρ a),
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
/-- On group elements, `newtonCoeff (glMonoidAlgebraPseudorep ρ)` recovers `(ρ g).charpolyRev`. -/
theorem newtonCoeff_glMonoidAlgebraPseudorep {G : Type*} [Monoid G] [CharZero K] {n : ℕ}
    (ρ : G →* GL (Fin n) K) (g : G) (r : ℕ) :
    newtonCoeff (glMonoidAlgebraPseudorep ρ) (MonoidAlgebra.single g 1) r =
      (ρ g).val.charpolyRev.coeff r := by rw [newtonCoeff_repAlgHom]; congr 1; simp [repAlgHom]
/-- **Taylor--Chenevier Determinant Trace-Law Predicate** on `T : Pseudorep K A`. -/
@[expose] def IsTaylorDeterminantTrace (T : Pseudorep K A) : Prop :=
  (∀ a : A, ∀ r : ℕ, T.dim < r → newtonCoeff T a r = 0) ∧
    (∀ u v : Fin (T.dim * T.dim + 1) → A, (Matrix.of fun i j ↦ T.trace (u i * v j)).det = 0)
/-- Every matrix representation $\rho : G \to \mathrm{GL}_n(K)$ satisfies
`IsTaylorDeterminantTrace`. -/
theorem isTaylorDeterminantTrace_glMonoidAlgebraPseudorep {G : Type*} [Monoid G] [CharZero K]
    {n : ℕ} (ρ : G →* GL (Fin n) K) : IsTaylorDeterminantTrace (glMonoidAlgebraPseudorep ρ) := by
  refine ⟨fun a r hr ↦ ?_, fun u v ↦ ?_⟩
  · rw [glMonoidAlgebraPseudorep_dim] at hr; rw [newtonCoeff_repAlgHom]
    exact Matrix.coeff_charpolyRev_eq_zero _ (by simpa [Fintype.card_fin] using hr)
  · generalize hdim : (glMonoidAlgebraPseudorep ρ).dim = m at u v ⊢
    obtain rfl : m = n := hdim.symm.trans (glMonoidAlgebraPseudorep_dim ρ)
    let U : Fin (m * m + 1) → (Fin m × Fin m → K) := fun i p ↦ repAlgHom ρ (u i) p.1 p.2
    obtain ⟨c, hc_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp fun hli ↦ not_le_of_gt
      (show Module.finrank K (Fin m × Fin m → K) < Fintype.card (Fin (m * m + 1)) by simp)
      hli.fintype_card_le_finrank
    let M : Matrix (Fin (m * m + 1)) (Fin (m * m + 1)) K :=
      Matrix.of fun i j ↦ (glMonoidAlgebraPseudorep ρ).trace (u i * v j)
    have hvec : M.vecMul c = 0 := by
      ext j; rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
      simp_rw [show ∀ i, M i j = ∑ p : Fin m × Fin m, U i p * repAlgHom ρ (v j) p.2 p.1 from
        fun i ↦ by
          dsimp only [M]; rw [Matrix.of_apply, glMonoidAlgebraPseudorep_trace_eq, map_mul,
            Matrix.trace, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply, U], Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hp : ∑ i, c i * U i p = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc_sum p
      rw [show ∑ i, c i * (U i p * repAlgHom ρ (v j) p.2 p.1) =
          (∑ i, c i * U i p) * repAlgHom ρ (v j) p.2 p.1 by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hp, zero_mul]
    by_contra hdet
    exact hi₀ <| congrFun (show c = 0 by rw [← Matrix.vecMul_one c,
      ← Matrix.mul_nonsing_inv M (Ne.isUnit hdet), ← Matrix.vecMul_vecMul, hvec,
      Matrix.zero_vecMul]) i₀
section TendstoDetTrace
variable {G : Type*} [Monoid G] [TopologicalSpace K] [IsTopologicalRing K]
private lemma tendsto_pseudorep_trace_of_single (T_m : ℕ → Pseudorep K (MonoidAlgebra K G))
    (T : Pseudorep K (MonoidAlgebra K G)) (htend : ∀ g, Tendsto
      (fun m ↦ (T_m m).trace (.single g 1)) atTop (nhds (T.trace (.single g 1)))) (a) :
    Tendsto (fun m ↦ (T_m m).trace a) atTop (nhds (T.trace a)) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [tendsto_const_nhds] | add _ _ hx hy => simpa only [map_add] using hx.add hy
  | single g r =>
    simp_rw [show ∀ P : Pseudorep K (MonoidAlgebra K G), P.trace (.single g r) =
      r * P.trace (.single g 1) from fun P ↦ by rw [show MonoidAlgebra.single g r =
        r • MonoidAlgebra.single g (1 : K) by simp [MonoidAlgebra.smul_single], map_smul,
        smul_eq_mul]]
    exact tendsto_const_nhds.mul (htend g)
private lemma tendsto_newtonCoeff_of_single (T_m : ℕ → Pseudorep K (MonoidAlgebra K G))
    (T : Pseudorep K (MonoidAlgebra K G)) (htend : ∀ g, Tendsto
      (fun m ↦ (T_m m).trace (.single g 1)) atTop (nhds (T.trace (.single g 1)))) (a) (r : ℕ) :
    Tendsto (fun m ↦ newtonCoeff (T_m m) a r) atTop (nhds (newtonCoeff T a r)) := by
  induction r using Nat.strong_induction_on with | ind r ih => cases r with
    | zero => simp only [newtonCoeff_zero]; exact tendsto_const_nhds
    | succ k => simp_rw [newtonCoeff_succ]; exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j
        _ ↦ (ih (k - j) (by omega)).mul (tendsto_pseudorep_trace_of_single T_m T htend _))
/-- **Pointwise Limit Stability of `IsTaylorDeterminantTrace`** in any Hausdorff topological field.
-/
theorem isTaylorDeterminantTrace_of_tendsto [T2Space K] {n : ℕ}
    (T_m : ℕ → Pseudorep K (MonoidAlgebra K G)) (T : Pseudorep K (MonoidAlgebra K G))
    (hdim_m : ∀ m, (T_m m).dim = n) (hdim : T.dim = n)
    (hdet_m : ∀ m, IsTaylorDeterminantTrace (T_m m)) (htend : ∀ g, Tendsto
      (fun m ↦ (T_m m).trace (.single g 1)) atTop (nhds (T.trace (.single g 1)))) :
    IsTaylorDeterminantTrace T := by
  refine ⟨fun a r hr ↦ ?_, fun u v ↦ ?_⟩
  · have hlim := tendsto_newtonCoeff_of_single T_m T htend a r
    simp_rw [show ∀ m, newtonCoeff (T_m m) a r = 0 from fun m ↦ (hdet_m m).1 a r (by
      rw [hdim_m m, ← hdim]; exact hr)] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · have hzero : ∀ m, (Matrix.of fun i j : Fin (T.dim * T.dim + 1) ↦
        (T_m m).trace (u i * v j)).det = 0 := fun m ↦ by
      let e := finCongr (show T.dim * T.dim + 1 = (T_m m).dim * (T_m m).dim + 1 by
        rw [hdim, hdim_m m])
      have hdet := (hdet_m m).2 (u ∘ e.symm) (v ∘ e.symm)
      rwa [show (Matrix.of fun i j ↦ (T_m m).trace ((u ∘ e.symm) i * (v ∘ e.symm) j)) =
          Matrix.reindex e e (Matrix.of fun i j ↦ (T_m m).trace (u i * v j)) from rfl,
        Matrix.det_reindex_self] at hdet
    have hlim : Tendsto (fun m ↦ (Matrix.of fun i j : Fin (T.dim * T.dim + 1) ↦
        (T_m m).trace (u i * v j)).det) atTop
        (nhds (Matrix.of fun i j ↦ T.trace (u i * v j)).det) :=
      (continuous_id.matrix_det.tendsto _).comp <| tendsto_pi_nhds.mpr fun i ↦
        tendsto_pi_nhds.mpr fun j ↦ tendsto_pseudorep_trace_of_single T_m T htend (u i * v j)
    simp_rw [hzero] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
end TendstoDetTrace
/-- **Finite-Dimensionality of the Faithful Quotient $A / \ker(T)$** under
`IsTaylorDeterminantTrace T`. -/
theorem finiteDimensional_kerQuotient_of_isTaylorDeterminantTrace {T : Pseudorep K A}
    (hT : IsTaylorDeterminantTrace T) : FiniteDimensional K T.KerQuotient := by
  classical
  let N := T.dim * T.dim
  have hnol : ∀ u : Fin (N + 1) → T.KerQuotient, ¬ LinearIndependent K u := fun u hli ↦ by
    let φ : T.KerQuotient →ₗ[K] (Fin (N + 1) → K) :=
      ⟨⟨fun y i ↦ T.quotientPseudorep.trace (u i * y), fun _ _ ↦ by ext i; simp [mul_add]⟩,
        fun _ _ ↦ by ext i; simp⟩
    have hsurj : Function.Surjective φ := by
      by_contra hns
      obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show
        (LinearMap.range φ).dualAnnihilator ≠ ⊥ by
          rw [ne_eq, Submodule.dualAnnihilator_eq_bot_iff]
          exact fun htop ↦ hns (LinearMap.range_eq_top.mp htop))
      let c : Fin (N + 1) → K := fun i ↦ f (Pi.single i 1)
      obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hf_ne <| (Pi.basisFun K (Fin (N + 1))).ext fun i ↦ by simpa [c] using hall i
      refine hi₀ (Fintype.linearIndependent_iff.mp hli c (T.quotientPseudorep_faithful _ fun y ↦ ?_)
        i₀)
      have hfy : f (φ y) = 0 := (Submodule.mem_dualAnnihilator _).mp hf_mem (φ y) ⟨y, rfl⟩
      rw [← (Pi.basisFun K (Fin (N + 1))).sum_repr (φ y), map_sum] at hfy
      simp_rw [map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at hfy
      rw [Finset.sum_mul, map_sum, show ∑ i, T.quotientPseudorep.trace ((c i • u i) * y) =
          ∑ i, φ y i * c i from Finset.sum_congr rfl fun i _ ↦ by
            rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]; rfl, hfy]
    choose v hv using fun j : Fin (N + 1) ↦ hsurj (Pi.single j 1)
    choose a ha using fun i : Fin (N + 1) ↦ T.kerQuotientMk_surjective (u i)
    choose b hb using fun j : Fin (N + 1) ↦ T.kerQuotientMk_surjective (v j)
    have hdet0 := hT.2 a b
    rw [show (Matrix.of fun i j : Fin (N + 1) ↦ T.trace (a i * b j)) = 1 by
      ext i j; rw [Matrix.of_apply, show T.trace (a i * b j) = φ (v j) i by
        change T.trace (a i * b j) = T.quotientPseudorep.trace (u i * v j)
        rw [← ha i, ← hb j, ← map_mul T.kerQuotientMk, T.quotientPseudorep_trace_mk],
        hv j, Pi.single_apply, Matrix.one_apply], Matrix.det_one] at hdet0
    exact one_ne_zero hdet0
  let b := Module.Basis.ofVectorSpace K T.KerQuotient
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex K T.KerQuotient) := by
    by_contra hinf; rw [not_finite_iff_infinite] at hinf
    let emb : Fin (N + 1) ↪ Module.Basis.ofVectorSpaceIndex K T.KerQuotient :=
      Fin.valEmbedding.trans (Infinite.natEmbedding _)
    exact hnol (b ∘ emb) (b.linearIndependent.comp emb emb.injective)
  have _ : Fintype (Module.Basis.ofVectorSpaceIndex K T.KerQuotient) := Fintype.ofFinite _
  exact Module.Finite.of_basis b
private lemma list_prod_eq_fin_prod {α : Type*} [CommMonoid α] (L : List α) :
    L.prod = ∏ i : Fin L.length, L[i] := by
  induction L with | nil => simp | cons a t ih =>
    rw [List.prod_cons, ih]
    exact (Fin.prod_univ_succ fun i : Fin (a :: t).length ↦ (a :: t)[i]).symm
private lemma exists_eigenvalues_power_sum [CharZero K] [IsAlgClosed K] {T : Pseudorep K A}
    (hT : IsTaylorDeterminantTrace T) (a : A) :
    ∃ lam : Fin T.dim → K, ∀ r : ℕ, 1 ≤ r → T.trace (a ^ r) = ∑ j : Fin T.dim, (lam j) ^ r := by
  let n := T.dim; let P : K[X] := ∑ k ∈ Finset.range (n + 1), C (newtonCoeff T a k) * X ^ k
  have hPcoeff : ∀ r, P.coeff r = newtonCoeff T a r := fun r ↦ by
    rw [coeff_sum_range_C_mul_X_pow]; split_ifs with hr
    · rfl
    · exact (hT.1 a r (by omega)).symm
  let Q : K[X] := P.reflect n
  have hQcoeff_n : Q.coeff n = 1 := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, hPcoeff 0,
      newtonCoeff_zero]
  have hQdeg : Q.natDegree = n := le_antisymm (Polynomial.natDegree_reflect_le.trans
      (max_le le_rfl (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ by
        rw [hPcoeff r]; exact hT.1 a r hr)))
    (Polynomial.le_natDegree_of_ne_zero (hQcoeff_n.symm ▸ one_ne_zero))
  let L : List K := Q.roots.toList
  have hLlen : L.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hQdeg]
  let lam : Fin n → K := fun j ↦ L[j.cast hLlen.symm]
  have hPdiag : (Matrix.diagonal lam).charpolyRev = P := by
    have hsp := (IsAlgClosed.splits Q).eq_prod_roots
    rw [show Q.Monic by rw [Polynomial.Monic, Polynomial.leadingCoeff, hQdeg, hQcoeff_n]
      |>.leadingCoeff, map_one, one_mul, ← Multiset.coe_toList Q.roots, Multiset.map_coe,
      Multiset.prod_coe, list_prod_eq_fin_prod] at hsp
    have hQprod : Q = ∏ j : Fin n, (X - C (lam j)) := hsp.trans
      (Fintype.prod_equiv (finCongr ((List.length_map _).trans hLlen)) _ _ fun _ ↦ by simp [lam, L])
    rw [← PaperLib.reflect_eulerInvPoly, PaperLib.eulerInvPoly_eq_charpolyRev_diagonal] at hQprod
    have href := congrArg (Polynomial.reflect n) hQprod
    rw [Polynomial.reflect_reflect, Polynomial.reflect_reflect] at href; exact href.symm
  refine ⟨lam, fun r hr ↦ ?_⟩
  induction r using Nat.strong_induction_on with | ind r ih =>
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hN1 : ((k + 1 : ℕ) : K) * newtonCoeff T a (k + 1) =
        -∑ j ∈ Finset.range (k + 1), newtonCoeff T a (k - j) * T.trace (a ^ (j + 1)) := by
      rw [newtonCoeff_succ, neg_mul, mul_neg,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
    have hN2 := Matrix.mul_coeff_charpolyRev_eq_neg_sum (Matrix.diagonal lam) (k + 1)
    rw [hPdiag] at hN2; simp_rw [hPcoeff] at hN2
    rw [Finset.sum_range_succ, Nat.sub_self, newtonCoeff_zero, one_mul] at hN1 hN2
    have hsub : ∑ j ∈ Finset.range k, newtonCoeff T a (k - j) * T.trace (a ^ (j + 1)) =
        ∑ j ∈ Finset.range k, newtonCoeff T a (k + 1 - (j + 1)) *
          (Matrix.diagonal lam ^ (j + 1)).trace := Finset.sum_congr rfl fun j hj ↦ by
      rw [Nat.succ_sub_succ, ih (j + 1) (by have := Finset.mem_range.mp hj; omega) (Nat.succ_pos j),
        Matrix.diagonal_pow, Matrix.trace_diagonal]; simp_rw [Pi.pow_apply]; rfl
    rw [show T.trace (a ^ (k + 1)) = (Matrix.diagonal lam ^ (k + 1)).trace by
      linear_combination hN1 - hN2 - hsub, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp_rw [Pi.pow_apply]; rfl
private lemma eval_eq_zero_of_sum_pow_mul_eval_eq_zero [CharZero K] {n : ℕ} (lam : Fin n → K)
    (P : K[X]) (hzero : ∀ d : ℕ, ∑ j : Fin n, (lam j) ^ d * P.eval (lam j) = 0) (j₀ : Fin n) :
    P.eval (lam j₀) = 0 := by
  classical
  by_contra hP0
  let S : Finset K := (Finset.univ.image lam).erase (lam j₀); let g : K[X] := ∏ μ ∈ S, (X - C μ)
  have hsum : ∑ j : Fin n, (g * P).eval (lam j) = 0 := by
    simp_rw [show ∀ x : K, (g * P).eval x =
        ∑ d ∈ Finset.range (g.natDegree + 1), g.coeff d * (x ^ d * P.eval x) from fun x ↦ by
      rw [Polynomial.eval_mul, g.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun d _ ↦ by rw [← Finset.mul_sum, hzero d, mul_zero]
  have hne : (g * P).eval (lam j₀) ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_prod]; exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr
      fun μ hμ ↦ by simpa [sub_ne_zero] using (Finset.ne_of_mem_erase hμ).symm) hP0
  have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ lam j = lam j₀),
      (g * P).eval (lam j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have hmem : lam j ∈ S := Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hj).2, Finset.mem_image_of_mem lam (Finset.mem_univ j)⟩
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero hmem (by simp), zero_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ lam j = lam j₀),
    hrest, add_zero, Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ lam j = lam j₀).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hne hsum
/-- **Semisimplicity of the Faithful Quotient $A / \ker(T)$** over an algebraically closed
characteristic-zero field `K`. -/
theorem isSemisimpleRing_kerQuotient_of_isTaylorDeterminantTrace [CharZero K] [IsAlgClosed K]
    {T : Pseudorep K A} (hT : IsTaylorDeterminantTrace T) : IsSemisimpleRing T.KerQuotient := by
  have _ := finiteDimensional_kerQuotient_of_isTaylorDeterminantTrace hT
  have _ : IsArtinianRing T.KerQuotient := IsArtinianRing.of_finite K T.KerQuotient
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx; rw [Submodule.mem_bot]; refine T.quotientPseudorep_faithful x fun y ↦ ?_
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson T.KerQuotient
  have hnil : (x * y) ^ (m + 1) = 0 := by
    have hp : (x * y) ^ m ∈ (Ring.jacobson T.KerQuotient) ^ m :=
      Ideal.pow_mem_pow (Ideal.mul_mem_right y _ hx) m
    rw [hm, Ideal.zero_eq_bot, Ideal.mem_bot] at hp; rw [pow_succ, hp, zero_mul]
  obtain ⟨a, ha⟩ := T.kerQuotientMk_surjective (x * y)
  obtain ⟨lam, hlam⟩ := exists_eigenvalues_power_sum hT a
  have hall0 : ∀ j : Fin T.dim, lam j = 0 := fun j ↦ by
    simpa using eval_eq_zero_of_sum_pow_mul_eval_eq_zero lam (X ^ (m + 1)) (fun d ↦ by
      simp_rw [Polynomial.eval_pow, Polynomial.eval_X, ← pow_add, ← hlam (d + (m + 1)) (by omega)]
      exact T.trace_eq_zero_of_mem_ker ((T.kerQuotientMk_eq_zero_iff _).mp (by
        rw [map_pow, ha, pow_add, hnil, mul_zero]))) j
  rw [← ha, T.quotientPseudorep_trace_mk, ← pow_one a, hlam 1 le_rfl]; simp [hall0]
private lemma central_linearMap_matrix_eq_smul_trace {d : ℕ} [NeZero d]
    (τ : Matrix (Fin d) (Fin d) K →ₗ[K] K) (hcomm : ∀ M N, τ (M * N) = τ (N * M))
    (M : Matrix (Fin d) (Fin d) K) :
    τ M = τ (Matrix.single (0 : Fin d) (0 : Fin d) (1 : K)) * M.trace := by
  have hoff : ∀ a b : Fin d, a ≠ b → τ (Matrix.single a b (1 : K)) = 0 := fun a b hab ↦ by
    rw [show Matrix.single a b (1 : K) = Matrix.single a a (1 : K) * Matrix.single a b (1 : K) by
      rw [Matrix.single_mul_single_same, mul_one], hcomm,
      show Matrix.single a b (1 : K) * Matrix.single a a (1 : K) = 0 by simp [hab.symm], map_zero]
  have hdiag : ∀ a : Fin d, τ (Matrix.single a a (1 : K)) = τ (Matrix.single 0 0 (1 : K)) :=
    fun a ↦ by rw [show Matrix.single a a (1 : K) = Matrix.single a 0 1 * Matrix.single 0 a 1 by
      rw [Matrix.single_mul_single_same, mul_one], hcomm, Matrix.single_mul_single_same, mul_one]
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  rw [map_sum]; simp_rw [show ∀ a : Fin d, τ (∑ b : Fin d, Matrix.single a b (M a b)) =
      τ (Matrix.single 0 0 (1 : K)) * M a a from fun a ↦ by
    rw [map_sum, Finset.sum_eq_single a]
    · rw [show Matrix.single a a (M a a) = M a a • Matrix.single a a (1 : K) by
        simp [Matrix.smul_single], map_smul, smul_eq_mul, hdiag a, mul_comm]
    · intro b _ hba; rw [show Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : K) by
        simp [Matrix.smul_single], map_smul, hoff a b hba.symm, smul_zero]
    · simp, ← Finset.mul_sum]; rfl
/-- **Taylor--Rouquier--Chenevier Semisimple Matrix Reconstruction Theorem**:
every continuous `T : Pseudorep K (MonoidAlgebra K G)` satisfying `IsTaylorDeterminantTrace T`
over an algebraically closed characteristic-zero topological field `K` lifts to a continuous
semisimple representation `ρ : G →* GL (Fin T.dim) K` with `glMonoidAlgebraPseudorep ρ = T` and
reversed characteristic polynomial $\sum_{k=0}^n c_k(T, [g]) X^k$, unique up to equivalence. -/
theorem exists_semisimple_glRep_of_isTaylorDeterminantTrace {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CharZero K] [IsAlgClosed K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (T : Pseudorep K (MonoidAlgebra K G)) (hT : IsTaylorDeterminantTrace T)
    (hcont : Continuous fun g : G ↦ T.trace (MonoidAlgebra.single g 1)) :
    ∃ ρ : G →* GL (Fin T.dim) K,
      Continuous (fun g ↦ (ρ g).val) ∧ (matrixToLinRep ρ).IsSemisimpleRepresentation ∧
      glMonoidAlgebraPseudorep ρ = T ∧
      (∀ g : G, (ρ g).val.charpolyRev =
        ∑ k ∈ Finset.range (T.dim + 1), C (newtonCoeff T (MonoidAlgebra.single g 1) k) * X ^ k) ∧
      (∀ ρ' : G →* GL (Fin T.dim) K, (matrixToLinRep ρ').IsSemisimpleRepresentation →
        glMonoidAlgebraPseudorep ρ' = T →
        Nonempty ((matrixToLinRep ρ).Equiv (matrixToLinRep ρ'))) := by
  classical
  have _ := finiteDimensional_kerQuotient_of_isTaylorDeterminantTrace hT
  have _ := isSemisimpleRing_kerQuotient_of_isTaylorDeterminantTrace hT
  obtain ⟨r, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K T.KerQuotient
  let _ : ∀ i : Fin r, NeZero (d i) := hd
  let B := ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K
  let τ : B →ₗ[K] K := T.quotientPseudorep.trace.comp e.symm.toLinearMap
  have hτ_comm : ∀ X Y, τ (X * Y) = τ (Y * X) := fun X Y ↦ by
    change T.quotientPseudorep.trace (e.symm (X * Y)) = T.quotientPseudorep.trace (e.symm (Y * X))
    rw [map_mul e.symm, map_mul e.symm, T.quotientPseudorep.trace_mul_comm]
  let c : Fin r → K := fun i ↦ τ (Pi.single i (Matrix.single (0 : Fin (d i)) (0 : Fin (d i)) 1))
  have hpi_mul : ∀ (i : Fin r) (M N : Matrix (Fin (d i)) (Fin (d i)) K),
      Pi.single (M := fun j ↦ Matrix (Fin (d j)) (Fin (d j)) K) i (M * N) =
        Pi.single i M * Pi.single i N := fun i M N ↦ by
    ext j a b; rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hτ_eq : ∀ X : B, τ X = ∑ i : Fin r, c i * (X i).trace := fun X ↦ by
    conv_lhs => rw [show X = ∑ i : Fin r, Pi.single i (X i) by
      ext i a b; rw [Finset.sum_apply, Matrix.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · simp]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ central_linearMap_matrix_eq_smul_trace
      (τ.comp (LinearMap.single K (fun j : Fin r ↦ Matrix (Fin (d j)) (Fin (d j)) K) i))
      (fun M N ↦ by
        change τ (Pi.single i (M * N)) = τ (Pi.single i (N * M)); rw [hpi_mul, hpi_mul, hτ_comm])
      (X i)
  have hm_ex : ∀ i : Fin r, ∃ m : ℕ, c i = (m : K) := fun i ↦ by
    let p_i := e.symm (Pi.single i (Matrix.single (0 : Fin (d i)) (0 : Fin (d i)) 1))
    have hp_idem : p_i * p_i = p_i := by
      dsimp only [p_i]; rw [← map_mul e.symm, ← hpi_mul, Matrix.single_mul_single_same, mul_one]
    have hp_pow : ∀ k, 1 ≤ k → p_i ^ k = p_i := fun k hk ↦ by
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      induction t with | zero => simp | succ s ih => rw [pow_succ, ih (Nat.succ_pos s), hp_idem]
    obtain ⟨a_i, ha_i⟩ := T.kerQuotientMk_surjective p_i
    obtain ⟨lam, hlam⟩ := exists_eigenvalues_power_sum hT a_i
    have h01 : ∀ j, lam j = 0 ∨ lam j = 1 := fun j ↦ by
      have hj := eval_eq_zero_of_sum_pow_mul_eval_eq_zero lam (X * (X - 1)) (fun d ↦ by
        simp_rw [show ∀ j, (lam j) ^ d * (X * (X - 1) : K[X]).eval (lam j) =
            (lam j) ^ (d + 2) - (lam j) ^ (d + 1) from fun j ↦ by simp; ring,
          Finset.sum_sub_distrib, ← hlam (d + 2) (by omega), ← hlam (d + 1) (by omega),
          ← T.quotientPseudorep_trace_mk, map_pow, ha_i, hp_pow (d + 2) (by omega),
          hp_pow (d + 1) (by omega), sub_self]) j
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        mul_eq_zero, sub_eq_zero] at hj; exact hj
    refine ⟨(Finset.univ.filter fun j : Fin T.dim ↦ lam j = 1).card, ?_⟩
    rw [show c i = T.trace a_i from (congrArg _ ha_i.symm).trans (T.quotientPseudorep_trace_mk _),
      ← pow_one a_i, hlam 1 le_rfl]
    simp_rw [pow_one]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin T.dim ↦ lam j = 1),
      Finset.sum_eq_zero fun j hj ↦ (h01 j).resolve_right (Finset.mem_filter.mp hj).2, add_zero,
      Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  choose m hm using hm_ex
  have hsum_dim : ∑ i : Fin r, m i * d i = T.dim := Nat.cast_injective (R := K) <| by
    have h1 : (T.dim : K) = ∑ i : Fin r, c i * ((1 : B) i).trace := by
      rw [← hτ_eq 1]; change (T.dim : K) = T.quotientPseudorep.trace (e.symm 1)
      rw [map_one, T.quotientPseudorep.trace_one, T.quotientPseudorep_dim]
    rw [h1, Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hm i, Pi.one_apply, Matrix.trace_one, Fintype.card_fin, Nat.cast_mul]
  let idx := Σ p : (Σ i : Fin r, Fin (m i)), Fin (d p.1)
  let eIdx : idx ≃ Fin T.dim := Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_sigma, Fintype.sum_sigma]
    simpa [Fintype.card_fin, Finset.sum_const, smul_eq_mul] using hsum_dim
  let blockHom : B →ₐ[K] Matrix idx idx K :=
    { toFun X := Matrix.blockDiagonal' fun p : Σ i : Fin r, Fin (m i) ↦ X p.1
      map_one' := Matrix.blockDiagonal'_one, map_mul' _ _ := Matrix.blockDiagonal'_mul _ _,
      map_zero' := Matrix.blockDiagonal'_zero, map_add' _ _ := Matrix.blockDiagonal'_add _ _,
      commutes' k := by
        ext ⟨p, a⟩ ⟨q, b⟩; rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.blockDiagonal'_apply]; rcases eq_or_ne p q with rfl | hpq <;>
          simp [*, B, Matrix.one_apply] }
  let Ψ := (Matrix.reindexAlgEquiv K K eIdx).toAlgHom.comp blockHom
  have hΨ_trace : ∀ X : B, (Ψ X).trace = τ X := fun X ↦ by
    rw [hτ_eq X, show (Ψ X).trace = (blockHom X).trace from Fintype.sum_equiv eIdx.symm _ _ fun _ ↦
      rfl]
    change (Matrix.blockDiagonal' fun p : Σ i : Fin r, Fin (m i) ↦ X p.1).trace = _
    rw [Matrix.trace_blockDiagonal', Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∑ _ : Fin (m i), (X i).trace = c i * (X i).trace
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hm i]
  let Φ_B := Ψ.comp e.toAlgHom; let Φ_A := Φ_B.comp T.kerQuotientMk
  let ρ : G →* GL (Fin T.dim) K :=
    MonoidHom.toHomUnits (Φ_A.toMonoidHom.comp (MonoidAlgebra.of K G))
  have hΦ_eq : repAlgHom ρ = Φ_A := (MonoidAlgebra.lift K _ G).symm.injective <| MonoidHom.ext
    fun g ↦ by rw [repAlgHom, Equiv.symm_apply_apply, MonoidAlgebra.lift_symm_apply]; rfl
  have hpseudo : glMonoidAlgebraPseudorep ρ = T :=
    Pseudorep.ext (LinearMap.ext fun a ↦ by
      rw [glMonoidAlgebraPseudorep_trace_eq, hΦ_eq]; change (Ψ (e (T.kerQuotientMk a))).trace = _
      rw [hΨ_trace]; change T.quotientPseudorep.trace (e.symm (e (T.kerQuotientMk a))) = _
      rw [e.symm_apply_apply, T.quotientPseudorep_trace_mk]) (glMonoidAlgebraPseudorep_dim ρ)
  have hcont_ρ : Continuous fun g : G ↦ (ρ g).val := by
    let b := Module.finBasis K T.KerQuotient; let N := Module.finrank K T.KerQuotient
    let evalForm : T.KerQuotient →ₗ[K] (Fin N → K) :=
      ⟨⟨fun x k ↦ T.quotientPseudorep.trace (x * b k), fun _ _ ↦ by ext k; simp [add_mul]⟩,
        fun _ _ ↦ by ext k; simp [Algebra.smul_mul_assoc]⟩
    have hinj : Function.Injective evalForm := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      refine T.quotientPseudorep_faithful x fun y ↦ ?_
      rw [← b.sum_repr y, Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ by
        rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul,
          show T.quotientPseudorep.trace (x * b k) = 0 from congrFun (LinearMap.mem_ker.mp hx) k,
          mul_zero]
    let eForm := LinearEquiv.ofBijective evalForm ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_fin_fun])).mp
        hinj⟩
    have hcont_alg : ∀ a : MonoidAlgebra K G, Continuous fun g ↦ T.trace (.single g 1 * a) := by
      intro a; induction a using MonoidAlgebra.induction_linear with
      | zero => simp [continuous_const]
      | add _ _ hx hy => simp_rw [mul_add, map_add]; exact hx.add hy
      | single h r =>
        rw [show (fun g ↦ T.trace (.single g 1 * .single h r)) =
            fun g ↦ r * T.trace (.single (g * h) 1) from funext fun g ↦ by
          rw [MonoidAlgebra.single_mul_single, one_mul,
            show MonoidAlgebra.single (g * h) r = r • MonoidAlgebra.single (g * h) (1 : K) by
              rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]]
        exact continuous_const.mul (hcont.comp (continuous_id.mul continuous_const))
    choose a_k ha_k using fun k : Fin N ↦ T.kerQuotientMk_surjective (b k)
    refine continuous_matrix fun i j ↦ ?_
    let Lij : (Fin N → K) →ₗ[K] K :=
      ⟨⟨fun v ↦ Φ_B (eForm.symm v) i j, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
    rw [show (fun g ↦ (ρ g).val i j) = fun g ↦ ∑ k : Fin N,
        T.trace (.single g 1 * a_k k) * Lij (Pi.single k 1) from funext fun g ↦ by
      rw [show (ρ g).val i j = Lij (eForm (T.kerQuotientMk (.single g 1))) by simp [Lij, ρ, Φ_A],
        ← (Pi.basisFun K (Fin N)).sum_repr (eForm (T.kerQuotientMk (.single g 1))), map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul]; congr 1
        change T.quotientPseudorep.trace (T.kerQuotientMk (.single g 1) * b k) = _
        rw [← ha_k k, ← map_mul T.kerQuotientMk, T.quotientPseudorep_trace_mk]]
    exact continuous_finsetSum _ fun k _ ↦ (hcont_alg (a_k k)).mul continuous_const
  have hss_ρ : (matrixToLinRep ρ).IsSemisimpleRepresentation := by
    let _ : Module T.KerQuotient (Fin T.dim → K) := Module.compHom (Fin T.dim → K) Φ_B.toRingHom
    have _ : IsSemisimpleModule T.KerQuotient (Fin T.dim → K) := inferInstance
    exact (OrderIso.complementedLattice_iff
      { toFun := fun W : Subrepresentation (matrixToLinRep ρ) ↦
          { carrier := W.toSubmodule, add_mem' := W.toSubmodule.add_mem',
            zero_mem' := W.toSubmodule.zero_mem', smul_mem' x v hv := by
              obtain ⟨a, rfl⟩ := T.kerQuotientMk_surjective x
              change (Φ_A a).mulVec v ∈ W.toSubmodule
              induction a using MonoidAlgebra.induction_linear with
              | zero => simp [W.toSubmodule.zero_mem]
              | add _ _ h₁ h₂ => rw [map_add, Matrix.add_mulVec]; exact W.toSubmodule.add_mem h₁ h₂
              | single g s =>
                rw [show MonoidAlgebra.single g s = s • .single g (1 : K) by
                  simp [MonoidAlgebra.smul_single], map_smul, Matrix.smul_mulVec]
                exact W.toSubmodule.smul_mem s (W.apply_mem_toSubmodule g hv) }
        invFun := fun M : Submodule T.KerQuotient (Fin T.dim → K) ↦
          { toSubmodule :=
              { carrier := M, add_mem' := M.add_mem', zero_mem' := M.zero_mem',
                smul_mem' s v hv := by
                  have hsm := M.smul_mem (algebraMap K T.KerQuotient s) hv
                  rwa [show (algebraMap K T.KerQuotient s) • v = s • v by
                    change (Φ_B (algebraMap K T.KerQuotient s)).mulVec v = s • v
                    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
                      Matrix.one_mulVec]] at hsm }
            apply_mem_toSubmodule g _ hv := M.smul_mem (T.kerQuotientMk (.single g 1)) hv }
        left_inv := fun _ ↦ Subrepresentation.ext rfl, right_inv := fun _ ↦ Submodule.ext fun _ ↦
          Iff.rfl, map_rel_iff' := Iff.rfl }).mpr inferInstance
  refine ⟨ρ, hcont_ρ, hss_ρ, hpseudo, fun g ↦ ?_, fun ρ' hss' hp' ↦ ?_⟩
  · ext k; rw [coeff_sum_range_C_mul_X_pow]; split_ifs with hk
    · rw [← congrArg (fun P ↦ newtonCoeff P (.single g 1) k) hpseudo,
        newtonCoeff_glMonoidAlgebraPseudorep]
    · exact Matrix.coeff_charpolyRev_eq_zero _ (by simp [Fintype.card_fin]; omega)
  · have _ := hss_ρ; have _ := hss'
    refine Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _
      (funext fun g ↦ ?_)
    have h1 := congrArg (fun P : Pseudorep K (MonoidAlgebra K G) ↦ P.trace (.single g 1))
      (hpseudo.trans hp'.symm)
    simp only [glMonoidAlgebraPseudorep_trace_single, one_mul] at h1
    rw [Representation.character, Representation.character, trace_matrixToLinRep,
      trace_matrixToLinRep, matrixTraceFun_apply, matrixTraceFun_apply, h1]
end TaylorRouquierChenevierReconstruction

/-! ### 4. Chenevier--Harris Congruence Limit and Even-Rank Character-Twisting Theorems -/
section CongruenceLimitAndEvenRankDescent
private lemma exists_tendstoUniformly_of_dense {G O : Type*} [TopologicalSpace G] [MetricSpace O]
    [CompleteSpace O] {D : Set G} (hD : Dense D) (f : ℕ → G → O)
    (hcont : ∀ m : ℕ, Continuous (f m)) (hcauchy : UniformCauchySeqOn f atTop D) :
    ∃ f_lim : G → O, TendstoUniformly f f_lim atTop := by
  have huniv : UniformCauchySeqOn f atTop Set.univ :=
    Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hcauchy (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm k hk g _ ↦ ?_⟩
    have hcl : closure D ⊆ {x : G | dist (f m x) (f k x) ≤ ε / 2} :=
      closure_minimal (fun d hd ↦ (hN m hm k hk d hd).le)
        (isClosed_le ((hcont m).dist (hcont k)) continuous_const)
    rw [hD.closure_eq] at hcl
    linarith [show dist (f m g) (f k g) ≤ ε / 2 from hcl (Set.mem_univ g)]
  have hpt : ∀ g : G, ∃ y : O, Tendsto (fun m ↦ f m g) atTop (nhds y) := fun g ↦
    CompleteSpace.complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp huniv ε hε
      exact ⟨N, fun m hm k hk ↦ hN m hm k hk g (Set.mem_univ g)⟩)
  choose f_lim hf_lim using hpt
  refine ⟨f_lim, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp huniv (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm g ↦ ?_⟩
  linarith [le_of_tendsto ((hf_lim g).dist tendsto_const_nhds)
    (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ (hN k hk m hm g (Set.mem_univ g)).le⟩)]
/-- **Chenevier--Harris Uniform Congruence Limit Theorem for `ContinuousCharPolyLaw`**:
uniformly Cauchy coefficient sequences on a dense subset `D ⊆ G` into a complete metric ring `O`
converge uniformly on all of `G` to a unique `ContinuousCharPolyLaw G O n`, preserving polarization
and matching any pointwise target limit on `D`. -/
theorem existsUnique_uniformLimit_continuousCharPolyLaw_of_dense {G O : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CommRing O] [MetricSpace O] [IsTopologicalRing O]
    [CompleteSpace O] {n : ℕ} {D : Set G} (hD : Dense D)
    (P_m : ℕ → ContinuousCharPolyLaw G O n)
    (hcauchy : ∀ k ≤ n, UniformCauchySeqOn (fun m g ↦ ((P_m m).charPoly g).coeff k) atTop D) :
    ∃! P_lim : ContinuousCharPolyLaw G O n,
      (∀ k, TendstoUniformly (fun m g ↦ ((P_m m).charPoly g).coeff k)
        (fun g ↦ (P_lim.charPoly g).coeff k) atTop) ∧
      (∀ {τ : G →* G} (hτ : Continuous τ) {μ : G →* Oˣ} (hμ : Continuous μ),
        (∀ m, (P_m m).IsPolarized τ hτ μ hμ) → P_lim.IsPolarized τ hτ μ hμ) ∧
      (∀ {Q : G → O[X]},
        (∀ d ∈ D, ∀ k, Tendsto (fun m ↦ ((P_m m).charPoly d).coeff k) atTop
          (nhds ((Q d).coeff k))) → ∀ d ∈ D, P_lim.charPoly d = Q d) := by
  choose c hc_unif using fun k : Fin (n + 1) ↦ exists_tendstoUniformly_of_dense hD _
    (fun m ↦ (P_m m).continuous_coeff k.1) (hcauchy k.1 (Nat.lt_succ_iff.mp k.2))
  let cNat : ℕ → G → O := fun k g ↦ if hk : k ≤ n then c ⟨k, Nat.lt_succ_of_le hk⟩ g else 0
  let polyLim : G → O[X] := fun g ↦ ∑ k ∈ Finset.range (n + 1), C (cNat k g) * X ^ k
  have hcoeff_lim : ∀ g k, (polyLim g).coeff k = cNat k g := fun g k ↦ by
    rw [coeff_sum_range_C_mul_X_pow]; dsimp only [cNat]; by_cases hk : k ≤ n <;> simp [hk]
  have hunif_all : ∀ k, TendstoUniformly (fun m g ↦ ((P_m m).charPoly g).coeff k)
      (fun g ↦ (polyLim g).coeff k) atTop := fun k ↦ by
    by_cases hk : k ≤ n
    · rw [show (fun g ↦ (polyLim g).coeff k) = c ⟨k, Nat.lt_succ_of_le hk⟩ from
        funext fun g ↦ by rw [hcoeff_lim]; simp [cNat, hk]]; exact hc_unif ⟨k, Nat.lt_succ_of_le hk⟩
    · rw [show (fun g ↦ (polyLim g).coeff k) = fun _ ↦ (0 : O) from funext fun g ↦ by
          rw [hcoeff_lim]; simp [cNat, hk],
        show (fun m g ↦ ((P_m m).charPoly g).coeff k) = fun _ _ ↦ (0 : O) from funext fun m ↦
          funext fun g ↦ (P_m m).coeff_eq_zero_of_lt g (by omega)]
      exact tendsto_const_nhds.tendstoUniformly_const
  have hpt : ∀ g k, Tendsto (fun m ↦ ((P_m m).charPoly g).coeff k) atTop
      (nhds ((polyLim g).coeff k)) := fun g k ↦ (hunif_all k).tendsto_at g
  let P_lim : ContinuousCharPolyLaw G O n :=
    { charPoly := polyLim
      natDegree_le g := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hcoeff_lim]; simp [cNat, show ¬ k ≤ n by omega]
      coeff_zero g := (by simpa [(P_m _).coeff_zero g] using hpt g 0 : (1 : O) = _).symm
      charPoly_one := by
        ext k; exact (by simpa [(P_m _).charPoly_one] using hpt 1 k : _ = _).symm
      charPoly_mul_comm g h := by
        ext k; have h1 := hpt (g * h) k; simp_rw [(P_m _).charPoly_mul_comm g h] at h1
        exact tendsto_nhds_unique h1 (hpt (h * g) k)
      det_mul g h := by
        have hl := tendsto_const_nhds (x := (-1 : O) ^ n).mul (hpt (g * h) n)
        simp_rw [(P_m _).det_mul g h] at hl
        exact tendsto_nhds_unique hl
          ((tendsto_const_nhds.mul (hpt g n)).mul (tendsto_const_nhds.mul (hpt h n)))
      continuous_coeff k :=
        (hunif_all k).continuous (Filter.Frequently.of_forall fun m ↦ (P_m m).continuous_coeff k) }
  refine ⟨P_lim, ⟨hunif_all, fun {τ} hτ {μ} hμ hpol ↦ ?_, fun hQ d hd ↦ ?_⟩, fun P' hP' ↦ ?_⟩
  · refine ContinuousCharPolyLaw.ext fun g ↦ ?_; ext k; have h1 := hpt (τ g) k
    simp_rw [show ∀ m, ((P_m m).charPoly (τ g)).coeff k =
        (μ g : O) ^ k * ((P_m m).charPoly g⁻¹).coeff k from fun m ↦ by
      simpa only [ContinuousCharPolyLaw.conj, ContinuousCharPolyLaw.twist_coeff,
        ContinuousCharPolyLaw.dual] using
          congrArg (fun L : ContinuousCharPolyLaw G O n ↦ (L.charPoly g).coeff k) (hpol m)] at h1
    change (polyLim (τ g)).coeff k = ((P_lim.dual.twist _ hμ).charPoly g).coeff k
    rw [ContinuousCharPolyLaw.twist_coeff]
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.mul (hpt g⁻¹ k))
  · ext k; exact tendsto_nhds_unique (hpt d k) (hQ d hd k)
  · refine ContinuousCharPolyLaw.ext fun g ↦ ?_; ext k
    exact tendsto_nhds_unique ((hP'.1 k).tendsto_at g) (hpt g k)
/-- **Chenevier--Harris Congruence Limit & `PseudorepMatrixLift` Synthesis Theorem**:
uniformly Cauchy sequences of continuous polarized $\mathcal{O}_L$-valued representations of $G_E$
on the Chebotarev-dense Frobenius locus outside $S \cup \{w \mid \ell \in w\}$ converge uniformly
to a continuous polarized law $P_{\lim}$ and lift to a continuous semisimple polarized
$\rho : G_E \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ with Poincaré pairing, polarization
matrix, exact Frobenius polynomials, and Baire finite-extension descent to $\mathrm{GL}_n(L)$. -/
theorem chenevierHarris_congruence_limit_polarized_galois_lift {E O_L : Type*} [Field E]
    [NumberField E] [IsCMField E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (m_pol : ℤ)
    [CommRing O_L] [MetricSpace O_L] [IsTopologicalRing O_L] [CompleteSpace O_L]
    (ι : O_L →+* PadicAlgCl ℓ) (hι : Continuous ι) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (μ_O : Field.absoluteGaloisGroup E →* O_Lˣ) (hμ_O : Continuous μ_O)
    (hμ_compat : (Units.map ι.toMonoidHom).comp μ_O =
      TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m_pol)
    (ρ_m : ℕ → Field.absoluteGaloisGroup E →* GL (Fin n) O_L)
    (hρ_m : ∀ m, Continuous fun σ ↦ (ρ_m m σ).val)
    (hpol_m : ∀ m, let cmEquiv :=
      TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv
      (ContinuousCharPolyLaw.ofGLRep (ρ_m m) (hρ_m m)).IsPolarized
        cmEquiv.toMonoidHom cmEquiv.continuous μ_O hμ_O)
    (hcauchy : ∀ k ≤ n, UniformCauchySeqOn (fun m σ ↦ (ρ_m m σ).val.charpolyRev.coeff k) atTop
      (PaperLib.frobLocus ((S : Set (HeightOneSpectrum (𝓞 E))) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal})))
    (Q_target : Field.absoluteGaloisGroup E → O_L[X])
    (htarget : ∀ σ ∈ PaperLib.frobLocus ((S : Set (HeightOneSpectrum (𝓞 E))) ∪
        {w | (ℓ : 𝓞 E) ∈ w.asIdeal}), ∀ k,
      Tendsto (fun m ↦ (ρ_m m σ).val.charpolyRev.coeff k) atTop (nhds ((Q_target σ).coeff k))) :
    let cmEquiv := TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv
    let S_bad : Set (HeightOneSpectrum (𝓞 E)) :=
      (S : Set (HeightOneSpectrum (𝓞 E))) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}
    ∃ (P_lim : ContinuousCharPolyLaw (Field.absoluteGaloisGroup E) O_L n)
      (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)),
      (∀ k, TendstoUniformly (fun m σ ↦ (ρ_m m σ).val.charpolyRev.coeff k)
        (fun σ ↦ (P_lim.charPoly σ).coeff k) atTop) ∧
      P_lim.IsPolarized cmEquiv.toMonoidHom cmEquiv.continuous μ_O hμ_O ∧
      Continuous (fun σ ↦ (ρ σ).val) ∧ (matrixToLinRep ρ).IsSemisimpleRepresentation ∧
      (∀ σ, (ρ σ).val.charpolyRev = (P_lim.charPoly σ).map ι) ∧
      (∀ σ ∈ PaperLib.frobLocus S_bad, (ρ σ).val.charpolyRev = (Q_target σ).map ι) ∧
      Nonempty ((matrixToLinRep (ρ.comp cmEquiv.toMonoidHom)).Equiv
        (Representation.tateTwist ℓ m_pol (matrixToLinRep ρ).dual)) ∧
      Nonempty (PolarizedBilinForm cmEquiv.toMonoidHom
        (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m_pol) (matrixToLinRep ρ)) ∧
      (∃ P : GL (Fin n) (PadicAlgCl ℓ), PaperLib.IsMatrixPolarized cmEquiv.toMonoidHom
        (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m_pol) ρ P) ∧
      (∃ (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] L)
        (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L),
        Continuous (fun σ ↦ (ρ_L σ).val) ∧ (matrixToLinRep ρ_L).IsSemisimpleRepresentation ∧
        ∀ σ, Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ_L σ) = ρ σ) := by
  intro cmEquiv S_bad; let μℓ := TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m_pol
  have hD : Dense (PaperLib.frobLocus S_bad) := PaperLib.dense_frobLocus_of_finite <|
    (Finset.finite_toSet S).union
      (PaperLib.finite_places_containing_nat (Fact.out : ℓ.Prime).ne_zero)
  obtain ⟨P_lim, ⟨hunif, hpol_lim_fn, htarget_lim⟩, _⟩ :=
    existsUnique_uniformLimit_continuousCharPolyLaw_of_dense hD
      (fun m ↦ ContinuousCharPolyLaw.ofGLRep (ρ_m m) (hρ_m m)) hcauchy
  have hpol_lim := hpol_lim_fn cmEquiv.continuous hμ_O hpol_m
  let P_alg := P_lim.map ι hι; let T_alg := P_alg.toPseudorep
  let T_m_alg : ℕ → Pseudorep (PadicAlgCl ℓ)
      (MonoidAlgebra (PadicAlgCl ℓ) (Field.absoluteGaloisGroup E)) :=
    fun m ↦ glMonoidAlgebraPseudorep ((Matrix.GeneralLinearGroup.map ι).comp (ρ_m m))
  have htend_alg : ∀ σ : Field.absoluteGaloisGroup E, Tendsto (fun m ↦ (T_m_alg m).trace
      (.single σ 1)) atTop (nhds (T_alg.trace (.single σ 1))) := fun σ ↦ by
    rw [show (fun m ↦ (T_m_alg m).trace (.single σ 1)) = fun m ↦
          ι (-((ρ_m m σ).val.charpolyRev.coeff 1)) from funext fun m ↦ by
        rw [glMonoidAlgebraPseudorep_trace_single, one_mul, MonoidHom.comp_apply,
          (PaperLib.trace_and_det_of_charpolyRev (ρ_m m σ).val).2.2.1]
        change ((ρ_m m σ).val.map ι).trace = ι (ρ_m m σ).val.trace
        rw [Matrix.trace, Matrix.trace, map_sum]; rfl,
      show T_alg.trace (.single σ 1) = ι (-((P_lim.charPoly σ).coeff 1)) by
        rw [ContinuousCharPolyLaw.toPseudorep_trace_single, one_mul, ContinuousCharPolyLaw.traceFun]
        change -(((P_lim.charPoly σ).map ι).coeff 1) = _; rw [Polynomial.coeff_map, map_neg]]
    exact (hι.tendsto _).comp ((hunif 1).tendsto_at σ).neg
  have hdet_alg := isTaylorDeterminantTrace_of_tendsto T_m_alg T_alg
    (fun _ ↦ glMonoidAlgebraPseudorep_dim _) rfl
    (fun _ ↦ isTaylorDeterminantTrace_glMonoidAlgebraPseudorep _) htend_alg
  have hcont_T : Continuous fun σ ↦ T_alg.trace (.single σ 1) := by
    rw [show (fun σ ↦ T_alg.trace (.single σ 1)) = P_alg.traceFun from funext fun σ ↦ by
      rw [ContinuousCharPolyLaw.toPseudorep_trace_single, one_mul]]
    exact P_alg.continuous_traceFun
  obtain ⟨(ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)),
      hcont_ρ, hss_ρ, _, hchar_ρ, _⟩ :=
    exists_semisimple_glRep_of_isTaylorDeterminantTrace T_alg hdet_alg hcont_T
  have hchar_eq : ∀ σ, (ρ σ).val.charpolyRev = (P_lim.charPoly σ).map ι := fun σ ↦ by
    ext k
    have hlim_k : Tendsto (fun m ↦ ((ρ_m m σ).val.charpolyRev.map ι).coeff k) atTop
        (nhds (((P_lim.charPoly σ).map ι).coeff k)) := by
      simp_rw [Polynomial.coeff_map]; exact (hι.tendsto _).comp ((hunif k).tendsto_at σ)
    have hlim_newt := tendsto_newtonCoeff_of_single T_m_alg T_alg htend_alg (.single σ 1) k
    have hnewt_m : ∀ m, newtonCoeff (T_m_alg m) (.single σ 1) k =
        ((ρ_m m σ).val.charpolyRev.map ι).coeff k := fun m ↦ by
      rw [newtonCoeff_glMonoidAlgebraPseudorep, MonoidHom.comp_apply]
      change ((ρ_m m σ).val.map ι).charpolyRev.coeff k = _; rw [Matrix.charpolyRev_map]
    simp_rw [hnewt_m] at hlim_newt
    have hchar_σ : (ρ σ).val.charpolyRev =
        ∑ k ∈ Finset.range (n + 1), C (newtonCoeff T_alg (.single σ 1) k) * X ^ k := hchar_ρ σ
    rw [hchar_σ, coeff_sum_range_C_mul_X_pow]; split_ifs with hk
    · exact tendsto_nhds_unique hlim_newt hlim_k
    · rw [Polynomial.coeff_map, P_lim.coeff_eq_zero_of_lt σ (by omega), map_zero]
  have hpol_alg : (ContinuousCharPolyLaw.ofGLRep ρ hcont_ρ).IsPolarized cmEquiv.toMonoidHom
      cmEquiv.continuous μℓ (TauCeti.continuous_cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ)
        (continuous_padicInt_to_padicAlgCl ℓ) m_pol) := ContinuousCharPolyLaw.ext fun σ ↦ by
    change (ρ (cmEquiv σ)).val.charpolyRev =
      ((ρ σ⁻¹).val.charpolyRev).comp (C (μℓ σ : PadicAlgCl ℓ) * X)
    rw [hchar_eq (cmEquiv σ), hchar_eq σ⁻¹]
    have hpol_σ := congrArg (fun L : ContinuousCharPolyLaw _ O_L n ↦ (L.charPoly σ).map ι) hpol_lim
    change (P_lim.charPoly (cmEquiv σ)).map ι =
      (((P_lim.charPoly σ⁻¹).comp (C (μ_O σ : O_L) * X)).map ι) at hpol_σ
    rw [hpol_σ, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      show ι (μ_O σ : O_L) = (μℓ σ : PadicAlgCl ℓ) from
        congrArg (fun φ : Field.absoluteGaloisGroup E →* (PadicAlgCl ℓ)ˣ ↦ (φ σ : PadicAlgCl ℓ))
          hμ_compat]
  have hpol_rep := (isPolarized_ofGLRep_tateTwist_iff ℓ m_pol hcont_ρ hss_ρ).mp hpol_alg
  have hpol_rep' : Nonempty ((matrixToLinRep (ρ.comp cmEquiv.toMonoidHom)).Equiv
      (Representation.charTwist μℓ (matrixToLinRep ρ).dual)) := by
    rwa [Representation.tateTwist_def] at hpol_rep
  have hbridge := PaperLib.polarized_matrix_bilin_equiv_iff cmEquiv.toMonoidHom μℓ ρ
  obtain ⟨L, hfd, ρ_L, _, hc_L, _, hss_L, _, hmap_L, _, _, _, _⟩ :=
    compact_semisimple_gl_descent_and_brauer_nesbitt hcont_ρ hcont_ρ hss_ρ hss_ρ dense_univ
      (fun _ _ ↦ rfl)
  exact ⟨P_lim, ρ, hunif, hpol_lim, hcont_ρ, hss_ρ, hchar_eq,
    fun σ hσ ↦ by rw [hchar_eq σ, htarget_lim htarget σ hσ],
    hpol_rep, hbridge.2.1.mpr hpol_rep', hbridge.2.2.mpr hpol_rep',
    ⟨L, hfd, ρ_L, hc_L, hss_L, hmap_L⟩⟩
/-- **Chenevier--Harris Tensor-by-Character Even-Rank Trick (`PolarizedGaloisSpace` & Weights)**:
twisting an even-rank `n` polarized representation by a conjugate-self-dual rank-1 character
$\chi$ ($\chi \cdot \chi^c = \varepsilon^{2 a_\chi}$) shifts Hodge--Tate weights by $a_\chi$ and
purity shift by $2 a_\chi$, preserving regularity, polarization, semisimplicity, continuity, and
Taylor oddness. -/
theorem chenevierHarris_evenRank_charTwist_polarizedSpace {G K : Type*} [Group G]
    [TopologicalSpace G] [Field K] [TopologicalSpace K] [ContinuousMul K]
    {n : ℕ} (hn : Even n) {c : G} {ε χ : G →* Kˣ} (a_χ : ℤ)
    (hχ_csd : χ * χ.comp (MulAut.conj c).toMonoidHom = ε ^ (2 * a_χ))
    (ρ : G →* GL (Fin n) K) (S : PolarizedGaloisSpace n c ε (matrixToLinRep ρ)) :
    let ρ' := twistMatrixRep χ ρ
    ∃ S' : PolarizedGaloisSpace n c ε (matrixToLinRep ρ'),
      S'.weights = shiftWeight a_χ S.weights ∧ S'.purityShift = S.purityShift + 2 * a_χ ∧
      IsRegularWeight S'.weights ∧ IsPolarizedWeight S'.purityShift S'.weights ∧
      IsConjugateSelfDualWith (MulAut.conj c).toMonoidHom
        (ε ^ (1 - (n : ℤ) + S'.purityShift)) (matrixToLinRep ρ') ∧
      ((matrixToLinRep ρ').IsSemisimpleRepresentation ↔
        (matrixToLinRep ρ).IsSemisimpleRepresentation) ∧
      (Continuous χ → Continuous (fun g ↦ (ρ g).val) → Continuous (fun g ↦ (ρ' g).val)) ∧
      ((2 : K) ≠ 0 → S.purityShift = 0 → (ε c : K) = -1 →
        Module.finrank K (plusEigenspace (matrixToLinRep ρ' c)) =
          Module.finrank K (minusEigenspace (matrixToLinRep ρ' c)) ∧
        2 * Module.finrank K (plusEigenspace (matrixToLinRep ρ' c)) = n ∧
        matrixTraceFun ρ' c = 0) := by
  intro ρ'; let cConj := (MulAut.conj c).toMonoidHom
  have hmul : ε ^ (1 - (n : ℤ) + S.purityShift) * (χ * χ.comp cConj) =
      ε ^ (1 - (n : ℤ) + (S.purityShift + 2 * a_χ)) := by
    rw [hχ_csd]
    refine MonoidHom.ext fun g ↦ ?_
    change (ε ^ (1 - (n : ℤ) + S.purityShift)) g * (ε ^ (2 * a_χ)) g =
      (ε ^ (1 - (n : ℤ) + (S.purityShift + 2 * a_χ))) g
    rw [MonoidHom.zpow_apply, MonoidHom.zpow_apply, MonoidHom.zpow_apply, ← _root_.zpow_add]
    congr 1; ring
  let S' : PolarizedGaloisSpace n c ε (matrixToLinRep ρ') :=
    { purityShift := S.purityShift + 2 * a_χ, weights := shiftWeight a_χ S.weights,
      involution_c := S.involution_c, finrank_eq := S.finrank_eq,
      regular_weights := S.regular_weights.shiftWeight a_χ,
      polarized_weights := S.polarized_weights.shiftWeight a_χ,
      pairing := hmul ▸ (show PolarizedBilinForm cConj
        (ε ^ (1 - (n : ℤ) + S.purityShift) * (χ * χ.comp cConj)) (matrixToLinRep ρ') by
          rw [matrixToLinRep_twistMatrixRep]; exact charTwistPolarizedBilinForm χ S.pairing) }
  refine ⟨S', rfl, rfl, S'.regular_weights, S'.polarized_weights,
    S'.isConjugateSelfDualWith_and_parity.1,
    by rw [matrixToLinRep_twistMatrixRep]; exact isSemisimple_charTwist_iff χ (matrixToLinRep ρ),
    fun hχ hρ ↦ (Units.continuous_val.comp hχ).smul hρ, fun h2 hpure hεc ↦ ?_⟩
  have hμc : (((ε ^ (1 - (n : ℤ) + (S.purityShift + 2 * a_χ))) c : Kˣ) : K) = -1 := by
    rw [show 1 - (n : ℤ) + (S.purityShift + 2 * a_χ) = (1 - (n : ℤ)) + 2 * a_χ by rw [hpure]; ring,
      MonoidHom.zpow_apply, _root_.zpow_add, Units.val_mul,
      show (((ε c) ^ (1 - (n : ℤ)) : Kˣ) : K) = -1 from cyclotomic_zpow_complexConj_eq_neg_one hn
        hεc, Units.val_zpow_eq_zpow_val, hεc, _root_.zpow_mul, show (-1 : K) ^ (2 : ℤ) = 1 by
        norm_num, _root_.one_zpow, mul_one]
  have htr := S'.pairing.trace_complexConj_eq_zero h2 S'.involution_c hμc
  rw [trace_matrixToLinRep] at htr
  have hfin := finrank_eq_two_mul_finrank_plusEigenspace h2 S'.pairing.separatingLeft
    (rep_involution_of_mul_self_eq_one (matrixToLinRep ρ') S'.involution_c)
    (S'.pairing.complexConj_antisymm_similitude hμc)
  exact ⟨S'.pairing.finrank_plusEigenspace_complexConj_eq h2 S'.involution_c hμc,
    by have := S'.finrank_eq; omega, htr⟩
/-- **Even-Rank Character-Twisting Unramified Frobenius--Satake Compatibility**:
twisting $\rho : G_E \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ by an unramified algebraic
rank-1 character $\chi$ preserves continuity, semisimplicity, polarization, and transforms
`PaperLib.IsUnramifiedSatakeCompat` to $j \mapsto \chi_w \cdot \alpha_{w, j}$. -/
theorem chenevierHarris_evenRank_charTwist_unramifiedSatake {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hρ : Continuous fun σ ↦ (ρ σ).val) (hss : (matrixToLinRep ρ).IsSemisimpleRepresentation)
    (hunram : PaperLib.IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α ρ)
    (μ : Field.absoluteGaloisGroup E →* (PadicAlgCl ℓ)ˣ)
    (hpol : IsConjugateSelfDualWith
      (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv).toMonoidHom
      μ (matrixToLinRep ρ))
    (χ : Field.absoluteGaloisGroup E →* (PadicAlgCl ℓ)ˣ) (hχ : Continuous χ)
    (χ_sat : HeightOneSpectrum (𝓞 E) → ℂˣ)
    (hχ_unram : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ q_w : (AlgebraicClosure ℚ)ˣ, i_inf (q_w : AlgebraicClosure ℚ) = (χ_sat w : ℂ) ∧
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
          Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ χ.ker ∧
          ∀ σ : Field.absoluteGaloisGroup E,
            IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
            (χ σ : PadicAlgCl ℓ) = i_ℓ (q_w : AlgebraicClosure ℚ)) :
    let cmHom := (TauCeti.absoluteGaloisGroupMapEquiv
      (IsCMField.complexConj E).toRingEquiv).toMonoidHom
    let ρ' := twistMatrixRep χ ρ
    Continuous (fun σ ↦ (ρ' σ).val) ∧ (matrixToLinRep ρ').IsSemisimpleRepresentation ∧
      IsConjugateSelfDualWith cmHom (μ * (χ * χ.comp cmHom)) (matrixToLinRep ρ') ∧
      PaperLib.IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S (fun w j ↦ χ_sat w * α w j) ρ' ∧
      (∀ σ, (ρ' σ).val.charpolyRev =
        ((ρ σ).val.charpolyRev).comp (C (χ σ : PadicAlgCl ℓ) * X)) := by
  intro cmHom ρ'
  refine ⟨(Units.continuous_val.comp hχ).smul hρ,
    (by rw [matrixToLinRep_twistMatrixRep]; exact (isSemisimple_charTwist_iff χ _).mpr hss),
    (by rw [matrixToLinRep_twistMatrixRep]; exact (isConjugateSelfDualWith_charTwist χ).mpr hpol),
    ?_, fun σ ↦ PaperLib.charpolyRev_twistMatrixRep χ ρ σ⟩
  intro w hw hℓw; obtain ⟨Qw, hQw_inf, hQw_all⟩ := hunram w hw hℓw
  obtain ⟨q_w, hqw_inf, hqw_all⟩ := hχ_unram w hw hℓw
  refine ⟨Qw.comp (C (q_w : AlgebraicClosure ℚ) * X), ?_, fun Q _ _ ↦ ?_⟩
  · rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hQw_inf,
      hqw_inf, unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Polynomial.prod_comp]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, Units.val_mul, map_mul]; ring
  · obtain ⟨hinert_ρ, hfrob_ρ⟩ := hQw_all Q; obtain ⟨hinert_χ, hfrob_χ⟩ := hqw_all Q
    refine ⟨fun γ hγ ↦ ?_, fun σ hσ ↦ by
      rw [(PaperLib.projectiveCharpolyRev_matrixToLinRep_bridge ρ' σ).1,
        PaperLib.charpolyRev_twistMatrixRep,
        ← (PaperLib.projectiveCharpolyRev_matrixToLinRep_bridge ρ σ).1,
        hfrob_ρ σ hσ, hfrob_χ σ hσ, Polynomial.map_comp, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]⟩
    let γ' : Field.absoluteGaloisGroup E := γ; change twistMatrixRep χ ρ γ' = 1; apply Units.ext
    rw [coe_twistMatrixRep, show χ γ' = 1 from hinert_χ hγ, show ρ γ' = 1 from hinert_ρ hγ]; simp
end CongruenceLimitAndEvenRankDescent

/-! ### 5. Non-Vacuity Realizations and Semisimplicity Sharpness -/
section RealizationsAndSharpness
/-- **Concrete Even-Rank ($n = 2$) Dihedral Realization** of `ContinuousCharPolyLaw`,
`IsTaylorDeterminantTrace`, and `chenevierHarris_evenRank_charTwist_polarizedSpace`. -/
theorem dihedral_evenRank_charTwist_realization :
    let _ : TopologicalSpace (DihedralGroup 4) := ⊥
    let _ : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
    let _ : IsTopologicalGroup (DihedralGroup 4) := ⟨⟩
    ∃ (ρ : DihedralGroup 4 →* GL (Fin 2) ℚ) (S : PolarizedGaloisSpace 2
        dihedralComplexConj dihedralMultChar (matrixToLinRep ρ)),
      IsTaylorDeterminantTrace
        (ContinuousCharPolyLaw.ofGLRep ρ continuous_of_discreteTopology).toPseudorep ∧
      ∃ S' : PolarizedGaloisSpace 2 dihedralComplexConj dihedralMultChar
          (matrixToLinRep (twistMatrixRep dihedralMultChar ρ)),
        S'.weights = shiftWeight 1 S.weights ∧ S'.purityShift = 2 ∧
        IsRegularWeight S'.weights ∧ IsPolarizedWeight 2 S'.weights ∧
        matrixTraceFun (twistMatrixRep dihedralMultChar ρ) dihedralComplexConj = 0 := by
  intro _ _ _
  let e : (Fin 2 → ℚ) ≃ₗ[ℚ] (ℚ × ℚ) := (Module.Basis.finTwoProd ℚ).equivFun.symm
  let ρ : DihedralGroup 4 →* GL (Fin 2) ℚ := MonoidHom.toHomUnits
    ⟨⟨fun g ↦ LinearMap.toMatrix' (e.symm.toLinearMap.comp ((dihedralRep g).comp e.toLinearMap)),
      by rw [show e.symm.toLinearMap.comp ((dihedralRep 1).comp e.toLinearMap) = LinearMap.id by
          ext v; simp, LinearMap.toMatrix'_id]⟩,
      fun g h ↦ by rw [← LinearMap.toMatrix'_comp]; ext v; simp [map_mul]⟩
  have hinter : ∀ g v, e (matrixToLinRep ρ g v) = dihedralRep g (e v) := fun g v ↦ by
    rw [show matrixToLinRep ρ g = e.symm.toLinearMap.comp ((dihedralRep g).comp e.toLinearMap) from
      Matrix.toLin'_toMatrix' _]; simp
  let S : PolarizedGaloisSpace 2 dihedralComplexConj dihedralMultChar (matrixToLinRep ρ) :=
    { purityShift := 0, weights := stdCohomologicalWeight 2,
      involution_c := dihedralComplexConj_mul_self, finrank_eq := Module.finrank_fin_fun ℚ,
      regular_weights := isRegularWeight_stdCohomologicalWeight 2,
      polarized_weights := isPolarizedWeight_zero_stdCohomologicalWeight 2,
      pairing :=
        { form := dihedralSymplecticSpace.pairing.form.comp e.toLinearMap e.toLinearMap
          separatingLeft v hv := e.injective <| dihedralSymplecticSpace.pairing.separatingLeft (e v)
            fun w ↦ by simpa using hv (e.symm w)
          conj_equivariant g v w := by
            simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, hinter]
            exact dihedralSymplecticSpace.pairing.conj_equivariant g (e v) (e w) } }
  have hχ_csd : dihedralMultChar *
      dihedralMultChar.comp (MulAut.conj dihedralComplexConj).toMonoidHom =
      dihedralMultChar ^ (2 * (1 : ℤ)) := by
    ext g; simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulAut.conj_apply, map_mul, map_inv, mul_one, zpow_two, Units.val_mul]
    linear_combination (dihedralMultChar g : ℚ) ^ 2 *
      Units.mul_inv (dihedralMultChar dihedralComplexConj)
  obtain ⟨S', hSw, hSp, hSreg, hSpol, _, _, _, hodd⟩ :=
    chenevierHarris_evenRank_charTwist_polarizedSpace ⟨1, rfl⟩ 1 hχ_csd ρ S
  exact ⟨ρ, S, by rw [(ContinuousCharPolyLaw.ofGLRep_trace_det_toPseudorep ρ _).2.2]; exact
    isTaylorDeterminantTrace_glMonoidAlgebraPseudorep ρ, S', hSw, by simpa [S] using hSp, hSreg,
    by simpa [S, hSp] using hSpol, (hodd (by norm_num) rfl (by simp)).2.2⟩
/-- **Concrete Even-Rank ($n = 2$) CM Congruence-Limit Realization over $\mathbb{Q}(\zeta_4)$ at
$\ell = 5$**. -/
theorem cm_cyclotomic_congruence_limit_realization :
    let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    let _ : IsCMField (CyclotomicField 4 ℚ) :=
      IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4}) ⟨4, rfl, by decide⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let cmEquiv := TauCeti.absoluteGaloisGroupMapEquiv
      (IsCMField.complexConj (CyclotomicField 4 ℚ)).toRingEquiv
    ∃ (P_lim : ContinuousCharPolyLaw (Field.absoluteGaloisGroup (CyclotomicField 4 ℚ)) ℤ_[5] 2)
      (ρ : Field.absoluteGaloisGroup (CyclotomicField 4 ℚ) →* GL (Fin 2) (PadicAlgCl 5)),
      Continuous (fun σ ↦ (ρ σ).val) ∧ (matrixToLinRep ρ).IsSemisimpleRepresentation ∧
      Nonempty ((matrixToLinRep (ρ.comp cmEquiv.toMonoidHom)).Equiv
        (Representation.tateTwist 5 0 (matrixToLinRep ρ).dual)) ∧
      (∀ σ, (ρ σ).val.charpolyRev =
        (P_lim.charPoly σ).map (algebraMap ℤ_[5] (PadicAlgCl 5))) := by
  intro _ _ _ cmEquiv
  let E := CyclotomicField 4 ℚ; let ρ₀ : Field.absoluteGaloisGroup E →* GL (Fin 2) ℤ_[5] := 1
  have hpol₀ : (ContinuousCharPolyLaw.ofGLRep ρ₀ continuous_const).IsPolarized cmEquiv.toMonoidHom
      cmEquiv.continuous 1 continuous_const := ContinuousCharPolyLaw.ext fun _ ↦ by
    change (1 : Matrix (Fin 2) (Fin 2) ℤ_[5]).charpolyRev =
      (1 : Matrix (Fin 2) (Fin 2) ℤ_[5]).charpolyRev.comp (C 1 * X); simp
  obtain ⟨P_lim, ρ, _, _, hcont_ρ, hss_ρ, hchar_ρ, _, hpol_ρ, _, _, _⟩ :=
    chenevierHarris_congruence_limit_polarized_galois_lift 5 (0 : ℤ)
      (algebraMap ℤ_[5] (PadicAlgCl 5)) (continuous_padicInt_to_padicAlgCl 5) ∅ 1 continuous_const
      (by ext σ; simp) (fun _ ↦ ρ₀) (fun _ ↦ continuous_const) (fun _ ↦ hpol₀)
      (fun _ _ ↦ Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ⟨0, fun _ _ _ _ _ _ ↦ by simpa⟩)
      (fun σ ↦ (ρ₀ σ).val.charpolyRev) (fun _ _ _ ↦ tendsto_const_nhds)
  exact ⟨P_lim, ρ, hcont_ρ, hss_ρ, hpol_ρ, hchar_ρ⟩
/-- **Sharpness of Semisimplicity**: on `Multiplicative ℤ` over `ℚ`, the unipotent shear and the
trivial representation share $P_g(X) = (1 - X)^2$ yet are not equivalent. -/
theorem exists_nonSemisimple_same_charPolyLaw_not_equiv_sharpness :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    let _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
    let _ : IsTopologicalGroup (Multiplicative ℤ) := ⟨⟩
    ∃ ρ : Multiplicative ℤ →* GL (Fin 2) ℚ,
      ContinuousCharPolyLaw.ofGLRep ρ continuous_of_discreteTopology =
        ContinuousCharPolyLaw.ofGLRep (1 : Multiplicative ℤ →* GL (Fin 2) ℚ)
          continuous_of_discreteTopology ∧
      IsEmpty ((matrixToLinRep ρ).Equiv
        (matrixToLinRep (1 : Multiplicative ℤ →* GL (Fin 2) ℚ))) := by
  intro _ _ _
  let ρ : Multiplicative ℤ →* GL (Fin 2) ℚ := MonoidHom.toHomUnits
    ⟨⟨fun g ↦ !![1, ((Multiplicative.toAdd g : ℤ) : ℚ); 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩, fun _ _ ↦ by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [add_comm]⟩
  refine ⟨ρ, ContinuousCharPolyLaw.ext fun g ↦ ?_, ⟨fun e ↦ ?_⟩⟩
  · change (!![1, ((Multiplicative.toAdd g : ℤ) : ℚ); 0, 1]).charpolyRev =
      (1 : Matrix (Fin 2) (Fin 2) ℚ).charpolyRev
    simp [Matrix.charpolyRev, Matrix.det_fin_two]
  · have hinter := LinearMap.congr_fun (e.isIntertwining' (Multiplicative.ofAdd 1)) ![0, 1]
    have h0' := congrFun (e.injective (by simpa [matrixToLinRep_apply] using hinter)) 0
    simp [ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0'
end RealizationsAndSharpness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
