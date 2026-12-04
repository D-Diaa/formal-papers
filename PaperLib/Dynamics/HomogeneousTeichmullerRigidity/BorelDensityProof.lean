module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CompactFactorExclusion
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ChevalleyStabilizer
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjectiveMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HomogeneousOrbit
public import PaperLib.Dynamics.Homogeneous.QuotientMeasure

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Borel's Zariski Density Theorem via Furstenberg's Projective Measure Proof

Assembles the complete proof of Borel's Zariski Density Theorem (`Dynamics.borel_zariskiDensity`):

1. **Zariski closure subgroup `H_ℂ ≤ G_alg`**: Constructs the Zariski closure of the lattice image
   `Γ_ℂ ⊆ G_alg` via explicit polynomial translation and adjugate-inversion endomorphisms on
   `ℂ[g_{ij}, det(g⁻¹)]`, and extracts real polynomial equations for `H_ℝ = H_ℂ ∩ GL (Fin N) ℝ` by
   taking real and imaginary parts of coefficients.
2. **Real identity component containment `G ≤ H_ℝ`**: If `G ≰ H_ℝ`, Chevalley's theorem
   (`exists_chevalley_projStabilizer`) produces a projective representation `ρ` and a point
   `p₀ ∈ ProjSpace M` with stabilizer `H_ℝ`. Pushing the `G`-invariant probability measure on
   `G ⧸ Γ` to `ProjSpace M` and applying Furstenberg's lemma
   (`exists_invariant_subspace_precompact`) together with compact-factor exclusion
   (`trivial_of_projectivelyPrecompact`) forces `G` to act trivially on a minimal positive-measure
   subspace containing `p₀`, contradicting `G ≰ H_ℝ`.
3. **Complexification lift `G ≤ H_ℝ → G_alg ≤ H_ℂ`**: For every one-parameter subgroup
   `t ↦ expUnit (t • A)` in `G_alg`, analytic continuation of polynomial evaluations lifts `t ∈ ℝ`
   to `z ∈ ℂ`, conjugation symmetry splits `A = X_ℝ + i Y_ℝ` into real one-parameter subgroups in
   `G ≤ H_ℝ`, and analytic continuation inside `H_ℂ` yields `expUnit A ∈ H_ℂ`. Connectedness of
   `G_alg` completes `G_alg ≤ H_ℂ`.

## Main declarations

- `Dynamics.borel_zariskiDensity_proof`: pure-proof under standard Lean axioms of Borel's Zariski
  density theorem.
-/

public section

open Filter Manifold MeasureTheory Module Set Topology
open scoped ContDiff ENNReal Matrix Matrix.Norms.Operator Nat NNReal

namespace Dynamics

section ComplexExpAnalytic

attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem analyticAt_exp_entry {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (z₀ : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ NormedSpace.exp (z • A) i j) z₀ := by
  let ev : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ :=
    ({ toFun := fun M ↦ M i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hsmul : AnalyticAt ℂ (fun z : ℂ ↦ z • A) z₀ := analyticAt_id.smul analyticAt_const
  have hexp : AnalyticAt ℂ (fun z : ℂ ↦ NormedSpace.exp (z • A)) z₀ :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (z₀ • A)).comp (f := fun z : ℂ ↦ z • A) hsmul
  exact (ev.analyticAt _).comp hexp

end ComplexExpAnalytic

section BorelDensityProof

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Canonical inclusion `GL (Fin N) ℝ →* GL (Fin N) ℂ` induced by `algebraMap ℝ ℂ`. -/
private noncomputable def realToC (N : ℕ) : GL (Fin N) ℝ →* GL (Fin N) ℂ :=
  Units.map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom

/-- Entrywise complex conjugation automorphism on `GL (Fin N) ℂ`. -/
private noncomputable def conjGL (N : ℕ) : GL (Fin N) ℂ →* GL (Fin N) ℂ :=
  Units.map (RingHom.mapMatrix (starRingEnd ℂ)).toMonoidHom

private theorem continuous_realToC (N : ℕ) : Continuous (realToC N) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  have hmap : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ ↦ A.map (algebraMap ℝ ℂ)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact (hmap.comp Units.continuous_val).prodMk
    (MulOpposite.continuous_op.comp (hmap.comp (Units.continuous_val.comp continuous_inv)))

private theorem continuous_glCoordAux {N : ℕ} {K : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] (k : Fin N × Fin N ⊕ Unit) :
    Continuous (fun g : GL (Fin N) K ↦ glCoordAux g k) := by
  have heq : (fun g : GL (Fin N) K ↦ glCoordAux g k) = fun g ↦ match k with
      | Sum.inl p => (g : Matrix (Fin N) (Fin N) K) p.1 p.2
      | Sum.inr () => ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det :=
    funext fun g ↦ glCoordAux_def g k
  rw [heq]
  cases k with
  | inl p =>
    have hval : Continuous (fun g : GL (Fin N) K ↦ (g : Matrix (Fin N) (Fin N) K)) :=
      Units.continuous_val
    exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hval)
  | inr u =>
    cases u
    exact Continuous.matrix_det (Units.continuous_val.comp continuous_inv)

private theorem continuous_mvPoly_eval_glCoord {N : ℕ} {K : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] (P : MvPolynomial (Fin N × Fin N ⊕ Unit) K) :
    Continuous (fun g : GL (Fin N) K ↦ MvPolynomial.eval (glCoordAux g) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have heq : (fun g : GL (Fin N) K ↦ MvPolynomial.eval (glCoordAux g) (MvPolynomial.C c)) =
        fun _ ↦ c := funext fun g ↦ MvPolynomial.eval_C c
    rw [heq]
    exact continuous_const
  | add P Q hP hQ =>
    have heq : (fun g : GL (Fin N) K ↦ MvPolynomial.eval (glCoordAux g) (P + Q)) =
        fun g ↦ MvPolynomial.eval (glCoordAux g) P + MvPolynomial.eval (glCoordAux g) Q :=
      funext fun g ↦ map_add _ P Q
    rw [heq]
    exact hP.add hQ
  | mul_X P k hP =>
    have heq : (fun g : GL (Fin N) K ↦
        MvPolynomial.eval (glCoordAux g) (P * MvPolynomial.X k)) =
        fun g ↦ MvPolynomial.eval (glCoordAux g) P * glCoordAux g k :=
      funext fun g ↦ by rw [map_mul, MvPolynomial.eval_X]
    rw [heq]
    exact hP.mul (continuous_glCoordAux k)

private theorem continuous_mvPoly_eval₂_glCoord {N : ℕ}
    (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ) :
    Continuous (fun g : GL (Fin N) ℂ ↦
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux g) P) := by
  have heq : (fun g : GL (Fin N) ℂ ↦ MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux g) P) =
      fun g ↦ MvPolynomial.eval (glCoordAux g) (MvPolynomial.map (algebraMap ℝ ℂ) P) :=
    funext fun g ↦ by rw [MvPolynomial.eval₂_eq_eval_map]
  rw [heq]
  exact continuous_mvPoly_eval_glCoord _

private theorem isClosed_of_realAlgebraic {N : ℕ} (G_alg : Subgroup (GL (Fin N) ℂ))
    (halg : ∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ), ∀ g : GL (Fin N) ℂ,
      g ∈ G_alg ↔ ∀ P ∈ ℱ, MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux g) P = 0) :
    IsClosed (G_alg : Set (GL (Fin N) ℂ)) := by
  obtain ⟨ℱ, hℱ⟩ := halg
  have hset : (G_alg : Set (GL (Fin N) ℂ)) =
      ⋂ P : ℱ, {g : GL (Fin N) ℂ |
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux g) P.1 = 0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, hℱ]
    exact ⟨fun h P ↦ h P.1 P.2, fun h P hP ↦ h ⟨P, hP⟩⟩
  rw [hset]
  exact isClosed_iInter fun P ↦ isClosed_eq (continuous_mvPoly_eval₂_glCoord P.1) continuous_const

private theorem isClosed_and_connected_realIdComp {N : ℕ} (G_alg : Subgroup (GL (Fin N) ℂ))
    (hG_alg_closed : IsClosed (G_alg : Set (GL (Fin N) ℂ))) :
    let G_ℝ : Subgroup (GL (Fin N) ℝ) := G_alg.comap (realToC N)
    let G : Subgroup (GL (Fin N) ℝ) :=
      (Subgroup.connectedComponentOfOne G_ℝ).map G_ℝ.subtype
    IsClosed (G_ℝ : Set (GL (Fin N) ℝ)) ∧
      IsClosed (G : Set (GL (Fin N) ℝ)) ∧
      IsConnected (G : Set (GL (Fin N) ℝ)) := by
  intro G_ℝ G
  have hG_ℝ_closed : IsClosed (G_ℝ : Set (GL (Fin N) ℝ)) :=
    hG_alg_closed.preimage (continuous_realToC N)
  have hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)) := by
    rw [show (G : Set (GL (Fin N) ℝ)) =
      G_ℝ.subtype '' (Subgroup.connectedComponentOfOne G_ℝ : Set G_ℝ) from
      Subgroup.coe_map _ _]
    exact hG_ℝ_closed.isClosedEmbedding_subtypeVal.isClosedMap _
      (Subgroup.isClosed_connectedComponentOfOne (G := G_ℝ))
  have hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)) := by
    rw [show (G : Set (GL (Fin N) ℝ)) =
      G_ℝ.subtype '' (Subgroup.connectedComponentOfOne G_ℝ : Set G_ℝ) from
      Subgroup.coe_map _ _]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  exact ⟨hG_ℝ_closed, hG_closed, hG_conn⟩

/-! ### Step B: Zariski closure subgroup `H_ℂ ≤ G_alg` and its real equations -/

private noncomputable def leftMulPolyℂ {N : ℕ} (x : GL (Fin N) ℂ) :
    MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ →ₐ[ℂ] MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ :=
  MvPolynomial.aeval fun k ↦ match k with
    | Sum.inl (i, j) => ∑ m : Fin N, MvPolynomial.C (x.1 i m) * MvPolynomial.X (Sum.inl (m, j))
    | Sum.inr () => MvPolynomial.C (x⁻¹.1.det) * MvPolynomial.X (Sum.inr ())

private theorem eval_leftMulPolyℂ {N : ℕ} (x y : GL (Fin N) ℂ)
    (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ) :
    MvPolynomial.eval (glCoordAux y) (leftMulPolyℂ x P) =
      MvPolynomial.eval (glCoordAux (x * y)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [leftMulPolyℂ]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P k hP =>
    rw [map_mul, map_mul, map_mul, hP]
    congr 1
    cases k with
    | inl p =>
      rcases p with ⟨i, j⟩
      simp [leftMulPolyℂ, glCoordAux_def, Matrix.mul_apply]
    | inr u =>
      cases u
      simp [leftMulPolyℂ, glCoordAux_def, mul_inv_rev, Matrix.det_mul, mul_comm]

private noncomputable def rightMulPolyℂ {N : ℕ} (y : GL (Fin N) ℂ) :
    MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ →ₐ[ℂ] MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ :=
  MvPolynomial.aeval fun k ↦ match k with
    | Sum.inl (i, j) => ∑ m : Fin N, MvPolynomial.C (y.1 m j) * MvPolynomial.X (Sum.inl (i, m))
    | Sum.inr () => MvPolynomial.C (y⁻¹.1.det) * MvPolynomial.X (Sum.inr ())

private theorem eval_rightMulPolyℂ {N : ℕ} (x y : GL (Fin N) ℂ)
    (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ) :
    MvPolynomial.eval (glCoordAux x) (rightMulPolyℂ y P) =
      MvPolynomial.eval (glCoordAux (x * y)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [rightMulPolyℂ]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P k hP =>
    rw [map_mul, map_mul, map_mul, hP]
    congr 1
    cases k with
    | inl p =>
      rcases p with ⟨i, j⟩
      simp [rightMulPolyℂ, glCoordAux_def, Matrix.mul_apply, mul_comm]
    | inr u =>
      cases u
      simp [rightMulPolyℂ, glCoordAux_def, mul_inv_rev, Matrix.det_mul]

private noncomputable def invPolyℂ (N : ℕ) :
    MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ →ₐ[ℂ] MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ :=
  let Xmat : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  MvPolynomial.aeval fun k ↦ match k with
    | Sum.inl (i, j) => MvPolynomial.X (Sum.inr ()) * Xmat.adjugate i j
    | Sum.inr () => Xmat.det

private theorem eval_invPolyℂ {N : ℕ} (x : GL (Fin N) ℂ)
    (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ) :
    MvPolynomial.eval (glCoordAux x) (invPolyℂ N P) =
      MvPolynomial.eval (glCoordAux x⁻¹) P := by
  let Xmat : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  have hXmap : (MvPolynomial.eval (glCoordAux x)).mapMatrix Xmat = x.1 := by
    ext i j; simp [Xmat, glCoordAux_def]
  induction P using MvPolynomial.induction_on with
  | C c => simp [invPolyℂ]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P k hP =>
    rw [map_mul, map_mul, map_mul, hP]
    congr 1
    cases k with
    | inl p =>
      rcases p with ⟨i, j⟩
      have hadj : (MvPolynomial.eval (glCoordAux x)) (Xmat.adjugate i j) = x.1.adjugate i j := by
        have h1 := RingHom.map_adjugate (MvPolynomial.eval (glCoordAux x)) Xmat
        rw [hXmap] at h1
        exact congrFun (congrFun h1 i) j
      have hinv_eq : x⁻¹.1.det • x.1.adjugate = x⁻¹.1 := by
        have hdet : x⁻¹.1.det * x.1.det = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
        calc x⁻¹.1.det • x.1.adjugate
            = x⁻¹.1.det • ((x⁻¹.1 * x.1) * x.1.adjugate) := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
          _ = x⁻¹.1.det • (x⁻¹.1 * (x.1 * x.1.adjugate)) := by rw [Matrix.mul_assoc]
          _ = x⁻¹.1.det • (x⁻¹.1 * (x.1.det • (1 : Matrix (Fin N) (Fin N) ℂ))) := by
                rw [Matrix.mul_adjugate]
          _ = (x⁻¹.1.det * x.1.det) • x⁻¹.1 := by
                rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]
          _ = x⁻¹.1 := by rw [hdet, one_smul]
      simp only [invPolyℂ, MvPolynomial.aeval_X, MvPolynomial.eval_X, glCoordAux_def]
      rw [map_mul, MvPolynomial.eval_X, glCoordAux_def, hadj]
      have hentry := congrFun (congrFun hinv_eq i) j
      simpa [Matrix.smul_apply, smul_eq_mul] using hentry
    | inr u =>
      cases u
      have hdet : (MvPolynomial.eval (glCoordAux x)) Xmat.det = x.1.det := by
        have h1 := RingHom.map_det (MvPolynomial.eval (glCoordAux x)) Xmat
        rwa [hXmap] at h1
      simp only [invPolyℂ, MvPolynomial.aeval_X, MvPolynomial.eval_X, glCoordAux_def]
      rw [hdet, inv_inv]

/-- Real part of a complex multivariate polynomial, applied coefficientwise. -/
private noncomputable def rePoly {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s).re

/-- Imaginary part of a complex multivariate polynomial, applied coefficientwise. -/
private noncomputable def imPoly {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s).im

private theorem eval_rePoly {σ : Type*} (x : σ → ℝ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (rePoly P) = (MvPolynomial.eval (fun k ↦ (x k : ℂ)) P).re := by
  rw [rePoly, map_sum, MvPolynomial.eval_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : (∏ i ∈ s.support, (x i : ℂ) ^ s i) = ((∏ i ∈ s.support, x i ^ s i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Finsupp.prod]

private theorem eval_imPoly {σ : Type*} (x : σ → ℝ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (imPoly P) = (MvPolynomial.eval (fun k ↦ (x k : ℂ)) P).im := by
  rw [imPoly, map_sum, MvPolynomial.eval_eq, Complex.im_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : (∏ i ∈ s.support, (x i : ℂ) ^ s i) = ((∏ i ∈ s.support, x i ^ s i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Finsupp.prod]

/-- The Zariski closure of a subgroup `S ≤ G_alg` inside `G_alg ≤ GL (Fin N) ℂ`. -/
private def zariskiClosureSubgroup {N : ℕ} (G_alg S : Subgroup (GL (Fin N) ℂ)) :
    Subgroup (GL (Fin N) ℂ) where
  carrier := {g : GL (Fin N) ℂ | g ∈ G_alg ∧
    ∀ P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ,
      (∀ s ∈ S, MvPolynomial.eval (glCoordAux s) P = 0) →
      MvPolynomial.eval (glCoordAux g) P = 0}
  one_mem' := ⟨G_alg.one_mem, fun P hP ↦ hP 1 S.one_mem⟩
  mul_mem' {a b} ha hb := by
    refine ⟨G_alg.mul_mem ha.1 hb.1, fun P hP ↦ ?_⟩
    have hright : ∀ s ∈ S, MvPolynomial.eval (glCoordAux s) (rightMulPolyℂ b P) = 0 := by
      intro s hs
      rw [eval_rightMulPolyℂ, ← eval_leftMulPolyℂ s b P]
      exact hb.2 (leftMulPolyℂ s P) fun t ht ↦ by
        rw [eval_leftMulPolyℂ]; exact hP (s * t) (S.mul_mem hs ht)
    rw [← eval_rightMulPolyℂ a b P]
    exact ha.2 (rightMulPolyℂ b P) hright
  inv_mem' {a} ha := by
    refine ⟨G_alg.inv_mem ha.1, fun P hP ↦ ?_⟩
    rw [← eval_invPolyℂ a P]
    exact ha.2 (invPolyℂ N P) fun s hs ↦ by
      rw [eval_invPolyℂ]; exact hP s⁻¹ (S.inv_mem hs)

private theorem isClosed_zariskiClosureSubgroup {N : ℕ} (G_alg S : Subgroup (GL (Fin N) ℂ))
    (hG_closed : IsClosed (G_alg : Set (GL (Fin N) ℂ))) :
    IsClosed (zariskiClosureSubgroup G_alg S : Set (GL (Fin N) ℂ)) := by
  let I_S : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ) :=
    {P | ∀ s ∈ S, MvPolynomial.eval (glCoordAux s) P = 0}
  have hset : (zariskiClosureSubgroup G_alg S : Set (GL (Fin N) ℂ)) =
      (G_alg : Set (GL (Fin N) ℂ)) ∩
        ⋂ P : I_S, {g : GL (Fin N) ℂ | MvPolynomial.eval (glCoordAux g) P.1 = 0} := by
    ext g
    simp only [zariskiClosureSubgroup, SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Subgroup.mem_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun P ↦ h2 P.1 P.2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun P hP ↦ h2 ⟨P, hP⟩⟩⟩
  rw [hset]
  exact hG_closed.inter <|
    isClosed_iInter fun P ↦ isClosed_eq (continuous_mvPoly_eval_glCoord P.1) continuous_const

private theorem glCoordAux_realToC {N : ℕ} (g : GL (Fin N) ℝ) :
    glCoordAux (realToC N g) = fun k ↦ ((glCoordAux g k : ℝ) : ℂ) := by
  funext k
  rw [glCoordAux_def, glCoordAux_def]
  cases k with
  | inl p => rfl
  | inr u =>
    cases u
    rw [← map_inv]
    exact (RingHom.map_det (algebraMap ℝ ℂ) g⁻¹.1).symm

private theorem realPoints_zariskiClosure_algebraic {N : ℕ} (G_alg S : Subgroup (GL (Fin N) ℂ))
    (halg : ∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ), ∀ g : GL (Fin N) ℂ,
      g ∈ G_alg ↔ ∀ P ∈ ℱ, MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux g) P = 0) :
    ∃ 𝒢 : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ), ∀ g : GL (Fin N) ℝ,
      g ∈ (zariskiClosureSubgroup G_alg S).comap (realToC N) ↔
        ∀ Q ∈ 𝒢, MvPolynomial.eval (glCoordAux g) Q = 0 := by
  obtain ⟨ℱ, hℱ⟩ := halg
  let I_S : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ) :=
    {P | ∀ s ∈ S, MvPolynomial.eval (glCoordAux s) P = 0}
  refine ⟨ℱ ∪ (rePoly '' I_S) ∪ (imPoly '' I_S), fun g ↦ ?_⟩
  have hreal_eval (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ) :
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux (realToC N g)) P =
        ((MvPolynomial.eval (glCoordAux g) P : ℝ) : ℂ) := by
    rw [glCoordAux_realToC]
    have h := (MvPolynomial.hom_eval₂ P (RingHom.id ℝ) (algebraMap ℝ ℂ) (glCoordAux g)).symm
    simpa only [RingHom.comp_id, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      Complex.coe_algebraMap] using h
  constructor
  · rintro ⟨hgG, hgI⟩ Q hQ
    rcases hQ with (hQ | ⟨P, hP, rfl⟩) | ⟨P, hP, rfl⟩
    · have h0 := (hℱ (realToC N g)).mp hgG Q hQ
      rw [hreal_eval Q] at h0
      exact Complex.ofReal_eq_zero.mp h0
    · rw [eval_rePoly, ← glCoordAux_realToC, hgI P hP, Complex.zero_re]
    · rw [eval_imPoly, ← glCoordAux_realToC, hgI P hP, Complex.zero_im]
  · intro hQ
    refine ⟨(hℱ (realToC N g)).mpr fun P hP ↦ ?_, fun P hP ↦ ?_⟩
    · rw [hreal_eval P, hQ P (Or.inl (Or.inl hP)), Complex.ofReal_zero]
    · apply Complex.ext
      · rw [Complex.zero_re, glCoordAux_realToC, ← eval_rePoly]
        exact hQ (rePoly P) (Or.inl (Or.inr ⟨P, hP, rfl⟩))
      · rw [Complex.zero_im, glCoordAux_realToC, ← eval_imPoly]
        exact hQ (imPoly P) (Or.inr ⟨P, hP, rfl⟩)

/-! ### Step C: Real identity component containment `G ≤ H_ℝ` -/

private theorem realPointsIdentityComponent_le_of_lattice {N : ℕ}
    (G H_ℝ : Subgroup (GL (Fin N) ℝ))
    (hG_closed : IsClosed (G : Set (GL (Fin N) ℝ)))
    (hG_conn : IsConnected (G : Set (GL (Fin N) ℝ)))
    (hss : LieAlgebra.IsSemisimple ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (hnc : ∀ K : Subgroup G, K.Normal → IsCompact (K : Set G) → (K : Set G).Finite)
    [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup G} (hΓ : Γ.IsMeasureLattice μ)
    (hH_alg : ∃ 𝒢 : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ), ∀ g : GL (Fin N) ℝ,
      g ∈ H_ℝ ↔ ∀ Q ∈ 𝒢, MvPolynomial.eval (glCoordAux g) Q = 0)
    (hΓ_sub : ∀ γ : G, γ ∈ Γ → γ.1 ∈ H_ℝ) :
    G ≤ H_ℝ := by
  by_contra hnot
  have hH_ne : H_ℝ ≠ ⊤ := fun htop ↦ hnot (htop ▸ le_top)
  obtain ⟨M, ρ, p₀, hp₀⟩ := exists_chevalley_projStabilizer H_ℝ hH_alg hH_ne
  let _ : ConnectedSpace G := isConnected_iff_connectedSpace.mp hG_conn
  let ρ_G : G →ₜ* GL (Fin M) ℝ :=
    ρ.comp { toMonoidHom := G.subtype, continuous_toFun := continuous_subtype_val }
  have _ : LocallyCompactSpace (Matrix (Fin N) (Fin N) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℝ))
  have _ : LocallyCompactSpace (GL (Fin N) ℝ) :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have _ : LocallyCompactSpace G := hG_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_isMeasureLattice hΓ
  have _ : μ.IsInvInvariant := ⟨by
    let c : ℝ≥0∞ := Measure.haarScalarFactor μ.inv μ
    have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
    have μeq : μ = c ^ 2 • μ := by
      have hmap2 : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
        rw [← Measure.inv_def μ, hc, Measure.map_smul _ (by fun_prop), ← Measure.inv_def μ, hc,
          smul_smul, pow_two]
      rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hmap2
      simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using hmap2
    have K : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
    have hc2 : c ^ 2 = 1 ^ 2 := (ENNReal.mul_left_inj
      ((isOpen_interior.measure_pos μ K.interior_nonempty).trans_le
        (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne).mp
      (by conv_rhs => rw [μeq]; simp)
    rw [hc, (ENNReal.pow_right_strictMono two_ne_zero).injective hc2, one_smul]⟩
  have _ : Countable Γ := hΓ.countable
  obtain ⟨𝓕, h𝓕⟩ := hΓ.hasFundamentalDomain
  have h𝓕_inv : IsFundamentalDomain Γ.op (Inv.inv ⁻¹' 𝓕) μ :=
    h𝓕.preimage_of_equiv ((Measure.measurePreserving_inv μ).quasiMeasurePreserving)
      ((Subgroup.equivOp Γ).bijective.comp inv_involutive.bijective) fun γ x ↦ by
      change (x * (γ : G)⁻¹)⁻¹ = (γ : G) * x⁻¹; rw [mul_inv_rev, inv_inv]
  have hμ_inv_eq : μ (Inv.inv ⁻¹' 𝓕) = μ 𝓕 :=
    (Measure.measurePreserving_inv μ).measure_preimage h𝓕.nullMeasurableSet
  let _ : MeasurableSpace (G ⧸ Γ) := Quotient.instMeasurableSpace
  have _ : OpensMeasurableSpace (G ⧸ Γ) := ⟨MeasurableSpace.generateFrom_le fun s hs ↦
    measurableSet_quotient.mpr (hs.preimage QuotientGroup.continuous_mk).measurableSet⟩
  have _ : MeasurableConstSMul G (G ⧸ Γ) := QuotientGroup.instMeasurableConstSMulQuotient
  let ν_quot : Measure (G ⧸ Γ) := QuotientGroup.quotientProbMeasure Γ μ (Inv.inv ⁻¹' 𝓕)
  have _ : IsProbabilityMeasure ν_quot := QuotientGroup.isProbabilityMeasure_quotientProbMeasure
    (hμ_inv_eq ▸ h𝓕.covolume_eq_volume μ ▸ hΓ.covolume_ne_zero)
    (hμ_inv_eq ▸ h𝓕.covolume_eq_volume μ ▸ hΓ.covolume_ne_top)
  have _ : SMulInvariantMeasure G (G ⧸ Γ) ν_quot :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure h𝓕_inv
  let Φ : G ⧸ Γ → ProjSpace M := Quotient.lift (fun g : G ↦ glProjAct (ρ_G g) p₀) fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ Γ := (QuotientGroup.leftRel_apply).mp hab
    have hfix : glProjAct (ρ_G (a⁻¹ * b)) p₀ = p₀ := (hp₀ (a⁻¹ * b : G).1).mpr (hΓ_sub _ hmem)
    calc glProjAct (ρ_G a) p₀
        = glProjAct (ρ_G a) (glProjAct (ρ_G (a⁻¹ * b)) p₀) := by rw [hfix]
      _ = glProjAct (ρ_G (a * (a⁻¹ * b))) p₀ := by rw [← glProjAct_mul, ← map_mul]
      _ = glProjAct (ρ_G b) p₀ := by simp
  have hΦ_meas : Measurable Φ := fun s hs ↦
    measurableSet_quotient.mpr
      ((continuous_glProjAct.comp (ρ_G.continuous.prodMk continuous_const)).measurable hs)
  have hΦ_equiv (g : G) (q : G ⧸ Γ) : Φ (g • q) = glProjAct (ρ_G g) (Φ q) :=
    Quotient.inductionOn q fun x ↦ by
      change glProjAct (ρ_G (g * x)) p₀ = glProjAct (ρ_G g) (glProjAct (ρ_G x) p₀)
      rw [map_mul, glProjAct_mul]
  let ν : Measure (ProjSpace M) := Measure.map Φ ν_quot
  have _ : IsProbabilityMeasure ν := inferInstance
  have hν_inv (g : G) : Measure.map (glProjAct (ρ_G g)) ν = ν := by
    have hact_meas : Measurable (glProjAct (ρ_G g)) :=
      (continuous_glProjAct.comp (continuous_const.prodMk continuous_id)).measurable
    rw [Measure.map_map hact_meas hΦ_meas]
    have hcomp : glProjAct (ρ_G g) ∘ Φ = Φ ∘ (g • ·) := funext fun q ↦ (hΦ_equiv g q).symm
    rw [hcomp, ← Measure.map_map hΦ_meas (measurable_const_smul g),
      (MeasureTheory.measurePreserving_smul g ν_quot).map_eq]
  obtain ⟨W, d, hd_pos, E, ρW, hW_pos, hW_inv, hE_range, hρ_inter, hpre⟩ :=
    exists_invariant_subspace_precompact ρ_G ν hν_inv
  have hρW_one : ∀ g : G, ρW g = 1 :=
    trivial_of_projectivelyPrecompact G hG_closed hG_conn hss hnc hd_pos ρW hpre
  have hpre_ne : (Φ ⁻¹' projSubspace W).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [Measure.map_apply hΦ_meas (isClosed_projSubspace W).measurableSet, hemp,
      measure_empty] at hW_pos
    exact lt_irrefl 0 hW_pos
  obtain ⟨q₀, hq₀⟩ := hpre_ne
  obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q₀
  have hp₀_mem : p₀ ∈ projSubspace W := by
    have hmem : glProjAct (ρ_G g₀) p₀ ∈ projSubspace W := hq₀
    rw [← hW_inv g₀] at hmem
    exact (glProjAct_mem_projSubspace_iff (ρ_G g₀) W p₀).mp hmem
  obtain ⟨u, hu_dot, hp₀_eq⟩ := exists_unit_vecMulVec_of_projSpace p₀
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_dot
  have hp₀_vec : p₀ = projOfVec u hu_ne := Subtype.ext (by simp [projOfVec_val, hp₀_eq, hu_dot])
  have huW : u ∈ W := (mem_projSubspace_of_vecMulVec_iff hu_dot hp₀_eq).mp hp₀_mem
  rw [← hE_range] at huW
  obtain ⟨v, rfl⟩ := huW
  apply hnot
  intro g hg
  have hfix_vec : (ρ_G ⟨g, hg⟩).1.mulVec (E.mulVec v) = E.mulVec v := by
    calc (ρ_G ⟨g, hg⟩).1.mulVec (E.mulVec v)
        = ((ρ_G ⟨g, hg⟩).1 * E).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = (E * (ρW ⟨g, hg⟩).1).mulVec v := congrArg (fun M ↦ M.mulVec v) (hρ_inter ⟨g, hg⟩)
      _ = E.mulVec v := by rw [hρW_one ⟨g, hg⟩, Units.val_one, Matrix.mul_one]
  have hfix_p₀ : glProjAct (ρ g) p₀ = p₀ := by
    change glProjAct (ρ_G ⟨g, hg⟩) p₀ = p₀
    rw [hp₀_vec, glProjAct_projOfVec (ρ_G ⟨g, hg⟩) hu_ne (hfix_vec.symm ▸ hu_ne)]
    congr 1
  exact (hp₀ g).mp hfix_p₀

/-! ### Step D: Complexification lift `G ≤ H_ℝ → G_alg ≤ H_ℂ` -/

private theorem analyticAt_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) z₀)
  | @insert a t ha ih =>
    have h1 : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem analyticAt_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) z₀)
  | @insert a t ha ih =>
    have h1 : (fun z ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem analyticOnNhd_eval_expUnit {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ MvPolynomial.eval (glCoordAux (TauCeti.expUnit (z • A))) P) Set.univ := by
  intro z₀ _
  have hcoord (k : Fin N × Fin N ⊕ Unit) :
      AnalyticAt ℂ (fun z : ℂ ↦ glCoordAux (TauCeti.expUnit (z • A)) k) z₀ := by
    cases k with
    | inl p =>
      have heq : (fun z : ℂ ↦ glCoordAux (TauCeti.expUnit (z • A)) (Sum.inl p)) =
          fun z : ℂ ↦ NormedSpace.exp (z • A) p.1 p.2 :=
        funext fun z ↦ by rw [glCoordAux_def, TauCeti.expUnit_coe]
      rw [heq]
      exact analyticAt_exp_entry A p.1 p.2 z₀
    | inr u =>
      cases u
      have hdet_eq :
          (fun z : ℂ ↦ glCoordAux (TauCeti.expUnit (z • A)) (Sum.inr ())) =
            fun z : ℂ ↦ ∑ σ : Equiv.Perm (Fin N),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ i : Fin N, NormedSpace.exp (z • (-A)) (σ i) i := by
        funext z
        rw [glCoordAux_def, ← TauCeti.expUnit_neg, ← smul_neg, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Units.smul_def, zsmul_eq_mul, TauCeti.expUnit_coe]
      rw [hdet_eq]
      refine analyticAt_finset_sum fun σ _ ↦ analyticAt_const.mul ?_
      exact analyticAt_finset_prod fun i _ ↦ analyticAt_exp_entry (-A) (σ i) i z₀
  induction P using MvPolynomial.induction_on with
  | C c =>
    have heq : (fun z : ℂ ↦
        MvPolynomial.eval (glCoordAux (TauCeti.expUnit (z • A))) (MvPolynomial.C c)) =
        fun _ ↦ c := funext fun z ↦ MvPolynomial.eval_C c
    rw [heq]
    exact analyticAt_const
  | add P Q hP hQ =>
    have heq : (fun z : ℂ ↦
        MvPolynomial.eval (glCoordAux (TauCeti.expUnit (z • A))) (P + Q)) =
        fun z ↦ MvPolynomial.eval (glCoordAux (TauCeti.expUnit (z • A))) P +
          MvPolynomial.eval (glCoordAux (TauCeti.expUnit (z • A))) Q :=
      funext fun z ↦ map_add _ P Q
    rw [heq]
    exact hP.add hQ
  | mul_X P k hP =>
    have heq : (fun z : ℂ ↦
        MvPolynomial.eval (glCoordAux (TauCeti.expUnit (z • A))) (P * MvPolynomial.X k)) =
        fun z ↦ MvPolynomial.eval (glCoordAux (TauCeti.expUnit (z • A))) P *
          glCoordAux (TauCeti.expUnit (z • A)) k :=
      funext fun z ↦ by rw [map_mul, MvPolynomial.eval_X]
    rw [heq]
    exact hP.mul (hcoord k)

private theorem eval_expUnit_eq_zero_of_forall_real {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ)
    (hreal : ∀ t : ℝ, MvPolynomial.eval (glCoordAux (TauCeti.expUnit (t • A))) P = 0) :
    ∀ z : ℂ, MvPolynomial.eval (glCoordAux (TauCeti.expUnit (z • A))) P = 0 := by
  let f : ℂ → ℂ := fun z ↦ MvPolynomial.eval (glCoordAux (TauCeti.expUnit (z • A))) P
  have hf_an : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_eval_expUnit A P
  have htend : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have hreal_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim
  have hmem_cl : (0 : ℂ) ∈ closure ({z : ℂ | f z = 0} \ {0}) := by
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ⟨?_, ?_⟩)
    · change MvPolynomial.eval
        (glCoordAux (TauCeti.expUnit (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • A))) P = 0
      have hsm : (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • A) = (((n + 1 : ℕ) : ℝ)⁻¹) • A := by
        ext i j; simp [Matrix.smul_apply, Complex.real_smul]
      rw [hsm]
      exact hreal ((n + 1 : ℕ) : ℝ)⁻¹
    · simp only [Set.mem_singleton_iff, Complex.ofReal_eq_zero, inv_eq_zero]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  intro z
  exact hf_an.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ
    (Set.mem_univ 0) hmem_cl (Set.mem_univ z)

private theorem units_map_expUnit {R₁ R₂ : Type*} [NormedRing R₁] [NormedAlgebra ℝ R₁]
    [CompleteSpace R₁] [NormedRing R₂] [NormedAlgebra ℝ R₂] [CompleteSpace R₂]
    (f : R₁ →+* R₂) (hf_cont : Continuous f) (hf_smul : ∀ (r : ℝ) (B : R₁), f (r • B) = r • f B)
    (M : R₁) :
    Units.map f.toMonoidHom (TauCeti.expUnit M) = TauCeti.expUnit (f M) := by
  have hsum : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (f M) ^ n) (f (NormedSpace.exp M)) := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map f.toAddMonoidHom hf_cont
    have hfun : (⇑f.toAddMonoidHom ∘ fun n : ℕ ↦ (n !⁻¹ : ℝ) • M ^ n) =
        fun n : ℕ ↦ (n !⁻¹ : ℝ) • (f M) ^ n := by
      funext n
      change f ((n !⁻¹ : ℝ) • M ^ n) = (n !⁻¹ : ℝ) • (f M) ^ n
      rw [hf_smul, map_pow]
    rw [hfun] at h1
    exact h1
  have hexp : f (NormedSpace.exp M) = NormedSpace.exp (f M) :=
    hsum.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (f M))
  apply Units.ext
  change f (TauCeti.expUnit M : R₁) = (TauCeti.expUnit (f M) : R₂)
  rw [TauCeti.expUnit_coe, TauCeti.expUnit_coe, hexp]

private theorem conjGL_expUnit {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    conjGL N (TauCeti.expUnit M) = TauCeti.expUnit (M.map (starRingEnd ℂ)) := by
  simpa only [conjGL, RingHom.mapMatrix_apply] using
    units_map_expUnit (RingHom.mapMatrix (starRingEnd ℂ))
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply i)))
      (fun r B ↦ by
        ext i j
        change starRingEnd ℂ ((r : ℂ) * B i j) = (r : ℂ) * starRingEnd ℂ (B i j)
        rw [map_mul, Complex.conj_ofReal])
      M

private theorem realToC_expUnit {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    realToC N (TauCeti.expUnit M) = TauCeti.expUnit (M.map (algebraMap ℝ ℂ)) := by
  simpa only [realToC, RingHom.mapMatrix_apply] using
    units_map_expUnit (RingHom.mapMatrix (algebraMap ℝ ℂ))
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i)))
      (fun r B ↦ by
        ext i j
        change ((r * B i j : ℝ) : ℂ) = (r : ℂ) * ((B i j : ℝ) : ℂ)
        push_cast; rfl)
      M

private theorem conjGL_mem_of_realAlgebraic {N : ℕ} (G_alg : Subgroup (GL (Fin N) ℂ))
    (halg : ∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ), ∀ g : GL (Fin N) ℂ,
      g ∈ G_alg ↔ ∀ P ∈ ℱ, MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux g) P = 0)
    {g : GL (Fin N) ℂ} (hg : g ∈ G_alg) :
    conjGL N g ∈ G_alg := by
  obtain ⟨ℱ, hℱ⟩ := halg
  have hcoord : glCoordAux (conjGL N g) = fun k ↦ starRingEnd ℂ (glCoordAux g k) := by
    funext k
    rw [glCoordAux_def, glCoordAux_def]
    cases k with
    | inl p => rfl
    | inr u =>
      cases u
      rw [← map_inv]
      exact (RingHom.map_det (starRingEnd ℂ) g⁻¹.1).symm
  refine (hℱ _).mpr fun P hP ↦ ?_
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext r; exact Complex.conj_ofReal r
  have hev := MvPolynomial.hom_eval₂ P (algebraMap ℝ ℂ) (starRingEnd ℂ) (glCoordAux g)
  rw [hcomp] at hev
  rw [hcoord, ← hev, (hℱ g).mp hg P hP, map_zero]

private theorem expUnit_mem_realIdComp_of_forall_real {N : ℕ} (G_alg : Subgroup (GL (Fin N) ℂ))
    (X : Matrix (Fin N) (Fin N) ℝ)
    (hX : ∀ t : ℝ, TauCeti.expUnit (t • X) ∈ G_alg.comap (realToC N)) (t : ℝ) :
    TauCeti.expUnit (t • X) ∈
      (Subgroup.connectedComponentOfOne (G_alg.comap (realToC N))).map
        (G_alg.comap (realToC N)).subtype := by
  let G_ℝ := G_alg.comap (realToC N)
  let γ : ℝ → G_ℝ := fun s ↦ ⟨TauCeti.expUnit (s • X), hX s⟩
  have hγ_cont : Continuous γ :=
    (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)).subtype_mk _
  have hconn_img : IsConnected (Set.range γ) := by
    rw [← Set.image_univ]
    exact isConnected_univ.image γ hγ_cont.continuousOn
  have h1_mem : (1 : G_ℝ) ∈ Set.range γ :=
    ⟨0, Subtype.ext (by simp [γ, TauCeti.expUnit_zero])⟩
  have hsub : Set.range γ ⊆ connectedComponent (1 : G_ℝ) :=
    hconn_img.isPreconnected.subset_connectedComponent h1_mem
  refine ⟨γ t, ?_, rfl⟩
  exact Subgroup.mem_connectedComponentOfOne_iff.mpr (hsub ⟨t, rfl⟩)

private theorem complexification_lift {N : ℕ} (G_alg S : Subgroup (GL (Fin N) ℂ))
    (halg : ∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ), ∀ g : GL (Fin N) ℂ,
      g ∈ G_alg ↔ ∀ P ∈ ℱ, MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux g) P = 0)
    (hconn : IsConnected (G_alg : Set (GL (Fin N) ℂ)))
    (hG_le : (Subgroup.connectedComponentOfOne (G_alg.comap (realToC N))).map
      (G_alg.comap (realToC N)).subtype ≤
      (zariskiClosureSubgroup G_alg S).comap (realToC N)) :
    G_alg ≤ zariskiClosureSubgroup G_alg S := by
  let R_ℂ := Matrix (Fin N) (Fin N) ℂ
  let H_ℂ := zariskiClosureSubgroup G_alg S
  have hG_alg_closed : IsClosed (G_alg : Set (GL (Fin N) ℂ)) := isClosed_of_realAlgebraic G_alg halg
  have hH_ℂ_closed : IsClosed (H_ℂ : Set (GL (Fin N) ℂ)) :=
    isClosed_zariskiClosureSubgroup G_alg S hG_alg_closed
  let 𝔤_ℂ := TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R_ℂ)) G_alg
  obtain ⟨dG_ℂ⟩ : Nonempty (TauCeti.Lie.EmbeddedLieSubgroupData
      (I := 𝓘(ℝ, R_ℂ)) G_alg 𝔤_ℂ.toSubmodule) :=
    ⟨TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, R_ℂ)) hG_alg_closed⟩
  let _ : ConnectedSpace G_alg := isConnected_iff_connectedSpace.mp hconn
  let _ : ChartedSpace 𝔤_ℂ.toSubmodule G_alg := dG_ℂ.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔤_ℂ.toSubmodule) ∞ G_alg := dG_ℂ.lieGroup
  let _ : FiniteDimensional ℝ 𝔤_ℂ.toSubmodule := inferInstance
  let eG : LeftInvariantDerivation 𝓘(ℝ, 𝔤_ℂ.toSubmodule) G_alg ≃ₗ⁅ℝ⁆ 𝔤_ℂ :=
    dG_ℂ.lieEquivLieSubalgebraOfSubgroup
  let K : Subgroup G_alg := H_ℂ.comap G_alg.subtype
  have htop : (⊤ : Subgroup G_alg) ≤ K := by
    rw [← TauCeti.closure_range_lieExp_eq_top (I := 𝓘(ℝ, 𝔤_ℂ.toSubmodule)) (G := G_alg),
      Subgroup.closure_le]
    rintro _ ⟨Z, rfl⟩
    let A : R_ℂ := (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)) (eG Z).1
    have hcoe_Z : ((lieExp (I := 𝓘(ℝ, 𝔤_ℂ.toSubmodule)) Z : G_alg) : GL (Fin N) ℂ) =
        TauCeti.expUnit A := by
      have h := dG_ℂ.coe_lieExp_smul Z 1
      rw [dG_ℂ.subtypeVal_apply, one_smul, one_smul] at h
      apply Units.ext
      rw [TauCeti.expUnit_coe]
      exact h.trans (congrArg NormedSpace.exp (by
        rw [← dG_ℂ.lieEquivLieSubalgebraOfSubgroup_apply Z,
          ← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]))
    change ((lieExp (I := 𝓘(ℝ, 𝔤_ℂ.toSubmodule)) Z : G_alg) : GL (Fin N) ℂ) ∈ H_ℂ
    rw [hcoe_Z]
    have hA_mem : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)).symm A ∈ 𝔤_ℂ := by
      rw [show A = (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)) (eG Z).1 from rfl,
        LieEquiv.symm_apply_apply]
      exact (eG Z).2
    have hA_real : ∀ t : ℝ, TauCeti.expUnit (t • A) ∈ G_alg :=
      (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        hG_alg_closed A).mp hA_mem
    obtain ⟨ℱ, hℱ⟩ := halg
    have hA_ℂ : ∀ z : ℂ, TauCeti.expUnit (z • A) ∈ G_alg := by
      intro z
      refine (hℱ _).mpr fun P hP ↦ ?_
      rw [MvPolynomial.eval₂_eq_eval_map]
      exact eval_expUnit_eq_zero_of_forall_real A (MvPolynomial.map (algebraMap ℝ ℂ) P)
        (fun t ↦ by
          rw [← MvPolynomial.eval₂_eq_eval_map]
          exact (hℱ _).mp (hA_real t) P hP) z
    have hnegIA_mem :
        (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)).symm ((-Complex.I) • A) ∈ 𝔤_ℂ := by
      refine (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        hG_alg_closed _).mpr fun t ↦ ?_
      have heq : t • ((-Complex.I) • A) = ((t : ℂ) * (-Complex.I)) • A := by
        ext i j
        change (t : ℝ) • ((-Complex.I) * A i j) = ((t : ℂ) * (-Complex.I)) * A i j
        rw [Complex.real_smul, mul_assoc]
      rw [heq]
      exact hA_ℂ _
    let Aconj : R_ℂ := A.map (starRingEnd ℂ)
    have hAconj_mem : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)).symm Aconj ∈ 𝔤_ℂ := by
      refine (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        hG_alg_closed _).mpr fun t ↦ ?_
      have h1 := conjGL_mem_of_realAlgebraic G_alg ⟨ℱ, hℱ⟩ (hA_real t)
      rw [conjGL_expUnit] at h1
      have hsm : (t • A).map (starRingEnd ℂ) = t • Aconj := by
        ext i j
        change starRingEnd ℂ ((t : ℂ) * A i j) = (t : ℂ) * starRingEnd ℂ (A i j)
        rw [map_mul, Complex.conj_ofReal]
      rwa [hsm] at h1
    have hIAconj_mem :
        (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)).symm (Complex.I • Aconj) ∈ 𝔤_ℂ := by
      refine (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        hG_alg_closed _).mpr fun t ↦ ?_
      have h1 := conjGL_mem_of_realAlgebraic G_alg ⟨ℱ, hℱ⟩ (hA_ℂ ((t : ℂ) * (-Complex.I)))
      rw [conjGL_expUnit] at h1
      have hsm : (((t : ℂ) * (-Complex.I)) • A).map (starRingEnd ℂ) =
          t • (Complex.I • Aconj) := by
        ext i j
        change starRingEnd ℂ ((t : ℂ) * (-Complex.I) * A i j) =
          (t : ℂ) * (Complex.I * starRingEnd ℂ (A i j))
        simp [map_mul, Complex.conj_ofReal, mul_assoc]
      rwa [hsm] at h1
    let X_ℝ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (A i j).re
    let Y_ℝ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (A i j).im
    have hX_eq : X_ℝ.map (algebraMap ℝ ℂ) = (2 : ℝ)⁻¹ • (A + Aconj) := by
      ext i j
      change ((A i j).re : ℂ) = (2 : ℝ)⁻¹ • (A i j + starRingEnd ℂ (A i j))
      rw [Complex.real_smul]
      apply Complex.ext <;> simp; ring
    have hY_eq : Y_ℝ.map (algebraMap ℝ ℂ) = (2 : ℝ)⁻¹ • ((-Complex.I) • A + Complex.I • Aconj) := by
      ext i j
      change ((A i j).im : ℂ) =
        (2 : ℝ)⁻¹ • ((-Complex.I) * A i j + Complex.I * starRingEnd ℂ (A i j))
      rw [Complex.real_smul]
      apply Complex.ext <;> simp; ring
    have hX_lieG : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)).symm
        (X_ℝ.map (algebraMap ℝ ℂ)) ∈ 𝔤_ℂ := by
      rw [hX_eq, map_smul, map_add]
      exact 𝔤_ℂ.smul_mem _ (𝔤_ℂ.add_mem hA_mem hAconj_mem)
    have hY_lieG : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)).symm
        (Y_ℝ.map (algebraMap ℝ ℂ)) ∈ 𝔤_ℂ := by
      rw [hY_eq, map_smul, map_add]
      exact 𝔤_ℂ.smul_mem _ (𝔤_ℂ.add_mem hnegIA_mem hIAconj_mem)
    have hmap_smul (r : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
        (r • M).map (algebraMap ℝ ℂ) = r • M.map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Matrix.smul_apply, Complex.real_smul]
    have hX_H : ∀ t : ℝ, TauCeti.expUnit (t • X_ℝ.map (algebraMap ℝ ℂ)) ∈ H_ℂ := by
      intro t
      have hrealG : ∀ s : ℝ, TauCeti.expUnit (s • X_ℝ) ∈ G_alg.comap (realToC N) := by
        intro s
        change realToC N (TauCeti.expUnit (s • X_ℝ)) ∈ G_alg
        rw [realToC_expUnit, hmap_smul]
        exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
          hG_alg_closed _).mp hX_lieG s
      have hmemH : TauCeti.expUnit (t • X_ℝ) ∈ H_ℂ.comap (realToC N) :=
        hG_le (expUnit_mem_realIdComp_of_forall_real G_alg X_ℝ hrealG t)
      simpa only [Subgroup.mem_comap, realToC_expUnit, hmap_smul] using hmemH
    have hY_H : ∀ t : ℝ, TauCeti.expUnit (t • Y_ℝ.map (algebraMap ℝ ℂ)) ∈ H_ℂ := by
      intro t
      have hrealG : ∀ s : ℝ, TauCeti.expUnit (s • Y_ℝ) ∈ G_alg.comap (realToC N) := by
        intro s
        change realToC N (TauCeti.expUnit (s • Y_ℝ)) ∈ G_alg
        rw [realToC_expUnit, hmap_smul]
        exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
          hG_alg_closed _).mp hY_lieG s
      have hmemH : TauCeti.expUnit (t • Y_ℝ) ∈ H_ℂ.comap (realToC N) :=
        hG_le (expUnit_mem_realIdComp_of_forall_real G_alg Y_ℝ hrealG t)
      simpa only [Subgroup.mem_comap, realToC_expUnit, hmap_smul] using hmemH
    have hY_H_ℂ : ∀ z : ℂ, TauCeti.expUnit (z • Y_ℝ.map (algebraMap ℝ ℂ)) ∈ H_ℂ := by
      intro z
      refine ⟨(hℱ _).mpr fun P hP ↦ ?_, fun P hP ↦ ?_⟩
      · rw [MvPolynomial.eval₂_eq_eval_map]
        exact eval_expUnit_eq_zero_of_forall_real _ (MvPolynomial.map (algebraMap ℝ ℂ) P)
          (fun t ↦ by
            rw [← MvPolynomial.eval₂_eq_eval_map]
            exact (hℱ _).mp (hY_H t).1 P hP) z
      · exact eval_expUnit_eq_zero_of_forall_real _ P (fun t ↦ (hY_H t).2 P hP) z
    have hX_lieH := (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
      hH_ℂ_closed _).mpr hX_H
    have hIY_lieH : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)).symm
        (Complex.I • Y_ℝ.map (algebraMap ℝ ℂ)) ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R_ℂ)) H_ℂ := by
      refine (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        hH_ℂ_closed _).mpr fun t ↦ ?_
      have heq : t • (Complex.I • Y_ℝ.map (algebraMap ℝ ℂ)) =
          ((t : ℂ) * Complex.I) • Y_ℝ.map (algebraMap ℝ ℂ) := by
        ext i j; simp [Matrix.smul_apply, Complex.real_smul, mul_assoc]
      rw [heq]
      exact hY_H_ℂ _
    have hA_split : A = X_ℝ.map (algebraMap ℝ ℂ) + Complex.I • Y_ℝ.map (algebraMap ℝ ℂ) := by
      ext i j
      change A i j = ((A i j).re : ℂ) + Complex.I * ((A i j).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    have hA_lieH : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R_ℂ)).symm A ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R_ℂ)) H_ℂ := by
      rw [hA_split, map_add]
      exact (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R_ℂ)) H_ℂ).add_mem hX_lieH hIY_lieH
    have hA_lineH := (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
      hH_ℂ_closed A).mp hA_lieH 1
    simpa only [one_smul] using hA_lineH
  intro g hg
  exact htop (Subgroup.mem_top (⟨g, hg⟩ : G_alg))

/-- Complete proof under standard Lean axioms of **Borel's Zariski Density Theorem** for a lattice
`Γ` in the
identity component `G = G_alg(ℝ)°` of the real points of a connected real linear algebraic
subgroup `G_alg ≤ GL (Fin N) ℂ` whose Lie algebra is semisimple and which has no infinite compact
normal subgroups. -/
theorem borel_zariskiDensity_proof {N : ℕ} (G_alg : Subgroup (GL (Fin N) ℂ))
    (G_ℝ G : Subgroup (GL (Fin N) ℝ))
    (hG_ℝ : G_ℝ = G_alg.comap (Units.map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom))
    (hG : G = (Subgroup.connectedComponentOfOne G_ℝ).map G_ℝ.subtype)
    (halg : ∃ ℱ : Set (MvPolynomial (Fin N × Fin N ⊕ Unit) ℝ), ∀ g : GL (Fin N) ℂ,
      g ∈ G_alg ↔ ∀ P ∈ ℱ, MvPolynomial.eval₂ (algebraMap ℝ ℂ) (glCoordAux g) P = 0)
    (hconn : IsConnected (G_alg : Set (GL (Fin N) ℂ)))
    (hss : LieAlgebra.IsSemisimple ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) G))
    (hnc : ∀ K : Subgroup G, K.Normal → IsCompact (K : Set G) → (K : Set G).Finite)
    [mG : MeasurableSpace G] [bG : BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup G} (hΓ : Γ.IsMeasureLattice μ) :
    ((fun γ : G ↦
        Units.map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom γ.1) '' (Γ : Set G)) ⊆
      (G_alg : Set (GL (Fin N) ℂ)) ∧
    ∀ P : MvPolynomial (Fin N × Fin N ⊕ Unit) ℂ,
      (∀ s ∈ ((fun γ : G ↦
          Units.map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom γ.1) '' (Γ : Set G)),
        MvPolynomial.eval (glCoordAux s) P = 0) →
      ∀ g ∈ G_alg, MvPolynomial.eval (glCoordAux g) P = 0 := by
  subst hG hG_ℝ
  let G_ℝ := G_alg.comap (Units.map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom)
  let G := (Subgroup.connectedComponentOfOne G_ℝ).map G_ℝ.subtype
  have hG_sub : G ≤ G_ℝ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hG_alg_closed : IsClosed (G_alg : Set (GL (Fin N) ℂ)) := isClosed_of_realAlgebraic G_alg halg
  obtain ⟨_, hG_closed, hG_conn⟩ := isClosed_and_connected_realIdComp G_alg hG_alg_closed
  let S : Subgroup (GL (Fin N) ℂ) := (Γ.map G.subtype).map (realToC N)
  have hS_coe : (S : Set (GL (Fin N) ℂ)) =
      (fun γ : G ↦ Units.map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom γ.1) ''
        (Γ : Set G) := by
    ext x
    simp only [S, realToC, Subgroup.coe_map, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩; exact ⟨γ, hγ, rfl⟩
    · rintro ⟨γ, hγ, rfl⟩; exact ⟨γ.1, ⟨γ, hγ, rfl⟩, rfl⟩
  have hS_le : S ≤ G_alg := by
    rintro _ ⟨_, ⟨γ, _, rfl⟩, rfl⟩
    exact hG_sub γ.2
  let H_ℂ : Subgroup (GL (Fin N) ℂ) := zariskiClosureSubgroup G_alg S
  let H_ℝ : Subgroup (GL (Fin N) ℝ) := H_ℂ.comap (realToC N)
  have hH_ℝ_alg := realPoints_zariskiClosure_algebraic G_alg S halg
  have hΓ_sub_H : ∀ γ : G, γ ∈ Γ → γ.1 ∈ H_ℝ := by
    intro γ hγ
    refine ⟨hG_sub γ.2, fun P hP ↦ hP (realToC N γ.1) ?_⟩
    exact ⟨γ.1, ⟨γ, hγ, rfl⟩, rfl⟩
  have hG_le_H : G ≤ H_ℝ :=
    @realPointsIdentityComponent_le_of_lattice N G H_ℝ hG_closed hG_conn hss hnc mG bG μ _ _ Γ
      hΓ hH_ℝ_alg hΓ_sub_H
  have hG_alg_le : G_alg ≤ H_ℂ := complexification_lift G_alg S halg hconn hG_le_H
  refine ⟨fun x hx ↦ hS_le (by rw [← SetLike.mem_coe, hS_coe]; exact hx), fun P hP g hg ↦ ?_⟩
  exact (hG_alg_le hg).2 P fun s hs ↦ hP s (by rw [← hS_coe]; exact hs)

end BorelDensityProof

end Dynamics
