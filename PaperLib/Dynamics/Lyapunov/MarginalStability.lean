module

public import PaperLib.Analysis.ODE.LocalStability
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Marginal Stability, Semisimple Imaginary Eigenvalues, and Semidefinite Lyapunov Equations

This module develops the linear-algebraic characterization of continuous-time marginal stability
for real matrices $A \in \mathbb{R}^{n \times n}$:

$$\exists H \succ 0,\ H A + A^{\mathsf{T}} H \preceq 0 \iff
  \mathrm{Re}(\mathrm{spec}(A)) \le 0 \text{ and every eigenvalue } \lambda \text{ with }
  \mathrm{Re}(\lambda) = 0 \text{ is semisimple}.$$

## Main declarations

- `Matrix.IsSemisimpleComplexEigenvalue`: predicate asserting that a complex eigenvalue $\lambda$
  of a real matrix $A$ is semisimple, i.e., $\ker((A_{\mathbb{C}} - \lambda I)^2) =
  \ker(A_{\mathbb{C}} - \lambda I)$ (equivalently, geometric multiplicity equals algebraic
  multiplicity and no nontrivial Jordan block occurs at $\lambda$).
- `Matrix.isSemisimpleComplexEigenvalue_iff_finrank_eq_rootMultiplicity`: equivalence between
  kernel stabilization at order $1$ and equality of geometric and algebraic multiplicities.
- `Matrix.exists_posDef_lyapunovSemidef_iff`: necessary and sufficient spectral condition for
  existence of a symmetric positive-definite matrix $H \succ 0$ solving $HA + A^{\mathsf{T}} H
  \preceq 0$.
- `Matrix.not_exists_posDef_lyapunovSemidef_jordanBlockZero`: sharpness witness showing the
  nilpotent Jordan block $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ admits no $H \succ 0$
  with $HA + A^{\mathsf{T}} H \preceq 0$.
-/

@[expose] public section

open Filter Matrix Polynomial Set Submodule
open scoped InnerProductSpace

namespace Matrix

section SemisimpleDefs

variable {n : ℕ}

/-- The complexified linear endomorphism on `Fin n → ℂ` induced by a real matrix `A`. -/
noncomputable def complexEnd (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.End ℂ (Fin n → ℂ) :=
  (A.map (algebraMap ℝ ℂ)).mulVecLin

/-- A complex scalar `lam : ℂ` is a **semisimple eigenvalue** of a real matrix `A` if
`ker((A_ℂ - lam • I)^2) = ker(A_ℂ - lam • I)` (no nontrivial Jordan block at `lam`). -/
def IsSemisimpleComplexEigenvalue (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) : Prop :=
  LinearMap.ker ((A.complexEnd - lam • LinearMap.id) ^ 2) =
    LinearMap.ker (A.complexEnd - lam • LinearMap.id)

/-- Definitional unfolding of `Matrix.IsSemisimpleComplexEigenvalue`. -/
theorem isSemisimpleComplexEigenvalue_def (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) :
    IsSemisimpleComplexEigenvalue A lam =
      (LinearMap.ker ((A.complexEnd - lam • LinearMap.id) ^ 2) =
        LinearMap.ker (A.complexEnd - lam • LinearMap.id)) := rfl

/-- Characterization of `Matrix.IsSemisimpleComplexEigenvalue`. -/
@[grind =]
theorem isSemisimpleComplexEigenvalue_iff {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ} :
    IsSemisimpleComplexEigenvalue A lam ↔
      LinearMap.ker ((A.complexEnd - lam • LinearMap.id) ^ 2) =
        LinearMap.ker (A.complexEnd - lam • LinearMap.id) := Iff.rfl

private lemma ker_le_ker_pow_of_pos {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.ker T ≤ LinearMap.ker (T ^ k) := by
  rcases k with _ | m
  · omega
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [pow_succ, mul_apply_eq_comp, hx, map_zero]

private lemma ker_pow_eq_ker_of_ker_sq_eq_ker {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (h2 : LinearMap.ker (T ^ 2) = LinearMap.ker T) :
    ∀ k : ℕ, 1 ≤ k → LinearMap.ker (T ^ k) = LinearMap.ker T := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hx' : (T ^ m) (T x) = 0 := by
        have hpow : T ^ (m + 1) = (T ^ m) * T := pow_succ T m
        rw [hpow, mul_apply_eq_comp] at hx
        exact hx
      have hTx : T x ∈ LinearMap.ker (T ^ m) := hx'
      rw [ih, LinearMap.mem_ker] at hTx
      have hT2 : x ∈ LinearMap.ker (T ^ 2) := by
        rw [LinearMap.mem_ker, sq, mul_apply_eq_comp]
        exact hTx
      rwa [h2, LinearMap.mem_ker] at hT2
    · exact ker_le_ker_pow_of_pos T (Nat.le_succ_of_le hm)

/-- In finite dimensions, `Matrix.IsSemisimpleComplexEigenvalue A lam` holds if and only if the
geometric multiplicity `finrank ℂ ker(A_ℂ - lam • I)` equals the algebraic multiplicity
`rootMultiplicity lam (A.charpoly.map (algebraMap ℝ ℂ))`. -/
theorem isSemisimpleComplexEigenvalue_iff_finrank_eq_rootMultiplicity
    (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) :
    IsSemisimpleComplexEigenvalue A lam ↔
      Module.finrank ℂ (LinearMap.ker (A.complexEnd - lam • LinearMap.id)) =
        (A.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity lam := by
  have hchar : A.complexEnd.charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    dsimp [complexEnd]
    rw [Matrix.charpoly_mulVecLin, ← Complex.coe_algebraMap, Matrix.charpoly_map]
  have hgen_dim : Module.finrank ℂ (A.complexEnd.genEigenspace lam ⊤) =
      (A.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity lam := by
    rw [← hchar]
    exact LinearMap.finrank_maxGenEigenspace_eq A.complexEnd lam
  rw [← hgen_dim, isSemisimpleComplexEigenvalue_iff]
  refine ⟨fun h2 ↦ ?_, fun hdim ↦ ?_⟩
  · have htop : A.complexEnd.genEigenspace lam ⊤ =
        LinearMap.ker (A.complexEnd - lam • LinearMap.id) := by
      ext x
      rw [Module.End.mem_genEigenspace_top]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨1, by simpa using hx⟩⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [LinearMap.mem_ker, pow_zero, one_apply_eq_self] at hk
        subst hk; simp
      · exact (ker_pow_eq_ker_of_ker_sq_eq_ker _ h2 k hkpos) ▸ hk
    rw [htop]
  · have hle : LinearMap.ker (A.complexEnd - lam • LinearMap.id) ≤
        A.complexEnd.genEigenspace lam ⊤ := by
      intro x hx
      rw [Module.End.mem_genEigenspace_top]
      exact ⟨1, by simpa using hx⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle hdim
    apply le_antisymm
    · intro x hx
      have hmem : x ∈ A.complexEnd.genEigenspace lam ⊤ :=
        Module.End.mem_genEigenspace_top.mpr ⟨2, hx⟩
      rwa [← heq] at hmem
    · exact ker_le_ker_pow_of_pos _ (by norm_num)

end SemisimpleDefs

section MarginalStabilityTheorem

variable {n : ℕ}

private lemma re_star_dotProduct_map_mulVec
    (M : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℂ) :
    (star u ⬝ᵥ ((M.map (algebraMap ℝ ℂ)) *ᵥ w)).re =
      ∑ i : Fin n, ∑ j : Fin n,
        ((u i).re * (M i j * (w j).re) + (u i).im * (M i j * (w j).im)) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
    Complex.coe_algebraMap, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, neg_mul, sub_neg_eq_add, Finset.mul_sum, Finset.sum_add_distrib]

private lemma im_star_dotProduct_map_mulVec
    (M : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℂ) :
    (star u ⬝ᵥ ((M.map (algebraMap ℝ ℂ)) *ᵥ w)).im =
      ∑ i : Fin n, ∑ j : Fin n,
        ((u i).re * (M i j * (w j).im) - (u i).im * (M i j * (w j).re)) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
    Complex.coe_algebraMap, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, neg_zero, neg_mul, sub_eq_add_neg, Finset.mul_sum, Finset.sum_add_distrib]

private lemma complex_quadForm_nonpos_of_posSemidef_neg
    {H A : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hneg : (-(H * A + Aᵀ * H)).PosSemidef) (v : Fin n → ℂ) :
    (star v ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v))).re ≤ 0 := by
  let x : Fin n → ℝ := fun i ↦ (v i).re
  let y : Fin n → ℝ := fun i ↦ (v i).im
  have hx_nonneg : 0 ≤ x ⬝ᵥ ((-(H * A + Aᵀ * H)) *ᵥ x) := by
    simpa using (posSemidef_iff_dotProduct_mulVec.mp hneg).2 x
  have hy_nonneg : 0 ≤ y ⬝ᵥ ((-(H * A + Aᵀ * H)) *ᵥ y) := by
    simpa using (posSemidef_iff_dotProduct_mulVec.mp hneg).2 y
  have hH_T : Hᵀ = H := by
    ext i j
    have := congrFun (congrFun hH j) i
    simpa using this.symm
  have hquad_symm : ∀ z : Fin n → ℝ,
      z ⬝ᵥ ((-(H * A + Aᵀ * H)) *ᵥ z) = -2 * (z ⬝ᵥ ((H * A) *ᵥ z)) := by
    intro z
    rw [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add]
    have htr : z ⬝ᵥ ((Aᵀ * H) *ᵥ z) = z ⬝ᵥ ((H * A) *ᵥ z) := by
      calc z ⬝ᵥ ((Aᵀ * H) *ᵥ z) = z ⬝ᵥ (Aᵀ *ᵥ (H *ᵥ z)) := by rw [Matrix.mulVec_mulVec]
        _ = (z ᵥ* Aᵀ) ⬝ᵥ (H *ᵥ z) := Matrix.dotProduct_mulVec z Aᵀ (H *ᵥ z)
        _ = (A *ᵥ z) ⬝ᵥ (H *ᵥ z) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = (H *ᵥ z) ⬝ᵥ (A *ᵥ z) := dotProduct_comm _ _
        _ = (z ᵥ* Hᵀ) ⬝ᵥ (A *ᵥ z) := by
            conv_lhs => rw [← Matrix.transpose_transpose H, Matrix.mulVec_transpose]
        _ = z ⬝ᵥ (Hᵀ *ᵥ (A *ᵥ z)) := (Matrix.dotProduct_mulVec z Hᵀ (A *ᵥ z)).symm
        _ = z ⬝ᵥ ((H * A) *ᵥ z) := by rw [hH_T, Matrix.mulVec_mulVec]
    linarith
  have hmap_mul : (H.map (algebraMap ℝ ℂ)) *ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) =
      ((H * A).map (algebraMap ℝ ℂ)) *ᵥ v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  have hre_id :
      (star v ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v))).re =
        x ⬝ᵥ ((H * A) *ᵥ x) + y ⬝ᵥ ((H * A) *ᵥ y) := by
    rw [hmap_mul, re_star_dotProduct_map_mulVec]
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib, x, y]
  rw [hre_id]
  have hx' := hquad_symm x
  have hy' := hquad_symm y
  linarith

private lemma complex_posDef_pos {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {v : Fin n → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ v)).re := by
  let x : Fin n → ℝ := fun i ↦ (v i).re
  let y : Fin n → ℝ := fun i ↦ (v i).im
  have hre_id :
      (star v ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ v)).re =
        x ⬝ᵥ (H *ᵥ x) + y ⬝ᵥ (H *ᵥ y) := by
    rw [re_star_dotProduct_map_mulVec]
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib, x, y]
  rw [hre_id]
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv
    ext i
    apply Complex.ext
    · exact congrFun hboth.1 i
    · exact congrFun hboth.2 i
  rcases hxy_ne with hx | hy
  · exact add_pos_of_pos_of_nonneg (hH.dotProduct_mulVec_pos hx)
      (hH.posSemidef.dotProduct_mulVec_nonneg y)
  · exact add_pos_of_nonneg_of_pos (hH.posSemidef.dotProduct_mulVec_nonneg x)
      (hH.dotProduct_mulVec_pos hy)

private noncomputable def realPartPoly (p : ℝ[X]) (P : ℂ → Prop) [DecidablePred P] : ℝ[X] :=
  let qC : ℂ[X] := (((p.map (algebraMap ℝ ℂ)).roots.filter P).map fun r ↦ X - C r).prod
  qC.sum fun k z ↦ Polynomial.monomial k z.re

private lemma realPartPoly_map_complex {p : ℝ[X]} (_hp : p.Monic) (P : ℂ → Prop) [DecidablePred P]
    (hP_conj : ∀ z : ℂ, P (star z) ↔ P z) :
    (realPartPoly p P).map (algebraMap ℝ ℂ) =
      (((p.map (algebraMap ℝ ℂ)).roots.filter P).map fun r ↦ X - C r).prod := by
  let qC : ℂ[X] := (((p.map (algebraMap ℝ ℂ)).roots.filter P).map fun r ↦ X - C r).prod
  have hqC_conj : qC.map (starRingEnd ℂ) = qC := by
    dsimp [qC]
    rw [Polynomial.map_multiset_prod]
    congr 1
    rw [Multiset.map_map]
    have hroots_conj :
        Multiset.map (starRingEnd ℂ) ((p.map (algebraMap ℝ ℂ)).roots.filter P) =
          (p.map (algebraMap ℝ ℂ)).roots.filter P := by
      have hmap_roots : Multiset.map (starRingEnd ℂ) (p.map (algebraMap ℝ ℂ)).roots =
          (p.map (algebraMap ℝ ℂ)).roots := by
        have hself : (p.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = p.map (algebraMap ℝ ℂ) := by
          ext k; simp
        have hcard : Multiset.card (p.map (algebraMap ℝ ℂ)).roots =
            (p.map (algebraMap ℝ ℂ)).natDegree :=
          (IsAlgClosed.splits (p.map (algebraMap ℝ ℂ))).natDegree_eq_card_roots.symm
        have hbij := Polynomial.roots_map_of_injective_of_card_eq_natDegree
          (f := starRingEnd ℂ) (RingHom.injective _) hcard
        rw [hself] at hbij
        exact hbij
      have h1 := (Multiset.filter_map P (starRingEnd ℂ) (p.map (algebraMap ℝ ℂ)).roots).symm
      rw [hmap_roots] at h1
      have hpred : P ∘ starRingEnd ℂ = P :=
        funext fun z ↦ propext (by simpa using hP_conj z)
      simp only [hpred] at h1
      exact h1
    calc Multiset.map ((Polynomial.map (starRingEnd ℂ)) ∘ fun r ↦ X - C r)
          ((p.map (algebraMap ℝ ℂ)).roots.filter P)
        = Multiset.map ((fun r ↦ X - C r) ∘ starRingEnd ℂ)
            ((p.map (algebraMap ℝ ℂ)).roots.filter P) := by
          refine Multiset.map_congr rfl fun r _ ↦ ?_
          simp
      _ = Multiset.map (fun r ↦ X - C r)
            (Multiset.map (starRingEnd ℂ) ((p.map (algebraMap ℝ ℂ)).roots.filter P)) := by
          rw [Multiset.map_map]
      _ = Multiset.map (fun r ↦ X - C r) ((p.map (algebraMap ℝ ℂ)).roots.filter P) := by
          rw [hroots_conj]
  ext k
  have hcoeff_re : (realPartPoly p P).coeff k = (qC.coeff k).re := by
    dsimp [realPartPoly, qC]
    rw [Polynomial.coeff_sum]
    simp only [Polynomial.sum_def, Polynomial.coeff_monomial_apply]
    by_cases hk_supp : k ∈ qC.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hxk; simp [hxk]
      · intro h; exact absurd hk_supp h
    · have hk0 : qC.coeff k = 0 := Polynomial.notMem_support_iff.mp hk_supp
      dsimp [qC] at hk0
      rw [hk0, Complex.zero_re]
      exact Finset.sum_eq_zero fun n hn ↦ ite_eq_right fun h : n = k ↦ hk_supp (h ▸ hn)
  rw [Polynomial.coeff_map, Complex.coe_algebraMap, hcoeff_re]
  have hk : star (qC.coeff k) = qC.coeff k := by
    have h := congrArg (fun f : ℂ[X] ↦ f.coeff k) hqC_conj
    simpa only [Polynomial.coeff_map, starRingEnd_apply] using h
  dsimp [qC] at hk ⊢
  rw [Complex.ext_iff] at hk
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im, Complex.conj_im] at hk ⊢
    linarith

private lemma aeval_poly_apply_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {v : V} {lam : ℂ} (hv : T v = lam • v) (q : ℝ[X]) :
    aeval T q v = aeval lam q • v := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq, add_smul]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, mul_apply_eq_comp,
      IsScalarTower.algebraMap_apply ℝ ℂ (Module.End ℂ V) a,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Complex.coe_algebraMap]
    have hpow : ∀ m : ℕ, (T ^ m) v = lam ^ m • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hv, smul_smul,
          mul_comm (lam ^ m) lam, ← pow_succ']
    rw [hpow k, smul_smul]

private lemma aeval_comm_self {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (q : ℝ[X]) (y : V) :
    aeval T q (T y) = T (aeval T q y) := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k a =>
    rw [aeval_monomial, mul_apply_eq_comp, mul_apply_eq_comp,
      IsScalarTower.algebraMap_apply ℝ ℂ (Module.End ℂ V) a,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, one_apply_eq_self, map_smul]
    congr 1
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihk]

private lemma exists_posDef_lyapunovSemidef_of_spectral (A : Matrix (Fin n) (Fin n) ℝ)
    (hre : ∀ lam : ℂ, aeval lam A.charpoly = 0 → lam.re ≤ 0)
    (hss : ∀ lam : ℂ, aeval lam A.charpoly = 0 → lam.re = 0 →
      IsSemisimpleComplexEigenvalue A lam) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ, H.PosDef ∧ (-(H * A + Aᵀ * H)).PosSemidef := by
  classical
  let pA : ℝ[X] := A.charpoly
  have hpA_monic : pA.Monic := Matrix.charpoly_monic A
  let ps : ℝ[X] := realPartPoly pA (fun z : ℂ ↦ z.re < 0)
  let pc : ℝ[X] := realPartPoly pA (fun z : ℂ ↦ z.re = 0)
  have hps_map : ps.map (algebraMap ℝ ℂ) =
      (((pA.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.re < 0)).map fun r ↦ X - C r).prod :=
    realPartPoly_map_complex hpA_monic _ (fun z ↦ by simp)
  have hpc_map : pc.map (algebraMap ℝ ℂ) =
      (((pA.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.re = 0)).map fun r ↦ X - C r).prod :=
    realPartPoly_map_complex hpA_monic _ (fun z ↦ by simp)
  have hprod_pA : ps * pc = pA := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _)
    rw [Polynomial.map_mul, hps_map, hpc_map]
    have hsplit : (pA.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
    have hprod_all := hsplit.eq_prod_roots
    rw [(hpA_monic.map (algebraMap ℝ ℂ)).leadingCoeff, C_1, one_mul] at hprod_all
    have hfilter : (pA.map (algebraMap ℝ ℂ)).roots =
        (pA.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.re < 0) +
          (pA.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.re = 0) := by
      ext z
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
      by_cases hmem : z ∈ (pA.map (algebraMap ℝ ℂ)).roots
      · have hne0 : pA.map (algebraMap ℝ ℂ) ≠ 0 := (hpA_monic.map (algebraMap ℝ ℂ)).ne_zero
        have haev : aeval z A.charpoly = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]
          exact (Polynomial.mem_roots hne0).mp hmem
        have hz_le := hre z haev
        rcases lt_or_eq_of_le hz_le with hlt | heq
        · simp [hlt, hlt.ne]
        · simp [heq]
      · simp [Multiset.count_eq_zero.mpr hmem]
    conv_rhs => rw [hprod_all, hfilter, Multiset.map_add, Multiset.prod_add]
  have hcoprime : IsCoprime ps pc := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnot
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root ((EuclideanDomain.gcd ps pc).map (algebraMap ℝ ℂ))
      (fun hdeg ↦ hnot (Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
        rwa [Polynomial.degree_map] at hdeg))
    have hdvd_s : z ∈ (((pA.map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ ↦ w.re < 0)).map
        fun r ↦ X - C r).prod.roots := by
      have hdvd1 : (EuclideanDomain.gcd ps pc).map (algebraMap ℝ ℂ) ∣ ps.map (algebraMap ℝ ℂ) :=
        Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_left ps pc)
      rw [hps_map] at hdvd1
      have hne0 : (((pA.map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ ↦ w.re < 0)).map
          fun r ↦ X - C r).prod ≠ 0 :=
        Multiset.prod_ne_zero
          (by intro h; obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp h; exact X_sub_C_ne_zero r hr)
      exact (Polynomial.mem_roots hne0).mpr
        (Polynomial.dvd_iff_isRoot.mp (dvd_trans (Polynomial.dvd_iff_isRoot.mpr hz) hdvd1))
    have hdvd_c : z ∈ (((pA.map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ ↦ w.re = 0)).map
        fun r ↦ X - C r).prod.roots := by
      have hdvd2 : (EuclideanDomain.gcd ps pc).map (algebraMap ℝ ℂ) ∣ pc.map (algebraMap ℝ ℂ) :=
        Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_right ps pc)
      rw [hpc_map] at hdvd2
      have hne0 : (((pA.map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ ↦ w.re = 0)).map
          fun r ↦ X - C r).prod ≠ 0 :=
        Multiset.prod_ne_zero
          (by intro h; obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp h; exact X_sub_C_ne_zero r hr)
      exact (Polynomial.mem_roots hne0).mpr
        (Polynomial.dvd_iff_isRoot.mp (dvd_trans (Polynomial.dvd_iff_isRoot.mpr hz) hdvd2))
    rw [Polynomial.roots_multiset_prod_X_sub_C, Multiset.mem_filter] at hdvd_s hdvd_c
    linarith [hdvd_s.2, hdvd_c.2]
  obtain ⟨u, v, huv⟩ := hcoprime
  let AC : Module.End ℂ (Fin n → ℂ) := A.complexEnd
  have hpA_ann : aeval AC pA = 0 := by
    have hchar : AC.charpoly = pA.map (algebraMap ℝ ℂ) := by
      dsimp [AC, complexEnd]
      rw [Matrix.charpoly_mulVecLin, ← Complex.coe_algebraMap, Matrix.charpoly_map]
    have hch := LinearMap.aeval_self_charpoly AC
    rw [hchar, Polynomial.aeval_map_algebraMap] at hch
    exact hch
  let PsC : Module.End ℂ (Fin n → ℂ) := aeval AC (v * pc)
  let PcC : Module.End ℂ (Fin n → ℂ) := aeval AC (u * ps)
  have hsum_id : PsC + PcC = 1 := by
    dsimp [PsC, PcC]
    rw [← map_add, add_comm, huv, map_one]
  let TsC : Module.End ℂ (LinearMap.range PsC) :=
    LinearMap.restrict AC (fun x hx ↦ by
      rcases hx with ⟨y, rfl⟩
      exact ⟨AC y, aeval_comm_self AC (v * pc) y⟩)
  let TsR : Module.End ℝ ((LinearMap.range PsC).restrictScalars ℝ) :=
    TsC.restrictScalars ℝ
  let dS : ℕ := Module.finrank ℝ ((LinearMap.range PsC).restrictScalars ℝ)
  let bS : Module.Basis (Fin dS) ℝ ((LinearMap.range PsC).restrictScalars ℝ) :=
    Module.finBasis ℝ ((LinearMap.range PsC).restrictScalars ℝ)
  let MS : Matrix (Fin dS) (Fin dS) ℝ := LinearMap.toMatrix bS bS TsR
  have hMS_hurwitz : MS.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro lam w hw_ne hMw
    let y₁ : (LinearMap.range PsC).restrictScalars ℝ := ∑ j : Fin dS, (w j).re • bS j
    let y₂ : (LinearMap.range PsC).restrictScalars ℝ := ∑ j : Fin dS, (w j).im • bS j
    have hy_or : y₁ ≠ 0 ∨ y₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hre0 : ∀ j : Fin dS, (w j).re = 0 := fun j ↦
        Fintype.linearIndependent_iff.mp bS.linearIndependent (fun i ↦ (w i).re) hboth.1 j
      have him0 : ∀ j : Fin dS, (w j).im = 0 := fun j ↦
        Fintype.linearIndependent_iff.mp bS.linearIndependent (fun i ↦ (w i).im) hboth.2 j
      apply hw_ne
      ext j
      exact Complex.ext (hre0 j) (him0 j)
    have hcoeff : ∀ i : Fin dS,
        ∑ j : Fin dS, MS i j * w j = lam * w i := fun i ↦ by
      have h1 := congrFun hMw i
      simpa [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap] using h1
    have hfinsupp_sum_apply : ∀ (f : Fin dS → (Fin dS →₀ ℝ)) (i : Fin dS),
        (∑ j : Fin dS, f j) i = ∑ j : Fin dS, f j i := fun f i ↦ by
      induction (Finset.univ : Finset (Fin dS)) using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    have hTsR_y₁ : TsR y₁ = lam.re • y₁ - lam.im • y₂ := by
      apply bS.repr.injective
      ext i
      have hre_i := congrArg Complex.re (hcoeff i)
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at hre_i
      have hrep : ∀ j : Fin dS, bS.repr (TsR (bS j)) i = MS i j := fun j ↦ by
        simp [MS, LinearMap.toMatrix_apply]
      dsimp only [y₁, y₂]
      simp only [map_sub, map_sum, map_smul, Finsupp.coe_sub, Pi.sub_apply,
        hfinsupp_sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrep,
        bS.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_comm : ∑ j : Fin dS, (w j).re * MS i j = ∑ x : Fin dS, MS i x * (w x).re :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hTsR_y₂ : TsR y₂ = lam.im • y₁ + lam.re • y₂ := by
      apply bS.repr.injective
      ext i
      have him_i := congrArg Complex.im (hcoeff i)
      simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] at him_i
      have hrep : ∀ j : Fin dS, bS.repr (TsR (bS j)) i = MS i j := fun j ↦ by
        simp [MS, LinearMap.toMatrix_apply]
      dsimp only [y₁, y₂]
      simp only [map_add, map_sum, map_smul, Finsupp.coe_add, Pi.add_apply,
        hfinsupp_sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrep,
        bS.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_comm : ∑ j : Fin dS, (w j).im * MS i j = ∑ x : Fin dS, MS i x * (w x).im :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hAC_y₁ : AC ((y₁ : LinearMap.range PsC) : Fin n → ℂ) =
        (lam.re : ℂ) • ((y₁ : LinearMap.range PsC) : Fin n → ℂ) -
        (lam.im : ℂ) • ((y₂ : LinearMap.range PsC) : Fin n → ℂ) := by
      have h1 := congrArg (fun z : (LinearMap.range PsC).restrictScalars ℝ ↦
        ((z : LinearMap.range PsC) : Fin n → ℂ)) hTsR_y₁
      ext k
      have h1k : AC ((y₁ : LinearMap.range PsC) : Fin n → ℂ) k =
          (((lam.re • y₁ - lam.im • y₂ : (LinearMap.range PsC).restrictScalars ℝ) :
            LinearMap.range PsC) : Fin n → ℂ) k := congrFun h1 k
      simpa only [Pi.sub_apply, Pi.smul_apply, Submodule.coe_sub, Submodule.coe_smul,
        smul_eq_mul, Complex.real_smul] using h1k
    have hAC_y₂ : AC ((y₂ : LinearMap.range PsC) : Fin n → ℂ) =
        (lam.im : ℂ) • ((y₁ : LinearMap.range PsC) : Fin n → ℂ) +
        (lam.re : ℂ) • ((y₂ : LinearMap.range PsC) : Fin n → ℂ) := by
      have h1 := congrArg (fun z : (LinearMap.range PsC).restrictScalars ℝ ↦
        ((z : LinearMap.range PsC) : Fin n → ℂ)) hTsR_y₂
      ext k
      have h1k : AC ((y₂ : LinearMap.range PsC) : Fin n → ℂ) k =
          (((lam.im • y₁ + lam.re • y₂ : (LinearMap.range PsC).restrictScalars ℝ) :
            LinearMap.range PsC) : Fin n → ℂ) k := congrFun h1 k
      simpa only [Pi.add_apply, Pi.smul_apply, Submodule.coe_add, Submodule.coe_smul,
        smul_eq_mul, Complex.real_smul] using h1k
    have hmem_plus : ((y₁ : LinearMap.range PsC) : Fin n → ℂ) +
        Complex.I • ((y₂ : LinearMap.range PsC) : Fin n → ℂ) ∈ LinearMap.range PsC :=
      Submodule.add_mem _ (y₁ : LinearMap.range PsC).2
        (Submodule.smul_mem _ Complex.I (y₂ : LinearMap.range PsC).2)
    have hmem_minus : ((y₁ : LinearMap.range PsC) : Fin n → ℂ) -
        Complex.I • ((y₂ : LinearMap.range PsC) : Fin n → ℂ) ∈ LinearMap.range PsC :=
      Submodule.sub_mem _ (y₁ : LinearMap.range PsC).2
        (Submodule.smul_mem _ Complex.I (y₂ : LinearMap.range PsC).2)
    have heig_of_mem : ∀ (z : Fin n → ℂ) (μ : ℂ),
        z ∈ LinearMap.range PsC → z ≠ 0 → AC z = μ • z → μ.re < 0 := by
      intro z μ hz_mem hz_ne hAz
      have hps_ann : aeval AC ps z = 0 := by
        rcases hz_mem with ⟨y, rfl⟩
        change (aeval AC ps * PsC) y = 0
        dsimp [PsC]
        rw [← map_mul, show ps * (v * pc) = v * (ps * pc) by ring, map_mul, hprod_pA,
          hpA_ann, mul_zero, LinearMap.zero_apply]
      have hpoly_eig : aeval μ ps • z = 0 := by
        rw [← hps_ann]
        exact (aeval_poly_apply_eigenvector AC hAz ps).symm
      have hmu_root : aeval μ ps = 0 := (smul_eq_zero.mp hpoly_eig).resolve_right hz_ne
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hps_map] at hmu_root
      have hmem_roots : μ ∈ (((pA.map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ ↦ w.re < 0)).map
          fun r ↦ X - C r).prod.roots := by
        refine (Polynomial.mem_roots ?_).mpr hmu_root
        exact Multiset.prod_ne_zero
          (by intro h; obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp h; exact X_sub_C_ne_zero r hr)
      rw [Polynomial.roots_multiset_prod_X_sub_C, Multiset.mem_filter] at hmem_roots
      exact hmem_roots.2
    by_cases hplus : ((y₁ : LinearMap.range PsC) : Fin n → ℂ) +
        Complex.I • ((y₂ : LinearMap.range PsC) : Fin n → ℂ) ≠ 0
    · refine heig_of_mem _ lam hmem_plus hplus ?_
      rw [map_add, map_smul, hAC_y₁, hAC_y₂]
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc (lam.re : ℂ) * ((y₁ : LinearMap.range PsC) : Fin n → ℂ) k -
              (lam.im : ℂ) * ((y₂ : LinearMap.range PsC) : Fin n → ℂ) k +
              Complex.I * ((lam.im : ℂ) * ((y₁ : LinearMap.range PsC) : Fin n → ℂ) k +
                (lam.re : ℂ) * ((y₂ : LinearMap.range PsC) : Fin n → ℂ) k)
          = ((lam.re : ℂ) + (lam.im : ℂ) * Complex.I) *
              (((y₁ : LinearMap.range PsC) : Fin n → ℂ) k +
                Complex.I * ((y₂ : LinearMap.range PsC) : Fin n → ℂ) k) := by
            linear_combination -(((y₂ : LinearMap.range PsC) : Fin n → ℂ) k * (lam.im : ℂ)) *
              Complex.I_sq
        _ = lam * (((y₁ : LinearMap.range PsC) : Fin n → ℂ) k +
              Complex.I * ((y₂ : LinearMap.range PsC) : Fin n → ℂ) k) := by
            rw [Complex.re_add_im]
    · push Not at hplus
      have hminus : ((y₁ : LinearMap.range PsC) : Fin n → ℂ) -
          Complex.I • ((y₂ : LinearMap.range PsC) : Fin n → ℂ) ≠ 0 := by
        intro hm
        have hsum2 : (2 : ℂ) • ((y₁ : LinearMap.range PsC) : Fin n → ℂ) = 0 := by
          calc (2 : ℂ) • ((y₁ : LinearMap.range PsC) : Fin n → ℂ)
              = (((y₁ : LinearMap.range PsC) : Fin n → ℂ) +
                  Complex.I • ((y₂ : LinearMap.range PsC) : Fin n → ℂ)) +
                  (((y₁ : LinearMap.range PsC) : Fin n → ℂ) -
                    Complex.I • ((y₂ : LinearMap.range PsC) : Fin n → ℂ)) := by
                rw [two_smul]; abel
            _ = 0 := by rw [hplus, hm, add_zero]
        have hy₁0 : y₁ = 0 := Subtype.ext ((smul_eq_zero.mp hsum2).resolve_left (by norm_num))
        have hy₂I0 : Complex.I • ((y₂ : LinearMap.range PsC) : Fin n → ℂ) = 0 := by
          simpa [hy₁0] using hplus
        have hy₂0 : y₂ = 0 := Subtype.ext ((smul_eq_zero.mp hy₂I0).resolve_left Complex.I_ne_zero)
        rcases hy_or with h | h <;> exact h (by assumption)
      have hmu_lt := heig_of_mem _ (star lam) hmem_minus hminus ?_
      · simpa using hmu_lt
      · rw [map_sub, map_smul, hAC_y₁, hAC_y₂]
        ext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def]
        have hconj : starRingEnd ℂ lam = (lam.re : ℂ) - (lam.im : ℂ) * Complex.I :=
          Complex.ext (by simp) (by simp)
        rw [hconj]
        linear_combination -((lam.im : ℂ) * ((y₂ : LinearMap.range PsC) : Fin n → ℂ) k) *
          Complex.I_sq
  let eS : (Fin dS → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin dS) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dS ↦ ℝ)).symm
  let As : EuclideanSpace ℝ (Fin dS) →L[ℝ] EuclideanSpace ℝ (Fin dS) :=
    (eS : (Fin dS → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin dS)).comp
      ((LinearMap.toContinuousLinearMap MS.mulVecLin).comp
        (eS.symm : EuclideanSpace ℝ (Fin dS) →L[ℝ] (Fin dS → ℝ)))
  have hAs_hurwitz : As.IsHurwitzStable := by
    dsimp [As]
    rw [ContinuousLinearMap.isHurwitzStable_conj_iff]
    exact (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff MS).mpr hMS_hurwitz
  have hPc_eigenbasis : ∃ (d : ℕ) (b : Module.Basis (Fin d) ℂ (LinearMap.range PcC)),
      ∀ j : Fin d, ∃ lam : ℂ, lam.re = 0 ∧ AC (b j : Fin n → ℂ) = lam • (b j : Fin n → ℂ) := by
    let Tc : Module.End ℂ (LinearMap.range PcC) :=
      LinearMap.restrict AC (fun x hx ↦ by
        rcases hx with ⟨y, rfl⟩
        exact ⟨AC y, aeval_comm_self AC (u * ps) y⟩)
    have hTc_prop : ∀ (k : ℕ) (W : Submodule ℂ (LinearMap.range PcC)),
        Module.finrank ℂ W ≤ k →
        (∀ w ∈ W, Tc w ∈ W) →
        ∃ (d : ℕ) (b : Module.Basis (Fin d) ℂ W),
          ∀ j : Fin d, ∃ lam : ℂ, lam.re = 0 ∧ AC ((b j : LinearMap.range PcC) : Fin n → ℂ) =
            lam • ((b j : LinearMap.range PcC) : Fin n → ℂ) := by
      intro k
      induction k with
      | zero =>
        intro W hdim _
        have hdim0 : Module.finrank ℂ W = 0 := Nat.le_zero.mp hdim
        have hsub : Subsingleton W := Module.finrank_zero_iff.mp hdim0
        refine ⟨0, Module.Basis.empty W, fun j ↦ j.elim0⟩
      | succ m ih =>
        intro W hdim hW_inv
        rcases Nat.eq_zero_or_pos (Module.finrank ℂ W) with hdim0 | hdim_pos
        · have hsub : Subsingleton W := Module.finrank_zero_iff.mp hdim0
          refine ⟨0, Module.Basis.empty W, fun j ↦ j.elim0⟩
        · have hW_nontriv : Nontrivial W := Module.nontrivial_of_finrank_pos hdim_pos
          let TW : Module.End ℂ W := LinearMap.restrict Tc hW_inv
          obtain ⟨lam, hlam_eig⟩ := Module.End.exists_eigenvalue TW
          obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
            (Module.End.hasEigenvalue_iff.mp hlam_eig)
          rw [Module.End.mem_eigenspace_iff] at hv₀_mem
          have hv₀_AC : AC ((v₀ : LinearMap.range PcC) : Fin n → ℂ) =
              lam • ((v₀ : LinearMap.range PcC) : Fin n → ℂ) := by
            have h1 := congrArg (fun z : W ↦ ((z : LinearMap.range PcC) : Fin n → ℂ)) hv₀_mem
            simpa [TW, Tc] using h1
          have hv₀_C_ne : ((v₀ : LinearMap.range PcC) : Fin n → ℂ) ≠ 0 := fun h ↦
            hv₀_ne (Subtype.ext (Subtype.ext h))
          have hpc_ann : aeval AC pc ((v₀ : LinearMap.range PcC) : Fin n → ℂ) = 0 := by
            rcases v₀.1.2 with ⟨y, hy⟩
            rw [← hy]
            change (aeval AC pc * PcC) y = 0
            dsimp [PcC]
            rw [← map_mul, show pc * (u * ps) = u * (ps * pc) by ring, map_mul, hprod_pA,
              hpA_ann, mul_zero, LinearMap.zero_apply]
          have hlam_pc : aeval lam pc = 0 := by
            have h1 := aeval_poly_apply_eigenvector AC hv₀_AC pc
            rw [hpc_ann] at h1
            exact (smul_eq_zero.mp h1.symm).resolve_right hv₀_C_ne
          have hlam_re : lam.re = 0 := by
            rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpc_map] at hlam_pc
            have hmem_roots : lam ∈
                (((pA.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.re = 0)).map
                  fun r ↦ X - C r).prod.roots := by
              refine (Polynomial.mem_roots ?_).mpr hlam_pc
              exact Multiset.prod_ne_zero
                (by intro h; obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp h; exact X_sub_C_ne_zero r hr)
            rw [Polynomial.roots_multiset_prod_X_sub_C, Multiset.mem_filter] at hmem_roots
            exact hmem_roots.2
          have hlam_root : aeval lam A.charpoly = 0 := by
            change aeval lam pA = 0
            rw [← hprod_pA, map_mul, hlam_pc, mul_zero]
          let S : Module.End ℂ W := TW - lam • LinearMap.id
          let K : Submodule ℂ W := LinearMap.ker S
          let R : Submodule ℂ W := LinearMap.range S
          have hdisj : Disjoint K R := by
            rw [Submodule.disjoint_def]
            intro x hxK hxR
            rcases hxR with ⟨y, rfl⟩
            rw [LinearMap.mem_ker] at hxK
            have hy_ker2 : ((y : LinearMap.range PcC) : Fin n → ℂ) ∈
                LinearMap.ker ((AC - lam • LinearMap.id) ^ 2) := by
              rw [LinearMap.mem_ker, sq, mul_apply_eq_comp]
              have h1 := congrArg (fun z : W ↦ ((z : LinearMap.range PcC) : Fin n → ℂ)) hxK
              simpa [S, TW, Tc] using h1
            rw [hss lam hlam_root hlam_re, LinearMap.mem_ker] at hy_ker2
            apply Subtype.ext
            apply Subtype.ext
            simpa [S, TW, Tc] using hy_ker2
          have hcompl : IsCompl K R := by
            refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq K R
            have hbot : K ⊓ R = ⊥ := disjoint_iff.mp hdisj
            have hinf : Module.finrank ℂ ↥(K ⊓ R) = 0 := by
              rw [hbot]
              simp
            have hkn := LinearMap.finrank_range_add_finrank_ker S
            dsimp [K, R] at hsup hinf hkn ⊢
            omega
          have hR_inv : ∀ w ∈ R, TW w ∈ R := by
            intro w hw
            rcases hw with ⟨y, rfl⟩
            refine ⟨TW y, ?_⟩
            simp [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              map_sub, map_smul]
          have hR_dim : Module.finrank ℂ R ≤ m := by
            have hkn := LinearMap.finrank_range_add_finrank_ker S
            have hK_pos : 1 ≤ Module.finrank ℂ K := by
              have hv₀_K : v₀ ∈ K := by
                rw [LinearMap.mem_ker]
                simp [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hv₀_mem]
              have hK_ne : K ≠ ⊥ := fun hbot ↦ hv₀_ne (by simpa [hbot] using hv₀_K)
              exact Submodule.one_le_finrank_iff.mpr hK_ne
            dsimp [K, R] at hkn hK_pos ⊢
            omega
          let R' : Submodule ℂ (LinearMap.range PcC) := R.map W.subtype
          let eR : R ≃ₗ[ℂ] R' := Submodule.equivMapOfInjective W.subtype Subtype.val_injective R
          have hR'_dim : Module.finrank ℂ R' ≤ m := by
            rw [← eR.finrank_eq]
            exact hR_dim
          have hR'_inv : ∀ u ∈ R', Tc u ∈ R' := by
            intro u hu
            rcases Submodule.mem_map.mp hu with ⟨w, hwR, rfl⟩
            exact Submodule.mem_map.mpr ⟨TW w, hR_inv w hwR, rfl⟩
          obtain ⟨dR, bR', hbR'⟩ := ih R' hR'_dim hR'_inv
          let bR : Module.Basis (Fin dR) ℂ R := bR'.map eR.symm
          let dK := Module.finrank ℂ K
          let bK : Module.Basis (Fin dK) ℂ K := Module.finBasis ℂ K
          let eSum : Fin dK ⊕ Fin dR ≃ Fin (dK + dR) := finSumFinEquiv
          let bW : Module.Basis (Fin (dK + dR)) ℂ W :=
            ((bK.prod bR).map (Submodule.prodEquivOfIsCompl K R hcompl)).reindex eSum
          refine ⟨dK + dR, bW, fun j ↦ ?_⟩
          rcases eSum.surjective j with ⟨i | i, rfl⟩
          · refine ⟨lam, hlam_re, ?_⟩
            have hbi : bW (eSum (Sum.inl i)) = (bK i : W) := by
              simp [bW]
            rw [hbi]
            have hmemK : (bK i : W) ∈ K := (bK i).2
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at hmemK
            have h1 := congrArg (fun z : W ↦ ((z : LinearMap.range PcC) : Fin n → ℂ)) hmemK
            simpa [TW, Tc] using h1
          · have hbi : bW (eSum (Sum.inr i)) = (bR i : W) := by
              simp [bW]
            have hcoeR : (((bR i : R) : W) : LinearMap.range PcC) = (bR' i : R') :=
              congrArg Subtype.val (eR.apply_symm_apply (bR' i))
            rw [hbi, hcoeR]
            exact hbR' i
    obtain ⟨d, bTop, hbTop⟩ :=
      hTc_prop (Module.finrank ℂ (LinearMap.range PcC)) ⊤ (by simp) (fun _ _ ↦ trivial)
    exact ⟨d, bTop.map Submodule.topEquiv, fun j ↦ hbTop j⟩
  obtain ⟨d, bC, hbC⟩ := hPc_eigenbasis
  let toC : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun x i ↦ (x i : ℂ)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  have hPsC_real : ∀ x : Fin n → ℝ, PsC (toC x) ∈ LinearMap.range PsC := fun x ↦ ⟨toC x, rfl⟩
  have hPcC_real : ∀ x : Fin n → ℝ, PcC (toC x) ∈ LinearMap.range PcC := fun x ↦ ⟨toC x, rfl⟩
  let coordS : (Fin n → ℝ) → EuclideanSpace ℝ (Fin dS) := fun x ↦
    WithLp.toLp 2 (fun j : Fin dS ↦ bS.repr ⟨PsC (toC x), hPsC_real x⟩ j)
  let B : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y ↦
    As.lyapunovBilinForm (coordS x) (coordS y) +
      ∑ j : Fin d, (star (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j) *
        bC.repr ⟨PcC (toC y), hPcC_real y⟩ j).re
  have hB_symm : ∀ x y, B x y = B y x := fun x y ↦ by
    dsimp [B]
    rw [ContinuousLinearMap.lyapunovBilinForm_symm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hB_add_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y ↦ by
    dsimp [B]
    have hPs_add : coordS (x₁ + x₂) = coordS x₁ + coordS x₂ := by
      ext j
      have h1 : (⟨PsC (toC (x₁ + x₂)), hPsC_real (x₁ + x₂)⟩ :
          (LinearMap.range PsC).restrictScalars ℝ) =
          ⟨PsC (toC x₁), hPsC_real x₁⟩ + ⟨PsC (toC x₂), hPsC_real x₂⟩ := by
        ext i; simp [map_add]
      dsimp only [coordS]
      rw [h1]
      simp [map_add]
    have hPc_add : (⟨PcC (toC (x₁ + x₂)), hPcC_real (x₁ + x₂)⟩ : LinearMap.range PcC) =
        ⟨PcC (toC x₁), hPcC_real x₁⟩ + ⟨PcC (toC x₂), hPcC_real x₂⟩ := by
      ext i; simp [map_add]
    rw [hPs_add, hPc_add, hAs_hurwitz.lyapunovBilinForm_add_left, map_add]
    simp only [Finsupp.add_apply, map_add, add_mul, Complex.add_re, Finset.sum_add_distrib]
    ring
  have hB_smul_left : ∀ c : ℝ, ∀ x y, B (c • x) y = c * B x y := fun c x y ↦ by
    dsimp [B]
    have hPs_smul : coordS (c • x) = c • coordS x := by
      ext j
      have h1 : (⟨PsC (toC (c • x)), hPsC_real (c • x)⟩ :
          (LinearMap.range PsC).restrictScalars ℝ) =
          c • ⟨PsC (toC x), hPsC_real x⟩ := by
        ext i; simp [map_smul]
      dsimp only [coordS]
      rw [h1]
      simp [map_smul]
    have hPc_smul : (⟨PcC (toC (c • x)), hPcC_real (c • x)⟩ : LinearMap.range PcC) =
        (c : ℂ) • ⟨PcC (toC x), hPcC_real x⟩ := by
      ext i; simp [map_smul]
    rw [hPs_smul, hPc_smul, ContinuousLinearMap.lyapunovBilinForm_smul_left, map_smul,
      mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finsupp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    ring
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ B (Pi.single i 1) (Pi.single j 1)
  have hB_eq_dot : ∀ x y, B x y = x ⬝ᵥ (H *ᵥ y) := fun x y ↦ by
    have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by
      ext j; simp [Pi.single_apply]
    have hy : y = ∑ j : Fin n, y j • Pi.single j 1 := by
      ext i; simp [Pi.single_apply]
    have hB_sum_left : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ) (w : Fin n → ℝ),
        B (∑ i ∈ s, f i) w = ∑ i ∈ s, B (f i) w := by
      intro s f w
      induction s using Finset.induction_on with
      | empty =>
        have h0 : B 0 w = 0 := by simpa using hB_smul_left 0 0 w
        simpa using h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hB_add_left, ih, Finset.sum_insert ha]
    have hB_sum_right : ∀ (x' : Fin n → ℝ) (s : Finset (Fin n)) (g : Fin n → Fin n → ℝ),
        B x' (∑ j ∈ s, g j) = ∑ j ∈ s, B x' (g j) := fun x' s g ↦ by
      rw [hB_symm, hB_sum_left]
      exact Finset.sum_congr rfl fun j _ ↦ hB_symm _ _
    conv_lhs => rw [hx, hy]
    rw [hB_sum_left]
    simp_rw [hB_sum_right, hB_smul_left]
    have hsmul_r : ∀ (a : ℝ) (u v : Fin n → ℝ), B u (a • v) = a * B u v := fun a u v ↦ by
      rw [hB_symm, hB_smul_left, hB_symm]
    simp_rw [hsmul_r]
    simp only [dotProduct, mulVec, H, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨H, ?_, ?_⟩
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      simp only [conjTranspose_apply, star_trivial, H, Matrix.of_apply]
      exact hB_symm _ _
    · rw [← hB_eq_dot]
      dsimp [B]
      have h1 : 0 ≤ As.lyapunovBilinForm (coordS x) (coordS x) :=
        ContinuousLinearMap.lyapunovQuadratic_nonneg _ _
      have h2 : 0 ≤ ∑ j : Fin d, (star (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j) *
          bC.repr ⟨PcC (toC x), hPcC_real x⟩ j).re := by
        refine Finset.sum_nonneg fun j _ ↦ ?_
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
          sub_neg_eq_add]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      by_contra hle
      push Not at hle
      simp only [star_trivial] at hle
      simp only [Complex.star_def] at h2
      have h1_zero : As.lyapunovQuadratic (coordS x) = 0 := by
        change As.lyapunovBilinForm (coordS x) (coordS x) = 0
        linarith
      have h2_zero : ∑ j : Fin d, (star (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j) *
          bC.repr ⟨PcC (toC x), hPcC_real x⟩ j).re = 0 := by
        simp only [Complex.star_def]
        linarith
      have hPs_zero : PsC (toC x) = 0 := by
        have hlow := hAs_hurwitz.le_lyapunovQuadratic (coordS x)
        rw [h1_zero] at hlow
        have hcoord0 : coordS x = 0 := by
          have hc : (0 : ℝ) < 1 / (2 * (‖As‖ + 1)) := by positivity
          have hsq : ‖coordS x‖ ^ 2 ≤ 0 :=
            ((mul_nonpos_iff.mp hlow).resolve_right (fun ⟨h1, _⟩ ↦ not_le.mpr hc h1)).2
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
        have hrepr0 : bS.repr ⟨PsC (toC x), hPsC_real x⟩ = 0 := by
          ext j
          exact congrFun (congrArg WithLp.ofLp hcoord0) j
        exact congrArg Subtype.val (bS.repr.injective (hrepr0.trans (map_zero bS.repr).symm))
      have hPc_zero : PcC (toC x) = 0 := by
        have hrepr0 : bC.repr ⟨PcC (toC x), hPcC_real x⟩ = 0 := by
          ext j
          have hj := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by
            simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
              sub_neg_eq_add]
            exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) |>.mp h2_zero j
              (Finset.mem_univ j)
          simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
            sub_neg_eq_add] at hj
          apply Complex.ext
          · simp only [Finsupp.zero_apply, Complex.zero_re]
            nlinarith [mul_self_nonneg (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j).re,
              mul_self_nonneg (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j).im]
          · simp only [Finsupp.zero_apply, Complex.zero_im]
            nlinarith [mul_self_nonneg (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j).re,
              mul_self_nonneg (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j).im]
        exact congrArg Subtype.val (bC.repr.injective (hrepr0.trans (map_zero bC.repr).symm))
      have htoC_zero : toC x = 0 := by
        calc toC x = (PsC + PcC) (toC x) := by rw [hsum_id]; rfl
          _ = PsC (toC x) + PcC (toC x) := rfl
          _ = 0 := by rw [hPs_zero, hPc_zero, add_zero]
      apply hx
      ext i
      have hi := congrFun htoC_zero i
      exact Complex.ofReal_eq_zero.mp hi
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      have hH_symm : ∀ a b, H a b = H b a := fun a b ↦ hB_symm _ _
      simp only [conjTranspose_apply, star_trivial, Matrix.neg_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [hH_symm, mul_comm]
      abel
    · simp only [star_trivial, Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg,
        dotProduct_add, Right.nonneg_neg_iff]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hsymm_term : x ⬝ᵥ (Aᵀ *ᵥ (H *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [← hB_eq_dot x (A *ᵥ x), hsymm_term, ← hB_eq_dot (A *ᵥ x) x, hB_symm (A *ᵥ x) x,
        ← two_mul]
      suffices hnonpos : B x (A *ᵥ x) ≤ 0 by linarith
      dsimp [B]
      have htoC_mulVec : toC (A *ᵥ x) = AC (toC x) := by
        ext i
        simp [toC, AC, complexEnd, mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap]
      have hAs_eq : coordS (A *ᵥ x) = As (coordS x) := by
        ext j
        have hPs_Ax : bS.repr ⟨PsC (toC (A *ᵥ x)), hPsC_real (A *ᵥ x)⟩ =
            bS.repr (TsR ⟨PsC (toC x), hPsC_real x⟩) := by
          congr 1
          apply Subtype.ext
          dsimp only
          rw [htoC_mulVec]
          exact aeval_comm_self AC (v * pc) (toC x)
        have hmat := congrFun (LinearMap.toMatrix_mulVec_repr bS bS TsR
          ⟨PsC (toC x), hPsC_real x⟩) j
        dsimp only [coordS, As, eS, MS, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
          WithLp.ofLp_toLp, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
        rw [hPs_Ax]
        exact hmat.symm
      rw [hAs_eq]
      have hlyap := hAs_hurwitz.two_mul_lyapunovBilinForm_apply (coordS x)
      have hterm1 : As.lyapunovBilinForm (coordS x) (As (coordS x)) ≤ 0 := by
        nlinarith [sq_nonneg ‖coordS x‖]
      let lamOf : Fin d → ℂ := fun k ↦ Classical.choose (hbC k)
      have hterm2 : ∑ j : Fin d, (star (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j) *
          bC.repr ⟨PcC (toC (A *ᵥ x)), hPcC_real (A *ᵥ x)⟩ j).re = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        obtain ⟨lam_j, hlam_re, hbj_eig⟩ := hbC j
        have hPc_val : PcC (toC (A *ᵥ x)) = AC (PcC (toC x)) := by
          rw [htoC_mulVec, aeval_comm_self AC (u * ps) (toC x)]
        have hPc_Ax : (⟨PcC (toC (A *ᵥ x)), hPcC_real (A *ᵥ x)⟩ : LinearMap.range PcC) =
            ∑ k : Fin d, (bC.repr ⟨PcC (toC x), hPcC_real x⟩ k * lamOf k) • bC k := by
          apply Subtype.ext
          dsimp only
          rw [hPc_val]
          have hsum_x : (⟨PcC (toC x), hPcC_real x⟩ : LinearMap.range PcC) =
              ∑ k : Fin d, bC.repr ⟨PcC (toC x), hPcC_real x⟩ k • bC k :=
            (bC.sum_repr _).symm
          have hval_x : PcC (toC x) =
              ∑ k : Fin d, bC.repr ⟨PcC (toC x), hPcC_real x⟩ k • (bC k : Fin n → ℂ) := by
            simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum_x
          conv_lhs => rw [hval_x]
          rw [map_sum]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, (Classical.choose_spec (hbC k)).2, smul_smul]
        have hrepr_j : bC.repr ⟨PcC (toC (A *ᵥ x)), hPcC_real (A *ᵥ x)⟩ j =
            bC.repr ⟨PcC (toC x), hPcC_real x⟩ j * lamOf j := by
          rw [hPc_Ax, map_sum]
          simp [Module.Basis.repr_self, Finsupp.single_apply]
        rw [hrepr_j]
        have hlam_eq : lamOf j = lam_j := by
          have h1 : AC (bC j : Fin n → ℂ) = lamOf j • (bC j : Fin n → ℂ) :=
            (Classical.choose_spec (hbC j)).2
          rw [hbj_eig] at h1
          have hbj_ne : (bC j : Fin n → ℂ) ≠ 0 := fun h ↦
            bC.ne_zero j (Subtype.ext h)
          exact (smul_left_injective ℂ hbj_ne h1).symm
        rw [hlam_eq]
        have hprod_re : (star (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j) *
            (bC.repr ⟨PcC (toC x), hPcC_real x⟩ j * lam_j)).re = 0 := by
          simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
            Complex.conj_im, hlam_re]
          ring
        exact hprod_re
      simp only [Complex.star_def] at hterm2
      linarith

/-- **Marginal Stability and Semidefinite Lyapunov Equations** (Lemma 3.8): for a real square
matrix `A : Matrix (Fin n) (Fin n) ℝ`, there exists a symmetric positive-definite matrix `H ≻ 0`
such that `-(H * A + Aᵀ * H) ⪰ 0` (`H * A + Aᵀ * H ⪯ 0`) if and only if every complex eigenvalue
`lam` of `A` satisfies `lam.re ≤ 0` and every eigenvalue `lam` with `lam.re = 0` is semisimple. -/
theorem exists_posDef_lyapunovSemidef_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ H : Matrix (Fin n) (Fin n) ℝ, H.PosDef ∧ (-(H * A + Aᵀ * H)).PosSemidef) ↔
      (∀ lam : ℂ, aeval lam A.charpoly = 0 → lam.re ≤ 0) ∧
        (∀ lam : ℂ, aeval lam A.charpoly = 0 → lam.re = 0 →
          IsSemisimpleComplexEigenvalue A lam) := by
  constructor
  · rintro ⟨H, hH, hneg⟩
    refine ⟨fun lam hlam ↦ ?_, fun lam hlam hre ↦ ?_⟩
    · have haeval : (A.map (algebraMap ℝ ℂ)).charpoly.eval lam = 0 := by
        rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
        exact hlam
      rw [Matrix.eval_charpoly] at haeval
      obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr haeval
      have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
        ext i
        have hi := congrFun hv_eq i
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mulVec, dotProduct,
          sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Pi.zero_apply] at hi
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        simpa using (sub_eq_zero.mp hi).symm
      have hle := complex_quadForm_nonpos_of_posSemidef_neg hH.1 hneg v
      rw [hAv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re] at hle
      have hpos := complex_posDef_pos hH hv_ne
      have him_zero : (star v ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ v)).im = 0 := by
        have hH_symm : ∀ i j, H i j = H j i := fun i j ↦ by
          have := congrFun (congrFun hH.1 i) j; simpa using this.symm
        rw [im_star_dotProduct_map_mulVec]
        have h1 : (∑ i : Fin n, ∑ j : Fin n, (v i).re * (H i j * (v j).im)) =
            ∑ i : Fin n, ∑ j : Fin n, (v i).im * (H i j * (v j).re) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hH_symm i j]; ring
        simp_rw [Finset.sum_sub_distrib]
        linarith
      rw [him_zero, mul_zero, sub_zero] at hle
      nlinarith
    · apply le_antisymm _ (ker_le_ker_pow_of_pos _ (by norm_num))
      intro w hw
      rw [LinearMap.mem_ker] at hw ⊢
      let T : Module.End ℂ (Fin n → ℂ) := A.complexEnd - lam • LinearMap.id
      let v : Fin n → ℂ := T w
      have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
        have h1 : T v = 0 := by
          change (T ^ 2) w = 0
          exact hw
        change (A.map (algebraMap ℝ ℂ)) *ᵥ v - lam • v = 0 at h1
        exact sub_eq_zero.mp h1
      have hAw : (A.map (algebraMap ℝ ℂ)) *ᵥ w = lam • w + v := by
        have hv_def : (A.map (algebraMap ℝ ℂ)) *ᵥ w - lam • w = v := rfl
        rw [← hv_def]
        abel
      by_contra hv_ne
      have hpos : 0 < (star v ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ v)).re :=
        complex_posDef_pos hH hv_ne
      let c₀ : ℝ := (star w ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ v)).re
      let t : ℝ := (|c₀| + 1) / (star v ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ v)).re
      let z : Fin n → ℂ := w + (t : ℂ) • v
      have hAz : (A.map (algebraMap ℝ ℂ)) *ᵥ z = lam • z + v := by
        dsimp [z]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← Complex.coe_algebraMap, hAw, hAv,
          smul_add, smul_comm]
        abel
      have hnonpos := complex_quadForm_nonpos_of_posSemidef_neg hH.1 hneg z
      rw [hAz, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re] at hnonpos
      have him_z : (star z ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ z)).im = 0 := by
        have hH_symm : ∀ i j, H i j = H j i := fun i j ↦ by
          have := congrFun (congrFun hH.1 i) j; simpa using this.symm
        rw [im_star_dotProduct_map_mulVec]
        have h1 : (∑ i : Fin n, ∑ j : Fin n, (z i).re * (H i j * (z j).im)) =
            ∑ i : Fin n, ∑ j : Fin n, (z i).im * (H i j * (z j).re) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hH_symm i j]; ring
        simp_rw [Finset.sum_sub_distrib]
        linarith
      rw [hre, him_z, zero_mul, mul_zero, sub_zero, zero_add] at hnonpos
      have hexp : (star z ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ v)).re =
          c₀ + t * (star v ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ v)).re := by
        dsimp [z, c₀]
        rw [star_add, star_smul, add_dotProduct, smul_dotProduct, Complex.add_re]
        congr 1
        simp
      rw [hexp] at hnonpos
      have ht_mul : t * (star v ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ v)).re = |c₀| + 1 :=
        div_mul_cancel₀ _ hpos.ne'
      linarith [neg_abs_le c₀]
  · rintro ⟨hre, hss⟩
    exact exists_posDef_lyapunovSemidef_of_spectral A hre hss

/-- **Sharpness witness**: the `2 × 2` nilpotent Jordan block `J = [[0, 1], [0, 0]]` has all
eigenvalues equal to `0` (`Re(λ) = 0`) but `0` is not semisimple, so no `H ≻ 0` satisfies
`H * J + Jᵀ * H ⪯ 0`. -/
theorem not_exists_posDef_lyapunovSemidef_jordanBlockZero :
    ¬ ∃ H : Matrix (Fin 2) (Fin 2) ℝ,
      let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
      H.PosDef ∧ (-(H * J + Jᵀ * H)).PosSemidef := by
  rintro ⟨H, hH, hneg⟩
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hH_symm : H 0 1 = H 1 0 := by
    have := congrFun (congrFun hH.1 0) 1; simpa using this.symm
  have hH00 : 0 < H 0 0 := hH.diag_pos
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then (|H 0 1| + 1) / H 0 0 else 1
  have hle : x ⬝ᵥ ((H * J + Jᵀ * H) *ᵥ x) ≤ 0 := by
    have h1 := (posSemidef_iff_dotProduct_mulVec.mp hneg).2 x
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Right.nonneg_neg_iff] at h1
    exact h1
  have hexp : x ⬝ᵥ ((H * J + Jᵀ * H) *ᵥ x) =
      2 * (x 0 * (H 0 0 * x 1) + x 1 * (H 1 0 * x 1)) := by
    simp only [dotProduct, mulVec, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, J, Matrix.of_apply, Fin.isValue, zero_ne_one, one_ne_zero, and_false,
      and_true, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero, hH_symm]
    ring
  rw [hexp] at hle
  have hx1 : x 1 = 1 := by simp [x]
  have hx0 : x 0 = (|H 0 1| + 1) / H 0 0 := by simp [x]
  rw [hx1, hx0, mul_one, one_mul, div_mul_cancel₀ _ hH00.ne', ← hH_symm] at hle
  linarith [neg_abs_le (H 0 1)]

end MarginalStabilityTheorem

end Matrix
