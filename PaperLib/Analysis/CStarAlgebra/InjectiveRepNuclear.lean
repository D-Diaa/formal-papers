/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.CStarModelTheory.LocalLifting
public import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteHaagerup
import PaperLib.Analysis.CStarAlgebra.EnvelopingVNA
import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity
import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteBridge
import PaperLib.Analysis.OperatorSpace.Choi
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.GNS.Basic

/-!
# Nuclearity of $C^*$-algebras from Injectivity of Representations

This file establishes the Choi–Effros / Effros–Lance characterization of nuclearity for
separable unital $C^*$-algebras via injectivity of the generated von Neumann algebras
$\pi(Q)''$ across concrete separable Hilbert-space representations. All results in this
module are proved under standard Lean axioms.

## Main results

- `PaperLib.CStarAlgebra.exists_ucp_approx_of_hasStrongCPAP_rep`: if a unital $*$-representation
  $\pi : Q \to \mathcal{B}(H)$ of a nontrivial unital $C^*$-algebra $Q$ has strong-operator
  CPAP on $\pi(Q)''$, then $\pi$ admits finite-rank u.c.p. approximations through matrix
  algebras factoring through $Q$ itself in the strong operator topology.
- `PaperLib.CStarAlgebra.hasUnitalCPAP_of_forall_separable_rep_isInjective`: a separable unital
  $C^*$-algebra $Q$ whose every separable Hilbert-space representation $\pi$ generates an
  injective von Neumann algebra $\pi(Q)''$ has the unital completely positive approximation
  property (`CStarAlgebra.HasUnitalCPAP`).

## References

- M.-D. Choi and E. G. Effros, *Nuclear $C^*$-algebras and injectivity: the general case*,
  Indiana Univ. Math. J. **26** (1977), no. 3, 443–446.
- E. G. Effros and E. C. Lance, *Tensor products of operator algebras*, Adv. Math. **25** (1977),
  no. 1, 1–34.
- N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics **88**, Amer. Math. Soc., 2008, Chapter 9.
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace InnerProduct Matrix Polynomial
open Filter Topology

namespace PaperLib.CStarAlgebra

open _root_.CStarAlgebra

section SubsingletonRep

variable {Q : Type*} [CStarAlgebra Q]

private lemma cstarMatrix_map_positiveLinear_nonneg [PartialOrder Q] [StarOrderedRing Q]
    (ω : Q →ₗ[ℂ] ℂ) (hω : ∀ a : Q, 0 ≤ a → 0 ≤ ω a)
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) Q) (hM : 0 ≤ M) :
    0 ≤ M.map ω := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro c
  refine le_of_le_of_eq (hω _ (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM
    (fun i ↦ c i • (1 : Q)))) ?_
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, map_smul,
    CStarMatrix.map_apply, smul_eq_mul]
  ring

private lemma nonempty_ucp_pair_fin_one [Nontrivial Q] :
    Nonempty (UCPMap Q (CStarMatrix (Fin 1) (Fin 1) ℂ) ×
      UCPMap (CStarMatrix (Fin 1) (Fin 1) ℂ) Q) := by
  let _ : PartialOrder Q := CStarAlgebra.spectralOrder Q
  let _ : StarOrderedRing Q := CStarAlgebra.spectralOrderedRing Q
  obtain ⟨φ, hφ_ext, hφ1⟩ :=
    TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm (a := (1 : Q)) zero_le_one
  have hφ1' : φ 1 = 1 := by simpa [norm_one] using hφ1
  have hφ_pos : ∀ a : Q, 0 ≤ a → 0 ≤ φ a :=
    fun a ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ_ext.1 ha
  let ωCP : Q →CP ℂ :=
    { toLinearMap := φ.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦
        cstarMatrix_map_positiveLinear_nonneg φ.toLinearMap hφ_pos k M hM }
  let scalarToM1 : ℂ →⋆ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun c ↦ c • (1 : CStarMatrix (Fin 1) (Fin 1) ℂ)
      map_one' := one_smul ℂ _
      map_mul' := fun c d ↦ by rw [smul_mul_smul_comm, mul_one]
      map_zero' := zero_smul ℂ _
      map_add' := fun c d ↦ add_smul c d _
      commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
      map_star' := fun c ↦ by rw [star_smul, star_one] }
  let m1ToQ : CStarMatrix (Fin 1) (Fin 1) ℂ →⋆ₐ[ℂ] Q :=
    { toFun := fun X ↦ X 0 0 • (1 : Q)
      map_one' := by simp
      map_mul' := fun X Y ↦ by
        simp only [CStarMatrix.mul_apply, Fin.sum_univ_one, smul_mul_smul_comm, mul_one]
      map_zero' := by simp
      map_add' := fun X Y ↦ by simp [add_smul]
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun X ↦ by simp [CStarMatrix.star_apply, star_smul] }
  let ψCP : Q →CP CStarMatrix (Fin 1) (Fin 1) ℂ :=
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom scalarToM1.toNonUnitalStarAlgHom).comp ωCP
  have hψ1 : ψCP 1 = 1 := by
    change φ 1 • (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) = 1
    rw [hφ1', one_smul]
  exact ⟨⟨UCPMap.ofCompletelyPositiveMap ψCP hψ1, UCPMap.ofStarAlgHom m1ToQ⟩⟩

end SubsingletonRep

section MatrixRepBicommutant

variable {Q : Type*} [CStarAlgebra Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def matrixRep (π : Q →⋆ₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) Q →⋆ₐ[ℂ]
      (VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n) where
  toFun X := VonNeumannAlgebra.matrixOp (fun i j ↦ π (X i j))
  map_one' := by
    have h : (fun i j : Fin n ↦ π ((1 : CStarMatrix (Fin n) (Fin n) Q) i j)) =
        fun i j ↦ if i = j then (1 : H →L[ℂ] H) else 0 := by
      ext i j; simp only [CStarMatrix.one_apply]; split_ifs <;> simp
    rw [h, VonNeumannAlgebra.matrixOp_one]
  map_mul' X Y := by
    have h : (fun i j : Fin n ↦ π ((X * Y) i j)) =
        fun i j ↦ ∑ k : Fin n, π (X i k) * π (Y k j) := by
      ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
    rw [h, VonNeumannAlgebra.matrixOp_mul]
  map_zero' := by
    simpa using VonNeumannAlgebra.matrixOp_zero (H := H) (n := n)
  map_add' X Y := by
    have h : (fun i j : Fin n ↦ π ((X + Y) i j)) = fun i j ↦ π (X i j) + π (Y i j) := by
      ext i j; simp [map_add]
    rw [h, VonNeumannAlgebra.matrixOp_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h : (fun i j : Fin n ↦ π ((c • (1 : CStarMatrix (Fin n) (Fin n) Q)) i j)) =
        fun i j ↦ c • (if i = j then (1 : H →L[ℂ] H) else 0) := by
      ext i j; simp only [CStarMatrix.smul_apply, CStarMatrix.one_apply, map_smul]
      split_ifs <;> simp
    rw [h, VonNeumannAlgebra.matrixOp_smul, VonNeumannAlgebra.matrixOp_one]
  map_star' X := by
    have h : (fun i j : Fin n ↦ π ((star X) i j)) = fun i j ↦ star (π (X j i)) := by
      ext i j; simp [CStarMatrix.star_apply, map_star]
    rw [h, VonNeumannAlgebra.matrixOp_star]

private lemma piLpEntry_matrixRep (π : Q →⋆ₐ[ℂ] (H →L[ℂ] H)) (n : ℕ)
    (X : CStarMatrix (Fin n) (Fin n) Q) (i j : Fin n) :
    (matrixRep π n X).piLpEntry i j = π (X i j) :=
  VonNeumannAlgebra.piLpEntry_matrixOp _ i j

private lemma matrixVNA_subset_centralizer_centralizer_matrixRep
    (π : Q →⋆ₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) :
    (VonNeumannAlgebra.matrixVNA π.toNonUnitalStarAlgHom.vonNeumannAlgebra n :
      Set (VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n)) ⊆
      ((matrixRep π n).range : Set _).centralizer.centralizer := by
  let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra
  have hcomm :
      ((matrixRep π n).range :
        Set (VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n)).centralizer ⊆
        (VonNeumannAlgebra.diagVNA M.commutant n : Set _) := by
    intro T hT
    rw [SetLike.mem_coe, VonNeumannAlgebra.mem_diagVNA_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, M.commutant.zero_mem, Subsingleton.elim _ _⟩
    · let i0 : Fin n := ⟨0, hn⟩
      let E (p q : Fin n) : VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n :=
        VonNeumannAlgebra.matrixOp (fun i j : Fin n ↦ if i = p ∧ j = q then (1 : H →L[ℂ] H) else 0)
      have hE_mem (p q : Fin n) : E p q ∈ (matrixRep π n).range := by
        refine ⟨CStarMatrix.ofMatrix (fun i j : Fin n ↦ if i = p ∧ j = q then (1 : Q) else 0), ?_⟩
        change VonNeumannAlgebra.matrixOp
          (fun i j : Fin n ↦ π (if i = p ∧ j = q then (1 : Q) else 0)) = E p q
        congr 1
        ext i j
        by_cases h : i = p ∧ j = q <;> simp [h]
      have hcommE (p q i j : Fin n) (x : H) :
          (if i = p then T.piLpEntry q j x else 0) =
            if j = q then T.piLpEntry i p x else 0 := by
        have hc := hT (E p q) (hE_mem p q)
        have h1 := congrArg
          (fun S : VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n ↦
            S (PiLp.single 2 j x) i) hc
        have hL : (E p q (T (PiLp.single 2 j x))) i =
            if i = p then T.piLpEntry q j x else 0 := by
          simp only [E, VonNeumannAlgebra.matrixOp_apply, ContinuousLinearMap.piLpEntry_apply]
          by_cases hip : i = p
          · simp only [hip, ↓reduceIte, true_and]
            rw [Finset.sum_eq_single q]
            · simp
            · intro r _ hrq; simp [hrq]
            · intro hq; exact (hq (Finset.mem_univ q)).elim
          · simp [hip]
        have hR : (T (E p q (PiLp.single 2 j x))) i =
            if j = q then T.piLpEntry i p x else 0 := by
          have hvec : E p q (PiLp.single 2 j x) =
              if j = q then PiLp.single 2 p x else 0 := by
            ext r
            simp only [E, VonNeumannAlgebra.matrixOp_apply, PiLp.single_apply]
            by_cases hjq : j = q
            · subst hjq
              rw [Finset.sum_eq_single j]
              · by_cases hrp : r = p <;> simp [hrp]
              · intro k _ hk; simp [hk]
              · intro hj; exact (hj (Finset.mem_univ j)).elim
            · simp only [hjq, ↓reduceIte, PiLp.zero_apply]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              by_cases hkj : k = j
              · subst hkj; simp [hjq]
              · simp [hkj]
          rw [hvec]
          split_ifs <;> simp
        simp only [mul_apply_eq_comp] at h1
        rw [hL, hR] at h1
        exact h1
      let a : H →L[ℂ] H := T.piLpEntry i0 i0
      have hT_eq : T = PiLp.diagStarAlgHom ℂ H (Fin n) a := by
        rw [← VonNeumannAlgebra.matrixOp_piLpEntry T]
        ext v i
        simp only [VonNeumannAlgebra.matrixOp_apply, PiLp.diagStarAlgHom_apply]
        have hentry (j : Fin n) : T.piLpEntry i j = if i = j then a else 0 := by
          ext x
          by_cases hij : i = j
          · subst hij
            simpa [a] using (hcommE i i0 i i0 x).symm
          · simpa [hij, eq_comm] using hcommE i i i j x
        simp_rw [hentry]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      refine ⟨a, ?_, hT_eq⟩
      change a ∈ π.toNonUnitalStarAlgHom.commutant
      rw [NonUnitalStarAlgHom.mem_commutant_iff]
      intro q
      have hdiag_mem :
          PiLp.diagStarAlgHom ℂ H (Fin n) (π q) ∈ (matrixRep π n).range := by
        refine ⟨CStarMatrix.ofMatrix (fun i j : Fin n ↦ if i = j then q else 0), ?_⟩
        change VonNeumannAlgebra.matrixOp (fun r s : Fin n ↦ π (if r = s then q else 0)) =
          PiLp.diagStarAlgHom ℂ H (Fin n) (π q)
        ext v i
        rw [VonNeumannAlgebra.matrixOp_apply, PiLp.diagStarAlgHom_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hc := hT (PiLp.diagStarAlgHom ℂ H (Fin n) (π q)) hdiag_mem
      rw [hT_eq] at hc
      ext x
      have h1 := congrArg
        (fun S : VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n ↦
          S (PiLp.single 2 i0 x) i0) hc
      simpa [mul_apply_eq_comp, PiLp.diagStarAlgHom_apply_single,
        PiLp.diagStarAlgHom_apply] using h1.symm
  have hbicomm := Set.centralizer_subset hcomm
  have heq :
      (VonNeumannAlgebra.diagVNA M.commutant n :
        Set (VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n)).centralizer =
        (VonNeumannAlgebra.matrixVNA M n :
          Set (VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n)) := by
    have h1 : (VonNeumannAlgebra.diagVNA M.commutant n).commutant =
        VonNeumannAlgebra.matrixVNA M n := by
      simpa [M.commutant_commutant] using VonNeumannAlgebra.commutant_diagVNA M.commutant n
    have h2 :
        ((VonNeumannAlgebra.diagVNA M.commutant n).commutant :
          Set (VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n)) =
          (VonNeumannAlgebra.matrixVNA M n :
            Set (VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n)) :=
      congrArg (fun N : VonNeumannAlgebra (VonNeumannAlgebra.Hn H n) ↦
        (N : Set (VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n))) h1
    rw [VonNeumannAlgebra.coe_commutant] at h2
    exact h2
  rw [heq] at hbicomm
  exact hbicomm

end MatrixRepBicommutant

section StrongCPAPHelpers

variable {Q : Type*} [CStarAlgebra Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma matrixOp_nonneg_of_cstarMatrix_nonneg {n : ℕ}
    (A : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) (hA : 0 ≤ A) :
    0 ≤ VonNeumannAlgebra.matrixOp (fun i j ↦ A i j) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hv := (PaperLib.CStarMatrix.clm_nonneg_iff.mp hA) (fun i ↦ v i)
  have hinner : ⟪VonNeumannAlgebra.matrixOp (fun i j ↦ A i j) v, v⟫_ℂ =
      starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n, ⟪v i, A i j (v j)⟫_ℂ) := by
    rw [← inner_conj_symm]
    congr 1
    simp only [PiLp.inner_apply, VonNeumannAlgebra.matrixOp_apply, inner_sum]
  rw [hinner]
  rw [Complex.nonneg_iff] at hv
  have hconj : starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n, ⟪v i, A i j (v j)⟫_ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪v i, A i j (v j)⟫_ℂ :=
    Complex.conj_eq_iff_im.mpr hv.2.symm
  rw [hconj]
  exact ⟨Complex.ext (by simp) hv.2, hv.1⟩

private lemma choi_matrixOp_nonneg_and_mem {M : VonNeumannAlgebra H} {n : ℕ}
    (ψ_M : CStarMatrix (Fin n) (Fin n) ℂ →CP M) :
    let C_M := CStarMatrix.choiMatrix ψ_M.toLinearMap
    let D_op := VonNeumannAlgebra.matrixOp (fun i j ↦ (C_M i j : H →L[ℂ] H))
    0 ≤ D_op ∧ D_op ∈ VonNeumannAlgebra.matrixVNA M n := by
  intro C_M D_op
  have hC_M_pos : 0 ≤ C_M := ψ_M.choiMatrix_nonneg
  let D_mat : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H) :=
    CStarMatrix.ofMatrix (fun i j ↦ (C_M i j : H →L[ℂ] H))
  have hD_mat_pos : 0 ≤ D_mat := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC_M_pos
    let B_clm : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H) :=
      CStarMatrix.ofMatrix (fun i j ↦ (B i j : H →L[ℂ] H))
    have hD_eq : D_mat = star B_clm * B_clm := by
      ext i j
      have hsub : D_mat i j = M.subtype (C_M i j) := rfl
      rw [hsub, hB]
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, map_mul, map_star]
      rfl
    rw [hD_eq]
    exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (star_mul_self_nonneg B_clm) x
  refine ⟨matrixOp_nonneg_of_cstarMatrix_nonneg D_mat hD_mat_pos, ?_⟩
  rw [VonNeumannAlgebra.mem_matrixVNA_iff]
  intro i j
  rw [VonNeumannAlgebra.piLpEntry_matrixOp]
  exact (C_M i j).2

private lemma cfc_poly_eq_aeval {A : Type*} [CStarAlgebra A]
    (a : A) (ha : IsSelfAdjoint a) (p : ℝ[X]) :
    cfc (fun t : ℝ ↦ p.eval t) a = Polynomial.aeval a p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun t : ℝ ↦ (p + q).eval t) = fun t ↦ p.eval t + q.eval t := by
      ext t; exact Polynomial.eval_add
    rw [hfun, cfc_add (f := fun t ↦ p.eval t) (g := fun t ↦ q.eval t) a
      p.continuous.continuousOn q.continuous.continuousOn, hp, hq, map_add]
  | monomial n c =>
    have hfun : (fun t : ℝ ↦ (Polynomial.monomial n c).eval t) = fun t ↦ c * t ^ n := by
      ext t; exact Polynomial.eval_monomial
    rw [hfun, cfc_const_mul c (fun t : ℝ ↦ t ^ n) a, cfc_pow_id (R := ℝ) a n ha,
      Polynomial.aeval_monomial, Algebra.smul_def]

omit [CompleteSpace H] in
private lemma norm_pow_sub_one_apply_le {S : H →L[ℂ] H} {M₀ : ℝ}
    (hS : ‖S‖ ≤ M₀) (k : ℕ) (w : H) :
    ‖(S ^ k - 1) w‖ ≤ (∑ j ∈ Finset.range k, M₀ ^ j) * ‖(S - 1) w‖ := by
  have hid : S ^ k - 1 = (∑ j ∈ Finset.range k, S ^ j) * (S - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ← ih, pow_succ, mul_sub, mul_one]
      abel
  rw [hid, mul_apply_eq_comp]
  calc ‖(∑ j ∈ Finset.range k, S ^ j) ((S - 1) w)‖
      ≤ ‖∑ j ∈ Finset.range k, S ^ j‖ * ‖(S - 1) w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (∑ j ∈ Finset.range k, M₀ ^ j) * ‖(S - 1) w‖ := by
        gcongr
        calc ‖∑ j ∈ Finset.range k, S ^ j‖
            ≤ ∑ j ∈ Finset.range k, ‖S ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range k, M₀ ^ j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rcases eq_or_ne j 0 with rfl | hj
              · simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
              · calc ‖S ^ j‖ ≤ ‖S‖ ^ j := norm_pow_le' S (Nat.pos_of_ne_zero hj)
                  _ ≤ M₀ ^ j := pow_le_pow_left₀ (norm_nonneg S) hS j

omit [CompleteSpace H] in
private lemma norm_aeval_sub_eval_one_apply_le (p : ℝ[X]) {S : H →L[ℂ] H} {M₀ : ℝ}
    (hS : ‖S‖ ≤ M₀) (w : H) :
    ‖(Polynomial.aeval S p - p.eval 1 • (1 : H →L[ℂ] H)) w‖ ≤
      (∑ k ∈ p.support, |p.coeff k| * ∑ j ∈ Finset.range k, M₀ ^ j) * ‖(S - 1) w‖ := by
  have hdecomp : Polynomial.aeval S p - p.eval 1 • (1 : H →L[ℂ] H) =
      ∑ k ∈ p.support, p.coeff k • (S ^ k - 1) := by
    have haev : Polynomial.aeval S p =
        ∑ k ∈ p.support, Polynomial.aeval S (Polynomial.monomial k (p.coeff k)) :=
      calc Polynomial.aeval S p
          = Polynomial.aeval S (∑ k ∈ p.support, Polynomial.monomial k (p.coeff k)) := by
            rw [← p.as_sum_support]
        _ = ∑ k ∈ p.support, Polynomial.aeval S (Polynomial.monomial k (p.coeff k)) :=
            map_sum _ _ _
    have hev : p.eval 1 = ∑ k ∈ p.support, (Polynomial.monomial k (p.coeff k)).eval 1 := by
      conv_lhs => rw [p.as_sum_support]
      exact map_sum (Polynomial.evalRingHom 1) _ _
    rw [haev, hev, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, one_pow, mul_one,
      Algebra.smul_def, smul_sub, Algebra.smul_def, mul_one, Algebra.algebraMap_eq_smul_one]
  rw [hdecomp, sum_apply]
  calc ‖∑ k ∈ p.support, (p.coeff k • (S ^ k - 1)) w‖
      ≤ ∑ k ∈ p.support, ‖(p.coeff k • (S ^ k - 1)) w‖ := norm_sum_le _ _
    _ = ∑ k ∈ p.support, |p.coeff k| * ‖(S ^ k - 1) w‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_apply, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k ∈ p.support, |p.coeff k| * ((∑ j ∈ Finset.range k, M₀ ^ j) * ‖(S - 1) w‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (norm_pow_sub_one_apply_le hS k w) (abs_nonneg _)
    _ = (∑ k ∈ p.support, |p.coeff k| * ∑ j ∈ Finset.range k, M₀ ^ j) * ‖(S - 1) w‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm

private lemma norm_invSqrtMax_sub_one_apply_le [Nontrivial H] {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : H →L[ℂ] H), 0 ≤ S → ‖S‖ ≤ M₀ → ∀ w : H,
      ‖(cfc (fun t : ℝ ↦ (Real.sqrt (max 1 t))⁻¹) S - 1) w‖ ≤
        2 * γ * ‖w‖ + C * ‖(S - 1) w‖ := by
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt (max 1 t))⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.max continuous_id)) ?_
    intro t
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 t)))
  let fI : C(Set.Icc (0 : ℝ) M₀, ℝ) := ⟨fun x ↦ f x.1, hf_cont.comp continuous_subtype_val⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 M₀ fI γ hγ
  have hp_bound : ∀ t ∈ Set.Icc (0 : ℝ) M₀, |p.eval t - f t| ≤ γ := by
    intro t ht
    have h1 := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc 0 M₀) - fI) ⟨t, ht⟩
    simpa [fI, Real.norm_eq_abs] using h1.trans hp.le
  have hM₀_nonneg : 0 ≤ M₀ := zero_le_one.trans hM₀
  refine ⟨∑ k ∈ p.support, |p.coeff k| * ∑ j ∈ Finset.range k, M₀ ^ j,
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ by positivity), ?_⟩
  intro S hS_nonneg hS_norm w
  have hS_sa : IsSelfAdjoint S := hS_nonneg.isSelfAdjoint
  have hspec : ∀ t ∈ spectrum ℝ S, t ∈ Set.Icc (0 : ℝ) M₀ := by
    intro t ht
    refine ⟨spectrum_nonneg_of_nonneg hS_nonneg ht, ?_⟩
    have hle : ‖t‖ ≤ ‖S‖ := spectrum.norm_le_norm_of_mem ht
    exact (le_abs_self t).trans (by simpa [Real.norm_eq_abs] using hle.trans hS_norm)
  have hdiff_norm : ‖cfc f S - Polynomial.aeval S p‖ ≤ γ := by
    rw [← cfc_poly_eq_aeval S hS_sa p,
      ← cfc_sub (f := f) (g := fun t ↦ p.eval t) S hf_cont.continuousOn
        p.continuous.continuousOn]
    refine norm_cfc_le hγ.le fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hp_bound t (hspec t ht)
  have hp1 : |p.eval 1 - 1| ≤ γ := by
    have hf1 : f 1 = 1 := by simp [f]
    simpa [hf1] using hp_bound 1 ⟨zero_le_one, hM₀⟩
  have hsplit : cfc f S - 1 =
      (cfc f S - Polynomial.aeval S p) +
        (Polynomial.aeval S p - p.eval 1 • (1 : H →L[ℂ] H)) +
        (p.eval 1 - 1) • (1 : H →L[ℂ] H) := by
    rw [sub_smul, one_smul]; abel
  rw [hsplit]
  simp only [add_apply, smul_apply, one_apply_eq_self]
  have h1 : ‖(cfc f S - Polynomial.aeval S p) w‖ ≤ γ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg w))
  have h2 := norm_aeval_sub_eval_one_apply_le p hS_norm w
  have h3 : ‖(p.eval 1 - 1) • w‖ ≤ γ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hp1 (norm_nonneg w)
  calc ‖(cfc f S - Polynomial.aeval S p) w +
          (Polynomial.aeval S p - p.eval 1 • (1 : H →L[ℂ] H)) w + (p.eval 1 - 1) • w‖
      ≤ ‖(cfc f S - Polynomial.aeval S p) w +
          (Polynomial.aeval S p - p.eval 1 • (1 : H →L[ℂ] H)) w‖ + ‖(p.eval 1 - 1) • w‖ :=
        norm_add_le _ _
    _ ≤ (‖(cfc f S - Polynomial.aeval S p) w‖ +
          ‖(Polynomial.aeval S p - p.eval 1 • (1 : H →L[ℂ] H)) w‖) + ‖(p.eval 1 - 1) • w‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (γ * ‖w‖ + (∑ k ∈ p.support, |p.coeff k| * ∑ j ∈ Finset.range k, M₀ ^ j) * ‖(S - 1) w‖) +
          γ * ‖w‖ := by linarith
    _ = 2 * γ * ‖w‖ +
          (∑ k ∈ p.support, |p.coeff k| * ∑ j ∈ Finset.range k, M₀ ^ j) * ‖(S - 1) w‖ := by ring

private lemma invSqrtMax_props [PartialOrder Q] [StarOrderedRing Q] {s : Q} (hs : 0 ≤ s) :
    let f : ℝ → ℝ := fun t ↦ (Real.sqrt (max 1 t))⁻¹
    let c : Q := cfc f s
    0 ≤ c ∧ ‖c‖ ≤ 1 ∧ c * s * c ≤ 1 := by
  intro f c
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.max continuous_id)) ?_
    intro t
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 t)))
  refine ⟨cfc_nonneg fun t _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _), ?_, ?_⟩
  · refine norm_cfc_le zero_le_one fun t _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (le_max_left 1 t))
  · have hprod : c * s * c = cfc (fun t : ℝ ↦ f t * t * f t) s := by
      have h1 : c * s = cfc (fun t : ℝ ↦ f t * t) s := by
        conv_lhs => rw [← cfc_id ℝ s]
        exact (cfc_mul (f := f) (g := id) s hf_cont.continuousOn continuousOn_id).symm
      rw [h1]
      exact (cfc_mul (f := fun t ↦ f t * t) (g := f) s (hf_cont.mul continuous_id).continuousOn
        hf_cont.continuousOn).symm
    rw [hprod, ← cfc_const_one (R := ℝ) (a := s)]
    refine cfc_mono (fun t _ ↦ ?_) ((hf_cont.mul continuous_id).mul hf_cont).continuousOn
      continuousOn_const
    have hmax_pos : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
    have hsq : f t * t * f t = t / max 1 t := by
      simp only [f]
      rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hmax_pos.le, div_eq_inv_mul]
    rw [hsq]
    exact (div_le_one hmax_pos).mpr (le_max_right 1 t)

omit [CompleteSpace H] in
private lemma norm_conj_sub_le {A B C : H →L[ℂ] H} {KA : ℝ}
    (hC : ‖C‖ ≤ 1) (hA : ‖A‖ ≤ KA) (v : H) :
    ‖(C * A * C - B) v‖ ≤ KA * ‖(C - 1) v‖ + ‖(A - B) v‖ + ‖(C - 1) (B v)‖ := by
  have hdecomp : C * A * C - B = C * A * (C - 1) + C * (A - B) + (C - 1) * B := by
    simp only [mul_sub, sub_mul, mul_one, one_mul]; abel
  rw [hdecomp]
  simp only [add_apply, mul_apply_eq_comp]
  have ht1 : ‖C (A ((C - 1) v))‖ ≤ KA * ‖(C - 1) v‖ := by
    calc ‖C (A ((C - 1) v))‖
        ≤ ‖C‖ * ‖A ((C - 1) v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖A‖ * ‖(C - 1) v‖) :=
          mul_le_mul hC (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
      _ ≤ KA * ‖(C - 1) v‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have ht2 : ‖C ((A - B) v)‖ ≤ ‖(A - B) v‖ := by
    calc ‖C ((A - B) v)‖ ≤ ‖C‖ * ‖(A - B) v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖(A - B) v‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
      _ = ‖(A - B) v‖ := one_mul _
  calc ‖C (A ((C - 1) v)) + C ((A - B) v) + (C - 1) (B v)‖
      ≤ ‖C (A ((C - 1) v)) + C ((A - B) v)‖ + ‖(C - 1) (B v)‖ := norm_add_le _ _
    _ ≤ (‖C (A ((C - 1) v))‖ + ‖C ((A - B) v)‖) + ‖(C - 1) (B v)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ KA * ‖(C - 1) v‖ + ‖(A - B) v‖ + ‖(C - 1) (B v)‖ := by linarith

omit [CompleteSpace H] in
private lemma norm_one_sub_conj_le {S C : H →L[ℂ] H} {M₀ : ℝ}
    (hC : ‖C‖ ≤ 1) (hS : ‖S‖ ≤ M₀) (v : H) :
    ‖(1 - C * S * C) v‖ ≤ (M₀ + 1) * ‖(C - 1) v‖ + ‖(S - 1) v‖ := by
  have h1 : ‖(1 - C * S * C) v‖ = ‖(C * S * C - 1) v‖ := by
    rw [← norm_neg, ← neg_apply, neg_sub]
  rw [h1]
  have h2 := norm_conj_sub_le (B := (1 : H →L[ℂ] H)) hC hS v
  simp only [one_apply_eq_self] at h2
  linarith

private lemma exists_sot_approx_of_mem_matrixVNA
    (π : Q →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ}
    {D : VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n}
    (hD_mem : D ∈ VonNeumannAlgebra.matrixVNA π.toNonUnitalStarAlgHom.vonNeumannAlgebra n)
    (hD_pos : 0 ≤ D)
    (W : Finset (VonNeumannAlgebra.Hn H n)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ T ∈ (matrixRep π n).range, 0 ≤ T ∧ ‖T‖ ≤ ‖D‖ + 1 ∧
      ∀ w ∈ W, ‖(T - D) w‖ < τ := by
  let r : ℝ := ‖D‖ + 1
  have hr_pos : 0 < r := by positivity
  let S_n := (matrixRep π n).range
  let D' : VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n := ((r⁻¹ : ℝ) : ℂ) • D
  have hD'_cc : D' ∈ (S_n : Set _).centralizer.centralizer := by
    have hD_cc : D ∈ (S_n : Set _).centralizer.centralizer :=
      matrixVNA_subset_centralizer_centralizer_matrixRep π n hD_mem
    intro A hA
    change A * (((r⁻¹ : ℝ) : ℂ) • D) = (((r⁻¹ : ℝ) : ℂ) • D) * A
    rw [mul_smul_comm, smul_mul_assoc, hD_cc A hA]
  have hD'_pos : 0 ≤ D' := by
    change 0 ≤ ((r⁻¹ : ℝ) : ℂ) • D
    rw [Complex.coe_smul]
    exact smul_nonneg (inv_nonneg.mpr hr_pos.le) hD_pos
  have hD'_ball : D' ∈ Metric.closedBall (0 : VonNeumannAlgebra.Hn H n →L[ℂ] _) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖((r⁻¹ : ℝ) : ℂ) • D‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    rw [inv_mul_le_iff₀ hr_pos, mul_one]
    linarith
  have hcl :=
    StarSubalgebra.closure_image_toPointwiseConvergenceCLM_inter_nonneg_inter_closedBall S_n
  have hmem_cl :
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
          (VonNeumannAlgebra.Hn H n) (VonNeumannAlgebra.Hn H n) D' ∈
        closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
          (VonNeumannAlgebra.Hn H n) (VonNeumannAlgebra.Hn H n) ''
            ((S_n : Set _) ∩ {x | 0 ≤ x} ∩ Metric.closedBall 0 1)) := by
    rw [hcl]
    exact ⟨D', ⟨⟨hD'_cc, hD'_pos⟩, hD'_ball⟩, rfl⟩
  let U : Set (VonNeumannAlgebra.Hn H n →Lₚₜ[ℂ] VonNeumannAlgebra.Hn H n) :=
    ⋂ w ∈ W, {F | ‖(F : VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n) w - D' w‖ < τ / r}
  have hU_open : IsOpen U := by
    refine isOpen_biInter_finset fun w _ ↦ ?_
    have hev : Continuous
        (fun F : VonNeumannAlgebra.Hn H n →Lₚₜ[ℂ] VonNeumannAlgebra.Hn H n ↦
          (F : VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n) w) :=
      continuous_eval_const w
    exact isOpen_lt (hev.sub continuous_const).norm continuous_const
  have hU_mem : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
      (VonNeumannAlgebra.Hn H n) (VonNeumannAlgebra.Hn H n) D' ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro w _
    change ‖D' w - D' w‖ < τ / r
    simpa [sub_self, norm_zero] using div_pos hτ hr_pos
  obtain ⟨_, ⟨hT'_U, ⟨T', ⟨⟨hT'_mem, hT'_pos⟩, hT'_ball⟩, rfl⟩⟩⟩ :=
    mem_closure_iff.mp hmem_cl U hU_open hU_mem
  refine ⟨(r : ℂ) • T', S_n.smul_mem hT'_mem _, ?_, ?_, ?_⟩
  · rw [Complex.coe_smul]
    exact smul_nonneg hr_pos.le hT'_pos
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    rw [Metric.mem_closedBall, dist_zero_right] at hT'_ball
    simpa using mul_le_mul_of_nonneg_left hT'_ball hr_pos.le
  · intro w hw
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hT'_U
    have hw_lt : ‖T' w - D' w‖ < τ / r := hT'_U w hw
    have heq : ((r : ℂ) • T' - D) w = (r : ℂ) • (T' w - D' w) := by
      simp only [D', sub_apply, smul_apply, smul_sub, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact (mul_lt_mul_of_pos_left hw_lt hr_pos).trans_eq (mul_div_cancel₀ τ hr_pos.ne')

private lemma exists_lift_pos_norm_le [PartialOrder Q] [StarOrderedRing Q]
    (π : Q →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ}
    {T : VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n}
    (hT_mem : T ∈ (matrixRep π n).range) (hT_pos : 0 ≤ T) {r : ℝ} (hr : 0 < r)
    (hT_norm : ‖T‖ ≤ r) :
    ∃ Z : CStarMatrix (Fin n) (Fin n) Q, 0 ≤ Z ∧ ‖Z‖ ≤ r ∧ matrixRep π n Z = T := by
  rcases subsingleton_or_nontrivial (VonNeumannAlgebra.Hn H n) with hsub | hnt
  · refine ⟨0, le_rfl, by simp [hr.le], ?_⟩
    rw [map_zero]
    exact Subsingleton.elim _ _
  · obtain ⟨X, hX⟩ := hT_mem
    have hX' : matrixRep π n X = T := hX
    let Y : CStarMatrix (Fin n) (Fin n) Q := (2⁻¹ : ℂ) • (X + star X)
    have hY_sa : IsSelfAdjoint Y := by
      rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
      have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
      rw [h2]
    have hY_map : matrixRep π n Y = T := by
      change matrixRep π n ((2⁻¹ : ℂ) • (X + star X)) = T
      rw [map_smul, map_add, map_star, hX', hT_pos.isSelfAdjoint.star_eq, ← two_smul ℂ T, smul_smul]
      norm_num
    let g : ℝ → ℝ := fun t ↦ min r (max 0 t)
    have hg_cont : Continuous g := continuous_const.min (continuous_const.max continuous_id)
    have hg0 : g 0 = 0 := by simp [g, hr.le]
    let Z : CStarMatrix (Fin n) (Fin n) Q := cfcₙ g Y
    refine ⟨Z, ?_, ?_, ?_⟩
    · exact cfcₙ_nonneg fun t _ ↦ le_min hr.le (le_max_left 0 t)
    · refine norm_cfcₙ_le fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hr.le (le_max_left 0 t))]
      exact min_le_left r _
    · have hcont_rep : Continuous (matrixRep π n).toNonUnitalStarAlgHom :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
          exact NonUnitalStarAlgHom.norm_apply_le
            (matrixRep π n).toNonUnitalStarAlgHom _).continuous
      have hY_map' : (matrixRep π n).toNonUnitalStarAlgHom Y = T := hY_map
      change (matrixRep π n).toNonUnitalStarAlgHom (cfcₙ g Y) = T
      rw [(matrixRep π n).toNonUnitalStarAlgHom.map_cfcₙ g Y hg_cont.continuousOn hg0 hcont_rep
        hY_sa (by rw [hY_map']; exact hT_pos.isSelfAdjoint), hY_map']
      have hcongr : cfcₙ g T = cfcₙ (id : ℝ → ℝ) T := by
        refine cfcₙ_congr fun t ht ↦ ?_
        have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg T hT_pos t ht
        have htr : t ≤ r := by
          rcases eq_or_ne t 0 with rfl | htne
          · exact hr.le
          · have ht_spec : t ∈ spectrum ℝ T :=
              (quasispectrum_eq_spectrum_union_zero ℝ T ▸ ht).resolve_right htne
            have hle : ‖t‖ ≤ ‖T‖ := spectrum.norm_le_norm_of_mem ht_spec
            exact (le_abs_self t).trans (by simpa [Real.norm_eq_abs] using hle.trans hT_norm)
        simp only [g, id, max_eq_right ht0, min_eq_right htr]
      rw [hcongr, cfcₙ_id ℝ T (ha := hT_pos.isSelfAdjoint)]

private noncomputable def diagSingleCP [PartialOrder Q] [StarOrderedRing Q]
    {n : ℕ} (i0 : Fin n) {b : Q} (hb : 0 ≤ b) :
    CStarMatrix (Fin n) (Fin n) ℂ →CP Q :=
  CompletelyPositiveMap.ofChoiNonneg
    (CStarMatrix.choiEquiv.symm (CStarMatrix.ofMatrix (Matrix.single i0 i0 b))) (by
      rw [← CStarMatrix.choiEquiv_apply, LinearEquiv.apply_symm_apply]
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro y
      have hsum : (∑ i : Fin n, ∑ j : Fin n,
          star (y i) * CStarMatrix.ofMatrix (Matrix.single i0 i0 b) i j * y j) =
          star (y i0) * b * y i0 := by
        rw [Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single i0]
          · simp [Matrix.single]
          · intro j _ hji; simp [Matrix.single, Ne.symm hji]
          · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
        · intro i _ hii
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [Matrix.single, Ne.symm hii]
        · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
      rw [hsum]
      exact star_left_conjugate_nonneg hb (y i0))

private lemma diagSingleCP_apply [PartialOrder Q] [StarOrderedRing Q]
    {n : ℕ} (i0 : Fin n) {b : Q} (hb : 0 ≤ b) (X : CStarMatrix (Fin n) (Fin n) ℂ) :
    diagSingleCP i0 hb X = X i0 i0 • b := by
  simp only [diagSingleCP, CompletelyPositiveMap.ofChoiNonneg_apply,
    CStarMatrix.choiEquiv_symm_apply, CStarMatrix.ofMatrix_apply]
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single i0]
    · simp [Matrix.single]
    · intro j _ hji; simp [Matrix.single, Ne.symm hji]
    · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
  · intro i _ hii
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.single, Ne.symm hii]
  · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim

private noncomputable def cpAdd {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ₁ φ₂ : A →CP B) : A →CP B where
  toLinearMap := φ₁.toLinearMap + φ₂.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hmap : M.map (φ₁.toLinearMap + φ₂.toLinearMap) =
        M.map φ₁.toLinearMap + M.map φ₂.toLinearMap := by
      ext i j; simp [CStarMatrix.map_apply]
    rw [hmap]
    exact add_nonneg (φ₁.map_cstarMatrix_nonneg' k M hM) (φ₂.map_cstarMatrix_nonneg' k M hM)

private lemma real_approx_combine {K_mat r M₀ C_p ε t1 t2 cv cbv abv sv : ℝ}
    (hK_mat : 0 < K_mat) (hr : 0 < r) (hM₀ : 1 ≤ M₀) (hC_p : 0 ≤ C_p) (hε : 0 < ε)
    (ht1 : t1 ≤ K_mat * r * cv + abv + cbv)
    (ht2 : t2 ≤ K_mat * ((M₀ + 1) * cv + sv))
    (hcv : cv ≤ ε / (8 * (K_mat * r + K_mat * (M₀ + 1) + 1)) +
      C_p * (ε / (8 * ((K_mat * r + K_mat * (M₀ + 1) + 1) * (C_p + 1) + (1 + K_mat)))))
    (hcbv : cbv ≤ ε / (8 * (K_mat * r + K_mat * (M₀ + 1) + 1)) +
      C_p * (ε / (8 * ((K_mat * r + K_mat * (M₀ + 1) + 1) * (C_p + 1) + (1 + K_mat)))))
    (habv : abv ≤ ε / (8 * ((K_mat * r + K_mat * (M₀ + 1) + 1) * (C_p + 1) + (1 + K_mat))))
    (hsv : sv ≤ ε / (8 * ((K_mat * r + K_mat * (M₀ + 1) + 1) * (C_p + 1) + (1 + K_mat)))) :
    t1 + t2 < ε / 2 := by
  set K_C : ℝ := K_mat * r + K_mat * (M₀ + 1) + 1
  have hK_C_pos : 0 < K_C := by positivity
  set β : ℝ := ε / (8 * (K_C * (C_p + 1) + (1 + K_mat)))
  have hβ_pos : 0 < β := by positivity
  set α : ℝ := ε / (8 * K_C) + C_p * β
  have hpos1 : 0 ≤ K_mat * r + K_mat * (M₀ + 1) := by positivity
  have h1 : (K_mat * r + K_mat * (M₀ + 1)) * cv ≤ (K_mat * r + K_mat * (M₀ + 1)) * α :=
    mul_le_mul_of_nonneg_left hcv hpos1
  have h2 : K_mat * sv ≤ K_mat * β := mul_le_mul_of_nonneg_left hsv hK_mat.le
  have hK_C_eq : K_C * (ε / (8 * K_C)) = ε / 8 := by field_simp [hK_C_pos.ne']
  have hden_pos : 0 < K_C * (C_p + 1) + (1 + K_mat) := by positivity
  have hβ_eq : (K_C * (C_p + 1) + (1 + K_mat)) * β = ε / 8 := by
    dsimp only [β]; field_simp [hden_pos.ne']
  have hβ_le : (K_C * C_p + (1 + K_mat)) * β ≤ ε / 8 := by
    have hle : K_C * C_p + (1 + K_mat) ≤ K_C * (C_p + 1) + (1 + K_mat) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hle hβ_pos.le).trans_eq hβ_eq
  have hcomb : t1 + t2 ≤ K_C * α + (1 + K_mat) * β := by
    have : K_C * α = (K_mat * r + K_mat * (M₀ + 1)) * α + α := by dsimp only [K_C]; ring
    linarith
  have hfinal : K_C * α + (1 + K_mat) * β ≤ ε / 4 := by
    have : K_C * α + (1 + K_mat) * β = K_C * (ε / (8 * K_C)) + (K_C * C_p + (1 + K_mat)) * β := by
      dsimp only [α]; ring
    linarith
  linarith

private lemma exists_ucp_approx_of_hasStrongCPAP_rep_nontrivial [Nontrivial H]
    (π : Q →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcpap : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.HasStrongCPAP)
    (F : Finset Q) (V : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : UCPMap Q (CStarMatrix (Fin n) (Fin n) ℂ))
      (η : UCPMap (CStarMatrix (Fin n) (Fin n) ℂ) Q),
      ∀ a ∈ F, ∀ v ∈ V, ‖(π (η (ψ a)) - π a) v‖ < ε := by
  classical
  let _ : PartialOrder Q := CStarAlgebra.spectralOrder Q
  let _ : StarOrderedRing Q := CStarAlgebra.spectralOrderedRing Q
  let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra
  let π_M : Q →⋆ₐ[ℂ] M :=
    { toFun := fun a ↦ ⟨π a, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b ↦ Subtype.ext (map_mul π a b)
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun a b ↦ Subtype.ext (map_add π a b)
      commutes' := fun c ↦ Subtype.ext (π.commutes c)
      map_star' := fun a ↦ Subtype.ext (map_star π a) }
  obtain ⟨n, φ_M, ψ_M, _, _, hφ1, hψ1, hM_approx⟩ :=
    hcpap (F.image π_M) V (half_pos hε)
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have h10 : (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 := by ext i; exact i.elim0
    have hM10 : (1 : M) = 0 := by rw [← hψ1, h10, map_zero]
    exact one_ne_zero (congrArg Subtype.val hM10)
  let i0 : Fin n := ⟨0, hn⟩
  let ψCP : Q →CP CStarMatrix (Fin n) (Fin n) ℂ :=
    φ_M.comp (CompletelyPositiveMap.ofNonUnitalStarAlgHom π_M.toNonUnitalStarAlgHom)
  let ψ : UCPMap Q (CStarMatrix (Fin n) (Fin n) ℂ) :=
    UCPMap.ofCompletelyPositiveMap ψCP (by change φ_M (π_M 1) = 1; rw [map_one, hφ1])
  let C_M : CStarMatrix (Fin n) (Fin n) M := CStarMatrix.choiMatrix ψ_M.toLinearMap
  let D_op : VonNeumannAlgebra.Hn H n →L[ℂ] VonNeumannAlgebra.Hn H n :=
    VonNeumannAlgebra.matrixOp (fun i j ↦ (C_M i j : H →L[ℂ] H))
  obtain ⟨hD_op_pos, hD_op_mem⟩ := choi_matrixOp_nonneg_and_mem ψ_M
  let r : ℝ := ‖D_op‖ + 1
  have hr_pos : 0 < r := by positivity
  let M₀ : ℝ := (n : ℝ) * r + 1
  have hM₀_ge_one : 1 ≤ M₀ := by
    have : 0 ≤ (n : ℝ) * r := mul_nonneg (Nat.cast_nonneg n) hr_pos.le
    linarith
  let G : Finset (CStarMatrix (Fin n) (Fin n) ℂ) := insert 1 (F.image ψ)
  let V' : Finset H := V ∪ (G ×ˢ V).image (fun p ↦ (ψ_M p.1 : H →L[ℂ] H) p.2)
  let K_mat : ℝ := 1 + ∑ X ∈ G, ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖
  have hK_mat_pos : 0 < K_mat := by
    have : 0 ≤ ∑ X ∈ G, ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hK_mat_bound : ∀ X ∈ G, (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖) ≤ K_mat := fun X hX ↦ by
    have h1 := Finset.single_le_sum
      (f := fun Y : CStarMatrix (Fin n) (Fin n) ℂ ↦ ∑ i : Fin n, ∑ j : Fin n, ‖Y i j‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hX
    linarith
  have hK_mat_entry : ∀ X ∈ G, ‖X i0 i0‖ ≤ K_mat := fun X hX ↦ by
    have h1 := Finset.single_le_sum (f := fun j : Fin n ↦ ‖X i0 j‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i0)
    have h2 := Finset.single_le_sum (f := fun i : Fin n ↦ ∑ j : Fin n, ‖X i j‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i0)
    exact (h1.trans h2).trans (hK_mat_bound X hX)
  let K_C : ℝ := K_mat * r + K_mat * (M₀ + 1) + 1
  have hK_C_pos : 0 < K_C := by positivity
  let R_V : ℝ := 1 + ∑ w ∈ V', ‖w‖
  have hR_V_pos : 0 < R_V := by
    have : 0 ≤ ∑ w ∈ V', ‖w‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hR_V_bound : ∀ w ∈ V', ‖w‖ ≤ R_V := fun w hw ↦ by
    have h1 := Finset.single_le_sum (f := fun u : H ↦ ‖u‖) (fun _ _ ↦ norm_nonneg _) hw
    linarith
  let γ : ℝ := ε / (16 * K_C * R_V)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨C_p, hC_p_nonneg, hC_p_bound⟩ :=
    norm_invSqrtMax_sub_one_apply_le (H := H) hM₀_ge_one hγ_pos
  let β : ℝ := ε / (8 * (K_C * (C_p + 1) + (1 + K_mat)))
  have hβ_pos : 0 < β := by positivity
  let τ : ℝ := β / K_mat
  have hτ_pos : 0 < τ := by positivity
  let W : Finset (VonNeumannAlgebra.Hn H n) :=
    (Finset.univ ×ˢ V').image (fun p : Fin n × H ↦ PiLp.single 2 p.1 p.2)
  obtain ⟨T, hT_mem, hT_pos, hT_norm, hT_approx⟩ :=
    exists_sot_approx_of_mem_matrixVNA π hD_op_mem hD_op_pos W hτ_pos
  obtain ⟨Z, hZ_pos, hZ_norm, hZ_map⟩ :=
    exists_lift_pos_norm_le π hT_mem hT_pos hr_pos hT_norm
  let Φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Q := CStarMatrix.choiEquiv.symm Z
  let η₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP Q :=
    CompletelyPositiveMap.ofChoiNonneg Φ₀ (by
      rw [← CStarMatrix.choiEquiv_apply, LinearEquiv.apply_symm_apply]
      exact hZ_pos)
  have hη₀_apply (X : CStarMatrix (Fin n) (Fin n) ℂ) :
      η₀ X = ∑ i : Fin n, ∑ j : Fin n, X i j • Z i j := by
    simp [η₀, Φ₀, CompletelyPositiveMap.ofChoiNonneg_apply, CStarMatrix.choiEquiv_symm_apply]
  have hη₀_norm (X : CStarMatrix (Fin n) (Fin n) ℂ) :
      ‖η₀ X‖ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖) * r := by
    rw [hη₀_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((CStarMatrix.norm_entry_le_norm (M := Z)).trans hZ_norm)
      (norm_nonneg _)
  have hη₀_approx (X : CStarMatrix (Fin n) (Fin n) ℂ) (hX : X ∈ G) (w : H) (hw : w ∈ V') :
      ‖(π (η₀ X) - (ψ_M X : H →L[ℂ] H)) w‖ ≤ β := by
    have hdiff : π (η₀ X) - (ψ_M X : H →L[ℂ] H) =
        ∑ i : Fin n, ∑ j : Fin n, X i j • (T.piLpEntry i j - D_op.piLpEntry i j) := by
      have h1 : π (η₀ X) = ∑ i : Fin n, ∑ j : Fin n, X i j • T.piLpEntry i j := by
        rw [hη₀_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, ← piLpEntry_matrixRep π n Z i j, hZ_map]
      have h2 : (ψ_M X : H →L[ℂ] H) =
          ∑ i : Fin n, ∑ j : Fin n, X i j • D_op.piLpEntry i j := by
        change M.subtype (ψ_M.toLinearMap X) = _
        rw [CStarMatrix.apply_eq_sum_choiMatrix ψ_M.toLinearMap X, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        simp only [D_op, C_M, VonNeumannAlgebra.piLpEntry_matrixOp]
        rfl
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    rw [hdiff, sum_apply]
    calc ‖∑ i : Fin n, (∑ j : Fin n, X i j • (T.piLpEntry i j - D_op.piLpEntry i j)) w‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ * ‖(T.piLpEntry i j - D_op.piLpEntry i j) w‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [sum_apply]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [smul_apply, norm_smul]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ * τ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hmemW : PiLp.single 2 j w ∈ W :=
            Finset.mem_image.mpr ⟨(j, w), Finset.mem_product.mpr ⟨Finset.mem_univ j, hw⟩, rfl⟩
          have hent : (T.piLpEntry i j - D_op.piLpEntry i j) w =
              ((T - D_op) (PiLp.single 2 j w)) i := by
            simp [ContinuousLinearMap.piLpEntry_apply]
          rw [hent]
          exact (PiLp.norm_apply_le ((T - D_op) (PiLp.single 2 j w)) i).trans
            (hT_approx _ hmemW).le
      _ = (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖) * τ := by simp_rw [← Finset.sum_mul]
      _ ≤ K_mat * τ := mul_le_mul_of_nonneg_right (hK_mat_bound X hX) hτ_pos.le
      _ = β := mul_div_cancel₀ β hK_mat_pos.ne'
  let s : Q := η₀ 1
  have hs_pos : 0 ≤ s := by
    have h1 : s = ∑ i : Fin n, Z i i := by
      rw [show s = η₀ 1 from rfl, hη₀_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [h1]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    let u : Fin n → Q := Pi.single (M := fun _ : Fin n ↦ Q) i (1 : Q)
    have hZ_i := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hZ_pos u
    have hsum_i : (∑ r : Fin n, ∑ t : Fin n, star (u r) * Z r t * u t) = Z i i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [u]
        · intro t _ hti; simp [u, Pi.single_eq_of_ne hti]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro r _ hri
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        simp [u, Pi.single_eq_of_ne hri]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rwa [hsum_i] at hZ_i
  have hs_norm : ‖s‖ ≤ M₀ := by
    have h1 := hη₀_norm 1
    have hsum1 : (∑ i : Fin n, ∑ j : Fin n, ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ) i j‖) = n := by
      have hinner (i : Fin n) :
          (∑ j : Fin n, ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ) i j‖) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp [hinner]
    rw [hsum1] at h1
    linarith
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt (max 1 t))⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.max continuous_id)) ?_
    intro t
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 t)))
  let c : Q := cfc f s
  obtain ⟨hc_pos, hc_norm, hcsc_le_one⟩ := invSqrtMax_props hs_pos
  have hc_sa : IsSelfAdjoint c := hc_pos.isSelfAdjoint
  let η₁ : CStarMatrix (Fin n) (Fin n) ℂ →CP Q := (CompletelyPositiveMap.conj c).comp η₀
  have hη₁_apply (X : CStarMatrix (Fin n) (Fin n) ℂ) : η₁ X = c * η₀ X * c := by
    change star c * η₀ X * c = c * η₀ X * c
    rw [hc_sa.star_eq]
  have hrem_pos : 0 ≤ 1 - η₁ 1 := sub_nonneg.mpr (by simpa [hη₁_apply, s] using hcsc_le_one)
  let ηCP : CStarMatrix (Fin n) (Fin n) ℂ →CP Q := cpAdd η₁ (diagSingleCP i0 hrem_pos)
  have hηCP_one : ηCP 1 = 1 := by
    change η₁ 1 + diagSingleCP i0 hrem_pos 1 = 1
    rw [diagSingleCP_apply]
    simp
  let η : UCPMap (CStarMatrix (Fin n) (Fin n) ℂ) Q :=
    UCPMap.ofCompletelyPositiveMap ηCP hηCP_one
  have hcont_π : Continuous π :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le π _).continuous
  refine ⟨n, ψ, η, fun a ha v hv ↦ ?_⟩
  let X : CStarMatrix (Fin n) (Fin n) ℂ := ψ a
  have hX_mem : X ∈ G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ ha)
  have h1_mem : (1 : CStarMatrix (Fin n) (Fin n) ℂ) ∈ G := Finset.mem_insert_self _ _
  have hv_mem : v ∈ V' := Finset.mem_union_left _ hv
  have hBv_mem : (ψ_M X : H →L[ℂ] H) v ∈ V' :=
    Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(X, v), Finset.mem_product.mpr ⟨hX_mem, hv⟩, rfl⟩)
  have hS_pos : 0 ≤ π s := map_nonneg π hs_pos
  have hS_norm : ‖π s‖ ≤ M₀ := (NonUnitalStarAlgHom.norm_apply_le π s).trans hs_norm
  have hC_eq : π c = cfc f (π s) :=
    π.map_cfc f s hf_cont.continuousOn hcont_π (ha := hs_pos.isSelfAdjoint)
      (hφa := hS_pos.isSelfAdjoint)
  have hC_norm : ‖π c‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le π c).trans hc_norm
  have hS_approx (w : H) (hw : w ∈ V') : ‖(π s - 1) w‖ ≤ β := by
    simpa [s, hψ1] using hη₀_approx 1 h1_mem w hw
  have hC_approx (w : H) (hw : w ∈ V') : ‖(π c - 1) w‖ ≤ ε / (8 * K_C) + C_p * β := by
    rw [hC_eq]
    calc ‖(cfc f (π s) - 1) w‖
        ≤ 2 * γ * ‖w‖ + C_p * ‖(π s - 1) w‖ := hC_p_bound (π s) hS_pos hS_norm w
      _ ≤ 2 * γ * R_V + C_p * β :=
          add_le_add (mul_le_mul_of_nonneg_left (hR_V_bound w hw) (by positivity))
            (mul_le_mul_of_nonneg_left (hS_approx w hw) hC_p_nonneg)
      _ = ε / (8 * K_C) + C_p * β := by
          have hγ_eq : 2 * γ * R_V = ε / (8 * K_C) := by
            dsimp only [γ]; field_simp [hK_C_pos.ne', hR_V_pos.ne']; ring
          rw [hγ_eq]
  let A : H →L[ℂ] H := π (η₀ X)
  let B : H →L[ℂ] H := (ψ_M X : H →L[ℂ] H)
  let C : H →L[ℂ] H := π c
  let S : H →L[ℂ] H := π s
  have hA_norm : ‖A‖ ≤ K_mat * r :=
    (NonUnitalStarAlgHom.norm_apply_le π (η₀ X)).trans
      ((hη₀_norm X).trans (mul_le_mul_of_nonneg_right (hK_mat_bound X hX_mem) hr_pos.le))
  have hη_eq : π (η X) - B = (C * A * C - B) + X i0 i0 • (1 - C * S * C) := by
    have hηX : η X = c * η₀ X * c + X i0 i0 • (1 - c * s * c) := by
      change η₁ X + diagSingleCP i0 hrem_pos X = _
      rw [hη₁_apply, diagSingleCP_apply, hη₁_apply]
    rw [hηX, map_add, map_mul, map_mul, map_smul, map_sub, map_one, map_mul, map_mul]
    abel
  have hterm1 := norm_conj_sub_le (B := B) hC_norm hA_norm v
  have hterm2 := norm_one_sub_conj_le hC_norm hS_norm v
  have hsmul : ‖X i0 i0 • (1 - C * S * C) v‖ ≤
      K_mat * ((M₀ + 1) * ‖(C - 1) v‖ + ‖(S - 1) v‖) := by
    rw [norm_smul]
    exact mul_le_mul (hK_mat_entry X hX_mem) hterm2 (norm_nonneg _) hK_mat_pos.le
  have hη_bound : ‖(π (η X) - B) v‖ < ε / 2 := by
    rw [hη_eq, add_apply, smul_apply]
    refine (norm_add_le _ _).trans_lt ?_
    exact real_approx_combine hK_mat_pos hr_pos hM₀_ge_one hC_p_nonneg hε
      hterm1 hsmul (hC_approx v hv_mem) (hC_approx (B v) hBv_mem)
      (hη₀_approx X hX_mem v hv_mem) (hS_approx v hv_mem)
  have hM_v : ‖(B - π a) v‖ < ε / 2 :=
    hM_approx (π_M a) (Finset.mem_image_of_mem π_M ha) v hv
  have htri : (π (η X) - π a) v = (π (η X) - B) v + (B - π a) v := by
    simp only [sub_apply]; abel
  rw [htri]
  exact (norm_add_le _ _).trans_lt (by linarith)

end StrongCPAPHelpers

/-- If a unital $\ast$-representation $\pi : Q \to \mathcal{B}(H)$ of a nontrivial unital
$C^*$-algebra $Q$ generates a von Neumann algebra $\pi(Q)''$ satisfying the strong-operator
completely positive approximation property (`VonNeumannAlgebra.HasStrongCPAP`), then on every
finite subset $F \subseteq Q$ and finite vector set $V \subseteq H$ there exist $n \in \mathbb{N}$
and u.c.p. maps $\psi : Q \to M_n(\mathbb{C})$ and $\eta : M_n(\mathbb{C}) \to Q$ such that
$\|(\pi(\eta(\psi(a))) - \pi(a)) v\| < \varepsilon$ for all $a \in F$ and $v \in V$. -/
theorem exists_ucp_approx_of_hasStrongCPAP_rep.{u, v}
    {Q : Type u} [CStarAlgebra Q] [Nontrivial Q]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Q →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcpap : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.HasStrongCPAP)
    (F : Finset Q) (V : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ψ : UCPMap Q (CStarMatrix (Fin n) (Fin n) ℂ))
      (η : UCPMap (CStarMatrix (Fin n) (Fin n) ℂ) Q),
      ∀ a ∈ F, ∀ v ∈ V, ‖(π (η (ψ a)) - π a) v‖ < ε := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · obtain ⟨⟨ψ, η⟩⟩ := nonempty_ucp_pair_fin_one (Q := Q)
    refine ⟨1, ψ, η, fun a _ v _ ↦ ?_⟩
    have h0 : (π (η (ψ a)) - π a) v = 0 := Subsingleton.elim _ _
    simpa [h0] using hε
  · exact exists_ucp_approx_of_hasStrongCPAP_rep_nontrivial π hcpap F V hε

section DirectSumAndNuclearity

private noncomputable def directSumOp {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (T : ∀ i, E i →L[ℂ] E i) : PiLp 2 E →L[ℂ] PiLp 2 E :=
  ∑ i : ι,
    ((PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ E i) ∘L
      (T i ∘L PiLp.proj 2 E i)

private lemma directSumOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (T : ∀ i, E i →L[ℂ] E i) (v : PiLp 2 E) (i : ι) :
    directSumOp T v i = T i (v i) := by
  simp only [directSumOp, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, PiLp.proj_apply,
    ContinuousLinearEquiv.coe_coe]
  have hterm (j : ι) :
      ((PiLp.continuousLinearEquiv 2 ℂ E).symm
        (Pi.single (M := E) j (T j (v j)))).ofLp i =
        if h : i = j then h ▸ T j (v j) else 0 := by
    change Pi.single (M := E) j (T j (v j)) i = _
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private noncomputable def directSumStarAlgHom {Q : Type*} [CStarAlgebra Q]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (ρ : ∀ i, Q →⋆ₐ[ℂ] (E i →L[ℂ] E i)) :
    Q →⋆ₐ[ℂ] (PiLp 2 E →L[ℂ] PiLp 2 E) where
  toFun a := directSumOp (fun i ↦ ρ i a)
  map_one' := by ext v i; simp [directSumOp_apply]
  map_mul' a b := by
    ext v i; simp [directSumOp_apply, map_mul]
  map_zero' := by ext v i; simp [directSumOp_apply]
  map_add' a b := by ext v i; simp [directSumOp_apply, map_add]
  commutes' c := by
    ext v i
    simp [directSumOp_apply, Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    simp only [PiLp.inner_apply, directSumOp_apply, map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma exists_four_positiveLinearMap_decomp.{u} {Q : Type u} [CStarAlgebra Q]
    [PartialOrder Q] [StarOrderedRing Q] (f : StrongDual ℂ Q) :
    ∃ (ω : Fin 4 → (Q →ₚ[ℂ] ℂ)),
      ∀ q : Q, f q =
        ∑ r : Fin 4, (![1, -1, Complex.I, -Complex.I] : Fin 4 → ℂ) r * ω r q := by
  let fStar : StrongDual ℂ Q :=
    LinearMap.mkContinuous
      { toFun := fun q ↦ star (f (star q))
        map_add' := fun x y ↦ by simp [star_add, map_add]
        map_smul' := fun c x ↦ by simp [star_smul, map_smul] }
      ‖f‖
      (fun q ↦ by
        change ‖star (f (star q))‖ ≤ ‖f‖ * ‖q‖
        rw [norm_star]
        exact (ContinuousLinearMap.le_opNorm f (star q)).trans_eq (by rw [norm_star]))
  let fRe : StrongDual ℂ Q := (2⁻¹ : ℂ) • (f + fStar)
  let fIm : StrongDual ℂ Q := (-(2⁻¹ : ℂ) * Complex.I) • (f - fStar)
  have hfRe_herm : ∀ q : Q, fRe (star q) = star (fRe q) := fun q ↦ by
    change (2⁻¹ : ℂ) * (f (star q) + star (f (star (star q)))) =
      star ((2⁻¹ : ℂ) * (f q + star (f (star q))))
    rw [star_star, star_mul, star_add, star_star, add_comm]
    have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [h2, mul_comm]
  have hfIm_herm : ∀ q : Q, fIm (star q) = star (fIm q) := fun q ↦ by
    change (-(2⁻¹ : ℂ) * Complex.I) * (f (star q) - star (f (star (star q)))) =
      star ((-(2⁻¹ : ℂ) * Complex.I) * (f q - star (f (star q))))
    rw [star_star, star_mul, star_sub, star_star]
    have h2i : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      simp
    rw [h2i]
    ring
  obtain ⟨ω0, ω1, hRe_eq, _⟩ := exists_positiveLinearMap_sub_of_isHermitian fRe hfRe_herm
  obtain ⟨ω2, ω3, hIm_eq, _⟩ := exists_positiveLinearMap_sub_of_isHermitian fIm hfIm_herm
  refine ⟨![ω0, ω1, ω2, ω3], fun q ↦ ?_⟩
  have hsum : (∑ r : Fin 4, (![1, -1, Complex.I, -Complex.I] : Fin 4 → ℂ) r *
      (![ω0, ω1, ω2, ω3] : Fin 4 → (Q →ₚ[ℂ] ℂ)) r q) =
      ω0 q - ω1 q + Complex.I * (ω2 q - ω3 q) := by
    rw [Fin.sum_univ_four]
    change 1 * ω0 q + (-1) * ω1 q + Complex.I * ω2 q + (-Complex.I) * ω3 q = _
    ring
  rw [hsum]
  have hcombine : f q = fRe q + Complex.I * fIm q := by
    change f q = (2⁻¹ : ℂ) * (f q + fStar q) +
      Complex.I * ((-(2⁻¹ : ℂ) * Complex.I) * (f q - fStar q))
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (2⁻¹ : ℂ) * (f q - fStar q) * hI2
  rw [hcombine, hRe_eq q, hIm_eq q]

private lemma convex_ucp_eval_set {Q : Type*} [CStarAlgebra Q] {m : ℕ} (a : Fin m → Q) :
    Convex ℝ {x : Fin m → Q |
      ∃ (n : ℕ) (ψ : UCPMap Q (CStarMatrix (Fin n) (Fin n) ℂ))
        (η : UCPMap (CStarMatrix (Fin n) (Fin n) ℂ) Q), ∀ i, x i = η (ψ (a i))} := by
  let _ : PartialOrder Q := CStarAlgebra.spectralOrder Q
  let _ : StarOrderedRing Q := CStarAlgebra.spectralOrderedRing Q
  rintro x ⟨n₁, ψ₁, η₁, hx⟩ y ⟨n₂, ψ₂, η₂, hy⟩ s t hs ht hst
  let ψCP : Q →CP CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ :=
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom
      (CStarMatrix.blockDiagStarAlgHom n₁ n₂)).comp
      (ψ₁.toCompletelyPositiveMap.prod ψ₂.toCompletelyPositiveMap)
  have hψ1 : ψCP 1 = 1 := by
    change CStarMatrix.blockDiagStarAlgHom n₁ n₂ (ψ₁ 1, ψ₂ 1) = 1
    rw [map_one, map_one, CStarMatrix.blockDiagStarAlgHom_apply]
    have h1 : CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin n₁) (Fin n₁) ℂ) = 1 := rfl
    have h2 : CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin n₂) (Fin n₂) ℂ) = 1 := rfl
    rw [h1, h2, Matrix.finBlockDiag_one_one]
    rfl
  let ψ : UCPMap Q (CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) :=
    UCPMap.ofCompletelyPositiveMap ψCP hψ1
  let ηL : CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ →CP Q :=
    η₁.toCompletelyPositiveMap.comp (CStarMatrix.compressLeftCP n₁ n₂)
  let ηR : CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ →CP Q :=
    η₂.toCompletelyPositiveMap.comp (CStarMatrix.compressRightCP n₁ n₂)
  let ηCP : CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ →CP Q :=
    { toLinearMap := (s : ℂ) • ηL.toLinearMap + (t : ℂ) • ηR.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have hmap : M.map ((s : ℂ) • ηL.toLinearMap + (t : ℂ) • ηR.toLinearMap) =
            s • M.map ηL.toLinearMap + t • M.map ηR.toLinearMap := by
          ext p q
          simp [CStarMatrix.map_apply, Complex.coe_smul]
        rw [hmap]
        exact add_nonneg (smul_nonneg hs (ηL.map_cstarMatrix_nonneg' k M hM))
          (smul_nonneg ht (ηR.map_cstarMatrix_nonneg' k M hM)) }
  have hL1 : CStarMatrix.compressLeftCP n₁ n₂ 1 = 1 := by
    ext i j
    simp [CStarMatrix.compressLeftCP_apply, CStarMatrix.one_apply]
  have hR1 : CStarMatrix.compressRightCP n₁ n₂ 1 = 1 := by
    ext i j
    simp [CStarMatrix.compressRightCP_apply, CStarMatrix.one_apply]
  have hη1 : ηCP 1 = 1 := by
    change (s : ℂ) • η₁ (CStarMatrix.compressLeftCP n₁ n₂ 1) +
        (t : ℂ) • η₂ (CStarMatrix.compressRightCP n₁ n₂ 1) = 1
    rw [hL1, hR1, map_one, map_one, Complex.coe_smul, Complex.coe_smul, ← add_smul, hst, one_smul]
  let η : UCPMap (CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) Q :=
    UCPMap.ofCompletelyPositiveMap ηCP hη1
  refine ⟨n₁ + n₂, ψ, η, fun i ↦ ?_⟩
  change s • x i + t • y i =
    (s : ℂ) • η₁ (CStarMatrix.compressLeftCP n₁ n₂
        (CStarMatrix.blockDiagStarAlgHom n₁ n₂ (ψ₁ (a i), ψ₂ (a i)))) +
      (t : ℂ) • η₂ (CStarMatrix.compressRightCP n₁ n₂
        (CStarMatrix.blockDiagStarAlgHom n₁ n₂ (ψ₁ (a i), ψ₂ (a i))))
  rw [CStarMatrix.compressLeftCP_blockDiag, CStarMatrix.compressRightCP_blockDiag,
    Complex.coe_smul, Complex.coe_smul, hx i, hy i]

/-- **Choi--Effros / Effros--Lance theorem (injective representations imply nuclearity).**
Let $Q$ be a separable unital $C^*$-algebra. If every concrete unital $\ast$-representation
$\pi : Q \to \mathcal{B}(H)$ on a separable Hilbert space $H$ (in the same universe as $Q$)
generates an injective von Neumann algebra $\pi(Q)''$, then $Q$ is nuclear
(`CStarAlgebra.HasUnitalCPAP`). -/
theorem hasUnitalCPAP_of_forall_separable_rep_isInjective.{u}
    {Q : Type u} [CStarAlgebra Q] [TopologicalSpace.SeparableSpace Q]
    (hinj : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      (π : Q →⋆ₐ[ℂ] (H →L[ℂ] H)),
      π.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective) :
    HasUnitalCPAP Q := by
  classical
  rcases subsingleton_or_nontrivial Q with hsub | hnt
  · exact hasUnitalCPAP_of_subsingleton Q
  · let _ : PartialOrder Q := CStarAlgebra.spectralOrder Q
    let _ : StarOrderedRing Q := CStarAlgebra.spectralOrderedRing Q
    intro F ε hε
    let m : ℕ := F.card
    let e : Fin m ≃ F := F.equivFin.symm
    let a : Fin m → Q := fun i ↦ (e i).1
    let S : Set (Fin m → Q) := {x |
      ∃ (n : ℕ) (ψ : UCPMap Q (CStarMatrix (Fin n) (Fin n) ℂ))
        (η : UCPMap (CStarMatrix (Fin n) (Fin n) ℂ) Q), ∀ i, x i = η (ψ (a i))}
    have ha_cl : a ∈ closure S := by
      by_contra ha_not
      obtain ⟨L, u, hL_lt, hu_lt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
        (convex_ucp_eval_set a).closure isClosed_closure ha_not
      let δ : ℝ := (L a).re - u
      have hδ_pos : 0 < δ := sub_pos.mpr hu_lt
      let f : Fin m → StrongDual ℂ Q :=
        fun i ↦ L.comp (ContinuousLinearMap.single ℂ (fun _ : Fin m ↦ Q) i)
      have hL_decomp (x : Fin m → Q) : L x = ∑ i : Fin m, f i (x i) := by
        have hx : x = ∑ i : Fin m, Pi.single i (x i) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hx, map_sum]
        rfl
      let sgn : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
      have hsgn_norm (r : Fin 4) : ‖sgn r‖ = 1 := by
        fin_cases r <;> simp [sgn]
      have hdecomp_all : ∀ i : Fin m, ∃ ωi : Fin 4 → (Q →ₚ[ℂ] ℂ),
          ∀ q : Q, f i q = ∑ r : Fin 4, sgn r * ωi r q :=
        fun i ↦ exists_four_positiveLinearMap_decomp (f i)
      choose ω_fn hω_fn using hdecomp_all
      let ω : Fin m × Fin 4 → (Q →ₚ[ℂ] ℂ) := fun p ↦ ω_fn p.1 p.2
      let H : Type u := PiLp 2 (fun p : Fin m × Fin 4 ↦ (ω p).GNS)
      have hsep_coord : ∀ p : Fin m × Fin 4, TopologicalSpace.SeparableSpace (ω p).GNS := by
        intro p
        have hdense : DenseRange (fun q : Q ↦ (ω p).gnsStarAlgHom q (ω p).gnsVector) :=
          PositiveLinearMap.denseRange_gnsStarAlgHom_gnsVector (ω p)
        have hcont : Continuous (fun q : Q ↦ (ω p).gnsStarAlgHom q (ω p).gnsVector) := by
          have hlip : LipschitzWith 1 (ω p).gnsStarAlgHom :=
            LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
              rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
              exact NonUnitalStarAlgHom.norm_apply_le (ω p).gnsStarAlgHom _
          exact (ContinuousLinearMap.apply ℂ (ω p).GNS (ω p).gnsVector).continuous.comp
            hlip.continuous
        exact hdense.separableSpace hcont
      have hsep_H : TopologicalSpace.SeparableSpace H := by
        have heq := (PiLp.continuousLinearEquiv 2 ℂ (fun p : Fin m × Fin 4 ↦ (ω p).GNS)).symm
        exact heq.surjective.denseRange.separableSpace heq.continuous
      let π : Q →⋆ₐ[ℂ] (H →L[ℂ] H) := directSumStarAlgHom (fun p ↦ (ω p).gnsStarAlgHom)
      have hM_inj : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.IsInjective := hinj H π
      have hM_cpap : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.HasStrongCPAP :=
        ((VonNeumannAlgebra.isInjective_iff_hasUltraweakCPAP _).mp hM_inj).hasStrongCPAP
      let ξ : Fin m × Fin 4 → H := fun p ↦ PiLp.single 2 p (ω p).gnsVector
      have hinner_ξ (p : Fin m × Fin 4) (q : Q) : ⟪ξ p, π q (ξ p)⟫_ℂ = ω p q := by
        have hπξ : π q (ξ p) = PiLp.single 2 p ((ω p).gnsStarAlgHom q (ω p).gnsVector) := by
          ext p'
          change directSumOp (fun r ↦ (ω r).gnsStarAlgHom q) (ξ p) p' = _
          rw [directSumOp_apply]
          by_cases h : p' = p
          · subst h; simp [ξ]
          · simp [ξ, h]
        rw [hπξ, PiLp.inner_apply, Finset.sum_eq_single p]
        · simp [ξ]
        · intro p' _ hp'; simp [ξ, hp']
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      let V : Finset H := Finset.univ.image ξ
      let R_ξ : ℝ := 1 + ∑ p : Fin m × Fin 4, ‖ξ p‖
      have hR_ξ_pos : 0 < R_ξ := by
        have : 0 ≤ ∑ p : Fin m × Fin 4, ‖ξ p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
      let η_tol : ℝ := δ / R_ξ
      have hη_tol_pos : 0 < η_tol := div_pos hδ_pos hR_ξ_pos
      obtain ⟨n, ψ, η, happrox⟩ :=
        exists_ucp_approx_of_hasStrongCPAP_rep π hM_cpap F V hη_tol_pos
      let x : Fin m → Q := fun i ↦ η (ψ (a i))
      have hx_mem : x ∈ S := ⟨n, ψ, η, fun _ ↦ rfl⟩
      have hL_diff : ‖L x - L a‖ < δ := by
        have hsum : L x - L a =
            ∑ p : Fin m × Fin 4, sgn p.2 * ⟪ξ p, (π (x p.1) - π (a p.1)) (ξ p)⟫_ℂ := by
          rw [← map_sub, hL_decomp (x - a)]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.sub_apply, hω_fn i]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          rw [← hinner_ξ (i, r), map_sub]
        rw [hsum]
        calc ‖∑ p : Fin m × Fin 4, sgn p.2 * ⟪ξ p, (π (x p.1) - π (a p.1)) (ξ p)⟫_ℂ‖
            ≤ ∑ p : Fin m × Fin 4, ‖sgn p.2 * ⟪ξ p, (π (x p.1) - π (a p.1)) (ξ p)⟫_ℂ‖ :=
              norm_sum_le _ _
          _ ≤ ∑ p : Fin m × Fin 4, ‖ξ p‖ * η_tol := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [norm_mul, hsgn_norm p.2, one_mul]
              refine (norm_inner_le_norm _ _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact (happrox (a p.1) (e p.1).2 (ξ p)
                (Finset.mem_image_of_mem ξ (Finset.mem_univ p))).le
          _ = (∑ p : Fin m × Fin 4, ‖ξ p‖) * η_tol := (Finset.sum_mul _ _ _).symm
          _ < R_ξ * η_tol := by
              refine mul_lt_mul_of_pos_right ?_ hη_tol_pos
              dsimp only [R_ξ]
              linarith
          _ = δ := mul_div_cancel₀ δ hR_ξ_pos.ne'
      have hre_diff : (L a).re - (L x).re < δ := by
        have h1 : (L a).re - (L x).re = (L a - L x).re := rfl
        rw [h1]
        calc (L a - L x).re ≤ ‖L a - L x‖ := Complex.re_le_norm _
          _ = ‖L x - L a‖ := norm_sub_rev _ _
          _ < δ := hL_diff
      have hlt_u : (L x).re < u := hL_lt x (subset_closure hx_mem)
      dsimp only [δ] at hre_diff
      linarith
    obtain ⟨x, hxS, hdist⟩ := Metric.mem_closure_iff.mp ha_cl ε hε
    obtain ⟨n, ψ, η, hx⟩ := hxS
    refine ⟨n, ψ, η, fun q hq ↦ ?_⟩
    let i : Fin m := e.symm ⟨q, hq⟩
    have hai : a i = q := by simp [a, i]
    have hnorm : ‖x - a‖ < ε := by simpa [dist_eq_norm, norm_sub_rev] using hdist
    calc ‖η (ψ q) - q‖ = ‖(x - a) i‖ := by rw [Pi.sub_apply, hx i, hai]
      _ ≤ ‖x - a‖ := norm_le_pi_norm (x - a) i
      _ < ε := hnorm

end DirectSumAndNuclearity

end PaperLib.CStarAlgebra
