module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriConicAvoid
public import TauCeti.LinearAlgebra.Projectivization.Veronese

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Veronese Identification of Closed Severi Surfaces

Projective equivalence of closed Severi surfaces in $\mathbb{P}^5_K$ over an algebraically closed
field of characteristic zero with the quadratic Veronese surface $\nu_2(\mathbb{P}^2_K)$.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_linearEquiv_veronese_of_isClosedSeveriSurface`:
  every closed Severi surface in $\mathbb{P}^5_K$ over an algebraically closed field of
  characteristic zero is projectively equivalent to $\nu_2(\mathbb{P}^2_K)$.

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78, Theorem 3.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by
  fin_cases i <;> assumption

private lemma forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ m : Fin 6, P m := fun m ↦ by
  fin_cases m <;> assumption

private lemma cone_mem_affineTangentSpace_mk {K : Type*} [Field K] [Infinite K]
    {X : Set (ℙ K (Fin 6 → K))} (hclosed : Projectivization.projZariskiClosure X = X)
    {u : Fin 6 → K} (huC : u ∈ Projectivization.affineCone X) (hu0 : u ≠ 0) :
    u ∈ Projectivization.affineTangentSpace X (Projectivization.mk K u hu0) := by
  let p := Projectivization.mk K u hu0
  have hpX : p ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hu0).mp huC
  have hrep := Projectivization.rep_mem_affineTangentSpace (hclosed.symm ▸ hpX)
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp p.mk_rep
  have hc0 : c ≠ 0 := fun h0 ↦ p.rep_ne_zero (by rw [← hc, h0, zero_smul])
  have hu_eq : u = c⁻¹ • p.rep := by rw [← hc, inv_smul_smul₀ hc0]
  change u ∈ Projectivization.affineTangentSpace X p
  rw [hu_eq]
  exact Submodule.smul_mem _ c⁻¹ hrep

private lemma pderiv_comm_three {K : Type*} [CommRing K]
    (Q : MvPolynomial (Fin 3) K) (i j : Fin 3) :
    pderiv i (pderiv j Q) = pderiv j (pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, hp]
    by_cases hkj : k = j <;> by_cases hki : k = i
    · subst hkj; subst hki; simp
    · subst hkj; simp [hki]
    · subst hki; simp [hkj]
    · simp [hkj, hki]

private lemma linearIndependent_fin3_of_fin6 {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {b : Fin 6 → V} (hb : LinearIndependent K b)
    (i₀ i₁ i₂ : Fin 6) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    LinearIndependent K ![b i₀, b i₁, b i₂] := by
  have hcomp : (b ∘ ![i₀, i₁, i₂]) = ![b i₀, b i₁, b i₂] := by
    ext a; fin_cases a <;> rfl
  rw [← hcomp]
  refine hb.comp ![i₀, i₁, i₂] fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [h01, h01.symm, h02, h02.symm, h12, h12.symm] at hij ⊢

section VeroneseIdentification

private lemma coeff_one_aeval_line_fin {K ι : Type*} [CommRing K] [Fintype ι]
    (a v : ι → K) (f : MvPolynomial ι K) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) f).coeff
        1 =
      ∑ i : ι, eval a (pderiv i f) * v i := by
  classical
  have h0 : ∀ g : MvPolynomial ι K,
      (MvPolynomial.aeval
        (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) g).coeff 0 =
        eval a g := fun g ↦ by
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [Polynomial.mul_coeff_zero, hp]
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      mul_comm (Polynomial.C (v j)) Polynomial.X, ← mul_assoc, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_X, h0 p, hp, Finset.sum_mul]
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul]
    rw [Finset.sum_add_distrib]
    simp only [pderiv_X, Pi.single_apply, MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_left_inj]
    congr 1; ext x; ring

private lemma eq_quadForm3_of_isHomogeneous_two {K : Type*} [Field K] [CharZero K]
    {Q : MvPolynomial (Fin 3) K} (hQ : Q.IsHomogeneous 2) :
    Q = C (2⁻¹ * eval 0 (pderiv 0 (pderiv 0 Q))) * MvPolynomial.X 0 ^ 2 +
      C (2⁻¹ * eval 0 (pderiv 1 (pderiv 1 Q))) * MvPolynomial.X 1 ^ 2 +
      C (2⁻¹ * eval 0 (pderiv 2 (pderiv 2 Q))) * MvPolynomial.X 2 ^ 2 +
      C (eval 0 (pderiv 0 (pderiv 1 Q))) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      C (eval 0 (pderiv 0 (pderiv 2 Q))) * MvPolynomial.X 0 * MvPolynomial.X 2 +
      C (eval 0 (pderiv 1 (pderiv 2 Q))) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  let R : MvPolynomial (Fin 3) K :=
    C (2⁻¹ * eval 0 (pderiv 0 (pderiv 0 Q))) * MvPolynomial.X 0 ^ 2 +
      C (2⁻¹ * eval 0 (pderiv 1 (pderiv 1 Q))) * MvPolynomial.X 1 ^ 2 +
      C (2⁻¹ * eval 0 (pderiv 2 (pderiv 2 Q))) * MvPolynomial.X 2 ^ 2 +
      C (eval 0 (pderiv 0 (pderiv 1 Q))) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      C (eval 0 (pderiv 0 (pderiv 2 Q))) * MvPolynomial.X 0 * MvPolynomial.X 2 +
      C (eval 0 (pderiv 1 (pderiv 2 Q))) * MvPolynomial.X 1 * MvPolynomial.X 2
  have hsq : ∀ a : Fin 3, (MvPolynomial.X (R := K) a ^ 2).IsHomogeneous 2 := fun a ↦ by
    simpa using (isHomogeneous_X K a).pow 2
  have hpr : ∀ a b : Fin 3,
      (MvPolynomial.X (R := K) a * MvPolynomial.X b).IsHomogeneous 2 := fun a b ↦
    (isHomogeneous_X K a).mul (isHomogeneous_X K b)
  have hR_hom : R.IsHomogeneous 2 := by
    change R ∈ homogeneousSubmodule (Fin 3) K 2
    dsimp only [R]
    simp only [mul_assoc]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ ((hsq 0).C_mul _) ((hsq 1).C_mul _))
        ((hsq 2).C_mul _)) ((hpr 0 1).C_mul _)) ((hpr 0 2).C_mul _)) ((hpr 1 2).C_mul _)
  have hdiff_hom : (Q - R).IsHomogeneous 2 := hQ.sub hR_hom
  have hmin2 : HasMinDeg 2 (Q - R) := by
    rw [hasMinDeg_iff_homogeneousComponent]
    intro d hd; ext s
    have hz0 : (0 : MvPolynomial (Fin 3) K).coeff s = 0 := by simp
    rw [MvPolynomial.coeff_homogeneousComponent, hz0]
    split_ifs with hs
    · by_contra hc0
      have h2 := hdiff_hom hc0
      change (s.sum fun _ r ↦ r) = d at hs
      rw [Finsupp.weight_apply,
        show (s.sum fun i r ↦ r • (1 : Fin 3 → ℕ) i) = s.sum fun _ r ↦ r by simp] at h2
      omega
    · rfl
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hp2_0 : ∀ i j : Fin 3, eval 0 (pderiv j (pderiv i (Q - R))) = 0 := by
    have hR : ∀ i j : Fin 3, eval 0 (pderiv j (pderiv i R)) = eval 0 (pderiv i (pderiv j Q)) := by
      intro i j
      dsimp only [R]
      by_cases hij : i = j
      · subst hij
        fin_cases i <;> (simp [pow_two]; field_simp [h2ne]; ring)
      · fin_cases i <;> fin_cases j <;>
          simp [pow_two, pderiv_comm_three Q 1 0, pderiv_comm_three Q 2 0,
            pderiv_comm_three Q 2 1] at hij ⊢
    intro i j
    rw [map_sub, map_sub, map_sub, hR i j, pderiv_comm_three Q j i, sub_self]
  have h0 : eval 0 (Q - R) = 0 :=
    (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_mono (by decide : 1 ≤ 2) hmin2)
  have hp1_0 : ∀ i : Fin 3, eval 0 (pderiv i (Q - R)) = 0 := fun i ↦
    (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_pderiv i hmin2)
  have hmin3 : HasMinDeg 3 (Q - R) :=
    hasMinDeg_succ_of_pderiv h0 fun i ↦
      hasMinDeg_succ_of_pderiv (hp1_0 i) fun j ↦ (hasMinDeg_one_iff_eval_zero _).mpr (hp2_0 i j)
  have hhom2_zero := (hasMinDeg_iff_homogeneousComponent 3 (Q - R)).mp hmin3 2 (by decide)
  rw [MvPolynomial.homogeneousComponent_of_mem hdiff_hom, ite_eq_left rfl] at hhom2_zero
  exact sub_eq_zero.mp hhom2_zero

private lemma conic_off_diag_quadric {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {vA vB vC vBC : Fin 6 → K}
    (hvAC : vA ∈ Projectivization.affineCone X) (hvBC : vB ∈ Projectivization.affineCone X)
    (hvCC : vC ∈ Projectivization.affineCone X)
    (hvA : vA ≠ 0) (hvB : vB ≠ 0) (hvC : vC ≠ 0)
    (hrkA : ∀ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K)),
      e (Pi.single 0 1) = vA →
      let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
      IsNormalizedSeveriAtOrigin K X' →
      ∀ f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K,
        IsLocalImplicitFrame K X' f → sffQuadRank K f = 3)
    (hvBC_B : vBC ∈ Projectivization.affineTangentSpace X (Projectivization.mk K vB hvB))
    (hvBC_C : vBC ∈ Projectivization.affineTangentSpace X (Projectivization.mk K vC hvC))
    {π : (Fin 6 → K) →ₗ[K] (Fin 3 → K)} (hsurj : Function.Surjective π)
    (hker : LinearMap.ker π =
      Projectivization.affineTangentSpace X (Projectivization.mk K vA hvA))
    (hπB : π vB = ![1, 0, 0]) (hπC : π vC = ![0, 0, 1]) (hπBC : π vBC = ![0, 1, 0]) :
    ∃ s : K, s ≠ 0 ∧
      linearPullbackAlgHom π (C (s⁻¹ ^ 2) * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.X 0 * MvPolynomial.X 2) ∈
          MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) := by
  obtain ⟨_, Q, hQ_hom, hQ_irr, hQ_mem⟩ :=
    exists_conic_tangential_projection_of_rank_three hX hvAC hvA hrkA hsurj hker
  let c00 := 2⁻¹ * eval 0 (pderiv 0 (pderiv 0 Q))
  let c11 := 2⁻¹ * eval 0 (pderiv 1 (pderiv 1 Q))
  let c22 := 2⁻¹ * eval 0 (pderiv 2 (pderiv 2 Q))
  let c01 := eval 0 (pderiv 0 (pderiv 1 Q))
  let c02 := eval 0 (pderiv 0 (pderiv 2 Q))
  let c12 := eval 0 (pderiv 1 (pderiv 2 Q))
  have hQ_exp : Q = C c00 * MvPolynomial.X 0 ^ 2 + C c11 * MvPolynomial.X 1 ^ 2 +
      C c22 * MvPolynomial.X 2 ^ 2 + C c01 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      C c02 * MvPolynomial.X 0 * MvPolynomial.X 2 +
      C c12 * MvPolynomial.X 1 * MvPolynomial.X 2 := eq_quadForm3_of_isHomogeneous_two hQ_hom
  have hev_zero : ∀ v ∈ Projectivization.affineCone X, eval (π v) Q = 0 := fun v hv ↦ by
    rw [← eval_linearPullbackAlgHom]
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hQ_mem v hv
  have hc00_0 : c00 = 0 := by
    have h := hev_zero vB hvBC
    rw [hπB, hQ_exp] at h
    simpa using h
  have hc22_0 : c22 = 0 := by
    have h := hev_zero vC hvCC
    rw [hπC, hQ_exp] at h
    simpa using h
  have hdir_zero : ∀ {v : Fin 6 → K} (hv : v ≠ 0),
      vBC ∈ Projectivization.affineTangentSpace X (Projectivization.mk K v hv) →
      ∑ a : Fin 3, eval (π v) (pderiv a Q) * π vBC a = 0 := fun {v} hv htan ↦ by
    rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hv rfl,
      MvPolynomial.mem_zariskiTangentSubspace_iff] at htan
    have hlhs := congrFun htan ⟨linearPullbackAlgHom π Q, hQ_mem⟩
    simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply] at hlhs
    let g6 : Fin 6 → Polynomial K :=
      fun i ↦ Polynomial.C (v i) + Polynomial.C (vBC i) * Polynomial.X
    let g3 : Fin 3 → Polynomial K :=
      fun a ↦ Polynomial.C (π v a) + Polynomial.C (π vBC a) * Polynomial.X
    have hg_eq : aeval g6 (linearPullbackAlgHom π Q) = aeval g3 Q := by
      have hsub0 : aeval g6 (linearPullbackAlgHom π Q) - aeval g3 Q = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _ <|
          Set.infinite_univ.mono fun t _ ↦ by
            rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub]
            have hc6 := AlgHom.congr_fun (comp_aeval g6 (Polynomial.aeval t))
              (linearPullbackAlgHom π Q)
            have hc3 := AlgHom.congr_fun (comp_aeval g3 (Polynomial.aeval t)) Q
            simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval, g6, g3,
              Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
              at hc6 hc3
            have hlin_π : π (fun i ↦ v i + vBC i * t) = fun a ↦ π v a + π vBC a * t := by
              rw [show (fun i ↦ v i + vBC i * t) = v + t • vBC by ext i; simp [mul_comm],
                map_add, map_smul]
              ext a; simp [mul_comm]
            rw [hc6, hc3, eval_linearPullbackAlgHom, hlin_π, sub_self]
      exact sub_eq_zero.mp hsub0
    have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hg_eq
    rw [coeff_one_aeval_line_fin, coeff_one_aeval_line_fin] at hc1
    exact hc1.symm.trans hlhs
  have hc01_0 : c01 = 0 := by
    have h := hdir_zero hvB hvBC_B
    rw [hπB, hπBC, Fin.sum_univ_three] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      show ∀ a b c : K, ![a, b, c] 2 = c from fun _ _ _ ↦ rfl,
      mul_zero, mul_one, zero_add, add_zero] at h
    rw [hQ_exp, hc00_0, hc22_0] at h
    simpa [pow_two] using h
  have hc12_0 : c12 = 0 := by
    have h := hdir_zero hvC hvBC_C
    rw [hπC, hπBC, Fin.sum_univ_three] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      show ∀ a b c : K, ![a, b, c] 2 = c from fun _ _ _ ↦ rfl,
      mul_zero, mul_one, zero_add, add_zero] at h
    rw [hQ_exp, hc00_0, hc22_0] at h
    simpa [pow_two] using h
  have hQ_red : Q = C c11 * MvPolynomial.X 1 ^ 2 + C c02 * MvPolynomial.X 0 * MvPolynomial.X 2 := by
    rw [hQ_exp, hc00_0, hc22_0, hc01_0, hc12_0, map_zero]; ring
  have hnot_unit_hom : ∀ P : MvPolynomial (Fin 3) K, eval 0 P = 0 → ¬ IsUnit P := by
    rintro P hP0 ⟨u, hu_eq⟩
    have h := congrArg (eval (0 : Fin 3 → K)) u.val_inv
    rw [hu_eq, eval_mul, hP0, zero_mul, map_one] at h
    exact zero_ne_one h
  have hc11_ne : c11 ≠ 0 := fun hc0 ↦ by
    have hfac : Q = (C c02 * MvPolynomial.X 0) * MvPolynomial.X 2 := by
      rw [hQ_red, hc0, map_zero]; ring
    rcases hQ_irr.isUnit_or_isUnit hfac with hu1 | hu2
    · exact hnot_unit_hom _ (by simp) hu1
    · exact hnot_unit_hom _ (by simp) hu2
  have hc02_ne : c02 ≠ 0 := fun hc0 ↦ by
    have hfac : Q = (C c11 * MvPolynomial.X 1) * MvPolynomial.X 1 := by
      rw [hQ_red, hc0, map_zero]; ring
    rcases hQ_irr.isUnit_or_isUnit hfac with hu1 | hu2
    · exact hnot_unit_hom _ (by simp) hu1
    · exact hnot_unit_hom _ (by simp) hu2
  obtain ⟨s, hs_sq⟩ := IsAlgClosed.exists_pow_nat_eq (-c11⁻¹ * c02) (by decide : 0 < 2)
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    rw [hs0, zero_pow two_ne_zero] at hs_sq
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc11_ne)) hc02_ne hs_sq.symm
  refine ⟨s, hs_ne, ?_⟩
  have hsinv_sq : s⁻¹ ^ 2 = -c02⁻¹ * c11 := by
    rw [inv_pow, hs_sq, _root_.mul_inv_rev, inv_neg, inv_inv]; ring
  have hrel : C (s⁻¹ ^ 2) * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 =
      C (-c02⁻¹) * Q := by
    rw [hsinv_sq, hQ_red]
    have hc02_inv : (C c02⁻¹ : MvPolynomial (Fin 3) K) * C c02 = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc02_ne, map_one]
    simp only [map_mul, map_neg]
    linear_combination (MvPolynomial.X 0 * MvPolynomial.X 2) * hc02_inv
  rw [hrel, map_mul]
  exact Ideal.mul_mem_left _ _ hQ_mem

private def veroneseCoord6 : {α : Fin 3 → ℕ // ∑ i, α i = 2} ≃ Fin 6 where
  toFun α :=
    if α.1 0 = 2 then 0
    else if α.1 0 = 1 then (if α.1 1 = 1 then 1 else 2)
    else if α.1 1 = 2 then 3
    else if α.1 1 = 1 then 4
    else 5
  invFun m := match m with
    | 0 => ⟨![2, 0, 0], by decide⟩
    | 1 => ⟨![1, 1, 0], by decide⟩
    | 2 => ⟨![1, 0, 1], by decide⟩
    | 3 => ⟨![0, 2, 0], by decide⟩
    | 4 => ⟨![0, 1, 1], by decide⟩
    | 5 => ⟨![0, 0, 2], by decide⟩
  left_inv α := by
    rcases α with ⟨α, hα⟩
    have hsum : α 0 + α 1 + α 2 = 2 := by simpa [Fin.sum_univ_three, add_assoc] using hα
    ext1; ext i
    dsimp only
    split_ifs <;> (revert i; refine forall_fin3 ?_ ?_ ?_ <;> (dsimp; omega))
  right_inv m := by fin_cases m <;> rfl

private lemma exists_veronese_preimage_of_quad_rels {K : Type*} [Field K] [IsAlgClosed K]
    {y : Fin 6 → K} (hy_ne : y ≠ 0)
    (h11 : y 1 ^ 2 = y 0 * y 3) (h22 : y 2 ^ 2 = y 0 * y 5) (h44 : y 4 ^ 2 = y 3 * y 5)
    (h04 : y 0 * y 4 = y 1 * y 2) (h14 : y 1 * y 4 = y 3 * y 2)
    (h24 : y 2 * y 4 = y 5 * y 1) :
    ∃ u : Fin 3 → K, u ≠ 0 ∧
      (![u 0 ^ 2, u 0 * u 1, u 0 * u 2, u 1 ^ 2, u 1 * u 2, u 2 ^ 2] : Fin 6 → K) = y := by
  let M : Matrix (Fin 3) (Fin 3) K := ![![y 0, y 1, y 2], ![y 1, y 3, y 4], ![y 2, y 4, y 5]]
  have hM_sq : ∀ i j : Fin 3, M i j ^ 2 = M i i * M j j :=
    forall_fin3
      (forall_fin3 (pow_two (y 0)) h11 h22)
      (forall_fin3 (h11.trans (mul_comm _ _)) (pow_two (y 3)) h44)
      (forall_fin3 (h22.trans (mul_comm _ _)) (h44.trans (mul_comm _ _)) (pow_two (y 5)))
  have hM_rk1 : ∀ i j l : Fin 3, M i j * M i l = M i i * M j l :=
    forall_fin3
      (forall_fin3
        (forall_fin3 rfl rfl rfl)
        (forall_fin3 (mul_comm (y 1) (y 0)) ((pow_two (y 1)).symm.trans h11) h04.symm)
        (forall_fin3 (mul_comm (y 2) (y 0)) ((mul_comm (y 2) (y 1)).trans h04.symm)
          ((pow_two (y 2)).symm.trans h22)))
      (forall_fin3
        (forall_fin3 ((pow_two (y 1)).symm.trans (h11.trans (mul_comm _ _)))
          (mul_comm (y 1) (y 3)) h14)
        (forall_fin3 rfl rfl rfl)
        (forall_fin3 ((mul_comm (y 4) (y 1)).trans h14) (mul_comm (y 4) (y 3))
          ((pow_two (y 4)).symm.trans h44)))
      (forall_fin3
        (forall_fin3 ((pow_two (y 2)).symm.trans (h22.trans (mul_comm _ _)))
          h24 (mul_comm (y 2) (y 5)))
        (forall_fin3 ((mul_comm (y 4) (y 2)).trans h24)
          ((pow_two (y 4)).symm.trans (h44.trans (mul_comm _ _))) (mul_comm (y 4) (y 5)))
        (forall_fin3 rfl rfl rfl))
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hy_ne
  obtain ⟨i₀, j₀, hMij⟩ : ∃ i₀ j₀ : Fin 3, M i₀ j₀ ≠ 0 :=
    forall_fin6 (P := fun m ↦ y m ≠ 0 → ∃ i₀ j₀ : Fin 3, M i₀ j₀ ≠ 0)
      (fun h ↦ ⟨0, 0, h⟩) (fun h ↦ ⟨0, 1, h⟩) (fun h ↦ ⟨0, 2, h⟩)
      (fun h ↦ ⟨1, 1, h⟩) (fun h ↦ ⟨1, 2, h⟩) (fun h ↦ ⟨2, 2, h⟩) m₀ hm₀
  have hMii : M i₀ i₀ ≠ 0 :=
    fun h0 ↦ hMij (sq_eq_zero_iff.mp (by rw [hM_sq i₀ j₀, h0, zero_mul]))
  obtain ⟨r, hr_sq⟩ := IsAlgClosed.exists_pow_nat_eq (M i₀ i₀) (by decide : 0 < 2)
  have hr_ne : r ≠ 0 := fun h0 ↦ hMii (by rw [← hr_sq, h0, zero_pow two_ne_zero])
  let u : Fin 3 → K := fun j ↦ r⁻¹ * M i₀ j
  have hu_ne : u ≠ 0 := Function.ne_iff.mpr ⟨i₀, by
    dsimp only [u]; rw [← hr_sq, pow_two, inv_mul_cancel_left₀ hr_ne]; exact hr_ne⟩
  have hu_prod : ∀ j l : Fin 3, u j * u l = M j l := fun j l ↦ by
    dsimp only [u]
    have h1 : r⁻¹ * M i₀ j * (r⁻¹ * M i₀ l) = (r ^ 2)⁻¹ * (M i₀ j * M i₀ l) := by ring
    rw [h1, hr_sq, hM_rk1 i₀ j l, inv_mul_cancel_left₀ hMii]
  refine ⟨u, hu_ne, funext <| forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact (pow_two (u 0)).trans (hu_prod 0 0)
  · exact hu_prod 0 1
  · exact hu_prod 0 2
  · exact (pow_two (u 1)).trans (hu_prod 1 1)
  · exact hu_prod 1 2
  · exact (pow_two (u 2)).trans (hu_prod 2 2)

private lemma eq_veronese_image_of_subset {K : Type*} [Field K] [IsAlgClosed K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    (coord_ver : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K))
    (e : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin 6 → K))
    (he_ver : ∀ u : Fin 3 → K, e (TauCeti.veroneseMonomials 2 u) =
      coord_ver ![u 0 ^ 2, u 0 * u 1, u 0 * u 2, u 1 ^ 2, u 1 * u 2, u 2 ^ 2])
    (hX_sub_V' : X ⊆ Projectivization.map e.toLinearMap e.injective ''
      Set.range (Projectivization.veronese (N := 3) K 2)) :
    X = Projectivization.map e.toLinearMap e.injective ''
      Set.range (Projectivization.veronese (N := 3) K 2) := by
  classical
  let cone := Projectivization.affineCone X
  let I := MvPolynomial.vanishingIdeal K cone
  let V' : Set (ℙ K (Fin 6 → K)) :=
    Projectivization.map e.toLinearMap e.injective ''
      Set.range (Projectivization.veronese (N := 3) K 2)
  let q_mon : Fin 6 → MvPolynomial (Fin 3) K :=
    ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
      MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 2 ^ 2]
  let φ_ver : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval fun a ↦ ∑ m : Fin 6, C (coord_ver (Pi.single m 1) a) * q_mon m
  have hev_φ_ver : ∀ (u : Fin 3 → K) (F : MvPolynomial (Fin 6) K),
      eval u (φ_ver F) = eval (e (TauCeti.veroneseMonomials 2 u)) F := fun u F ↦ by
    have ha_eq : ∀ a : Fin 6,
        eval u (∑ m : Fin 6, C (coord_ver (Pi.single m 1) a) * q_mon m) =
          e (TauCeti.veroneseMonomials 2 u) a := fun a ↦ by
      rw [he_ver u, map_sum]
      conv_rhs => rw [show (![u 0 ^ 2, u 0 * u 1, u 0 * u 2, u 1 ^ 2, u 1 * u 2, u 2 ^ 2] :
          Fin 6 → K) = ∑ m : Fin 6,
            ![u 0 ^ 2, u 0 * u 1, u 0 * u 2, u 1 ^ 2, u 1 * u 2, u 2 ^ 2] m •
              Pi.single m (1 : K) by ext m; simp [Pi.single_apply]]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      clear hm
      rw [eval_mul, eval_C, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      revert m; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [q_mon]
    induction F using MvPolynomial.induction_on with
    | C r => dsimp only [φ_ver]; simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p a hp =>
      rw [map_mul, eval_mul, eval_mul, eval_X, hp]
      dsimp only [φ_ver]; rw [aeval_X, ha_eq a]
  let J := RingHom.ker φ_ver.toRingHom
  have hJ_prime : J.IsPrime := RingHom.ker_isPrime φ_ver.toRingHom
  have hJ_le_I : J ≤ I := fun F hF ↦ MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hvC ↦ by
    rw [aeval_eq_eval]
    by_cases hv0 : v = 0
    · subst hv0
      have h0 : e (TauCeti.veroneseMonomials 2 0) = 0 := by
        rw [he_ver 0]; simp
      rw [← h0, ← hev_φ_ver 0 F]
      have hF0 : φ_ver F = 0 := RingHom.mem_ker.mp hF
      rw [hF0, map_zero]
    · have hpV' : Projectivization.mk K v hv0 ∈ V' :=
        hX_sub_V' ((Projectivization.mem_affineCone_iff_mk_mem hv0).mp hvC)
      obtain ⟨_, ⟨q_u, rfl⟩, hmk⟩ := hpV'
      induction q_u using Projectivization.ind with | h u₀ hu₀ =>
      have hmk' := hmk.symm
      rw [Projectivization.veronese_mk, Projectivization.map_mk,
        Projectivization.mk_eq_mk_iff'] at hmk'
      obtain ⟨c, hc⟩ := hmk'
      have hc' : c • e (TauCeti.veroneseMonomials 2 u₀) = v := hc
      obtain ⟨s, hs_sq⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
      have hv_eq : v = e (TauCeti.veroneseMonomials 2 (s • u₀)) := by
        rw [TauCeti.veroneseMonomials_smul, hs_sq, map_smul, hc']
      rw [hv_eq, ← hev_φ_ver (s • u₀) F]
      have hF0 : φ_ver F = 0 := RingHom.mem_ker.mp hF
      rw [hF0, map_zero]
  have hI_le_J : I ≤ J := by
    by_contra hnot
    obtain ⟨f_bad, hf_I, hf_notJ⟩ : ∃ f_bad ∈ I, f_bad ∉ J := Set.not_subset.mp hnot
    let A_J := MvPolynomial (Fin 6) K ⧸ J
    have : IsDomain A_J := Ideal.Quotient.isDomain J
    let ψ_J : A_J →+* MvPolynomial (Fin 3) K :=
      Ideal.Quotient.lift J φ_ver.toRingHom fun _ h ↦ h
    have hψ_inj : Function.Injective ψ_J := fun x₁ x₂ hx ↦ by
      obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact RingHom.mem_ker.mpr (by
        change φ_ver (p₁ - p₂) = 0; rw [map_sub, sub_eq_zero]; exact hx)
    have hψ_int : ψ_J.IsIntegral := by
      let Y_coord (m : Fin 6) : MvPolynomial (Fin 6) K :=
        ∑ i : Fin 6, C (coord_ver.symm (Pi.single i 1) m) * MvPolynomial.X i
      have hφ_Y : ∀ m : Fin 6, φ_ver (Y_coord m) = q_mon m := fun m ↦ by
        simp only [Y_coord, φ_ver, map_sum, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_X]
        have horth : ∀ n : Fin 6,
            (∑ i : Fin 6, coord_ver.symm (Pi.single i 1) m * coord_ver (Pi.single n 1) i) =
              if n = m then 1 else 0 := fun n ↦ by
          have hexp : coord_ver (Pi.single n 1) =
              ∑ i : Fin 6, coord_ver (Pi.single n 1) i • Pi.single i (1 : K) := by
            ext i; simp [Pi.single_apply]
          have h := congrFun (congrArg coord_ver.symm hexp) m
          rw [coord_ver.symm_apply_apply, map_sum, Finset.sum_apply] at h
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (coord_ver _ _)] at h
          rw [← h, Pi.single_apply]
          by_cases hnm : n = m
          · subst hnm; simp
          · simp [hnm, Ne.symm hnm]
        trans ∑ n : Fin 6,
            C (∑ i : Fin 6, coord_ver.symm (Pi.single i 1) m * coord_ver (Pi.single n 1) i) *
              q_mon n
        · simp only [Fin.sum_univ_six, map_add, map_mul]; ring
        · simp_rw [horth]; clear horth; revert m
          refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
      have hX_int : ∀ j : Fin 3, ψ_J.IsIntegralElem (MvPolynomial.X j) := fun j ↦ by
        let idx : Fin 3 → Fin 6 := ![0, 3, 5]
        have hsq_j : MvPolynomial.X j ^ 2 = ψ_J (Ideal.Quotient.mk J (Y_coord (idx j))) := by
          change MvPolynomial.X j ^ 2 = φ_ver (Y_coord (idx j))
          rw [hφ_Y]; fin_cases j <;> rfl
        refine ⟨Polynomial.X ^ 2 - Polynomial.C (Ideal.Quotient.mk J (Y_coord (idx j))),
          Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hsq_j, sub_self]
      intro P
      induction P using MvPolynomial.induction_on with
      | C r =>
        have hr : (C r : MvPolynomial (Fin 3) K) = ψ_J (Ideal.Quotient.mk J (C r)) := by
          change C r = φ_ver (C r); dsimp only [φ_ver]; simp
        rw [hr]; exact RingHom.isIntegralElem_map ψ_J (x := Ideal.Quotient.mk J (C r))
      | add p q hp hq => exact hp.add ψ_J hq
      | mul_X p j hp => exact hp.mul ψ_J (hX_int j)
    have hdim_AJ : ringKrullDim A_J = 3 := by
      let : Algebra A_J (MvPolynomial (Fin 3) K) := ψ_J.toAlgebra
      have : Algebra.IsIntegral A_J (MvPolynomial (Fin 3) K) := ⟨hψ_int⟩
      have : FaithfulSMul A_J (MvPolynomial (Fin 3) K) :=
        (faithfulSMul_iff_algebraMap_injective _ _).mpr hψ_inj
      have h := TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A_J)
        (S := MvPolynomial (Fin 3) K)
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h
      exact h.symm
    let π_quot : A_J →+* MvPolynomial (Fin 6) K ⧸ I := Ideal.Quotient.factor hJ_le_I
    have hr_ne0 : Ideal.Quotient.mk J f_bad ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    have hr_mem : Ideal.Quotient.mk J f_bad ∈ nonZeroDivisors A_J :=
      mem_nonZeroDivisors_of_ne_zero hr_ne0
    have hr_kill : π_quot (Ideal.Quotient.mk J f_bad) = 0 := by
      change Ideal.Quotient.mk I f_bad = 0
      rwa [Ideal.Quotient.eq_zero_iff_mem]
    have hsucc := ringKrullDim_succ_le_of_surjective π_quot
      (Ideal.Quotient.factor_surjective hJ_le_I) hr_mem hr_kill
    have hdim_AI : ringKrullDim (MvPolynomial (Fin 6) K ⧸ I) = 3 := by
      have h1 := Projectivization.ringKrullDim_quotient_vanishingIdeal_affineCone X
      rw [hX.2.2.2.2.1] at h1
      exact h1
    rw [hdim_AI, hdim_AJ] at hsucc
    exact absurd hsucc (by norm_cast)
  have hV'_sub_X : V' ⊆ X := by
    rintro _ ⟨_, ⟨q_u, rfl⟩, rfl⟩
    induction q_u using Projectivization.ind with | h u hu =>
    rw [Projectivization.veronese_mk, Projectivization.map_mk]
    have hvC : e (TauCeti.veroneseMonomials 2 u) ∈ cone :=
      (mem_affineCone_iff_forall_vanishingIdeal hX.1).mpr fun F hF ↦ by
        rw [← hev_φ_ver u F]
        have hF0 : φ_ver F = 0 := RingHom.mem_ker.mp (hI_le_J hF)
        rw [hF0, map_zero]
    exact (Projectivization.mem_affineCone_iff_mk_mem
      (e.map_ne_zero_iff.mpr (TauCeti.veroneseMonomials_ne_zero 2 hu))).mp hvC
  exact Set.Subset.antisymm hX_sub_V' hV'_sub_X

/-- **Veronese Identification of Closed Severi Surfaces**: over an algebraically closed field of
characteristic zero, every `IsClosedSeveriSurface` in $\mathbb{P}^5_K$ equals a projective linear
image of $\nu_2(\mathbb{P}^2_K)$. -/
theorem exists_linearEquiv_veronese_of_isClosedSeveriSurface {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X) :
    ∃ e : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin 6 → K),
      X = Projectivization.map e.toLinearMap e.injective ''
        Set.range (Projectivization.veronese (N := 3) K 2) := by
  classical
  let cone := Projectivization.affineCone X
  let I := MvPolynomial.vanishingIdeal K cone
  obtain ⟨h_II, hh_II, hgen⟩ := exists_generic_sffRank_eq_three hX
  obtain ⟨v₀₀, v₁₁, hv₀₀, hv₁₁, hv₀₀C, hv₁₁C, hv₀₀_h, hv₁₁_h, hsup01, hv₀₀_not_T₁, hv₁₁_not_T₀⟩ :=
    exists_pair_cone_finrank_sup_eq_five hX hh_II
  let p₀ := Projectivization.mk K v₀₀ hv₀₀
  let p₁ := Projectivization.mk K v₁₁ hv₁₁
  have hp₀X : p₀ ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hv₀₀).mp hv₀₀C
  have hp₁X : p₁ ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hv₁₁).mp hv₁₁C
  let T₀ := Projectivization.affineTangentSpace X p₀
  let T₁ := Projectivization.affineTangentSpace X p₁
  have hT₀_dim : Module.finrank K T₀ = 3 := hX.2.2.2.2.2.1 p₀ hp₀X
  have hT₁_dim : Module.finrank K T₁ = 3 := hX.2.2.2.2.2.1 p₁ hp₁X
  have hv₀₀_T₀ : v₀₀ ∈ T₀ := cone_mem_affineTangentSpace_mk hX.1 hv₀₀C hv₀₀
  have hv₁₁_T₁ : v₁₁ ∈ T₁ := cone_mem_affineTangentSpace_mk hX.1 hv₁₁C hv₁₁
  have hinf01_dim : Module.finrank K ↥(T₀ ⊓ T₁) = 1 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq T₀ T₁
    rw [hsup01, hT₀_dim, hT₁_dim] at hs; omega
  have hinf01_ne : T₀ ⊓ T₁ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hinf01_dim; omega
  obtain ⟨v₀₁, hv₀₁_mem, hv₀₁⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf01_ne
  have hspan_inf01 : (K ∙ v₀₁) = T₀ ⊓ T₁ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀₁_mem))
      ((finrank_span_singleton hv₀₁).trans hinf01_dim.symm)
  have hli_S₀ : LinearIndependent K ![v₀₀, v₀₁] := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have hm : g 0 • v₀₀ ∈ T₁ := by
        rw [eq_neg_of_add_eq_zero_left hg]
        exact T₁.neg_mem (T₁.smul_mem _ hv₀₁_mem.2)
      exact hv₀₀_not_T₁ (by simpa [inv_smul_smul₀ h0] using T₁.smul_mem (g 0)⁻¹ hm)
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv₀₁
    intro i; fin_cases i <;> assumption
  have hli_S₁ : LinearIndependent K ![v₁₁, v₀₁] := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have hm : g 0 • v₁₁ ∈ T₀ := by
        rw [eq_neg_of_add_eq_zero_left hg]
        exact T₀.neg_mem (T₀.smul_mem _ hv₀₁_mem.1)
      exact hv₁₁_not_T₀ (by simpa [inv_smul_smul₀ h0] using T₀.smul_mem (g 0)⁻¹ hm)
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv₀₁
    intro i; fin_cases i <;> assumption
  let S₀ := Submodule.span K (Set.range ![v₀₀, v₀₁])
  let S₁ := Submodule.span K (Set.range ![v₁₁, v₀₁])
  have hS₀_le : S₀ ≤ T₀ := Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ by
    fin_cases i <;> [exact hv₀₀_T₀; exact hv₀₁_mem.1]
  have hS₁_le : S₁ ≤ T₁ := Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ by
    fin_cases i <;> [exact hv₁₁_T₁; exact hv₀₁_mem.2]
  have hS₀_dim : Module.finrank K S₀ = 2 := by
    rw [finrank_span_eq_card hli_S₀, Fintype.card_fin]
  have hS₁_dim : Module.finrank K S₁ = 2 := by
    rw [finrank_span_eq_card hli_S₁, Fintype.card_fin]
  obtain ⟨_, L₀₁, hL₀₁_ker, hevL₀₁, hL₀₁_notI⟩ :=
    exists_linearForm_notMem_vanishingIdeal_of_finrank_lt hX.2.2.2.1 (W := T₀ ⊔ T₁)
      (by rw [hsup01]; omega)
  obtain ⟨h_S₀, hh_S₀_notI, havoid_S₀⟩ :=
    exists_poly_notMem_avoiding_two_plane hX hv₀₀C hv₀₀ (hgen v₀₀ hv₀₀C hv₀₀ hv₀₀_h) hS₀_le
      hS₀_dim (Submodule.subset_span ⟨0, rfl⟩)
  obtain ⟨h_S₁, hh_S₁_notI, havoid_S₁⟩ :=
    exists_poly_notMem_avoiding_two_plane hX hv₁₁C hv₁₁ (hgen v₁₁ hv₁₁C hv₁₁ hv₁₁_h) hS₁_le
      hS₁_dim (Submodule.subset_span ⟨0, rfl⟩)
  have hprod_notI : h_II * L₀₁ * h_S₀ * h_S₁ ∉ I := fun hm ↦ by
    rcases hX.2.2.1.mem_or_mem hm with h123 | h4
    · rcases hX.2.2.1.mem_or_mem h123 with h12 | h3
      · exact (hX.2.2.1.mem_or_mem h12).elim hh_II hL₀₁_notI
      · exact hh_S₀_notI h3
    · exact hh_S₁_notI h4
  obtain ⟨v₂₂, hv₂₂C, hv₂₂, hprod_ev, -⟩ :=
    not_forall_mem_affineTangentSpace_of_ne_zero hX hv₀₁ hprod_notI
  simp only [map_mul] at hprod_ev
  have hv₂₂_h : eval v₂₂ h_II ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ev))
  have hv₂₂_L₀₁ : eval v₂₂ L₀₁ ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ev))
  have hv₂₂_S₀ : eval v₂₂ h_S₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ev)
  have hv₂₂_S₁ : eval v₂₂ h_S₁ ≠ 0 := right_ne_zero_of_mul hprod_ev
  let p₂ := Projectivization.mk K v₂₂ hv₂₂
  have hp₂X : p₂ ∈ X := (Projectivization.mem_affineCone_iff_mk_mem hv₂₂).mp hv₂₂C
  let T₂ := Projectivization.affineTangentSpace X p₂
  have hT₂_dim : Module.finrank K T₂ = 3 := hX.2.2.2.2.2.1 p₂ hp₂X
  have hv₂₂_T₂ : v₂₂ ∈ T₂ := cone_mem_affineTangentSpace_mk hX.1 hv₂₂C hv₂₂
  have hv₂₂_not_T₀₁ : v₂₂ ∉ T₀ ⊔ T₁ := fun hm ↦ hv₂₂_L₀₁ ((hevL₀₁ v₂₂).trans (hL₀₁_ker hm))
  have hS₀_T₂_bot : S₀ ⊓ T₂ = ⊥ := havoid_S₀ v₂₂ hv₂₂C hv₂₂ hv₂₂_S₀
  have hS₁_T₂_bot : S₁ ⊓ T₂ = ⊥ := havoid_S₁ v₂₂ hv₂₂C hv₂₂ hv₂₂_S₁
  have hinf02_dim : Module.finrank K ↥(T₀ ⊓ T₂) = 1 := by
    have hge1 := one_le_finrank_inf_affineTangentSpace hX hp₀X hp₂X
    change 1 ≤ Module.finrank K ↥(T₀ ⊓ T₂) at hge1
    have hle1 : Module.finrank K ↥(T₀ ⊓ T₂) ≤ 1 := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq S₀ (T₀ ⊓ T₂)
      have hsup_le : Module.finrank K ↥(S₀ ⊔ (T₀ ⊓ T₂)) ≤ 3 :=
        (Submodule.finrank_mono (sup_le hS₀_le inf_le_left)).trans hT₀_dim.le
      have hinf_bot : S₀ ⊓ (T₀ ⊓ T₂) = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_left S₀ inf_le_right).trans hS₀_T₂_bot.le)
      rw [hinf_bot, finrank_bot, add_zero, hS₀_dim] at hs
      omega
    omega
  have hinf12_dim : Module.finrank K ↥(T₁ ⊓ T₂) = 1 := by
    have hge1 := one_le_finrank_inf_affineTangentSpace hX hp₁X hp₂X
    change 1 ≤ Module.finrank K ↥(T₁ ⊓ T₂) at hge1
    have hle1 : Module.finrank K ↥(T₁ ⊓ T₂) ≤ 1 := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq S₁ (T₁ ⊓ T₂)
      have hsup_le : Module.finrank K ↥(S₁ ⊔ (T₁ ⊓ T₂)) ≤ 3 :=
        (Submodule.finrank_mono (sup_le hS₁_le inf_le_left)).trans hT₁_dim.le
      have hinf_bot : S₁ ⊓ (T₁ ⊓ T₂) = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_left S₁ inf_le_right).trans hS₁_T₂_bot.le)
      rw [hinf_bot, finrank_bot, add_zero, hS₁_dim] at hs
      omega
    omega
  obtain ⟨v₀₂, hv₀₂_mem, hv₀₂⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hb ↦ by rw [hb, finrank_bot] at hinf02_dim; omega : T₀ ⊓ T₂ ≠ ⊥)
  obtain ⟨v₁₂, hv₁₂_mem, hv₁₂⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hb ↦ by rw [hb, finrank_bot] at hinf12_dim; omega : T₁ ⊓ T₂ ≠ ⊥)
  let b₀ : Fin 6 → (Fin 6 → K) := ![v₀₀, v₀₁, v₀₂, v₁₁, v₁₂, v₂₂]
  have hb₀_li : LinearIndependent K b₀ := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fin.sum_univ_six] at hc
    change c 0 • v₀₀ + c 1 • v₀₁ + c 2 • v₀₂ + c 3 • v₁₁ + c 4 • v₁₂ + c 5 • v₂₂ = 0 at hc
    have hc5 : c 5 = 0 := by
      by_contra h5
      have hm : c 5 • v₂₂ ∈ T₀ ⊔ T₁ := by
        have heq : c 5 • v₂₂ =
            -(c 0 • v₀₀ + c 1 • v₀₁ + c 2 • v₀₂ + (c 3 • v₁₁ + c 4 • v₁₂)) := by
          apply eq_neg_of_add_eq_zero_right; rw [← hc]; abel
        rw [heq]
        refine (T₀ ⊔ T₁).neg_mem ((T₀ ⊔ T₁).add_mem ?_ ?_)
        · exact Submodule.mem_sup_left
            (T₀.add_mem (T₀.add_mem (T₀.smul_mem _ hv₀₀_T₀) (T₀.smul_mem _ hv₀₁_mem.1))
              (T₀.smul_mem _ hv₀₂_mem.1))
        · exact Submodule.mem_sup_right
            (T₁.add_mem (T₁.smul_mem _ hv₁₁_T₁) (T₁.smul_mem _ hv₁₂_mem.1))
      exact hv₂₂_not_T₀₁ (by simpa [inv_smul_smul₀ h5] using (T₀ ⊔ T₁).smul_mem (c 5)⁻¹ hm)
    rw [hc5, zero_smul, add_zero] at hc
    have hw1_mem : c 3 • v₁₁ + c 4 • v₁₂ ∈ K ∙ v₀₁ := by
      rw [hspan_inf01]; refine ⟨?_, T₁.add_mem (T₁.smul_mem _ hv₁₁_T₁) (T₁.smul_mem _ hv₁₂_mem.1)⟩
      have heq : c 3 • v₁₁ + c 4 • v₁₂ = -(c 0 • v₀₀ + c 1 • v₀₁ + c 2 • v₀₂) := by
        apply eq_neg_of_add_eq_zero_right; rw [← hc]; abel
      rw [heq]
      exact T₀.neg_mem (T₀.add_mem (T₀.add_mem (T₀.smul_mem _ hv₀₀_T₀) (T₀.smul_mem _ hv₀₁_mem.1))
        (T₀.smul_mem _ hv₀₂_mem.1))
    obtain ⟨r, hr_eq⟩ := Submodule.mem_span_singleton.mp hw1_mem
    have hS₁_mem : c 3 • v₁₁ + (-r) • v₀₁ ∈ S₁ ⊓ T₂ := by
      refine ⟨S₁.add_mem (S₁.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (S₁.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)), ?_⟩
      have heq : c 3 • v₁₁ + (-r) • v₀₁ = -(c 4 • v₁₂) := by
        apply eq_neg_of_add_eq_zero_left
        calc c 3 • v₁₁ + (-r) • v₀₁ + c 4 • v₁₂
            = (c 3 • v₁₁ + c 4 • v₁₂) - r • v₀₁ := by rw [neg_smul]; abel
          _ = 0 := sub_eq_zero.mpr hr_eq.symm
      rw [heq]; exact T₂.neg_mem (T₂.smul_mem _ hv₁₂_mem.2)
    rw [hS₁_T₂_bot, Submodule.mem_bot] at hS₁_mem
    have hgS₁ := Fintype.linearIndependent_iff.mp hli_S₁ ![c 3, -r] (by
      rw [Fin.sum_univ_two]; exact hS₁_mem)
    have hc3 : c 3 = 0 := hgS₁ 0
    have hr0 : r = 0 := neg_eq_zero.mp (hgS₁ 1)
    have hc4 : c 4 = 0 := by
      rw [hc3, hr0, zero_smul, zero_smul, zero_add] at hr_eq
      exact (smul_eq_zero.mp hr_eq.symm).resolve_right hv₁₂
    rw [hc3, hc4, zero_smul, zero_smul, add_zero, add_zero] at hc
    have hS₀_mem : c 0 • v₀₀ + c 1 • v₀₁ ∈ S₀ ⊓ T₂ := by
      refine ⟨S₀.add_mem (S₀.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (S₀.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)), ?_⟩
      rw [eq_neg_of_add_eq_zero_left hc]
      exact T₂.neg_mem (T₂.smul_mem _ hv₀₂_mem.2)
    rw [hS₀_T₂_bot, Submodule.mem_bot] at hS₀_mem
    have hgS₀ := Fintype.linearIndependent_iff.mp hli_S₀ ![c 0, c 1] (by
      rw [Fin.sum_univ_two]; exact hS₀_mem)
    have hc0 : c 0 = 0 := hgS₀ 0
    have hc1 : c 1 = 0 := hgS₀ 1
    have hc2 : c 2 = 0 := by
      rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv₀₂
    exact forall_fin6 hc0 hc1 hc2 hc3 hc4 hc5
  let f_b₀ : (Fin 6 → K) →ₗ[K] (Fin 6 → K) := Fintype.linearCombination K b₀
  have hfb₀_inj : Function.Injective f_b₀ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy; rw [Submodule.mem_bot]
    exact funext (Fintype.linearIndependent_iff.mp hb₀_li y
      (by simpa [f_b₀, Fintype.linearCombination_apply] using hy))
  let coord₀ : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K) :=
    LinearEquiv.ofBijective f_b₀ ⟨hfb₀_inj, LinearMap.injective_iff_surjective.mp hfb₀_inj⟩
  have hcoord₀_single : ∀ m : Fin 6, coord₀ (Pi.single m 1) = b₀ m := fun m ↦ by
    change Fintype.linearCombination K b₀ (Pi.single m 1) = b₀ m
    rw [Fintype.linearCombination_apply,
      Finset.sum_eq_single m (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  have hY₀_b₀ : ∀ m : Fin 6, coord₀.symm (b₀ m) = Pi.single m 1 := fun m ↦
    coord₀.symm_apply_eq.mpr (hcoord₀_single m).symm
  let mkProj (i₀ i₁ i₂ : Fin 6) : (Fin 6 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun v ↦ ![coord₀.symm v i₀, coord₀.symm v i₁, coord₀.symm v i₂]
      map_add' := fun x y ↦ by ext a; fin_cases a <;> simp
      map_smul' := fun r x ↦ by ext a; fin_cases a <;> simp }
  let π₀ := mkProj 3 4 5
  let π₁ := mkProj 0 2 5
  let π₂ := mkProj 0 1 3
  have hπ₀_surj : Function.Surjective π₀ := fun w ↦
    ⟨coord₀ ![0, 0, 0, w 0, w 1, w 2], by ext a; fin_cases a <;> simp [π₀, mkProj]⟩
  have hπ₁_surj : Function.Surjective π₁ := fun w ↦
    ⟨coord₀ ![w 0, 0, w 1, 0, 0, w 2], by ext a; fin_cases a <;> simp [π₁, mkProj]⟩
  have hπ₂_surj : Function.Surjective π₂ := fun w ↦
    ⟨coord₀ ![w 0, w 1, 0, w 2, 0, 0], by ext a; fin_cases a <;> simp [π₂, mkProj]⟩
  have hker_eq_of_sub : ∀ (π : (Fin 6 → K) →ₗ[K] (Fin 3 → K)) (T : Submodule K (Fin 6 → K)),
      Function.Surjective π → Module.finrank K T = 3 → T ≤ LinearMap.ker π →
      LinearMap.ker π = T := fun π T hsurj hdim hle ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  have hT₀_span : T₀ = Submodule.span K (Set.range ![b₀ 0, b₀ 1, b₀ 2]) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · refine Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun a ↦ ?_
      fin_cases a <;> [exact hv₀₀_T₀; exact hv₀₁_mem.1; exact hv₀₂_mem.1]
    · have hli3 := linearIndependent_fin3_of_fin6 hb₀_li 0 1 2 (by decide) (by decide) (by decide)
      rw [finrank_span_eq_card hli3, Fintype.card_fin, hT₀_dim]
  have hT₁_span : T₁ = Submodule.span K (Set.range ![b₀ 1, b₀ 3, b₀ 4]) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · refine Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun a ↦ ?_
      fin_cases a <;> [exact hv₀₁_mem.2; exact hv₁₁_T₁; exact hv₁₂_mem.1]
    · have hli3 := linearIndependent_fin3_of_fin6 hb₀_li 1 3 4 (by decide) (by decide) (by decide)
      rw [finrank_span_eq_card hli3, Fintype.card_fin, hT₁_dim]
  have hT₂_span : T₂ = Submodule.span K (Set.range ![b₀ 2, b₀ 4, b₀ 5]) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · refine Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun a ↦ ?_
      fin_cases a <;> [exact hv₀₂_mem.2; exact hv₁₂_mem.2; exact hv₂₂_T₂]
    · have hli3 := linearIndependent_fin3_of_fin6 hb₀_li 2 4 5 (by decide) (by decide) (by decide)
      rw [finrank_span_eq_card hli3, Fintype.card_fin, hT₂_dim]
  have hπ₀_ker : LinearMap.ker π₀ = T₀ := hker_eq_of_sub π₀ T₀ hπ₀_surj hT₀_dim <| by
    rw [hT₀_span]
    refine Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun a ↦ LinearMap.mem_ker.mpr ?_
    fin_cases a <;> (ext k; fin_cases k <;> simp [π₀, mkProj, hY₀_b₀])
  have hπ₁_ker : LinearMap.ker π₁ = T₁ := hker_eq_of_sub π₁ T₁ hπ₁_surj hT₁_dim <| by
    rw [hT₁_span]
    refine Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun a ↦ LinearMap.mem_ker.mpr ?_
    fin_cases a <;> (ext k; fin_cases k <;> simp [π₁, mkProj, hY₀_b₀])
  have hπ₂_ker : LinearMap.ker π₂ = T₂ := hker_eq_of_sub π₂ T₂ hπ₂_surj hT₂_dim <| by
    rw [hT₂_span]
    refine Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun a ↦ LinearMap.mem_ker.mpr ?_
    fin_cases a <;> (ext k; fin_cases k <;> simp [π₂, mkProj, hY₀_b₀])
  obtain ⟨s₁₂, hs₁₂, hQ₀_mem⟩ :=
    conic_off_diag_quadric hX hv₀₀C hv₁₁C hv₂₂C hv₀₀ hv₁₁ hv₂₂ (hgen v₀₀ hv₀₀C hv₀₀ hv₀₀_h)
      hv₁₂_mem.1 hv₁₂_mem.2 hπ₀_surj hπ₀_ker
      (by ext k; fin_cases k <;> simp [π₀, mkProj, show v₁₁ = b₀ 3 from rfl, hY₀_b₀])
      (by ext k; fin_cases k <;> simp [π₀, mkProj, show v₂₂ = b₀ 5 from rfl, hY₀_b₀])
      (by ext k; fin_cases k <;> simp [π₀, mkProj, show v₁₂ = b₀ 4 from rfl, hY₀_b₀])
  obtain ⟨s₀₂, hs₀₂, hQ₁_mem⟩ :=
    conic_off_diag_quadric hX hv₁₁C hv₀₀C hv₂₂C hv₁₁ hv₀₀ hv₂₂ (hgen v₁₁ hv₁₁C hv₁₁ hv₁₁_h)
      hv₀₂_mem.1 hv₀₂_mem.2 hπ₁_surj hπ₁_ker
      (by ext k; fin_cases k <;> simp [π₁, mkProj, show v₀₀ = b₀ 0 from rfl, hY₀_b₀])
      (by ext k; fin_cases k <;> simp [π₁, mkProj, show v₂₂ = b₀ 5 from rfl, hY₀_b₀])
      (by ext k; fin_cases k <;> simp [π₁, mkProj, show v₀₂ = b₀ 2 from rfl, hY₀_b₀])
  obtain ⟨s₀₁, hs₀₁, hQ₂_mem⟩ :=
    conic_off_diag_quadric hX hv₂₂C hv₀₀C hv₁₁C hv₂₂ hv₀₀ hv₁₁ (hgen v₂₂ hv₂₂C hv₂₂ hv₂₂_h)
      hv₀₁_mem.1 hv₀₁_mem.2 hπ₂_surj hπ₂_ker
      (by ext k; fin_cases k <;> simp [π₂, mkProj, show v₀₀ = b₀ 0 from rfl, hY₀_b₀])
      (by ext k; fin_cases k <;> simp [π₂, mkProj, show v₁₁ = b₀ 3 from rfl, hY₀_b₀])
      (by ext k; fin_cases k <;> simp [π₂, mkProj, show v₀₁ = b₀ 1 from rfl, hY₀_b₀])
  let Z_form (m : Fin 6) (scale : K) : MvPolynomial (Fin 6) K :=
    ∑ i : Fin 6, C (scale * coord₀.symm (Pi.single i 1) m) * MvPolynomial.X i
  have hev_Z : ∀ (m : Fin 6) (scale : K) (v : Fin 6 → K),
      eval v (Z_form m scale) = scale * coord₀.symm v m := fun m scale v ↦ by
    simp only [Z_form, map_sum, eval_mul, eval_C, eval_X]
    conv_rhs => rw [show v = ∑ i : Fin 6, v i • Pi.single i (1 : K) by
      ext i; simp [Pi.single_apply]]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let Y00 := Z_form 0 1
  let Y01 := Z_form 1 s₀₁⁻¹
  let Y02 := Z_form 2 s₀₂⁻¹
  let Y11 := Z_form 3 1
  let Y12_0 := Z_form 4 s₁₂⁻¹
  let Y22 := Z_form 5 1
  have hR01 : Y01 ^ 2 - Y00 * Y11 ∈ I := MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hv ↦ by
    have hq := MvPolynomial.mem_vanishingIdeal_iff.mp hQ₂_mem v hv
    rw [aeval_eq_eval, eval_linearPullbackAlgHom] at hq
    simp only [π₂, mkProj, LinearMap.coe_mk, AddHom.coe_mk, eval_sub, eval_mul, eval_pow, eval_C,
      eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ∀ a b c : K, ![a, b, c] 2 = c from fun _ _ _ ↦ rfl] at hq
    rw [aeval_eq_eval, eval_sub, eval_pow, eval_mul, hev_Z, hev_Z, hev_Z, one_mul, one_mul]
    linear_combination hq
  have hR02 : Y02 ^ 2 - Y00 * Y22 ∈ I := MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hv ↦ by
    have hq := MvPolynomial.mem_vanishingIdeal_iff.mp hQ₁_mem v hv
    rw [aeval_eq_eval, eval_linearPullbackAlgHom] at hq
    simp only [π₁, mkProj, LinearMap.coe_mk, AddHom.coe_mk, eval_sub, eval_mul, eval_pow, eval_C,
      eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ∀ a b c : K, ![a, b, c] 2 = c from fun _ _ _ ↦ rfl] at hq
    rw [aeval_eq_eval, eval_sub, eval_pow, eval_mul, hev_Z, hev_Z, hev_Z, one_mul, one_mul]
    linear_combination hq
  have hR12_0 : Y12_0 ^ 2 - Y11 * Y22 ∈ I := MvPolynomial.mem_vanishingIdeal_iff.mpr fun v hv ↦ by
    have hq := MvPolynomial.mem_vanishingIdeal_iff.mp hQ₀_mem v hv
    rw [aeval_eq_eval, eval_linearPullbackAlgHom] at hq
    simp only [π₀, mkProj, LinearMap.coe_mk, AddHom.coe_mk, eval_sub, eval_mul, eval_pow, eval_C,
      eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ∀ a b c : K, ![a, b, c] 2 = c from fun _ _ _ ↦ rfl] at hq
    rw [aeval_eq_eval, eval_sub, eval_pow, eval_mul, hev_Z, hev_Z, hev_Z, one_mul, one_mul]
    linear_combination hq
  have hprod_sign : (Y00 * Y12_0 - Y01 * Y02) * (Y00 * Y12_0 + Y01 * Y02) ∈ I := by
    have hid : (Y00 * Y12_0 - Y01 * Y02) * (Y00 * Y12_0 + Y01 * Y02) =
        Y00 ^ 2 * (Y12_0 ^ 2 - Y11 * Y22) - Y00 * Y22 * (Y01 ^ 2 - Y00 * Y11) -
        Y01 ^ 2 * (Y02 ^ 2 - Y00 * Y22) := by ring
    rw [hid]
    exact I.sub_mem (I.sub_mem (I.mul_mem_left _ hR12_0) (I.mul_mem_left _ hR01))
      (I.mul_mem_left _ hR02)
  have hex_ε : ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ Y00 * (C ε * Y12_0) - Y01 * Y02 ∈ I := by
    rcases hX.2.2.1.mem_or_mem hprod_sign with hminus | hplus
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hm : Y00 * Y12_0 - Y01 * Y02 ∈ I := hminus
      rwa [map_one, one_mul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hneg : -(Y00 * Y12_0 + Y01 * Y02) ∈ I := I.neg_mem hplus
      have hid : -(Y00 * Y12_0 + Y01 * Y02) = Y00 * (C (-1) * Y12_0) - Y01 * Y02 := by
        rw [map_neg, map_one]; ring
      rwa [hid] at hneg
  obtain ⟨ε, hε_pm, hR_cross0⟩ := hex_ε
  have hε_ne : ε ≠ 0 := by rcases hε_pm with rfl | rfl <;> norm_num
  have hε_sq : ε ^ 2 = 1 := by rcases hε_pm with rfl | rfl <;> ring
  let Y12 := C ε * Y12_0
  have hR_cross0' : Y00 * Y12 - Y01 * Y02 ∈ I := hR_cross0
  have hR12 : Y12 ^ 2 - Y11 * Y22 ∈ I := by
    have hid : Y12 ^ 2 - Y11 * Y22 = Y12_0 ^ 2 - Y11 * Y22 := by
      dsimp only [Y12]; rw [mul_pow, ← map_pow, hε_sq, map_one, one_mul]
    rwa [hid]
  have hY_notI : ∀ (m : Fin 6) {sc : K}, sc ≠ 0 → Z_form m sc ∉ I := fun m {sc} hsc hm ↦ by
    let ℓ : (Fin 6 → K) →ₗ[K] K :=
      { toFun := fun v ↦ sc * coord₀.symm v m
        map_add' := fun x y ↦ by simp [mul_add]
        map_smul' := fun r x ↦ by simp [mul_left_comm] }
    have hle : Submodule.span K cone ≤ LinearMap.ker ℓ :=
      Submodule.span_le.mpr fun v hv ↦ LinearMap.mem_ker.mpr <| by
        change sc * coord₀.symm v m = 0
        rw [← hev_Z]
        simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hm v hv
    rw [span_affineCone_eq_top_of_isNondegenerate hX.2.2.2.1] at hle
    have htop := LinearMap.mem_ker.mp (hle (Submodule.mem_top : b₀ m ∈ ⊤))
    change sc * coord₀.symm (b₀ m) m = 0 at htop
    rw [hY₀_b₀ m, Pi.single_eq_same, mul_one] at htop
    exact hsc htop
  have hY01_notI : Y01 ∉ I := hY_notI 1 (inv_ne_zero hs₀₁)
  have hY02_notI : Y02 ∉ I := hY_notI 2 (inv_ne_zero hs₀₂)
  have hR_cross1 : Y01 * Y12 - Y11 * Y02 ∈ I := by
    have hmul : Y01 * (Y01 * Y12 - Y11 * Y02) ∈ I := by
      have hid : Y01 * (Y01 * Y12 - Y11 * Y02) =
          Y11 * (Y00 * Y12 - Y01 * Y02) + Y12 * (Y01 ^ 2 - Y00 * Y11) := by ring
      rw [hid]; exact I.add_mem (I.mul_mem_left _ hR_cross0) (I.mul_mem_left _ hR01)
    exact (hX.2.2.1.mem_or_mem hmul).resolve_left hY01_notI
  have hR_cross2 : Y02 * Y12 - Y22 * Y01 ∈ I := by
    have hmul : Y02 * (Y02 * Y12 - Y22 * Y01) ∈ I := by
      have hid : Y02 * (Y02 * Y12 - Y22 * Y01) =
          Y22 * (Y00 * Y12 - Y01 * Y02) + Y12 * (Y02 ^ 2 - Y00 * Y22) := by ring
      rw [hid]; exact I.add_mem (I.mul_mem_left _ hR_cross0) (I.mul_mem_left _ hR02)
    exact (hX.2.2.1.mem_or_mem hmul).resolve_left hY02_notI
  let scale_vec : Fin 6 → K := ![1, s₀₁, s₀₂, 1, ε⁻¹ * s₁₂, 1]
  have hscale_ne : ∀ m : Fin 6, scale_vec m ≠ 0 :=
    forall_fin6 one_ne_zero hs₀₁ hs₀₂ one_ne_zero (mul_ne_zero (inv_ne_zero hε_ne) hs₁₂)
      one_ne_zero
  let diag_equiv : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K) :=
    { toFun := fun y m ↦ scale_vec m * y m
      invFun := fun y m ↦ (scale_vec m)⁻¹ * y m
      map_add' := fun x y ↦ by ext m; simp [mul_add]
      map_smul' := fun r x ↦ by ext m; simp [mul_left_comm]
      left_inv := fun x ↦ by ext m; simp [inv_mul_cancel_left₀ (hscale_ne m)]
      right_inv := fun x ↦ by ext m; simp [mul_inv_cancel_left₀ (hscale_ne m)] }
  let coord_ver : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K) := diag_equiv.trans coord₀
  let σ : Fin (TauCeti.veroneseDim 3 2) ≃ Fin 6 :=
    (TauCeti.veroneseExponentEquiv 3 2).trans veroneseCoord6
  let e : (Fin (TauCeti.veroneseDim 3 2) → K) ≃ₗ[K] (Fin 6 → K) :=
    (LinearEquiv.funCongrLeft K K σ.symm).trans coord_ver
  have hver_mon : ∀ (u : Fin 3 → K) (m : Fin 6),
      TauCeti.veroneseMonomials 2 u (σ.symm m) =
        ![u 0 ^ 2, u 0 * u 1, u 0 * u 2, u 1 ^ 2, u 1 * u 2, u 2 ^ 2] m := fun u m ↦ by
    rw [TauCeti.veroneseMonomials_apply]
    dsimp only [σ, Equiv.symm_trans_apply]
    rw [TauCeti.veroneseExponent_veroneseExponentEquiv_symm, Fin.prod_univ_three]
    revert m
    refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [veroneseCoord6, Equiv.coe_fn_symm_mk]; simp)
  have he_ver : ∀ u : Fin 3 → K,
      e (TauCeti.veroneseMonomials 2 u) =
        coord_ver ![u 0 ^ 2, u 0 * u 1, u 0 * u 2, u 1 ^ 2, u 1 * u 2, u 2 ^ 2] := fun u ↦ by
    change coord_ver (fun m ↦ TauCeti.veroneseMonomials 2 u (σ.symm m)) = _
    congr 1; ext m; exact hver_mon u m
  have hy_rels : ∀ v ∈ cone,
      let y := coord_ver.symm v
      y 1 ^ 2 = y 0 * y 3 ∧ y 2 ^ 2 = y 0 * y 5 ∧ y 4 ^ 2 = y 3 * y 5 ∧
      y 0 * y 4 = y 1 * y 2 ∧ y 1 * y 4 = y 3 * y 2 ∧ y 2 * y 4 = y 5 * y 1 := fun v hv ↦ by
    intro y
    have hy0 : eval v Y00 = y 0 := by
      rw [hev_Z]; simp [y, coord_ver, diag_equiv, scale_vec]
    have hy1 : eval v Y01 = y 1 := by
      rw [hev_Z]; simp [y, coord_ver, diag_equiv, scale_vec]
    have hy2 : eval v Y02 = y 2 := by
      rw [hev_Z]; simp [y, coord_ver, diag_equiv, scale_vec]
    have hy3 : eval v Y11 = y 3 := by
      rw [hev_Z]; simp [y, coord_ver, diag_equiv, scale_vec]
    have hy4 : eval v Y12 = y 4 := by
      change eval v (C ε * Y12_0) = y 4
      rw [eval_mul, eval_C, hev_Z]
      change ε * (s₁₂⁻¹ * coord₀.symm v 4) = (ε⁻¹ * s₁₂)⁻¹ * coord₀.symm v 4
      rw [_root_.mul_inv_rev, inv_inv]; ring
    have hy5 : eval v Y22 = y 5 := by
      rw [hev_Z]; simp [y, coord_ver, diag_equiv, scale_vec]
    have evI : ∀ {P : MvPolynomial (Fin 6) K}, P ∈ I → eval v P = 0 := fun hP ↦ by
      simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hP v hv
    have e1 := evI hR01; have e2 := evI hR02; have e3 := evI hR12
    have e4 := evI hR_cross0'; have e5 := evI hR_cross1; have e6 := evI hR_cross2
    simp only [eval_sub, eval_pow, eval_mul, hy0, hy1, hy2, hy3, hy4, hy5] at e1 e2 e3 e4 e5 e6
    exact ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3,
      sub_eq_zero.mp e4, sub_eq_zero.mp e5, sub_eq_zero.mp e6⟩
  have hX_sub_V' : X ⊆ Projectivization.map e.toLinearMap e.injective ''
      Set.range (Projectivization.veronese (N := 3) K 2) := fun p hp ↦ by
    induction p using Projectivization.ind with | h v hv =>
    have hvC : v ∈ cone := (Projectivization.mem_affineCone_iff_mk_mem hv).mpr hp
    let y := coord_ver.symm v
    have hy_ne : y ≠ 0 := coord_ver.symm.map_ne_zero_iff.mpr hv
    obtain ⟨h11, h22, h44, h04, h14, h24⟩ := hy_rels v hvC
    obtain ⟨u, hu_ne, hy_eq⟩ :=
      exists_veronese_preimage_of_quad_rels hy_ne h11 h22 h44 h04 h14 h24
    have he_u : e (TauCeti.veroneseMonomials 2 u) = v := by
      rw [he_ver u, hy_eq]; exact coord_ver.apply_symm_apply v
    refine ⟨Projectivization.veronese (N := 3) K 2 (Projectivization.mk K u hu_ne), ⟨_, rfl⟩, ?_⟩
    rw [Projectivization.veronese_mk, Projectivization.map_mk]
    congr 1
  exact ⟨e, eq_veronese_image_of_subset hX coord_ver e he_ver hX_sub_V'⟩

end VeroneseIdentification

end PaperLib.AlgebraicGeometry.ProjectiveSpace
