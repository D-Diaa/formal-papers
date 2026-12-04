module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.GeneralPoints
public import PaperLib.RingTheory.Ideal.WaldschmidtConstant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Waldschmidt Constant Decomposition and Asymptotic Lower Bounds in `ℙ^N_K`

This module establishes four fundamental results on the very general Waldschmidt constant
`Projectivization.veryGeneralWaldschmidt K N s` of `s` points in projective space `ℙ^N_K`:

1. `Projectivization.veryGeneralWaldschmidt_zero`: for `s = 0` points over any field `K`,
   `veryGeneralWaldschmidt K N 0 = 0`.
2. `Projectivization.veryGeneralWaldschmidt_dim_one`: on the projective line `ℙ^1_K` over an
   uncountable field `K`, `veryGeneralWaldschmidt K 1 s = s`.
3. `Projectivization.veryGeneralWaldschmidt_decomposition`: the hyperplane specialization /
   decomposition inequality in `ℙ^N_K` (`2 ≤ N`) over an uncountable field `K`, splitting
   `∑ j : Fin (k + 1), r j` points across `k + 1` hyperplanes through a point in `ℙ^N_K` and
   projecting onto `ℙ^{N - 1}_K` to obtain
   `(1 - ∑ j : Fin k, (a j.castSucc)⁻¹) * a (Fin.last k) + k ≤`
   `veryGeneralWaldschmidt K N (∑ j, r j)`
   whenever `a j ≤ veryGeneralWaldschmidt K (N - 1) (r j)` with `k ≤ a j.castSucc ≤ k + 1` and
   `a (Fin.last k) ≤ k + 1`.
4. `Projectivization.veryGeneralWaldschmidt_pow_ge`: the inductive power lower bound
   `k ≤ veryGeneralWaldschmidt K N s` whenever `1 ≤ N` and `k ^ N ≤ s` over an uncountable field
   `K`.

## Main declarations

* `Projectivization.veryGeneralWaldschmidt_zero`
* `Projectivization.veryGeneralWaldschmidt_dim_one`
* `Projectivization.veryGeneralWaldschmidt_decomposition`
* `Projectivization.veryGeneralWaldschmidt_pow_ge`
-/

public section

namespace Projectivization

universe u

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

section VeryGeneralZero

/-- For zero points in `ℙ^N_K` over any field `K`, the very general Waldschmidt constant equals
`0`. -/
theorem veryGeneralWaldschmidt_zero (K : Type u) [Field K] (N : ℕ) :
    veryGeneralWaldschmidt K N 0 = 0 := by
  refine le_antisymm ?_ (veryGeneralWaldschmidt_nonneg K N 0)
  rw [veryGeneralWaldschmidt_def]
  refine Real.sSup_le (fun c hc ↦ ?_) le_rfl
  change HoldsForVeryGeneralPoints K N 0 _ at hc
  rw [holdsForVeryGeneralPoints_iff] at hc
  obtain ⟨F, hF0, hFc⟩ := hc
  let e := MvPolynomial.isEmptyRingEquiv K (Fin 0 × Fin (N + 1))
  have hFc' :
      c ≤ (pointSetIdeal (Fin.elim0 : Fin 0 → Fin (N + 1) → K)).waldschmidtConstant
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) := by
    refine hFc Fin.elim0 fun k hev ↦ ?_
    have hFk : F k = MvPolynomial.C (e (F k)) := by
      rw [← MvPolynomial.isEmptyRingEquiv_symm_apply, RingEquiv.symm_apply_apply]
    rw [hFk, MvPolynomial.eval_C] at hev
    exact hF0 k (e.injective (hev.trans (map_zero e).symm))
  have hempty : pointSetOfTuple (Fin.elim0 : Fin 0 → Fin (N + 1) → K) = ∅ := by
    ext P
    simp only [mem_pointSetOfTuple_iff, Finset.notMem_empty, iff_false, not_exists]
    exact fun i ↦ Fin.elim0 i
  have hid : pointSetIdeal (Fin.elim0 : Fin 0 → Fin (N + 1) → K) = ⊤ := by
    rw [pointSetIdeal_def, hempty, Finset.coe_empty, MvPolynomial.projPointsIdeal_empty,
      HomogeneousIdeal.toIdeal_top]
  have hle := Ideal.waldschmidtConstant_le_div
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
    (pointSetIdeal (Fin.elim0 : Fin 0 → Fin (N + 1) → K)) one_ne_zero
  rw [hid, Ideal.minimalSymbolicPow_top, Ideal.initialDegree_top, ENat.toNat_zero,
    Nat.cast_zero, zero_div] at hle
  rw [hid] at hFc'
  exact hFc'.trans hle

end VeryGeneralZero

section DimOne

variable {K : Type u} [Field K]

private lemma linear_pow_dvd_of_le_orderAt_fin2 {Q : MvPolynomial (Fin 2) K} {degQ m : ℕ}
    (hQ_hom : Q.IsHomogeneous degQ) (c : K) (hord : (m : ℕ∞) ≤ Q.orderAt ![c, 1]) :
    (MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1) ^ m ∣ Q := by
  classical
  let v : Fin 2 → K := ![c, 0]
  let Q' : MvPolynomial (Fin 2) K := affineCoordShift (1 : Fin 2) v Q
  have hQ'_hom : Q'.IsHomogeneous degQ := isHomogeneous_affineCoordShift (1 : Fin 2) v hQ_hom
  have hQ'_ord : (m : ℕ∞) ≤ Q'.orderAt ![0, 1] := by
    let g : Fin 2 → MvPolynomial (Fin 2) K := fun i ↦
      if i = 1 then MvPolynomial.X 1 else MvPolynomial.X i + MvPolynomial.C (v i) * MvPolynomial.X 1
    have hle := MvPolynomial.orderAt_le_orderAt_aeval g ![0, 1] Q
    have hev : (fun i : Fin 2 ↦ MvPolynomial.eval ![0, 1] (g i)) = ![c, 1] := by
      ext i
      fin_cases i <;> simp [g, v]
    have haev : MvPolynomial.aeval g Q = Q' := by
      rw [← affineCoordShift_def]
    rw [hev, haev] at hle
    exact hord.trans hle
  have hcoeff_zero : ∀ α : Fin 2 →₀ ℕ, α 0 < m → Q'.coeff α = 0 := fun α hlt ↦ by
    by_cases hα : α ∈ Q'.support
    · have hα_deg : α.degree = degQ := by
        rw [Finsupp.degree_eq_weight_one]
        exact hQ'_hom (MvPolynomial.mem_support_iff.mp hα)
      let β : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (α 0)
      have hβ_lt : (β.degree : ℕ∞) < (m : ℕ∞) := by
        simpa [β] using hlt
      have htay0 : (MvPolynomial.taylor ![0, 1] Q').coeff β = 0 :=
        MvPolynomial.le_orderAt_iff.mp hQ'_ord β hβ_lt
      have hpt : (![0, 1] : Fin 2 → K) = Pi.single (1 : Fin 2) 1 := by
        ext i
        fin_cases i <;> simp
      have htay_mon : ∀ γ : Fin 2 →₀ ℕ,
          MvPolynomial.taylor (Pi.single (1 : Fin 2) (1 : K))
              (MvPolynomial.monomial γ (Q'.coeff γ)) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (γ 0)) (Q'.coeff γ) *
              (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) K) ^ γ 1 := fun γ ↦ by
        have hγ_er : γ.erase 1 = Finsupp.single (0 : Fin 2) (γ 0) := by
          ext i
          fin_cases i <;> simp
        have hγ_eq : γ = Finsupp.single (0 : Fin 2) (γ 0) + Finsupp.single (1 : Fin 2) (γ 1) := by
          rw [← hγ_er, add_comm, Finsupp.single_add_erase]
        conv_lhs =>
          arg 2
          arg 1
          rw [hγ_eq]
        rw [MvPolynomial.monomial_add_single, map_mul, map_pow, MvPolynomial.taylor_X,
          Pi.single_eq_same, map_one]
        have hfix : MvPolynomial.taylor (Pi.single (1 : Fin 2) (1 : K))
            (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (γ 0)) (Q'.coeff γ)) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (γ 0)) (Q'.coeff γ) := by
          rw [MvPolynomial.taylor_apply, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
            MvPolynomial.monomial_eq]
          congr 1
          rw [Finsupp.prod]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj0 : j = 0 := by
            have hmem := Finsupp.support_single_subset hj
            rwa [Finset.mem_singleton] at hmem
          subst hj0
          simp
        rw [hfix]
      have hcoeff_eq : (MvPolynomial.taylor ![0, 1] Q').coeff β = Q'.coeff α := by
        rw [hpt]
        conv_lhs => rw [Q'.as_sum]
        rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single α]
        · rw [htay_mon α, mul_comm, ← zero_add β, MvPolynomial.coeff_mul_monomial]
          have hconst : ((MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) K) ^ α 1).coeff 0 = 1 := by
            rw [← MvPolynomial.constantCoeff_eq, map_pow, map_add, MvPolynomial.constantCoeff_X,
              map_one, zero_add, one_pow]
          rw [hconst, one_mul]
        · intro γ hγ hne
          rw [htay_mon γ]
          by_contra hnz
          obtain ⟨u, hu, w, hw, huw⟩ := Finset.mem_add.mp
            (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hnz))
          have hu_eq : u = Finsupp.single (0 : Fin 2) (γ 0) := by
            rw [MvPolynomial.support_monomial, ite_eq_right (MvPolynomial.mem_support_iff.mp hγ),
              Finset.mem_singleton] at hu
            exact hu
          subst hu_eq
          have hw0 : w 0 = 0 := by
            by_contra hw_ne
            have hdegOf : 0 < ((MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) K) ^ γ 1).degreeOf 0 :=
              lt_of_lt_of_le (Nat.pos_of_ne_zero hw_ne) (MvPolynomial.monomial_le_degreeOf 0 hw)
            have hle_deg := MvPolynomial.degreeOf_pow_le (0 : Fin 2)
              (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) K) (γ 1)
            have h0 : (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) K).degreeOf 0 = 0 := by
              have h1 : (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) K).degreeOf 0 ≤ 0 :=
                (MvPolynomial.degreeOf_add_le (0 : Fin 2)
                  (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) 1).trans
                  (by simp [MvPolynomial.degreeOf_X])
              exact Nat.eq_zero_of_le_zero h1
            rw [h0, mul_zero] at hle_deg
            omega
          have hγ0_eq : γ 0 = α 0 := by
            have hval := congrArg (fun z : Fin 2 →₀ ℕ ↦ z 0) huw
            simpa [β, hw0] using hval
          have hγ_deg : γ.degree = degQ := by
            rw [Finsupp.degree_eq_weight_one]
            exact hQ'_hom (MvPolynomial.mem_support_iff.mp hγ)
          have hsum_γ : γ 0 + γ 1 = degQ := by
            simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hγ_deg
          have hsum_α : α 0 + α 1 = degQ := by
            simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hα_deg
          have hγ1_eq : γ 1 = α 1 := by omega
          exact hne (Finsupp.ext fun i ↦ by fin_cases i <;> assumption)
        · intro hnot
          exact False.elim (hnot hα)
      rw [hcoeff_eq] at htay0
      exact htay0
    · exact MvPolynomial.notMem_support_iff.mp hα
  have hX_dvd : MvPolynomial.X 0 ^ m ∣ Q' := by
    refine ⟨∑ α ∈ Q'.support, MvPolynomial.monomial (α - Finsupp.single (0 : Fin 2) m) (Q'.coeff α),
      ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [Q'.as_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hm_le : m ≤ α 0 := by
      by_contra! hlt
      exact MvPolynomial.mem_support_iff.mp hα (hcoeff_zero α hlt)
    have hadd_sub : Finsupp.single (0 : Fin 2) m + (α - Finsupp.single (0 : Fin 2) m) = α := by
      ext i
      rcases i with ⟨_ | k, hi⟩
      · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
        rw [hi0]
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · rcases k with _ | k'
        · have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
          rw [hi1]
          simp
        · exfalso
          exact Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, hadd_sub]
  obtain ⟨R, hR⟩ := hX_dvd
  refine ⟨affineCoordShiftInv (1 : Fin 2) v R, ?_⟩
  have hQ_eq := congrArg (affineCoordShiftInv (1 : Fin 2) v) hR
  rw [affineCoordShiftInv_comp_fwd, map_mul, map_pow] at hQ_eq
  have hL_eq : affineCoordShiftInv (1 : Fin 2) v (MvPolynomial.X 0) =
      MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1 := by
    rw [affineCoordShiftInv_X]
    simp [v]
  rwa [hL_eq] at hQ_eq

/-- On the projective line `ℙ^1_K` over an uncountable field `K`, the very general Waldschmidt
constant of `s` points equals `s`. -/
theorem veryGeneralWaldschmidt_dim_one [Uncountable K] (s : ℕ) :
    veryGeneralWaldschmidt K 1 s = (s : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [veryGeneralWaldschmidt_def]
    refine Real.sSup_le (fun c hc ↦ ?_) (Nat.cast_nonneg s)
    obtain ⟨a, ha⟩ := hc.exists
    have h1 := Ideal.waldschmidtConstant_le_div
      (MvPolynomial.homogeneousSubmodule (Fin 2) K) (pointSetIdeal a) one_ne_zero
    simp only [Nat.cast_one, div_one] at h1
    have hinit : ((pointSetIdeal a).minimalSymbolicPow 1).initialDegree
        (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≤ s := by
      refine initialDegree_minimalSymbolicPow_le_of_lt_choose a ?_
      simp
    exact ha.trans (h1.trans (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hinit)))
  · let emb : ℕ ↪ K := Infinite.natEmbedding K
    let c : Fin s → K := fun i ↦ emb i.1
    have hc_inj : Function.Injective c := fun i j hij ↦
      Fin.ext (emb.injective hij)
    let a : Fin s → Fin 2 → K := fun i ↦ ![c i, 1]
    have ha_nz' : ∀ i : Fin s, a i ≠ 0 := fun i h0 ↦ by
      have h1 := congrFun h0 (1 : Fin 2)
      simp [a] at h1
    have ha_nz : IsNonzeroCoordTuple a := isNonzeroCoordTuple_iff.mpr ha_nz'
    refine le_veryGeneralWaldschmidt_of_exists 1 s ⟨a, ha_nz, ?_⟩
    rw [Ideal.le_waldschmidtConstant_iff]
    intro m hm
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
    have hhom_id := isHomogeneous_minimalSymbolicPow_pointSetIdeal a m
    have hne_id := minimalSymbolicPow_pointSetIdeal_ne_bot (le_refl 1) a m
    obtain ⟨F, hF_mem, hF0, hF_hom⟩ :=
      Ideal.exists_mem_isHomogeneous_initialDegree hhom_id hne_id
    let d : ℕ := (((pointSetIdeal a).minimalSymbolicPow m).initialDegree
      (MvPolynomial.homogeneousSubmodule (Fin 2) K)).toNat
    change (s : ℝ) * (m : ℝ) ≤ (d : ℝ)
    norm_cast
    let L : Fin s → MvPolynomial (Fin 2) K := fun i ↦
      MvPolynomial.X 0 - MvPolynomial.C (c i) * MvPolynomial.X 1
    have hL_hom : ∀ i, (L i).IsHomogeneous 1 := fun i ↦
      (MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_C_mul_X (c i) 1)
    have hL0 : ∀ i, L i ≠ 0 := fun i h0 ↦ by
      have hc0 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 0 1)) h0
      simp [L, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero] at hc0
    have hF_ord : ∀ j : Fin s, (m : ℕ∞) ≤ F.orderAt (a j) := fun j ↦ by
      have hP : pointOfTuple (a j) (ha_nz' j) ∈ pointSetOfTuple a :=
        mem_pointSetOfTuple_iff.mpr ⟨j, ha_nz' j, rfl⟩
      have hzn := (MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
        (pointSetOfTuple a) hF_hom m).mp
        (by simpa [pointSetIdeal_def] using hF_mem)
        (pointOfTuple (a j) (ha_nz' j)) hP
      rwa [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq (ha_nz' j) rfl hF_hom] at hzn
    have hdvd_finset : ∀ A : Finset (Fin s), (∏ i ∈ A, L i ^ m) ∣ F := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert j S hjS ih =>
        obtain ⟨Q, hFQ⟩ := ih
        have hQ0 : Q ≠ 0 := fun h0 ↦ hF0 (by rw [hFQ, h0, mul_zero])
        have hQ_hom : Q.IsHomogeneous Q.totalDegree :=
          (hFQ ▸ hF_hom).of_mul_right (left_ne_zero_of_mul (hFQ ▸ hF0))
        have hprod_ord : (∏ i ∈ S, L i ^ m).orderAt (a j) = 0 := by
          rw [MvPolynomial.orderAt_prod]
          refine Finset.sum_eq_zero fun i hiS ↦ ?_
          rw [MvPolynomial.orderAt_pow]
          have hij : i ≠ j := fun heq ↦ hjS (heq ▸ hiS)
          have hev_ne : MvPolynomial.eval (a j) (L i) ≠ 0 := by
            simp only [L, a, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
              Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
            exact sub_ne_zero.mpr (fun heq ↦ hij (hc_inj heq.symm))
          rw [MvPolynomial.orderAt_eq_zero_iff.mpr hev_ne, smul_zero]
        have hQ_ord : (m : ℕ∞) ≤ Q.orderAt (a j) := by
          have hmul_ord := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.orderAt (a j)) hFQ
          rw [MvPolynomial.orderAt_mul, hprod_ord, zero_add] at hmul_ord
          exact hmul_ord ▸ hF_ord j
        obtain ⟨R, hQR⟩ := linear_pow_dvd_of_le_orderAt_fin2 hQ_hom (c j) hQ_ord
        refine ⟨R, ?_⟩
        rw [Finset.prod_insert hjS, hFQ, hQR]
        ring
    obtain ⟨H, hFH⟩ := hdvd_finset Finset.univ
    have hprod_hom : (∏ i : Fin s, L i ^ m).IsHomogeneous (s * m) := by
      have h1 : (∏ i : Fin s, L i ^ m).IsHomogeneous (∑ _i : Fin s, m) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ ↦ by
          simpa only [one_mul] using (hL_hom i).pow m
      simpa using h1
    have hprod0 : (∏ i : Fin s, L i ^ m) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero m (hL0 i)
    have hH0 : H ≠ 0 := fun h0 ↦ hF0 (by rw [hFH, h0, mul_zero])
    have hdeg := congrArg MvPolynomial.totalDegree hFH
    rw [hF_hom.totalDegree hF0, MvPolynomial.totalDegree_mul_of_isDomain hprod0 hH0,
      hprod_hom.totalDegree hprod0] at hdeg
    change d = s * m + H.totalDegree at hdeg
    omega

end DimOne

section Decomposition

variable {K : Type u} [Field K]

private lemma holdsForVeryGeneralPoints_coordZero_ne_zero (M r : ℕ) :
    HoldsForVeryGeneralPoints K M r (fun y ↦ ∀ t : Fin r, y t 0 ≠ 0) := by
  refine HoldsForGeneralPoints.toVeryGeneral ?_
  rw [holdsForGeneralPoints_iff]
  let F : MvPolynomial (Fin r × Fin (M + 1)) K := ∏ t : Fin r, MvPolynomial.X (t, 0)
  refine ⟨F, Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _, fun y hy t ↦ ?_⟩
  simp only [F, map_prod, MvPolynomial.eval_X, Function.uncurry_apply_pair] at hy
  exact Finset.prod_ne_zero_iff.mp hy t (Finset.mem_univ t)

private lemma linear_dvd_iff_proj_eq_zero {M : ℕ} (b : K)
    (P : MvPolynomial (Fin (M + 2)) K) :
    (MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1) ∣ P ↔
      MvPolynomial.aeval
        (Fin.cases (MvPolynomial.C b * MvPolynomial.X 0) MvPolynomial.X) P = 0 := by
  classical
  let ρ : MvPolynomial (Fin (M + 2)) K →ₐ[K] MvPolynomial (Fin (M + 1)) K :=
    MvPolynomial.aeval (Fin.cases 0 MvPolynomial.X)
  let π : MvPolynomial (Fin (M + 2)) K →ₐ[K] MvPolynomial (Fin (M + 1)) K :=
    MvPolynomial.aeval (Fin.cases (MvPolynomial.C b * MvPolynomial.X 0) MvPolynomial.X)
  let L : MvPolynomial (Fin (M + 2)) K :=
    MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1
  have h1_eq : (1 : Fin (M + 2)) = Fin.succ (0 : Fin (M + 1)) := rfl
  have h01 : (0 : Fin (M + 2)) ≠ 1 := by simp
  refine ⟨?_, ?_⟩
  · rintro ⟨R, rfl⟩
    have hπL : π L = 0 := by
      dsimp only [π, L]
      simp only [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Fin.cases_zero, h1_eq, Fin.cases_succ, sub_self]
    change π (L * R) = 0
    rw [map_mul, hπL, zero_mul]
  · intro hπP
    let v : Fin (M + 2) → K := Pi.single 0 b
    let Q : MvPolynomial (Fin (M + 2)) K := affineCoordShift (1 : Fin (M + 2)) v P
    have hcomp : ρ.comp (affineCoordShift (1 : Fin (M + 2)) v) = π := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      cases i using Fin.cases with
      | zero =>
        simp only [AlgHom.comp_apply, affineCoordShift_X, h01, ↓reduceIte, map_add, map_mul]
        dsimp only [ρ, π]
        simp only [MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          Fin.cases_zero, h1_eq, Fin.cases_succ, v, Pi.single_eq_same, zero_add]
      | succ s =>
        by_cases hs : s = 0
        · subst hs
          have h1 : Fin.succ (0 : Fin (M + 1)) = (1 : Fin (M + 2)) := rfl
          simp only [AlgHom.comp_apply, affineCoordShift_X, h1, ↓reduceIte]
          dsimp only [ρ, π]
          simp only [MvPolynomial.aeval_X]
          rw [← h1, Fin.cases_succ, Fin.cases_succ]
        · have hs1 : Fin.succ s ≠ (1 : Fin (M + 2)) := fun h ↦ hs (Fin.succ_inj.mp h)
          have hs0 : Fin.succ s ≠ (0 : Fin (M + 2)) := Fin.succ_ne_zero s
          have hv0 : v (Fin.succ s) = 0 := Pi.single_eq_of_ne hs0 b
          simp only [AlgHom.comp_apply, affineCoordShift_X, hs1, ↓reduceIte, hv0,
            map_zero, zero_mul, add_zero]
          dsimp only [ρ, π]
          simp only [MvPolynomial.aeval_X, Fin.cases_succ]
    have hρQ : ρ Q = 0 := by
      have h1 : ρ Q = π P := AlgHom.congr_fun hcomp P
      rw [h1]
      exact hπP
    have hX0_dvd : MvPolynomial.X 0 ∣ Q := by
      let e := MvPolynomial.finSuccEquiv K (M + 1)
      have heval : ∀ f : MvPolynomial (Fin (M + 2)) K,
          Polynomial.eval (0 : MvPolynomial (Fin (M + 1)) K) (e f) = ρ f := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C r =>
          have hC : e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
            simp [e, MvPolynomial.finSuccEquiv_apply]
          simp [hC, ρ]
        | add f g hf hg =>
          simp only [map_add, Polynomial.eval_add, hf, hg]
        | mul_X f i hf =>
          simp only [map_mul, Polynomial.eval_mul]
          cases i using Fin.cases with
          | zero =>
            rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval_X, mul_zero]
            dsimp only [ρ]
            rw [MvPolynomial.aeval_X, Fin.cases_zero, mul_zero]
          | succ s =>
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C, hf]
            dsimp only [ρ]
            rw [MvPolynomial.aeval_X, Fin.cases_succ]
      have hevQ := heval Q
      rw [hρQ, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.X_dvd_iff] at hevQ
      obtain ⟨T, hT⟩ := hevQ
      refine ⟨e.symm T, ?_⟩
      have hQ_eq := congrArg e.symm hT
      rw [AlgEquiv.symm_apply_apply, map_mul] at hQ_eq
      have hX_symm : e.symm Polynomial.X = MvPolynomial.X (0 : Fin (M + 2)) := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]
      rwa [hX_symm] at hQ_eq
    obtain ⟨R, hR⟩ := hX0_dvd
    refine ⟨affineCoordShiftInv (1 : Fin (M + 2)) v R, ?_⟩
    have hP_eq := congrArg (affineCoordShiftInv (1 : Fin (M + 2)) v) hR
    rw [show affineCoordShiftInv (1 : Fin (M + 2)) v Q = P from
      affineCoordShiftInv_comp_fwd (1 : Fin (M + 2)) v P, map_mul] at hP_eq
    have hL_eq : affineCoordShiftInv (1 : Fin (M + 2)) v (MvPolynomial.X 0) = L := by
      rw [affineCoordShiftInv_X]
      simp [v, h01, L]
    rwa [hL_eq] at hP_eq

private lemma linear_dvd_mul_iff {M : ℕ} (b : K)
    (P Q : MvPolynomial (Fin (M + 2)) K) :
    (MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1) ∣ (P * Q) ↔
      (MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1) ∣ P ∨
        (MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1) ∣ Q := by
  rw [linear_dvd_iff_proj_eq_zero b, linear_dvd_iff_proj_eq_zero b,
    linear_dvd_iff_proj_eq_zero b, map_mul, mul_eq_zero]

private lemma linear_pow_dvd_mul_of_not_dvd {M : ℕ} (b : K)
    {A B : MvPolynomial (Fin (M + 2)) K}
    (hnot : ¬ (MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1) ∣ A) :
    ∀ n : ℕ, (MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1) ^ n ∣ (A * B) →
      (MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1) ^ n ∣ B
  | 0, _ => by simp
  | n + 1, h => by
    let L : MvPolynomial (Fin (M + 2)) K :=
      MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1
    have hd1 : L ∣ A * B := dvd_trans ⟨L ^ n, by rw [pow_succ']⟩ h
    have hLB : L ∣ B := ((linear_dvd_mul_iff b A B).mp hd1).resolve_left hnot
    obtain ⟨B', rfl⟩ := hLB
    have hmul : L ^ (n + 1) ∣ L * (A * B') := by
      simpa only [mul_left_comm, mul_assoc] using h
    have hL0 : L ≠ 0 := fun h0 ↦ by
      have hc0 := congrArg
        (fun p : MvPolynomial (Fin (M + 2)) K ↦ p.coeff (Finsupp.single 0 1)) h0
      simp [L, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero] at hc0
    have hd_rem : L ^ n ∣ A * B' := by
      rw [pow_succ'] at hmul
      exact (mul_dvd_mul_iff_left hL0).mp hmul
    simpa only [pow_succ'] using mul_dvd_mul_left L (linear_pow_dvd_mul_of_not_dvd b hnot n hd_rem)

/-- **Hyperplane Waldschmidt decomposition inequality**: over an uncountable field `K`, splitting
`∑ j : Fin (k + 1), r j` points in `ℙ^N_K` (`2 ≤ N`) across `k + 1` hyperplanes through a point
and projecting to `ℙ^{N - 1}_K` yields
`(1 - ∑ j : Fin k, (a j.castSucc)⁻¹) * a (Fin.last k) + k ≤ veryGeneralWaldschmidt K N (∑ j, r j)`
whenever `a j ≤ veryGeneralWaldschmidt K (N - 1) (r j)` for all `j`,
`k ≤ a j.castSucc ≤ k + 1` for `j : Fin k`, and `a (Fin.last k) ≤ k + 1`. -/
theorem veryGeneralWaldschmidt_decomposition [Uncountable K] {N k : ℕ}
    (hN : 2 ≤ N) (hk : 1 ≤ k) (r : Fin (k + 1) → ℕ) (a : Fin (k + 1) → ℝ)
    (hwal : ∀ j : Fin (k + 1), a j ≤ veryGeneralWaldschmidt K (N - 1) (r j))
    (hrange : ∀ j : Fin k, (k : ℝ) ≤ a j.castSucc ∧ a j.castSucc ≤ (k : ℝ) + 1)
    (hak : a (Fin.last k) ≤ (k : ℝ) + 1) :
    (1 - ∑ j : Fin k, (a j.castSucc)⁻¹) * a (Fin.last k) + (k : ℝ) ≤
      veryGeneralWaldschmidt K N (∑ j : Fin (k + 1), r j) := by
  classical
  rcases N with _ | M
  · omega
  change ∀ j : Fin (k + 1), a j ≤ veryGeneralWaldschmidt K M (r j) at hwal
  let σ : ℝ := ∑ j : Fin k, (a j.castSucc)⁻¹
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have ha_pos : ∀ j : Fin k, 0 < a j.castSucc := fun j ↦ lt_of_lt_of_le hk_pos (hrange j).1
  have hσ_le : σ ≤ 1 := by
    calc σ = ∑ j : Fin k, (a j.castSucc)⁻¹ := rfl
      _ ≤ ∑ _j : Fin k, (k : ℝ)⁻¹ := Finset.sum_le_sum fun j _ ↦
        inv_anti₀ hk_pos (hrange j).1
      _ = (k : ℝ) * (k : ℝ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hk_pos.ne'
  have hσ_ge : (k : ℝ) / ((k : ℝ) + 1) ≤ σ := by
    calc (k : ℝ) / ((k : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1)⁻¹ := by rw [div_eq_mul_inv]
      _ = ∑ _j : Fin k, ((k : ℝ) + 1)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin k, (a j.castSucc)⁻¹ := Finset.sum_le_sum fun j _ ↦
        inv_anti₀ (ha_pos j) (hrange j).2
      _ = σ := rfl
  have h1_sub_nonneg : 0 ≤ 1 - σ := sub_nonneg.mpr hσ_le
  have h1_sub_le : 1 - σ ≤ 1 / ((k : ℝ) + 1) := by
    have h1 : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
      field_simp [hk1_pos.ne']
      ring
    linarith
  let a_last : ℝ := max (a (Fin.last k)) 0
  have ha_last_nonneg : 0 ≤ a_last := le_max_right _ _
  have ha_last_le : a_last ≤ (k : ℝ) + 1 := max_le hak (by linarith)
  have ha_last_wal : a_last ≤ veryGeneralWaldschmidt K M (r (Fin.last k)) :=
    max_le (hwal (Fin.last k)) (veryGeneralWaldschmidt_nonneg K M (r (Fin.last k)))
  have hgoal_red :
      (1 - σ) * a (Fin.last k) + (k : ℝ) ≤ (1 - σ) * a_last + (k : ℝ) := by
    nlinarith [le_max_left (a (Fin.last k)) 0]
  refine hgoal_red.trans ?_
  let a' : Fin (k + 1) → ℝ := Function.update a (Fin.last k) a_last
  have ha'_cast : ∀ j : Fin k, a' j.castSucc = a j.castSucc := fun j ↦
    Function.update_of_ne (Fin.castSucc_lt_last j).ne _ a
  have ha'_last : a' (Fin.last k) = a_last := Function.update_self _ _ _
  have ha'_nonneg : ∀ j : Fin (k + 1), 0 ≤ a' j := fun j ↦ by
    cases j using Fin.lastCases with
    | last => simpa [ha'_last] using ha_last_nonneg
    | cast i => simpa [ha'_cast i] using (ha_pos i).le
  have ha'_wal : ∀ j : Fin (k + 1), a' j ≤ veryGeneralWaldschmidt K M (r j) := fun j ↦ by
    cases j using Fin.lastCases with
    | last => simpa [ha'_last] using ha_last_wal
    | cast i => simpa [ha'_cast i] using hwal i.castSucc
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let c : Fin (k + 1) → K := fun j ↦ emb j.1
  have hc_inj : Function.Injective c := fun i j hij ↦ Fin.ext (emb.injective hij)
  have hy_exists : ∀ j : Fin (k + 1), ∃ y : Fin (r j) → Fin (M + 1) → K,
      (∀ t : Fin (r j), y t 0 ≠ 0) ∧
      veryGeneralWaldschmidt K M (r j) ≤ (pointSetIdeal y).waldschmidtConstant
        (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) K) := fun j ↦
    ((holdsForVeryGeneralPoints_coordZero_ne_zero (K := K) M (r j)).and
      (holdsForVeryGeneralPoints_le_veryGeneralWaldschmidt (K := K) M (r j))).exists
  choose y hy0 hy_wal using hy_exists
  have hy_nz' : ∀ (j : Fin (k + 1)) (t : Fin (r j)), y j t ≠ 0 := fun j t h0 ↦
    hy0 j t (congrFun h0 0)
  let ι : Fin (k + 1) → (Fin (M + 1) → K) → (Fin (M + 2) → K) := fun j v ↦
    Fin.cons (c j * v 0) v
  have hι_nz : ∀ j v, v ≠ 0 → ι j v ≠ 0 := fun j v hv h0 ↦ by
    apply hv
    ext i
    have hi := congrFun h0 i.succ
    simpa [ι] using hi
  let S_pts : ℕ := ∑ j : Fin (k + 1), r j
  let A : Fin S_pts → Fin (M + 2) → K := fun idx ↦
    let p := finSigmaFinEquiv.symm idx
    ι p.1 (y p.1 p.2)
  have hA_nz' : ∀ idx : Fin S_pts, A idx ≠ 0 := fun idx ↦ by
    dsimp [A]
    exact hι_nz _ _ (hy_nz' _ _)
  have hA_nz : IsNonzeroCoordTuple A := isNonzeroCoordTuple_iff.mpr hA_nz'
  refine le_veryGeneralWaldschmidt_of_exists (M + 1) S_pts ⟨A, hA_nz, ?_⟩
  rw [Ideal.le_waldschmidtConstant_iff]
  intro m hm
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
  obtain ⟨F, hF_mem, hF0, hF_hom⟩ :=
    Ideal.exists_mem_isHomogeneous_initialDegree
      (isHomogeneous_minimalSymbolicPow_pointSetIdeal A m)
      (minimalSymbolicPow_pointSetIdeal_ne_bot (by omega : 1 ≤ M + 1) A m)
  let d : ℕ := (((pointSetIdeal A).minimalSymbolicPow m).initialDegree
    (MvPolynomial.homogeneousSubmodule (Fin (M + 2)) K)).toNat
  change ((1 - σ) * a_last + (k : ℝ)) * (m : ℝ) ≤ (d : ℝ)
  let L : Fin (k + 1) → MvPolynomial (Fin (M + 2)) K := fun j ↦
    MvPolynomial.X 0 - MvPolynomial.C (c j) * MvPolynomial.X 1
  let π : Fin (k + 1) → MvPolynomial (Fin (M + 2)) K →ₐ[K] MvPolynomial (Fin (M + 1)) K :=
    fun j ↦ MvPolynomial.aeval (Fin.cases (MvPolynomial.C (c j) * MvPolynomial.X 0) MvPolynomial.X)
  have hL_hom : ∀ j, (L j).IsHomogeneous 1 := fun j ↦
    (MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_C_mul_X (c j) 1)
  have hL0 : ∀ j, L j ≠ 0 := fun j h0 ↦ by
    have hc0 := congrArg (fun p : MvPolynomial (Fin (M + 2)) K ↦ p.coeff (Finsupp.single 0 1)) h0
    simp [L, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero] at hc0
  have hL_deg : ∀ j, (L j).totalDegree = 1 := fun j ↦ (hL_hom j).totalDegree (hL0 j)
  have hπ_L_ne : ∀ {i j : Fin (k + 1)}, i ≠ j → π j (L i) ≠ 0 := fun {i j} hij h0 ↦ by
    have h1 : (1 : Fin (M + 2)) = Fin.succ (0 : Fin (M + 1)) := rfl
    have hX : π j (L i) = MvPolynomial.C (c j - c i) * MvPolynomial.X 0 := by
      simp only [π, L, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Fin.cases_zero, h1, Fin.cases_succ]
      ring
    rw [hX] at h0
    have hc0 := congrArg (fun p : MvPolynomial (Fin (M + 1)) K ↦ p.coeff (Finsupp.single 0 1)) h0
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ↓reduceIte, mul_one,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
    exact hij (hc_inj (sub_eq_zero.mp hc0).symm)
  have hL_not_dvd : ∀ {i j : Fin (k + 1)}, i ≠ j → ¬ (L j ∣ L i) := fun {i j} hij hdvd ↦
    hπ_L_ne hij ((linear_dvd_iff_proj_eq_zero (c j) (L i)).mp hdvd)
  have hpow_le_d : ∀ (j : Fin (k + 1)) (t : ℕ), L j ^ t ∣ F → t ≤ d := fun j t ⟨Q, hFQ⟩ ↦ by
    have hQ0 : Q ≠ 0 := fun h0 ↦ hF0 (by rw [hFQ, h0, mul_zero])
    have hLt0 : L j ^ t ≠ 0 := pow_ne_zero t (hL0 j)
    have hLt_hom : (L j ^ t).IsHomogeneous t := by
      simpa only [one_mul] using (hL_hom j).pow t
    have hdeg := congrArg MvPolynomial.totalDegree hFQ
    rw [hF_hom.totalDegree hF0, MvPolynomial.totalDegree_mul_of_isDomain hLt0 hQ0,
      hLt_hom.totalDegree hLt0] at hdeg
    change d = t + Q.totalDegree at hdeg
    omega
  let s_fin : Fin (k + 1) → Finset ℕ := fun j ↦
    (Finset.range (d + 1)).filter (fun t ↦ L j ^ t ∣ F)
  have hs_ne : ∀ j, (s_fin j).Nonempty := fun j ↦ ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos d), by simp⟩⟩
  let s : Fin (k + 1) → ℕ := fun j ↦ (s_fin j).max' (hs_ne j)
  have hs_dvd : ∀ j, L j ^ s j ∣ F := fun j ↦
    (Finset.mem_filter.mp ((s_fin j).max'_mem (hs_ne j))).2
  have hs_max : ∀ j, ¬ (L j ^ (s j + 1) ∣ F) := fun j h ↦ by
    have hle_d : s j + 1 ≤ d := hpow_le_d j (s j + 1) h
    have hmem : s j + 1 ∈ s_fin j :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_d), h⟩
    have hle_s : s j + 1 ≤ s j := Finset.le_max' (s_fin j) (s j + 1) hmem
    omega
  have hdvd_finset : ∀ T : Finset (Fin (k + 1)), (∏ j ∈ T, L j ^ s j) ∣ F := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T' hjT' ih =>
      obtain ⟨Q, hFQ⟩ := ih
      have hnot : ¬ (L j ∣ ∏ i ∈ T', L i ^ s i) := by
        intro hdvd
        have hstep : ∀ U : Finset (Fin (k + 1)), j ∉ U → ¬ (L j ∣ ∏ i ∈ U, L i ^ s i) := by
          intro U
          induction U using Finset.induction_on with
          | empty =>
            intro _ h1
            have h0 := (linear_dvd_iff_proj_eq_zero (c j) 1).mp h1
            simp at h0
          | @insert i U' hiU' ihU =>
            intro hjU hprod
            rw [Finset.prod_insert hiU'] at hprod
            rcases (linear_dvd_mul_iff (c j) _ _).mp hprod with hLi | hrest
            · have hij : i ≠ j := fun heq ↦ hjU (heq ▸ Finset.mem_insert_self i U')
              have hdiv_pow : ∀ n : ℕ, L j ∣ L i ^ n → L j ∣ L i := fun n ↦ by
                induction n with
                | zero =>
                  intro h1
                  have h0 := (linear_dvd_iff_proj_eq_zero (c j) 1).mp h1
                  simp at h0
                | succ n ihn =>
                  intro hn
                  rw [pow_succ'] at hn
                  rcases (linear_dvd_mul_iff (c j) _ _).mp hn with h1 | h2
                  · exact h1
                  · exact ihn h2
              exact hL_not_dvd hij (hdiv_pow (s i) hLi)
            · exact ihU (fun hmem ↦ hjU (Finset.mem_insert_of_mem hmem)) hrest
        exact hstep T' hjT' hdvd
      have hj_dvd_FQ : L j ^ s j ∣ (∏ i ∈ T', L i ^ s i) * Q := by
        rw [← hFQ]
        exact hs_dvd j
      have hj_dvd_Q := linear_pow_dvd_mul_of_not_dvd (c j) hnot (s j) hj_dvd_FQ
      obtain ⟨R, hQR⟩ := hj_dvd_Q
      refine ⟨R, ?_⟩
      rw [Finset.prod_insert hjT', hFQ, hQR]
      ring
  obtain ⟨G, hFG⟩ := hdvd_finset Finset.univ
  let S : ℕ := ∑ j : Fin (k + 1), s j
  have hprod_hom : (∏ j : Fin (k + 1), L j ^ s j).IsHomogeneous S := by
    change (∏ j : Fin (k + 1), L j ^ s j).IsHomogeneous (∑ j : Fin (k + 1), s j)
    exact MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun j _ ↦ by
      simpa only [one_mul] using (hL_hom j).pow (s j)
  have hprod0 : (∏ j : Fin (k + 1), L j ^ s j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (s j) (hL0 j)
  have hG0 : G ≠ 0 := fun h0 ↦ hF0 (by rw [hFG, h0, mul_zero])
  have hG_hom_deg : G.IsHomogeneous G.totalDegree := (hFG ▸ hF_hom).of_mul_right hprod0
  have hdeg_sum : S + G.totalDegree = d := by
    have hdeg := congrArg MvPolynomial.totalDegree hFG
    rw [hF_hom.totalDegree hF0, MvPolynomial.totalDegree_mul_of_isDomain hprod0 hG0,
      hprod_hom.totalDegree hprod0] at hdeg
    exact hdeg.symm
  change S + G.totalDegree = d at hdeg_sum
  have hS_le_d : S ≤ d := by omega
  have hG_hom : G.IsHomogeneous (d - S) := by
    rwa [show d - S = G.totalDegree by omega]
  have hπG_ne : ∀ j : Fin (k + 1), π j G ≠ 0 := fun j h0 ↦ by
    have hLG : L j ∣ G := (linear_dvd_iff_proj_eq_zero (c j) G).mpr h0
    obtain ⟨R, hGR⟩ := hLG
    have hprod_dvd : (∏ i : Fin (k + 1), L i ^ s i) * L j ∣ F := by
      refine ⟨R, ?_⟩
      rw [hFG, hGR]
      ring
    have hpow_dvd : L j ^ (s j + 1) ∣ (∏ i : Fin (k + 1), L i ^ s i) * L j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_assoc, mul_comm _ (L j),
        ← mul_assoc, ← pow_succ]
      exact dvd_mul_right _ _
    exact hs_max j (hpow_dvd.trans hprod_dvd)
  have hπG_hom : ∀ j : Fin (k + 1), (π j G).IsHomogeneous (d - S) := fun j ↦ by
    rw [← one_mul (d - S)]
    refine hG_hom.aeval _ fun i ↦ ?_
    cases i using Fin.cases with
    | zero => simpa using MvPolynomial.isHomogeneous_C_mul_X (c j) 0
    | succ s' => simpa using MvPolynomial.isHomogeneous_X K s'
  have hord_F : ∀ (j : Fin (k + 1)) (t : Fin (r j)),
      (m : ℕ∞) ≤ F.orderAt (ι j (y j t)) := fun j t ↦ by
    let idx := finSigmaFinEquiv ⟨j, t⟩
    have hA_eq : A idx = ι j (y j t) := by
      dsimp [A, idx]
      rw [Equiv.symm_apply_apply]
    have hP : pointOfTuple (A idx) (hA_nz' idx) ∈ pointSetOfTuple A :=
      mem_pointSetOfTuple_iff.mpr ⟨idx, hA_nz' idx, rfl⟩
    have hzn := (MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
      (pointSetOfTuple A) hF_hom m).mp
      (by simpa [pointSetIdeal_def] using hF_mem)
      (pointOfTuple (A idx) (hA_nz' idx)) hP
    rw [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq (hA_nz' idx) rfl hF_hom, hA_eq]
      at hzn
    exact hzn
  have hbound_j : ∀ j : Fin (k + 1), a' j * ((m : ℝ) - (s j : ℝ)) ≤ (d : ℝ) - (S : ℝ) := by
    intro j
    by_cases hsm : s j < m
    · have hord_πG : ∀ t : Fin (r j), ((m - s j : ℕ) : ℕ∞) ≤ (π j G).orderAt (y j t) := by
        intro t
        have hF_split : F.orderAt (ι j (y j t)) =
            (∑ i : Fin (k + 1), s i • (L i).orderAt (ι j (y j t))) + G.orderAt (ι j (y j t)) := by
          conv_lhs => rw [hFG, MvPolynomial.orderAt_mul, MvPolynomial.orderAt_prod]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ MvPolynomial.orderAt_pow _ _ _
        have hsum_ord : ∑ i : Fin (k + 1), s i • (L i).orderAt (ι j (y j t)) =
            s j • (L j).orderAt (ι j (y j t)) := by
          refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
          have hev_ne : MvPolynomial.eval (ι j (y j t)) (L i) ≠ 0 := by
            have h1 : (1 : Fin (M + 2)) = Fin.succ (0 : Fin (M + 1)) := rfl
            simp only [L, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ι,
              Fin.cons_zero, h1, Fin.cons_succ]
            have hsub : c j * y j t 0 - c i * y j t 0 = (c j - c i) * y j t 0 := by ring
            rw [hsub]
            exact mul_ne_zero (sub_ne_zero.mpr fun heq ↦ hij (hc_inj heq.symm)) (hy0 j t)
          rw [MvPolynomial.orderAt_eq_zero_iff.mpr hev_ne, smul_zero]
        have hLj_le : (L j).orderAt (ι j (y j t)) ≤ 1 := by
          have h := MvPolynomial.orderAt_le_totalDegree (hL0 j) (ι j (y j t))
          rwa [hL_deg j, Nat.cast_one] at h
        have hsj_le : s j • (L j).orderAt (ι j (y j t)) ≤ (s j : ℕ∞) := by
          calc s j • (L j).orderAt (ι j (y j t)) ≤ s j • (1 : ℕ∞) :=
                nsmul_le_nsmul_right hLj_le (s j)
            _ = (s j : ℕ∞) := by simp
        have hm_le_G : ((m - s j : ℕ) : ℕ∞) ≤ G.orderAt (ι j (y j t)) := by
          have h1 : (m : ℕ∞) ≤ (s j : ℕ∞) + G.orderAt (ι j (y j t)) :=
            (hord_F j t).trans (by rw [hF_split, hsum_ord]; exact add_le_add hsj_le le_rfl)
          cases hx : G.orderAt (ι j (y j t)) with
          | top => exact le_top
          | coe n =>
            rw [hx] at h1
            norm_cast at h1 ⊢
            omega
        have hord_aeval : G.orderAt (ι j (y j t)) ≤ (π j G).orderAt (y j t) := by
          have h := MvPolynomial.orderAt_le_orderAt_aeval
            (Fin.cases (MvPolynomial.C (c j) * MvPolynomial.X 0) MvPolynomial.X) (y j t) G
          have hev : (fun i : Fin (M + 2) ↦ MvPolynomial.eval (y j t)
              (Fin.cases (MvPolynomial.C (c j) * MvPolynomial.X 0) MvPolynomial.X i)) =
              ι j (y j t) := by
            ext i
            cases i using Fin.cases <;> simp [ι]
          rwa [hev] at h
        exact hm_le_G.trans hord_aeval
      have hπG_mem : π j G ∈ (pointSetIdeal (y j)).minimalSymbolicPow (m - s j) := by
        rw [pointSetIdeal_def,
          MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
            (pointSetOfTuple (y j)) (hπG_hom j) (m - s j)]
        intro P hP
        obtain ⟨t, _, rfl⟩ := mem_pointSetOfTuple_iff.mp hP
        rw [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq (hy_nz' j t) rfl (hπG_hom j)]
        exact hord_πG t
      have hinit_le : ((pointSetIdeal (y j)).minimalSymbolicPow (m - s j)).initialDegree
          (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) K) ≤ (d - S : ℕ) :=
        Ideal.initialDegree_le_of_mem hπG_mem
          ((MvPolynomial.mem_homogeneousSubmodule (d - S) _).mpr (hπG_hom j)) (hπG_ne j)
      have hm_sub_pos : 0 < m - s j := Nat.sub_pos_of_lt hsm
      have hdiv := (ha'_wal j).trans ((hy_wal j).trans
        (Ideal.waldschmidtConstant_le_div (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) K)
          (pointSetIdeal (y j)) hm_sub_pos.ne'))
      have hmul : a' j * ((m - s j : ℕ) : ℝ) ≤
          ((((pointSetIdeal (y j)).minimalSymbolicPow (m - s j)).initialDegree
            (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) K)).toNat : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr hm_sub_pos)).mp hdiv
      have hmul' : a' j * ((m - s j : ℕ) : ℝ) ≤ ((d - S : ℕ) : ℝ) :=
        hmul.trans (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hinit_le))
      rwa [Nat.cast_sub hsm.le, Nat.cast_sub hS_le_d] at hmul'
    · have hm_le_s : (m : ℝ) - (s j : ℝ) ≤ 0 := by
        have h1 : (m : ℝ) ≤ (s j : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hsm)
        linarith
      have h0_le_d : 0 ≤ (d : ℝ) - (S : ℝ) := by
        have h1 : (S : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hS_le_d
        linarith
      exact (mul_nonpos_of_nonneg_of_nonpos (ha'_nonneg j) hm_le_s).trans h0_le_d
  let S_cast : ℝ := ∑ j : Fin k, (s j.castSucc : ℝ)
  let s_last : ℝ := (s (Fin.last k) : ℝ)
  have hS_split : (S : ℝ) = S_cast + s_last := by
    dsimp only [S, S_cast, s_last]
    rw [Fin.sum_univ_castSucc]
    push_cast
    rfl
  have hcast_sum : (k : ℝ) * (m : ℝ) - S_cast ≤ σ * ((d : ℝ) - (S : ℝ)) := by
    have hterm : ∀ j : Fin k, (m : ℝ) - (s j.castSucc : ℝ) ≤
        (a j.castSucc)⁻¹ * ((d : ℝ) - (S : ℝ)) := fun j ↦ by
      have hbj := hbound_j j.castSucc
      rw [ha'_cast j] at hbj
      have hinv := mul_le_mul_of_nonneg_left hbj (inv_nonneg.mpr (ha_pos j).le)
      rwa [← mul_assoc, inv_mul_cancel₀ (ha_pos j).ne', one_mul] at hinv
    calc (k : ℝ) * (m : ℝ) - S_cast
        = ∑ j : Fin k, ((m : ℝ) - (s j.castSucc : ℝ)) := by
          simp [S_cast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin k, (a j.castSucc)⁻¹ * ((d : ℝ) - (S : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = σ * ((d : ℝ) - (S : ℝ)) := by rw [← Finset.sum_mul]
  have hlast_mul : (1 - σ) * a_last * ((m : ℝ) - s_last) ≤ (1 - σ) * ((d : ℝ) - (S : ℝ)) := by
    have hbl := hbound_j (Fin.last k)
    rw [ha'_last] at hbl
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbl h1_sub_nonneg
  have hcomb : ((1 - σ) * a_last + (k : ℝ)) * (m : ℝ) - (1 - σ) * a_last * s_last ≤
      (d : ℝ) - s_last := by
    linarith [hcast_sum, hlast_mul, hS_split]
  have hprod_le_one : (1 - σ) * a_last ≤ 1 := by
    calc (1 - σ) * a_last ≤ (1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) :=
          mul_le_mul h1_sub_le ha_last_le ha_last_nonneg (by positivity)
      _ = 1 := one_div_mul_cancel hk1_pos.ne'
  have hs_last_nonneg : 0 ≤ s_last := Nat.cast_nonneg _
  have hrem_nonneg : 0 ≤ (1 - (1 - σ) * a_last) * s_last :=
    mul_nonneg (sub_nonneg.mpr hprod_le_one) hs_last_nonneg
  linarith

/-- **Inductive power lower bound on the very general Waldschmidt constant**: over an uncountable
field `K`, if `1 ≤ N` and `k ^ N ≤ s`, then `k ≤ veryGeneralWaldschmidt K N s`. -/
theorem veryGeneralWaldschmidt_pow_ge [Uncountable K] {N k s : ℕ}
    (hN : 1 ≤ N) (hk : k ^ N ≤ s) :
    (k : ℝ) ≤ veryGeneralWaldschmidt K N s := by
  refine le_trans ?_ (veryGeneralWaldschmidt_mono_points (K := K) hN hk)
  rcases k with _ | k'
  · simp [veryGeneralWaldschmidt_nonneg]
  rcases k' with _ | k''
  · simp [veryGeneralWaldschmidt_one (K := K) hN]
  have hk_ge : 1 ≤ k'' + 1 := by omega
  clear hk s
  induction N with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · rw [pow_one, veryGeneralWaldschmidt_dim_one]
    have ihm : ((k'' + 2 : ℕ) : ℝ) ≤ veryGeneralWaldschmidt K (m + 1) ((k'' + 2) ^ (m + 1)) := by
      convert ih (Nat.succ_pos m) using 2
    have hdecomp := veryGeneralWaldschmidt_decomposition (K := K)
      (N := m + 2) (k := k'' + 1) (by omega) hk_ge
      (fun _ ↦ (k'' + 2) ^ (m + 1))
      (fun _ ↦ ((k'' + 2 : ℕ) : ℝ))
      (fun _ ↦ ihm)
      (fun _ ↦ ⟨by push_cast; linarith, by push_cast; linarith⟩)
      (by push_cast; linarith)
    have hlhs : (1 - ∑ _j : Fin (k'' + 1), ((k'' + 2 : ℕ) : ℝ)⁻¹) * ((k'' + 2 : ℕ) : ℝ) +
        ((k'' + 1 : ℕ) : ℝ) = ((k'' + 2 : ℕ) : ℝ) := by
      have hne : ((k'' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hne]
      push_cast
      ring
    have hrhs : (∑ _j : Fin (k'' + 1 + 1), (k'' + 2) ^ (m + 1)) = (k'' + 2) ^ (m + 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hlhs, hrhs] at hdecomp
    exact hdecomp

end Decomposition

end Projectivization
