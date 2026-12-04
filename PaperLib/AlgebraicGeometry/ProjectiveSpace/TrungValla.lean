/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.GeneralPoints

import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Syzygy
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Trung–Valla Castelnuovo–Mumford Regularity Bound for General Fat Points

Over an algebraically closed field `K`, this module proves the Trung–Valla Castelnuovo–Mumford
regularity bound for minimal-prime symbolic powers (fat points) of general configurations of `s`
points in `ℙ^N_K = Projectivization K (Fin (N + 1) → K)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): whenever `1 ≤ N`, `1 ≤ s`, `1 ≤ m`, and
`(s - 1) * (m + N - 1).choose N < (N + w).choose N`, general `s`-tuples `a` satisfy
`Ideal.castelnuovoMumfordReg ((pointSetIdeal a).minimalSymbolicPow m) _ ≤ m + w`.

## Main results

* `Projectivization.holdsForGeneralPoints_castelnuovoMumfordReg_minimalSymbolicPow_le`:
  Trung–Valla regularity bound `reg ((pointSetIdeal a).minimalSymbolicPow m) ≤ m + w` for general
  `s`-tuples in `ℙ^N_K` over `[IsAlgClosed K]`.

## Implementation notes

The proof proceeds in three stages:
1. Compare the ranks of the universal Taylor evaluation matrices `univTaylorWithoutMatrix` and
   `univTaylorAugMatrix` to obtain Zariski-open existence of degree-`w` homogeneous separator forms
   `F_i` vanishing to order at least `m` at `[a_j]` for all `j ≠ i` with `F_i(a_i) ≠ 0`.
2. Propagate local monomials modulo `I([a_i])^m` via the affine coordinate shifts
   `affineCoordShift` and `affineCoordShiftInv` to show that every homogeneous form of degree
   `d ≥ m + w` lies in `I(X_a)^{(m)} + (X_0)`.
3. Show that `X_0` is a nonzerodivisor on `K[X_0, ..., X_N] / I(X_a)^{(m)}` and apply the
   quasi-regular hyperplane reduction for `X_0` on the quotient ring.

## References

* M. V. Catalisano, N. V. Trung, G. Valla, *A sharp bound for the regularity index of fat points
  in general position*, Proc. Amer. Math. Soc. 118 (1993), no. 3, 717–724,
  doi:10.1090/S0002-9939-1993-1146859-0.
* N. V. Trung, G. Valla, *Upper bounds for the regularity index of fat points with uniform
  position*, J. Algebra 176 (1995), no. 1, 182–209.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, doi:10.1007/978-1-4612-5350-1.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Springer, 2004,
  doi:10.1007/978-3-642-18808-4.
-/

public section

namespace Projectivization

universe u

open scoped BigOperators DirectSum Matrix

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] TauCeti.mvPolynomialIntegerGradedAlgebra

private noncomputable def univTaylorWithoutMatrix (K : Type u) [Field K] (N s m w : ℕ)
    (i : Fin s) :
    Matrix ({j : Fin s // j ≠ i} × finsuppDegLtFinset (N + 1) m)
      (finsuppDegEqFinset (N + 1) w) (MvPolynomial (Fin s × Fin (N + 1)) K) :=
  Matrix.of fun row col ↦ univTaylorEntry row.1.1 row.2.1 col.1

private noncomputable def univTaylorAugMatrix (K : Type u) [Field K] (N s m w : ℕ) (i : Fin s) :
    Matrix (Option ({j : Fin s // j ≠ i} × finsuppDegLtFinset (N + 1) m))
      (finsuppDegEqFinset (N + 1) w) (MvPolynomial (Fin s × Fin (N + 1)) K) :=
  Matrix.of fun row col ↦ match row with
    | none => univTaylorEntry i 0 col.1
    | some r => univTaylorEntry r.1.1 r.2.1 col.1

section TrungValla

variable {K : Type u} [Field K]

private lemma degree_single_add_erase_tv {N : ℕ} (j₀ : Fin (N + 1)) (γ : Fin (N + 1) →₀ ℕ) :
    γ j₀ + (γ.erase j₀).degree = γ.degree := by
  have h := congrArg Finsupp.degree (Finsupp.single_add_erase j₀ γ)
  rwa [map_add, Finsupp.degree_single] at h

private lemma degree_of_mem_support_isHomogeneous {N d : ℕ}
    {p : MvPolynomial (Fin (N + 1)) K} (hp : p.IsHomogeneous d) {γ : Fin (N + 1) →₀ ℕ}
    (hγ : γ ∈ p.support) : γ.degree = d := by
  rw [Finsupp.degree_eq_weight_one]
  exact hp (MvPolynomial.mem_support_iff.mp hγ)

private lemma eval_univTaylorWithout_mulVec_eq_zero_iff {N s m w : ℕ} {i : Fin s}
    {a : Fin s → Fin (N + 1) → K} (ha : IsNonzeroCoordTuple a)
    (f : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K w) :
    ((univTaylorWithoutMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a)) *ᵥ
      fun col : finsuppDegEqFinset (N + 1) w ↦ f.1.coeff col.1) = 0 ↔
      ∀ j : Fin s, j ≠ i →
        f.1 ∈ (MvPolynomial.projPointIdeal
          (pointOfTuple (a j) (isNonzeroCoordTuple_iff.mp ha j))).toIdeal ^ m := by
  let hf : f.1.IsHomogeneous w := (MvPolynomial.mem_homogeneousSubmodule w f.1).mp f.2
  have ha' : ∀ k : Fin s, a k ≠ 0 := isNonzeroCoordTuple_iff.mp ha
  have hrow_eq (row : {j : Fin s // j ≠ i} × finsuppDegLtFinset (N + 1) m) :
      ((univTaylorWithoutMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a)) *ᵥ
        fun col : finsuppDegEqFinset (N + 1) w ↦ f.1.coeff col.1) row =
      (MvPolynomial.taylor (a row.1.1) f.1).coeff row.2.1 := by
    have h := eval_univTaylorMatrix_mulVec a f (row.1.1, row.2)
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, univTaylorWithoutMatrix,
      univTaylorMatrix_apply, Matrix.of_apply] using h
  refine ⟨fun h0 j hji ↦ ?_, fun hall ↦ ?_⟩
  · rw [MvPolynomial.mem_projPointIdeal_pow_iff_of_isHomogeneous hf m, pointOfTuple_def,
      MvPolynomial.orderAt_rep_eq_of_mk_eq (ha' j) rfl hf, MvPolynomial.le_orderAt_iff]
    intro α hα
    have hr := congrFun h0 (⟨j, hji⟩, ⟨α, mem_finsuppDegLtFinset.mpr (by exact_mod_cast hα)⟩)
    rwa [hrow_eq] at hr
  · ext ⟨⟨j, hji⟩, ⟨α, hα⟩⟩
    rw [hrow_eq]
    have hord := (MvPolynomial.mem_projPointIdeal_pow_iff_of_isHomogeneous hf m).mp (hall j hji)
    rw [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq (ha' j) rfl hf,
      MvPolynomial.le_orderAt_iff] at hord
    exact hord α (by exact_mod_cast mem_finsuppDegLtFinset.mp hα)

private lemma eval_univTaylorAug_none_mulVec {N s m w : ℕ} {i : Fin s}
    (a : Fin s → Fin (N + 1) → K) (f : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K w) :
    ((univTaylorAugMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a)) *ᵥ
      fun col : finsuppDegEqFinset (N + 1) w ↦ f.1.coeff col.1) none =
      MvPolynomial.eval (a i) f.1 := by
  have h0 : (0 : Fin (N + 1) →₀ ℕ) ∈ finsuppDegLtFinset (N + 1) (m + 1) :=
    mem_finsuppDegLtFinset.mpr (by simp)
  have h := eval_univTaylorMatrix_mulVec (m := m + 1) a f (i, ⟨0, h0⟩)
  rw [← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_taylor] at h
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, univTaylorAugMatrix,
    univTaylorMatrix_apply, Matrix.of_apply] using h

private lemma rank_without_lt_aug_iff_exists_ker {N s m w : ℕ} {i : Fin s}
    (a : Fin s → Fin (N + 1) → K) :
    ((univTaylorWithoutMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a))).rank <
      ((univTaylorAugMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a))).rank ↔
      ∃ v, v ∈ LinearMap.ker
          ((univTaylorWithoutMatrix K N s m w i).map
            (MvPolynomial.eval (Function.uncurry a))).mulVecLin ∧
        v ∉ LinearMap.ker
          ((univTaylorAugMatrix K N s m w i).map
            (MvPolynomial.eval (Function.uncurry a))).mulVecLin := by
  classical
  let M₀ := (univTaylorWithoutMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a))
  let M₁ := (univTaylorAugMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a))
  have hker_le : LinearMap.ker M₁.mulVecLin ≤ LinearMap.ker M₀.mulVecLin := fun v hv ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    ext r
    exact congrFun hv (some r)
  have h0 := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
  have h1 := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
  rw [← Matrix.rank] at h0 h1
  refine ⟨fun hlt ↦ ?_, fun ⟨v, hv0, hv1⟩ ↦ ?_⟩
  · have hker_lt : Module.finrank K (LinearMap.ker M₁.mulVecLin) <
        Module.finrank K (LinearMap.ker M₀.mulVecLin) := by
      change M₀.rank < M₁.rank at hlt
      omega
    by_contra! hall
    rw [le_antisymm hker_le hall] at hker_lt
    exact lt_irrefl _ hker_lt
  · have hker_lt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hker_le fun heq ↦ hv1 (heq ▸ hv0))
    change M₀.rank < M₁.rank
    omega

private lemma exists_separator_of_rank_lt {N s m w : ℕ} {i : Fin s}
    {a : Fin s → Fin (N + 1) → K} (ha : IsNonzeroCoordTuple a)
    (hlt : ((univTaylorWithoutMatrix K N s m w i).map
      (MvPolynomial.eval (Function.uncurry a))).rank <
      ((univTaylorAugMatrix K N s m w i).map
        (MvPolynomial.eval (Function.uncurry a))).rank) :
    ∃ F : MvPolynomial (Fin (N + 1)) K, F.IsHomogeneous w ∧
      MvPolynomial.eval (a i) F ≠ 0 ∧
      ∀ j : Fin s, j ≠ i →
        F ∈ (MvPolynomial.projPointIdeal
          (pointOfTuple (a j) (isNonzeroCoordTuple_iff.mp ha j))).toIdeal ^ m := by
  classical
  let M₀ := (univTaylorWithoutMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a))
  let M₁ := (univTaylorAugMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a))
  obtain ⟨v, hv0, hv1⟩ := (rank_without_lt_aug_iff_exists_ker a).mp hlt
  let F : MvPolynomial (Fin (N + 1)) K :=
    ∑ col : finsuppDegEqFinset (N + 1) w, MvPolynomial.monomial col.1 (v col)
  have hFhom : F.IsHomogeneous w := MvPolynomial.IsHomogeneous.sum _ _ _ fun col _ ↦
    MvPolynomial.isHomogeneous_monomial _ (mem_finsuppDegEqFinset.mp col.2)
  have hFcoeff : ∀ col : finsuppDegEqFinset (N + 1) w, F.coeff col.1 = v col := fun col ↦ by
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single col (fun col' _ hne ↦ by
      simp [show col'.1 ≠ col.1 from fun h ↦ hne (Subtype.ext h)])
      (fun h ↦ absurd (Finset.mem_univ col) h)]
    simp
  have hFfun : (fun col : finsuppDegEqFinset (N + 1) w ↦ F.coeff col.1) = v := funext hFcoeff
  have hM0_eq : M₀ *ᵥ (fun col ↦ F.coeff col.1) = 0 := hFfun ▸ LinearMap.mem_ker.mp hv0
  have hM1_ne : M₁ *ᵥ (fun col ↦ F.coeff col.1) ≠ 0 := hFfun ▸ LinearMap.mem_ker.not.mp hv1
  have hev_ne : MvPolynomial.eval (a i) F ≠ 0 := fun hev0 ↦ hM1_ne <| by
    ext r
    cases r with
    | none => rw [eval_univTaylorAug_none_mulVec a ⟨F, hFhom⟩, hev0, Pi.zero_apply]
    | some r' => exact congrFun hM0_eq r'
  exact ⟨F, hFhom, hev_ne, (eval_univTaylorWithout_mulVec_eq_zero_iff ha ⟨F, hFhom⟩).mp hM0_eq⟩

private lemma holdsForGeneralPoints_separator_at [Infinite K] {N s m w : ℕ}
    (hlt : (s - 1) * (m + N - 1).choose N < (N + w).choose N) (i : Fin s) :
    HoldsForGeneralPoints K N s (fun a ↦
      (∀ k : Fin s, a k 0 ≠ 0) →
      ∃ F : MvPolynomial (Fin (N + 1)) K, F.IsHomogeneous w ∧
        MvPolynomial.eval (a i) F ≠ 0 ∧
        ∀ j : Fin s, j ≠ i → ∀ hj : a j ≠ 0,
          F ∈ (MvPolynomial.projPointIdeal (pointOfTuple (a j) hj)).toIdeal ^ m) := by
  classical
  -- Step 1: Pick a tuple `q` with `q k 0 ≠ 0` maximizing the rank of `univTaylorWithoutMatrix`.
  let rankOf : (Fin s → Fin (N + 1) → K) → ℕ := fun a ↦
    ((univTaylorWithoutMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry a))).rank
  let S : Set ℕ := {r : ℕ | ∃ a : Fin s → Fin (N + 1) → K,
    (∀ k : Fin s, a k 0 ≠ 0) ∧ rankOf a = r}
  have hSne : S.Nonempty :=
    ⟨rankOf (fun _ ↦ Pi.single 0 1), fun _ ↦ Pi.single 0 1, fun _ ↦ by simp, rfl⟩
  have hSbdd : BddAbove S := ⟨Fintype.card (finsuppDegEqFinset (N + 1) w), by
    rintro _ ⟨a, _, rfl⟩
    exact Matrix.rank_le_card_width _⟩
  let rMax : ℕ := sSup S
  obtain ⟨q, hq0, hq_rank⟩ := Nat.sSup_mem hSne hSbdd
  have hq_nz : IsNonzeroCoordTuple q :=
    isNonzeroCoordTuple_iff.mpr fun k h0 ↦ hq0 k (congrFun h0 0)
  -- Step 2: Construct a degree-`w` form `G` vanishing to order `≥ m` at all `[q j]` (`j ≠ i`).
  have hcard_ne : Fintype.card {j : Fin s // j ≠ i} = s - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      show Fintype.card {j : Fin s // j = i} = 1 from Fintype.card_unique]
  let eWithout : Fin (s - 1) ≃ {j : Fin s // j ≠ i} := (Fintype.equivFinOfCardEq hcard_ne).symm
  let q' : Fin (s - 1) → Fin (N + 1) → K := fun k ↦ q (eWithout k).1
  have hlt' : (s - 1) * (N + m - 1).choose N < (N + w).choose N := by rwa [add_comm m N] at hlt
  have hinit_le : ((pointSetIdeal q').minimalSymbolicPow m).initialDegree
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) ≤ w :=
    initialDegree_minimalSymbolicPow_le_of_lt_choose q' hlt'
  have hne_bot : (pointSetIdeal q').minimalSymbolicPow m ≠ ⊥ := by
    by_contra hbot
    have hcase : 1 ≤ N ∨ s - 1 = 0 ∨ m = 0 := by
      by_contra! h
      obtain ⟨hN0, _, _⟩ := h
      have hNzero : N = 0 := by omega
      subst hNzero
      simp at hlt'
      omega
    rcases hcase with hN1 | hs0 | hm0
    · exact minimalSymbolicPow_pointSetIdeal_ne_bot hN1 q' m hbot
    · have hempty : pointSetOfTuple q' = ∅ := by
        ext P
        simp only [mem_pointSetOfTuple_iff, Finset.notMem_empty, iff_false, not_exists]
        exact fun k ↦ absurd k.2 (by omega)
      rw [pointSetIdeal_def, hempty, Finset.coe_empty, MvPolynomial.projPointsIdeal_empty,
        HomogeneousIdeal.toIdeal_top, Ideal.minimalSymbolicPow_top] at hbot
      exact top_ne_bot hbot
    · rw [hm0, Ideal.minimalSymbolicPow_zero] at hbot
      exact top_ne_bot hbot
  obtain ⟨g, hgI, hg0, hghom⟩ := Ideal.exists_mem_isHomogeneous_initialDegree
    (isHomogeneous_minimalSymbolicPow_pointSetIdeal q' m) hne_bot
  let d0 := (((pointSetIdeal q').minimalSymbolicPow m).initialDegree
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat
  let G : MvPolynomial (Fin (N + 1)) K := (MvPolynomial.X 0) ^ (w - d0) * g
  have hGmem : G ∈ (pointSetIdeal q').minimalSymbolicPow m := Ideal.mul_mem_left _ _ hgI
  have hGhom : G.IsHomogeneous w := by
    have hX : ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 1)) K) ^ (w - d0)).IsHomogeneous
        (w - d0) := by
      simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin (N + 1))).pow (w - d0)
    have hmul := hX.mul hghom
    rwa [Nat.sub_add_cancel (ENat.toNat_le_of_le_natCast hinit_le)] at hmul
  have hG_at_j : ∀ j : Fin s, j ≠ i →
      G ∈ (MvPolynomial.projPointIdeal
        (pointOfTuple (q j) (isNonzeroCoordTuple_iff.mp hq_nz j))).toIdeal ^ m := fun j hji ↦ by
    let k := eWithout.symm ⟨j, hji⟩
    have hqk : q' k = q j := by simp [q', k]
    have hqj_nz := isNonzeroCoordTuple_iff.mp hq_nz j
    have hPmem : pointOfTuple (q j) hqj_nz ∈ pointSetOfTuple q' :=
      mem_pointSetOfTuple_iff.mpr ⟨k, hqk.symm ▸ hqj_nz, by simp only [pointOfTuple_def, hqk]⟩
    rw [pointSetIdeal_def, MvPolynomial.minimalSymbolicPow_projPointsIdeal,
      Ideal.mem_iInf] at hGmem
    exact (Ideal.mem_iInf.mp (hGmem (pointOfTuple (q j) hqj_nz))) hPmem
  -- Step 3: Replace `q i` with a point `p` where `p 0 ≠ 0` and `G(p) ≠ 0`, increasing the rank.
  let emb : Fin (N + 1) → Fin 1 × Fin (N + 1) := fun j ↦ (0, j)
  have hemb : Function.Injective emb := fun _ _ h ↦ congrArg Prod.snd h
  have hPne : MvPolynomial.X 0 * G ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 0)
      (mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) hg0)
  have hgen : HoldsForGeneralPoints K N 1
      (fun a₁ ↦ MvPolynomial.eval (a₁ 0) (MvPolynomial.X 0 * G) ≠ 0) :=
    holdsForGeneralPoints_iff.mpr
      ⟨MvPolynomial.rename emb (MvPolynomial.X 0 * G),
        fun h0 ↦ hPne (MvPolynomial.rename_injective emb hemb (by simpa using h0)),
        fun a₁ ha₁ ↦ by rwa [MvPolynomial.eval_rename] at ha₁⟩
  obtain ⟨pTuple, hp⟩ := hgen.exists
  let p : Fin (N + 1) → K := pTuple 0
  rw [map_mul, MvPolynomial.eval_X] at hp
  let b : Fin s → Fin (N + 1) → K := Function.update q i p
  have hb_nz : IsNonzeroCoordTuple b := isNonzeroCoordTuple_iff.mpr fun k h0 ↦ by
    by_cases hki : k = i
    · subst hki; exact left_ne_zero_of_mul hp (by simpa [b] using congrFun h0 0)
    · exact hq0 k (by simpa [b, hki] using congrFun h0 0)
  have hb_rank_without :
      ((univTaylorWithoutMatrix K N s m w i).map
        (MvPolynomial.eval (Function.uncurry b))).rank = rMax := by
    have heq :
        (univTaylorWithoutMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry b)) =
          (univTaylorWithoutMatrix K N s m w i).map
            (MvPolynomial.eval (Function.uncurry q)) := by
      ext row col
      simp only [Matrix.map_apply, univTaylorWithoutMatrix, Matrix.of_apply, eval_univTaylorEntry]
      simp [b, row.1.2]
    rw [heq]
    exact hq_rank
  have hb_rank_lt : rMax <
      ((univTaylorAugMatrix K N s m w i).map (MvPolynomial.eval (Function.uncurry b))).rank := by
    rw [← hb_rank_without, rank_without_lt_aug_iff_exists_ker b]
    refine ⟨fun col : finsuppDegEqFinset (N + 1) w ↦ G.coeff col.1, ?_, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      refine (eval_univTaylorWithout_mulVec_eq_zero_iff hb_nz ⟨G, hGhom⟩).mpr fun j hji ↦ ?_
      have hpt : pointOfTuple (b j) (isNonzeroCoordTuple_iff.mp hb_nz j) =
          pointOfTuple (q j) (isNonzeroCoordTuple_iff.mp hq_nz j) := by
        simp only [pointOfTuple_def, show b j = q j by simp [b, hji]]
      rw [hpt]
      exact hG_at_j j hji
    · intro hmem
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
      have hnone := congrFun hmem none
      rw [eval_univTaylorAug_none_mulVec b ⟨G, hGhom⟩, show b i = p by simp [b]] at hnone
      exact right_ne_zero_of_mul hp hnone
  -- Step 4: Extract an `(rMax + 1)`-minor of `univTaylorAugMatrix` nonvanishing at `b`.
  obtain ⟨r, c, hdet⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (Nat.succ_le_of_lt hb_rank_lt)
  let Δ : MvPolynomial (Fin s × Fin (N + 1)) K :=
    ((univTaylorAugMatrix K N s m w i).submatrix r c).det
  have hΔb : MvPolynomial.eval (Function.uncurry b) Δ ≠ 0 := by
    simpa only [Δ, RingHom.map_det_submatrix] using hdet
  refine holdsForGeneralPoints_iff.mpr
    ⟨Δ, fun h0 ↦ hΔb (by rw [h0, map_zero]), fun a haΔ ha0 ↦ ?_⟩
  have ha_nz : IsNonzeroCoordTuple a :=
    isNonzeroCoordTuple_iff.mpr fun k h0 ↦ ha0 k (congrFun h0 0)
  have hrank_w_le : ((univTaylorWithoutMatrix K N s m w i).map
      (MvPolynomial.eval (Function.uncurry a))).rank ≤ rMax := le_csSup hSbdd ⟨a, ha0, rfl⟩
  have hrank_aug_ge : rMax + 1 ≤ ((univTaylorAugMatrix K N s m w i).map
      (MvPolynomial.eval (Function.uncurry a))).rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨r, c, by simpa only [Δ, RingHom.map_det_submatrix] using haΔ⟩
  obtain ⟨F, hFhom, hFev, hFj⟩ :=
    exists_separator_of_rank_lt (i := i) (m := m) (w := w) ha_nz (by omega)
  exact ⟨F, hFhom, hFev, fun j hji _ ↦ hFj j hji⟩

private lemma holdsForGeneralPoints_separators [Infinite K] {N s m w : ℕ}
    (hlt : (s - 1) * (m + N - 1).choose N < (N + w).choose N) :
    HoldsForGeneralPoints K N s (fun a ↦
      (∀ i : Fin s, a i 0 ≠ 0) ∧
      ∀ i : Fin s, ∃ F : MvPolynomial (Fin (N + 1)) K, F.IsHomogeneous w ∧
        MvPolynomial.eval (a i) F ≠ 0 ∧
        ∀ j : Fin s, j ≠ i → ∀ hj : a j ≠ 0,
          F ∈ (MvPolynomial.projPointIdeal (pointOfTuple (a j) hj)).toIdeal ^ m) := by
  classical
  have hcoord : HoldsForGeneralPoints K N s (fun a ↦ ∀ i : Fin s, a i 0 ≠ 0) :=
    holdsForGeneralPoints_iff.mpr ⟨∏ i : Fin s, MvPolynomial.X (i, (0 : Fin (N + 1))),
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _, fun a ha i ↦ by
        simp only [map_prod, MvPolynomial.eval_X, Function.uncurry_apply_pair] at ha
        exact (Finset.prod_ne_zero_iff.mp ha) i (Finset.mem_univ i)⟩
  have hall : ∀ (T : Finset (Fin s)), HoldsForGeneralPoints K N s (fun a ↦
      (∀ k : Fin s, a k 0 ≠ 0) →
      ∀ i ∈ T, ∃ F : MvPolynomial (Fin (N + 1)) K, F.IsHomogeneous w ∧
        MvPolynomial.eval (a i) F ≠ 0 ∧
        ∀ j : Fin s, j ≠ i → ∀ hj : a j ≠ 0,
          F ∈ (MvPolynomial.projPointIdeal (pointOfTuple (a j) hj)).toIdeal ^ m) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      exact holdsForGeneralPoints_iff.mpr
        ⟨1, one_ne_zero, fun _ _ _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert i T' _ ih =>
      refine ((holdsForGeneralPoints_separator_at (K := K) hlt i).and ih).mono
        fun a ⟨h1, h2⟩ ha0 k hk ↦ ?_
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact h1 ha0
      · exact h2 ha0 k hk'
  exact (hcoord.and (hall Finset.univ)).mono fun _ ⟨ha0, hsep⟩ ↦
    ⟨ha0, fun i ↦ hsep ha0 i (Finset.mem_univ i)⟩

private lemma erase_zero_mapDomain_succAbove {N d : ℕ} (α : Fin N →₀ ℕ) :
    ((α.mapDomain (0 : Fin (N + 1)).succAbove +
      Finsupp.single (0 : Fin (N + 1)) (d - α.degree)).erase 0).degree = α.degree := by
  rw [Finsupp.erase_add, Finsupp.erase_single, add_zero]
  have h0eq : (α.mapDomain (0 : Fin (N + 1)).succAbove).erase 0 =
      α.mapDomain (0 : Fin (N + 1)).succAbove := by
    ext j
    by_cases hj : j = 0
    · subst hj
      rw [Finsupp.erase_same]
      exact (Finsupp.mapDomain_of_notMem_range α 0 fun ⟨r, hr⟩ ↦ Fin.succAbove_ne 0 r hr).symm
    · exact Finsupp.erase_ne hj
  rw [h0eq, Finsupp.degree_mapDomain]

private lemma affineCoordShiftInv_eq_sum_monomial {N : ℕ} (v : Fin (N + 1) → K)
    (p : MvPolynomial (Fin (N + 1)) K) :
    affineCoordShiftInv 0 v p =
      ∑ u : p.support, MvPolynomial.C (p.coeff u.1) *
        affineCoordShiftInv 0 v (MvPolynomial.monomial u.1 1) := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [← Finset.sum_coe_sort p.support fun u ↦
    affineCoordShiftInv 0 v (MvPolynomial.monomial u (p.coeff u))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_one (p.coeff u.1), ← MvPolynomial.C_mul_monomial, mul_one, map_mul]
  congr 1
  exact AlgHom.commutes (affineCoordShiftInv 0 v) (p.coeff u.1)

private lemma exists_monomial_interp_of_normalized_separator {N s m w e : ℕ}
    (a : Fin s → Fin (N + 1) → K) (ha0 : ∀ k : Fin s, a k 0 ≠ 0) (he : m + w ≤ e + 1) (i : Fin s)
    {F : MvPolynomial (Fin (N + 1)) K} (hFhom : F.IsHomogeneous w)
    (hFv : MvPolynomial.eval ((a i 0)⁻¹ • a i) F = 1)
    (hFvan : ∀ j : Fin s, j ≠ i →
      F ∈ (MvPolynomial.projPointIdeal
        (pointOfTuple (a j) (fun h ↦ ha0 j (congrFun h 0)))).toIdeal ^ m) :
    ∀ (k : ℕ) (γ : Fin (N + 1) →₀ ℕ),
      γ.degree = e → m ≤ (γ.erase 0).degree + k →
      ∃ H : MvPolynomial (Fin (N + 1)) K, H.IsHomogeneous e ∧
        H - affineCoordShiftInv 0 ((a i 0)⁻¹ • a i) (MvPolynomial.monomial γ 1) ∈
          (MvPolynomial.projPointIdeal
            (pointOfTuple (a i) (fun h ↦ ha0 i (congrFun h 0)))).toIdeal ^ m ∧
        ∀ j : Fin s, j ≠ i →
          H ∈ (MvPolynomial.projPointIdeal
            (pointOfTuple (a j) (fun h ↦ ha0 j (congrFun h 0)))).toIdeal ^ m := by
  classical
  have ha_nz : ∀ k : Fin s, a k ≠ 0 := fun k h0 ↦ ha0 k (congrFun h0 0)
  let v : Fin (N + 1) → K := (a i 0)⁻¹ • a i
  have hv₀ : v 0 = 1 := by simp [v, inv_mul_cancel₀ (ha0 i)]
  let 𝔭_i : Ideal (MvPolynomial (Fin (N + 1)) K) :=
    (MvPolynomial.projPointIdeal (pointOfTuple (a i) (ha_nz i))).toIdeal
  have hcoordInv_mem : ∀ {p : MvPolynomial (Fin (N + 1)) K} {d : ℕ}, p.IsHomogeneous d →
      (∀ γ ∈ p.support, m ≤ (γ.erase 0).degree) → affineCoordShiftInv 0 v p ∈ 𝔭_i ^ m := by
    intro p d hp hsupp
    refine mem_projPointIdeal_pow_of_affineCoordShift_coeff_zero (j₀ := 0) (ha0 i)
      (isHomogeneous_affineCoordShiftInv 0 v hp) fun α hα ↦ ?_
    rw [affineCoordShift_comp_inv]
    by_contra hne
    have hmem := hsupp _ (MvPolynomial.mem_support_iff.mpr hne)
    rw [erase_zero_mapDomain_succAbove] at hmem
    omega
  have htriv : ∀ {γ : Fin (N + 1) →₀ ℕ}, γ.degree = e → m ≤ (γ.erase 0).degree →
      ∃ H : MvPolynomial (Fin (N + 1)) K, H.IsHomogeneous e ∧
        H - affineCoordShiftInv 0 v (MvPolynomial.monomial γ 1) ∈ 𝔭_i ^ m ∧
        ∀ j : Fin s, j ≠ i →
          H ∈ (MvPolynomial.projPointIdeal (pointOfTuple (a j) (ha_nz j))).toIdeal ^ m := by
    intro γ hγdeg hge
    refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ e, ?_, fun _ _ ↦ Ideal.zero_mem _⟩
    rw [zero_sub]
    refine (𝔭_i ^ m).neg_mem
      (hcoordInv_mem (MvPolynomial.isHomogeneous_monomial 1 hγdeg) fun u hu ↦ ?_)
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hu
    subst hu
    exact hge
  let F' : MvPolynomial (Fin (N + 1)) K := affineCoordShift 0 v F
  have hF'hom : F'.IsHomogeneous w := isHomogeneous_affineCoordShift 0 v hFhom
  have hF'lead : F'.coeff (Finsupp.single 0 w) = 1 := by
    rw [hF'hom.coeff_single_eq_eval 0]
    have hcomp : (MvPolynomial.eval (Pi.single 0 1)).comp (affineCoordShift 0 v).toRingHom =
        MvPolynomial.eval v := MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun j ↦ by
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        affineCoordShift_X, MvPolynomial.eval_X]
      split_ifs with hj0
      · subst hj0; simp [hv₀]
      · simp [hj0]
    simpa [F'] using (RingHom.congr_fun hcomp F).trans hFv
  intro k
  induction k with
  | zero =>
    intro γ hγdeg hγer
    exact htriv hγdeg (by omega)
  | succ k ih =>
    intro γ hγdeg hγer
    by_cases hge : m ≤ (γ.erase 0).degree
    · exact htriv hγdeg hge
    · have hsum := degree_single_add_erase_tv 0 γ
      have hγ0_ge : w ≤ γ 0 := by omega
      let γ' : Fin (N + 1) →₀ ℕ := Finsupp.single 0 (γ 0 - w) + γ.erase 0
      have hγ'_add : γ' + Finsupp.single 0 w = γ := by
        ext j
        by_cases hj0 : j = 0
        · subst hj0
          simp only [γ', Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.erase_same, add_zero]
          omega
        · simp [γ', hj0]
      have hγ'_deg : γ'.degree = e - w := by
        have h1 := congrArg Finsupp.degree hγ'_add
        rw [map_add, Finsupp.degree_single, hγdeg] at h1
        omega
      let Q : MvPolynomial (Fin (N + 1)) K :=
        affineCoordShiftInv 0 v (MvPolynomial.monomial γ' 1) * F
      have hQhom : Q.IsHomogeneous e := by
        have h1 := (isHomogeneous_affineCoordShiftInv 0 v
          (MvPolynomial.isHomogeneous_monomial (1 : K) hγ'_deg)).mul hFhom
        rwa [Nat.sub_add_cancel (by omega : w ≤ e)] at h1
      let R : MvPolynomial (Fin (N + 1)) K :=
        MvPolynomial.monomial γ' 1 * (F' - MvPolynomial.monomial (Finsupp.single 0 w) 1)
      have hRQ : affineCoordShiftInv 0 v R =
          Q - affineCoordShiftInv 0 v (MvPolynomial.monomial γ 1) := by
        simp only [R, Q, F', map_mul, map_sub, affineCoordShiftInv_comp_fwd, mul_sub]
        congr 1
        rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one, hγ'_add]
      have hF'sub_hom : (F' - MvPolynomial.monomial (Finsupp.single 0 w) 1).IsHomogeneous w :=
        hF'hom.sub (MvPolynomial.isHomogeneous_monomial 1 (Finsupp.degree_single 0 w))
      have hRhom : R.IsHomogeneous e := by
        have hmul := (MvPolynomial.isHomogeneous_monomial (1 : K) hγ'_deg).mul hF'sub_hom
        rwa [Nat.sub_add_cancel (by omega : w ≤ e)] at hmul
      have hRsupp : ∀ u ∈ R.support, u.degree = e ∧ m ≤ (u.erase 0).degree + k := fun u hu ↦ by
        refine ⟨degree_of_mem_support_isHomogeneous hRhom hu, ?_⟩
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hu₁
        subst hu₁
        have hu₂_ne : u₂ ≠ Finsupp.single 0 w := fun heq ↦ by
          subst heq
          have hc := MvPolynomial.mem_support_iff.mp hu₂
          rw [MvPolynomial.coeff_sub, hF'lead, MvPolynomial.coeff_monomial, ite_eq_left rfl,
            sub_self] at hc
          exact hc rfl
        have hu₂_deg : u₂.degree = w := degree_of_mem_support_isHomogeneous hF'sub_hom hu₂
        have hu₂_er_pos : 1 ≤ (u₂.erase 0).degree := by
          by_contra! h0
          have her_deg : (u₂.erase 0).degree = 0 := by omega
          have her0 : u₂.erase 0 = 0 := by
            rw [Finsupp.degree_apply, Finset.sum_eq_zero_iff] at her_deg
            ext j
            by_cases hj : j ∈ (u₂.erase 0).support
            · exact her_deg j hj
            · exact Finsupp.notMem_support_iff.mp hj
          have hu₂_s : u₂ = Finsupp.single 0 (u₂ 0) := by
            simpa [her0] using (Finsupp.single_add_erase 0 u₂).symm
          have hu₂_0 : u₂ 0 = w := by
            rw [hu₂_s, Finsupp.degree_single] at hu₂_deg
            exact hu₂_deg
          exact hu₂_ne (hu₂_0 ▸ hu₂_s)
        have her_γ' : (γ'.erase 0).degree = (γ.erase 0).degree := by
          rw [Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.erase_idem]
        rw [Finsupp.erase_add, map_add, her_γ']
        omega
      choose Hu hHu_hom hHu_pi hHu_pj using fun u : R.support ↦
        ih u.1 (hRsupp u.1 u.2).1 (hRsupp u.1 u.2).2
      let Hrem : MvPolynomial (Fin (N + 1)) K :=
        ∑ u : R.support, MvPolynomial.C (R.coeff u.1) * Hu u
      refine ⟨Q - Hrem, hQhom.sub (MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ ↦
          (hHu_hom u).C_mul _), ?_, fun j hji ↦
          Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hFvan j hji))
            (Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (hHu_pj u j hji))⟩
      have hdiff : (Q - Hrem) - affineCoordShiftInv 0 v (MvPolynomial.monomial γ 1) =
          -(∑ u : R.support, MvPolynomial.C (R.coeff u.1) *
            (Hu u - affineCoordShiftInv 0 v (MvPolynomial.monomial u.1 1))) := by
        simp only [Hrem, mul_sub, Finset.sum_sub_distrib,
          ← affineCoordShiftInv_eq_sum_monomial v R, hRQ]
        ring
      rw [hdiff]
      exact (𝔭_i ^ m).neg_mem (Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (hHu_pi u))

private lemma exists_interp_of_separators {N s m w : ℕ} (a : Fin s → Fin (N + 1) → K)
    (ha0 : ∀ i : Fin s, a i 0 ≠ 0)
    (hsep : ∀ i : Fin s, ∃ F : MvPolynomial (Fin (N + 1)) K, F.IsHomogeneous w ∧
      MvPolynomial.eval (a i) F ≠ 0 ∧
      ∀ j : Fin s, j ≠ i → ∀ hj : a j ≠ 0,
        F ∈ (MvPolynomial.projPointIdeal (pointOfTuple (a j) hj)).toIdeal ^ m) :
    ∀ {e : ℕ}, m + w ≤ e + 1 →
      ∀ (i : Fin s) (g : MvPolynomial (Fin (N + 1)) K), g.IsHomogeneous e →
        ∃ H : MvPolynomial (Fin (N + 1)) K, H.IsHomogeneous e ∧
          H - g ∈ (MvPolynomial.projPointIdeal
            (pointOfTuple (a i) (fun h ↦ ha0 i (congrFun h 0)))).toIdeal ^ m ∧
          ∀ j : Fin s, j ≠ i →
            H ∈ (MvPolynomial.projPointIdeal
              (pointOfTuple (a j) (fun h ↦ ha0 j (congrFun h 0)))).toIdeal ^ m := by
  classical
  have ha_nz : ∀ k : Fin s, a k ≠ 0 := fun k h0 ↦ ha0 k (congrFun h0 0)
  intro e he i g hghom
  obtain ⟨F₀, hF₀hom, hF₀ev, hF₀van⟩ := hsep i
  let v : Fin (N + 1) → K := (a i 0)⁻¹ • a i
  have hF₀v : MvPolynomial.eval v F₀ ≠ 0 := by
    rw [show v = (a i 0)⁻¹ • a i from rfl, hF₀hom.eval_smul (a i 0)⁻¹ (a i)]
    exact mul_ne_zero (pow_ne_zero w (inv_ne_zero (ha0 i))) hF₀ev
  let F : MvPolynomial (Fin (N + 1)) K := MvPolynomial.C (MvPolynomial.eval v F₀)⁻¹ * F₀
  have hFhom : F.IsHomogeneous w := hF₀hom.C_mul _
  have hFv : MvPolynomial.eval v F = 1 := by simp [F, inv_mul_cancel₀ hF₀v]
  have hFvan : ∀ j : Fin s, j ≠ i →
      F ∈ (MvPolynomial.projPointIdeal (pointOfTuple (a j) (ha_nz j))).toIdeal ^ m :=
    fun j hji ↦ Ideal.mul_mem_left _ _ (hF₀van j hji (ha_nz j))
  let g' : MvPolynomial (Fin (N + 1)) K := affineCoordShift 0 v g
  have hg'hom : g'.IsHomogeneous e := isHomogeneous_affineCoordShift 0 v hghom
  choose Hγ hHγ_hom hHγ_pi hHγ_pj using fun γ : g'.support ↦
    exists_monomial_interp_of_normalized_separator a ha0 he i hFhom hFv hFvan m γ.1
      (degree_of_mem_support_isHomogeneous hg'hom γ.2) (Nat.le_add_left m _)
  refine ⟨∑ γ : g'.support, MvPolynomial.C (g'.coeff γ.1) * Hγ γ,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun γ _ ↦ (hHγ_hom γ).C_mul _, ?_,
    fun j hji ↦ Ideal.sum_mem _ fun γ _ ↦ Ideal.mul_mem_left _ _ (hHγ_pj γ j hji)⟩
  have hdiff : (∑ γ : g'.support, MvPolynomial.C (g'.coeff γ.1) * Hγ γ) - g =
      ∑ γ : g'.support, MvPolynomial.C (g'.coeff γ.1) *
        (Hγ γ - affineCoordShiftInv 0 v (MvPolynomial.monomial γ.1 1)) := by
    have hg_sum : g = ∑ γ : g'.support, MvPolynomial.C (g'.coeff γ.1) *
        affineCoordShiftInv 0 v (MvPolynomial.monomial γ.1 1) := by
      rw [← affineCoordShiftInv_comp_fwd 0 v g]
      exact affineCoordShiftInv_eq_sum_monomial v g'
    conv_lhs => rw [hg_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff]
  exact Ideal.sum_mem _ fun γ _ ↦ Ideal.mul_mem_left _ _ (hHγ_pi γ)

private lemma mem_sup_span_X_zero_of_separators {N s m w : ℕ} (a : Fin s → Fin (N + 1) → K)
    (hm : 1 ≤ m) (ha0 : ∀ i : Fin s, a i 0 ≠ 0)
    (hsep : ∀ i : Fin s, ∃ F : MvPolynomial (Fin (N + 1)) K, F.IsHomogeneous w ∧
      MvPolynomial.eval (a i) F ≠ 0 ∧
      ∀ j : Fin s, j ≠ i → ∀ hj : a j ≠ 0,
        F ∈ (MvPolynomial.projPointIdeal (pointOfTuple (a j) hj)).toIdeal ^ m)
    {d : ℕ} (hd : m + w ≤ d) {G : MvPolynomial (Fin (N + 1)) K} (hG : G.IsHomogeneous d) :
    G ∈ (pointSetIdeal a).minimalSymbolicPow m ⊔
      Ideal.span {MvPolynomial.X (0 : Fin (N + 1))} := by
  classical
  have ha_nz : ∀ k : Fin s, a k ≠ 0 := fun k h0 ↦ ha0 k (congrFun h0 0)
  have hlocal : ∀ i : Fin s, ∃ Q : MvPolynomial (Fin (N + 1)) K, Q.IsHomogeneous (d - 1) ∧
      G - MvPolynomial.X 0 * Q ∈
        (MvPolynomial.projPointIdeal (pointOfTuple (a i) (ha_nz i))).toIdeal ^ m := fun i ↦ by
    let v : Fin (N + 1) → K := (a i 0)⁻¹ • a i
    let G' : MvPolynomial (Fin (N + 1)) K := affineCoordShift 0 v G
    have hG'hom : G'.IsHomogeneous d := isHomogeneous_affineCoordShift 0 v hG
    let S_low := G'.support.filter fun γ ↦ (γ.erase 0).degree < m
    let Q' : MvPolynomial (Fin (N + 1)) K :=
      ∑ γ ∈ S_low, MvPolynomial.monomial (Finsupp.single 0 (γ 0 - 1) + γ.erase 0) (G'.coeff γ)
    have hlow_zero : ∀ γ ∈ S_low, 1 ≤ γ 0 ∧ γ.degree = d := fun γ hγ ↦ by
      have hγlt := (Finset.mem_filter.mp hγ).2
      have hγdeg := degree_of_mem_support_isHomogeneous hG'hom (Finset.mem_filter.mp hγ).1
      have hsum := degree_single_add_erase_tv 0 γ
      exact ⟨by omega, hγdeg⟩
    have hQ'hom : Q'.IsHomogeneous (d - 1) := MvPolynomial.IsHomogeneous.sum _ _ _ fun γ hγ ↦ by
      obtain ⟨hγ0, hγdeg⟩ := hlow_zero γ hγ
      have hsum := degree_single_add_erase_tv 0 γ
      refine MvPolynomial.isHomogeneous_monomial _ ?_
      rw [map_add, Finsupp.degree_single]
      omega
    have hXQ' : MvPolynomial.X 0 * Q' = ∑ γ ∈ S_low, MvPolynomial.monomial γ (G'.coeff γ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      obtain ⟨hγ0, _⟩ := hlow_zero γ hγ
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun e ↦ MvPolynomial.monomial e (G'.coeff γ)) ?_
      ext j
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.erase_same, add_zero]
        omega
      · simp [hj0]
    refine ⟨affineCoordShiftInv 0 v Q', isHomogeneous_affineCoordShiftInv 0 v hQ'hom, ?_⟩
    have hdiff_hom : (G - MvPolynomial.X 0 * affineCoordShiftInv 0 v Q').IsHomogeneous d := by
      have h1 := (MvPolynomial.isHomogeneous_X K (0 : Fin (N + 1))).mul
        (isHomogeneous_affineCoordShiftInv 0 v hQ'hom)
      rw [show 1 + (d - 1) = d by omega] at h1
      exact hG.sub h1
    refine mem_projPointIdeal_pow_of_affineCoordShift_coeff_zero (j₀ := 0) (ha0 i) hdiff_hom
      fun α hα ↦ ?_
    rw [map_sub, map_mul, show affineCoordShift 0 v (MvPolynomial.X 0) = MvPolynomial.X 0 by
      simp [affineCoordShift_X], affineCoordShift_comp_inv, hXQ']
    set β : Fin (N + 1) →₀ ℕ :=
      α.mapDomain (0 : Fin (N + 1)).succAbove + Finsupp.single 0 (d - α.degree)
    have hβer : (β.erase 0).degree = α.degree := erase_zero_mapDomain_succAbove α
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
    by_cases hβs : β ∈ G'.support
    · have hβlow : β ∈ S_low := Finset.mem_filter.mpr ⟨hβs, hβer.symm ▸ hα⟩
      rw [Finset.sum_eq_single β (fun _ _ hne ↦ by simp [MvPolynomial.coeff_monomial, hne])
        (fun hnot ↦ absurd hβlow hnot), MvPolynomial.coeff_monomial, ite_eq_left rfl, sub_self]
    · rw [MvPolynomial.notMem_support_iff.mp hβs, Finset.sum_eq_zero fun γ hγ ↦ by
        rw [MvPolynomial.coeff_monomial]
        have hne : γ ≠ β := fun heq ↦ hβs (heq ▸ (Finset.mem_filter.mp hγ).1)
        simp [hne], sub_self]
  choose Q hQhom hQmod using hlocal
  choose H _ hHpi hHpj using fun i : Fin s ↦
    exists_interp_of_separators a ha0 hsep (by omega : m + w ≤ (d - 1) + 1) i (Q i) (hQhom i)
  let Qtotal : MvPolynomial (Fin (N + 1)) K := ∑ i : Fin s, H i
  have hmemJ : G - MvPolynomial.X 0 * Qtotal ∈ (pointSetIdeal a).minimalSymbolicPow m := by
    rw [pointSetIdeal_def, MvPolynomial.minimalSymbolicPow_projPointsIdeal, Ideal.mem_iInf]
    intro P
    rw [Ideal.mem_iInf]
    intro hP
    obtain ⟨i, _, rfl⟩ := mem_pointSetOfTuple_iff.mp hP
    have hsplit : G - MvPolynomial.X 0 * Qtotal =
        (G - MvPolynomial.X 0 * Q i) - MvPolynomial.X 0 * (H i - Q i) -
          MvPolynomial.X 0 * (∑ j ∈ Finset.univ.erase i, H j) := by
      simp only [Qtotal, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [hsplit]
    refine Ideal.sub_mem _ (Ideal.sub_mem _ (hQmod i) (Ideal.mul_mem_left _ _ (hHpi i)))
      (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j hj ↦
        hHpj j i (Finset.ne_of_mem_erase hj).symm))
  rw [show G = (G - MvPolynomial.X 0 * Qtotal) + MvPolynomial.X 0 * Qtotal by ring]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hmemJ)
    (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

private lemma minimalSymbolicPow_pointSetIdeal_ne_top {N s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    {a : Fin s → Fin (N + 1) → K} (ha0 : ∀ i : Fin s, a i 0 ≠ 0) :
    (pointSetIdeal a).minimalSymbolicPow m ≠ ⊤ := fun htop ↦ by
  have ha_nz : ∀ k : Fin s, a k ≠ 0 := fun k h0 ↦ ha0 k (congrFun h0 0)
  have h1J : (1 : MvPolynomial (Fin (N + 1)) K) ∈ (pointSetIdeal a).minimalSymbolicPow m :=
    htop ▸ Submodule.mem_top
  rw [pointSetIdeal_def] at h1J
  have hord := (MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
    (pointSetOfTuple a) (MvPolynomial.isHomogeneous_one _ _) m).mp h1J
    _ (mem_pointSetOfTuple_iff.mpr ⟨⟨0, hs⟩, ha_nz ⟨0, hs⟩, rfl⟩)
  rw [MvPolynomial.orderAt_one] at hord
  have : m ≤ 0 := by exact_mod_cast hord
  omega

private lemma annElemObj_X_zero_eq_zero_of_coord_ne_zero {N s m : ℕ} (hm : 1 ≤ m)
    {a : Fin s → Fin (N + 1) → K} (ha0 : ∀ i : Fin s, a i 0 ≠ 0)
    (hJ : ((pointSetIdeal a).minimalSymbolicPow m).IsHomogeneous
      (TauCeti.mvPolynomialIntegerGrade K (N + 1))) :
    ∀ z : TauCeti.annElemObj (Ideal.quotientObj ((pointSetIdeal a).minimalSymbolicPow m) hJ)
      (MvPolynomial.X 0) (TauCeti.X_mem_mvPolynomialIntegerGrade_one K (N + 1) 0), z = 0 := by
  let J := (pointSetIdeal a).minimalSymbolicPow m
  let x0 : MvPolynomial (Fin (N + 1)) K := MvPolynomial.X 0
  intro z
  refine Subtype.ext ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective z.1
  change z.1 = (0 : MvPolynomial (Fin (N + 1)) K ⧸ J)
  rw [← hf]
  have hxz : x0 • z.1 = 0 := z.2
  rw [← hf, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hxz
  have hxf : x0 * f ∈ (pointSetIdeal a).minimalSymbolicPow m :=
    Ideal.Quotient.eq_zero_iff_mem.mp hxz
  refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
  change f ∈ (pointSetIdeal a).minimalSymbolicPow m
  rw [pointSetIdeal_def, MvPolynomial.minimalSymbolicPow_projPointsIdeal, Ideal.mem_iInf] at hxf ⊢
  intro P
  rw [Ideal.mem_iInf]
  intro hP
  have hmemP := (Ideal.mem_iInf.mp (hxf P)) hP
  have hprim := MvPolynomial.isPrimary_projPointIdeal_pow P (by omega : m ≠ 0)
  rcases (Ideal.isPrimary_iff.mp hprim).2 (mul_comm x0 f ▸ hmemP) with hfP | ⟨k, hxk⟩
  · exact hfP
  · exfalso
    obtain ⟨i, hi, rfl⟩ := mem_pointSetOfTuple_iff.mp hP
    have hpow_hom : (x0 ^ k).IsHomogeneous k := by
      simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin (N + 1))).pow k
    have hord := (MvPolynomial.mem_projPointIdeal_pow_iff_of_isHomogeneous hpow_hom m).mp hxk
    rw [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq hi rfl hpow_hom] at hord
    have hev0 := MvPolynomial.orderAt_pos_iff.mp (lt_of_lt_of_le (by exact_mod_cast hm) hord)
    simp only [x0, map_pow, MvPolynomial.eval_X] at hev0
    exact pow_ne_zero k (ha0 i) hev0

private lemma castelnuovoMumfordReg_quotByElemObj_le_of_piece_eq_bot {N B : ℕ}
    {J : Ideal (MvPolynomial (Fin (N + 1)) K)}
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K (N + 1)))
    (hpiece_bot : ∀ p : ℤ, (p < 0 ∨ (B : ℤ) ≤ p) →
      (TauCeti.quotByElemObj (Ideal.quotientObj J hJ) (MvPolynomial.X 0)
        (TauCeti.X_mem_mvPolynomialIntegerGrade_one K (N + 1) 0)).grading.piece p = ⊥) :
    TauCeti.castelnuovoMumfordReg
        (TauCeti.quotByElemObj (Ideal.quotientObj J hJ) (MvPolynomial.X 0)
          (TauCeti.X_mem_mvPolynomialIntegerGrade_one K (N + 1) 0)) +
        (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      (((B : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  classical
  let M := Ideal.quotientObj J hJ
  let x0 : MvPolynomial (Fin (N + 1)) K := MvPolynomial.X 0
  let hx0_deg := TauCeti.X_mem_mvPolynomialIntegerGrade_one K (N + 1) 0
  let Q := TauCeti.quotByElemObj M x0 hx0_deg
  have hQ_fin_K : Module.Finite K Q := by
    let S : Finset ℤ := (Finset.range B).image (fun k : ℕ ↦ (k : ℤ))
    have hpiece_fin : ∀ p : S, Module.Finite K (Q.grading.piece p.1) := fun p ↦ by
      have hM_fin_p : Module.Finite K (M.grading.piece p.1) := by
        rcases lt_or_ge p.1 0 with hlt | hge
        · have hbot : M.grading.piece p.1 = ⊥ := by
            rw [Submodule.eq_bot_iff]
            intro z hz
            obtain ⟨g, hg, rfl⟩ := (Ideal.mem_quotientObj_piece_iff J hJ).mp hz
            rw [TauCeti.mvPolynomialIntegerGrade_of_neg K (N + 1) hlt] at hg
            rw [show g = 0 from hg, map_zero]
          rw [hbot]
          infer_instance
        · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hge
          have hfinR : Module.Finite K (TauCeti.mvPolynomialIntegerGrade K (N + 1) p.1) := by
            rw [hd, TauCeti.mvPolynomialIntegerGrade_natCast]
            exact Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin (N + 1)) K d)
          let mkP : TauCeti.mvPolynomialIntegerGrade K (N + 1) p.1 →ₗ[K] M.grading.piece p.1 :=
            { toFun := fun g ↦ ⟨Ideal.Quotient.mk J g.1,
                (Ideal.mem_quotientObj_piece_iff J hJ).mpr ⟨g.1, g.2, rfl⟩⟩
              map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
              map_smul' := fun c g ↦ Subtype.ext (by
                change Ideal.Quotient.mk J (c • g.1) = c • Ideal.Quotient.mk J g.1
                exact map_smul (Ideal.Quotient.mkₐ K J) c g.1) }
          exact Module.Finite.of_surjective mkP fun ⟨_, hz⟩ ↦
            let ⟨g, hg, heq⟩ := (Ideal.mem_quotientObj_piece_iff J hJ).mp hz
            ⟨⟨g, hg⟩, Subtype.ext heq⟩
      let qP : M.grading.piece p.1 →ₗ[K] Q.grading.piece p.1 :=
        { toFun := fun z ↦ ⟨Submodule.mkQ _ z.1,
            (TauCeti.mem_quotByElemObj_piece_iff M x0 hx0_deg).mpr ⟨z.1, z.2, rfl⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun c z ↦ Subtype.ext (by
            change Submodule.mkQ _ (c • z.1) = c • Submodule.mkQ _ z.1
            exact ((Submodule.mkQ _).restrictScalars K).map_smul c z.1) }
      exact Module.Finite.of_surjective qP fun ⟨_, hy⟩ ↦
        let ⟨z, hz, heq⟩ := (TauCeti.mem_quotByElemObj_piece_iff M x0 hx0_deg).mp hy
        ⟨⟨z, hz⟩, Subtype.ext heq⟩
    let ψ : (∀ p : S, Q.grading.piece p.1) →ₗ[K] Q :=
      { toFun := fun g ↦ ∑ p : S, (g p : Q)
        map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
    refine Module.Finite.of_surjective ψ fun y ↦
      ⟨fun p ↦ DirectSum.decompose Q.grading.piece y p.1, ?_⟩
    change ∑ p : S, (DirectSum.decompose Q.grading.piece y p.1 : Q) = y
    rw [Finset.sum_coe_sort S fun q ↦ (DirectSum.decompose Q.grading.piece y q : Q)]
    conv_rhs => rw [← DirectSum.sum_support_decompose Q.grading.piece y]
    symm
    refine Finset.sum_subset (fun q hq ↦ ?_) (fun q _ hq ↦ by
      rw [DFinsupp.notMem_support_iff.mp hq]; rfl)
    have hq_ne : Q.grading.piece q ≠ ⊥ := fun hbot ↦ DFinsupp.mem_support_iff.mp hq <|
      Subtype.ext ((Submodule.eq_bot_iff _).mp hbot _ (DirectSum.decompose Q.grading.piece y q).2)
    have hbounds : ¬ (q < 0 ∨ (B : ℤ) ≤ q) := fun h ↦ hq_ne (hpiece_bot q h)
    push Not at hbounds
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hbounds.1
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by exact_mod_cast hbounds.2), rfl⟩
  rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite Q]
  have hsup_le : (Q.grading.finite_piece_ne_bot.toFinset.sup fun d : ℤ ↦ (d : WithBot ℤ)) ≤
      (((B : ℤ) - 1 : ℤ) : WithBot ℤ) := Finset.sup_le fun d hd ↦ by
    have hbounds : ¬ (d < 0 ∨ (B : ℤ) ≤ d) :=
      fun h ↦ Q.grading.finite_piece_ne_bot.mem_toFinset.mp hd (hpiece_bot d h)
    push Not at hbounds
    exact WithBot.coe_le_coe.mpr (by omega)
  refine le_trans ?_ (show ((((B : ℤ) - 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) +
      (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      (((B : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) by
    rw [← WithTop.coe_add, ← WithBot.coe_add, WithTop.coe_le_coe, WithBot.coe_le_coe]; omega)
  cases h : Q.grading.finite_piece_ne_bot.toFinset.sup (fun d : ℤ ↦ (d : WithBot ℤ)) with
  | bot => exact bot_le
  | coe z =>
    rw [h] at hsup_le
    have hz : z ≤ (B : ℤ) - 1 := WithBot.coe_le_coe.mp hsup_le
    change (((z + 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      ((((((B : ℤ) - 1) + 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
    exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by omega))

/-- **Trung–Valla regularity bound for general fat points** (Catalisano, Trung & Valla 1993,
*Proc. Amer. Math. Soc.* 118, 717–724; Trung & Valla 1995, *J. Algebra* 176, Theorem 2.4): over an
algebraically closed field `K`, whenever `1 ≤ N`, `1 ≤ s`, `1 ≤ m`, and
`(s - 1) * (m + N - 1).choose N < (N + w).choose N`, general `s`-tuples `a` in `ℙ^N_K` satisfy
`reg ((pointSetIdeal a).minimalSymbolicPow m) ≤ m + w`. -/
theorem holdsForGeneralPoints_castelnuovoMumfordReg_minimalSymbolicPow_le [IsAlgClosed K]
    {N s m w : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hlt : (s - 1) * (m + N - 1).choose N < (N + w).choose N) :
    HoldsForGeneralPoints K N s (fun a ↦
      ∃ hI : ((pointSetIdeal a).minimalSymbolicPow m).IsHomogeneous
        (TauCeti.mvPolynomialIntegerGrade K (N + 1)),
        Ideal.castelnuovoMumfordReg ((pointSetIdeal a).minimalSymbolicPow m) hI ≤
          ((((m + w : ℕ) : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) := by
  classical
  -- Step 1: Restrict to the Zariski-open locus admitting degree-`w` separators and `a i 0 ≠ 0`.
  refine (holdsForGeneralPoints_separators (K := K) hlt).mono fun a ⟨ha0, hsep⟩ ↦ ?_
  let J : Ideal (MvPolynomial (Fin (N + 1)) K) := (pointSetIdeal a).minimalSymbolicPow m
  let hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K (N + 1)) :=
    isHomogeneous_intGrade_minimalSymbolicPow_pointSetIdeal a m
  refine ⟨hJ, ?_⟩
  -- Step 2: Reduce to `reg (R / J) + 1` and apply quasi-regular hyperplane reduction along `X_0`.
  have hJbot : J ≠ ⊥ := minimalSymbolicPow_pointSetIdeal_ne_bot hN a m
  have hJtop : J ≠ ⊤ := minimalSymbolicPow_pointSetIdeal_ne_top hs hm ha0
  rw [Ideal.castelnuovoMumfordReg_eq_quotient_add_one J hJ hJbot hJtop]
  let M := Ideal.quotientObj J hJ
  have hMfin : Module.Finite (MvPolynomial (Fin (N + 1)) K) M :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ _ J).toLinearMap Ideal.Quotient.mk_surjective
  let x0 : MvPolynomial (Fin (N + 1)) K := MvPolynomial.X 0
  have hx0_deg : x0 ∈ TauCeti.mvPolynomialIntegerGrade K (N + 1) 1 :=
    TauCeti.X_mem_mvPolynomialIntegerGrade_one K (N + 1) 0
  have hann_zero := annElemObj_X_zero_eq_zero_of_coord_ne_zero hm ha0 hJ
  have hqr : TauCeti.IsQuasiRegularElem M x0 hx0_deg := by
    rw [TauCeti.isQuasiRegularElem_iff]
    have : Subsingleton (TauCeti.annElemObj M x0 hx0_deg) := subsingleton_of_forall_eq 0 hann_zero
    infer_instance
  rw [TauCeti.castelnuovoMumfordReg_eq_max_quot_ann_of_isQuasiRegularElem M x0 hx0_deg hqr]
  have hann_reg : TauCeti.castelnuovoMumfordReg (TauCeti.annElemObj M x0 hx0_deg) = ⊥ :=
    TauCeti.castelnuovoMumfordReg_of_isZero ((CategoryTheory.Limits.IsZero.iff_id_eq_zero _).mpr
      (TauCeti.GradedModuleCat.hom_ext (LinearMap.ext fun z ↦ hann_zero z)))
  rw [hann_reg, max_bot_right]
  -- Step 3: Show `(M / X_0 M)_p = ⊥` for `p < 0` and `p ≥ m + w`, and conclude `reg ≤ m + w`.
  refine castelnuovoMumfordReg_quotByElemObj_le_of_piece_eq_bot (B := m + w) hJ fun p hp ↦ ?_
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (TauCeti.mem_quotByElemObj_piece_iff M x0 hx0_deg).mp hy
  obtain ⟨g, hg, rfl⟩ := (Ideal.mem_quotientObj_piece_iff J hJ).mp hz
  refine (Submodule.mem_bot K).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  rcases hp with hneg | hbig
  · rw [TauCeti.mvPolynomialIntegerGrade_of_neg K (N + 1) hneg] at hg
    rw [show g = 0 from hg, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Nat.cast_nonneg _) hbig)
    rw [TauCeti.mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hg
    obtain ⟨u, huJ, v, hvX, huv⟩ := Submodule.mem_sup.mp
      (mem_sup_span_X_zero_of_separators a hm ha0 hsep (by exact_mod_cast hbig) hg)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hvX
    refine ⟨Ideal.Quotient.mk J q, ?_⟩
    change Ideal.Quotient.mk J (x0 * q) = Ideal.Quotient.mk J g
    rw [Ideal.Quotient.eq]
    rw [show x0 * q - g = -u by dsimp only [x0]; rw [← hq, ← huv]; ring]
    exact J.neg_mem huJ

end TrungValla

end Projectivization
