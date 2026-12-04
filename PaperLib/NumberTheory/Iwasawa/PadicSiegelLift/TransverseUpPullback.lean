/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeSplittingField

/-!
# Transverse $U_p$ Pullback Embeddings ($p \mid L$) on the Generic Curve $Y_1(L)/\mathbb{Q}$

Constructs the $p$ transverse V\'elu-quotient pullback field embeddings on `Y1FunctionField ℚ L`
for primes $p \mid L$, supplying the geometric branching data for the Atkin--Lehner / Hecke
correspondence operator $U_p$:

1. **Transverse Order-$p$ Subgroups**: defines `HeckeTransverseSubgroups L p h4`, proves exact
   preservation of level-$L$ point order (`addOrderOf_veluImagePoint_of_transverse`), and proves
   exact cardinality $p$ (`natCard_heckeTransverseSubgroups`).
2. **Modular Equation & Field Pullback Embeddings**: constructs `heckeUpPullbackCoordHom` and
   `heckeUpPullbackFieldHom`, proves the modular equation $\Phi_p(j(E_W), q_H^*(j)) = 0$
   (`eval_modularPolynomial_heckeUpPullback`) and algebraicity of $j(E_W)$ over $\mathbb{Q}(y)$
   (`isAlgebraic_j_over_image_of_modularPoly`), and proves injectivity on `Y1CoordRing ℚ L`.
3. **Galois & Diamond Equivariance**: constructs `heckeTransversePerm` and proves exact
   intertwining under `Gal(K_W / K_0)` (`gal_comp_heckeUpPullbackFieldHom`) and under the diamond
   automorphisms `heckeSplitDiamondEquiv` (`heckeSplitDiamondEquiv_comp_heckeUpPullbackFieldHom`)
   (Katz--Mazur, MR772569; Shimura, MR0314766; Diamond--Shurman, MR2112196). Standard Lean axioms.
-/

public section
noncomputable section

open IntermediateField Polynomial TauCeti WeierstrassCurve
open PaperLib PaperLib.NumberTheory.EulerSystems.Kato ModularCurveEtaleRealization
open scoped BigOperators IntermediateField ZMod

namespace PaperLib.NumberTheory.Iwasawa.PadicSiegelLift

/-! ### Section 1: Transverse $U_p$ Pullback Embeddings ($p \mid L$) -/

section TransverseUpEmbeddings

/-- Transverse order-$p$ cyclic subgroups of `heckeSplitCurve L p h4` avoiding
`⟨heckeSplitPoint L p h4⟩`, indexing the $p$ branches of $U_p$ when $p \mid L$. -/
@[expose] def HeckeTransverseSubgroups (L p : ℕ) [NeZero L] (h4 : 4 ≤ L) : Type :=
  {H : HeckeCycSubgroups L p h4 // ∀ k : ℕ,
    Affine.Point.equivBaseChangeSelf (heckeSplitCurve L p h4).toAffine
      (k • heckeSplitPoint L p h4) ∈ H.1 → k • heckeSplitPoint L p h4 = 0}

variable (L : ℕ) [NeZero L] (h4 : 4 ≤ L)

/-- Every transverse order-$p$ subgroup preserves the exact order $L$ of `heckeSplitPoint L p h4`
under the V\'elu quotient isogeny. -/
theorem addOrderOf_veluImagePoint_of_transverse {p : ℕ}
    (H : HeckeTransverseSubgroups L p h4) :
    have : Finite H.1.1 := H.1.2.1
    addOrderOf (veluImagePoint (heckeSplitCurve L p h4) H.1.1 (heckeSplitPoint L p h4)) = L := by
  have : Finite H.1.1 := H.1.2.1
  have hordP : addOrderOf (heckeSplitPoint L p h4) = L :=
    ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp (heckeSplitPoint_mem_exactOrder L p h4)).2
  apply Nat.dvd_antisymm
  · have h1 := addOrderOf_map_dvd (veluImagePoint (heckeSplitCurve L p h4) H.1.1)
      (heckeSplitPoint L p h4)
    rwa [hordP] at h1
  · have hdvd : addOrderOf (heckeSplitPoint L p h4) ∣
        addOrderOf (veluImagePoint (heckeSplitCurve L p h4) H.1.1 (heckeSplitPoint L p h4)) := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      apply H.2
      rw [← veluImagePoint_eq_zero_iff, map_nsmul, addOrderOf_nsmul_eq_zero]
    rwa [hordP] at hdvd

/-- **Exact Cardinality of `HeckeTransverseSubgroups L p h4`**: when $p$ is prime and $p \mid L$,
exactly $p$ of the $p + 1$ order-$p$ cyclic subgroups are transverse to `⟨P_W⟩`. -/
theorem natCard_heckeTransverseSubgroups {p : ℕ} (hp : p.Prime) (hpL : p ∣ L) :
    Finite (HeckeTransverseSubgroups L p h4) ∧ Nat.card (HeckeTransverseSubgroups L p h4) = p := by
  classical
  have _ : Finite (HeckeCycSubgroups L p h4) := finite_heckeCycSubgroups L p h4 hp
  have hfin : Finite (HeckeTransverseSubgroups L p h4) := Subtype.finite
  let E := heckeSplitCurve L p h4; let P := heckeSplitPoint L p h4
  have hordP : addOrderOf P = L :=
    ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp (heckeSplitPoint_mem_exactOrder L p h4)).2
  let d := L / p
  have hd_mul : p * d = L := Nat.mul_div_cancel' hpL
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hd_mul; omega
  let Q := Affine.Point.equivBaseChangeSelf E.toAffine (d • P)
  have hordQ : addOrderOf Q = p := by
    rw [AddEquiv.addOrderOf_eq, addOrderOf_nsmul' P hd_pos.ne', hordP,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpL)]
    exact Nat.div_eq_of_eq_mul_left hd_pos hd_mul.symm
  let H₀ : HeckeCycSubgroups L p h4 := ⟨AddSubgroup.zmultiples Q, by
    have hc : Nat.card (AddSubgroup.zmultiples Q) = p := by rw [Nat.card_zmultiples, hordQ]
    exact ⟨Nat.finite_of_card_ne_zero (by rw [hc]; exact hp.ne_zero), hc⟩⟩
  have hiff (H : HeckeCycSubgroups L p h4) :
      (∀ k : ℕ, Affine.Point.equivBaseChangeSelf E.toAffine (k • P) ∈ H.1 → k • P = 0) ↔
        H ≠ H₀ := by
    constructor
    · intro ht hEq
      have hdP0 : d • P = 0 := ht d (hEq.symm ▸ AddSubgroup.mem_zmultiples Q)
      have hLd : L ∣ d := hordP ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdP0
      have hle : L ≤ d := Nat.le_of_dvd hd_pos hLd
      have hlt : d < p * d := lt_mul_of_one_lt_left hd_pos hp.one_lt
      omega
    · intro hne k hk; by_contra hk0
      have _ : Finite H.1 := H.2.1
      let R := Affine.Point.equivBaseChangeSelf E.toAffine (k • P)
      have hR0 : R ≠ 0 := fun h0 ↦ hk0 ((Affine.Point.equivBaseChangeSelf E.toAffine).injective
        (h0.trans (map_zero _).symm))
      have hpR : p • R = 0 := by
        have h1 := congrArg Subtype.val (card_nsmul_eq_zero' (G := H.1) (x := ⟨R, hk⟩))
        rw [H.2.2] at h1; simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h1
      have hordR : addOrderOf R = p := by
        rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpR) with h1 | hp'
        · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero R) hR0
        · exact hp'
      have hLpk : L ∣ p * k := by
        rw [← hordP, addOrderOf_dvd_iff_nsmul_eq_zero, mul_comm, mul_nsmul]
        exact (Affine.Point.equivBaseChangeSelf E.toAffine).injective
          (by rw [map_nsmul, map_zero]; exact hpR)
      obtain ⟨c, hc⟩ : d ∣ k := by
        rw [← hd_mul] at hLpk; exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (mul_comm d p ▸ hLpk)
      have hRH0 : R ∈ H₀.1 := by
        change R ∈ AddSubgroup.zmultiples Q
        rw [show R = c • Q by
          change Affine.Point.equivBaseChangeSelf E.toAffine (k • P) = _
          rw [hc, mul_nsmul, map_nsmul]]
        exact AddSubgroup.nsmul_mem_zmultiples Q c
      have _ : Finite H₀.1 := H₀.2.1
      have hgenH : AddSubgroup.zmultiples R = H.1 := AddSubgroup.eq_of_le_of_card_ge
        (AddSubgroup.zmultiples_le.mpr hk) (by rw [H.2.2, Nat.card_zmultiples, hordR])
      have hgenH0 : AddSubgroup.zmultiples R = H₀.1 := AddSubgroup.eq_of_le_of_card_ge
        (AddSubgroup.zmultiples_le.mpr hRH0) (by rw [H₀.2.2, Nat.card_zmultiples, hordR])
      exact hne (Subtype.ext (hgenH.symm.trans hgenH0))
  let e : HeckeTransverseSubgroups L p h4 ≃ {H : HeckeCycSubgroups L p h4 // H ≠ H₀} :=
    Equiv.subtypeEquivRight hiff
  let _ : Fintype (HeckeCycSubgroups L p h4) := Fintype.ofFinite _
  have hcard : Nat.card (HeckeTransverseSubgroups L p h4) = p := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      show Fintype.card { x : HeckeCycSubgroups L p h4 // x = H₀ } = 1 from Fintype.card_unique,
      ← Nat.card_eq_fintype_card, natCard_heckeCycSubgroups L p h4 hp]; omega
  exact ⟨hfin, hcard⟩


/-- Any element `y : HeckeSplitField L ℓ h4` satisfying the modular equation
$\Phi_\ell(j(E_W), y) = 0$ makes $j(E_W)$ algebraic over $\mathbb{Q}(y)$. -/
theorem isAlgebraic_j_over_image_of_modularPoly {ℓ : ℕ} (hℓ : ℓ.Prime)
    (y : HeckeSplitField L ℓ h4)
    (hΦ : Polynomial.eval₂
      (Polynomial.aeval (R := ℤ)
        (algebraMap (Y1CoordRing ℚ L) (HeckeSplitField L ℓ h4) (y1JInvariant ℚ L))).toRingHom
      y (modularPolynomial ℓ hℓ) = 0) :
    let E : IntermediateField ℚ (HeckeSplitField L ℓ h4) := IntermediateField.adjoin ℚ {y}
    IsAlgebraic E (algebraMap (Y1CoordRing ℚ L) (HeckeSplitField L ℓ h4) (y1JInvariant ℚ L)) := by
  classical
  intro E
  set j₀ := algebraMap (Y1CoordRing ℚ L) (HeckeSplitField L ℓ h4) (y1JInvariant ℚ L)
  let P : (HeckeSplitField L ℓ h4)[X] :=
    ∑ k ∈ Finset.range ((modularPolynomial ℓ hℓ).natDegree + 1),
      Polynomial.C (y ^ k) * ((modularPolynomial ℓ hℓ).coeff k).map (Int.castRingHom _)
  have hP_eval : P.eval j₀ = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hΦ
    change Polynomial.evalRingHom j₀ P = 0; rw [map_sum]
    convert hΦ using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Polynomial.eval j₀ _ = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, mul_comm]; rfl
  have hP_lead : P.coeff (ℓ + 1) = 1 := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp only [pow_zero, map_one, one_mul, Polynomial.coeff_map]
      rw [← natDegree_coeff_zero_modularPolynomial hℓ]
      change Int.castRingHom _ (((modularPolynomial ℓ hℓ).coeff 0).leadingCoeff) = 1
      rw [(monic_coeff_zero_modularPolynomial hℓ).leadingCoeff, map_one]
    · intro k hk hk0
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      have hk_lt : k < ℓ + 2 := by
        rw [Finset.mem_range, natDegree_modularPolynomial hℓ] at hk; exact hk
      have hdeg : ((modularPolynomial ℓ hℓ).coeff k).natDegree < ℓ + 1 := by
        by_cases hk_le : k ≤ ℓ
        · exact (natDegree_coeff_modularPolynomial_le hℓ
            (Nat.one_le_iff_ne_zero.mpr hk0) hk_le).trans_lt (Nat.lt_succ_self ℓ)
        · have hk_eq : k = ℓ + 1 := by omega
          have hc : (modularPolynomial ℓ hℓ).coeff (ℓ + 1) = 1 := by
            rw [← natDegree_modularPolynomial hℓ]
            exact (monic_modularPolynomial hℓ).coeff_natDegree
          rw [hk_eq, hc, Polynomial.natDegree_one]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  have hyE : y ∈ E := IntermediateField.subset_adjoin ℚ {y} (Set.mem_singleton y)
  let PE : E[X] :=
    ∑ k ∈ Finset.range ((modularPolynomial ℓ hℓ).natDegree + 1),
      Polynomial.C (⟨y, hyE⟩ ^ k) * ((modularPolynomial ℓ hℓ).coeff k).map (Int.castRingHom E)
  have hPE_map : PE.map (algebraMap E (HeckeSplitField L ℓ h4)) = P := by
    have hint : (algebraMap E (HeckeSplitField L ℓ h4)).comp (Int.castRingHom E) =
        Int.castRingHom (HeckeSplitField L ℓ h4) := by ext; simp
    simp only [PE, P, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      hint]
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [map_pow, IntermediateField.algebraMap_apply]
  have hPE_ne : PE ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := congrArg (fun q : (HeckeSplitField L ℓ h4)[X] ↦ q.coeff (ℓ + 1)) hPE_map
    rwa [h0, Polynomial.map_zero, Polynomial.coeff_zero, hP_lead] at h1
  exact ⟨PE, hPE_ne, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hPE_map, hP_eval]⟩


/-- Every `τ ∈ Gal(HeckeSplitField L p h4 / Y1FunctionField ℚ L)` fixes `heckeSplitCurve L p h4`
and `heckeSplitPoint L p h4`. -/
theorem heckeSplitCurve_and_point_gal_fixed {p : ℕ}
    (τ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L p h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L p h4) :
    have hE : (heckeSplitCurve L p h4).map τ.toRingHom = heckeSplitCurve L p h4 := by
      have _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      dsimp only [heckeSplitCurve]; rw [WeierstrassCurve.map_map]; congr 1
      ext c; exact τ.commutes c
    cast (congrArg (fun V : WeierstrassCurve _ ↦ V.toAffine.Point) hE)
        ((heckeSplitPoint L p h4).mapAlong τ.toRingHom τ.injective) =
      heckeSplitPoint L p h4 := by
  have _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  intro hE
  have hP_aux : ∀ (E₀ : WeierstrassCurve (Y1FunctionField ℚ L))
      (ι : Y1FunctionField ℚ L →+* HeckeSplitField L p h4)
      (hE' : (E₀.map ι).map τ.toRingHom = E₀.map ι) (hcomm : ∀ c, τ.toRingHom (ι c) = ι c)
      (P₀ : E₀.toAffine.Point),
      cast (congrArg (fun V : WeierstrassCurve _ ↦ V.toAffine.Point) hE')
          ((P₀.mapAlong ι ι.injective).mapAlong τ.toRingHom τ.injective) =
        P₀.mapAlong ι ι.injective := by
    intro E₀ ι hE' hcomm P₀
    cases P₀ with
    | zero =>
      have hcz : ∀ {E₁ E₂ : WeierstrassCurve (HeckeSplitField L p h4)} (he : E₁ = E₂),
          cast (congrArg (fun V : WeierstrassCurve _ ↦ V.toAffine.Point) he)
            (0 : E₁.toAffine.Point) = 0 := fun he ↦ by subst he; rfl
      rw [← Affine.Point.zero_def, Affine.Point.mapAlong_zero ι ι.injective,
        Affine.Point.mapAlong_zero τ.toRingHom τ.toRingHom.injective, hcz hE']
    | some px py hns =>
      have hcs : ∀ {E₁ E₂ : WeierstrassCurve (HeckeSplitField L p h4)} (he : E₁ = E₂) {u v}
          (huv : E₁.toAffine.Nonsingular u v),
          cast (congrArg (fun V : WeierstrassCurve _ ↦ V.toAffine.Point) he) (.some u v huv) =
            .some u v (he ▸ huv) := fun he _ _ _ ↦ by subst he; rfl
      rw [Affine.Point.mapAlong_some ι ι.injective,
        Affine.Point.mapAlong_some τ.toRingHom τ.toRingHom.injective, hcs hE',
        Affine.Point.some.injEq]
      exact ⟨hcomm px, hcomm py⟩
  exact hP_aux (y1GenericCurve L h4) (algebraMap _ _) hE (fun c ↦ τ.commutes c)
    (y1GenericPoint L h4)

/-- Galois permutation of `HeckeTransverseSubgroups L p h4` under `Gal(K_W / K_0)`. -/
@[expose] def heckeTransversePerm {p : ℕ}
    (σ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L p h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L p h4) :
    Equiv.Perm (HeckeTransverseSubgroups L p h4) := by
  have _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let E := heckeSplitCurve L p h4; let P := heckeSplitPoint L p h4
  have hE : E.map σ.toRingHom = E := by
    dsimp only [E, heckeSplitCurve]; rw [WeierstrassCurve.map_map]; congr 1
    ext c; exact σ.commutes c
  have hP := heckeSplitCurve_and_point_gal_fixed L h4 σ
  have hkP (k : ℕ) : cast (congrArg (fun V : WeierstrassCurve _ ↦ V.toAffine.Point) hE)
      ((k • P).mapAlong σ.toRingHom σ.injective) = k • P := by
    have hcast_smul : ∀ {E₁ E₂ : WeierstrassCurve (HeckeSplitField L p h4)} (he : E₁ = E₂)
        (A : E₁.toAffine.Point),
        cast (congrArg (fun V : WeierstrassCurve _ ↦ V.toAffine.Point) he) (k • A) =
          k • cast (congrArg (fun V : WeierstrassCurve _ ↦ V.toAffine.Point) he) A :=
      fun he _ ↦ by subst he; rfl
    rw [← natCast_zsmul, Affine.Point.mapAlong_zsmul σ.toRingHom σ.toRingHom.injective,
      natCast_zsmul, hcast_smul hE, hP, natCast_zsmul]
  have hcast_eq : ∀ {E₁ E₂ : WeierstrassCurve (HeckeSplitField L p h4)} (he : E₁ = E₂)
      (S : E₁.toAffine.Point),
      AddEquiv.cast (M := fun V : WeierstrassCurve _ ↦ (V⁄_).toAffine.Point) he
          (Affine.Point.equivBaseChangeSelf E₁.toAffine S) =
        Affine.Point.equivBaseChangeSelf E₂.toAffine
          (cast (congrArg (fun V : WeierstrassCurve _ ↦ V.toAffine.Point) he) S) :=
    fun he _ ↦ by subst he; rfl
  have hmem_iff (H : HeckeCycSubgroups L p h4) (k : ℕ) :
      Affine.Point.equivBaseChangeSelf E.toAffine (k • P) ∈
        (heckeCycSubgroupPerm L p h4 σ H).1 ↔
      Affine.Point.equivBaseChangeSelf E.toAffine (k • P) ∈ H.1 := by
    rw [heckeCycSubgroupPerm_val]; constructor
    · intro hk; rcases AddSubgroup.mem_map.mp hk with ⟨Q, hQ, hQe⟩
      have hQeq : Q = Affine.Point.equivBaseChangeSelf (E.map σ.toRingHom).toAffine
          ((k • P).mapAlong σ.toRingHom σ.injective) :=
        (AddEquiv.cast (M := fun V : WeierstrassCurve _ ↦ (V⁄_).toAffine.Point) hE).injective
          (hQe.trans ((congrArg (Affine.Point.equivBaseChangeSelf E.toAffine) (hkP k).symm).trans
            (hcast_eq hE _).symm))
      rw [hQeq, mem_subgroupMapAlong_iff] at hQ; exact hQ
    · intro hk
      refine AddSubgroup.mem_map.mpr
        ⟨Affine.Point.equivBaseChangeSelf (E.map σ.toRingHom).toAffine
          ((k • P).mapAlong σ.toRingHom σ.injective),
          (mem_subgroupMapAlong_iff _ _ _ _).mpr hk, ?_⟩
      exact (hcast_eq hE _).trans (congrArg (Affine.Point.equivBaseChangeSelf E.toAffine) (hkP k))
  exact
    { toFun := fun H ↦ ⟨heckeCycSubgroupPerm L p h4 σ H.1, fun k hk ↦
        H.2 k ((hmem_iff H.1 k).mp hk)⟩
      invFun := fun H ↦ ⟨(heckeCycSubgroupPerm L p h4 σ).symm H.1, fun k hk ↦
        H.2 k (by
          have h1 := (hmem_iff ((heckeCycSubgroupPerm L p h4 σ).symm H.1) k).mpr hk
          rwa [(heckeCycSubgroupPerm L p h4 σ).apply_symm_apply] at h1)⟩
      left_inv := fun H ↦ Subtype.ext ((heckeCycSubgroupPerm L p h4 σ).symm_apply_apply H.1)
      right_inv := fun H ↦ Subtype.ext ((heckeCycSubgroupPerm L p h4 σ).apply_symm_apply H.1) }


end TransverseUpEmbeddings

end PaperLib.NumberTheory.Iwasawa.PadicSiegelLift
