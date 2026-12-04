module

public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CuspBaseChange

import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Punctured Tate Disc Splitting and Overlap Localization of `Y₁(L)`

For every integer level `L ≥ 4`, this module establishes the two local-global algebraic
identifications for the modular curve `Y₁(L)`:

1. **Complete splitting over the punctured Tate disc `S_L = PowerSeriesLoc (CycloBase L)`**:
   * `isUnit_tateCurveOverLoc_j_mul_sub`: `IsUnit (j * (j - 1728))` for `tateCurveOverLoc A m`,
   * `tateSignedClassifyingHom` and `tateSignedClassifyingHomCyclo`,
   * `y1CoordRingTensorPowerSeriesLocEquiv`:
     `S_L ⊗[D[X]] Y1CoordRing D L ≃ₐ[S_L] (SignedExactOrderPair L → S_L)` via
     `finite_and_etale_y1CoordRing_baseChange` and `bijective_pi_of_finiteEtale_sections`.
2. **Overlap localization away from `j = 0` and `t = 1/j = 0`**:
   * `y1InfRing_away_equiv_y1CoordRing_away` over `R := Localization.Away (L : ℤ)` and
     `y1InfRingCyclo_away_equiv_y1CoordRing_away` over `D := CycloBase L`, identifying
     `Localization.Away t` of the ring at infinity with `Localization.Away j` of `Y1CoordRing`.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§8.8–8.11.
-/

public section

open Polynomial PowerSeries TensorProduct TauCeti
open scoped LaurentSeries

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### 2. Complete Splitting of `Y1CoordRing` over the Punctured Tate Disc `S_L` -/

section TateDiscSplitting

/-- `j * (j - 1728)` is a unit for the formal Tate curve `tateCurveOverLoc A m` over any
commutative ring `A`. -/
theorem isUnit_tateCurveOverLoc_j_mul_sub (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    IsUnit ((tateCurveOverLoc A m).j * ((tateCurveOverLoc A m).j - 1728)) := by
  let W := tateCurveOverLoc A m
  have hc₄ : IsUnit W.c₄ := isUnit_tateCurveOverLoc_c₄ A m
  have hc₆ : IsUnit W.c₆ := isUnit_tateCurveOverLoc_c₆ A m
  have hΔ : IsUnit W.Δ := isUnit_tateCurveOverLoc_Δ A m
  have hj_mul : W.j * W.Δ = W.c₄ ^ 3 := by
    rw [WeierstrassCurve.j, mul_right_comm, show W.Δ = (W.Δ' : PowerSeriesLoc A) from rfl,
      Units.inv_mul, one_mul]
  have hj_u : IsUnit W.j := by
    have hprod : IsUnit (W.j * W.Δ) := hj_mul ▸ hc₄.pow 3
    exact isUnit_of_mul_isUnit_left hprod
  have hsub_mul : (W.j - 1728) * W.Δ = W.c₆ ^ 2 := by
    rw [sub_mul, hj_mul]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hsub_u : IsUnit (W.j - 1728) := by
    have hprod : IsUnit ((W.j - 1728) * W.Δ) := hsub_mul ▸ hc₆.pow 2
    exact isUnit_of_mul_isUnit_left hprod
  exact hj_u.mul hsub_u

/-- Signed classifying homomorphism `Y1CoordRing R L →ₐ[R] PowerSeriesLoc (CycloBase L)` descending
`tateClassifyingHom L h4` along negation `p ↦ -p`. -/
noncomputable def tateSignedClassifyingHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    SignedExactOrderPair L →
      (Y1CoordRing (Localization.Away (L : ℤ)) L →ₐ[Localization.Away (L : ℤ)]
        PowerSeriesLoc (CycloBase L)) :=
  Quotient.lift (tateClassifyingHom L h4) fun p₁ p₂ h ↦ by
    rcases signedPairSetoid_r_iff.mp h with h1 | h2
    · exact congrArg (tateClassifyingHom L h4) (Subtype.ext h1)
    · have hp : p₁ = negExactOrderPair p₂ := Subtype.ext (h2.trans (negExactOrderPair_val p₂).symm)
      rw [hp, tateClassifyingHom_neg]

@[simp]
theorem tateSignedClassifyingHom_mk (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (p : ExactOrderPair L) :
    tateSignedClassifyingHom L h4 ⟦p⟧ = tateClassifyingHom L h4 p := by
  unfold tateSignedClassifyingHom
  rfl

/-- Cyclotomic lift `Y1CoordRing D L →ₐ[D] PowerSeriesLoc D` of `tateSignedClassifyingHom`. -/
noncomputable def tateSignedClassifyingHomCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) :
    Y1CoordRing (CycloBase L) L →ₐ[CycloBase L] PowerSeriesLoc (CycloBase L) :=
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let S := PowerSeriesLoc D
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  let eBC := y1CoordRingBaseChangeEquiv R D L h4 hLR
  have hRS_eq : algebraMap R S = (algebraMap D S).comp (algebraMap R D) :=
    IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ)) (RingHom.ext_int _ _)
  let _ := IsScalarTower.of_algebraMap_eq' hRS_eq
  let liftD : D ⊗[R] Y1CoordRing R L →ₐ[D] S :=
    Algebra.TensorProduct.lift (Algebra.ofId D S) (tateSignedClassifyingHom L h4 s)
      (fun _ _ ↦ Commute.all _ _)
  liftD.comp eBC.symm.toAlgHom

theorem tateSignedClassifyingHomCyclo_map (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) (y : Y1CoordRing (Localization.Away (L : ℤ)) L) :
    tateSignedClassifyingHomCyclo L h4 s (y1CoordRingMap (awayIntToCycloBase L) L h4 y) =
      tateSignedClassifyingHom L h4 s y := by
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let S := PowerSeriesLoc D
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  let eBC := y1CoordRingBaseChangeEquiv R D L h4 hLR
  have hRS_eq : algebraMap R S = (algebraMap D S).comp (algebraMap R D) :=
    IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ)) (RingHom.ext_int _ _)
  let _ := IsScalarTower.of_algebraMap_eq' hRS_eq
  have h1 : eBC.symm (y1CoordRingMap (awayIntToCycloBase L) L h4 y) = 1 ⊗ₜ[R] y := by
    apply eBC.injective
    rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
    rfl
  unfold tateSignedClassifyingHomCyclo
  change Algebra.TensorProduct.lift (Algebra.ofId D S) (tateSignedClassifyingHom L h4 s)
      (fun _ _ ↦ Commute.all _ _) (eBC.symm (y1CoordRingMap (awayIntToCycloBase L) L h4 y)) = _
  rw [h1, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

@[simp]
theorem tateSignedClassifyingHomCyclo_y1JInvariant (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) :
    tateSignedClassifyingHomCyclo L h4 s (y1JInvariant (CycloBase L) L) =
      (tateCurveOverLoc (CycloBase L) L).j := by
  rw [← y1CoordRingMap_y1JInvariant (awayIntToCycloBase L) L h4,
    tateSignedClassifyingHomCyclo_map]
  refine Quotient.inductionOn s fun p ↦ ?_
  exact tateClassifyingHom_y1JInvariant L h4 p

/-- Punctured-disc lift `Y1CoordRing S_L L →ₐ[S_L] S_L` of `tateSignedClassifyingHomCyclo`. -/
noncomputable def tateSignedClassifyingHomLoc (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) :
    Y1CoordRing (PowerSeriesLoc (CycloBase L)) L →ₐ[PowerSeriesLoc (CycloBase L)]
      PowerSeriesLoc (CycloBase L) :=
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let S := PowerSeriesLoc D
  have hLD : IsUnit (L : D) := by
    have hLR : IsUnit (L : R) := by
      simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
    simpa only [map_natCast] using hLR.map (awayIntToCycloBase L)
  let eBC := y1CoordRingBaseChangeEquiv D S L h4 hLD
  (Algebra.TensorProduct.lift (AlgHom.id S S) (tateSignedClassifyingHomCyclo L h4 s)
    (fun _ _ ↦ Commute.all _ _)).comp eBC.symm.toAlgHom

theorem tateSignedClassifyingHomLoc_map (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) (y : Y1CoordRing (CycloBase L) L) :
    tateSignedClassifyingHomLoc L h4 s
        (y1CoordRingMap (algebraMap (CycloBase L) (PowerSeriesLoc (CycloBase L))) L h4 y) =
      tateSignedClassifyingHomCyclo L h4 s y := by
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let S := PowerSeriesLoc D
  have hLD : IsUnit (L : D) := by
    have hLR : IsUnit (L : R) := by
      simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
    simpa only [map_natCast] using hLR.map (awayIntToCycloBase L)
  let eBC := y1CoordRingBaseChangeEquiv D S L h4 hLD
  have h1 : eBC.symm (y1CoordRingMap (algebraMap D S) L h4 y) = 1 ⊗ₜ[D] y := by
    apply eBC.injective
    rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
  unfold tateSignedClassifyingHomLoc
  change Algebra.TensorProduct.lift (AlgHom.id S S) (tateSignedClassifyingHomCyclo L h4 s)
      (fun _ _ ↦ Commute.all _ _) (eBC.symm (y1CoordRingMap (algebraMap D S) L h4 y)) = _
  rw [h1, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul]

@[simp]
theorem tateSignedClassifyingHomLoc_y1JInvariant (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) :
    tateSignedClassifyingHomLoc L h4 s (y1JInvariant (PowerSeriesLoc (CycloBase L)) L) =
      (tateCurveOverLoc (CycloBase L) L).j := by
  rw [← y1CoordRingMap_y1JInvariant (algebraMap (CycloBase L) (PowerSeriesLoc (CycloBase L))) L h4,
    tateSignedClassifyingHomLoc_map, tateSignedClassifyingHomCyclo_y1JInvariant]

/-- Underlying `S_L`-algebra section for a signed exact-order pair `s : SignedExactOrderPair L`. -/
private noncomputable def tateDiscSection (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) :
    let D := CycloBase L
    let S := PowerSeriesLoc D
    let _ : Algebra S[X] S :=
      (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    S ⊗[S[X]] Y1CoordRing S L →ₐ[S] S :=
  let D := CycloBase L
  let S := PowerSeriesLoc D
  let _ : Algebra S[X] S :=
    (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
  let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
  Algebra.TensorProduct.lift (AlgHom.id S S)
    ({ toRingHom := (tateSignedClassifyingHomLoc L h4 s).toRingHom
       commutes' := fun p ↦ by
         change tateSignedClassifyingHomLoc L h4 s (y1JAlgHom S L p) =
           Polynomial.aeval (tateCurveOverLoc D L).j p
         have heq : (tateSignedClassifyingHomLoc L h4 s).comp (y1JAlgHom S L) =
             Polynomial.aeval (tateCurveOverLoc D L).j :=
           Polynomial.algHom_ext (by
             rw [AlgHom.comp_apply, y1JAlgHom_X, tateSignedClassifyingHomLoc_y1JInvariant,
               Polynomial.aeval_X])
         exact congrArg (fun g : S[X] →ₐ[S] S ↦ g p) heq } : Y1CoordRing S L →ₐ[S[X]] S)
    (fun _ _ ↦ Commute.all _ _)

/-- Over `CycloField L`, the Tate `j`-invariant in `AlgebraicClosure (LaurentField (CycloField L))`
is transcendental and the constant embedding agrees with `locPowerSeriesToLaurentField`. -/
private theorem transcendental_tateCurveOverLoc_j (L : ℕ) [NeZero L] :
    let D := CycloBase L
    let K₀ := CycloField L
    let S := PowerSeriesLoc D
    let L' := LaurentField K₀
    let Ω := AlgebraicClosure L'
    let ψ_L' : S →+* L' := locPowerSeriesToLaurentField (algebraMap D K₀)
    let ψ_Ω : S →+* Ω := (algebraMap L' Ω).comp ψ_L'
    let ψ_K₀ : K₀ →+* L' := (WithAbs.equiv (laurentAbsVal K₀)).symm.toRingHom.comp HahnSeries.C
    let _ : Algebra K₀ Ω := ((algebraMap L' Ω).comp ψ_K₀).toAlgebra
    (algebraMap K₀ Ω).comp (algebraMap D K₀) = ψ_Ω.comp (algebraMap D S) ∧
      Transcendental K₀ (ψ_Ω (tateCurveOverLoc D L).j) := by
  let D := CycloBase L
  let K₀ := CycloField L
  let S := PowerSeriesLoc D
  let L' := LaurentField K₀
  let Ω := AlgebraicClosure L'
  let ψ_L' : S →+* L' := locPowerSeriesToLaurentField (algebraMap D K₀)
  let ψ_Ω : S →+* Ω := (algebraMap L' Ω).comp ψ_L'
  let ψ_K₀ : K₀ →+* L' := (WithAbs.equiv (laurentAbsVal K₀)).symm.toRingHom.comp HahnSeries.C
  let _ : Algebra K₀ L' := ψ_K₀.toAlgebra
  let _ : Algebra K₀ Ω := ((algebraMap L' Ω).comp ψ_K₀).toAlgebra
  have hD_K₀_Ω : (algebraMap K₀ Ω).comp (algebraMap D K₀) = ψ_Ω.comp (algebraMap D S) := by
    ext u
    change algebraMap L' Ω (ψ_K₀ (algebraMap D K₀ u)) =
      algebraMap L' Ω (ψ_L' (algebraMap D⟦X⟧ S (PowerSeries.C u)))
    congr 1
    rw [locPowerSeriesToLaurentField_algebraMap]
    apply (WithAbs.equiv (laurentAbsVal K₀)).injective
    ext n
    change (HahnSeries.single (0 : ℤ) (algebraMap D K₀ u) : K₀⸨X⸩).coeff n = _
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, equiv_powerSeriesToLaurentField_coeff_nat,
        HahnSeries.coeff_single, PowerSeries.coeff_C]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rw [map_zero]
    | negSucc m =>
      rw [equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero m),
        HahnSeries.coeff_single_of_ne (Int.negSucc_ne_zero m)]
  let jL' : L' :=
    (TauCeti.tateCurveAt (laurentTateParam K₀ L) (norm_laurentTateParam_lt_one K₀ L)).j
  have hj_ψL' : ψ_L' (tateCurveOverLoc D L).j = jL' := by
    rw [← WeierstrassCurve.map_j]
    have hcurve := map_tateCurveOverLoc_eq_tateCurveAt (algebraMap D K₀) L
    have hgen : ∀ (V : WeierstrassCurve L') [V.IsElliptic],
        V = TauCeti.tateCurveAt (laurentTateParam K₀ L) (norm_laurentTateParam_lt_one K₀ L) →
        V.j = jL' := by rintro _ _ rfl; rfl
    exact hgen _ hcurve
  have htr_jL' : Transcendental K₀ jL' := by
    classical
    have hnorm_c : ∀ c : K₀, c ≠ 0 → ‖ψ_K₀ c‖ = 1 := fun c hc ↦ by
      have hev : WithAbs.equiv (laurentAbsVal K₀) (ψ_K₀ c) = HahnSeries.C c :=
        RingEquiv.apply_symm_apply _ _
      have hne : (HahnSeries.C c : K₀⸨X⸩) ≠ 0 := fun h0 ↦
        hc (by simpa using congrArg (fun s : K₀⸨X⸩ ↦ s.coeff 0) h0)
      rw [laurentField_norm_eq, hev, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      have hsingle : (HahnSeries.C c : K₀⸨X⸩) = HahnSeries.single (0 : ℤ) c := rfl
      rw [hsingle, HahnSeries.order_single hc, neg_zero, zpow_zero]
    have hnorm_le : ∀ c : K₀, ‖ψ_K₀ c‖ ≤ 1 := fun c ↦ by
      by_cases hc : c = 0
      · subst hc; simp
      · rw [hnorm_c c hc]
    have hj_gt : (1 : ℝ) < ‖jL'‖ := by
      rw [show ‖jL'‖ = (2 : ℝ) ^ (L : ℤ) by
        rw [TauCeti.norm_tateCurveAt_j, norm_laurentTateParam, ← zpow_neg, neg_neg]]
      have hpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := (zpow_zero 2).symm
        _ < (2 : ℝ) ^ (L : ℤ) := zpow_lt_zpow_right₀ (by norm_num) hpos
    rw [transcendental_iff]
    intro P hP_eval
    by_contra hP_ne
    set d := P.natDegree
    have hsum : Polynomial.aeval jL' P =
        ψ_K₀ (P.coeff d) * jL' ^ d + ∑ i ∈ Finset.range d, ψ_K₀ (P.coeff i) * jL' ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hlead_ne : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hlead_norm : ‖ψ_K₀ (P.coeff d) * jL' ^ d‖ = ‖jL'‖ ^ d := by
      rw [norm_mul, hnorm_c _ hlead_ne, one_mul, norm_pow]
    have htail_lt : ‖∑ i ∈ Finset.range d, ψ_K₀ (P.coeff i) * jL' ^ i‖ < ‖jL'‖ ^ d := by
      have hbd : ∀ s : Finset ℕ, (∀ i ∈ s, i < d) →
          ‖∑ i ∈ s, ψ_K₀ (P.coeff i) * jL' ^ i‖ < ‖jL'‖ ^ d := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _; simp only [Finset.sum_empty, norm_zero]
          exact pow_pos (lt_trans zero_lt_one hj_gt) d
        | insert a s ha ih =>
          intro hlt
          rw [Finset.sum_insert ha]
          have hterm : ‖ψ_K₀ (P.coeff a) * jL' ^ a‖ < ‖jL'‖ ^ d := by
            rw [norm_mul, norm_pow]
            calc ‖ψ_K₀ (P.coeff a)‖ * ‖jL'‖ ^ a
                ≤ 1 * ‖jL'‖ ^ a := mul_le_mul_of_nonneg_right (hnorm_le _)
                  (pow_nonneg (norm_nonneg _) a)
              _ = ‖jL'‖ ^ a := one_mul _
              _ < ‖jL'‖ ^ d := pow_lt_pow_right₀ hj_gt (hlt a (Finset.mem_insert_self a s))
          exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
            (max_lt hterm (ih fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi)))
      exact hbd _ fun i hi ↦ Finset.mem_range.mp hi
    have heq : ψ_K₀ (P.coeff d) * jL' ^ d =
        -(∑ i ∈ Finset.range d, ψ_K₀ (P.coeff i) * jL' ^ i) :=
      eq_neg_of_add_eq_zero_left (hsum.symm.trans hP_eval)
    have hcontra := congrArg norm heq
    rw [hlead_norm, norm_neg] at hcontra
    exact (ne_of_lt htail_lt) hcontra.symm
  refine ⟨hD_K₀_Ω, ?_⟩
  change Transcendental K₀ (algebraMap L' Ω (ψ_L' (tateCurveOverLoc D L).j))
  rw [hj_ψL', transcendental_iff]
  intro P hP
  by_contra hP_ne
  have h0 : Polynomial.aeval jL' P = 0 := by
    apply (algebraMap L' Ω).injective
    rw [map_zero, ← hP, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  exact hP_ne ((transcendental_iff.mp htr_jL') P h0)

/-- Helper: evaluating an `S`-algebra homomorphism `S ⊗[S[X]] Y1CoordRing S L →ₐ[S] Ω` on
`1 ⊗ₜ algebraMap S (Y1CoordRing S L) s₀`. -/
private theorem tateDisc_one_tmul_algebraMap {Ω : Type} [Field Ω] (L : ℕ) [NeZero L]
    [Algebra (PowerSeriesLoc (CycloBase L)) Ω] :
    let S := PowerSeriesLoc (CycloBase L)
    let _ : Algebra S[X] S :=
      (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc (CycloBase L) L).j).toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    ∀ (τ : (S ⊗[S[X]] Y1CoordRing S L) →ₐ[S] Ω) (s₀ : S),
      τ ((1 : S) ⊗ₜ[S[X]] algebraMap S (Y1CoordRing S L) s₀) = algebraMap S Ω s₀ := by
  intro S _ _ τ s₀
  have h1 : algebraMap S (Y1CoordRing S L) s₀ = y1JAlgHom S L (Polynomial.C s₀) :=
    ((y1JAlgHom S L).commutes s₀).symm
  rw [h1]
  change τ ((1 : S) ⊗ₜ[S[X]] algebraMap S[X] (Y1CoordRing S L) (Polynomial.C s₀)) = _
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hC : algebraMap S[X] S (Polynomial.C s₀) = s₀ := by
    change Polynomial.eval₂ (RingHom.id S) (tateCurveOverLoc (CycloBase L) L).j
      (Polynomial.C s₀) = s₀
    simp
  rw [hC]
  exact τ.commutes s₀

/-- Existence of the `RatFunc K₀`-embedding `Y1FunctionField K₀ L →ₐ[RatFunc K₀] Ω` attached to
an `S`-algebra map `τ : S ⊗[S[X]] Y1CoordRing S L →ₐ[S] Ω`, together with its evaluation formula
on `Y1CoordRing (CycloBase L) L`. -/
private theorem exists_tateDiscAlgHomToEmb {Ω : Type} [Field Ω] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [Algebra (PowerSeriesLoc (CycloBase L)) Ω]
    [Algebra (CycloField L) Ω]
    [Algebra (RatFunc (CycloField L)) Ω]
    (hD_K₀_Ω : (algebraMap (CycloField L) Ω).comp (algebraMap (CycloBase L) (CycloField L)) =
      (algebraMap (PowerSeriesLoc (CycloBase L)) Ω).comp
        (algebraMap (CycloBase L) (PowerSeriesLoc (CycloBase L))))
    (htr : Transcendental (CycloField L)
      (algebraMap (PowerSeriesLoc (CycloBase L)) Ω (tateCurveOverLoc (CycloBase L) L).j))
    (hrat_C : ∀ c : CycloField L,
      algebraMap (RatFunc (CycloField L)) Ω (algebraMap (CycloField L) (RatFunc (CycloField L)) c) =
        algebraMap (CycloField L) Ω c)
    (hrat_X :
      algebraMap (RatFunc (CycloField L)) Ω
          (algebraMap (CycloField L)[X] (RatFunc (CycloField L)) Polynomial.X) =
        algebraMap (PowerSeriesLoc (CycloBase L)) Ω (tateCurveOverLoc (CycloBase L) L).j) :
    let D := CycloBase L
    let K₀ := CycloField L
    let S := PowerSeriesLoc D
    let _ : Algebra S[X] S :=
      (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    let _ : IsDomain (Y1CoordRing K₀ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let _ : Algebra (RatFunc K₀) (Y1FunctionField K₀ L) :=
      (y1JRatFuncHom (cycloFieldToComplex L) L h4).toRingHom.toAlgebra
    ∀ τ : (S ⊗[S[X]] Y1CoordRing S L) →ₐ[S] Ω,
      ∃ φ : Y1FunctionField K₀ L →ₐ[RatFunc K₀] Ω,
        ∀ y : Y1CoordRing D L,
          φ (algebraMap (Y1CoordRing K₀ L) (Y1FunctionField K₀ L)
              (y1CoordRingMap (algebraMap D K₀) L h4 y)) =
            τ ((1 : S) ⊗ₜ[S[X]] y1CoordRingMap (algebraMap D S) L h4 y) := by
  intro D K₀ S _ _ _ _ τ
  let R := Localization.Away (L : ℤ)
  have hLD : IsUnit (L : D) := by
    have hLR : IsUnit (L : R) := by
      simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
    simpa only [map_natCast] using hLR.map (awayIntToCycloBase L)
  let eDK := y1CoordRingBaseChangeEquiv D K₀ L h4 hLD
  let _ : Algebra D Ω := ((algebraMap S Ω).comp (algebraMap D S)).toAlgebra
  let τD : Y1CoordRing D L →ₐ[D] Ω :=
    { toRingHom := (τ.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := S[X]) (A := S)
          (B := Y1CoordRing S L)).toRingHom).comp (y1CoordRingMap (algebraMap D S) L h4)
      commutes' := fun u ↦ by
        change τ ((1 : S) ⊗ₜ[S[X]] y1CoordRingMap (algebraMap D S) L h4
          (algebraMap D (Y1CoordRing D L) u)) = algebraMap S Ω (algebraMap D S u)
        rw [y1CoordRingMap_algebraMap]
        exact tateDisc_one_tmul_algebraMap L τ (algebraMap D S u) }
  let _ : IsScalarTower D K₀ Ω := IsScalarTower.of_algebraMap_eq' hD_K₀_Ω.symm
  let τK : Y1CoordRing K₀ L →ₐ[K₀] Ω :=
    (Algebra.TensorProduct.lift (Algebra.ofId K₀ Ω) τD (fun _ _ ↦ Commute.all _ _)).comp
      eDK.symm.toAlgHom
  have hτK_map (y : Y1CoordRing D L) :
      τK (y1CoordRingMap (algebraMap D K₀) L h4 y) =
        τ ((1 : S) ⊗ₜ[S[X]] y1CoordRingMap (algebraMap D S) L h4 y) := by
    have h1 : eDK.symm (y1CoordRingMap (algebraMap D K₀) L h4 y) = 1 ⊗ₜ[D] y := by
      apply eDK.injective
      rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul D K₀ L h4 hLD, map_one,
        one_mul]
    change Algebra.TensorProduct.lift (Algebra.ofId K₀ Ω) τD (fun _ _ ↦ Commute.all _ _)
      (eDK.symm (y1CoordRingMap (algebraMap D K₀) L h4 y)) = _
    rw [h1, Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  have hτK_j : τK (y1JInvariant K₀ L) = algebraMap S Ω (tateCurveOverLoc D L).j := by
    rw [← y1CoordRingMap_y1JInvariant (algebraMap D K₀) L h4, hτK_map,
      y1CoordRingMap_y1JInvariant, ← y1JAlgHom_X S L]
    change τ ((1 : S) ⊗ₜ[S[X]] algebraMap S[X] (Y1CoordRing S L) Polynomial.X) = _
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    have hX : algebraMap S[X] S Polynomial.X = (tateCurveOverLoc D L).j := by
      change Polynomial.eval₂ (RingHom.id S) (tateCurveOverLoc D L).j Polynomial.X = _
      simp
    rw [hX]
    change τ (algebraMap S (S ⊗[S[X]] Y1CoordRing S L) (tateCurveOverLoc D L).j) = _
    rw [τ.commutes]
  have hτK_inj : Function.Injective τK :=
    injective_y1CoordRing_algHom_of_transcendental_j (cycloFieldToComplex L) L h4 τK
      (hτK_j ▸ htr)
  let τF : Y1FunctionField K₀ L →ₐ[K₀] Ω := IsFractionRing.liftAlgHom hτK_inj
  refine ⟨{ toRingHom := τF.toRingHom
            commutes' := fun q ↦ by
              have h : τF.toRingHom.comp (y1JRatFuncHom (cycloFieldToComplex L) L h4).toRingHom =
                  algebraMap (RatFunc K₀) Ω := by
                refine IsLocalization.ringHom_ext (nonZeroDivisors K₀[X]) ?_
                apply Polynomial.ringHom_ext
                · intro c
                  change τF (y1JRatFuncHom (cycloFieldToComplex L) L h4
                    (algebraMap K₀ (RatFunc K₀) c)) =
                    algebraMap (RatFunc K₀) Ω (algebraMap K₀ (RatFunc K₀) c)
                  rw [AlgHom.commutes, AlgHom.commutes, hrat_C c]
                · change τF (y1JRatFuncHom (cycloFieldToComplex L) L h4
                    (algebraMap K₀[X] (RatFunc K₀) Polynomial.X)) =
                    algebraMap (RatFunc K₀) Ω (algebraMap K₀[X] (RatFunc K₀) Polynomial.X)
                  rw [y1JRatFuncHom_algebraMap, y1JAlgHom_X]
                  change IsFractionRing.lift hτK_inj
                      (algebraMap (Y1CoordRing K₀ L) (Y1FunctionField K₀ L) (y1JInvariant K₀ L)) = _
                  rw [IsFractionRing.lift_algebraMap, hrat_X]
                  exact hτK_j
              exact congrArg (fun g : RatFunc K₀ →+* Ω ↦ g q) h }, fun y ↦ ?_⟩
  change IsFractionRing.lift hτK_inj
      (algebraMap (Y1CoordRing K₀ L) (Y1FunctionField K₀ L)
        (y1CoordRingMap (algebraMap D K₀) L h4 y)) = _
  rw [IsFractionRing.lift_algebraMap]
  exact hτK_map y

private theorem tateDisc_hom_eq_of_eq_on_cyclo {Ω : Type} [Field Ω] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) [Algebra (PowerSeriesLoc (CycloBase L)) Ω] :
    let D := CycloBase L
    let S := PowerSeriesLoc D
    let _ : Algebra S[X] S :=
      (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    ∀ τ₁ τ₂ : (S ⊗[S[X]] Y1CoordRing S L) →ₐ[S] Ω,
      (∀ y : Y1CoordRing D L,
        τ₁ ((1 : S) ⊗ₜ[S[X]] y1CoordRingMap (algebraMap D S) L h4 y) =
          τ₂ ((1 : S) ⊗ₜ[S[X]] y1CoordRingMap (algebraMap D S) L h4 y)) →
      τ₁ = τ₂ := by
  intro D S _ _ τ₁ τ₂ hEq
  let R := Localization.Away (L : ℤ)
  have hLD : IsUnit (L : D) := by
    have hLR : IsUnit (L : R) := by
      simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
    simpa only [map_natCast] using hLR.map (awayIntToCycloBase L)
  let eDS := y1CoordRingBaseChangeEquiv D S L h4 hLD
  apply AlgHom.toRingHom_injective
  apply Algebra.TensorProduct.ringHom_ext
  · ext a
    exact (τ₁.commutes a).trans (τ₂.commutes a).symm
  · have hcomp : (τ₁.toRingHom.comp (Algebra.TensorProduct.includeRight (R := S[X]) (A := S)
          (B := Y1CoordRing S L)).toRingHom).comp eDS.toRingHom =
        (τ₂.toRingHom.comp (Algebra.TensorProduct.includeRight (R := S[X]) (A := S)
          (B := Y1CoordRing S L)).toRingHom).comp eDS.toRingHom := by
      apply Algebra.TensorProduct.ringHom_ext
      · ext s₀
        change τ₁ ((1 : S) ⊗ₜ[S[X]] eDS (s₀ ⊗ₜ[D] 1)) = τ₂ ((1 : S) ⊗ₜ[S[X]] eDS (s₀ ⊗ₜ[D] 1))
        dsimp only [eDS]
        rw [y1CoordRingBaseChangeEquiv_tmul D S L h4 hLD, map_one, mul_one,
          tateDisc_one_tmul_algebraMap L, tateDisc_one_tmul_algebraMap L]
      · ext y
        change τ₁ ((1 : S) ⊗ₜ[S[X]] eDS (1 ⊗ₜ[D] y)) = τ₂ ((1 : S) ⊗ₜ[S[X]] eDS (1 ⊗ₜ[D] y))
        dsimp only [eDS]
        rw [y1CoordRingBaseChangeEquiv_tmul D S L h4 hLD, map_one, one_mul]
        exact hEq y
    ext yS
    have h := congrArg (fun g : S ⊗[D] Y1CoordRing D L →+* Ω ↦ g (eDS.symm yS)) hcomp
    change τ₁ (Algebra.TensorProduct.includeRight.toRingHom (eDS (eDS.symm yS))) =
      τ₂ (Algebra.TensorProduct.includeRight.toRingHom (eDS (eDS.symm yS))) at h
    rwa [eDS.apply_symm_apply] at h

private theorem tateDisc_hom_factors_through_section {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) [Algebra (PowerSeriesLoc (CycloBase L)) Ω]
    [Algebra (CycloField L) Ω] [Algebra (RatFunc (CycloField L)) Ω]
    (hS_inj : Function.Injective (algebraMap (PowerSeriesLoc (CycloBase L)) Ω))
    (hσ_inj : Function.Injective (tateDiscSection L h4))
    (hD_K₀_Ω : (algebraMap (CycloField L) Ω).comp (algebraMap (CycloBase L) (CycloField L)) =
      (algebraMap (PowerSeriesLoc (CycloBase L)) Ω).comp
        (algebraMap (CycloBase L) (PowerSeriesLoc (CycloBase L))))
    (htr : Transcendental (CycloField L)
      (algebraMap (PowerSeriesLoc (CycloBase L)) Ω (tateCurveOverLoc (CycloBase L) L).j))
    (hrat_C : ∀ c : CycloField L,
      algebraMap (RatFunc (CycloField L)) Ω (algebraMap (CycloField L) (RatFunc (CycloField L)) c) =
        algebraMap (CycloField L) Ω c)
    (hrat_X :
      algebraMap (RatFunc (CycloField L)) Ω
          (algebraMap (CycloField L)[X] (RatFunc (CycloField L)) Polynomial.X) =
        algebraMap (PowerSeriesLoc (CycloBase L)) Ω (tateCurveOverLoc (CycloBase L) L).j) :
    let S := PowerSeriesLoc (CycloBase L)
    let _ : Algebra S[X] S :=
      (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc (CycloBase L) L).j).toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    ∀ τ : (S ⊗[S[X]] Y1CoordRing S L) →ₐ[S] Ω,
      ∃ s : SignedExactOrderPair L, τ = (Algebra.ofId S Ω).comp (tateDiscSection L h4 s) := by
  intro S _ _ τ
  let D := CycloBase L
  let K₀ := CycloField L
  let _ : IsDomain (Y1CoordRing K₀ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let _ : Algebra (RatFunc K₀) (Y1FunctionField K₀ L) :=
    (y1JRatFuncHom (cycloFieldToComplex L) L h4).toRingHom.toAlgebra
  let σ := tateDiscSection L h4
  choose toEmb hval using exists_tateDiscAlgHomToEmb (Ω := Ω) L h4 hD_K₀_Ω htr hrat_C hrat_X
  have htoEmb_inj : Function.Injective toEmb := fun τ₁ τ₂ h12 ↦
    tateDisc_hom_eq_of_eq_on_cyclo L h4 τ₁ τ₂ fun y ↦ by
      rw [← hval τ₁ y, ← hval τ₂ y, h12]
  let embedS : SignedExactOrderPair L → (Y1FunctionField K₀ L →ₐ[RatFunc K₀] Ω) :=
    fun s ↦ toEmb ((Algebra.ofId S Ω).comp (σ s))
  have hembedS_inj : Function.Injective embedS := fun s₁ s₂ h ↦ by
    have h1 := htoEmb_inj h
    apply hσ_inj
    apply AlgHom.toRingHom_injective
    apply Algebra.TensorProduct.ringHom_ext
    · ext a
      exact ((σ s₁).commutes a).trans ((σ s₂).commutes a).symm
    · ext y
      apply hS_inj
      exact congrArg (fun g : S ⊗[S[X]] Y1CoordRing S L →ₐ[S] Ω ↦ g (1 ⊗ₜ[S[X]] y)) h1
  have _ : FiniteDimensional (RatFunc K₀) (Y1FunctionField K₀ L) :=
    finiteDimensional_y1FunctionField_ratFunc (cycloFieldToComplex L) L h4
  have _ : CharZero K₀ := RingHom.charZero (cycloFieldToComplex L)
  have _ : CharZero (RatFunc K₀) :=
    charZero_of_injective_algebraMap (algebraMap K₀ (RatFunc K₀)).injective
  have _ : Algebra.IsSeparable (RatFunc K₀) (Y1FunctionField K₀ L) := inferInstance
  classical
  have hcard : Fintype.card (Y1FunctionField K₀ L →ₐ[RatFunc K₀] Ω) =
      Fintype.card (SignedExactOrderPair L) := by
    rw [AlgHom.card (RatFunc K₀) (Y1FunctionField K₀ L) Ω,
      finrank_y1FunctionField_eq_sum_cuspWidth L (RingHom.id K₀) h4, sum_cuspWidth]
  have hembedS_surj : Function.Surjective embedS :=
    (Fintype.bijective_iff_injective_and_card embedS).mpr ⟨hembedS_inj, hcard.symm⟩ |>.2
  obtain ⟨s, hs⟩ := hembedS_surj (toEmb τ)
  exact ⟨s, htoEmb_inj hs.symm⟩

private theorem y1CoordRing_tensor_powerSeriesLoc_pi_bijective (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let D := CycloBase L
    let S := PowerSeriesLoc D
    let _ : Algebra S[X] S :=
      (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    Function.Bijective (AlgHom.pi (tateDiscSection L h4)) := by
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let K₀ := CycloField L
  let S := PowerSeriesLoc D
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let _ : Algebra S[X] S :=
    (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
  let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
  have hLD : IsUnit (L : D) := by
    have hLR : IsUnit (L : R) := by
      simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
    simpa only [map_natCast] using hLR.map (awayIntToCycloBase L)
  have hLS : IsUnit (L : S) := by simpa only [map_natCast] using hLD.map (algebraMap D S)
  have hfin_et := finite_and_etale_y1CoordRing_baseChange (S := S) L h4 hLS
    (tateCurveOverLoc D L).j (isUnit_tateCurveOverLoc_j_mul_sub D L)
  have _ : Module.Finite S (S ⊗[S[X]] Y1CoordRing S L) := hfin_et.1
  have _ : Algebra.Etale S (S ⊗[S[X]] Y1CoordRing S L) := hfin_et.2
  let σ := tateDiscSection L h4
  let L' := LaurentField K₀
  let Ω := AlgebraicClosure L'
  let ψ_L' : S →+* L' := locPowerSeriesToLaurentField (algebraMap D K₀)
  let ψ_Ω : S →+* Ω := (algebraMap L' Ω).comp ψ_L'
  have hS_inj : Function.Injective ψ_Ω :=
    (algebraMap L' Ω).injective.comp
      (locPowerSeriesToLaurentField_injective (IsFractionRing.injective D K₀))
  have _ : IsDomain S := hS_inj.isDomain ψ_Ω
  let _ : Algebra S Ω := ψ_Ω.toAlgebra
  have hσ_tmul (s : SignedExactOrderPair L) (a : S) (y : Y1CoordRing S L) :
      σ s (a ⊗ₜ[S[X]] y) = a * tateSignedClassifyingHomLoc L h4 s y := by
    dsimp only [σ, tateDiscSection]
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have hσ_inj : Function.Injective σ := by
    intro s₁ s₂ h12
    refine Quotient.inductionOn₂ s₁ s₂ (fun p₁ p₂ h ↦ ?_) h12
    by_contra hne
    have hne₁ : p₂.1 ≠ p₁.1 := fun heq ↦
      hne (Quotient.sound (signedPairSetoid_r_iff.mpr (.inl heq.symm)))
    have hne₂ : p₂.1 ≠ -p₁.1 := fun heq ↦
      hne (Quotient.sound (signedPairSetoid_r_iff.mpr (.inr (by rw [heq, neg_neg]))))
    apply tateClassifyingHom_comp_ne_of_ne_pm L h4 ψ_Ω hne₁ hne₂
    ext y
    have hy := congrArg (fun g : S ⊗[S[X]] Y1CoordRing S L →ₐ[S] S ↦
      ψ_Ω (g (1 ⊗ₜ[S[X]] y1CoordRingMap (algebraMap D S) L h4
        (y1CoordRingMap (awayIntToCycloBase L) L h4 y)))) h
    rw [hσ_tmul, hσ_tmul, one_mul, one_mul, tateSignedClassifyingHomLoc_map,
      tateSignedClassifyingHomLoc_map, tateSignedClassifyingHomCyclo_map,
      tateSignedClassifyingHomCyclo_map, tateSignedClassifyingHom_mk,
      tateSignedClassifyingHom_mk] at hy
    exact hy
  let ψ_K₀ : K₀ →+* L' := (WithAbs.equiv (laurentAbsVal K₀)).symm.toRingHom.comp HahnSeries.C
  let _ : Algebra K₀ Ω := ((algebraMap L' Ω).comp ψ_K₀).toAlgebra
  obtain ⟨hD_K₀_Ω, htr_jΩ⟩ := transcendental_tateCurveOverLoc_j L
  have haeval_inj : Function.Injective
      (Polynomial.aeval (ψ_Ω (tateCurveOverLoc D L).j) : K₀[X] →ₐ[K₀] Ω) := fun p q hpq ↦
    sub_eq_zero.mp ((transcendental_iff.mp htr_jΩ) (p - q) (by rw [map_sub, hpq, sub_self]))
  let ratToΩ : RatFunc K₀ →ₐ[K₀] Ω := IsFractionRing.liftAlgHom haeval_inj
  let _ : Algebra (RatFunc K₀) Ω := ratToΩ.toRingHom.toAlgebra
  have hrat_C : ∀ c : K₀,
      algebraMap (RatFunc K₀) Ω (algebraMap K₀ (RatFunc K₀) c) = algebraMap K₀ Ω c := fun c ↦
    ratToΩ.commutes c
  have hrat_X : algebraMap (RatFunc K₀) Ω (algebraMap K₀[X] (RatFunc K₀) Polynomial.X) =
      algebraMap S Ω (tateCurveOverLoc D L).j := by
    change IsFractionRing.lift haeval_inj (algebraMap K₀[X] (RatFunc K₀) Polynomial.X) = _
    rw [IsFractionRing.lift_algebraMap]
    exact Polynomial.aeval_X _
  exact bijective_pi_of_finiteEtale_sections (Ω := Ω) hS_inj σ hσ_inj
    (tateDisc_hom_factors_through_section (Ω := Ω) L h4 hS_inj hσ_inj hD_K₀_Ω htr_jΩ hrat_C hrat_X)

/-- **Complete splitting over the punctured Tate disc `S_L = PowerSeriesLoc (CycloBase L)`**:
the product of the `SignedExactOrderPair L` Tate classifying sections yields an `S_L`-algebra
isomorphism `S_L ⊗[S_L[X]] Y1CoordRing S_L L ≃ₐ[S_L] (SignedExactOrderPair L → S_L)`. -/
noncomputable def y1CoordRingTensorPowerSeriesLocEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let D := CycloBase L
    let S := PowerSeriesLoc D
    let _ : Algebra S[X] S :=
      (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    S ⊗[S[X]] Y1CoordRing S L ≃ₐ[S] (SignedExactOrderPair L → S) :=
  let D := CycloBase L
  let S := PowerSeriesLoc D
  let _ : Algebra S[X] S :=
    (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
  let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
  AlgEquiv.ofBijective (AlgHom.pi (tateDiscSection L h4))
    (y1CoordRing_tensor_powerSeriesLoc_pi_bijective L h4)

theorem y1CoordRing_tensor_powerSeriesLoc_equiv_tmul (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (a : PowerSeriesLoc (CycloBase L)) (y : Y1CoordRing (PowerSeriesLoc (CycloBase L)) L)
    (s : SignedExactOrderPair L) :
    let D := CycloBase L
    let S := PowerSeriesLoc D
    let _ : Algebra S[X] S :=
      (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
    let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
    y1CoordRingTensorPowerSeriesLocEquiv L h4 (a ⊗ₜ[S[X]] y) s =
      a * tateSignedClassifyingHomLoc L h4 s y := by
  let D := CycloBase L
  let S := PowerSeriesLoc D
  let _ : Algebra S[X] S :=
    (Polynomial.eval₂RingHom (RingHom.id S) (tateCurveOverLoc D L).j).toAlgebra
  let _ : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L).toRingHom.toAlgebra
  dsimp only [y1CoordRingTensorPowerSeriesLocEquiv]
  rw [AlgEquiv.ofBijective_apply]
  change tateDiscSection L h4 s (a ⊗ₜ[S[X]] y) = _
  dsimp only [tateDiscSection]
  rw [Algebra.TensorProduct.lift_tmul]; rfl

end TateDiscSplitting

/-! ### 3. Overlap Localization Away from `j = 0` and `t = 1/j = 0` -/

section OverlapLocalization

/-- For a regular integral domain `A` with fraction field `K` that is finite over `A[X]`,
`Y1CoordRing A L` embeds into `Y1FunctionField K L` and is the integral closure of `A[j]`. -/
private theorem isIntegralClosure_y1CoordRing_over_base {A K : Type} [CommRing A] [IsDomain A]
    [IsRegularRing A] [Field K] [Algebra A K] [IsFractionRing A K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLA : IsUnit (L : A))
    (hfin : (y1JAlgHom A L).toRingHom.Finite) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    let emb : Y1CoordRing A L →+* Y1FunctionField K L :=
      (algebraMap (Y1CoordRing K L) (Y1FunctionField K L)).comp
        (y1CoordRingMap (algebraMap A K) L h4)
    Function.Injective emb ∧
      (∀ z : Y1FunctionField K L,
        let _ : Algebra A[X] (Y1FunctionField K L) :=
          (emb.comp (y1JAlgHom A L).toRingHom).toAlgebra
        IsIntegral A[X] z ↔ z ∈ Set.range emb) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  have hinj_coord : Function.Injective (y1CoordRingMap (algebraMap A K) L h4) :=
    injective_y1CoordRingMap_of_flat_injective (algebraMap A K) (IsFractionRing.injective A K)
      L h4 hLA
  have _ : IsDomain (Y1CoordRing A L) := hinj_coord.isDomain (y1CoordRingMap (algebraMap A K) L h4)
  let emb : Y1CoordRing A L →+* Y1FunctionField K L :=
    (algebraMap (Y1CoordRing K L) (Y1FunctionField K L)).comp
      (y1CoordRingMap (algebraMap A K) L h4)
  have hemb_inj : Function.Injective emb :=
    (IsFractionRing.injective (Y1CoordRing K L) (Y1FunctionField K L)).comp hinj_coord
  refine ⟨hemb_inj, fun z ↦ ?_⟩
  let _ : Algebra A[X] (Y1FunctionField K L) := (emb.comp (y1JAlgHom A L).toRingHom).toAlgebra
  constructor
  · intro hz
    -- `Y1CoordRing A L` is regular, hence integrally closed, and `Y1FunctionField K L` is its
    -- fraction field.
    have _ : IsRegularRing (Y1CoordRing A L) := isRegularRing_y1CoordRing_of_isUnit A L h4 hLA
    have _ : IsIntegrallyClosed (Y1CoordRing A L) :=
      IsRegularRing.isIntegrallyClosed (Y1CoordRing A L)
    let _ : Algebra (Y1CoordRing A L) (Y1FunctionField K L) := emb.toAlgebra
    have _ : IsFractionRing (Y1CoordRing A L) (Y1FunctionField K L) := by
      let eBC := y1CoordRingBaseChangeEquiv A K L h4 hLA
      refine ⟨fun s ↦ ?_, fun x ↦ ?_, fun hab ↦ ?_⟩
      · exact IsUnit.mk0 _ fun h0 ↦
          nonZeroDivisors.ne_zero s.2 (hemb_inj (h0.trans (map_zero _).symm))
      · obtain ⟨num, den, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (Y1CoordRing K L)) x
        have hclear (y : Y1CoordRing K L) : ∃ (a : A) (_ : a ≠ 0) (u : Y1CoordRing A L),
            algebraMap A K a • y = y1CoordRingMap (algebraMap A K) L h4 u := by
          obtain ⟨t, rfl⟩ := eBC.surjective y
          induction t using TensorProduct.inductionOn with
          | add t₁ t₂ h₁ h₂ =>
            obtain ⟨a₁, ha₁, u₁, hu₁⟩ := h₁
            obtain ⟨a₂, ha₂, u₂, hu₂⟩ := h₂
            refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, a₂ • u₁ + a₁ • u₂, ?_⟩
            rw [map_add, smul_add, map_mul, mul_comm (algebraMap A K a₁) (algebraMap A K a₂),
              mul_smul, hu₁, mul_comm (algebraMap A K a₂) (algebraMap A K a₁), mul_smul, hu₂,
              map_add, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
              map_mul, map_mul, y1CoordRingMap_algebraMap, y1CoordRingMap_algebraMap]
          | tmul c w =>
            obtain ⟨n, d, hd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) c
            refine ⟨d.1, nonZeroDivisors.ne_zero d.2, n • w, ?_⟩
            rw [y1CoordRingBaseChangeEquiv_tmul, ← hd, Algebra.smul_def, ← mul_assoc, ← map_mul,
              mul_comm (algebraMap A K d.1), mul_comm (IsLocalization.mk' K n d),
              IsLocalization.mk'_spec', Algebra.smul_def, map_mul, y1CoordRingMap_algebraMap]
        obtain ⟨a₁, ha₁, u₁, hu₁⟩ := hclear num
        obtain ⟨a₂, ha₂, u₂, hu₂⟩ := hclear den.1
        have hu₂_ne : a₁ • u₂ ≠ 0 := by
          intro h0
          have h1 := congrArg (y1CoordRingMap (algebraMap A K) L h4) h0
          rw [map_zero, Algebra.smul_def, map_mul, y1CoordRingMap_algebraMap, ← Algebra.smul_def,
            ← hu₂, smul_smul, ← map_mul] at h1
          have hne : algebraMap A K (a₁ * a₂) ≠ 0 := fun h ↦
            mul_ne_zero ha₁ ha₂ (IsFractionRing.injective A K (h.trans (map_zero _).symm))
          have h2 : algebraMap K (Y1CoordRing K L) (algebraMap A K (a₁ * a₂)) *
              (den : Y1CoordRing K L) = 0 := by
            simpa [Algebra.smul_def] using h1
          exact nonZeroDivisors.ne_zero den.2 ((mul_eq_zero.mp h2).resolve_left (by
            intro h; exact hne ((algebraMap K (Y1CoordRing K L)).injective
              (h.trans (map_zero _).symm))))
        refine ⟨⟨a₂ • u₁, ⟨a₁ • u₂, mem_nonZeroDivisors_of_ne_zero hu₂_ne⟩⟩, ?_⟩
        change IsLocalization.mk' (Y1FunctionField K L) num den *
            emb (a₁ • u₂) = emb (a₂ • u₁)
        have h1 : y1CoordRingMap (algebraMap A K) L h4 (a₁ • u₂) =
            algebraMap A K (a₁ * a₂) • (den : Y1CoordRing K L) := by
          rw [Algebra.smul_def, map_mul, y1CoordRingMap_algebraMap, ← Algebra.smul_def, ← hu₂,
            smul_smul, map_mul]
        have h2 : y1CoordRingMap (algebraMap A K) L h4 (a₂ • u₁) =
            algebraMap A K (a₁ * a₂) • num := by
          rw [Algebra.smul_def, map_mul, y1CoordRingMap_algebraMap, ← Algebra.smul_def, ← hu₁,
            smul_smul, mul_comm (algebraMap A K a₂), ← map_mul]
        change IsLocalization.mk' (Y1FunctionField K L) num den *
            algebraMap (Y1CoordRing K L) (Y1FunctionField K L)
              (y1CoordRingMap (algebraMap A K) L h4 (a₁ • u₂)) =
          algebraMap (Y1CoordRing K L) (Y1FunctionField K L)
            (y1CoordRingMap (algebraMap A K) L h4 (a₂ • u₁))
        rw [h1, h2, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
          mul_left_comm, mul_comm (IsLocalization.mk' _ num den), IsLocalization.mk'_spec',
          ← map_mul]
      · exact ⟨1, by simp [hemb_inj hab]⟩
    have hz_int_Y : IsIntegral (Y1CoordRing A L) z := by
      obtain ⟨P, hPm, hPe⟩ := hz
      refine ⟨P.map (y1JAlgHom A L).toRingHom, hPm.map _, ?_⟩
      rwa [Polynomial.eval₂_map]
    exact IsIntegrallyClosed.isIntegral_iff.mp hz_int_Y
  · rintro ⟨u, rfl⟩
    obtain ⟨P, hPm, hPe⟩ := (RingHom.IsIntegral.of_finite hfin) u
    refine ⟨P, hPm, ?_⟩
    have h1 := congrArg emb hPe
    rw [map_zero, Polynomial.hom_eval₂] at h1
    exact h1

/-- If `z` in a field `F` is integral over `A[u⁻¹]`, then `z * u^M` is integral over `A[u]` for
some `M : ℕ`. -/
private theorem exists_pow_mul_isIntegral_of_isIntegral_inv {A F : Type} [CommRing A] [Field F]
    (fA : A →+* F) {u : F} (hu : u ≠ 0) {z : F}
    (hz : let _ : Algebra A[X] F := (Polynomial.eval₂RingHom fA u⁻¹).toAlgebra
          IsIntegral A[X] z) :
    let _ : Algebra A[X] F := (Polynomial.eval₂RingHom fA u).toAlgebra
    ∃ M : ℕ, IsIntegral A[X] (z * u ^ M) := by
  let _ : Algebra A[X] F := (Polynomial.eval₂RingHom fA u).toAlgebra
  obtain ⟨P, hPm, hPe⟩ := hz
  let m := P.natDegree
  let M : ℕ := (Finset.range m).sup (fun i ↦ (P.coeff i).natDegree)
  let cQ (i : ℕ) : A[X] :=
    ∑ k ∈ Finset.range ((P.coeff i).natDegree + 1),
      Polynomial.C ((P.coeff i).coeff k) * Polynomial.X ^ (M * (m - i) - k)
  let Q : (A[X])[X] :=
    Polynomial.X ^ m + ∑ i ∈ Finset.range m, Polynomial.C (cQ i) * Polynomial.X ^ i
  have hQ_lt :
      (∑ i ∈ Finset.range m, Polynomial.C (cQ i) * Polynomial.X ^ i : (A[X])[X]).degree < m := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i hi ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  have hQm : Q.Monic := Polynomial.monic_X_pow_add hQ_lt
  refine ⟨M, Q, hQm, ?_⟩
  have hP_sum : z ^ m + ∑ i ∈ Finset.range m,
      Polynomial.eval₂ fA u⁻¹ (P.coeff i) * z ^ i = 0 := by
    have h0 := hPe
    change Polynomial.eval₂ (Polynomial.eval₂RingHom fA u⁻¹) z P = 0 at h0
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm] at h0
    simpa [m, hPm.coeff_natDegree] using h0
  have hmul0 := congrArg (· * u ^ (m * M)) hP_sum
  rw [zero_mul, add_mul, mul_comm m M, pow_mul, ← mul_pow, Finset.sum_mul] at hmul0
  rw [← hmul0]
  simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
  rw [← Polynomial.coe_eval₂RingHom, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  have hi_lt : i < m := Finset.mem_range.mp hi
  have hcQ_eval : Polynomial.eval₂ fA u (cQ i) =
      Polynomial.eval₂ fA u⁻¹ (P.coeff i) * u ^ (M * (m - i)) := by
    dsimp only [cQ]
    rw [← Polynomial.coe_eval₂RingHom, map_sum, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Polynomial.coe_eval₂RingHom]
    have hk_le : k ≤ (P.coeff i).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdeg_le : (P.coeff i).natDegree ≤ M :=
      Finset.le_sup (f := fun j ↦ (P.coeff j).natDegree) hi
    have hkM : k ≤ M * (m - i) :=
      (hk_le.trans hdeg_le).trans (Nat.le_mul_of_pos_right M (by omega))
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_assoc]
    congr 1
    rw [inv_pow]
    have hpow : u ^ (M * (m - i)) = u ^ k * u ^ (M * (m - i) - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkM]
    rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hu), one_mul]
  change Polynomial.eval₂ fA u (cQ i) * (z * u ^ M) ^ i =
    Polynomial.eval₂ fA u⁻¹ (P.coeff i) * z ^ i * (u ^ M) ^ m
  rw [hcQ_eval, mul_pow, ← pow_mul, ← pow_mul]
  have hexp : M * (m - i) + M * i = M * m := by
    rw [← mul_add, Nat.sub_add_cancel hi_lt.le]
  calc Polynomial.eval₂ fA u⁻¹ (P.coeff i) * u ^ (M * (m - i)) * (z ^ i * u ^ (M * i))
      = Polynomial.eval₂ fA u⁻¹ (P.coeff i) * z ^ i * (u ^ (M * (m - i)) * u ^ (M * i)) := by ring
    _ = Polynomial.eval₂ fA u⁻¹ (P.coeff i) * z ^ i * u ^ (M * m) := by rw [← pow_add, hexp]

private theorem isIntegral_of_ringHom_eq {R S : Type*} [CommRing R] [CommRing S]
    {f g : R →+* S} (hfg : f = g) {x : S}
    (hx : let _ : Algebra R S := f.toAlgebra; IsIntegral R x) :
    let _ : Algebra R S := g.toAlgebra
    IsIntegral R x := by
  subst hfg; exact hx

/-- Abstract overlap localization equivalence between the integral closure of `A[t]` (`t ↦ j⁻¹`)
localized away from `t` and an integrally closed `A[j]`-algebra `B` localized away from `j`. -/
private theorem exists_localizationAway_inf_equiv_abstract {A B F : Type} [CommRing A]
    [CommRing B] [IsDomain B] [Algebra A B] [Field F] (fA : A →+* F) (emb : B →+* F)
    (jB : B) (fInv : A[X] →+* F) (hemb_inj : Function.Injective emb)
    (hj_ne : emb jB ≠ 0) (hfInv_C : ∀ a : A, fInv (Polynomial.C a) = fA a)
    (hfInv_X : fInv Polynomial.X = (emb jB)⁻¹)
    (hemb_A : ∀ a : A, emb (algebraMap A B a) = fA a)
    (hchar : ∀ z : F,
      (let _ : Algebra A[X] F := (Polynomial.eval₂RingHom fA (emb jB)).toAlgebra
       IsIntegral A[X] z) ↔ z ∈ Set.range emb) :
    let _ : Algebra A[X] F := fInv.toAlgebra
    let Binf := integralClosure A[X] F
    let _ : Algebra A Binf := ((algebraMap A[X] Binf).comp Polynomial.C).toAlgebra
    ∃ e : Localization.Away (algebraMap A[X] Binf Polynomial.X) ≃ₐ[A]
      Localization.Away jB,
      e (algebraMap Binf (Localization.Away (algebraMap A[X] Binf Polynomial.X))
          (algebraMap A[X] Binf Polynomial.X)) *
        algebraMap B (Localization.Away jB) jB = 1 := by
  let jF : F := emb jB
  have hfInv_eq : fInv = Polynomial.eval₂RingHom fA jF⁻¹ := by
    apply Polynomial.ringHom_ext
    · intro a; rw [hfInv_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    · rw [hfInv_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  let _ : Algebra A[X] F := fInv.toAlgebra
  let Binf := integralClosure A[X] F
  let _ : Algebra A Binf := ((algebraMap A[X] Binf).comp Polynomial.C).toAlgebra
  let tB : Binf := algebraMap A[X] Binf Polynomial.X
  have ht_val : (tB : F) = jF⁻¹ := by
    change fInv Polynomial.X = jF⁻¹
    exact hfInv_X
  let i1 : Localization.Away tB →+* F :=
    IsLocalization.Away.lift tB (g := Binf.val.toRingHom)
      (by change IsUnit (tB : F); rw [ht_val]; exact (inv_ne_zero hj_ne).isUnit)
  let i2 : Localization.Away jB →+* F :=
    IsLocalization.Away.lift jB (g := emb) hj_ne.isUnit
  have hi1_alg : ∀ z : Binf, i1 (algebraMap Binf (Localization.Away tB) z) = (z : F) :=
    fun z ↦ IsLocalization.Away.lift_eq tB _ z
  have hi2_alg : ∀ y : B, i2 (algebraMap B (Localization.Away jB) y) = emb y :=
    fun y ↦ IsLocalization.Away.lift_eq jB hj_ne.isUnit y
  have hi1_inj : Function.Injective i1 :=
    (IsLocalization.lift_injective_iff _).mpr fun a b ↦
      ⟨fun h ↦ by
        have h0 : algebraMap (Binf : Type) (Localization.Away tB) (a - b) = 0 := by
          rw [(algebraMap (Binf : Type) (Localization.Away tB)).map_sub, h, sub_self]
        obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers tB) _ _).mp h0
        have ht_ne : (tB : Binf) ^ n ≠ 0 := pow_ne_zero n fun ht0 ↦ by
          have := congrArg Subtype.val ht0; rw [ht_val] at this; exact inv_ne_zero hj_ne this
        exact congrArg Subtype.val (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left ht_ne)),
       fun h ↦ congrArg (algebraMap (Binf : Type) (Localization.Away tB)) (Subtype.ext h)⟩
  have hi2_inj : Function.Injective i2 :=
    (IsLocalization.lift_injective_iff _).mpr fun a b ↦
      ⟨fun h ↦ by
        have h0 : algebraMap B (Localization.Away jB) (a - b) = 0 := by
          rw [(algebraMap B (Localization.Away jB)).map_sub, h, sub_self]
        obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
          (IsLocalization.map_eq_zero_iff (Submonoid.powers jB) _ _).mp h0
        have hjB_ne : jB ^ n ≠ 0 := pow_ne_zero n fun h0 ↦
          hj_ne (by rw [h0, map_zero])
        exact congrArg emb (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left hjB_ne)),
       fun h ↦ congrArg (algebraMap B (Localization.Away jB)) (hemb_inj h)⟩
  have hinv2 : i2 (IsLocalization.Away.invSelf (S := Localization.Away jB) jB) = jF⁻¹ := by
    apply mul_left_cancel₀ hj_ne
    rw [mul_inv_cancel₀ hj_ne]
    have hj_eq : jF = i2 (algebraMap B (Localization.Away jB) jB) := (hi2_alg jB).symm
    change jF * _ = 1
    rw [hj_eq, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hinv1 : i1 (IsLocalization.Away.invSelf (S := Localization.Away tB) tB) = jF := by
    apply mul_left_cancel₀ (inv_ne_zero hj_ne)
    rw [inv_mul_cancel₀ hj_ne, ← ht_val]
    have ht_eq : (tB : F) = i1 (algebraMap (Binf : Type) (Localization.Away tB) tB) :=
      (hi1_alg tB).symm
    rw [ht_eq, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hrange_eq : Set.range i1 = Set.range i2 := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨⟨x, ⟨s, n, hs⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers tB) w
      have hw : i1 w = x.1 * jF ^ n := by
        have h1 := congrArg i1 hx
        rw [map_mul, hi1_alg, hi1_alg] at h1
        change i1 w * (s : F) = x.1 at h1
        rw [← hs, Subalgebra.coe_pow, ht_val, inv_pow] at h1
        calc i1 w = i1 w * (jF ^ n)⁻¹ * jF ^ n := by
              rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hj_ne), mul_one]
          _ = x.1 * jF ^ n := by rw [h1]
      have hx_int : let _ : Algebra A[X] F := (Polynomial.eval₂RingHom fA jF⁻¹).toAlgebra
          IsIntegral A[X] x.1 :=
        isIntegral_of_ringHom_eq hfInv_eq x.2
      obtain ⟨M, hM⟩ := exists_pow_mul_isIntegral_of_isIntegral_inv fA hj_ne hx_int
      obtain ⟨y, hy⟩ := (hchar (x.1 * jF ^ M)).mp hM
      refine ⟨algebraMap B (Localization.Away jB) (y * jB ^ n) *
        (IsLocalization.Away.invSelf (S := Localization.Away jB) jB) ^ M, ?_⟩
      rw [map_mul, map_pow, hinv2, hw, hi2_alg, map_mul, map_pow, hy, inv_pow]
      change x.1 * jF ^ M * jF ^ n * (jF ^ M)⁻¹ = x.1 * jF ^ n
      rw [mul_assoc (x.1 * jF ^ M), mul_comm (jF ^ n), ← mul_assoc, mul_assoc x.1,
        mul_inv_cancel₀ (pow_ne_zero M hj_ne), mul_one]
    · rintro ⟨w, rfl⟩
      obtain ⟨⟨y, ⟨s, n, hs⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers jB) w
      have hw : i2 w = emb y * (jF⁻¹) ^ n := by
        have h1 := congrArg i2 hy
        rw [map_mul, hi2_alg, hi2_alg] at h1
        change i2 w * emb s = emb y at h1
        rw [← hs, map_pow] at h1
        change i2 w * jF ^ n = emb y at h1
        rw [inv_pow]
        calc i2 w = i2 w * jF ^ n * (jF ^ n)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hj_ne), mul_one]
          _ = emb y * (jF ^ n)⁻¹ := by rw [h1]
      have hy_int : let _ : Algebra A[X] F := (Polynomial.eval₂RingHom fA (jF⁻¹)⁻¹).toAlgebra
          IsIntegral A[X] (emb y) := by
        rw [inv_inv]
        exact (hchar (emb y)).mpr ⟨y, rfl⟩
      obtain ⟨M, hM⟩ := exists_pow_mul_isIntegral_of_isIntegral_inv fA (inv_ne_zero hj_ne) hy_int
      have hM_inf : emb y * (jF⁻¹) ^ M ∈ Binf := isIntegral_of_ringHom_eq hfInv_eq.symm hM
      let x : Binf := ⟨emb y * (jF⁻¹) ^ M, hM_inf⟩
      refine ⟨algebraMap Binf (Localization.Away tB) (x * tB ^ n) *
        (IsLocalization.Away.invSelf (S := Localization.Away tB) tB) ^ M, ?_⟩
      rw [map_mul, map_pow, hinv1, hw, hi1_alg]
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, x, ht_val, inv_pow]
      rw [mul_assoc (emb y * (jF ^ M)⁻¹), mul_comm ((jF ^ n)⁻¹), ← mul_assoc, mul_assoc (emb y),
        inv_mul_cancel₀ (pow_ne_zero M hj_ne), mul_one]
  have hex : ∀ u : Localization.Away tB, ∃ v : Localization.Away jB, i2 v = i1 u := fun u ↦
    (Set.ext_iff.mp hrange_eq (i1 u)).mp ⟨u, rfl⟩
  choose f hf using hex
  have hex_inv : ∀ v : Localization.Away jB, ∃ u : Localization.Away tB, i1 u = i2 v := fun v ↦
    (Set.ext_iff.mp hrange_eq (i2 v)).mpr ⟨v, rfl⟩
  choose g hg using hex_inv
  refine ⟨
    { toFun := f
      invFun := g
      left_inv := fun u ↦ hi1_inj (by rw [hg, hf])
      right_inv := fun v ↦ hi2_inj (by rw [hf, hg])
      map_mul' := fun u₁ u₂ ↦ hi2_inj (by rw [map_mul, hf, hf, hf, map_mul])
      map_add' := fun u₁ u₂ ↦ hi2_inj (by rw [map_add, hf, hf, hf, map_add])
      commutes' := fun a ↦ hi2_inj <| by
        rw [hf]
        have h1 : i1 (algebraMap A (Localization.Away tB) a) = fA a := by
          rw [IsScalarTower.algebraMap_apply A Binf (Localization.Away tB)]
          change i1 (algebraMap Binf (Localization.Away tB)
            (algebraMap A[X] Binf (Polynomial.C a))) = _
          rw [hi1_alg]
          exact hfInv_C a
        have h2 : i2 (algebraMap A (Localization.Away jB) a) = fA a := by
          rw [IsScalarTower.algebraMap_apply A B (Localization.Away jB), hi2_alg]
          exact hemb_A a
        exact h1.trans h2.symm }, ?_⟩
  apply hi2_inj
  rw [map_mul, map_one]
  change i2 (f (algebraMap Binf (Localization.Away tB) tB)) *
    i2 (algebraMap B (Localization.Away jB) jB) = 1
  rw [hf, hi1_alg, hi2_alg]
  change (tB : F) * jF = 1
  rw [ht_val, inv_mul_cancel₀ hj_ne]

/-- Overlap localization equivalence between the ring at infinity localized away from `t = X` and
`Y1CoordRing A L` localized away from `j`, over any regular domain `A` with fraction field `K`. -/
private theorem exists_localizationAway_inf_equiv_coord {A K : Type} [CommRing A] [IsDomain A]
    [IsRegularRing A] [Field K] [Algebra A K] [IsFractionRing A K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLA : IsUnit (L : A))
    (hfin : (y1JAlgHom A L).toRingHom.Finite)
    (fInv : A[X] →+* Y1FunctionField K L)
    (hfInv_C : ∀ a : A, fInv (Polynomial.C a) =
      algebraMap K (Y1FunctionField K L) (algebraMap A K a))
    (hfInv_X :
      let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
      fInv Polynomial.X =
        (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L))⁻¹) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    let _ : Algebra A[X] (Y1FunctionField K L) := fInv.toAlgebra
    let Binf := integralClosure A[X] (Y1FunctionField K L)
    let _ : Algebra A Binf := ((algebraMap A[X] Binf).comp Polynomial.C).toAlgebra
    ∃ e : Localization.Away (algebraMap A[X] Binf Polynomial.X) ≃ₐ[A]
      Localization.Away (y1JInvariant A L),
      e (algebraMap Binf (Localization.Away (algebraMap A[X] Binf Polynomial.X))
          (algebraMap A[X] Binf Polynomial.X)) *
        algebraMap (Y1CoordRing A L) (Localization.Away (y1JInvariant A L))
          (y1JInvariant A L) = 1 := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  have hinj_coord : Function.Injective (y1CoordRingMap (algebraMap A K) L h4) :=
    injective_y1CoordRingMap_of_flat_injective (algebraMap A K) (IsFractionRing.injective A K)
      L h4 hLA
  have _ : IsDomain (Y1CoordRing A L) := hinj_coord.isDomain (y1CoordRingMap (algebraMap A K) L h4)
  let FK := Y1FunctionField K L
  let fA : A →+* FK := (algebraMap K FK).comp (algebraMap A K)
  let emb : Y1CoordRing A L →+* FK :=
    (algebraMap (Y1CoordRing K L) FK).comp (y1CoordRingMap (algebraMap A K) L h4)
  have hjF_eq : emb (y1JInvariant A L) =
      algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L) := by
    change algebraMap (Y1CoordRing K L) FK
      (y1CoordRingMap (algebraMap A K) L h4 (y1JInvariant A L)) = _
    rw [y1CoordRingMap_y1JInvariant]
  have hj_ne : emb (y1JInvariant A L) ≠ 0 := fun h0 ↦ by
    have htr := transcendental_y1JInvariant_of_ringHom_complex φℂ L h4
    have h1 : y1JInvariant K L = 0 := by
      have h2 : algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L) = 0 :=
        hjF_eq.symm.trans h0
      exact IsLocalization.injective (Y1FunctionField K L)
        (le_refl (nonZeroDivisors (Y1CoordRing K L))) (h2.trans (map_zero _).symm)
    exact Polynomial.X_ne_zero ((transcendental_iff.mp htr) Polynomial.X (by simp [h1]))
  have hemb_A : ∀ a : A, emb (algebraMap A (Y1CoordRing A L) a) = fA a := fun a ↦ by
    change algebraMap (Y1CoordRing K L) FK
      (y1CoordRingMap (algebraMap A K) L h4 (algebraMap A (Y1CoordRing A L) a)) = _
    rw [y1CoordRingMap_algebraMap, ← IsScalarTower.algebraMap_apply K (Y1CoordRing K L) FK]
    rfl
  have hemb_j : emb.comp (y1JAlgHom A L).toRingHom =
      Polynomial.eval₂RingHom fA (emb (y1JInvariant A L)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [← Polynomial.algebraMap_eq, (y1JAlgHom A L).commutes]
      exact hemb_A a
    · simp [y1JAlgHom_X]
  obtain ⟨hemb_inj, hchar⟩ := isIntegralClosure_y1CoordRing_over_base φℂ L h4 hLA hfin
  exact exists_localizationAway_inf_equiv_abstract (A := A) (B := Y1CoordRing A L) (F := FK)
    fA emb (y1JInvariant A L) fInv hemb_inj hj_ne hfInv_C
    (hfInv_X.trans (congrArg Inv.inv hjF_eq.symm)) hemb_A (fun z ↦ by
      constructor
      · intro hz
        exact (hchar z).mp (isIntegral_of_ringHom_eq hemb_j.symm hz)
      · intro hz
        exact isIntegral_of_ringHom_eq hemb_j ((hchar z).mpr hz))

/-- Overlap localization over `D = CycloBase L`: inverting `t = X` in `Y1InfRingCyclo L h4` is
isomorphic as a `D`-algebra to inverting `j = y1JInvariant D L` in `Y1CoordRing D L`, sending
`t ↦ j⁻¹`. -/
theorem exists_y1InfRingCyclo_away_equiv_y1CoordRing_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    ∃ e : Localization.Away (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X) ≃ₐ[D]
      Localization.Away (y1JInvariant D L),
      e (algebraMap (Y1InfRingCyclo L h4)
          (Localization.Away (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X))
          (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X)) *
        algebraMap (Y1CoordRing D L) (Localization.Away (y1JInvariant D L))
          (y1JInvariant D L) = 1 := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  have hLD : IsUnit (L : D) := by simpa only [map_natCast] using hLR.map (awayIntToCycloBase L)
  have hfin_D : (y1JAlgHom D L).toRingHom.Finite := by
    let _ : Algebra R[X] D[X] := Polynomial.algebra R D
    let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L).toRingHom.toAlgebra
    let _ : Algebra D[X] (Y1CoordRing D L) := (y1JAlgHom D L).toRingHom.toAlgebra
    have _ : Module.Finite R[X] (Y1CoordRing R L) :=
      RingHom.finite_algebraMap.mp (ringHomFinite_y1JAlgHom_away L h4)
    obtain ⟨eP, -⟩ := exists_y1CoordRingBaseChangeOverPolyEquiv (R := R) (S := D) L h4 hLR
    have _ : Module.Finite D[X] (D[X] ⊗[R[X]] Y1CoordRing R L) := inferInstance
    exact RingHom.finite_algebraMap.mpr (Module.Finite.equiv eP.toLinearEquiv)
  exact exists_localizationAway_inf_equiv_coord (A := D) (K := CycloField L)
    (cycloFieldToComplex L) L h4 hLD hfin_D (y1InvJPolyHomCyclo L h4)
    (y1InvJPolyHomCyclo_C L h4) (y1InvJPolyHomCyclo_X L h4)

/-- Overlap localization over `R = Localization.Away (L : ℤ)`: inverting `t = X` in
`Y1InfRing L h4` is isomorphic as an `R`-algebra to inverting `j = y1JInvariant R L` in
`Y1CoordRing R L`, sending `t ↦ j⁻¹`. -/
theorem exists_y1InfRing_away_equiv_y1CoordRing_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let R := Localization.Away (L : ℤ)
    let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    let _ : Algebra R (Y1InfRing L h4) :=
      ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
    ∃ e : Localization.Away (algebraMap R[X] (Y1InfRing L h4) Polynomial.X) ≃ₐ[R]
      Localization.Away (y1JInvariant R L),
      e (algebraMap (Y1InfRing L h4)
          (Localization.Away (algebraMap R[X] (Y1InfRing L h4) Polynomial.X))
          (algebraMap R[X] (Y1InfRing L h4) Polynomial.X)) *
        algebraMap (Y1CoordRing R L) (Localization.Away (y1JInvariant R L))
          (y1JInvariant R L) = 1 := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let R := Localization.Away (L : ℤ)
  have _ : IsDomain R :=
    (localizationAwayIntToRat_injective L).isDomain (localizationAwayIntToRat L)
  have _ : IsPrincipalIdealRing R :=
    isPrincipalIdealRing_of_isLocalization (Submonoid.powers (L : ℤ))
  let _ : Algebra R ℚ := (localizationAwayIntToRat L).toAlgebra
  have _ : IsFractionRing R ℚ := by
    refine ⟨fun s ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero s.2
        (localizationAwayIntToRat_injective L (h0.trans (map_zero _).symm)),
      fun q ↦ ?_, fun hab ↦ ⟨1, by simp [localizationAwayIntToRat_injective L hab]⟩⟩
    have hd_ne : (algebraMap ℤ R (q.den : ℤ)) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (localizationAwayIntToRat L) h0
      rw [map_zero] at h1
      have h2 : localizationAwayIntToRat L (algebraMap ℤ R (q.den : ℤ)) = (q.den : ℚ) := by
        have h := congrArg (fun g : ℤ →+* ℚ ↦ g (q.den : ℤ))
          (RingHom.ext_int ((localizationAwayIntToRat L).comp (algebraMap ℤ R)) (Int.castRingHom ℚ))
        exact h
      rw [h2] at h1
      exact Nat.cast_ne_zero.mpr q.den_nz h1
    refine ⟨⟨algebraMap ℤ R q.num,
      ⟨algebraMap ℤ R (q.den : ℤ), mem_nonZeroDivisors_of_ne_zero hd_ne⟩⟩, ?_⟩
    have hz : ∀ n : ℤ, localizationAwayIntToRat L (algebraMap ℤ R n) = (n : ℚ) := fun n ↦
      congrArg (fun g : ℤ →+* ℚ ↦ g n)
        (RingHom.ext_int ((localizationAwayIntToRat L).comp (algebraMap ℤ R)) (Int.castRingHom ℚ))
    change q * localizationAwayIntToRat L (algebraMap ℤ R (q.den : ℤ)) =
      localizationAwayIntToRat L (algebraMap ℤ R q.num)
    rw [hz, hz, Int.cast_natCast, Rat.mul_den_eq_num]
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  exact exists_localizationAway_inf_equiv_coord (A := R) (K := ℚ)
    (algebraMap ℚ ℂ) L h4 hLR (ringHomFinite_y1JAlgHom_away L h4)
    (y1InvJPolyHom L h4) (y1InvJPolyHom_C L h4) (y1InvJPolyHom_X L h4)

end OverlapLocalization

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
