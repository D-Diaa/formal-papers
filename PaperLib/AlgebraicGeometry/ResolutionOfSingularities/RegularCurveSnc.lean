module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularCurveBlowup
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceBlowupTower

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupStalkChart
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ProjectiveConsequences
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Regular Normal Crossings Resolution of Regular Curve Unions on Regular Surfaces

This module resolves pairwise tangencies and higher-multiplicity intersections among regular
curve components on any regular Noetherian surface `Y` (`topologicalKrullDim Y ≤ 2`) by a finite
sequence of closed-point blowups (`IsPointBlowupTower`).

## Main results

1. `RegularCurveClosed`, `nonRNCLocus`, `stalkExcess`, `globalExcess`: global non-RNC locus and
   contact excess for a nowhere-dense closed subset `S ⊆ Y` whose coheight-2 minimal primes are
   all regular curves.
2. `finite_nonRNCLocus`: finiteness of `nonRNCLocus S` on any regular Noetherian surface (without
   assuming `IsJ2Scheme`).
3. `pointBlowup_step_props`: under a closed-point blowup at `y ∈ nonRNCLocus S`,
   `RegularCurveClosed` is preserved, `globalExcess` strictly drops whenever `0 < stalkExcess S y`,
   and when `stalkExcess S y = 0` both `globalExcess` is preserved and `(nonRNCLocus S).ncard`
   drops.
4. `exists_pointBlowupTower_isRegularNormalCrossings_of_regularCurves`: two-stage point-blowup
   induction producing a point-blowup tower `f : Z ⟶ Y` making the reduced total transform
   `f⁻¹'(S) ∪ f.exceptionalLocus` a regular normal crossings divisor, isomorphic over every open
   where `S` is already RNC.
-/

public section

universe u

open CategoryTheory Limits IsLocalRing TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra

namespace AlgebraicGeometry

section GlobalLocus

variable {Y : Scheme.{u}}

/-- A closed subset `S ⊆ Y` has regular curve branches at every coheight-2 point if every minimal
prime of `(vanishingIdeal S).stalkIdeal y` is a `RegularCurve`. -/
def RegularCurveClosed (S : Closeds Y) : Prop :=
  ∀ y : Y, Order.coheight y = 2 →
    ∀ p ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes, RegularCurve p

/-- The locus of points `y : Y` where `(vanishingIdeal S).stalkIdeal y` fails to be locally RNC. -/
def nonRNCLocus (S : Closeds Y) : Set Y :=
  {y : Y | ¬ IsLocalRNC ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y)}

/-- Stalk contact excess of `vanishingIdeal S` at a point `y : Y`. -/
noncomputable def stalkExcess [IsLocallyNoetherian Y] (S : Closeds Y) (y : Y) : ℕ :=
  idealContactExcess ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y)

/-- Global contact excess of `S` on `Y`, summed over all points of `Y`. -/
noncomputable def globalExcess [IsLocallyNoetherian Y] (S : Closeds Y) : ℕ :=
  ∑ᶠ y : Y, stalkExcess S y

@[simp] theorem mem_nonRNCLocus_iff (S : Closeds Y) (y : Y) :
    y ∈ nonRNCLocus S ↔ ¬ IsLocalRNC ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y) := by
  rfl

@[simp] theorem stalkExcess_eq_idealContactExcess [IsLocallyNoetherian Y]
    (S : Closeds Y) (y : Y) :
    stalkExcess S y =
      idealContactExcess ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y) := by
  rfl

/-- `vanishingIdeal S` is radical everywhere, so every stalk ideal is radical. -/
private lemma isRadical_stalkIdeal_vanishingIdeal (S : Closeds Y) (y : Y) :
    ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).IsRadical := by
  rw [← Ideal.radical_eq_iff, ← stalkIdeal_radical]
  have hrad : (Scheme.IdealSheafData.vanishingIdeal S).radical =
      Scheme.IdealSheafData.vanishingIdeal S :=
    (Scheme.IdealSheafData.vanishingIdeal_support).symm.trans
      (congrArg Scheme.IdealSheafData.vanishingIdeal
        (Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal S)))
  rw [hrad]

/-- Every point in `nonRNCLocus S` lies in `S`. -/
theorem mem_of_mem_nonRNCLocus {S : Closeds Y} {y : Y} (hy : y ∈ nonRNCLocus S) :
    y ∈ (S : Set Y) := by
  by_contra hnot
  apply hy
  obtain ⟨U, hU, hyU, hUsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨(S : Set Y)ᶜ, S.isClosed.isOpen_compl⟩) hnot
  have hid : (Scheme.IdealSheafData.vanishingIdeal S).ideal ⟨U, hU⟩ = ⊤ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal, eq_top_iff]
    intro a _
    rw [PrimeSpectrum.mem_vanishingIdeal]
    intro p hp
    exact False.elim (hUsub (hU.range_fromSpec.le ⟨p, rfl⟩) hp)
  have htop : (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y = ⊤ := by
    rw [(Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal_eq_map_germ ⟨U, hU⟩ y hyU, hid,
      Ideal.map_top]
  exact ⟨0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, by
    rw [htop, Fin.prod_univ_zero, Ideal.span_singleton_one]⟩

/-- On a regular surface with dense `Sᶜ`, every point in `nonRNCLocus S` has coheight `2`. -/
theorem coheight_eq_two_of_mem_nonRNCLocus [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y} (hS : Dense (S.compl : Set Y))
    {y : Y} (hy : y ∈ nonRNCLocus S) : Order.coheight y = 2 := by
  have _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hle : ringKrullDim (Y.presheaf.stalk y) ≤ 2 := ringKrullDim_stalk_le_two hdim y
  apply WithBot.coe_injective
  rw [← ringKrullDim_stalk_eq_coheight]
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    have hdense : Dense ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) := by
      have hEq : ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) =
          (S.compl : Set Y) := by
        simp [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rwa [hEq]
    have hne : (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y ≠ ⊥ :=
      stalkIdeal_ne_bot_of_dense_support_compl hdense y
    exact hy (isLocalRNC_and_excess_zero_of_dim_le_one (Order.le_of_lt_succ hlt)
      (isRadical_stalkIdeal_vanishingIdeal S y) hne).1
  · exact heq

/-- On a regular surface with dense `Sᶜ` and `RegularCurveClosed S`, `stalkExcess S y = 0` outside
`nonRNCLocus S`. -/
theorem support_stalkExcess_subset [IsRegular Y] (hdim : topologicalKrullDim Y ≤ 2)
    {S : Closeds Y} (hS : Dense (S.compl : Set Y)) (hreg : RegularCurveClosed S) :
    Function.support (stalkExcess S) ⊆ nonRNCLocus S := by
  intro y hy hRNC
  rw [Function.mem_support] at hy
  have _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hle : ringKrullDim (Y.presheaf.stalk y) ≤ 2 := ringKrullDim_stalk_le_two hdim y
  rcases hle.lt_or_eq with hlt | heq
  · have hdense : Dense ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) := by
      have hEq : ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) =
          (S.compl : Set Y) := by
        simp [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rwa [hEq]
    exact hy (isLocalRNC_and_excess_zero_of_dim_le_one (Order.le_of_lt_succ hlt)
      (isRadical_stalkIdeal_vanishingIdeal S y)
      (stalkIdeal_ne_bot_of_dense_support_compl hdense y)).2
  · have hy_co : Order.coheight y = 2 := WithBot.coe_injective (by
      rw [← ringKrullDim_stalk_eq_coheight]; exact heq)
    exact hy ((isLocalRNC_iff_minimalPrimes heq (isRadical_stalkIdeal_vanishingIdeal S y)
      (hreg y hy_co)).mp hRNC).2

/-- Helper: under localization `R → S` at `Q.primeCompl`, contraction sends minimal primes of
`J.map (algebraMap R S)` to minimal primes of `J` contained in `Q`. -/
private lemma comap_minimalPrime_atPrime {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {Q J : Ideal R} [Q.IsPrime] [IsLocalization Q.primeCompl S]
    {p : Ideal S} (hp : p ∈ (J.map (algebraMap R S)).minimalPrimes) :
    p.comap (algebraMap R S) ∈ J.minimalPrimes ∧ p.comap (algebraMap R S) ≤ Q ∧
    (p.comap (algebraMap R S)).map (algebraMap R S) = p := by
  have hmap_comap : ∀ K : Ideal S, (K.comap (algebraMap R S)).map (algebraMap R S) = K := fun K ↦ by
    refine le_antisymm Ideal.map_comap_le fun z hz ↦ ?_
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl z
    have hr : algebraMap R S r ∈ K := by
      rw [← IsLocalization.mk'_spec S r s]; exact K.mul_mem_right _ hz
    obtain ⟨u, hu⟩ := (IsLocalization.map_units S s).exists_left_inv
    have hmk : IsLocalization.mk' S r s = u * algebraMap R S r := by
      rw [← IsLocalization.mk'_spec S r s, mul_comm u, mul_assoc, mul_comm _ u, hu, mul_one]
    rw [hmk]
    exact Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem _ hr)
  have hcomap_map : ∀ {P : Ideal R}, P.IsPrime → P ≤ Q →
      (P.map (algebraMap R S)).comap (algebraMap R S) = P := fun {P} hP hPQ ↦ by
    refine le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map
    obtain ⟨⟨⟨i, hi⟩, ⟨r, hr⟩⟩, hEq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff Q.primeCompl S).mp ha
    have hmul : algebraMap R S (r * a) = algebraMap R S i := by rw [map_mul, mul_comm]; exact hEq
    obtain ⟨⟨c, hc⟩, hcEq⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hmul
    have hmem : c * (r * a) ∈ P := hcEq.symm ▸ P.mul_mem_left c hi
    have hra : r * a ∈ P := (hP.mem_or_mem hmem).resolve_left fun hcP ↦ hc (hPQ hcP)
    exact (hP.mem_or_mem hra).resolve_left fun hrP ↦ hr (hPQ hrP)
  have hleQ : p.comap (algebraMap R S) ≤ Q := fun r hr ↦ by
    by_contra hrQ
    have hu : IsUnit (algebraMap R S r) := IsLocalization.map_units S (⟨r, hrQ⟩ : Q.primeCompl)
    exact hp.1.1.ne_top (Ideal.eq_top_of_isUnit_mem p hr hu)
  refine ⟨⟨⟨hp.1.1.comap _, Ideal.le_comap_map.trans (Ideal.comap_mono hp.1.2)⟩, ?_⟩,
    hleQ, hmap_comap p⟩
  intro P ⟨hP_prime, hJP⟩ hPle
  have hdisj : Disjoint (Q.primeCompl : Set R) (P : Set R) :=
    Set.disjoint_left.mpr fun r hr hrP ↦ hr (hleQ (hPle hrP))
  have hp'_prime : (P.map (algebraMap R S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl S P hP_prime hdisj
  have hp'_le : P.map (algebraMap R S) ≤ p :=
    (Ideal.map_mono hPle).trans (le_of_eq (hmap_comap p))
  have hp_le' : p ≤ P.map (algebraMap R S) := hp.2 ⟨hp'_prime, Ideal.map_mono hJP⟩ hp'_le
  exact (Ideal.comap_mono hp_le').trans (le_of_eq (hcomap_map hP_prime (hPle.trans hleQ)))

/-- On a regular Noetherian surface `Y`, `nonRNCLocus S` is finite for any nowhere-dense closed
`S` with `RegularCurveClosed S` (without assuming `IsJ2Scheme`). -/
theorem finite_nonRNCLocus [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y}
    (hS : Dense (S.compl : Set Y)) (hreg : RegularCurveClosed S) :
    (nonRNCLocus S).Finite := by
  classical
  have hfin_aff : ∀ U : Y.affineOpens, (nonRNCLocus S ∩ (U.1 : Set Y)).Finite := by
    intro U
    let R := Γ(Y, U.1)
    have _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
    have hdimR : ringKrullDim R ≤ 2 := by
      rw [ringKrullDim_le_iff_height_le]
      intro Q hQ
      let q : PrimeSpectrum R := ⟨Q, hQ⟩
      let y : Y := U.2.fromSpec q
      have hyU : y ∈ U.1 := U.2.range_fromSpec.le ⟨q, rfl⟩
      have _ : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
      have hq_eq : U.2.primeIdealOf ⟨y, hyU⟩ = q :=
        U.2.fromSpec.isOpenEmbedding.injective (U.2.fromSpec_primeIdealOf ⟨y, hyU⟩)
      let _ : Algebra R (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hyU).hom.toAlgebra
      have _ : IsLocalization Q.primeCompl (Y.presheaf.stalk y) := by
        have hloc := U.2.isLocalization_stalk ⟨y, hyU⟩
        rwa [hq_eq] at hloc
      have hht := IsLocalization.AtPrime.ringKrullDim_eq_height Q (Y.presheaf.stalk y)
      have hle := ringKrullDim_stalk_le_two hdim y
      rw [hht] at hle
      exact hle
    let J : Ideal R := (Scheme.IdealSheafData.vanishingIdeal S).ideal U
    let M : Set (Ideal R) :=
      ⋃ P₁ ∈ J.minimalPrimes, ⋃ P₂ ∈ J.minimalPrimes \ {P₁}, (P₁ ⊔ P₂).minimalPrimes
    have hM_fin : M.Finite :=
      (J.finite_minimalPrimes_of_isNoetherianRing R).biUnion fun P₁ _ ↦
        ((J.finite_minimalPrimes_of_isNoetherianRing R).sdiff).biUnion fun P₂ _ ↦
          (P₁ ⊔ P₂).finite_minimalPrimes_of_isNoetherianRing R
    have hsub : (fun z : {y : Y // y ∈ U.1} ↦ (U.2.primeIdealOf z).asIdeal) ''
        {z : {y : Y // y ∈ U.1} | z.1 ∈ nonRNCLocus S} ⊆ M := by
      rintro _ ⟨⟨y, hyU⟩, hyNC, rfl⟩
      have hy_co : Order.coheight y = 2 := coheight_eq_two_of_mem_nonRNCLocus hdim hS hyNC
      have _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
      have hdim_y : ringKrullDim (Y.presheaf.stalk y) = 2 := by
        rw [ringKrullDim_stalk_eq_coheight, hy_co]; rfl
      let I_y := (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y
      have htwo : 2 ≤ I_y.minimalPrimes.ncard := by
        by_contra hlt
        have hle1 : I_y.minimalPrimes.ncard ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
        have htrans : ∀ p ∈ I_y.minimalPrimes, ∀ q ∈ I_y.minimalPrimes, p ≠ q →
            curveContact p q = 1 := fun p hp q hq hpq ↦ by
          have hsub_pair : ({p, q} : Set (Ideal (Y.presheaf.stalk y))) ⊆ I_y.minimalPrimes :=
            Set.pair_subset hp hq
          have h2le := Set.ncard_le_ncard hsub_pair
            (I_y.finite_minimalPrimes_of_isNoetherianRing _)
          rw [Set.ncard_pair hpq] at h2le
          omega
        exact hyNC (exists_localRNC_of_minimalPrimes hdim_y
          (isRadical_stalkIdeal_vanishingIdeal S y) (hreg y hy_co) htrans
          (le_trans hle1 (by decide)))
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ :=
        (Set.one_lt_ncard (I_y.finite_minimalPrimes_of_isNoetherianRing _)).mp
          (by omega : 1 < I_y.minimalPrimes.ncard)
      let Q := U.2.primeIdealOf ⟨y, hyU⟩
      let _ : Algebra R (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hyU).hom.toAlgebra
      have _ : IsLocalization Q.asIdeal.primeCompl (Y.presheaf.stalk y) :=
        U.2.isLocalization_stalk ⟨y, hyU⟩
      have hIy_map : I_y = J.map (algebraMap R (Y.presheaf.stalk y)) :=
        (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal_eq_map_germ U y hyU
      have hp₁_reg : RegularCurve p₁ := hreg y hy_co p₁ hp₁
      rw [hIy_map] at hp₁ hp₂
      obtain ⟨hP₁_min, hP₁_Q, hP₁_map⟩ := comap_minimalPrime_atPrime (Q := Q.asIdeal) hp₁
      obtain ⟨hP₂_min, hP₂_Q, hP₂_map⟩ := comap_minimalPrime_atPrime (Q := Q.asIdeal) hp₂
      let P₁ := p₁.comap (algebraMap R (Y.presheaf.stalk y))
      let P₂ := p₂.comap (algebraMap R (Y.presheaf.stalk y))
      have hP₁₂ : P₁ ≠ P₂ := fun hEq ↦ hp₁₂ (by
        rw [← hP₁_map, ← hP₂_map]; exact congrArg (Ideal.map _) hEq)
      have hP₀_ex : ∃ P₀ : Ideal R, P₀.IsPrime ∧ P₀ < P₁ := by
        let P₀ : Ideal R :=
          (⊥ : Ideal (Y.presheaf.stalk y)).comap (algebraMap R (Y.presheaf.stalk y))
        have hP₀_prime : P₀.IsPrime := Ideal.isPrime_bot.comap _
        have hP₀_le : P₀ ≤ P₁ := Ideal.comap_mono bot_le
        refine ⟨P₀, hP₀_prime, lt_of_le_of_ne hP₀_le fun hEq ↦ ?_⟩
        have hmap0 : P₀.map (algebraMap R (Y.presheaf.stalk y)) = ⊥ :=
          le_bot_iff.mp Ideal.map_comap_le
        have hp₁_bot : p₁ = ⊥ := by
          rw [← hP₁_map]; exact (congrArg (Ideal.map _) hEq.symm).trans hmap0
        exact hp₁_reg.ne_bot hp₁_bot
      obtain ⟨P₀, hP₀_prime, hP₀_lt⟩ := hP₀_ex
      have hQ_min : Q.asIdeal ∈ (P₁ ⊔ P₂).minimalPrimes := by
        refine ⟨⟨Q.isPrime, sup_le hP₁_Q hP₂_Q⟩, fun Q' ⟨hQ'_prime, hle'⟩ hQ'_le ↦ ?_⟩
        by_contra hnot
        have hlt_Q : Q' < Q.asIdeal := lt_of_le_of_ne hQ'_le (fun h ↦ hnot (le_of_eq h.symm))
        have hP₁_lt : P₁ < Q' := lt_of_le_of_ne (le_sup_left.trans hle') fun hEq ↦ by
          have hP₂_le_P₁ : P₂ ≤ P₁ := hEq ▸ (le_sup_right.trans hle')
          exact hP₁₂ (le_antisymm (hP₁_min.2 hP₂_min.1 hP₂_le_P₁) hP₂_le_P₁)
        have _ : Nonempty (PrimeSpectrum R) := ⟨Q⟩
        let ch : LTSeries (PrimeSpectrum R) :=
          { length := 3
            toFun := ![⟨P₀, hP₀_prime⟩, ⟨P₁, hP₁_min.1.1⟩, ⟨Q', hQ'_prime⟩, Q]
            step := fun i ↦ by
              fin_cases i
              · exact hP₀_lt
              · exact hP₁_lt
              · exact hlt_Q }
        have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim R := by
          rw [ringKrullDim, Order.krullDim_eq_iSup_length]
          exact WithBot.coe_le_coe.mpr
            (le_iSup (fun l : LTSeries (PrimeSpectrum R) ↦ (l.length : ℕ∞)) ch)
        exact absurd (h3.trans hdimR) (by decide)
      exact Set.mem_biUnion hP₁_min (Set.mem_biUnion ⟨hP₂_min, hP₁₂.symm⟩ hQ_min)
    have hfin_sub : {z : {y : Y // y ∈ U.1} | z.1 ∈ nonRNCLocus S}.Finite := by
      refine (hM_fin.subset hsub).of_finite_image fun a _ b _ hEq ↦ ?_
      have h1 : U.2.primeIdealOf a = U.2.primeIdealOf b := PrimeSpectrum.ext hEq
      have h2 := congrArg U.2.fromSpec h1
      rw [U.2.fromSpec_primeIdealOf a, U.2.fromSpec_primeIdealOf b] at h2
      exact Subtype.ext h2
    have himg : Subtype.val '' {z : {y : Y // y ∈ U.1} | z.1 ∈ nonRNCLocus S} =
        nonRNCLocus S ∩ (U.1 : Set Y) := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Subtype.exists]
      exact ⟨fun ⟨w, hwU, hwNC, hwy⟩ ↦ hwy ▸ ⟨hwNC, hwU⟩, fun ⟨hyNC, hyU⟩ ↦ ⟨y, hyU, hyNC, rfl⟩⟩
    exact himg ▸ hfin_sub.image Subtype.val
  have hcov : (Set.univ : Set Y) ⊆ ⋃ U : Y.affineOpens, (U.1 : Set Y) := fun y _ ↦ by
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hyU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : Y.affineOpens ↦ (U.1 : Set Y))
    (fun U ↦ U.1.isOpen) hcov
  have hsub_u : nonRNCLocus S ⊆ ⋃ U ∈ s, nonRNCLocus S ∩ (U.1 : Set Y) := fun y hy ↦ by
    obtain ⟨U, hUs, hyU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact Set.mem_biUnion hUs ⟨hy, hyU⟩
  exact (s.finite_toSet.biUnion fun U _ ↦ hfin_aff U).subset hsub_u

/-- `vanishingIdeal S` is regular normal crossings iff `nonRNCLocus S = ∅`. -/
theorem isRegularNormalCrossings_vanishingIdeal_iff [IsRegular Y] (S : Closeds Y) :
    (Scheme.IdealSheafData.vanishingIdeal S).IsRegularNormalCrossings ↔ nonRNCLocus S = ∅ := by
  have hrad : (Scheme.IdealSheafData.vanishingIdeal S).radical =
      Scheme.IdealSheafData.vanishingIdeal S :=
    (Scheme.IdealSheafData.vanishingIdeal_support).symm.trans
      (congrArg Scheme.IdealSheafData.vanishingIdeal
        (Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal S)))
  rw [Scheme.IdealSheafData.isRegularNormalCrossings_iff]
  constructor
  · rintro ⟨_, _, _, hlocal⟩
    rw [Set.eq_empty_iff_forall_notMem]
    exact fun y hy ↦ hy (hlocal y)
  · intro hempty
    have hlocal : ∀ y : Y, IsLocalRNC ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y) :=
      fun y ↦ by
        by_contra hnot
        exact Set.eq_empty_iff_forall_notMem.mp hempty y hnot
    exact ⟨inferInstance, isEffectiveCartier_of_forall_localRNC hlocal,
      (Scheme.IdealSheafData.vanishingIdeal S).isReduced_subscheme_iff_radical_eq.mpr hrad, hlocal⟩

/-- Every open `V ⊆ Y` where `(vanishingIdeal S)|_V` is RNC is disjoint from `nonRNCLocus S`. -/
theorem notMem_nonRNCLocus_of_isRegularNormalCrossings_comap
    {S : Closeds Y} {V : Y.Opens}
    (hV : ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings)
    {y : Y} (hyV : y ∈ V) : y ∉ nonRNCLocus S := by
  intro hyNC
  let v : V.toScheme := ⟨y, hyV⟩
  have hiso : IsIso (V.ι.stalkMap v) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := V.ι)).mp inferInstance).2 v
  let e : Y.presheaf.stalk y ≃+* V.toScheme.presheaf.stalk v :=
    (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
  have hRNC_v : IsLocalRNC (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).stalkIdeal v) :=
    hV.2.2.2 v
  have hmap : (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).stalkIdeal v).map
      e.symm.toRingHom = (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap, Ideal.map_map]
    change Ideal.map (e.symm.toRingHom.comp e.toRingHom)
      ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y) = _
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      RingHom.ext e.symm_apply_apply
    rw [hid, Ideal.map_id]
  exact hyNC (hmap ▸ isLocalRNC_map_ringEquiv e.symm hRNC_v)

end GlobalLocus

section PointBlowupStep

private lemma ofIdealTop_ideal_top {R : CommRingCat.{u}} (K : Ideal Γ(Spec R, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop K).ideal ⟨⊤, isAffineOpen_top _⟩ = K := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  have hid : (Spec R).presheaf.map (homOfLE (le_top : ⊤ ≤ ⊤)).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [hid]
  exact Ideal.map_id K

private lemma comap_ofIdealTop_SpecMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : Ideal R) :
    (Scheme.IdealSheafData.ofIdealTop
      (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)).comap (Spec.map (CommRingCat.ofHom φ)) =
    Scheme.IdealSheafData.ofIdealTop
      ((L.map φ).map (Scheme.ΓSpecIso (.of S)).inv.hom) := by
  let J := Scheme.IdealSheafData.ofIdealTop (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)
  let f := Spec.map (CommRingCat.ofHom φ)
  refine idealSheafData_eq_of_ideal_top ?_
  rw [Scheme.IdealSheafData.ideal_comap_of_le J f ⟨⊤, isAffineOpen_top _⟩
    ⟨⊤, isAffineOpen_top _⟩ le_top, ofIdealTop_ideal_top, ofIdealTop_ideal_top]
  have happ : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app (U := ⊤)
  rw [happ, Ideal.map_map, Ideal.map_map]
  refine congrArg (Ideal.map · L) ?_
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom =
    (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv).hom
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

/-- Stalk ring isomorphism along an affine chart `φ : Spec B ⟶ Z` over `Y.fromSpecStalk y`. -/
private lemma exists_stalk_equiv_of_chart {Y Z : Scheme.{u}} {y : Y}
    {B : Type u} [CommRing B] [Algebra (Y.presheaf.stalk y) B]
    (π : Z ⟶ Y) (φ : Spec (.of B) ⟶ Z)
    (hcomp : φ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) B)) ≫
      Y.fromSpecStalk y)
    (hiso_stalk : ∀ p : Spec (.of B), IsIso (φ.stalkMap p))
    (I : Y.IdealSheafData) (p : Spec (.of B)) [p.asIdeal.IsPrime] :
    ∃ e : Localization.AtPrime p.asIdeal ≃+* Z.presheaf.stalk (φ p),
      (((I.stalkIdeal y).map (algebraMap (Y.presheaf.stalk y) B)).map
          (algebraMap B (Localization.AtPrime p.asIdeal))).map e.toRingHom =
        (I.comap π).stalkIdeal (φ p) := by
  let A := Y.presheaf.stalk y
  have hcomap_eq : (I.comap π).comap φ =
      Scheme.IdealSheafData.ofIdealTop
        (((I.stalkIdeal y).map (algebraMap A B)).map (Scheme.ΓSpecIso (.of B)).inv.hom) := by
    rw [← Scheme.IdealSheafData.comap_comp, hcomp, Scheme.IdealSheafData.comap_comp,
      comap_fromSpecStalk_eq_ofIdealTop I y]
    exact comap_ofIdealTop_SpecMap (algebraMap A B) (I.stalkIdeal y)
  let e₁ : Localization.AtPrime p.asIdeal ≃+* (Spec (.of B)).presheaf.stalk p :=
    (Spec.stalkIso (.of B) p).symm.commRingCatIsoToRingEquiv
  let K : Ideal B := (I.stalkIdeal y).map (algebraMap A B)
  have he₁ : (K.map (algebraMap B (Localization.AtPrime p.asIdeal))).map e₁.toRingHom =
      ((I.comap π).comap φ).stalkIdeal p := by
    rw [hcomap_eq, Scheme.IdealSheafData.stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ p
      (Opens.mem_top _), ofIdealTop_ideal_top]
    change (K.map (algebraMap B (Localization.AtPrime p.asIdeal))).map e₁.toRingHom =
      (K.map (Scheme.ΓSpecIso (.of B)).inv.hom).map
        ((Spec (.of B)).presheaf.germ ⊤ p (Opens.mem_top _)).hom
    conv_lhs => rw [Ideal.map_map]
    conv_rhs => rw [Ideal.map_map]
    refine congrArg (fun g : B →+* (Spec (.of B)).presheaf.stalk p ↦ K.map g) ?_
    exact congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := .of B) p)
  have _ : IsIso (φ.stalkMap p) := hiso_stalk p
  let eφ : Z.presheaf.stalk (φ p) ≃+* (Spec (.of B)).presheaf.stalk p :=
    (asIso (φ.stalkMap p)).commRingCatIsoToRingEquiv
  have hinv : (((I.comap π).comap φ).stalkIdeal p).map eφ.symm.toRingHom =
      (I.comap π).stalkIdeal (φ p) := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap, Ideal.map_map]
    have hcomp_id : eφ.symm.toRingHom.comp (φ.stalkMap p).hom = RingHom.id _ := by
      ext z; exact show eφ.symm (eφ z) = z from eφ.symm_apply_apply z
    rw [hcomp_id, Ideal.map_id]
  refine ⟨e₁.trans eφ.symm, ?_⟩
  have htr : (e₁.trans eφ.symm).toRingHom = eφ.symm.toRingHom.comp e₁.toRingHom := rfl
  rw [htr, ← Ideal.map_map, he₁, hinv]

/-- Covering of the closed fiber of `Proj (grade 𝔪) ⟶ Spec A` by the `x`-chart and `infinityIdeal`.
-/
private lemma proj_maximalIdeal_fiber_cover {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdimA : ringKrullDim A = 2) {x y₀ : A} (hxy : Ideal.span {x, y₀} = maximalIdeal A)
    (w : Proj (grade (maximalIdeal A)))
    (hw_over : Proj.toSpecCoeff (grade (maximalIdeal A)) w =
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩) :
    let hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    let hym : y₀ ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    let ι₁ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away x) hxm
    let ι₂ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym
    let p_inf : PrimeSpectrum ((maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)) :=
      ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
    (∃ p, ι₁ p = w) ∨ ι₂ p_inf = w := by
  intro hxm hym ι₁ ι₂ p_inf
  by_cases hwx : w ∈ ι₁.opensRange
  · exact Or.inl hwx
  · right
    let s_fin : Fin 2 → A := ![x, y₀]
    have hs_fin : Ideal.span (Set.range s_fin) = maximalIdeal A := by
      rw [show Set.range s_fin = {x, y₀} by ext a; simp [s_fin, or_comm]]; exact hxy
    have hcov :=
      TauCeti.AlgebraicGeometry.iSup_opensRange_affineBlowupι (I := maximalIdeal A) hs_fin
    have hw_cov : w ∈ ⨆ i : Fin 2,
        (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away (s_fin i))
          (hs_fin ▸ Ideal.subset_span (Set.mem_range_self i))).opensRange := by
      rw [hcov]; trivial
    rw [Opens.mem_iSup] at hw_cov
    obtain ⟨i, hi⟩ := hw_cov
    have hwy : w ∈ ι₂.opensRange := by
      fin_cases i
      · exact False.elim (hwx hi)
      · exact hi
    obtain ⟨q, hq⟩ := hwy
    let By := (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)
    have hq_eq : q = p_inf := by
      refine PrimeSpectrum.ext ?_
      have hle : infinityIdeal hxy ≤ q.asIdeal := by
        rw [infinityIdeal_eq_span hxy, Ideal.span_le]
        rintro b (hb | hb)
        · rw [SetLike.mem_coe, hb]
          have hcomp2 : ι₂ ≫ Proj.toSpecCoeff (grade (maximalIdeal A)) =
              Spec.map (CommRingCat.ofHom (algebraMap A By)) := by
            rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra,
              TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]
          have hq_over : Spec.map (CommRingCat.ofHom (algebraMap A By)) q =
              ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ := by
            have h1 : Proj.toSpecCoeff (grade (maximalIdeal A)) (ι₂ q) =
                Spec.map (CommRingCat.ofHom (algebraMap A By)) q := by rw [← hcomp2]; rfl
            rw [← h1, hq, hw_over]
          have hcomap : q.asIdeal.comap (algebraMap A By) = maximalIdeal A :=
            congrArg PrimeSpectrum.asIdeal hq_over
          exact Ideal.mem_comap.mp (hcomap.symm ▸ hym)
        · rw [SetLike.mem_coe, hb]
          by_contra hnot
          apply hwx
          rw [TauCeti.AlgebraicGeometry.opensRange_affineBlowupι (S := Localization.Away x) hxm,
            ← hq]
          change q ∈ ι₂ ⁻¹ᵁ Proj.basicOpen (grade (maximalIdeal A))
            (reesAlgebra.monomialDegreeOne hxm)
          rw [TauCeti.AlgebraicGeometry.affineBlowupι_preimage_basicOpen]
          exact hnot
      exact ((isMaximal_infinityIdeal hdimA hxy).eq_of_le q.isPrime.ne_top hle).symm
    rw [← hq_eq, hq]

/-- Composing the two affine `Proj` charts over `K = maximalIdeal A` with an abstract stalk-chart
morphism `ψ : Proj (grade K) ⟶ Z` over `g : Spec A ⟶ Y`. -/
private lemma charts_of_stalkChart_and_eq_maximalIdeal
    {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdimA : ringKrullDim A = 2) {x y₀ : A} (hxy : Ideal.span {x, y₀} = maximalIdeal A)
    {K : Ideal A} (hK : K = maximalIdeal A)
    {Y Z : Scheme.{u}} (g : Spec (.of A) ⟶ Y) (π : Z ⟶ Y) (ψ : Proj (grade K) ⟶ Z) {y : Y}
    (hψ_comp : ψ ≫ π = Proj.toSpecCoeff (grade K) ≫ g)
    (hψ_iso : ∀ w : Proj (grade K), IsIso (ψ.stalkMap w))
    (hψ_inj : Function.Injective ψ)
    (hψ_surj : ∀ z : Z, π z = y → ∃ w : Proj (grade K), ψ w = z ∧
      Proj.toSpecCoeff (grade K) w =
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩) :
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let By := (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)
    let p_inf : PrimeSpectrum By :=
      ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
    ∃ (φ₁ : Spec (.of Bx) ⟶ Z) (φ₂ : Spec (.of By) ⟶ Z),
      (φ₁ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A Bx)) ≫ g) ∧
      (φ₂ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A By)) ≫ g) ∧
      (∀ p : Spec (.of Bx), IsIso (φ₁.stalkMap p)) ∧
      (∀ p : Spec (.of By), IsIso (φ₂.stalkMap p)) ∧
      Function.Injective φ₁ ∧
      (∀ p : PrimeSpectrum Bx, φ₁ p ≠ φ₂ p_inf) ∧
      (∀ z : Z, π z = y →
        (∃ p : PrimeSpectrum Bx, φ₁ p = z ∧ algebraMap A Bx x ∈ p.asIdeal) ∨ φ₂ p_inf = z) := by
  subst hK
  intro Bx By p_inf
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y₀ ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let ι₁ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away x) hxm
  let ι₂ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym
  have hcomp1 : ι₁ ≫ Proj.toSpecCoeff (grade (maximalIdeal A)) =
      Spec.map (CommRingCat.ofHom (algebraMap A Bx)) := by
    rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra,
      TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]
  have hcomp2 : ι₂ ≫ Proj.toSpecCoeff (grade (maximalIdeal A)) =
      Spec.map (CommRingCat.ofHom (algebraMap A By)) := by
    rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra,
      TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]
  refine ⟨ι₁ ≫ ψ, ι₂ ≫ ψ, ?_, ?_, ?_, ?_, hψ_inj.comp ι₁.isOpenEmbedding.injective, ?_, ?_⟩
  · rw [Category.assoc, hψ_comp, ← Category.assoc, hcomp1]
  · rw [Category.assoc, hψ_comp, ← Category.assoc, hcomp2]
  · intro p
    rw [Scheme.Hom.stalkMap_comp]
    exact isIso_comp_of (hψ_iso (ι₁ p))
      (((IsOpenImmersion.iff_isIso_stalkMap (f := ι₁)).mp inferInstance).2 p)
  · intro p
    rw [Scheme.Hom.stalkMap_comp]
    exact isIso_comp_of (hψ_iso (ι₂ p))
      (((IsOpenImmersion.iff_isIso_stalkMap (f := ι₂)).mp inferInstance).2 p)
  · intro p heq
    have hι_eq : ι₁ p = ι₂ p_inf :=
      hψ_inj (((Scheme.Hom.comp_apply ι₁ ψ p).symm.trans heq).trans
        (Scheme.Hom.comp_apply ι₂ ψ p_inf))
    have hmem : ι₂ p_inf ∈ Proj.basicOpen (grade (maximalIdeal A))
        (reesAlgebra.monomialDegreeOne hxm) := by
      rw [← hι_eq, ← TauCeti.AlgebraicGeometry.opensRange_affineBlowupι
        (S := Localization.Away x) hxm]
      exact ⟨p, rfl⟩
    have hp_mem : p_inf ∈ ι₂ ⁻¹ᵁ Proj.basicOpen (grade (maximalIdeal A))
        (reesAlgebra.monomialDegreeOne hxm) := hmem
    rw [TauCeti.AlgebraicGeometry.affineBlowupι_preimage_basicOpen] at hp_mem
    have hs_mem : (⟨divBy x y₀, Ideal.divBy_mem_affineBlowup hxm⟩ : By) ∈ infinityIdeal hxy := by
      rw [infinityIdeal_eq_span hxy]; exact Ideal.subset_span (Or.inr rfl)
    exact hp_mem hs_mem
  · intro z hz
    obtain ⟨w, hwz, hw_over⟩ := hψ_surj z hz
    rcases proj_maximalIdeal_fiber_cover hdimA hxy w hw_over with ⟨p, hp⟩ | hpinf
    · refine Or.inl ⟨p, (Scheme.Hom.comp_apply ι₁ ψ p).trans ((congrArg ψ hp).trans hwz), ?_⟩
      have hp_over : Spec.map (CommRingCat.ofHom (algebraMap A Bx)) p =
          ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ := by
        have h1 : Proj.toSpecCoeff (grade (maximalIdeal A)) (ι₁ p) =
            Spec.map (CommRingCat.ofHom (algebraMap A Bx)) p := by rw [← hcomp1]; rfl
        rw [← h1, hp, hw_over]
      have hcomap : p.asIdeal.comap (algebraMap A Bx) = maximalIdeal A :=
        congrArg PrimeSpectrum.asIdeal hp_over
      rw [← Ideal.mem_comap, hcomap]
      exact hxm
    · exact Or.inr ((Scheme.Hom.comp_apply ι₂ ψ p_inf).trans ((congrArg ψ hpinf).trans hwz))

/-- Two-chart covering of the fiber `π⁻¹(y)` of a closed-point blowup of a regular surface. -/
private lemma pointBlowup_charts_of_regular_param {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy_co : Order.coheight y = 2)
    (hdimA : ringKrullDim (Y.presheaf.stalk y) = 2)
    {x y₀ : Y.presheaf.stalk y}
    (hxy : Ideal.span {x, y₀} = maximalIdeal (Y.presheaf.stalk y)) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
    let J := pointIdeal Y y hyc
    let A := Y.presheaf.stalk y
    let _ : IsRegularLocalRing A := ‹IsRegular Y›.isRegularLocalRing_stalk y
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let By := (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)
    let p_inf : PrimeSpectrum By :=
      ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
    ∃ (φ₁ : Spec (.of Bx) ⟶ J.blowup) (φ₂ : Spec (.of By) ⟶ J.blowup),
      (φ₁ ≫ J.blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap A Bx)) ≫ Y.fromSpecStalk y) ∧
      (φ₂ ≫ J.blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap A By)) ≫ Y.fromSpecStalk y) ∧
      (∀ p : Spec (.of Bx), IsIso (φ₁.stalkMap p)) ∧
      (∀ p : Spec (.of By), IsIso (φ₂.stalkMap p)) ∧
      Function.Injective φ₁ ∧
      (∀ p : PrimeSpectrum Bx, φ₁ p ≠ φ₂ p_inf) ∧
      (∀ z : J.blowup, J.blowupToBase z = y →
        (∃ p : PrimeSpectrum Bx, φ₁ p = z ∧ algebraMap A Bx x ∈ p.asIdeal) ∨ φ₂ p_inf = z) := by
  intro hyc J A _ Bx By p_inf
  exact charts_of_stalkChart_and_eq_maximalIdeal hdimA hxy
    (stalkIdeal_pointIdeal_self Y y hyc) (Y.fromSpecStalk y) J.blowupToBase (blowupStalkChart J y)
    (blowupStalkChart_comp_blowupToBase J y) (isIso_stalkMap_blowupStalkChart J y)
    (blowupStalkChart_injective J y)
    (fun _ hz ↦ exists_blowupStalkChart_eq_of_blowupToBase_eq J y hz)

/-- If `ringKrullDim B ≤ 2` and `ringKrullDim (Localization.AtPrime P) = 2`, then `P` is maximal. -/
private lemma isMaximal_of_ringKrullDim_atPrime_eq_two {B : Type u} [CommRing B]
    (hdimB : ringKrullDim B ≤ 2) {P : Ideal B} [hP : P.IsPrime]
    (hdimP : ringKrullDim (Localization.AtPrime P) = 2) : P.IsMaximal := by
  refine ⟨hP.ne_top, fun Q hPQ ↦ ?_⟩
  by_contra hne_top
  obtain ⟨M, hM_max, hQM⟩ := Ideal.exists_le_maximal Q hne_top
  have hPM : P < M := lt_of_lt_of_le hPQ hQM
  have hhtP : P.height = 2 := by
    have h := IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)
    rw [hdimP] at h
    exact WithBot.coe_injective h.symm
  have _ : M.IsPrime := hM_max.isPrime
  have hle1 : P.height + 1 ≤ M.height := Ideal.height_add_one_le_of_lt_of_isPrime hPM
  have hMle : M.height ≤ 2 :=
    WithBot.coe_le_coe.mp ((ringKrullDim_le_iff_height_le 2).mp hdimB hM_max.isPrime)
  rw [hhtP] at hle1
  exact absurd (hle1.trans hMle) (by decide)

/-- Helper: transporting `RegularCurve`, `IsLocalRNC`, and `idealContactExcess` along a ring
equivalence `e : B ≃+* R` taking `I_P` to `I_R`. -/
private lemma transport_blowup_chart_to_stalk {A B R : Type u} [CommRing A]
    [CommRing B] [IsRegularLocalRing B] [CommRing R] [IsRegularLocalRing R]
    (hdimB : ringKrullDim B = 2) {I : Ideal A} {I_P E_P : Ideal B} {I_R : Ideal R}
    (hradP : I_P.IsRadical) (e : B ≃+* R) (he : I_P.map e.toRingHom = I_R)
    (hregP : ∀ q ∈ I_P.minimalPrimes, RegularCurve q)
    (S_P : Set I.minimalPrimes) (f_P : I.minimalPrimes → Ideal B)
    (B_P : Finset (Ideal A))
    (hB_mem : ∀ {p : Ideal A},
      p ∈ B_P ↔ ∃ hp : p ∈ I.minimalPrimes, (⟨p, hp⟩ : I.minimalPrimes) ∈ S_P)
    (hmin_eq : I_P.minimalPrimes = insert E_P (f_P '' S_P))
    (hE_not : E_P ∉ f_P '' S_P) (hinj : Set.InjOn f_P S_P)
    (hconE : ∀ p ∈ S_P, curveContact E_P (f_P p) = 1)
    (hcon_pair : ∀ p ∈ S_P, ∀ q ∈ S_P, p ≠ q →
      2 ≤ curveContact p.1 q.1 ∧ curveContact (f_P p) (f_P q) = curveContact p.1 q.1 - 1) :
    let _ : DecidableEq (Ideal A) := Classical.decEq _
    (∀ q ∈ I_R.minimalPrimes, RegularCurve q) ∧
    idealContactExcess I_R = ∑ w ∈ B_P.offDiag, (curveContact w.1 w.2 - 2) ∧
    (B_P.card ≤ 1 → IsLocalRNC I_R) ∧
    (∀ w ∈ B_P.offDiag, 2 ≤ curveContact w.1 w.2) := by
  classical
  intro _
  obtain ⟨hex, hcard, hge2⟩ := idealContactExcess_blowup_formula hdimB hradP hregP S_P f_P B_P
    hB_mem hmin_eq hE_not hinj hconE hcon_pair
  refine ⟨?_, ?_, fun hle ↦ he ▸ isLocalRNC_map_ringEquiv e (hcard hle), hge2⟩
  · intro q hq
    rw [← he, minimalPrimes_map_ringEquiv e I_P] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    exact (hregP q₀ hq₀).map_ringEquiv e
  · rw [← he, idealContactExcess_map_ringEquiv e I_P, hex]

/-- Single-chart local fiber analysis for a closed-point blowup at a maximal prime `p` of an
affine blowup chart `Spec B ⟶ Z` over `y`. -/
private lemma fiber_chart_local_props {Y Z : Scheme.{u}} [IsRegular Y] [IsRegular Z]
    {S : Closeds Y} {S' : Closeds Z} (π : Z ⟶ Y)
    (hvan_eq : Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap π).radical)
    {y : Y} (hdimA : ringKrullDim (Y.presheaf.stalk y) = 2)
    (hIy_ne_top : (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y ≠ ⊤)
    (hreg_y : ∀ q ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes,
      RegularCurve q)
    (gen : Ideal (Y.presheaf.stalk y) → Y.presheaf.stalk y)
    (hgen_mem : ∀ q ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes,
      gen q ∈ maximalIdeal (Y.presheaf.stalk y))
    (hgen_sq : ∀ q ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes,
      gen q ∉ maximalIdeal (Y.presheaf.stalk y) ^ 2)
    (hgen_eq : ∀ q ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes,
      q = Ideal.span {gen q})
    {x y₀ : Y.presheaf.stalk y}
    (hxy : Ideal.span {x, y₀} = maximalIdeal (Y.presheaf.stalk y))
    (φ : Spec (.of ((maximalIdeal (Y.presheaf.stalk y)).affineBlowup x (Localization.Away x))) ⟶ Z)
    (hcomp : φ ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y)
        ((maximalIdeal (Y.presheaf.stalk y)).affineBlowup x (Localization.Away x)))) ≫
        Y.fromSpecStalk y)
    (hiso : ∀ q, IsIso (φ.stalkMap q))
    (p : PrimeSpectrum ((maximalIdeal (Y.presheaf.stalk y)).affineBlowup x (Localization.Away x)))
    (hP_max : p.asIdeal.IsMaximal)
    (hxp : algebraMap (Y.presheaf.stalk y)
        ((maximalIdeal (Y.presheaf.stalk y)).affineBlowup x (Localization.Away x)) x ∈ p.asIdeal)
    (B_P : Finset (Ideal (Y.presheaf.stalk y)))
    (hB_mem : ∀ {q : Ideal (Y.presheaf.stalk y)}, q ∈ B_P ↔
      ∃ hq : q ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes,
        strictParam hxy (hgen_mem q hq) ∈ p.asIdeal) :
    let _ : DecidableEq (Ideal (Y.presheaf.stalk y)) := Classical.decEq _
    (∀ q ∈ ((Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal (φ p)).minimalPrimes,
      RegularCurve q) ∧
    stalkExcess S' (φ p) = ∑ w ∈ B_P.offDiag, (curveContact w.1 w.2 - 2) ∧
    (B_P.card ≤ 1 → φ p ∉ nonRNCLocus S') ∧
    (∀ w ∈ B_P.offDiag, 2 ≤ curveContact w.1 w.2) := by
  classical
  intro _
  let A := Y.presheaf.stalk y
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  have _ : IsRegularLocalRing A := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have _ : IsRegularLocalRing (Z.presheaf.stalk (φ p)) := ‹IsRegular Z›.isRegularLocalRing_stalk _
  have _ : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    (isRegularRing_affineBlowup_maximalIdeal hdimA hxy).isRegularLocalRing_localization p.asIdeal
  obtain ⟨e, he⟩ := exists_stalk_equiv_of_chart π φ hcomp hiso
    (Scheme.IdealSheafData.vanishingIdeal S) p
  have he_rad : ((((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).map (algebraMap A Bx)).map
      (algebraMap Bx (Localization.AtPrime p.asIdeal))).radical.map e.toRingHom =
      (Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal (φ p) := by
    rw [hvan_eq, stalkIdeal_radical, map_radical_ringEquiv e, he]
  obtain ⟨hdimBp, hregP, hminP, hE_not, hinjP, hconE, hcon_pair⟩ :=
    minimalPrimes_blowup_chart hdimA hxy (isRadical_stalkIdeal_vanishingIdeal S y) hIy_ne_top
      hreg_y gen hgen_mem hgen_sq hgen_eq hP_max hxp
  have htr := transport_blowup_chart_to_stalk hdimBp (Ideal.radical_isRadical _) e he_rad hregP
    _ _ B_P hB_mem hminP hE_not hinjP hconE hcon_pair
  exact ⟨htr.1, htr.2.1, fun hle hNC ↦ hNC (htr.2.2.1 hle), htr.2.2.2⟩

/-- Fiber branch decomposition over the blown-up point `y`: assigns to each `z ∈ π⁻¹(y)` the
subset `branchAt z ⊆ F_y` of branches passing through `z`, with pairwise disjointness across the
fiber and exact local regular-curve / excess / RNC properties at coheight-2 points. -/
private lemma pointBlowup_fiber_summary {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y}
    (hreg : RegularCurveClosed S) {y : Y} (hy : y ∈ nonRNCLocus S) (hy_co : Order.coheight y = 2)
    (S' : Closeds (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)
    (hvan_eq : Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap
        (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase).radical) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
    let J := pointIdeal Y y hyc
    let π := J.blowupToBase
    let _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
    let _ : IsRegular J.blowup := (isRegular_and_dim_pointBlowup hdim hy_co).1
    let _ : IsLocallyNoetherian J.blowup := LocallyOfFiniteType.isLocallyNoetherian π
    let I_y := (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y
    let F_y := (I_y.finite_minimalPrimes_of_isNoetherianRing (Y.presheaf.stalk y)).toFinset
    let _ : DecidableEq (Ideal (Y.presheaf.stalk y)) := Classical.decEq _
    ∃ branchAt : J.blowup → Finset (Ideal (Y.presheaf.stalk y)),
      (∀ z, branchAt z ⊆ F_y) ∧
      (∀ z : J.blowup, π z = y → Order.coheight z = 2 →
        (∀ q ∈ ((Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal z).minimalPrimes,
          RegularCurve q) ∧
        stalkExcess S' z = ∑ w ∈ (branchAt z).offDiag, (curveContact w.1 w.2 - 2) ∧
        ((branchAt z).card ≤ 1 → z ∉ nonRNCLocus S') ∧
        (∀ w ∈ (branchAt z).offDiag, 2 ≤ curveContact w.1 w.2)) ∧
      (∀ z₁ z₂ : J.blowup, π z₁ = y → π z₂ = y → z₁ ≠ z₂ →
        Disjoint (branchAt z₁) (branchAt z₂)) := by
  classical
  intro hyc J π _ hreg_bl _ I_y F_y _
  let A := Y.presheaf.stalk y
  have hdimA : ringKrullDim A = 2 := by rw [ringKrullDim_stalk_eq_coheight, hy_co]; rfl
  have hIy_ne_top : I_y ≠ ⊤ := fun htop ↦
    hy ⟨0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, by
      change I_y = _; rw [htop, Fin.prod_univ_zero, Ideal.span_singleton_one]⟩
  have hreg_y : ∀ p ∈ I_y.minimalPrimes, RegularCurve p := hreg y hy_co
  obtain ⟨x, y₀, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdimA
  have hyx : Ideal.span {y₀, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  let By := (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)
  have hdimBx : ringKrullDim Bx ≤ 2 := ringKrullDim_affineBlowup_maximalIdeal_le_two hdimA hxy
  have hchoose : ∀ p ∈ I_y.minimalPrimes,
      ∃ t ∈ maximalIdeal A, t ∉ maximalIdeal A ^ 2 ∧ p = Ideal.span {t} :=
    fun p hp ↦ (regularCurve_iff p).mp (hreg_y p hp)
  let gen : Ideal A → A := fun p ↦ if hp : p ∈ I_y.minimalPrimes then (hchoose p hp).choose else 1
  have hgen_mem : ∀ p ∈ I_y.minimalPrimes, gen p ∈ maximalIdeal A := fun p hp ↦ by
    simp only [gen, hp, ↓reduceDIte]; exact (hchoose p hp).choose_spec.1
  have hgen_sq : ∀ p ∈ I_y.minimalPrimes, gen p ∉ maximalIdeal A ^ 2 := fun p hp ↦ by
    simp only [gen, hp, ↓reduceDIte]; exact (hchoose p hp).choose_spec.2.1
  have hgen_eq : ∀ p ∈ I_y.minimalPrimes, p = Ideal.span {gen p} := fun p hp ↦ by
    simp only [gen, hp, ↓reduceDIte]; exact (hchoose p hp).choose_spec.2.2
  obtain ⟨φ₁, φ₂, hcomp₁, hcomp₂, hiso₁, hiso₂, hφ₁_inj, hinf_not_x, hcover⟩ :=
    pointBlowup_charts_of_regular_param hdim hy_co hdimA hxy
  let p_inf : PrimeSpectrum By := ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
  let branchAt (z : J.blowup) : Finset (Ideal A) :=
    if h : ∃ p : PrimeSpectrum Bx, φ₁ p = z then
      F_y.filter (fun p ↦ ∃ hp : p ∈ I_y.minimalPrimes,
        strictParam hxy (hgen_mem p hp) ∈ h.choose.asIdeal)
    else if φ₂ p_inf = z then
      F_y.filter (fun p ↦ ∃ hp : p ∈ I_y.minimalPrimes,
        strictParam hyx (hgen_mem p hp) ∈ infinityIdeal hxy)
    else ∅
  have hbranch_x : ∀ p : PrimeSpectrum Bx,
      branchAt (φ₁ p) = F_y.filter (fun q ↦ ∃ hq : q ∈ I_y.minimalPrimes,
        strictParam hxy (hgen_mem q hq) ∈ p.asIdeal) := fun p ↦ by
    have hex : ∃ q : PrimeSpectrum Bx, φ₁ q = φ₁ p := ⟨p, rfl⟩
    have hc : hex.choose = p := hφ₁_inj hex.choose_spec
    ext a
    simp only [branchAt, hex, ↓reduceDIte, hc, Finset.mem_filter]
  have hbranch_inf :
      branchAt (φ₂ p_inf) = F_y.filter (fun q ↦ ∃ hq : q ∈ I_y.minimalPrimes,
        strictParam hyx (hgen_mem q hq) ∈ infinityIdeal hxy) := by
    have hnot : ¬ ∃ q : PrimeSpectrum Bx, φ₁ q = φ₂ p_inf := fun ⟨q, hq⟩ ↦ hinf_not_x q hq
    ext a
    simp only [branchAt, hnot, ↓reduceDIte, ↓reduceIte, Finset.mem_filter]
  refine ⟨branchAt, ?_, ?_, ?_⟩
  · intro z
    dsimp only [branchAt]
    by_cases h₁ : ∃ p : PrimeSpectrum Bx, φ₁ p = z
    · simp only [h₁, ↓reduceDIte]; exact Finset.filter_subset _ _
    · simp only [h₁, ↓reduceDIte]
      by_cases h₂ : φ₂ p_inf = z
      · simp only [h₂, ↓reduceIte]; exact Finset.filter_subset _ _
      · simp only [h₂, ↓reduceIte]; exact Finset.empty_subset _
  · intro z hzy hz_co
    have _ : IsRegularLocalRing (J.blowup.presheaf.stalk z) := hreg_bl.isRegularLocalRing_stalk z
    have hdim_z : ringKrullDim (J.blowup.presheaf.stalk z) = 2 := by
      rw [ringKrullDim_stalk_eq_coheight, hz_co]; rfl
    rcases hcover z hzy with ⟨p, hpz, hxp⟩ | hinfz
    · subst hpz
      obtain ⟨e, -⟩ := exists_stalk_equiv_of_chart π φ₁ hcomp₁ hiso₁
        (Scheme.IdealSheafData.vanishingIdeal S) p
      have hdimP : ringKrullDim (Localization.AtPrime p.asIdeal) = 2 := by
        rw [ringKrullDim_eq_of_ringEquiv e]; exact hdim_z
      have hP_max : p.asIdeal.IsMaximal := isMaximal_of_ringKrullDim_atPrime_eq_two hdimBx hdimP
      have hB_mem : ∀ {q : Ideal A}, q ∈ branchAt (φ₁ p) ↔
          ∃ hq : q ∈ I_y.minimalPrimes, strictParam hxy (hgen_mem q hq) ∈ p.asIdeal := fun {q} ↦ by
        rw [hbranch_x p, Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun ⟨hq, hS⟩ ↦
          ⟨(I_y.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mpr hq, hq, hS⟩⟩
      exact fiber_chart_local_props π hvan_eq hdimA hIy_ne_top hreg_y gen hgen_mem hgen_sq
        hgen_eq hxy φ₁ hcomp₁ hiso₁ p hP_max hxp (branchAt (φ₁ p)) hB_mem
    · have hinfz' : φ₂ p_inf = z := hinfz
      subst hinfz'
      have hP_max : (infinityIdeal hxy).IsMaximal := isMaximal_infinityIdeal hdimA hxy
      have hyp : algebraMap A By y₀ ∈ infinityIdeal hxy := by
        rw [infinityIdeal_eq_span hxy]; exact Ideal.subset_span (Or.inl rfl)
      have hB_mem : ∀ {q : Ideal A}, q ∈ branchAt (φ₂ p_inf) ↔
          ∃ hq : q ∈ I_y.minimalPrimes,
            strictParam hyx (hgen_mem q hq) ∈ infinityIdeal hxy := fun {q} ↦ by
        rw [hbranch_inf, Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun ⟨hq, hS⟩ ↦
          ⟨(I_y.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mpr hq, hq, hS⟩⟩
      exact fiber_chart_local_props π hvan_eq hdimA hIy_ne_top hreg_y gen hgen_mem hgen_sq
        hgen_eq hyx φ₂ hcomp₂ hiso₂ p_inf hP_max hyp (branchAt (φ₂ p_inf)) hB_mem
  · intro z₁ z₂ hz₁ hz₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases hcover z₁ hz₁ with ⟨P₁, hP₁z, hxP₁⟩ | hinf₁ <;>
    rcases hcover z₂ hz₂ with ⟨P₂, hP₂z, hxP₂⟩ | hinf₂
    · subst hP₁z; subst hP₂z
      rw [hbranch_x P₁, Finset.mem_filter] at hp₁
      rw [hbranch_x P₂, Finset.mem_filter] at hp₂
      obtain ⟨hpI, ht₁⟩ := hp₁.2; obtain ⟨_, ht₂⟩ := hp₂.2
      rcases strictParam_chart_trichotomy hdimA hxy (hgen_mem p hpI) (hgen_sq p hpI) with
        ⟨⟨Q, -, huniq⟩, -⟩ | ⟨hno, -⟩
      · exact hne (by rw [huniq P₁ ⟨hxP₁, ht₁⟩, huniq P₂ ⟨hxP₂, ht₂⟩])
      · exact hno P₁ hxP₁ ht₁
    · have hinf₂' : φ₂ p_inf = z₂ := hinf₂
      subst hP₁z; subst hinf₂'
      rw [hbranch_x P₁, Finset.mem_filter] at hp₁
      rw [hbranch_inf, Finset.mem_filter] at hp₂
      obtain ⟨hpI, ht₁⟩ := hp₁.2; obtain ⟨_, ht₂⟩ := hp₂.2
      rcases strictParam_chart_trichotomy hdimA hxy (hgen_mem p hpI) (hgen_sq p hpI) with
        ⟨-, hnot_inf⟩ | ⟨hno, -⟩
      · exact hnot_inf ht₂
      · exact hno P₁ hxP₁ ht₁
    · have hinf₁' : φ₂ p_inf = z₁ := hinf₁
      subst hinf₁'; subst hP₂z
      rw [hbranch_inf, Finset.mem_filter] at hp₁
      rw [hbranch_x P₂, Finset.mem_filter] at hp₂
      obtain ⟨hpI, ht₁⟩ := hp₁.2; obtain ⟨_, ht₂⟩ := hp₂.2
      rcases strictParam_chart_trichotomy hdimA hxy (hgen_mem p hpI) (hgen_sq p hpI) with
        ⟨-, hnot_inf⟩ | ⟨hno, -⟩
      · exact hnot_inf ht₁
      · exact hno P₂ hxP₂ ht₂
    · exact hne (hinf₁.symm.trans hinf₂)

/-- The closed-point blowup of a Noetherian surface is Noetherian. -/
theorem isNoetherian_pointBlowup {Y : Scheme.{u}} [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy_co : Order.coheight y = 2) :
    IsNoetherian (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup := by
  let π := (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase
  have _ : IsLocallyNoetherian _ := LocallyOfFiniteType.isLocallyNoetherian π
  have _ : CompactSpace _ := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

/-- Away-from-center stalk isomorphism, global excess splitting, and `nonRNCLocus` cardinality
bijection for a closed-point blowup. -/
private lemma pointBlowup_away_split {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y}
    (hS : Dense (S.compl : Set Y)) (hreg : RegularCurveClosed S)
    {y : Y} (hy : y ∈ nonRNCLocus S) (hy_co : Order.coheight y = 2)
    (S' : Closeds (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)
    (hvan_eq : Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap
        (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase).radical)
    (hS'_dense : Dense (S'.compl :
      Set (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
    let J := pointIdeal Y y hyc
    let π := J.blowupToBase
    let _ : IsRegular J.blowup := (isRegular_and_dim_pointBlowup hdim hy_co).1
    let _ : IsNoetherian J.blowup := isNoetherian_pointBlowup hdim hy_co
    let _ : DecidableEq Y := Classical.decEq Y
    (∀ z : J.blowup, π z ≠ y →
      ∃ e : Y.presheaf.stalk (π z) ≃+* J.blowup.presheaf.stalk z,
        ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal (π z)).map e.toRingHom =
          (Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal z) ∧
    (∀ (hreg' : RegularCurveClosed S'),
      let hfin_exY : (Function.support (stalkExcess S)).Finite :=
        (finite_nonRNCLocus hdim hS hreg).subset (support_stalkExcess_subset hdim hS hreg)
      let hfin_exZ : (Function.support (stalkExcess S')).Finite :=
        (finite_nonRNCLocus (isRegular_and_dim_pointBlowup hdim hy_co).2 hS'_dense hreg').subset
          (support_stalkExcess_subset (isRegular_and_dim_pointBlowup hdim hy_co).2 hS'_dense hreg')
      globalExcess S' =
        (∑ z ∈ hfin_exZ.toFinset.filter (fun z ↦ π z = y), stalkExcess S' z) +
          ∑ w ∈ hfin_exY.toFinset.erase y, stalkExcess S w) ∧
    (∀ (_ : RegularCurveClosed S'),
      (∀ z : J.blowup, π z = y → z ∉ nonRNCLocus S') →
      (nonRNCLocus S').ncard < (nonRNCLocus S).ncard) := by
  classical
  intro hyc J π _ _ _
  have hdim_bl : topologicalKrullDim J.blowup ≤ 2 := (isRegular_and_dim_pointBlowup hdim hy_co).2
  let Ucompl : Y.Opens := ⟨{y}ᶜ, hyc.isOpen_compl⟩
  have hdisj_U : Disjoint (Ucompl : Set Y) (J.support : Set Y) := by
    rw [support_pointIdeal Y y hyc]; exact disjoint_compl_left
  have hiso_U : IsIso (π ∣_ Ucompl) :=
    J.isIso_blowupToBase_restrict_of_disjoint_support hdisj_U
  let hHomeo := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (π ∣_ Ucompl)))
  have haway_equiv : ∀ z : J.blowup, π z ≠ y →
      ∃ e : Y.presheaf.stalk (π z) ≃+* J.blowup.presheaf.stalk z,
        ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal (π z)).map e.toRingHom =
          (Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal z := by
    intro z hz
    have hz_in : z ∈ π ⁻¹ᵁ Ucompl := hz
    have hiso_z : IsIso (π.stalkMap z) := isIso_stalkMap_of_isIso_morphismRestrict π hz_in
    let e : Y.presheaf.stalk (π z) ≃+* J.blowup.presheaf.stalk z :=
      (@asIso _ _ _ _ _ hiso_z).commRingCatIsoToRingEquiv
    refine ⟨e, ?_⟩
    rw [hvan_eq, stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_comap]
    change Ideal.map e.toRingHom _ = (Ideal.map e.toRingHom _).radical
    rw [← map_radical_ringEquiv e, (isRadical_stalkIdeal_vanishingIdeal S (π z)).radical]
  have haway_ex : ∀ z : J.blowup, π z ≠ y → stalkExcess S' z = stalkExcess S (π z) := fun z hz ↦ by
    obtain ⟨e, he⟩ := haway_equiv z hz
    dsimp only [stalkExcess]; rw [← he, idealContactExcess_map_ringEquiv e]
  have haway_nc : ∀ z : J.blowup, π z ≠ y → (z ∈ nonRNCLocus S' ↔ π z ∈ nonRNCLocus S) := by
    intro z hz
    obtain ⟨e, he⟩ := haway_equiv z hz
    constructor
    · intro hz' hRNC; exact hz' (he ▸ isLocalRNC_map_ringEquiv e hRNC)
    · intro hy' hRNC
      have hback : ((Scheme.IdealSheafData.vanishingIdeal S').stalkIdeal z).map e.symm.toRingHom =
          (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal (π z) := by
        rw [← he, Ideal.map_map]; convert Ideal.map_id _
        ext a; exact e.symm_apply_apply a
      exact hy' (hback ▸ isLocalRNC_map_ringEquiv e.symm hRNC)
  have hπ_inj_away : ∀ {z₁ z₂ : J.blowup}, π z₁ ≠ y → π z₂ ≠ y → π z₁ = π z₂ → z₁ = z₂ :=
    fun {z₁ z₂} hz₁ hz₂ hEq ↦ by
      have h1 : hHomeo ⟨z₁, hz₁⟩ = hHomeo ⟨z₂, hz₂⟩ := by
        apply Ucompl.ι.isOpenEmbedding.injective
        change (π ∣_ Ucompl ≫ Ucompl.ι) ⟨z₁, hz₁⟩ = (π ∣_ Ucompl ≫ Ucompl.ι) ⟨z₂, hz₂⟩
        rw [morphismRestrict_ι]; exact hEq
      exact congrArg Subtype.val (hHomeo.injective h1)
  have hπ_surj_away : ∀ {w : Y}, w ≠ y → ∃ z : J.blowup, π z = w := fun {w} hw ↦ by
    let z_sub := hHomeo.symm ⟨w, hw⟩
    refine ⟨z_sub.1, ?_⟩
    have h1 : (π ∣_ Ucompl ≫ Ucompl.ι) z_sub = Ucompl.ι ⟨w, hw⟩ :=
      congrArg Ucompl.ι (hHomeo.apply_symm_apply ⟨w, hw⟩)
    rw [morphismRestrict_ι] at h1; exact h1
  refine ⟨haway_equiv, ?_, ?_⟩
  · intro hreg' hfin_exY hfin_exZ
    rw [globalExcess, finsum_eq_sum _ hfin_exZ,
      ← Finset.sum_filter_add_sum_filter_not _ (fun z ↦ π z = y)]
    congr 1
    refine Finset.sum_nbij π ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine Finset.mem_erase.mpr ⟨hz.2, hfin_exY.mem_toFinset.mpr ?_⟩
      have hne0 : stalkExcess S' z ≠ 0 := hfin_exZ.mem_toFinset.mp hz.1
      rwa [Function.mem_support, ← haway_ex z hz.2]
    · intro z₁ hz₁ z₂ hz₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      exact hπ_inj_away hz₁.2 hz₂.2 hEq
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_erase] at hw
      obtain ⟨z, hπz⟩ := hπ_surj_away hw.1
      have hz_ne : π z ≠ y := hπz.symm ▸ hw.1
      refine ⟨z, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hfin_exZ.mem_toFinset.mpr ?_, hz_ne⟩), hπz⟩
      have hne0 : stalkExcess S w ≠ 0 := hfin_exY.mem_toFinset.mp hw.2
      rwa [Function.mem_support, haway_ex z hz_ne, hπz]
    · intro z hz; exact haway_ex z (Finset.mem_filter.mp hz).2
  · intro hreg' hfiber_rnc
    have hfinY : (nonRNCLocus S).Finite := finite_nonRNCLocus hdim hS hreg
    have hfinZ : (nonRNCLocus S').Finite := finite_nonRNCLocus hdim_bl hS'_dense hreg'
    rw [Set.ncard_eq_toFinset_card _ hfinZ, Set.ncard_eq_toFinset_card _ hfinY]
    have hcard_eq : hfinZ.toFinset.card = (hfinY.toFinset.erase y).card := by
      refine Finset.card_bij (fun z _ ↦ π z) ?_ ?_ ?_
      · intro z hz
        have hzNC : z ∈ nonRNCLocus S' := hfinZ.mem_toFinset.mp hz
        have hz_ne : π z ≠ y := fun hEq ↦ hfiber_rnc z hEq hzNC
        exact Finset.mem_erase.mpr ⟨hz_ne, hfinY.mem_toFinset.mpr ((haway_nc z hz_ne).mp hzNC)⟩
      · intro z₁ hz₁ z₂ hz₂ hEq
        have hz₁_ne : π z₁ ≠ y := fun h ↦ hfiber_rnc z₁ h (hfinZ.mem_toFinset.mp hz₁)
        have hz₂_ne : π z₂ ≠ y := fun h ↦ hfiber_rnc z₂ h (hfinZ.mem_toFinset.mp hz₂)
        exact hπ_inj_away hz₁_ne hz₂_ne hEq
      · intro w hw
        rw [Finset.mem_erase] at hw
        obtain ⟨z, hπz⟩ := hπ_surj_away hw.1
        have hz_ne : π z ≠ y := hπz.symm ▸ hw.1
        refine ⟨z, hfinZ.mem_toFinset.mpr ((haway_nc z hz_ne).mpr ?_), hπz⟩
        rw [hπz]; exact hfinY.mem_toFinset.mp hw.2
    rw [hcard_eq]
    exact Finset.card_erase_lt_of_mem (hfinY.mem_toFinset.mpr hy)

/-- Under a single closed-point blowup `π : Bl_y(Y) ⟶ Y` at `y ∈ nonRNCLocus S`, let
`S' := ⟨π ⁻¹' S ∪ π.exceptionalLocus, ...⟩`. Then:
1. `Dense (S'.compl)` and `vanishingIdeal S' = ((vanishingIdeal S).comap π).radical`.
2. `RegularCurveClosed S'` holds on `Bl_y(Y)`.
3. If `0 < stalkExcess S y`, then `globalExcess S' < globalExcess S`.
4. If `stalkExcess S y = 0`, then `globalExcess S' = globalExcess S` and
   `(nonRNCLocus S').ncard < (nonRNCLocus S).ncard`. -/
theorem pointBlowup_step_props {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y}
    (hS : Dense (S.compl : Set Y)) (hreg : RegularCurveClosed S)
    {y : Y} (hy : y ∈ nonRNCLocus S) :
    have hy_co : Order.coheight y = 2 := coheight_eq_two_of_mem_nonRNCLocus hdim hS hy
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
    let J := pointIdeal Y y hyc
    let π := J.blowupToBase
    have _ : IsRegular J.blowup := (isRegular_and_dim_pointBlowup hdim hy_co).1
    have _ : IsNoetherian J.blowup := isNoetherian_pointBlowup hdim hy_co
    let S' : Closeds J.blowup := ⟨π ⁻¹' (S : Set Y) ∪ π.exceptionalLocus,
      (S.isClosed.preimage π.continuous).union π.isClosed_exceptionalLocus⟩
    Dense (S'.compl : Set J.blowup) ∧
    Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap π).radical ∧
    RegularCurveClosed S' ∧
    (0 < stalkExcess S y → globalExcess S' < globalExcess S) ∧
    (stalkExcess S y = 0 →
      globalExcess S' = globalExcess S ∧ (nonRNCLocus S').ncard < (nonRNCLocus S).ncard) := by
  classical
  intro hy_co hyc J π hreg_bl _ S'
  have hdim_bl : topologicalKrullDim J.blowup ≤ 2 := (isRegular_and_dim_pointBlowup hdim hy_co).2
  have hyS : y ∈ (S : Set Y) := mem_of_mem_nonRNCLocus hy
  have hS'_eq_pre : (S' : Set J.blowup) = π ⁻¹' (S : Set Y) := by
    ext z; simp only [S', Closeds.coe_mk, Set.mem_union, Set.mem_preimage]
    rw [exceptionalLocus_pointBlowupToBase hdim hy_co, Scheme.IdealSheafData.support_comap]
    change (π z ∈ (S : Set Y) ∨ π z ∈ (J.support : Set Y)) ↔ π z ∈ (S : Set Y)
    rw [support_pointIdeal Y y hyc, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim id (fun hzy ↦ hzy ▸ hyS), Or.inl⟩
  have hsupp_eq : ((Scheme.IdealSheafData.vanishingIdeal S).comap π).support = S' := by
    refine Closeds.ext (by
      rw [hS'_eq_pre, Scheme.IdealSheafData.support_comap]; ext z
      change π z ∈ ((Scheme.IdealSheafData.vanishingIdeal S).support : Set Y) ↔ π z ∈ (S : Set Y)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal])
  have hS'_dense : Dense (S'.compl : Set J.blowup) := by
    have hI_dense : Dense ((Scheme.IdealSheafData.vanishingIdeal S).support.compl : Set Y) := by
      simpa [Scheme.IdealSheafData.coe_support_vanishingIdeal] using hS
    have h1 : Dense (((Scheme.IdealSheafData.vanishingIdeal S).comap π).support.compl :
        Set J.blowup) := dense_support_compl_pointBlowup hdim hI_dense hy_co
    rwa [hsupp_eq] at h1
  have hvan_eq : Scheme.IdealSheafData.vanishingIdeal S' =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap π).radical := by
    rw [← hsupp_eq, Scheme.IdealSheafData.vanishingIdeal_support]
  let A := Y.presheaf.stalk y
  have _ : IsRegularLocalRing A := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hdimA : ringKrullDim A = 2 := by rw [ringKrullDim_stalk_eq_coheight, hy_co]; rfl
  let I_y : Ideal A := (Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y
  let F_y := (I_y.finite_minimalPrimes_of_isNoetherianRing A).toFinset
  obtain ⟨branchAt, hbranch_sub, hfiber_local, hdisj_branch⟩ :=
    pointBlowup_fiber_summary hdim hreg hy hy_co S' hvan_eq
  obtain ⟨haway_equiv, hsplit_fn, hcard_fn⟩ :=
    pointBlowup_away_split hdim hS hreg hy hy_co S' hvan_eq hS'_dense
  have hreg' : RegularCurveClosed S' := by
    intro z hz_co q hq
    by_cases hzy : π z = y
    · exact (hfiber_local z hzy hz_co).1 q hq
    · obtain ⟨e, he⟩ := haway_equiv z hzy
      have hco_eq : Order.coheight z = Order.coheight (π z) := by
        apply WithBot.coe_injective
        rw [← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
        exact ringKrullDim_eq_of_ringEquiv e.symm
      rw [← he, minimalPrimes_map_ringEquiv e] at hq
      obtain ⟨q₀, hq₀, rfl⟩ := hq
      exact (hreg (π z) (hco_eq ▸ hz_co) q₀ hq₀).map_ringEquiv e
  have hfin_exY : (Function.support (stalkExcess S)).Finite :=
    (finite_nonRNCLocus hdim hS hreg).subset (support_stalkExcess_subset hdim hS hreg)
  have hfin_exZ : (Function.support (stalkExcess S')).Finite :=
    (finite_nonRNCLocus hdim_bl hS'_dense hreg').subset
      (support_stalkExcess_subset hdim_bl hS'_dense hreg')
  have hglobal_split := hsplit_fn hreg'
  refine ⟨hS'_dense, hvan_eq, hreg', ?_, ?_⟩
  · intro hpos
    have hy_in : y ∈ hfin_exY.toFinset :=
      hfin_exY.mem_toFinset.mpr (Function.mem_support.mpr (Nat.ne_of_gt hpos))
    rw [hglobal_split, globalExcess, finsum_eq_sum _ hfin_exY,
      ← Finset.add_sum_erase _ _ hy_in]
    refine Nat.add_lt_add_right ?_ _
    let T := hfin_exZ.toFinset.filter (fun z ↦ π z = y)
    have hT_props : ∀ z ∈ T, π z = y ∧ Order.coheight z = 2 := fun z hz ↦ by
      rw [Finset.mem_filter] at hz
      have hnc : z ∈ nonRNCLocus S' :=
        support_stalkExcess_subset hdim_bl hS'_dense hreg' (hfin_exZ.mem_toFinset.mp hz.1)
      exact ⟨hz.2, coheight_eq_two_of_mem_nonRNCLocus hdim_bl hS'_dense hnc⟩
    have hsum_T : ∑ z ∈ T, stalkExcess S' z =
        ∑ w ∈ T.biUnion (fun z ↦ (branchAt z).offDiag), (curveContact w.1 w.2 - 2) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        exact (hfiber_local z (hT_props z hz).1 (hT_props z hz).2).2.1
      · intro z₁ hz₁ z₂ hz₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact Finset.disjoint_left.mp
          (hdisj_branch z₁ z₂ (hT_props z₁ hz₁).1 (hT_props z₂ hz₂).1 hne)
          (Finset.mem_offDiag.mp hw₁).1 (Finset.mem_offDiag.mp hw₂).1
    let U_pairs := T.biUnion (fun z ↦ (branchAt z).offDiag)
    have hU_sub : U_pairs ⊆ F_y.offDiag := fun w hw ↦ by
      obtain ⟨z, _, hwz⟩ := Finset.mem_biUnion.mp hw
      rw [Finset.mem_offDiag] at hwz ⊢
      exact ⟨hbranch_sub z hwz.1, hbranch_sub z hwz.2.1, hwz.2.2⟩
    have hU_ge2 : ∀ w ∈ U_pairs, 2 ≤ curveContact w.1 w.2 := fun w hw ↦ by
      obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.mp hw
      exact (hfiber_local z (hT_props z hz).1 (hT_props z hz).2).2.2.2 w hwz
    rw [hsum_T, show stalkExcess S y = ∑ w ∈ F_y.offDiag, (curveContact w.1 w.2 - 1) from
      idealContactExcess_eq_sum_offDiag I_y]
    change ∑ w ∈ U_pairs, (curveContact w.1 w.2 - 2) < ∑ w ∈ F_y.offDiag, (curveContact w.1 w.2 - 1)
    by_cases hU_emp : U_pairs = ∅
    · rw [hU_emp, Finset.sum_empty]
      rwa [← idealContactExcess_eq_sum_offDiag I_y]
    · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU_emp
      have hlt1 : ∑ w ∈ U_pairs, (curveContact w.1 w.2 - 2) <
          ∑ w ∈ U_pairs, (curveContact w.1 w.2 - 1) :=
        Finset.sum_lt_sum (fun w _ ↦ by omega)
          ⟨w₀, hw₀, by have := hU_ge2 w₀ hw₀; omega⟩
      exact lt_of_lt_of_le hlt1 (Finset.sum_le_sum_of_subset hU_sub)
  · intro hzero
    have hfiber_rnc : ∀ z : J.blowup, π z = y → z ∉ nonRNCLocus S' := by
      intro z hzy hzNC
      have hz_co : Order.coheight z = 2 :=
        coheight_eq_two_of_mem_nonRNCLocus hdim_bl hS'_dense hzNC
      have hfl := hfiber_local z hzy hz_co
      have hle1 : (branchAt z).card ≤ 1 := by
        by_contra hgt
        have h1lt : 1 < (branchAt z).card := Nat.lt_of_not_ge hgt
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1lt
        have hge2 : 2 ≤ curveContact p q :=
          hfl.2.2.2 (p, q) (Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩)
        have hpI : p ∈ I_y.minimalPrimes :=
          (I_y.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp (hbranch_sub z hp)
        have hqI : q ∈ I_y.minimalPrimes :=
          (I_y.finite_minimalPrimes_of_isNoetherianRing A).mem_toFinset.mp (hbranch_sub z hq)
        have heq1 := (idealContactExcess_eq_zero_iff hdimA (hreg y hy_co)).mp hzero p hpI q hqI hpq
        omega
      exact hfl.2.2.1 hle1 hzNC
    refine ⟨?_, hcard_fn hreg' hfiber_rnc⟩
    have hT_emp : hfin_exZ.toFinset.filter (fun z ↦ π z = y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_filter] at hz
      exact hfiber_rnc z hz.2
        (support_stalkExcess_subset hdim_bl hS'_dense hreg' (hfin_exZ.mem_toFinset.mp hz.1))
    have hy_not_in : y ∉ hfin_exY.toFinset := by
      rw [Set.Finite.mem_toFinset, Function.mem_support]; exact not_not.mpr hzero
    rw [hglobal_split, hT_emp, Finset.sum_empty, zero_add, Finset.erase_eq_of_notMem hy_not_in,
      globalExcess, finsum_eq_sum _ hfin_exY]

end PointBlowupStep

section MainTheorem

/-- The exceptional locus of an isomorphism is empty. -/
private lemma exceptionalLocus_eq_empty_of_isIso {Z Y : Scheme.{u}} (f : Z ⟶ Y) [IsIso f] :
    f.exceptionalLocus = ∅ := by
  rw [f.exceptionalLocus_eq_preimage_compl, f.maxIsoOpen_eq_top_iff.mpr inferInstance]
  simp

/-- Transporting `IsRegularNormalCrossings` of `vanishingIdeal S` along a morphism `f : Z ⟶ Y`
whose restriction `f ∣_ V` is an isomorphism, onto `S_Z := f⁻¹(S) ∪ f.exceptionalLocus`. -/
private lemma rnc_comap_of_isIso_restrict {Z Y : Scheme.{u}} [IsRegular Z] (f : Z ⟶ Y)
    {S : Closeds Y} {S_Z : Closeds Z}
    (hSZ_eq : (S_Z : Set Z) = f ⁻¹' (S : Set Y) ∪ f.exceptionalLocus)
    {V : Y.Opens} (hfV : IsIso (f ∣_ V))
    (hV : ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings) :
    ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap (f ⁻¹ᵁ V).ι).IsRegularNormalCrossings := by
  let W : Z.Opens := f ⁻¹ᵁ V
  have hW_disj : Disjoint (W : Set Z) f.exceptionalLocus := by
    rw [Set.disjoint_left]
    intro z hzW hzExc
    exact (f.mem_exceptionalLocus_iff.mp hzExc) ((f.le_maxIsoOpen_iff.mpr hfV) hzW)
  have hsupp_eq : ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).support =
      (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V)).support := by
    ext z
    have hmap : V.ι ((f ∣_ V) z) = f (W.ι z) :=
      congrArg (fun φ : W.toScheme ⟶ Y ↦ φ z) (morphismRestrict_ι f V)
    have hL : z ∈ ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).support ↔
        W.ι z ∈ (S_Z : Set Z) := by
      rw [Scheme.IdealSheafData.support_comap]
      change W.ι z ∈ ((Scheme.IdealSheafData.vanishingIdeal S_Z).support : Set Z) ↔ _
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    have hR : z ∈ (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V)).support ↔
        V.ι ((f ∣_ V) z) ∈ (S : Set Y) := by
      rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
      change V.ι ((f ∣_ V) z) ∈ ((Scheme.IdealSheafData.vanishingIdeal S).support : Set Y) ↔ _
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change z ∈ ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).support ↔
      z ∈ (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V)).support
    rw [hL, hR, hmap, hSZ_eq]
    exact ⟨fun h ↦ h.resolve_right (Set.disjoint_left.mp hW_disj z.2), Or.inl⟩
  have hrad_W : ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).radical =
      (Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι := by
    refine Scheme.IdealSheafData.ext <| funext fun U ↦ U.2.ideal_ext_iff.mpr fun z hzU ↦ ?_
    rw [← ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).radical.stalkIdeal_eq_map_germ
        U z hzU,
      ← ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).stalkIdeal_eq_map_germ U z hzU,
      stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_comap]
    have hiso := ((IsOpenImmersion.iff_isIso_stalkMap (f := W.ι)).mp inferInstance).2 z
    let e := (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
    change (Ideal.map e.toRingHom _).radical = Ideal.map e.toRingHom _
    rw [← map_radical_ringEquiv e, (isRadical_stalkIdeal_vanishingIdeal S_Z (W.ι z)).radical]
  have hrad_R : (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V)).radical =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V) := by
    refine Scheme.IdealSheafData.ext <| funext fun U ↦ U.2.ideal_ext_iff.mpr fun z hzU ↦ ?_
    rw [← (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap
          (f ∣_ V)).radical.stalkIdeal_eq_map_germ U z hzU,
      ← (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap
          (f ∣_ V)).stalkIdeal_eq_map_germ U z hzU,
      stalkIdeal_radical, Scheme.IdealSheafData.stalkIdeal_comap]
    have hiso := ((IsOpenImmersion.iff_isIso_stalkMap (f := f ∣_ V)).mp inferInstance).2 z
    let e := (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
    have hradV :=
      ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).isReduced_subscheme_iff_radical_eq.mp
        hV.isReduced_subscheme
    have hstV :
        (((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).stalkIdeal ((f ∣_ V) z)).radical =
        ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).stalkIdeal ((f ∣_ V) z) := by
      rw [← stalkIdeal_radical, hradV]
    change (Ideal.map e.toRingHom _).radical = Ideal.map e.toRingHom _
    rw [← map_radical_ringEquiv e, hstV]
  have hcomap_eq : (Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι =
      ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).comap (f ∣_ V) := by
    rw [← hrad_W, ← hrad_R, ← Scheme.IdealSheafData.vanishingIdeal_support,
      ← Scheme.IdealSheafData.vanishingIdeal_support, hsupp_eq]
  have hreg_W : IsRegular W.toScheme := ⟨fun w ↦ by
    have hiso := ((IsOpenImmersion.iff_isIso_stalkMap (f := W.ι)).mp inferInstance).2 w
    let e := (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
    have _ : IsRegularLocalRing (Z.presheaf.stalk w.1) :=
      ‹IsRegular Z›.isRegularLocalRing_stalk w.1
    exact IsRegularLocalRing.of_ringEquiv e⟩
  have hlocal_W : ∀ w : W.toScheme,
      IsLocalRNC (((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).stalkIdeal w) := by
    intro w
    rw [hcomap_eq, Scheme.IdealSheafData.stalkIdeal_comap]
    have hiso := ((IsOpenImmersion.iff_isIso_stalkMap (f := f ∣_ V)).mp inferInstance).2 w
    let e := (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
    exact isLocalRNC_map_ringEquiv e (hV.2.2.2 ((f ∣_ V) w))
  exact ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).isRegularNormalCrossings_iff.mpr
    ⟨hreg_W, isEffectiveCartier_of_forall_localRNC hlocal_W,
      ((Scheme.IdealSheafData.vanishingIdeal S_Z).comap W.ι).isReduced_subscheme_iff_radical_eq.mpr
        hrad_W, hlocal_W⟩

private lemma preimage_union_exceptionalLocus_comp {Z Z₁ Y : Scheme.{u}} [IsRegular Z₁]
    (g : Z ⟶ Z₁) (f : Z₁ ⟶ Y) (hg : Function.Surjective g) (hf : IsModification f)
    (S : Closeds Y) :
    (g ≫ f) ⁻¹' (S : Set Y) ∪ (g ≫ f).exceptionalLocus =
      g ⁻¹' (f ⁻¹' (S : Set Y) ∪ f.exceptionalLocus) ∪ g.exceptionalLocus := by
  have _ : IsReduced Z₁ := Scheme.isReduced_of_regularLocus_eq_univ Z₁.regularLocus_eq_univ
  have _ : Surjective g := ⟨hg⟩
  have _ : IsSeparated f := hf.toIsProper.toIsSeparated
  rw [Scheme.Hom.exceptionalLocus_comp_of_isReduced g f, Set.preimage_union, Set.union_assoc]
  rfl

private lemma isIso_comp_pointBlowup_of_rnc {Y Z : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {S : Closeds Y} {y : Y} (hy : y ∈ nonRNCLocus S)
    (hy_co : Order.coheight y = 2)
    (g : Z ⟶ (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)
    (S' : Closeds (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)
    (hS'_eq : (S' : Set _) =
      (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase ⁻¹'
        (S : Set Y) ∪
      (pointIdeal Y y
        (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase.exceptionalLocus)
    (hg_iso : ∀ W, ((Scheme.IdealSheafData.vanishingIdeal S').comap W.ι).IsRegularNormalCrossings →
      IsIso (g ∣_ W))
    {V : Y.Opens}
    (hV : ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings) :
    IsIso ((g ≫ (pointIdeal Y y
      (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase) ∣_ V) := by
  let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
  let J := pointIdeal Y y hyc
  let π := J.blowupToBase
  have _ : IsRegular J.blowup := (isRegular_and_dim_pointBlowup hdim hy_co).1
  have hdisj : Disjoint (V : Set Y) (J.support : Set Y) := by
    rw [support_pointIdeal Y y hyc, Set.disjoint_singleton_right]
    exact fun hmem ↦ notMem_nonRNCLocus_of_isRegularNormalCrossings_comap hV hmem hy
  have hπV : IsIso (π ∣_ V) := J.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hV' := rnc_comap_of_isIso_restrict π hS'_eq hπV hV
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' (hg_iso (π ⁻¹ᵁ V) hV') hπV

/-- **Stage 1 (Elimination of all tangencies)**: by induction on `globalExcess S`, there exists a
point-blowup tower `f : Z ⟶ Y` reducing the total contact excess of `f⁻¹'(S) ∪ f.exceptionalLocus`
to `0`, preserving `RegularCurveClosed` and acting as an isomorphism over every RNC open `V ⊆ Y`. -/
theorem exists_pointBlowupTower_globalExcess_zero
    {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2)
    (S : Closeds Y) (hS : Dense (S.compl : Set Y)) (hreg : RegularCurveClosed S) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (f : Z ⟶ Y),
      IsPointBlowupTower n f ∧
      (∀ (_ : IsRegular Z) (_ : IsNoetherian Z),
        let S_Z : Closeds Z := ⟨f ⁻¹' (S : Set Y) ∪ f.exceptionalLocus,
          (S.isClosed.preimage f.continuous).union f.isClosed_exceptionalLocus⟩
        Dense (S_Z.compl : Set Z) ∧ RegularCurveClosed S_Z ∧ globalExcess S_Z = 0) ∧
      (∀ V : Y.Opens,
        ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings →
          IsIso (f ∣_ V)) := by
  obtain ⟨k, hk⟩ : ∃ k, globalExcess S ≤ k := ⟨_, le_rfl⟩
  induction k generalizing Y with
  | zero =>
    let idY : Y ⟶ Y := 𝟙 Y
    refine ⟨0, Y, idY, IsPointBlowupTower.id Y, fun _ _ ↦ ?_, fun V _ ↦ ?_⟩
    · have hEq : (⟨idY ⁻¹' (S : Set Y) ∪ idY.exceptionalLocus,
          (S.isClosed.preimage idY.continuous).union idY.isClosed_exceptionalLocus⟩ : Closeds Y) =
          S := Closeds.ext (by
            change idY ⁻¹' (S : Set Y) ∪ idY.exceptionalLocus = (S : Set Y)
            rw [exceptionalLocus_eq_empty_of_isIso idY, Set.union_empty]; rfl)
      rw [hEq]
      exact ⟨hS, hreg, Nat.le_zero.mp hk⟩
    · rw [morphismRestrict_id]; exact IsIso.id _
  | succ k ih =>
    by_cases h0 : globalExcess S = 0
    · exact ih hdim S hS hreg (h0 ▸ Nat.zero_le k)
    · have hsup_ne : (Function.support (stalkExcess S)).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hempty
        apply h0
        rw [globalExcess]
        exact finsum_eq_zero_of_forall_eq_zero fun y ↦ by
          by_contra hne; exact Set.eq_empty_iff_forall_notMem.mp hempty y hne
      obtain ⟨y, hy_sup⟩ := hsup_ne
      have hy_pos : 0 < stalkExcess S y := Nat.pos_of_ne_zero (Function.mem_support.mp hy_sup)
      have hy : y ∈ nonRNCLocus S := support_stalkExcess_subset hdim hS hreg hy_sup
      have hy_co : Order.coheight y = 2 := coheight_eq_two_of_mem_nonRNCLocus hdim hS hy
      let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
      let J := pointIdeal Y y hyc
      let π := J.blowupToBase
      have ⟨hreg_bl, hdim_bl⟩ := isRegular_and_dim_pointBlowup hdim hy_co
      have _ : IsNoetherian J.blowup := isNoetherian_pointBlowup hdim hy_co
      let S' : Closeds J.blowup := ⟨π ⁻¹' (S : Set Y) ∪ π.exceptionalLocus,
        (S.isClosed.preimage π.continuous).union π.isClosed_exceptionalLocus⟩
      obtain ⟨hS'_dense, -, hreg', hdrop, -⟩ := pointBlowup_step_props hdim hS hreg hy
      obtain ⟨n, Z, g, hg_tower, hg_props, hg_iso⟩ :=
        ih hdim_bl S' hS'_dense hreg' (Nat.le_of_lt_succ (lt_of_lt_of_le (hdrop hy_pos) hk))
      refine ⟨n + 1, Z, g ≫ π, IsPointBlowupTower.succ hdim y hy_co g hg_tower,
        fun hregZ hnoethZ ↦ ?_,
        fun V hV ↦ isIso_comp_pointBlowup_of_rnc hdim hy hy_co g S' rfl hg_iso hV⟩
      have hEq : (⟨(g ≫ π) ⁻¹' (S : Set Y) ∪ (g ≫ π).exceptionalLocus,
          (S.isClosed.preimage (g ≫ π).continuous).union (g ≫ π).isClosed_exceptionalLocus⟩ :
            Closeds Z) =
          ⟨g ⁻¹' (S' : Set J.blowup) ∪ g.exceptionalLocus,
            (S'.isClosed.preimage g.continuous).union g.isClosed_exceptionalLocus⟩ :=
        Closeds.ext (preimage_union_exceptionalLocus_comp g π hg_tower.surjective
          (isModification_pointBlowupToBase hdim hy_co) S)
      rw [hEq]
      exact hg_props hregZ hnoethZ

/-- **Stage 2 (Separation of transverse `≥ 3`-fold points)**: when `globalExcess S = 0`, by
induction on `(nonRNCLocus S).ncard`, there exists a point-blowup tower making the reduced total
transform a regular normal crossings divisor, isomorphic over every RNC open `V ⊆ Y`. -/
theorem exists_pointBlowupTower_snc_of_globalExcess_zero
    {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2)
    (S : Closeds Y) (hS : Dense (S.compl : Set Y)) (hreg : RegularCurveClosed S)
    (hzero : globalExcess S = 0) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (f : Z ⟶ Y),
      IsPointBlowupTower n f ∧
      (∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
        (E.support : Set Z) = f ⁻¹' (S : Set Y) ∪ f.exceptionalLocus) ∧
      (∀ V : Y.Opens,
        ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings →
          IsIso (f ∣_ V)) := by
  obtain ⟨k, hk⟩ : ∃ k, (nonRNCLocus S).ncard ≤ k := ⟨_, le_rfl⟩
  induction k generalizing Y with
  | zero =>
    have hempty : nonRNCLocus S = ∅ :=
      (Set.ncard_eq_zero (finite_nonRNCLocus hdim hS hreg)).mp (Nat.le_zero.mp hk)
    let idY : Y ⟶ Y := 𝟙 Y
    refine ⟨0, Y, idY, IsPointBlowupTower.id Y,
      ⟨Scheme.IdealSheafData.vanishingIdeal S,
        (isRegularNormalCrossings_vanishingIdeal_iff S).mpr hempty, ?_⟩,
      fun V _ ↦ by rw [morphismRestrict_id]; exact IsIso.id _⟩
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, exceptionalLocus_eq_empty_of_isIso idY,
      Set.union_empty]
    rfl
  | succ k ih =>
    by_cases hempty : nonRNCLocus S = ∅
    · exact ih hdim S hS hreg hzero (by rw [hempty, Set.ncard_empty]; exact Nat.zero_le k)
    · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have hy_co : Order.coheight y = 2 := coheight_eq_two_of_mem_nonRNCLocus hdim hS hy
      let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
      let J := pointIdeal Y y hyc
      let π := J.blowupToBase
      have ⟨hreg_bl, hdim_bl⟩ := isRegular_and_dim_pointBlowup hdim hy_co
      have _ : IsNoetherian J.blowup := isNoetherian_pointBlowup hdim hy_co
      let S' : Closeds J.blowup := ⟨π ⁻¹' (S : Set Y) ∪ π.exceptionalLocus,
        (S.isClosed.preimage π.continuous).union π.isClosed_exceptionalLocus⟩
      have hstalk_zero : stalkExcess S y = 0 := by
        by_contra hne
        have hfin_ex : (Function.support (stalkExcess S)).Finite :=
          (finite_nonRNCLocus hdim hS hreg).subset (support_stalkExcess_subset hdim hS hreg)
        have hpos : 0 < globalExcess S := by
          rw [globalExcess, finsum_eq_sum _ hfin_ex]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨y, hfin_ex.mem_toFinset.mpr (Function.mem_support.mpr hne), Nat.pos_of_ne_zero hne⟩
        omega
      obtain ⟨hS'_dense, -, hreg', -, hstep0⟩ := pointBlowup_step_props hdim hS hreg hy
      obtain ⟨hzero', hcard_lt⟩ := hstep0 hstalk_zero
      obtain ⟨n, Z, g, hg_tower, ⟨E, hE_rnc, hE_supp⟩, hg_iso⟩ :=
        ih hdim_bl S' hS'_dense hreg' (hzero'.trans hzero)
          (Nat.le_of_lt_succ (lt_of_lt_of_le hcard_lt hk))
      refine ⟨n + 1, Z, g ≫ π, IsPointBlowupTower.succ hdim y hy_co g hg_tower,
        ⟨E, hE_rnc, hE_supp.trans (preimage_union_exceptionalLocus_comp g π hg_tower.surjective
          (isModification_pointBlowupToBase hdim hy_co) S).symm⟩,
        fun V hV ↦ isIso_comp_pointBlowup_of_rnc hdim hy hy_co g S' rfl hg_iso hV⟩

/-- **Master Theorem (Regular Normal Crossings Resolution of Regular Curve Unions on Regular
Surfaces)**:
Let `Y` be a regular Noetherian surface (`topologicalKrullDim Y ≤ 2`) and `S ⊆ Y` a closed subset
with dense complement whose coheight-2 minimal primes are all regular curves (`p = (t)` for
`t ∈ 𝔪 \ 𝔪²`). Then there exists a finite sequence of closed-point blowups `f : Z ⟶ Y`
(`IsPointBlowupTower n f`) such that:
1. There exists a regular normal crossings ideal sheaf `E` on `Z` whose support is
   `f ⁻¹' S ∪ f.exceptionalLocus`.
2. Over every open `V ⊆ Y` where `(vanishingIdeal S)|_V` is already regular normal crossings,
   `f ∣_ V` is an isomorphism. -/
theorem exists_pointBlowupTower_isRegularNormalCrossings_of_regularCurves
    {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2)
    (S : TopologicalSpace.Closeds Y) (hS : Dense (S.compl : Set Y))
    (hreg : ∀ y : Y, Order.coheight y = 2 →
      ∀ p ∈ ((Scheme.IdealSheafData.vanishingIdeal S).stalkIdeal y).minimalPrimes,
        ∃ t ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y),
          t ∉ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ^ 2 ∧ p = Ideal.span {t}) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (f : Z ⟶ Y),
      IsPointBlowupTower n f ∧
      (∃ E : Z.IdealSheafData, E.IsRegularNormalCrossings ∧
        (E.support : Set Z) = f ⁻¹' (S : Set Y) ∪ f.exceptionalLocus) ∧
      (∀ V : Y.Opens,
        ((Scheme.IdealSheafData.vanishingIdeal S).comap V.ι).IsRegularNormalCrossings →
          IsIso (f ∣_ V)) := by
  have hregC : RegularCurveClosed S := fun y hy p hp ↦ (regularCurve_iff p).mpr (hreg y hy p hp)
  obtain ⟨n₁, Z₁, f₁, hf₁_tower, hf₁_props, hf₁_iso⟩ :=
    exists_pointBlowupTower_globalExcess_zero hdim S hS hregC
  have ⟨hreg₁, hdim₁⟩ := hf₁_tower.isRegular_and_dim hdim
  have hf₁_mod : IsModification f₁ := hf₁_tower.isModification
  have _ : IsNoetherian Z₁ := isNoetherian_of_finiteType f₁
  let S₁ : Closeds Z₁ := ⟨f₁ ⁻¹' (S : Set Y) ∪ f₁.exceptionalLocus,
    (S.isClosed.preimage f₁.continuous).union f₁.isClosed_exceptionalLocus⟩
  obtain ⟨hS₁_dense, hreg_S₁, hzero₁⟩ := hf₁_props hreg₁ inferInstance
  obtain ⟨n₂, Z, f₂, hf₂_tower, ⟨E, hE_rnc, hE_supp⟩, hf₂_iso⟩ :=
    exists_pointBlowupTower_snc_of_globalExcess_zero hdim₁ S₁ hS₁_dense hreg_S₁ hzero₁
  refine ⟨n₂ + n₁, Z, f₂ ≫ f₁, hf₂_tower.comp hf₁_tower,
    ⟨E, hE_rnc, hE_supp.trans
      (preimage_union_exceptionalLocus_comp f₂ f₁ hf₂_tower.surjective
        hf₁_tower.isModification S).symm⟩,
    fun V hV ↦ ?_⟩
  have hf₁V : IsIso (f₁ ∣_ V) := hf₁_iso V hV
  have hW_rnc := rnc_comap_of_isIso_restrict f₁ (S_Z := S₁) rfl hf₁V hV
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' (hf₂_iso (f₁ ⁻¹ᵁ V) hW_rnc) hf₁V

end MainTheorem

end AlgebraicGeometry
