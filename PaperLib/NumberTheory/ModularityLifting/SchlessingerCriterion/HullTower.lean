module

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.CompleteLocalAlg
public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.PowerSeriesQuotient

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Module

/-!
# Schlessinger's Inductive Ideal Tower and Existence of Miniversal Hulls

Under standard Lean axioms, this module proves the existence half of Schlessinger's
pro-representability and hull theorem for covariant deformation functors
`D : ArtinLocalAlg O k ⥤ Type u` over an arbitrary complete Noetherian local coefficient ring
`(O, 𝔪_O, k)` with `[IsResidueAlgebra O k]`, following M. Schlessinger (*Functors of Artin rings*,
Trans. Amer. Math. Soc. **130** (1968), 208–222, Theorem 2.11) and G. Böckle (*Deformations of
Galois representations*, Birkhäuser (2013), Theorem 2.1):

1. **`CNLAlg` packaging and reduced cotangent spaces**: `mvPowerSeriesCNLAlg` and
   `mvPowerSeriesQuotCNLAlg` package `S = MvPowerSeries (Fin d) O` and proper quotients `S ⧸ J` in
   `CNLAlg O k`, with `finrank k (ReducedCotangent O (S ⧸ J)) = d` when `J ≤ firstOrderMvIdeal O d`.
2. **Minimal liftable ideal step**: for `D` satisfying `(H1)` and `ξ ∈ D(S ⧸ I)`, the liftable
   step-ideal family `{K | IsLiftableStepIdeal D d I hI_le hI_pow ξ K}` has a unique least element
   (`exists_least_liftableStepIdeal`, `existsUnique_least_liftableStepIdeal`).
3. **Inductive hull tower and existence of miniversal hulls**: under `(H0)`–`(H3)`, iterating the
   minimal liftable ideal step from `(J_0, ξ_0)` yields `(hullTowerIdeal D q, hullTowerDeform D q)`
   with intersection `schlessingerHullIdeal D`. Chevalley's lemma produces a miniversal hull
   `schlessingerHullNatTrans D : proRepFunctor (schlessingerHullCNLAlg D) ⟶ D`
   (`exists_schlessinger_miniversal_hull`), which is a natural isomorphism iff `D` satisfies `(H4)`.

## Main declarations

- `SchlessingerHull.mvPowerSeriesCNLAlg`, `mvPowerSeriesQuotCNLAlg`,
  `finrank_reducedCotangent_mvPowerSeriesQuotCNLAlg`, `exists_least_liftableStepIdeal`,
  `existsUnique_least_liftableStepIdeal`, `hullTowerIdeal`, `hullTowerDeform`,
  `schlessingerHullIdeal`, `exists_hullTowerIdeal_le_sup_pow`, `schlessingerHullCNLAlg`,
  `schlessingerHullNatTrans`, `exists_schlessinger_miniversal_hull`,
  `isIso_schlessingerHullNatTrans_iff_hasSchlessingerH4`, `schlessingerHullNatIso`,
  `exists_schlessinger_proRepresentable_of_h4`.
-/

@[expose] public section

open CategoryTheory IsLocalRing DualNumber TrivSqZeroExt
open scoped DualNumber

universe u w

namespace SchlessingerHull

open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg

/-! ### 1. Power-Series Packaging in `CNLAlg` and Reduced Cotangent Dimension -/

section PowerSeriesPackaging

private theorem cotangentSubideal_quotient_le_map {O k : Type u} [CommRing O] [IsLocalRing O]
    [Field k] [Algebra O k] (R : CNLAlg O k) (J : Ideal R.carrier)
    (hJ : J ≤ maximalIdeal R.carrier) :
    (cotangentSubideal O (R.quotient J hJ) : Ideal (R.carrier ⧸ J)) ≤
      (cotangentSubideal O R).map (Ideal.Quotient.mk J) := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun m hm ↦ ?_) ?_
  · exact Ideal.mem_map_of_mem (Ideal.Quotient.mk J)
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem (algebraMap O R.carrier) hm))
  · have hmax_le : maximalIdeal (R.quotient J hJ).carrier ≤
        (maximalIdeal R.carrier).map (Ideal.Quotient.mk J) := fun x hx ↦ by
      have hx0 : (R.quotient J hJ).aug x = 0 := CNLAlg.aug_eq_zero_iff (R := R.quotient J hJ).mpr hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
      exact Ideal.mem_map_of_mem _ (CNLAlg.aug_eq_zero_iff (R := R).mp hx0)
    have hpow := Ideal.pow_right_mono hmax_le 2
    have hmap_pow : ((maximalIdeal R.carrier).map (Ideal.Quotient.mk J) : Ideal (R.carrier ⧸ J)) ^ 2
        = (maximalIdeal R.carrier ^ 2).map (Ideal.Quotient.mk J) := (Ideal.map_pow _ _ 2).symm
    exact hpow.trans (hmap_pow.le.trans (Ideal.map_mono le_sup_right))

/-- Quotienting any `R : CNLAlg O k` by `J ≤ cotangentSubideal O R` induces a bijective `k`-linear
map on `ReducedCotangent`. -/
theorem bijective_hullTowerCotangentMap_quotientMk {O k : Type u} [CommRing O] [IsLocalRing O]
    [Field k] [Algebra O k] [IsResidueAlgebra O k] (R : CNLAlg O k)
    (J : Ideal R.carrier) (hJ : J ≤ cotangentSubideal O R) :
    Function.Bijective (ReducedCotangent.map (O := O)
      (CNLHom.quotientMk R J (hJ.trans (cotangentSubideal_le_maximalIdeal O R)))) := by
  let hJ_max : J ≤ maximalIdeal R.carrier := hJ.trans (cotangentSubideal_le_maximalIdeal O R)
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨x₁, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q₁
    obtain ⟨x₂, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q₂
    rw [ReducedCotangent.map_mk, ReducedCotangent.map_mk, ReducedCotangent.mk_eq_mk_iff] at hq
    have hq_sub : (Ideal.Quotient.mk J (x₁.1 - x₂.1) : R.carrier ⧸ J) ∈
        (cotangentSubideal O (R.quotient J hJ_max) : Ideal (R.carrier ⧸ J)) := by
      rw [map_sub]
      exact hq
    obtain ⟨u, hu, hu_eq⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective).mp (cotangentSubideal_quotient_le_map R J hJ_max hq_sub)
    have hmem : (x₁ - x₂).1 ∈ cotangentSubideal O R := by
      change x₁.1 - x₂.1 ∈ cotangentSubideal O R
      rw [show x₁.1 - x₂.1 = u + ((x₁.1 - x₂.1) - u) by ring]
      exact add_mem hu (hJ (Ideal.Quotient.eq.mp hu_eq.symm))
    exact ReducedCotangent.mk_eq_mk_iff.mpr hmem
  · obtain ⟨y, rfl⟩ := ReducedCotangent.mk_surjective (O := O) (R.quotient J hJ_max) q
    have hy0 : (R.quotient J hJ_max).aug y.1 = 0 :=
      CNLAlg.aug_eq_zero_iff (R := R.quotient J hJ_max).mpr y.2
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := J) y.1
    rw [← hr] at hy0
    refine ⟨ReducedCotangent.mk (O := O) R ⟨r, CNLAlg.aug_eq_zero_iff (R := R).mp hy0⟩, ?_⟩
    rw [ReducedCotangent.map_mk]
    exact congrArg (ReducedCotangent.mk (O := O) (R.quotient J hJ_max)) (Subtype.ext hr)

variable (O k : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k]

/-- Formal power series algebra `MvPowerSeries (Fin d) O` packaged as an object of `CNLAlg O k`. -/
noncomputable def mvPowerSeriesCNLAlg (d : ℕ) : CNLAlg O k :=
  let _ : IsNoetherianRing (MvPowerSeries (Fin d) O) := isNoetherianRing_mvPowerSeries d
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O))
      (MvPowerSeries (Fin d) O) := isAdicComplete_mvPowerSeries_maximalIdeal d
  ⟨MvPowerSeries (Fin d) O, mvPowAug O k d,
    mvPowAug_surjective (IsResidueAlgebra.surjective (O := O) (k := k)) d⟩

/-- Underlying carrier of `mvPowerSeriesCNLAlg O k d` is `MvPowerSeries (Fin d) O`. -/
@[simp, grind =] theorem mvPowerSeriesCNLAlg_carrier (d : ℕ) :
    (mvPowerSeriesCNLAlg O k d).carrier = MvPowerSeries (Fin d) O := rfl

/-- Augmentation of `mvPowerSeriesCNLAlg O k d` is `mvPowAug O k d`. -/
@[simp, grind =] theorem mvPowerSeriesCNLAlg_aug (d : ℕ) :
    (mvPowerSeriesCNLAlg O k d).aug = mvPowAug O k d := rfl

/-- Proper power-series quotient `MvPowerSeries (Fin d) O ⧸ J` packaged in `CNLAlg O k`. -/
noncomputable def mvPowerSeriesQuotCNLAlg (d : ℕ) (J : Ideal (MvPowerSeries (Fin d) O))
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)) : CNLAlg O k :=
  (mvPowerSeriesCNLAlg O k d).quotient J hJ

/-- Underlying carrier of `mvPowerSeriesQuotCNLAlg O k d J hJ`. -/
@[grind =] theorem mvPowerSeriesQuotCNLAlg_carrier (d : ℕ)
    (J : Ideal (MvPowerSeries (Fin d) O))
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)) :
    (mvPowerSeriesQuotCNLAlg O k d J hJ).carrier = (MvPowerSeries (Fin d) O ⧸ J) := rfl

/-- Augmentation of `mvPowerSeriesQuotCNLAlg O k d J hJ` on `Ideal.Quotient.mk J f`. -/
@[simp, grind =] theorem mvPowerSeriesQuotCNLAlg_aug_mk (d : ℕ)
    (J : Ideal (MvPowerSeries (Fin d) O))
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)) (f : MvPowerSeries (Fin d) O) :
    (mvPowerSeriesQuotCNLAlg O k d J hJ).aug
      (Ideal.Quotient.mk J f : MvPowerSeries (Fin d) O ⧸ J) = mvPowAug O k d f := rfl

/-- Canonical projection `mvPowerSeriesCNLAlg O k d → mvPowerSeriesQuotCNLAlg O k d J hJ`. -/
noncomputable def mvPowerSeriesQuotCNLHom (d : ℕ) (J : Ideal (MvPowerSeries (Fin d) O))
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)) :
    CNLHom (mvPowerSeriesCNLAlg O k d) (mvPowerSeriesQuotCNLAlg O k d J hJ) :=
  CNLHom.quotientMk (mvPowerSeriesCNLAlg O k d) J hJ

/-- Canonical `k`-linear isomorphism `ReducedCotangent O (mvPowerSeriesCNLAlg O k d) ≃ₗ[k]
(Fin d → k)` extracting linear coefficients modulo `𝔪_O`. -/
noncomputable def mvPowerSeriesReducedCotangentEquiv (d : ℕ) :
    ReducedCotangent O (mvPowerSeriesCNLAlg O k d) ≃ₗ[k] (Fin d → k) :=
  let S := mvPowerSeriesCNLAlg O k d
  let hπ : Function.Surjective (algebraMap O k) := IsResidueAlgebra.surjective (O := O) (k := k)
  let evalHom : MvPowerSeries (Fin d) O →ₐ[O] TrivSqZeroExt k (Fin d → k) :=
    (firstOrderMvQuotAlgEquiv O k hπ d).toAlgHom.comp
      (Ideal.Quotient.mkₐ O (firstOrderMvIdeal O d))
  have hev_fst : ∀ f : MvPowerSeries (Fin d) O, (evalHom f).fst = mvPowAug O k d f := fun f ↦ by
    simp [evalHom]
  have hker : ∀ f : MvPowerSeries (Fin d) O, evalHom f = 0 ↔ f ∈ cotangentSubideal O S := fun f ↦ by
    change firstOrderMvQuotAlgEquiv O k hπ d (Ideal.Quotient.mk (firstOrderMvIdeal O d) f) = 0 ↔
      f ∈ firstOrderMvIdeal O d
    rw [map_eq_zero_iff _ (firstOrderMvQuotAlgEquiv O k hπ d).injective,
      Ideal.Quotient.eq_zero_iff_mem]
  LinearEquiv.ofBijective
    { toFun := ReducedCotangent.lift (O := O) S (fun x ↦ (evalHom x.1).snd) fun x₁ x₂ hx ↦ by
        let f₁ : MvPowerSeries (Fin d) O := x₁.1
        let f₂ : MvPowerSeries (Fin d) O := x₂.1
        have h0 : evalHom (f₁ - f₂) = 0 := (hker (f₁ - f₂)).mpr hx
        rw [map_sub, sub_eq_zero] at h0
        exact congrArg TrivSqZeroExt.snd h0
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) S q₁
        obtain ⟨y, rfl⟩ := ReducedCotangent.mk_surjective (O := O) S q₂
        rw [← ReducedCotangent.mk_add, ReducedCotangent.lift_mk, ReducedCotangent.lift_mk,
          ReducedCotangent.lift_mk]
        let fx : MvPowerSeries (Fin d) O := x.1
        let fy : MvPowerSeries (Fin d) O := y.1
        change (evalHom (fx + fy)).snd = (evalHom fx).snd + (evalHom fy).snd
        rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c q ↦ by
        obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) S q
        obtain ⟨r, rfl⟩ := S.aug_surjective c
        rw [RingHom.id_apply, ReducedCotangent.aug_smul_mk, ReducedCotangent.lift_mk,
          ReducedCotangent.lift_mk]
        let fr : MvPowerSeries (Fin d) O := r
        let fx : MvPowerSeries (Fin d) O := x.1
        change (evalHom (fr * fx)).snd = mvPowAug O k d fr • (evalHom fx).snd
        have hxf : (evalHom fx).fst = 0 :=
          (hev_fst fx).trans (CNLAlg.aug_eq_zero_iff (R := S).mpr x.2)
        rw [map_mul, TrivSqZeroExt.snd_mul, hev_fst fr, hxf, MulOpposite.op_zero, zero_smul,
          add_zero] }
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := ReducedCotangent.mk_surjective (O := O) S q₁
      obtain ⟨x₂, rfl⟩ := ReducedCotangent.mk_surjective (O := O) S q₂
      let f₁ : MvPowerSeries (Fin d) O := x₁.1
      let f₂ : MvPowerSeries (Fin d) O := x₂.1
      change (evalHom f₁).snd = (evalHom f₂).snd at hq
      have hsnd : (evalHom (f₁ - f₂)).snd = 0 := by
        rw [map_sub, TrivSqZeroExt.snd_sub, hq, sub_self]
      have hfst : (evalHom (f₁ - f₂)).fst = 0 :=
        (hev_fst (f₁ - f₂)).trans (CNLAlg.aug_eq_zero_iff (R := S).mpr (x₁ - x₂).2)
      exact ReducedCotangent.mk_eq_mk_iff.mpr ((hker (f₁ - f₂)).mp (TrivSqZeroExt.ext hfst hsnd)),
     fun w ↦ by
      obtain ⟨q₀, hq₀⟩ := (firstOrderMvQuotAlgEquiv O k hπ d).surjective (TrivSqZeroExt.inr w)
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := firstOrderMvIdeal O d) q₀
      have hf_ev : evalHom f = TrivSqZeroExt.inr w := hq₀
      have hf_aug : S.aug f = 0 := (hev_fst f).symm.trans (congrArg TrivSqZeroExt.fst hf_ev)
      refine ⟨ReducedCotangent.mk (O := O) S ⟨f, CNLAlg.aug_eq_zero_iff (R := S).mp hf_aug⟩, ?_⟩
      exact congrArg TrivSqZeroExt.snd hf_ev⟩

/-- Evaluation of `mvPowerSeriesReducedCotangentEquiv O k d` on `ReducedCotangent.mk`. -/
@[simp, grind =] theorem mvPowerSeriesReducedCotangentEquiv_apply_mk (d : ℕ)
    (x : maximalIdeal (mvPowerSeriesCNLAlg O k d).carrier) (i : Fin d) :
    mvPowerSeriesReducedCotangentEquiv O k d
      (ReducedCotangent.mk (O := O) (mvPowerSeriesCNLAlg O k d) x) i =
      algebraMap O k (x.1.coeff (Finsupp.single i 1)) := by
  let fx : MvPowerSeries (Fin d) O := x.1
  let hπ : Function.Surjective (algebraMap O k) := IsResidueAlgebra.surjective (O := O) (k := k)
  change (firstOrderMvQuotAlgEquiv O k hπ d
    (Ideal.Quotient.mk (firstOrderMvIdeal O d) fx)).snd i =
    algebraMap O k (fx.coeff (Finsupp.single i 1))
  simp

/-- Canonical `k`-linear isomorphism `ReducedCotangent O (S ⧸ J) ≃ₗ[k] (Fin d → k)` whenever
`J ≤ firstOrderMvIdeal O d`. -/
noncomputable def mvPowerSeriesQuotReducedCotangentEquiv (d : ℕ)
    (J : Ideal (MvPowerSeries (Fin d) O)) (hJ : J ≤ firstOrderMvIdeal O d) :
    ReducedCotangent O (mvPowerSeriesQuotCNLAlg O k d J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d))) ≃ₗ[k] (Fin d → k) :=
  (LinearEquiv.ofBijective
    (ReducedCotangent.map (O := O) (CNLHom.quotientMk (mvPowerSeriesCNLAlg O k d) J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d))))
    (bijective_hullTowerCotangentMap_quotientMk (mvPowerSeriesCNLAlg O k d) J hJ)).symm.trans
    (mvPowerSeriesReducedCotangentEquiv O k d)

/-- The reduced cotangent space of `mvPowerSeriesCNLAlg O k d` has `k`-dimension `d`. -/
@[scoped simp] theorem finrank_reducedCotangent_mvPowerSeriesCNLAlg (d : ℕ) :
    Module.finrank k (ReducedCotangent O (mvPowerSeriesCNLAlg O k d)) = d :=
  (mvPowerSeriesReducedCotangentEquiv O k d).finrank_eq.trans (Module.finrank_fin_fun k)

/-- The tangent space of `proRepFunctor (mvPowerSeriesCNLAlg O k d)` has `k`-dimension `d`. -/
@[scoped simp] theorem finrank_tangentSpace_mvPowerSeriesCNLAlg (d : ℕ) :
    Module.finrank k (TangentSpace (proRepFunctor (mvPowerSeriesCNLAlg O k d))) = d :=
  (finrank_tangentSpace_proRepFunctor (mvPowerSeriesCNLAlg O k d)).trans
    (finrank_reducedCotangent_mvPowerSeriesCNLAlg O k d)

/-- Whenever `J ≤ firstOrderMvIdeal O d`, `ReducedCotangent O (S ⧸ J)` has `k`-dimension `d`. -/
theorem finrank_reducedCotangent_mvPowerSeriesQuotCNLAlg (d : ℕ)
    (J : Ideal (MvPowerSeries (Fin d) O)) (hJ : J ≤ firstOrderMvIdeal O d)
    (hJ_max : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) :=
      hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d)) :
    Module.finrank k (ReducedCotangent O (mvPowerSeriesQuotCNLAlg O k d J hJ_max)) = d :=
  (mvPowerSeriesQuotReducedCotangentEquiv O k d J hJ).finrank_eq.trans (Module.finrank_fin_fun k)

/-- Whenever `J ≤ firstOrderMvIdeal O d`, `TangentSpace (proRepFunctor (S ⧸ J))` has `k`-dimension
`d`. -/
theorem finrank_tangentSpace_mvPowerSeriesQuotCNLAlg (d : ℕ)
    (J : Ideal (MvPowerSeries (Fin d) O)) (hJ : J ≤ firstOrderMvIdeal O d)
    (hJ_max : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) :=
      hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d)) :
    Module.finrank k
      (TangentSpace (proRepFunctor (mvPowerSeriesQuotCNLAlg O k d J hJ_max))) = d :=
  (finrank_tangentSpace_proRepFunctor (mvPowerSeriesQuotCNLAlg O k d J hJ_max)).trans
    (finrank_reducedCotangent_mvPowerSeriesQuotCNLAlg O k d J hJ hJ_max)

end PowerSeriesPackaging

/-! ### 2. Minimal Liftable Ideal Step (Schlessinger 1968, Theorem 2.11, Step 1) -/

section MinimalLiftableIdeal

/-- Adic nilpotency bound for any step ideal `K` satisfying `𝔪_S * I ≤ K`. -/
theorem hullTowerStepPowLe {S : Type*} [CommRing S] [IsLocalRing S] {I K : Ideal S}
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal S ^ N ≤ I)
    (hK_mul : IsLocalRing.maximalIdeal S * I ≤ K) :
    ∃ N : ℕ, IsLocalRing.maximalIdeal S ^ N ≤ K := by
  obtain ⟨N, hN⟩ := hI_pow
  refine ⟨N + 1, ?_⟩
  rw [pow_succ']
  exact (Ideal.mul_mono_right hN).trans hK_mul

variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] [Field k] [Algebra O k]
  [IsResidueAlgebra O k]

/-- Predicate `K ∈ ℱ(I, ξ)` on ideals `K` of `S = MvPowerSeries (Fin d) O` asserting
`𝔪_S * I ≤ K ≤ I` and existence of a lift of `ξ ∈ D(S ⧸ I)` to `D(S ⧸ K)` along `S ⧸ K → S ⧸ I`. -/
def IsLiftableStepIdeal (D : ArtinLocalAlg O k ⥤ Type w) (d : ℕ)
    (I : Ideal (MvPowerSeries (Fin d) O))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I)
    (ξ : D.obj (mvPowQuotArtin O k IsResidueAlgebra.surjective d I hI_le hI_pow))
    (K : Ideal (MvPowerSeries (Fin d) O)) : Prop :=
  ∃ (hK_mul : IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) * I ≤ K) (hK_le : K ≤ I),
    ∃ ξK : D.obj (mvPowQuotArtin O k IsResidueAlgebra.surjective d K
        (hK_le.trans hI_le) (hullTowerStepPowLe hI_pow hK_mul)),
      D.map (mvPowQuotArtinHom hK_le) ξK = ξ

/-- Unfolded characterization of `IsLiftableStepIdeal`. -/
@[simp, grind =] theorem isLiftableStepIdeal_iff (D : ArtinLocalAlg O k ⥤ Type w) (d : ℕ)
    (I : Ideal (MvPowerSeries (Fin d) O))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I)
    (ξ : D.obj (mvPowQuotArtin O k IsResidueAlgebra.surjective d I hI_le hI_pow))
    (K : Ideal (MvPowerSeries (Fin d) O)) :
    IsLiftableStepIdeal D d I hI_le hI_pow ξ K ↔
      ∃ (hK_mul : IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) * I ≤ K) (hK_le : K ≤ I),
        ∃ ξK : D.obj (mvPowQuotArtin O k IsResidueAlgebra.surjective d K
            (hK_le.trans hI_le) (hullTowerStepPowLe hI_pow hK_mul)),
          D.map (mvPowQuotArtinHom hK_le) ξK = ξ := Iff.rfl

namespace IsLiftableStepIdeal
variable {D : ArtinLocalAlg O k ⥤ Type w} {d : ℕ} {I : Ideal (MvPowerSeries (Fin d) O)}
  {hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
  {hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I}
  {ξ : D.obj (mvPowQuotArtin O k IsResidueAlgebra.surjective d I hI_le hI_pow)}
  {K K' : Ideal (MvPowerSeries (Fin d) O)}
/-- Lower filtration bound `𝔪_S * I ≤ K`. -/
theorem mul_le (h : IsLiftableStepIdeal D d I hI_le hI_pow ξ K) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) * I ≤ K := h.1

/-- Upper inclusion `K ≤ I`. -/
theorem le (h : IsLiftableStepIdeal D d I hI_le hI_pow ξ K) : K ≤ I := h.2.1

/-- Maximal-ideal containment `K ≤ 𝔪_S`. -/
theorem le_maximalIdeal (h : IsLiftableStepIdeal D d I hI_le hI_pow ξ K) :
    K ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) := h.le.trans hI_le

/-- The base ideal `I` itself belongs to `ℱ(I, ξ)` via `ξ` and the identity morphism. -/
theorem self : IsLiftableStepIdeal D d I hI_le hI_pow ξ I :=
  ⟨Ideal.mul_le_right, le_rfl, ξ,
    (congrArg (fun f ↦ D.map f ξ) mvPowQuotArtinHom_refl).trans (Functor.map_id_apply D _ ξ)⟩

/-- Pushforward closure of `ℱ(I, ξ)`: if `K ∈ ℱ(I, ξ)` and `K ≤ K' ≤ I`, then `K' ∈ ℱ(I, ξ)`. -/
theorem mono_of_le (hK : IsLiftableStepIdeal D d I hI_le hI_pow ξ K)
    (hKK' : K ≤ K') (hK'I : K' ≤ I) : IsLiftableStepIdeal D d I hI_le hI_pow ξ K' := by
  obtain ⟨hK_mul, _, ξK, hξK⟩ := hK
  refine ⟨hK_mul.trans hKK', hK'I, D.map (mvPowQuotArtinHom hKK') ξK, ?_⟩
  rw [← Functor.map_comp_apply, mvPowQuotArtinHom_comp]
  exact hξK
end IsLiftableStepIdeal

private theorem isIso_mvPowQuot_pullbackLift {d : ℕ} {I J K' : Ideal (MvPowerSeries (Fin d) O)}
    {hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)}
    {hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I}
    {hJ_le : J ≤ I} {hJ_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ J}
    {hK'_le : K' ≤ I}
    {hK'_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ K'}
    {hJK'_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ J ⊓ K'}
    (hsup : J ⊔ K' = I) :
    let qJI := mvPowQuotArtinHom (O := O) (k := k) (hπ := IsResidueAlgebra.surjective)
      (h₁ := hJ_le.trans hI_le) (hp₁ := hJ_pow) (h₂ := hI_le) (hp₂ := hI_pow) hJ_le
    let qK'I := mvPowQuotArtinHom (O := O) (k := k) (hπ := IsResidueAlgebra.surjective)
      (h₁ := hK'_le.trans hI_le) (hp₁ := hK'_pow) (h₂ := hI_le) (hp₂ := hI_pow) hK'_le
    let π₁ := mvPowQuotArtinHom (O := O) (k := k) (hπ := IsResidueAlgebra.surjective)
      (h₁ := (inf_le_left.trans hJ_le).trans hI_le) (hp₁ := hJK'_pow)
      (h₂ := hJ_le.trans hI_le) (hp₂ := hJ_pow) (inf_le_left : J ⊓ K' ≤ J)
    let π₂ := mvPowQuotArtinHom (O := O) (k := k) (hπ := IsResidueAlgebra.surjective)
      (h₁ := (inf_le_left.trans hJ_le).trans hI_le) (hp₁ := hJK'_pow)
      (h₂ := hK'_le.trans hI_le) (hp₂ := hK'_pow) (inf_le_right : J ⊓ K' ≤ K')
    IsIso ((ArtinLocalAlg.isPullback qJI qK'I (mvPowQuotArtinHom_surjective hK'_le)).lift π₁ π₂
      ((mvPowQuotArtinHom_comp inf_le_left hJ_le).trans
        (mvPowQuotArtinHom_comp inf_le_right hK'_le).symm)) := by
  intro qJI qK'I π₁ π₂
  let AJK' := mvPowQuotArtin O k IsResidueAlgebra.surjective d (J ⊓ K')
    ((inf_le_left.trans hJ_le).trans hI_le) hJK'_pow
  let ip := ArtinLocalAlg.isPullback qJI qK'I (mvPowQuotArtinHom_surjective hK'_le)
  let hcomm : π₁ ≫ qJI = π₂ ≫ qK'I := (mvPowQuotArtinHom_comp inf_le_left hJ_le).trans
    (mvPowQuotArtinHom_comp inf_le_right hK'_le).symm
  let Φ : AJK' ⟶ _ := ip.lift π₁ π₂ hcomm
  have hΦ_fst : ∀ x : AJK'.obj.left, (Φ.hom.left.hom x).1.1 = π₁.hom.left.hom x := fun x ↦ by
    have hf := congrArg (fun θ ↦ θ.hom.left.hom x) (ip.lift_fst π₁ π₂ hcomm)
    rwa [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at hf
  have hΦ_snd : ∀ x : AJK'.obj.left, (Φ.hom.left.hom x).1.2 = π₂.hom.left.hom x := fun x ↦ by
    have hs := congrArg (fun θ ↦ θ.hom.left.hom x) (ip.lift_snd π₁ π₂ hcomm)
    rwa [comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at hs
  refine ArtinLocalAlg.isIso_iff_bijective.mpr ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := J ⊓ K') x₁
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := J ⊓ K') x₂
    have h₁ := (hΦ_fst x₁).symm.trans ((congrArg (fun z ↦ z.1.1) hx).trans (hΦ_fst x₂))
    have h₂ := (hΦ_snd x₁).symm.trans ((congrArg (fun z ↦ z.1.2) hx).trans (hΦ_snd x₂))
    rw [← ha, ← hb, mvPowQuotArtinHom_apply_mk, mvPowQuotArtinHom_apply_mk] at h₁ h₂
    rw [← ha, ← hb]
    exact Ideal.Quotient.eq.mpr ⟨Ideal.Quotient.eq.mp h₁, Ideal.Quotient.eq.mp h₂⟩
  · obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (I := J) y.1.1
    obtain ⟨s₂, hs₂⟩ := Ideal.Quotient.mk_surjective (I := K') y.1.2
    have hy_eq : qJI.hom.left.hom y.1.1 = qK'I.hom.left.hom y.1.2 := y.2
    rw [← hs₁, ← hs₂, mvPowQuotArtinHom_apply_mk, mvPowQuotArtinHom_apply_mk] at hy_eq
    obtain ⟨u, huJ, w, hwK', huw⟩ := Submodule.mem_sup.mp (hsup ▸ Ideal.Quotient.eq.mp hy_eq)
    let x₀ : AJK'.obj.left := Ideal.Quotient.mk (J ⊓ K') (s₁ - u)
    refine ⟨x₀, Subtype.ext (Prod.ext ?_ ?_)⟩
    · rw [hΦ_fst x₀]
      change π₁.hom.left.hom (Ideal.Quotient.mk (J ⊓ K') (s₁ - u)) = y.1.1
      rw [mvPowQuotArtinHom_apply_mk, ← hs₁]
      exact Ideal.Quotient.eq.mpr ((show -u = s₁ - u - s₁ by ring) ▸ neg_mem huJ)
    · rw [hΦ_snd x₀]
      change π₂.hom.left.hom (Ideal.Quotient.mk (J ⊓ K') (s₁ - u)) = y.1.2
      rw [mvPowQuotArtinHom_apply_mk, ← hs₂]
      exact Ideal.Quotient.eq.mpr
        ((show w = s₁ - u - s₂ by rw [sub_right_comm, ← huw, add_sub_cancel_left]) ▸ hwK')

/-- **Minimal Liftable Ideal Step (Schlessinger 1968, Theorem 2.11, Step 1)**: for any covariant
functor `D : ArtinLocalAlg O k ⥤ Type w` satisfying `(H1)`, any ideal `I ≤ 𝔪_S` of
`S = MvPowerSeries (Fin d) O` containing a power of `𝔪_S`, and any `ξ ∈ D(S ⧸ I)`, the set of
liftable ideals `ℱ(I, ξ) = {K | IsLiftableStepIdeal D d I hI_le hI_pow ξ K}` possesses a smallest
element with respect to inclusion. -/
theorem exists_least_liftableStepIdeal (D : ArtinLocalAlg O k ⥤ Type w) [HasSchlessingerH1 D]
    (d : ℕ) (I : Ideal (MvPowerSeries (Fin d) O))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I)
    (ξ : D.obj (mvPowQuotArtin O k IsResidueAlgebra.surjective d I hI_le hI_pow)) :
    ∃ J : Ideal (MvPowerSeries (Fin d) O),
      IsLeast {K | IsLiftableStepIdeal D d I hI_le hI_pow ξ K} J := by
  classical
  let S := MvPowerSeries (Fin d) O
  let _ : IsNoetherianRing S := isNoetherianRing_mvPowerSeries d
  let 𝔪 : Ideal S := IsLocalRing.maximalIdeal S
  let mI : Ideal S := 𝔪 * I
  let _ : IsArtinianRing (S ⧸ mI) :=
    isArtinianRing_quotient_of_pow_le Ideal.mul_le_left (hullTowerStepPowLe hI_pow le_rfl)
  let T : Set (Ideal (S ⧸ mI)) :=
    { Q | ∃ J : Ideal S, IsLiftableStepIdeal D d I hI_le hI_pow ξ J ∧
      Q = J.map (Ideal.Quotient.mk mI) }
  have hT_ne : T.Nonempty := ⟨I.map (Ideal.Quotient.mk mI), I, IsLiftableStepIdeal.self, rfl⟩
  obtain ⟨Qmin, ⟨J, hJ_lift, rfl⟩, hmin⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Ideal (S ⧸ mI) → _ → Prop)).has_min T hT_ne
  refine ⟨J, hJ_lift, fun K hK_lift ↦ ?_⟩
  by_contra hnot
  obtain ⟨v, hvJ, hvK⟩ : ∃ v ∈ J, v ∉ K := Set.not_subset.mp hnot
  obtain ⟨hJ_mul, hJ_le, ξJ, hξJ⟩ := hJ_lift
  obtain ⟨hK_mul, hK_le, ξK, hξK⟩ := hK_lift
  let AK := mvPowQuotArtin O k IsResidueAlgebra.surjective d K
    (hK_le.trans hI_le) (hullTowerStepPowLe hI_pow hK_mul)
  let QI : Ideal AK.obj.left := I.map (Ideal.Quotient.mk K)
  have hQI_mul : IsLocalRing.maximalIdeal AK.obj.left * QI = ⊥ := by
    have hmul : (IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk K) *
        I.map (Ideal.Quotient.mk K) = ⊥ := by
      rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact hK_mul
    rw [maximalIdeal_mvPowQuotArtin IsResidueAlgebra.surjective d K (hK_le.trans hI_le)
      (hullTowerStepPowLe hI_pow hK_mul)]
    exact hmul
  let _ : Module k QI := moduleResidueOfMaximalIdealMulEqBot QI hQI_mul
  let vbar : QI := ⟨Ideal.Quotient.mk K v, Ideal.mem_map_of_mem _ (hJ_le hvJ)⟩
  have hvbar_ne : vbar ∉ (⊥ : Submodule k QI) := by
    rw [Submodule.mem_bot]
    exact fun h0 ↦ hvK (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0))
  obtain ⟨ℓ, hℓv, _⟩ := Submodule.exists_le_ker_of_notMem hvbar_ne
  let Hk : Submodule k QI := LinearMap.ker ℓ
  let H_ideal : Ideal AK.obj.left :=
    ((submoduleOrderIsoOfMaximalIdealMulEqBot QI hQI_mul).symm Hk).map QI.subtype
  let K' : Ideal S := H_ideal.comap (Ideal.Quotient.mk K)
  have hKK' : K ≤ K' := fun s hs ↦ by
    change Ideal.Quotient.mk K s ∈ H_ideal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs]
    exact H_ideal.zero_mem
  have hK'I : K' ≤ I := fun s hs ↦ by
    obtain ⟨⟨x, hxI⟩, _, hx_eq⟩ := hs
    have hxs : (Ideal.Quotient.mk K s : S ⧸ K) = x := hx_eq.symm
    have hs_mem : Ideal.Quotient.mk K s ∈ I.map (Ideal.Quotient.mk K) := hxs ▸ hxI
    obtain ⟨t, htI, hts⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hs_mem
    rw [show s = t + (s - t) by ring]
    exact add_mem htI (hK_le (Ideal.Quotient.eq.mp hts.symm))
  have hvK' : v ∉ K' := fun ⟨y, hyH, hy_eq⟩ ↦ by
    have hyv : y = vbar := Subtype.ext hy_eq
    exact hℓv (hyv ▸ hyH)
  have hI_decomp : ∀ z ∈ I, ∃ s : S, z - s * v ∈ K' := fun z hzI ↦ by
    let zbar : QI := ⟨Ideal.Quotient.mk K z, Ideal.mem_map_of_mem _ hzI⟩
    let c : k := ℓ zbar * (ℓ vbar)⁻¹
    obtain ⟨s, hs⟩ := mvPowAug_surjective (IsResidueAlgebra.surjective (O := O) (k := k)) d c
    have hrem_ker : zbar - c • vbar ∈ Hk := by
      change ℓ (zbar - c • vbar) = 0
      rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hℓv, mul_one, sub_self]
    let mkKs : AK.obj.left := Ideal.Quotient.mk K s
    have hsmul_eq : c • vbar = mkKs • vbar := by
      have h1 := smul_moduleResidueOfMaximalIdealMulEqBot QI hQI_mul mkKs vbar
      have haug : AK.augmentation mkKs = c :=
        (mvPowQuotArtin_augmentation_mk IsResidueAlgebra.surjective d K _ _ s).trans hs
      rwa [haug] at h1
    refine ⟨s, zbar - c • vbar, hrem_ker, ?_⟩
    change ((zbar - c • vbar : QI) : AK.obj.left) = Ideal.Quotient.mk K (z - s * v)
    rw [hsmul_eq]
    change (Ideal.Quotient.mk K z - Ideal.Quotient.mk K s * Ideal.Quotient.mk K v : S ⧸ K) =
      Ideal.Quotient.mk K (z - s * v)
    rw [map_sub, map_mul]
  have hJK'_sup : J ⊔ K' = I := by
    refine le_antisymm (sup_le hJ_le hK'I) fun z hzI ↦ ?_
    obtain ⟨s, hs⟩ := hI_decomp z hzI
    rw [show z = s * v + (z - s * v) by ring]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ hvJ) hs
  have hJK'_lt : (J ⊓ K').map (Ideal.Quotient.mk mI) < J.map (Ideal.Quotient.mk mI) := by
    refine lt_of_le_of_ne (Ideal.map_mono inf_le_left) fun heq ↦ ?_
    have hv_in : Ideal.Quotient.mk mI v ∈ (J ⊓ K').map (Ideal.Quotient.mk mI) :=
      heq ▸ Ideal.mem_map_of_mem _ hvJ
    obtain ⟨u, ⟨_, huK'⟩, huv⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hv_in
    rw [show v = u + (v - u) by ring] at hvK'
    exact hvK' (add_mem huK' (hKK' (hK_mul (Ideal.Quotient.eq.mp huv.symm))))
  have hK'_mul : mI ≤ K' := hK_mul.trans hKK'
  have hJK'_mul : mI ≤ J ⊓ K' := le_inf hJ_mul hK'_mul
  have hJK'_le : J ⊓ K' ≤ I := inf_le_left.trans hJ_le
  let AJ := mvPowQuotArtin O k IsResidueAlgebra.surjective d J
    (hJ_le.trans hI_le) (hullTowerStepPowLe hI_pow hJ_mul)
  let AK' := mvPowQuotArtin O k IsResidueAlgebra.surjective d K'
    (hK'I.trans hI_le) (hullTowerStepPowLe hI_pow hK'_mul)
  let AI := mvPowQuotArtin O k IsResidueAlgebra.surjective d I hI_le hI_pow
  let AJK' := mvPowQuotArtin O k IsResidueAlgebra.surjective d (J ⊓ K')
    (hJK'_le.trans hI_le) (hullTowerStepPowLe hI_pow hJK'_mul)
  let qJI : AJ ⟶ AI := mvPowQuotArtinHom hJ_le
  let qK'I : AK' ⟶ AI := mvPowQuotArtinHom hK'I
  have hqK'I_small : IsSmallExtension qK'I := by
    let t : AK'.obj.left := Ideal.Quotient.mk K' v
    have ht0 : t ≠ 0 := fun h0 ↦ hvK' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    refine (isSmallExtension_iff qK'I).mpr ⟨mvPowQuotArtinHom_surjective hK'I, t, ht0,
      le_antisymm (fun x hx ↦ ?_) ?_, fun m hm ↦ ?_⟩
    · obtain ⟨z, hz_mk⟩ := Ideal.Quotient.mk_surjective (I := K') x
      have hz0 : qK'I.hom.left.hom (Ideal.Quotient.mk K' z : S ⧸ K') = 0 := hz_mk ▸ hx
      rw [mvPowQuotArtinHom_apply_mk] at hz0
      obtain ⟨s, hsK'⟩ := hI_decomp z (Ideal.Quotient.eq_zero_iff_mem.mp hz0)
      have h0 : (Ideal.Quotient.mk K' (z - s * v) : S ⧸ K') = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hsK'
      rw [map_sub, map_mul, sub_eq_zero] at h0
      rw [← hz_mk]
      exact Ideal.mem_span_singleton'.mpr ⟨Ideal.Quotient.mk K' s, h0.symm⟩
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change qK'I.hom.left.hom (Ideal.Quotient.mk K' v : S ⧸ K') = 0
      rw [mvPowQuotArtinHom_apply_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ_le hvJ)
    · obtain ⟨u, hu_mk⟩ := Ideal.Quotient.mk_surjective (I := K') m
      have hm0 : AK'.augmentation m = 0 := ArtinLocalAlg.augmentation_eq_zero_iff.mpr hm
      rw [← hu_mk, mvPowQuotArtin_augmentation_mk] at hm0
      have hu_m : u ∈ 𝔪 := by
        change u ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)
        rwa [← ker_mvPowAug_eq_maximalIdeal_of_surjective
          (IsResidueAlgebra.surjective (O := O) (k := k)) d]
      rw [← hu_mk]
      change (Ideal.Quotient.mk K' u : S ⧸ K') * Ideal.Quotient.mk K' v = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact hK'_mul (Ideal.mul_mem_mul hu_m (hJ_le hvJ))
  let ξK' : D.obj AK' := D.map (mvPowQuotArtinHom hKK') ξK
  have hξK' : D.map qK'I ξK' = ξ := by
    rw [← Functor.map_comp_apply, mvPowQuotArtinHom_comp]
    exact hξK
  obtain ⟨z, hz⟩ := HasSchlessingerH1.surjective_pullback_of_isSmallExtension qJI qK'I hqK'I_small
    ⟨(ξJ, ξK'), hξJ.trans hξK'.symm⟩
  have hz1 : D.map (pullbackFst qJI qK'I hqK'I_small.surjective) z = ξJ :=
    congrArg (fun p ↦ p.1.1) hz
  let π₁ : AJK' ⟶ AJ := mvPowQuotArtinHom (inf_le_left : J ⊓ K' ≤ J)
  let π₂ : AJK' ⟶ AK' := mvPowQuotArtinHom (inf_le_right : J ⊓ K' ≤ K')
  let hcomm : π₁ ≫ qJI = π₂ ≫ qK'I := (mvPowQuotArtinHom_comp inf_le_left hJ_le).trans
    (mvPowQuotArtinHom_comp inf_le_right hK'I).symm
  let ip := ArtinLocalAlg.isPullback qJI qK'I hqK'I_small.surjective
  let Φ := ip.lift π₁ π₂ hcomm
  have _ : IsIso Φ := isIso_mvPowQuot_pullbackLift hJK'_sup
  have hξJK' : D.map (mvPowQuotArtinHom hJK'_le) (D.map (inv Φ) z) = ξ := by
    have hπ₁ : mvPowQuotArtinHom hJK'_le = π₁ ≫ qJI :=
      (mvPowQuotArtinHom_comp inf_le_left hJ_le).symm
    have hlift : π₁ = Φ ≫ pullbackFst qJI qK'I hqK'I_small.surjective :=
      (ip.lift_fst π₁ π₂ hcomm).symm
    rw [hπ₁, hlift, Category.assoc, Functor.map_comp_apply,
      ← Functor.map_comp_apply D (inv Φ) Φ z, IsIso.inv_hom_id, Functor.map_id_apply,
      Functor.map_comp_apply, hz1, hξJ]
  exact hmin _ ⟨J ⊓ K', ⟨hJK'_mul, hJK'_le, D.map (inv Φ) z, hξJK'⟩, rfl⟩ hJK'_lt

/-- Unique existence of the smallest liftable ideal `J ∈ ℱ(I, ξ)`. -/
theorem existsUnique_least_liftableStepIdeal (D : ArtinLocalAlg O k ⥤ Type w)
    [HasSchlessingerH1 D] (d : ℕ) (I : Ideal (MvPowerSeries (Fin d) O))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I)
    (ξ : D.obj (mvPowQuotArtin O k IsResidueAlgebra.surjective d I hI_le hI_pow)) :
    ∃! J : Ideal (MvPowerSeries (Fin d) O),
      IsLeast {K | IsLiftableStepIdeal D d I hI_le hI_pow ξ K} J := by
  obtain ⟨J, hJ⟩ := exists_least_liftableStepIdeal D d I hI_le hI_pow ξ
  exact ⟨J, hJ, fun _ hJ' ↦ hJ'.unique hJ⟩

end MinimalLiftableIdeal

/-! ### 3. Schlessinger's Inductive Ideal Tower `(J_q, ξ_q)` -/

section InductiveHullTower

variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] [Field k] [Algebra O k]
  [IsResidueAlgebra O k]

/-- Stage `q` data `(J_q, ξ_q)` of Schlessinger's inductive hull tower over
`S = MvPowerSeries (Fin (finrank k (TangentSpace D))) O`. -/
structure HullTowerStage (D : ArtinLocalAlg O k ⥤ Type w) [HasSchlessingerH3 D] (q : ℕ) where
  /-- Ideal `J_q ≤ S` at stage `q`. -/
  ideal : Ideal (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O)
  /-- Containment `J_q ≤ firstOrderMvIdeal O d₁`. -/
  le_firstOrder : ideal ≤ firstOrderMvIdeal O (Module.finrank k (TangentSpace D))
  /-- Adic filtration bound `𝔪_S ^ (q + 2) ≤ J_q`. -/
  pow_le : IsLocalRing.maximalIdeal
    (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O) ^ (q + 2) ≤ ideal
  /-- Compatible deformation class `ξ_q ∈ D(S ⧸ J_q)`. -/
  deform : D.obj (mvPowQuotArtin O k IsResidueAlgebra.surjective
    (Module.finrank k (TangentSpace D)) ideal
    (le_firstOrder.trans (firstOrderMvIdeal_le_maximalIdeal O _)) ⟨q + 2, pow_le⟩)

/-- Initial stage `q = 0` with `J_0 = firstOrderMvIdeal O d₁` and universal `ξ_0`. -/
noncomputable def hullTowerStageZero (D : ArtinLocalAlg O k ⥤ Type w) [HasSchlessingerH3 D] :
    HullTowerStage D 0 :=
  let h0 := exists_firstOrder_mvQuot_universal_deform
    (IsResidueAlgebra.surjective (O := O) (k := k)) D
    (rfl : Module.finrank k (TangentSpace D) = Module.finrank k (TangentSpace D))
  { ideal := firstOrderMvIdeal O (Module.finrank k (TangentSpace D))
    le_firstOrder := le_rfl
    pow_le := maximalIdeal_sq_le_firstOrderMvIdeal O (Module.finrank k (TangentSpace D))
    deform := h0.choose }

variable (D : ArtinLocalAlg O k ⥤ Type w) [HasSchlessingerH1 D] [HasSchlessingerH3 D]

/-- Inductive step `q ↦ q + 1` choosing the least liftable ideal `J_{q+1} ∈ ℱ(J_q, ξ_q)`. -/
noncomputable def hullTowerStageStep (q : ℕ) (st : HullTowerStage D q) :
    HullTowerStage D (q + 1) :=
  let hex := exists_least_liftableStepIdeal D (Module.finrank k (TangentSpace D)) st.ideal
    (st.le_firstOrder.trans (firstOrderMvIdeal_le_maximalIdeal O _)) ⟨q + 2, st.pow_le⟩ st.deform
  { ideal := hex.choose
    le_firstOrder := hex.choose_spec.1.2.1.trans st.le_firstOrder
    pow_le := by
      rw [pow_succ']
      exact (Ideal.mul_mono_right st.pow_le).trans hex.choose_spec.1.1
    deform := hex.choose_spec.1.2.2.choose }

/-- Recursive sequence of tower stages `hullTowerStage D q` for all `q : ℕ`. -/
noncomputable def hullTowerStage : ∀ q : ℕ, HullTowerStage D q :=
  Nat.rec (hullTowerStageZero D) (hullTowerStageStep D)

/-- The `q`-th ideal `J_q` in Schlessinger's minimal-ideal hull tower for `D`. -/
noncomputable def hullTowerIdeal (q : ℕ) :
    Ideal (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O) :=
  (hullTowerStage D q).ideal

/-- Base ideal `hullTowerIdeal D 0 = firstOrderMvIdeal O (finrank k (TangentSpace D))`. -/
@[simp, grind =] theorem hullTowerIdeal_zero :
    hullTowerIdeal D 0 = firstOrderMvIdeal O (Module.finrank k (TangentSpace D)) := rfl

/-- Every `hullTowerIdeal D q` is contained in `firstOrderMvIdeal O d₁`. -/
theorem hullTowerIdeal_le_firstOrder (q : ℕ) :
    hullTowerIdeal D q ≤ firstOrderMvIdeal O (Module.finrank k (TangentSpace D)) :=
  (hullTowerStage D q).le_firstOrder

/-- Every `hullTowerIdeal D q` is contained in the maximal ideal of `MvPowerSeries (Fin d₁) O`. -/
theorem hullTowerIdeal_le_maximalIdeal (q : ℕ) :
    hullTowerIdeal D q ≤
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O) :=
  (hullTowerIdeal_le_firstOrder D q).trans (firstOrderMvIdeal_le_maximalIdeal O _)

/-- Adic power bound `𝔪_S ^ (q + 2) ≤ hullTowerIdeal D q` at every stage `q`. -/
theorem maximalIdeal_pow_le_hullTowerIdeal (q : ℕ) :
    IsLocalRing.maximalIdeal
      (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O) ^ (q + 2) ≤
      hullTowerIdeal D q :=
  (hullTowerStage D q).pow_le

/-- The `q`-th Artinian quotient `S ⧸ J_q ∈ ArtinLocalAlg O k` in Schlessinger's tower. -/
noncomputable def hullTowerArtin (q : ℕ) : ArtinLocalAlg O k :=
  mvPowQuotArtin O k IsResidueAlgebra.surjective (Module.finrank k (TangentSpace D))
    (hullTowerIdeal D q) (hullTowerIdeal_le_maximalIdeal D q)
    ⟨q + 2, maximalIdeal_pow_le_hullTowerIdeal D q⟩

/-- The `q`-th compatible deformation class `ξ_q ∈ D(hullTowerArtin D q)`. -/
noncomputable def hullTowerDeform (q : ℕ) : D.obj (hullTowerArtin D q) :=
  (hullTowerStage D q).deform

/-- Minimality characterization: `hullTowerIdeal D (q + 1)` is the least liftable ideal in
`ℱ(hullTowerIdeal D q, hullTowerDeform D q)`. -/
theorem hullTowerIdeal_succ_isLeast (q : ℕ) :
    IsLeast {K | IsLiftableStepIdeal D (Module.finrank k (TangentSpace D))
      (hullTowerIdeal D q) (hullTowerIdeal_le_maximalIdeal D q)
      ⟨q + 2, maximalIdeal_pow_le_hullTowerIdeal D q⟩ (hullTowerDeform D q) K}
      (hullTowerIdeal D (q + 1)) :=
  (exists_least_liftableStepIdeal D (Module.finrank k (TangentSpace D)) (hullTowerStage D q).ideal
    ((hullTowerStage D q).le_firstOrder.trans (firstOrderMvIdeal_le_maximalIdeal O _))
    ⟨q + 2, (hullTowerStage D q).pow_le⟩ (hullTowerStage D q).deform).choose_spec

/-- Step inclusion `hullTowerIdeal D (q + 1) ≤ hullTowerIdeal D q`. -/
theorem hullTowerIdeal_succ_le (q : ℕ) : hullTowerIdeal D (q + 1) ≤ hullTowerIdeal D q :=
  (hullTowerIdeal_succ_isLeast D q).1.2.1

/-- Filtration bound `𝔪_S * hullTowerIdeal D q ≤ hullTowerIdeal D (q + 1)`. -/
theorem maximalIdeal_mul_hullTowerIdeal_le (q : ℕ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O) *
      hullTowerIdeal D q ≤ hullTowerIdeal D (q + 1) :=
  (hullTowerIdeal_succ_isLeast D q).1.1

/-- Antitonicity of `q ↦ hullTowerIdeal D q`. -/
theorem hullTowerIdeal_antitone : Antitone (hullTowerIdeal D) :=
  antitone_nat_of_succ_le (hullTowerIdeal_succ_le D)

/-- Universal first-order tangent property of `hullTowerDeform D 0` over `S ⧸ J_0`. -/
theorem hullTowerDeform_zero_universal (v : TangentSpace D) :
    ∃! δ : hullTowerArtin D 0 ⟶ dualNumbers O k, D.map δ (hullTowerDeform D 0) = v.val :=
  (exists_firstOrder_mvQuot_universal_deform
    (IsResidueAlgebra.surjective (O := O) (k := k)) D
    (rfl : Module.finrank k (TangentSpace D) = Module.finrank k (TangentSpace D))).choose_spec v

/-- Step compatibility `D(S ⧸ J_{q+1} → S ⧸ J_q)(ξ_{q+1}) = ξ_q`. -/
@[scoped simp, grind =] theorem hullTowerDeform_succ (q : ℕ) :
    D.map (mvPowQuotArtinHom (hullTowerIdeal_succ_le D q)) (hullTowerDeform D (q + 1)) =
      hullTowerDeform D q :=
  (exists_least_liftableStepIdeal D (Module.finrank k (TangentSpace D)) (hullTowerStage D q).ideal
    ((hullTowerStage D q).le_firstOrder.trans (firstOrderMvIdeal_le_maximalIdeal O _))
    ⟨q + 2, (hullTowerStage D q).pow_le⟩ (hullTowerStage D q).deform).choose_spec.1.2.2.choose_spec

/-- Multi-step transition compatibility `D(S ⧸ J_{q₂} → S ⧸ J_{q₁})(ξ_{q₂}) = ξ_{q₁}` for
`q₁ ≤ q₂`. -/
theorem hullTowerDeform_map_of_le {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    D.map (mvPowQuotArtinHom (hullTowerIdeal_antitone D hq)) (hullTowerDeform D q₂) =
      hullTowerDeform D q₁ := by
  induction q₂, hq using Nat.le_induction with
  | base =>
    exact (congrArg (fun f : hullTowerArtin D q₁ ⟶ hullTowerArtin D q₁ ↦
      D.map f (hullTowerDeform D q₁)) mvPowQuotArtinHom_refl).trans
      (Functor.map_id_apply D _ (hullTowerDeform D q₁))
  | succ q₂ hq ih =>
    let m_succ : hullTowerArtin D (q₂ + 1) ⟶ hullTowerArtin D q₂ :=
      mvPowQuotArtinHom (hullTowerIdeal_succ_le D q₂)
    let m_le : hullTowerArtin D q₂ ⟶ hullTowerArtin D q₁ :=
      mvPowQuotArtinHom (hullTowerIdeal_antitone D hq)
    let m_all : hullTowerArtin D (q₂ + 1) ⟶ hullTowerArtin D q₁ :=
      mvPowQuotArtinHom (hullTowerIdeal_antitone D (Nat.le_succ_of_le hq))
    have hcomp : m_all = m_succ ≫ m_le :=
      (mvPowQuotArtinHom_comp (hullTowerIdeal_succ_le D q₂) (hullTowerIdeal_antitone D hq)).symm
    exact (congrArg (fun f ↦ D.map f (hullTowerDeform D (q₂ + 1))) hcomp).trans
      ((Functor.map_comp_apply D m_succ m_le (hullTowerDeform D (q₂ + 1))).trans
        ((congrArg (D.map m_le) (hullTowerDeform_succ D q₂)).trans ih))

end InductiveHullTower

/-! ### 4. Limit Ideal, Chevalley Stabilization, and Existence of Miniversal Hulls -/

section MiniversalHullExistence

section LimitIdeal
variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] [Field k] [Algebra O k]
  [IsResidueAlgebra O k] (D : ArtinLocalAlg O k ⥤ Type u) [HasSchlessingerH1 D]
  [HasSchlessingerH3 D]
/-- Intersection ideal `J = ⨅ q : ℕ, hullTowerIdeal D q` defining Schlessinger's hull algebra. -/
noncomputable def schlessingerHullIdeal :
    Ideal (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O) :=
  ⨅ q : ℕ, hullTowerIdeal D q

/-- Definitional formula `schlessingerHullIdeal D = ⨅ q, hullTowerIdeal D q`. -/
theorem schlessingerHullIdeal_def : schlessingerHullIdeal D = ⨅ q : ℕ, hullTowerIdeal D q := rfl

/-- Containment `schlessingerHullIdeal D ≤ hullTowerIdeal D q` for every stage `q`. -/
theorem schlessingerHullIdeal_le_hullTowerIdeal (q : ℕ) :
    schlessingerHullIdeal D ≤ hullTowerIdeal D q := iInf_le (hullTowerIdeal D) q

/-- Containment `schlessingerHullIdeal D ≤ firstOrderMvIdeal O (finrank k (TangentSpace D))`. -/
theorem schlessingerHullIdeal_le_firstOrder :
    schlessingerHullIdeal D ≤ firstOrderMvIdeal O (Module.finrank k (TangentSpace D)) :=
  (schlessingerHullIdeal_le_hullTowerIdeal D 0).trans (hullTowerIdeal_zero D).le

/-- Containment `schlessingerHullIdeal D ≤ maximalIdeal S`. -/
theorem schlessingerHullIdeal_le_maximalIdeal :
    schlessingerHullIdeal D ≤
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O) :=
  (schlessingerHullIdeal_le_firstOrder D).trans (firstOrderMvIdeal_le_maximalIdeal O _)
end LimitIdeal

section CompleteHullMorphism
variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k]
  (D : ArtinLocalAlg O k ⥤ Type u) [HasSchlessingerH1 D] [HasSchlessingerH3 D]

/-- **Chevalley stabilization for Schlessinger's tower**: for every `m : ℕ`, there exists `q : ℕ`
such that `hullTowerIdeal D q ≤ schlessingerHullIdeal D ⊔ 𝔪_S ^ m`. -/
theorem exists_hullTowerIdeal_le_sup_pow (m : ℕ) :
    ∃ q : ℕ, hullTowerIdeal D q ≤ schlessingerHullIdeal D ⊔
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O) ^ m := by
  let S := MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O
  let _ : IsNoetherianRing S := isNoetherianRing_mvPowerSeries _
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal S) S :=
    isAdicComplete_mvPowerSeries_maximalIdeal _
  exact TauCeti.Deformation.chevalley_lemma (hullTowerIdeal D) (hullTowerIdeal_antitone D) m

/-- Schlessinger's complete Noetherian local hull algebra `R = S ⧸ schlessingerHullIdeal D`. -/
noncomputable def schlessingerHullCNLAlg : CNLAlg O k :=
  mvPowerSeriesQuotCNLAlg O k (Module.finrank k (TangentSpace D))
    (schlessingerHullIdeal D) (schlessingerHullIdeal_le_maximalIdeal D)

/-- `finrank k (ReducedCotangent O (schlessingerHullCNLAlg D)) = finrank k (TangentSpace D)`. -/
@[scoped simp] theorem finrank_reducedCotangent_schlessingerHullCNLAlg :
    Module.finrank k (ReducedCotangent O (schlessingerHullCNLAlg D)) =
      Module.finrank k (TangentSpace D) :=
  finrank_reducedCotangent_mvPowerSeriesQuotCNLAlg O k (Module.finrank k (TangentSpace D))
    (schlessingerHullIdeal D) (schlessingerHullIdeal_le_firstOrder D)

/-- `finrank k (TangentSpace (proRepFunctor (schlessingerHullCNLAlg D))) = finrank k t_D`. -/
@[scoped simp] theorem finrank_tangentSpace_schlessingerHullCNLAlg :
    Module.finrank k (TangentSpace (proRepFunctor (schlessingerHullCNLAlg D))) =
      Module.finrank k (TangentSpace D) :=
  finrank_tangentSpace_mvPowerSeriesQuotCNLAlg O k (Module.finrank k (TangentSpace D))
    (schlessingerHullIdeal D) (schlessingerHullIdeal_le_firstOrder D)

/-- Pullback of `φ ∈ h_R(A)` to `S = MvPowerSeries (Fin d₁) O`. -/
noncomputable def schlessingerHullPullHom {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj A) :
    MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O →ₐ[O] A.obj.left :=
  φ.1.comp (Ideal.Quotient.mkₐ O (schlessingerHullIdeal D))

/-- Augmentation compatibility `A.augmentation.comp (schlessingerHullPullHom D φ) = mvPowAug`. -/
theorem schlessingerHullPullHom_aug {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj A) :
    A.augmentation.comp (schlessingerHullPullHom D φ) =
      mvPowAug O k (Module.finrank k (TangentSpace D)) := by
  ext s
  exact proRepFunctor_augmentation_apply φ (Ideal.Quotient.mk (schlessingerHullIdeal D) s)

/-- Every `φ ∈ h_R(A)` vanishes on `hullTowerIdeal D q` for some stage `q : ℕ`. -/
theorem exists_hullTowerIdeal_le_ker_pullHom {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj A) :
    ∃ q : ℕ, hullTowerIdeal D q ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom := by
  obtain ⟨m, hm⟩ := exists_maximalIdeal_pow_eq_bot A
  obtain ⟨q, hq⟩ := exists_hullTowerIdeal_le_sup_pow D m
  let φS : (proRepFunctor (mvPowerSeriesCNLAlg O k (Module.finrank k (TangentSpace D)))).obj A :=
    ⟨schlessingerHullPullHom D φ, schlessingerHullPullHom_aug D φ⟩
  have hJ : schlessingerHullIdeal D ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom := by
    intro s hs
    let φAlg : (schlessingerHullCNLAlg D).carrier →ₐ[O] A.obj.left := φ.1
    let qs : (schlessingerHullCNLAlg D).carrier := Ideal.Quotient.mk (schlessingerHullIdeal D) s
    have h0 : qs = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hs
    change φAlg qs = 0
    rw [h0, map_zero]
  exact ⟨q, hq.trans (sup_le hJ (proRepFunctor_vanishes_on_pow φS hm))⟩

/-- Descended morphism `hullTowerArtin D q ⟶ A` induced by `φ ∈ h_R(A)`. -/
noncomputable def schlessingerHullStageHom {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj A) (q : ℕ)
    (hq : hullTowerIdeal D q ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom) :
    hullTowerArtin D q ⟶ A :=
  ArtinLocalAlg.homMk'
    (Ideal.Quotient.liftₐ (hullTowerIdeal D q) (schlessingerHullPullHom D φ) fun _ hx ↦ hq hx) <| by
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := hullTowerIdeal D q) x
    exact (AlgHom.congr_fun (schlessingerHullPullHom_aug D φ) s).trans
      (mvPowQuotArtin_augmentation_mk IsResidueAlgebra.surjective
        (Module.finrank k (TangentSpace D)) (hullTowerIdeal D q)
        (hullTowerIdeal_le_maximalIdeal D q) ⟨q + 2, maximalIdeal_pow_le_hullTowerIdeal D q⟩ s).symm

/-- Evaluation of `schlessingerHullStageHom D φ q hq` on quotient classes. -/
@[scoped simp, grind =] theorem schlessingerHullStageHom_apply_mk {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj A) (q : ℕ)
    (hq : hullTowerIdeal D q ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom)
    (s : MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O) :
    (schlessingerHullStageHom D φ q hq).hom.left.hom
      (Ideal.Quotient.mk (hullTowerIdeal D q) s :
        MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O ⧸ hullTowerIdeal D q) =
      φ.1 (Ideal.Quotient.mk (schlessingerHullIdeal D) s) :=
  DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom (A := hullTowerArtin D q) (B := A) _ _)
    (Ideal.Quotient.mk (hullTowerIdeal D q) s)

private theorem schlessingerHullStageHom_map_deform_eq {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj A) {q₁ q₂ : ℕ}
    (hq₁ : hullTowerIdeal D q₁ ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom)
    (hq₂ : hullTowerIdeal D q₂ ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom) :
    D.map (schlessingerHullStageHom D φ q₁ hq₁) (hullTowerDeform D q₁) =
      D.map (schlessingerHullStageHom D φ q₂ hq₂) (hullTowerDeform D q₂) := by
  let q₃ := max q₁ q₂
  have hle₁ : q₁ ≤ q₃ := le_max_left q₁ q₂
  have hle₂ : q₂ ≤ q₃ := le_max_right q₁ q₂
  have hq₃ : hullTowerIdeal D q₃ ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom :=
    (hullTowerIdeal_antitone D hle₁).trans hq₁
  have hcomp : ∀ {q₀ : ℕ} (hle : q₀ ≤ q₃)
      (hq₀ : hullTowerIdeal D q₀ ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom),
      (mvPowQuotArtinHom (hullTowerIdeal_antitone D hle) :
          hullTowerArtin D q₃ ⟶ hullTowerArtin D q₀) ≫ schlessingerHullStageHom D φ q₀ hq₀ =
        schlessingerHullStageHom D φ q₃ hq₃ := fun {q₀} hle hq₀ ↦ by
    let m₀ : hullTowerArtin D q₃ ⟶ hullTowerArtin D q₀ :=
      mvPowQuotArtinHom (hullTowerIdeal_antitone D hle)
    apply ArtinLocalAlg.hom_ext
    ext x
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := hullTowerIdeal D q₃) x
    have hm₀_s : m₀.hom.left.hom x =
        (Ideal.Quotient.mk (hullTowerIdeal D q₀) s : (hullTowerArtin D q₀).obj.left) :=
      hs ▸ mvPowQuotArtinHom_apply_mk (hullTowerIdeal_antitone D hle) s
    change (schlessingerHullStageHom D φ q₀ hq₀).hom.left.hom (m₀.hom.left.hom x) =
      (schlessingerHullStageHom D φ q₃ hq₃).hom.left.hom x
    rw [hm₀_s, ← hs]
    exact (schlessingerHullStageHom_apply_mk D φ q₀ hq₀ s).trans
      (schlessingerHullStageHom_apply_mk D φ q₃ hq₃ s).symm
  let m₁ : hullTowerArtin D q₃ ⟶ hullTowerArtin D q₁ :=
    mvPowQuotArtinHom (hullTowerIdeal_antitone D hle₁)
  let m₂ : hullTowerArtin D q₃ ⟶ hullTowerArtin D q₂ :=
    mvPowQuotArtinHom (hullTowerIdeal_antitone D hle₂)
  calc
    D.map (schlessingerHullStageHom D φ q₁ hq₁) (hullTowerDeform D q₁)
      = D.map (schlessingerHullStageHom D φ q₃ hq₃) (hullTowerDeform D q₃) :=
        (congrArg (D.map (schlessingerHullStageHom D φ q₁ hq₁))
          (hullTowerDeform_map_of_le D hle₁)).symm.trans
          ((Functor.map_comp_apply D m₁ (schlessingerHullStageHom D φ q₁ hq₁) _).symm.trans
            (congrArg (fun f ↦ D.map f (hullTowerDeform D q₃)) (hcomp hle₁ hq₁)))
    _ = D.map (schlessingerHullStageHom D φ q₂ hq₂) (hullTowerDeform D q₂) :=
        (congrArg (fun f ↦ D.map f (hullTowerDeform D q₃)) (hcomp hle₂ hq₂)).symm.trans
          ((Functor.map_comp_apply D m₂ (schlessingerHullStageHom D φ q₂ hq₂) _).trans
            (congrArg (D.map (schlessingerHullStageHom D φ q₂ hq₂))
              (hullTowerDeform_map_of_le D hle₂)))

/-- Schlessinger's natural transformation `η : proRepFunctor (schlessingerHullCNLAlg D) ⟶ D`
sending `φ ∈ h_R(A)` to `D(φ_q)(ξ_q)` for any stage `q` through which `φ` factors. -/
noncomputable def schlessingerHullNatTrans : proRepFunctor (schlessingerHullCNLAlg D) ⟶ D where
  app A := TypeCat.ofHom fun φ ↦
    let hex := exists_hullTowerIdeal_le_ker_pullHom D φ
    D.map (schlessingerHullStageHom D φ hex.choose hex.choose_spec) (hullTowerDeform D hex.choose)
  naturality {A B} f := ConcreteCategory.hom_ext _ _ fun φ ↦ by
    let hex := exists_hullTowerIdeal_le_ker_pullHom D φ
    let q := hex.choose
    have hq : hullTowerIdeal D q ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom :=
      hex.choose_spec
    let φB := (proRepFunctor (schlessingerHullCNLAlg D)).map f φ
    have hqB : hullTowerIdeal D q ≤ RingHom.ker (schlessingerHullPullHom D φB).toRingHom := by
      refine hq.trans fun s hs ↦ ?_
      have hs0 : schlessingerHullPullHom D φ s = 0 := hs
      change f.hom.left.hom (schlessingerHullPullHom D φ s) = 0
      rw [hs0, map_zero]
    have hstage_eq : schlessingerHullStageHom D φB q hqB =
        schlessingerHullStageHom D φ q hq ≫ f := by
      apply ArtinLocalAlg.hom_ext
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := hullTowerIdeal D q) x
      change (schlessingerHullStageHom D φB q hqB).hom.left.hom
          (Ideal.Quotient.mk (hullTowerIdeal D q) s) =
        f.hom.left.hom ((schlessingerHullStageHom D φ q hq).hom.left.hom
          (Ideal.Quotient.mk (hullTowerIdeal D q) s))
      rw [schlessingerHullStageHom_apply_mk, schlessingerHullStageHom_apply_mk]
      rfl
    let hexB := exists_hullTowerIdeal_le_ker_pullHom D φB
    change D.map (schlessingerHullStageHom D φB hexB.choose hexB.choose_spec)
        (hullTowerDeform D hexB.choose) =
      D.map f (D.map (schlessingerHullStageHom D φ q hq) (hullTowerDeform D q))
    rw [schlessingerHullStageHom_map_deform_eq D φB hexB.choose_spec hqB, hstage_eq,
      Functor.map_comp_apply]

/-- Stage-independent evaluation formula for `schlessingerHullNatTrans D`. -/
theorem schlessingerHullNatTrans_app_eq_of_le_ker {A : ArtinLocalAlg O k}
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj A) (q : ℕ)
    (hq : hullTowerIdeal D q ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom) :
    (schlessingerHullNatTrans D).app A φ =
      D.map (schlessingerHullStageHom D φ q hq) (hullTowerDeform D q) :=
  schlessingerHullStageHom_map_deform_eq D φ
    (exists_hullTowerIdeal_le_ker_pullHom D φ).choose_spec hq

private theorem hullTowerIdeal_zero_le_ker_dualNumbers
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj (dualNumbers O k)) :
    hullTowerIdeal D 0 ≤ RingHom.ker (schlessingerHullPullHom D φ).toRingHom :=
  cotangentSubideal_le_ker_dualNumbers O
    (mvPowerSeriesCNLAlg O k (Module.finrank k (TangentSpace D)))
    ⟨schlessingerHullPullHom D φ, schlessingerHullPullHom_aug D φ⟩

/-- The `k`-linear differential `schlessingerDifferential (schlessingerHullNatTrans D)` is
bijective. -/
theorem bijective_schlessingerDifferential_schlessingerHullNatTrans :
    Function.Bijective (schlessingerDifferential (schlessingerHullNatTrans D)) := by
  refine ⟨fun v₁ v₂ hv ↦ ?_, fun w ↦ ?_⟩
  · have hval : (schlessingerHullNatTrans D).app (dualNumbers O k) v₁.val =
        (schlessingerHullNatTrans D).app (dualNumbers O k) v₂.val := congrArg TangentSpace.val hv
    have hq₁ := hullTowerIdeal_zero_le_ker_dualNumbers D v₁.val
    have hq₂ := hullTowerIdeal_zero_le_ker_dualNumbers D v₂.val
    rw [schlessingerHullNatTrans_app_eq_of_le_ker D v₁.val 0 hq₁,
      schlessingerHullNatTrans_app_eq_of_le_ker D v₂.val 0 hq₂] at hval
    let w₀ : TangentSpace D :=
      ⟨D.map (schlessingerHullStageHom D v₁.val 0 hq₁) (hullTowerDeform D 0)⟩
    have hu := (hullTowerDeform_zero_universal D w₀).unique (rfl : _ = w₀.val) hval.symm
    refine TangentSpace.ext (Subtype.ext (AlgHom.ext fun x ↦ ?_))
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := schlessingerHullIdeal D) x
    have hs := congrArg (fun δ : hullTowerArtin D 0 ⟶ dualNumbers O k ↦
      δ.hom.left.hom (Ideal.Quotient.mk (hullTowerIdeal D 0) s)) hu
    rwa [schlessingerHullStageHom_apply_mk, schlessingerHullStageHom_apply_mk] at hs
  · obtain ⟨δ, hδ, _⟩ := hullTowerDeform_zero_universal D w
    let δAlg : (hullTowerArtin D 0).obj.left →ₐ[O] (dualNumbers O k).obj.left := δ.hom.left.hom
    let ψ₀ : MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O →ₐ[O]
        (dualNumbers O k).obj.left := δAlg.comp (Ideal.Quotient.mkₐ O (hullTowerIdeal D 0))
    have hJ_ker : schlessingerHullIdeal D ≤ RingHom.ker ψ₀.toRingHom := fun s hs ↦ by
      let x₀ : (hullTowerArtin D 0).obj.left := Ideal.Quotient.mk (hullTowerIdeal D 0) s
      have h0 : x₀ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (schlessingerHullIdeal_le_hullTowerIdeal D 0 hs)
      change δAlg x₀ = 0
      rw [h0, map_zero]
    let ψ : (schlessingerHullCNLAlg D).carrier →ₐ[O] (dualNumbers O k).obj.left :=
      Ideal.Quotient.liftₐ (schlessingerHullIdeal D) ψ₀ fun _ hx ↦ hJ_ker hx
    have hψ_aug : (dualNumbers O k).augmentation.comp ψ = (schlessingerHullCNLAlg D).aug := by
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := schlessingerHullIdeal D) x
      let x₀ : (hullTowerArtin D 0).obj.left := Ideal.Quotient.mk (hullTowerIdeal D 0) s
      exact (ArtinLocalAlg.augmentation_hom_apply δ x₀).trans
        (mvPowQuotArtin_augmentation_mk IsResidueAlgebra.surjective _ (hullTowerIdeal D 0) _ _ s)
    let v : TangentSpace (proRepFunctor (schlessingerHullCNLAlg D)) := ⟨⟨ψ, hψ_aug⟩⟩
    have hq₀ := hullTowerIdeal_zero_le_ker_dualNumbers D v.val
    have hstage : schlessingerHullStageHom D v.val 0 hq₀ = δ := by
      apply ArtinLocalAlg.hom_ext
      ext x
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := hullTowerIdeal D 0) x
      exact hs ▸ schlessingerHullStageHom_apply_mk D v.val 0 hq₀ s
    refine ⟨v, TangentSpace.ext ?_⟩
    exact (schlessingerHullNatTrans_app_eq_of_le_ker D v.val 0 hq₀).trans
      ((congrArg (fun f ↦ D.map f (hullTowerDeform D 0)) hstage).trans hδ)

/-- The `k`-linear differential `TangentSpace.mapLinear (schlessingerHullNatTrans D)` is
bijective. -/
theorem bijective_mapLinear_schlessingerHullNatTrans :
    Function.Bijective (TangentSpace.mapLinear (schlessingerHullNatTrans D)) :=
  bijective_schlessingerDifferential_schlessingerHullNatTrans D

private theorem exists_prelim_lift_along_smallExtension {A' A : ArtinLocalAlg O k}
    (p : A' ⟶ A) (hp : IsSmallExtension p)
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj A)
    (x' : D.obj A') (hcompat : (schlessingerHullNatTrans D).app A φ = D.map p x') :
    ∃ ψ' : (proRepFunctor (schlessingerHullCNLAlg D)).obj A',
      (proRepFunctor (schlessingerHullCNLAlg D)).map p ψ' = φ := by
  classical
  let d₁ := Module.finrank k (TangentSpace D)
  let S := MvPowerSeries (Fin d₁) O
  obtain ⟨q, hq⟩ := exists_hullTowerIdeal_le_ker_pullHom D φ
  let Jq : Ideal S := hullTowerIdeal D q
  let φq : hullTowerArtin D q ⟶ A := schlessingerHullStageHom D φ q hq
  have hηφ : (schlessingerHullNatTrans D).app A φ = D.map φq (hullTowerDeform D q) :=
    schlessingerHullNatTrans_app_eq_of_le_ker D φ q hq
  obtain ⟨Ψ, hΨ_aug, hpΨ⟩ := lift_mvPowerSeries_along_surjective p hp.surjective
    (schlessingerHullPullHom D φ) (schlessingerHullPullHom_aug D φ)
  suffices hJ_ker : schlessingerHullIdeal D ≤ RingHom.ker Ψ.toRingHom by
    let ψ : (schlessingerHullCNLAlg D).carrier →ₐ[O] A'.obj.left :=
      Ideal.Quotient.liftₐ (schlessingerHullIdeal D) Ψ fun _ hx ↦ hJ_ker hx
    have hψ_aug : A'.augmentation.comp ψ = (schlessingerHullCNLAlg D).aug := by
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := schlessingerHullIdeal D) x
      exact AlgHom.congr_fun hΨ_aug s
    refine ⟨⟨ψ, hψ_aug⟩, Subtype.ext (AlgHom.ext fun x ↦ ?_)⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := schlessingerHullIdeal D) x
    exact AlgHom.congr_fun hpΨ s
  by_cases hzero : ∀ y ∈ Jq, Ψ y = 0
  · exact (schlessingerHullIdeal_le_hullTowerIdeal D q).trans fun y hy ↦
      RingHom.mem_ker.mpr (hzero y hy)
  · obtain ⟨y₀, hy₀⟩ := Classical.not_forall.mp hzero
    obtain ⟨hy₀_Jq, hy₀_ne⟩ := Classical.not_imp.mp hy₀
    have hΨ_aug_s : ∀ s : S, A'.augmentation (Ψ s) = mvPowAug O k d₁ s := AlgHom.congr_fun hΨ_aug
    have hΨ_Jq_ker : ∀ y ∈ Jq, Ψ y ∈ RingHom.ker p.hom.left.hom := fun y hy ↦ by
      have hp_y : p.hom.left.hom (Ψ y) = schlessingerHullPullHom D φ y := AlgHom.congr_fun hpΨ y
      exact RingHom.mem_ker.mpr (hp_y.trans (hq hy))
    have hspan_u₀ : Ideal.span {Ψ y₀} = RingHom.ker p.hom.left.hom :=
      (hp.isAtom_ker.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr
        (hΨ_Jq_ker y₀ hy₀_Jq))).resolve_left (Ideal.span_singleton_eq_bot.not.mpr hy₀_ne)
    have hker_in_ΨJq : ∀ z ∈ RingHom.ker p.hom.left.hom, ∃ y ∈ Jq, Ψ y = z := fun z hz ↦ by
      rw [← hspan_u₀, Ideal.mem_span_singleton'] at hz
      obtain ⟨a', ha'⟩ := hz
      obtain ⟨s, hs⟩ := mvPowAug_surjective (IsResidueAlgebra.surjective (O := O) (k := k)) d₁
        (A'.augmentation a')
      have hdiff_max : Ψ s - a' ∈ IsLocalRing.maximalIdeal A'.obj.left := by
        rw [← ArtinLocalAlg.augmentation_eq_zero_iff, map_sub, hΨ_aug_s s, hs, sub_self]
      have hkill : (Ψ s - a') * Ψ y₀ = 0 := by
        rw [← Ideal.mem_bot, ← hp.maximalIdeal_mul_ker]
        exact Ideal.mul_mem_mul hdiff_max (hΨ_Jq_ker y₀ hy₀_Jq)
      refine ⟨s * y₀, Ideal.mul_mem_left _ s hy₀_Jq, ?_⟩
      rw [map_mul]
      exact (sub_eq_zero.mp (sub_mul (Ψ s) a' (Ψ y₀) ▸ hkill)).trans ha'
    let K : Ideal S := RingHom.ker Ψ.toRingHom ⊓ Jq
    have hK_mul : IsLocalRing.maximalIdeal S * Jq ≤ K := by
      refine le_inf (Ideal.mul_le.mpr fun m hm y hy ↦ ?_) Ideal.mul_le_right
      change Ψ (m * y) = 0
      rw [map_mul]
      have hm_max : Ψ m ∈ IsLocalRing.maximalIdeal A'.obj.left := by
        rw [← ArtinLocalAlg.augmentation_eq_zero_iff, hΨ_aug_s m]
        exact RingHom.mem_ker.mp ((ker_mvPowAug_eq_maximalIdeal_of_surjective
          (IsResidueAlgebra.surjective (O := O) (k := k)) d₁) ▸ hm)
      rw [← Ideal.mem_bot, ← hp.maximalIdeal_mul_ker]
      exact Ideal.mul_mem_mul hm_max (hΨ_Jq_ker y hy)
    have hK_le : K ≤ Jq := inf_le_right
    let hJq_max := hullTowerIdeal_le_maximalIdeal D q
    let hJq_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal S ^ N ≤ Jq :=
      ⟨q + 2, maximalIdeal_pow_le_hullTowerIdeal D q⟩
    let AK := mvPowQuotArtin O k IsResidueAlgebra.surjective d₁ K
      (hK_le.trans hJq_max) (hullTowerStepPowLe hJq_pow hK_mul)
    let πK : AK ⟶ hullTowerArtin D q := mvPowQuotArtinHom hK_le
    let ψK : AK ⟶ A' :=
      ArtinLocalAlg.homMk' (Ideal.Quotient.liftₐ K Ψ fun _ hx ↦ hx.1) <| by
        ext x
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
        exact (hΨ_aug_s s).trans
          (mvPowQuotArtin_augmentation_mk IsResidueAlgebra.surjective d₁ K _ _ s).symm
    let mkK : S → AK.obj.left := Ideal.Quotient.mk K
    have hπK_mk : ∀ s : S, πK.hom.left.hom (mkK s) =
        (Ideal.Quotient.mk Jq s : (hullTowerArtin D q).obj.left) :=
      mvPowQuotArtinHom_apply_mk hK_le
    have hψK_mk : ∀ s : S, ψK.hom.left.hom (mkK s) = Ψ s := fun s ↦
      DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom (A := AK) (B := A') _ _) (mkK s)
    have hcomm : πK ≫ φq = ψK ≫ p := by
      apply ArtinLocalAlg.hom_ext
      ext x
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := K) x
      rw [← hs]
      change φq.hom.left.hom (πK.hom.left.hom (mkK s)) = p.hom.left.hom (ψK.hom.left.hom (mkK s))
      rw [hπK_mk, hψK_mk, schlessingerHullStageHom_apply_mk]
      exact (AlgHom.congr_fun hpΨ s).symm
    let ip := ArtinLocalAlg.isPullback φq p hp.surjective
    let Θ := ip.lift πK ψK hcomm
    have hΘ_fst : ∀ x : AK.obj.left, (Θ.hom.left.hom x).1.1 = πK.hom.left.hom x := fun x ↦ by
      have hf := congrArg (fun θ ↦ θ.hom.left.hom x) (ip.lift_fst πK ψK hcomm)
      rwa [comp_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at hf
    have hΘ_snd : ∀ x : AK.obj.left, (Θ.hom.left.hom x).1.2 = ψK.hom.left.hom x := fun x ↦ by
      have hs := congrArg (fun θ ↦ θ.hom.left.hom x) (ip.lift_snd πK ψK hcomm)
      rwa [comp_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at hs
    have _ : IsIso Θ := by
      refine ArtinLocalAlg.isIso_iff_bijective.mpr ⟨fun x₁ x₂ hx ↦ ?_, fun w ↦ ?_⟩
      · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := K) x₁
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := K) x₂
        have h₁ := (hΘ_fst x₁).symm.trans ((congrArg (fun z ↦ z.1.1) hx).trans (hΘ_fst x₂))
        have h₂ := (hΘ_snd x₁).symm.trans ((congrArg (fun z ↦ z.1.2) hx).trans (hΘ_snd x₂))
        change πK.hom.left.hom x₁ = πK.hom.left.hom x₂ at h₁
        change ψK.hom.left.hom x₁ = ψK.hom.left.hom x₂ at h₂
        rw [← ha, ← hb] at h₁ h₂ ⊢
        change πK.hom.left.hom (mkK a) = πK.hom.left.hom (mkK b) at h₁
        change ψK.hom.left.hom (mkK a) = ψK.hom.left.hom (mkK b) at h₂
        rw [hπK_mk, hπK_mk] at h₁
        rw [hψK_mk, hψK_mk] at h₂
        have hker_ab : a - b ∈ RingHom.ker Ψ.toRingHom := by
          change Ψ (a - b) = 0
          rw [map_sub, h₂, sub_self]
        exact Ideal.Quotient.eq.mpr ⟨hker_ab, Ideal.Quotient.eq.mp h₁⟩
      · obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (I := Jq) w.1.1
        have hw_eq : φq.hom.left.hom w.1.1 = p.hom.left.hom w.1.2 := w.2
        have hdiff_ker : w.1.2 - Ψ s₁ ∈ RingHom.ker p.hom.left.hom := by
          rw [RingHom.mem_ker, map_sub, ← hw_eq, ← hs₁, schlessingerHullStageHom_apply_mk]
          have hp_s₁ : p.hom.left.hom (Ψ s₁) =
              φ.1 (Ideal.Quotient.mk (schlessingerHullIdeal D) s₁) := AlgHom.congr_fun hpΨ s₁
          rw [hp_s₁, sub_self]
        obtain ⟨y, hy_Jq, hy_eq⟩ := hker_in_ΨJq (w.1.2 - Ψ s₁) hdiff_ker
        refine ⟨mkK (s₁ + y), Subtype.ext (Prod.ext ?_ ?_)⟩
        · rw [hΘ_fst (mkK (s₁ + y)), hπK_mk, ← hs₁]
          exact Ideal.Quotient.eq.mpr ((show y = s₁ + y - s₁ by ring) ▸ hy_Jq)
        · rw [hΘ_snd (mkK (s₁ + y)), hψK_mk, map_add, hy_eq, add_sub_cancel]
    obtain ⟨z, hz⟩ := HasSchlessingerH1.surjective_pullback_of_isSmallExtension φq p hp
      ⟨(hullTowerDeform D q, x'), hηφ.symm.trans hcompat⟩
    have hz1 : D.map (pullbackFst φq p hp.surjective) z = hullTowerDeform D q :=
      congrArg (fun r ↦ r.1.1) hz
    have hξK : D.map πK (D.map (inv Θ) z) = hullTowerDeform D q := by
      have hlift : πK = Θ ≫ pullbackFst φq p hp.surjective := (ip.lift_fst πK ψK hcomm).symm
      rw [hlift, Functor.map_comp_apply, ← Functor.map_comp_apply D (inv Θ) Θ z,
        IsIso.inv_hom_id, Functor.map_id_apply, hz1]
    have hK_lift : IsLiftableStepIdeal D d₁ Jq hJq_max hJq_pow (hullTowerDeform D q) K :=
      ⟨hK_mul, hK_le, D.map (inv Θ) z, hξK⟩
    have hle_K : hullTowerIdeal D (q + 1) ≤ K := (hullTowerIdeal_succ_isLeast D q).2 hK_lift
    exact (schlessingerHullIdeal_le_hullTowerIdeal D (q + 1)).trans (hle_K.trans inf_le_left)

private theorem exists_full_lift_along_smallExtension {A' A : ArtinLocalAlg O k}
    (p : A' ⟶ A) (hp : IsSmallExtension p)
    (φ : (proRepFunctor (schlessingerHullCNLAlg D)).obj A)
    (x' : D.obj A') (hcompat : (schlessingerHullNatTrans D).app A φ = D.map p x') :
    ∃ φ' : (proRepFunctor (schlessingerHullCNLAlg D)).obj A',
      (proRepFunctor (schlessingerHullCNLAlg D)).map p φ' = φ ∧
        (schlessingerHullNatTrans D).app A' φ' = x' := by
  obtain ⟨ψ', hψ'⟩ := exists_prelim_lift_along_smallExtension D p hp φ x' hcompat
  let _ : IsAnnihilatedHom p := hp.isAnnihilatedHom
  obtain ⟨_, t, ht0, hker, _⟩ := (isSmallExtension_iff p).mp hp
  let tKer : AnnihilatedKer p := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
  have hmapD : D.map p ((schlessingerHullNatTrans D).app A' ψ') = D.map p x' := by
    rw [← NatTrans.naturality_apply, hψ', hcompat]
  obtain ⟨w, hw⟩ := exists_smallExtAct_eq_of_map_eq hp ht0 hker hmapD
  obtain ⟨v, hv⟩ := (bijective_mapLinear_schlessingerHullNatTrans D).2 w
  refine ⟨smallExtAct p tKer v ψ', ?_, ?_⟩
  · rw [smallExtAct_map, hψ']
  · rw [app_smallExtAct, hv, hw]

/-- `schlessingerHullNatTrans D` is formally smooth (`IsFormallySmoothNatTrans`). -/
scoped instance instIsFormallySmoothNatTransSchlessingerHullNatTrans :
    IsFormallySmoothNatTrans (schlessingerHullNatTrans D) :=
  (isFormallySmoothNatTrans_iff_forall_isSmallExtension (schlessingerHullNatTrans D)).mpr
    fun p hp ⟨⟨φ, x'⟩, hcompat⟩ ↦ by
      obtain ⟨φ', h₁, h₂⟩ := exists_full_lift_along_smallExtension D p hp φ x' hcompat
      exact ⟨φ', Subtype.ext (Prod.ext h₁ h₂)⟩

/-- `schlessingerHullNatTrans D` is formally smooth on small extensions. -/
scoped instance instIsSmallExtSmoothNatTransSchlessingerHullNatTrans :
    IsSmallExtSmoothNatTrans (schlessingerHullNatTrans D) where
  surjective_relPullbackMap_of_isSmallExtension p hp := fun ⟨⟨φ, x'⟩, hcompat⟩ ↦ by
    obtain ⟨φ', h₁, h₂⟩ := exists_full_lift_along_smallExtension D p hp φ x' hcompat.symm
    exact ⟨φ', Subtype.ext (Prod.ext h₁ h₂)⟩

/-- `schlessingerHullNatTrans D` is a miniversal hull (`IsMiniversalHull`). -/
scoped instance instIsMiniversalHullSchlessingerHullNatTrans :
    IsMiniversalHull (schlessingerHullNatTrans D) where
  bijective_differential := bijective_schlessingerDifferential_schlessingerHullNatTrans D

/-- `schlessingerHullNatTrans D` is a hull morphism (`IsHullMorphism`). -/
scoped instance instIsHullMorphismSchlessingerHullNatTrans :
    IsHullMorphism (schlessingerHullNatTrans D) where
  bijective_mapLinear := bijective_mapLinear_schlessingerHullNatTrans D

/-- **Schlessinger's `(H4)` Pro-Representability Criterion**: `schlessingerHullNatTrans D` is a
natural isomorphism if and only if `D` satisfies `(H4)`. -/
theorem isIso_schlessingerHullNatTrans_iff_hasSchlessingerH4 :
    IsIso (schlessingerHullNatTrans D) ↔ HasSchlessingerH4 D :=
  isIso_iff_hasSchlessingerH4_of_isMiniversalHull (schlessingerHullNatTrans D)
end CompleteHullMorphism

variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k]

/-- **Existence of Schlessinger Miniversal Hulls (Schlessinger 1968, Theorem 2.11, and Böckle 2013,
Theorem 2.1)**: for any `(O, 𝔪_O, k)` with `[IsResidueAlgebra O k]` and any covariant functor
`D : ArtinLocalAlg O k ⥤ Type u` satisfying `(H0)`–`(H3)`, there exist `J ≤ firstOrderMvIdeal O d₁`
(`d₁ = finrank k (TangentSpace D)`) and `η : proRepFunctor (S ⧸ J) ⟶ D` that is both a miniversal
hull and a hull morphism of reduced cotangent `k`-dimension `d₁`. -/
theorem exists_schlessinger_miniversal_hull (D : ArtinLocalAlg O k ⥤ Type u)
    [HasSchlessingerH1 D] [HasSchlessingerH3 D] :
    let d₁ := Module.finrank k (TangentSpace D)
    ∃ (J : Ideal (MvPowerSeries (Fin d₁) O)) (hJ : J ≤ firstOrderMvIdeal O d₁)
      (η : proRepFunctor (mvPowerSeriesQuotCNLAlg O k d₁ J
        (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D),
      IsMiniversalHull η ∧ IsHullMorphism η ∧
        Module.finrank k (ReducedCotangent O (mvPowerSeriesQuotCNLAlg O k d₁ J
          (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁)))) = d₁ :=
  ⟨schlessingerHullIdeal D, schlessingerHullIdeal_le_firstOrder D, schlessingerHullNatTrans D,
    instIsMiniversalHullSchlessingerHullNatTrans D, instIsHullMorphismSchlessingerHullNatTrans D,
    finrank_reducedCotangent_schlessingerHullCNLAlg D⟩

/-- Natural isomorphism `proRepFunctor (schlessingerHullCNLAlg D) ≅ D` under `(H0)`–`(H4)`. -/
noncomputable def schlessingerHullNatIso (D : ArtinLocalAlg O k ⥤ Type u)
    [HasSchlessingerH1 D] [HasSchlessingerH3 D] [h4 : HasSchlessingerH4 D] :
    proRepFunctor (schlessingerHullCNLAlg D) ≅ D :=
  let _ : IsIso (schlessingerHullNatTrans D) :=
    (isIso_schlessingerHullNatTrans_iff_hasSchlessingerH4 D).mpr h4
  asIso (schlessingerHullNatTrans D)

/-- **Full Schlessinger Pro-Representability Existence**: under `(H0)`–`(H4)`, `D` is
pro-represented by `mvPowerSeriesQuotCNLAlg O k d₁ J ...` of reduced cotangent dimension `d₁`. -/
theorem exists_schlessinger_proRepresentable_of_h4 (D : ArtinLocalAlg O k ⥤ Type u)
    [HasSchlessingerH1 D] [HasSchlessingerH3 D] [HasSchlessingerH4 D] :
    let d₁ := Module.finrank k (TangentSpace D)
    ∃ (J : Ideal (MvPowerSeries (Fin d₁) O)) (hJ : J ≤ firstOrderMvIdeal O d₁),
      Nonempty (proRepFunctor (mvPowerSeriesQuotCNLAlg O k d₁ J
        (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ≅ D) ∧
        Module.finrank k (ReducedCotangent O (mvPowerSeriesQuotCNLAlg O k d₁ J
          (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁)))) = d₁ :=
  ⟨schlessingerHullIdeal D, schlessingerHullIdeal_le_firstOrder D,
    ⟨schlessingerHullNatIso D⟩, finrank_reducedCotangent_schlessingerHullCNLAlg D⟩
end MiniversalHullExistence

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses
/-- Rigid base witness (`d₁ = 0`): `schlessingerHullCNLAlg (proRepFunctor (baseCNLAlg O k))` has
reduced cotangent dimension `0` and is isomorphic in `CNLAlg O k` to `baseCNLAlg O k`. -/
theorem hullTower_witness_baseCNLAlg (O k : Type u) [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field k] [Algebra O k]
    [IsResidueAlgebra O k] :
    Module.finrank k
      (ReducedCotangent O (schlessingerHullCNLAlg (proRepFunctor (baseCNLAlg O k)))) = 0 ∧
      Nonempty (CNLEquiv (baseCNLAlg O k)
        (schlessingerHullCNLAlg (proRepFunctor (baseCNLAlg O k)))) :=
  ⟨(finrank_reducedCotangent_schlessingerHullCNLAlg (proRepFunctor (baseCNLAlg O k))).trans
      ((finrank_tangentSpace_proRepFunctor (baseCNLAlg O k)).trans
        (finrank_reducedCotangent_baseCNLAlg O k)),
    ⟨(proYonedaIsoEquiv (schlessingerHullCNLAlg (proRepFunctor (baseCNLAlg O k)))
      (baseCNLAlg O k)).symm (schlessingerHullNatIso (proRepFunctor (baseCNLAlg O k)))⟩⟩

/-- General one-dimensional unobstructed witness (`d₁ = 1`) on `maxIdealDefFunctor O k`. -/
theorem hullTower_witness_maxIdealDefFunctor (O k : Type u) [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field k] [Algebra O k]
    [IsResidueAlgebra O k] :
    Module.finrank k (ReducedCotangent O (schlessingerHullCNLAlg (maxIdealDefFunctor O k))) = 1 ∧
      IsMiniversalHull (schlessingerHullNatTrans (maxIdealDefFunctor O k)) ∧
      IsIso (schlessingerHullNatTrans (maxIdealDefFunctor O k)) :=
  ⟨(finrank_reducedCotangent_schlessingerHullCNLAlg (maxIdealDefFunctor O k)).trans
      ((maxIdealTangentLinearEquiv O k).finrank_eq.trans (Module.finrank_self k)), inferInstance,
    (isIso_schlessingerHullNatTrans_iff_hasSchlessingerH4 (maxIdealDefFunctor O k)).mpr
      inferInstance⟩

/-- Mixed-characteristic `p`-adic witness over `O = ℤ_[p]` and `k = ZMod p` (`d₁ = 1`). -/
theorem hullTower_witness_padicInt_maxIdeal (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p)
      (ReducedCotangent ℤ_[p] (schlessingerHullCNLAlg (maxIdealDefFunctor ℤ_[p] (ZMod p)))) = 1 ∧
      IsMiniversalHull (schlessingerHullNatTrans (maxIdealDefFunctor ℤ_[p] (ZMod p))) ∧
      Nonempty (proRepFunctor (schlessingerHullCNLAlg (maxIdealDefFunctor ℤ_[p] (ZMod p))) ≅
        maxIdealDefFunctor ℤ_[p] (ZMod p)) :=
  ⟨(hullTower_witness_maxIdealDefFunctor ℤ_[p] (ZMod p)).1, inferInstance,
    ⟨schlessingerHullNatIso (maxIdealDefFunctor ℤ_[p] (ZMod p))⟩⟩

/-- **Sharpness of `(H4)` for Schlessinger hulls**: over any field `k`, `unitOrbitDefFunctor k`
satisfies `(H0)`–`(H3)`, so `schlessingerHullNatTrans` constructs a miniversal hull and hull
morphism of cotangent dimension `1` that is *not* a natural isomorphism. -/
theorem hullTower_sharpness_unitOrbitDefFunctor (k : Type u) [Field k] :
    IsMiniversalHull (schlessingerHullNatTrans (unitOrbitDefFunctor k)) ∧
      IsHullMorphism (schlessingerHullNatTrans (unitOrbitDefFunctor k)) ∧
      Module.finrank k (ReducedCotangent k (schlessingerHullCNLAlg (unitOrbitDefFunctor k))) = 1 ∧
      ¬ IsIso (schlessingerHullNatTrans (unitOrbitDefFunctor k)) := by
  have hfin : Module.finrank k (TangentSpace (unitOrbitDefFunctor k)) = 1 := by
    let e : TangentSpace (maxIdealDefFunctor k k) ≃ₗ[k] TangentSpace (unitOrbitDefFunctor k) :=
      LinearEquiv.ofBijective (TangentSpace.mapLinear (toUnitOrbitNatTrans k))
        IsHullMorphism.bijective_mapLinear
    exact e.symm.finrank_eq.trans
      ((maxIdealTangentLinearEquiv k k).finrank_eq.trans (Module.finrank_self k))
  refine ⟨inferInstance, inferInstance,
    (finrank_reducedCotangent_schlessingerHullCNLAlg (unitOrbitDefFunctor k)).trans hfin, ?_⟩
  rw [isIso_schlessingerHullNatTrans_iff_hasSchlessingerH4]
  exact not_hasSchlessingerH4_unitOrbitDefFunctor k
end ConcreteWitnesses
end SchlessingerHull
