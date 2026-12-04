/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.KaroubiSteinbergSymbol

/-!
# Simplicial Product Decompositions, Split Retractions, Galois Traces, and Chern Rescaling

Following M. Karoubi and O. Villamayor (*Math. Z.* **121** (1971), 248–258), C. Soulé
(*Invent. Math.* **55** (1979), 251–295, §§2.3–3.2), and W. G. Dwyer and E. M. Friedlander
(*Trans. Amer. Math. Soc.* **292** (1985), 247–280, §4), this module develops under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) product Moore homotopy
decompositions, split ring-retraction direct-sum decompositions on `AlgebraicK`, finite Galois trace
transfers, and coherent prime-to-`r` scalar division on positive-level mod-`r^{m+1}` étale Chern
towers:

## Main definitions

- `prodSimplicial`, `fstSimplicial`, `sndSimplicial`, `inlSimplicial`, `inrSimplicial`,
  `prodHomotopyEquiv`: product of simplicial groups and canonical additive isomorphism
  `mooreHomotopy (prodSimplicial G H) n ≃+ mooreHomotopy G n × mooreHomotopy H n`.
- `algebraicKRetractEquiv`: direct-sum splitting `AlgebraicK S m ≃+ AlgebraicK R m ×
  ↥(algebraicKMap π m).ker` attached to any ring retraction pair `π.comp ι = RingHom.id R`.
- `autDeltaHom`, `autKEquiv`, `autKFixed`, `galoisKTrace`: simplicial and K-theoretic Galois action,
  fixed subgroup, and finite trace endomorphism `∑ γ : Γ, γ • y` for any group `Γ` acting by
  `R`-algebra automorphisms on `S`.
- `coprimeNsmulEquiv`, `rescaleChernPos`: additive automorphism `y ↦ d • y` on
  `MinLocusModPowH2 F₀ r w (m + 1)` for `Nat.Coprime d r` and the induced coherent `d⁻¹`-rescaled
  positive-level étale Chern family.

## Main results

- `injective_algebraicKMap_of_retract`, `surjective_algebraicKMap_of_retract`: split injectivity
  and split surjectivity on `AlgebraicK` for any ring retraction pair (specializing to polynomial
  simplex augmentations `R ↪ MvPolynomial σ R → R`).
- `autKEquiv_one`, `autKEquiv_mul`, `galoisKTrace_mem_fixed`,
  `galoisKTrace_eq_card_nsmul_of_mem_fixed`, `galoisKTrace_algebraMap`, `galoisKTrace_comp_self`:
  group-action laws, image invariance, fixed-point scalar formula, base-ring projection formula, and
  `|Γ|`-idempotence of `galoisKTrace`.
- `nsmul_rescaleChernPos`, `rescaleChernPos_coherent`, `rescaleChernPos_coker`: exact division of
  coherent positive-level mod-`r^{m+1}` Chern towers by any prime-to-`r` extension degree `d`
  (such as `[F₀(μ_r) : F₀] ∣ (r - 1)`), preserving step coherence and stripping `d` from
  `(d * M!)`-annihilated cokernels.

## References

- M. Karoubi and O. Villamayor, *K-théorie algébrique et K-théorie topologique. I*, Math. Z.
  **121** (1971), 248–258.
- C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251–295.
- W. G. Dwyer and E. M. Friedlander, *Algebraic and etale K-theory*, Trans. Amer. Math. Soc.
  **292** (1985), 247–280.
-/

public noncomputable section

open Function NumberField
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower
open PaperLib.NumberTheory.Iwasawa.SouleChern.KaroubiMooreChern
open PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.KaroubiSteinbergSymbol
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclotomicGaloisTransfer

universe u

/-! ### 1. Product Moore Homotopy Isomorphism and Split Ring Retractions on `AlgebraicK` -/

/-- Degreewise Cartesian product `G × H` of two simplicial groups (`\label{def:sct-cgt-carriers}`).
-/
@[expose] def prodSimplicial (G H : SimplicialGroup.{u}) : SimplicialGroup.{u} where
  obj k := G.obj k × H.obj k
  face k j := (G.face k j).prodMap (H.face k j)
  degen k j := (G.degen k j).prodMap (H.degen k j)
  face_castSucc k j x := Prod.ext (G.face_castSucc k j x.1) (H.face_castSucc k j x.2)
  face_succ k j x := Prod.ext (G.face_succ k j x.1) (H.face_succ k j x.2)
  face_lt_degen k i j x hij :=
    Prod.ext (G.face_lt_degen k i j x.1 hij) (H.face_lt_degen k i j x.2 hij)
  face_gt_degen k i j x hij :=
    Prod.ext (G.face_gt_degen k i j x.1 hij) (H.face_gt_degen k i j x.2 hij)

/-- First-factor projection `prodSimplicial G H → G` (`\label{def:sct-cgt-carriers}`). -/
@[expose] def fstSimplicial (G H : SimplicialGroup.{u}) :
    SimplicialGroupHom (prodSimplicial G H) G where
  app _ := MonoidHom.fst _ _
  comm_face _ _ _ := rfl

/-- Second-factor projection `prodSimplicial G H → H` (`\label{def:sct-cgt-carriers}`). -/
@[expose] def sndSimplicial (G H : SimplicialGroup.{u}) :
    SimplicialGroupHom (prodSimplicial G H) H where
  app _ := MonoidHom.snd _ _
  comm_face _ _ _ := rfl

/-- First-factor inclusion `G → prodSimplicial G H` sending `x ↦ (x, 1)`
(`\label{def:sct-cgt-carriers}`). -/
@[expose] def inlSimplicial (G H : SimplicialGroup.{u}) :
    SimplicialGroupHom G (prodSimplicial G H) where
  app _ := MonoidHom.inl _ _
  comm_face k j _ := Prod.ext rfl (map_one (H.face k j)).symm

/-- Second-factor inclusion `H → prodSimplicial G H` sending `y ↦ (1, y)`
(`\label{def:sct-cgt-carriers}`). -/
@[expose] def inrSimplicial (G H : SimplicialGroup.{u}) :
    SimplicialGroupHom H (prodSimplicial G H) where
  app _ := MonoidHom.inr _ _
  comm_face k j _ := Prod.ext (map_one (G.face k j)).symm rfl

/-- Canonical additive isomorphism `mooreHomotopy (prodSimplicial G H) n ≃+ mooreHomotopy G n ×
mooreHomotopy H n` (`\label{def:sct-cgt-carriers}`). -/
@[expose] def prodHomotopyEquiv (G H : SimplicialGroup.{u}) (n : ℕ) :
    mooreHomotopy (prodSimplicial G H) n ≃+ mooreHomotopy G n × mooreHomotopy H n :=
  AddMonoidHom.toAddEquiv
    ((mooreHomotopyMap (fstSimplicial G H) n).prod (mooreHomotopyMap (sndSimplicial G H) n))
    ((mooreHomotopyMap (inlSimplicial G H) n).coprod (mooreHomotopyMap (inrSimplicial G H) n))
    (by
      ext z
      obtain ⟨c, rfl⟩ :
          ∃ c : mooreCycles (prodSimplicial G H) n ⧸ mooreRels (prodSimplicial G H) n,
            Additive.ofMul c = z := ⟨Additive.toMul z, rfl⟩
      induction c using QuotientGroup.induction_on with
      | H w =>
        change mooreHomotopyMap (inlSimplicial G H) n
            (mooreHomotopyMap (fstSimplicial G H) n (Additive.ofMul (QuotientGroup.mk w))) +
          mooreHomotopyMap (inrSimplicial G H) n
            (mooreHomotopyMap (sndSimplicial G H) n (Additive.ofMul (QuotientGroup.mk w))) =
          Additive.ofMul (QuotientGroup.mk w)
        rw [mooreHomotopyMap_mk, mooreHomotopyMap_mk, mooreHomotopyMap_mk, mooreHomotopyMap_mk]
        change Additive.ofMul (QuotientGroup.mk
            (mooreCyclesMap (inlSimplicial G H) n (mooreCyclesMap (fstSimplicial G H) n w) *
              mooreCyclesMap (inrSimplicial G H) n (mooreCyclesMap (sndSimplicial G H) n w))) =
          Additive.ofMul (QuotientGroup.mk w)
        congr 2
        apply Subtype.ext
        exact Prod.ext (mul_one w.1.1) (one_mul w.1.2))
    (by
      apply AddMonoidHom.ext
      rintro ⟨a, b⟩
      obtain ⟨ca, rfl⟩ : ∃ ca : mooreCycles G n ⧸ mooreRels G n, Additive.ofMul ca = a :=
        ⟨Additive.toMul a, rfl⟩
      obtain ⟨cb, rfl⟩ : ∃ cb : mooreCycles H n ⧸ mooreRels H n, Additive.ofMul cb = b :=
        ⟨Additive.toMul b, rfl⟩
      induction ca using QuotientGroup.induction_on with
      | H x =>
        induction cb using QuotientGroup.induction_on with
        | H y =>
          change (mooreHomotopyMap (fstSimplicial G H) n
              (mooreHomotopyMap (inlSimplicial G H) n (Additive.ofMul (QuotientGroup.mk x)) +
                mooreHomotopyMap (inrSimplicial G H) n (Additive.ofMul (QuotientGroup.mk y))),
            mooreHomotopyMap (sndSimplicial G H) n
              (mooreHomotopyMap (inlSimplicial G H) n (Additive.ofMul (QuotientGroup.mk x)) +
                mooreHomotopyMap (inrSimplicial G H) n (Additive.ofMul (QuotientGroup.mk y)))) =
            (Additive.ofMul (QuotientGroup.mk x), Additive.ofMul (QuotientGroup.mk y))
          rw [map_add, map_add, mooreHomotopyMap_mk, mooreHomotopyMap_mk, mooreHomotopyMap_mk,
            mooreHomotopyMap_mk, mooreHomotopyMap_mk, mooreHomotopyMap_mk]
          have hx1 : mooreCyclesMap (sndSimplicial G H) n
              (mooreCyclesMap (inlSimplicial G H) n x) = 1 := by
            apply Subtype.ext
            rfl
          have hy1 : mooreCyclesMap (fstSimplicial G H) n
              (mooreCyclesMap (inrSimplicial G H) n y) = 1 := by
            apply Subtype.ext
            rfl
          have hxx : mooreCyclesMap (fstSimplicial G H) n
              (mooreCyclesMap (inlSimplicial G H) n x) = x := by
            apply Subtype.ext
            rfl
          have hyy : mooreCyclesMap (sndSimplicial G H) n
              (mooreCyclesMap (inrSimplicial G H) n y) = y := by
            apply Subtype.ext
            rfl
          rw [hx1, hy1, hxx, hyy, QuotientGroup.mk_one, QuotientGroup.mk_one]
          exact Prod.ext
            (add_zero (Additive.ofMul (QuotientGroup.mk x) : mooreHomotopy G n))
            (zero_add (Additive.ofMul (QuotientGroup.mk y) : mooreHomotopy H n)))

/-- Split injectivity of `algebraicKMap ι m` for any ring retraction `π.comp ι = RingHom.id R`
(`\label{thm:sct-cgt-results}`). -/
theorem injective_algebraicKMap_of_retract {R S : Type u} [CommRing R] [CommRing S]
    (ι : R →+* S) (π : S →+* R) (hret : π.comp ι = RingHom.id R) (m : ℕ) :
    Function.Injective (algebraicKMap ι m) := by
  have hcomp : (algebraicKMap π m).comp (algebraicKMap ι m) = AddMonoidHom.id (AlgebraicK R m) := by
    rw [← algebraicKMap_comp, hret, algebraicKMap_id]
  exact Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hcomp x

/-- Split surjectivity of `algebraicKMap π m` for any ring retraction `π.comp ι = RingHom.id R`
(`\label{thm:sct-cgt-results}`). -/
theorem surjective_algebraicKMap_of_retract {R S : Type u} [CommRing R] [CommRing S]
    (ι : R →+* S) (π : S →+* R) (hret : π.comp ι = RingHom.id R) (m : ℕ) :
    Function.Surjective (algebraicKMap π m) := by
  have hcomp : (algebraicKMap π m).comp (algebraicKMap ι m) = AddMonoidHom.id (AlgebraicK R m) := by
    rw [← algebraicKMap_comp, hret, algebraicKMap_id]
  exact Function.RightInverse.surjective fun x ↦ DFunLike.congr_fun hcomp x

/-- Direct-sum decomposition `AlgebraicK S m ≃+ AlgebraicK R m × ↥(algebraicKMap π m).ker`
induced by any ring retraction `π.comp ι = RingHom.id R` (`\label{def:sct-cgt-carriers}`). -/
@[expose] def algebraicKRetractEquiv {R S : Type u} [CommRing R] [CommRing S]
    (ι : R →+* S) (π : S →+* R) (hret : π.comp ι = RingHom.id R) (m : ℕ) :
    AlgebraicK S m ≃+ AlgebraicK R m × ↥(algebraicKMap π m).ker := by
  have hcomp : ∀ x : AlgebraicK R m, algebraicKMap π m (algebraicKMap ι m x) = x := fun x ↦ by
    have h := DFunLike.congr_fun (algebraicKMap_comp π ι m) x
    dsimp only [AddMonoidHom.comp_apply] at h
    rw [← h, hret, algebraicKMap_id, AddMonoidHom.id_apply]
  exact
    { toFun := fun y ↦
        (algebraicKMap π m y,
          ⟨y - algebraicKMap ι m (algebraicKMap π m y), by
            rw [AddMonoidHom.mem_ker, map_sub, hcomp, sub_self]⟩)
      invFun := fun p ↦ algebraicKMap ι m p.1 + p.2.1
      left_inv := fun y ↦ by
        dsimp only
        exact add_sub_cancel (algebraicKMap ι m (algebraicKMap π m y)) y
      right_inv := fun ⟨x, z, hz⟩ ↦ by
        have hz0 : algebraicKMap π m z = 0 := hz
        apply Prod.ext
        · dsimp only
          rw [map_add, hcomp, hz0, add_zero]
        · apply Subtype.ext
          dsimp only
          rw [map_add, hcomp, hz0, add_zero, add_sub_cancel_left]
      map_add' := fun y₁ y₂ ↦ by
        apply Prod.ext
        · exact map_add (algebraicKMap π m) y₁ y₂
        · apply Subtype.ext
          change y₁ + y₂ - algebraicKMap ι m (algebraicKMap π m (y₁ + y₂)) =
            (y₁ - algebraicKMap ι m (algebraicKMap π m y₁)) +
              (y₂ - algebraicKMap ι m (algebraicKMap π m y₂))
          rw [map_add, map_add, add_sub_add_comm] }

/-! ### 2. Finite Galois Automorphism Actions and Trace Transfers on `AlgebraicK` -/

/-- Simplicial automorphism of `deltaGroup S` induced by an `R`-algebra equivalence `e : S ≃ₐ[R] S`
(`\label{def:sct-cgt-carriers}`). -/
@[expose] def autDeltaHom {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (e : S ≃ₐ[R] S) : SimplicialGroupHom (deltaGroup S) (deltaGroup S) :=
  deltaGroupMap e.toRingEquiv.toRingHom

/-- Additive automorphism of `AlgebraicK S m` induced by `γ ∈ Γ` along `ρ : Γ →* (S ≃ₐ[R] S)`
(`\label{def:sct-cgt-carriers}`). -/
@[expose] def autKEquiv {Γ R S : Type u} [Group Γ] [CommRing R] [CommRing S] [Algebra R S]
    (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ) (γ : Γ) :
    AlgebraicK S m ≃+ AlgebraicK S m :=
  algebraicKEquiv (ρ γ).toRingEquiv m

/-- Identity action `autKEquiv ρ m 1 y = y` (`\label{thm:sct-cgt-results}`). -/
@[simp]
theorem autKEquiv_one {Γ R S : Type u} [Group Γ] [CommRing R] [CommRing S] [Algebra R S]
    (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ) (y : AlgebraicK S m) :
    autKEquiv ρ m 1 y = y := by
  change algebraicKMap (ρ 1).toRingEquiv.toRingHom m y = y
  have hid : (ρ 1).toRingEquiv.toRingHom = RingHom.id S := by
    rw [map_one]
    rfl
  rw [hid, algebraicKMap_id, AddMonoidHom.id_apply]

/-- Multiplicativity `autKEquiv ρ m (γ₁ * γ₂) y = autKEquiv ρ m γ₁ (autKEquiv ρ m γ₂ y)`
(`\label{thm:sct-cgt-results}`). -/
theorem autKEquiv_mul {Γ R S : Type u} [Group Γ] [CommRing R] [CommRing S] [Algebra R S]
    (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ) (γ₁ γ₂ : Γ) (y : AlgebraicK S m) :
    autKEquiv ρ m (γ₁ * γ₂) y = autKEquiv ρ m γ₁ (autKEquiv ρ m γ₂ y) := by
  change algebraicKMap (ρ (γ₁ * γ₂)).toRingEquiv.toRingHom m y =
    algebraicKMap (ρ γ₁).toRingEquiv.toRingHom m
      (algebraicKMap (ρ γ₂).toRingEquiv.toRingHom m y)
  have hmul : (ρ (γ₁ * γ₂)).toRingEquiv.toRingHom =
      (ρ γ₁).toRingEquiv.toRingHom.comp (ρ γ₂).toRingEquiv.toRingHom := by
    rw [map_mul]
    rfl
  have hc := DFunLike.congr_fun
    (algebraicKMap_comp (ρ γ₁).toRingEquiv.toRingHom (ρ γ₂).toRingEquiv.toRingHom m) y
  dsimp only [AddMonoidHom.comp_apply] at hc
  rw [hmul, hc]

/-- Subgroup `(AlgebraicK S m)^Γ` of `Γ`-invariant classes under `ρ : Γ →* (S ≃ₐ[R] S)`
(`\label{def:sct-cgt-carriers}`). -/
@[expose] def autKFixed {Γ R S : Type u} [Group Γ] [CommRing R] [CommRing S] [Algebra R S]
    (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ) : AddSubgroup (AlgebraicK S m) where
  carrier := {y | ∀ γ : Γ, autKEquiv ρ m γ y = y}
  zero_mem' γ := map_zero (autKEquiv ρ m γ)
  add_mem' ha hb γ := by rw [map_add, ha γ, hb γ]
  neg_mem' ha γ := by rw [map_neg, ha γ]

/-- Every class pushed forward from the base ring `R` along `algebraMap R S` lies in
`autKFixed ρ m` (`\label{thm:sct-cgt-results}`). -/
theorem algebraMap_mem_autKFixed {Γ R S : Type u} [Group Γ] [CommRing R] [CommRing S]
    [Algebra R S] (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ) (x : AlgebraicK R m) :
    algebraicKMap (algebraMap R S) m x ∈ autKFixed ρ m := fun γ ↦ by
  change algebraicKMap (ρ γ).toRingEquiv.toRingHom m (algebraicKMap (algebraMap R S) m x) =
    algebraicKMap (algebraMap R S) m x
  have hc := DFunLike.congr_fun
    (algebraicKMap_comp (ρ γ).toRingEquiv.toRingHom (algebraMap R S) m) x
  dsimp only [AddMonoidHom.comp_apply] at hc
  have hcomm : (ρ γ).toRingEquiv.toRingHom.comp (algebraMap R S) = algebraMap R S :=
    RingHom.ext (ρ γ).commutes
  rw [← hc, hcomm]

/-- Finite Galois trace endomorphism `y ↦ ∑ γ : Γ, autKEquiv ρ m γ y` on `AlgebraicK S m`
(`\label{def:sct-cgt-carriers}`). -/
@[expose] def galoisKTrace {Γ R S : Type u} [Group Γ] [Fintype Γ] [CommRing R] [CommRing S]
    [Algebra R S] (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ) :
    AlgebraicK S m →+ AlgebraicK S m where
  toFun y := ∑ γ : Γ, autKEquiv ρ m γ y
  map_zero' := by simp only [map_zero, Finset.sum_const_zero]
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib]

/-- `galoisKTrace ρ m` lands inside the `Γ`-fixed subgroup `autKFixed ρ m`
(`\label{thm:sct-cgt-results}`). -/
theorem galoisKTrace_mem_fixed {Γ R S : Type u} [Group Γ] [Fintype Γ] [CommRing R] [CommRing S]
    [Algebra R S] (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ) (y : AlgebraicK S m) :
    galoisKTrace ρ m y ∈ autKFixed ρ m := fun σ ↦ by
  change autKEquiv ρ m σ (∑ γ : Γ, autKEquiv ρ m γ y) = ∑ γ : Γ, autKEquiv ρ m γ y
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun γ ↦ ?_
  exact (autKEquiv_mul ρ m σ γ y).symm

/-- On `y ∈ autKFixed ρ m`, `galoisKTrace ρ m y = Fintype.card Γ • y`
(`\label{thm:sct-cgt-results}`). -/
theorem galoisKTrace_eq_card_nsmul_of_mem_fixed {Γ R S : Type u} [Group Γ] [Fintype Γ]
    [CommRing R] [CommRing S] [Algebra R S] (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ)
    {y : AlgebraicK S m} (hy : y ∈ autKFixed ρ m) :
    galoisKTrace ρ m y = Fintype.card Γ • y := by
  change ∑ γ : Γ, autKEquiv ρ m γ y = Fintype.card Γ • y
  have hsum : (∑ γ : Γ, autKEquiv ρ m γ y) = ∑ _ : Γ, y :=
    Finset.sum_congr rfl fun γ _ ↦ hy γ
  rw [hsum, Finset.sum_const, Finset.card_univ]

/-- Projection formula `galoisKTrace ρ m (algebraicKMap (algebraMap R S) m x) =
Fintype.card Γ • algebraicKMap (algebraMap R S) m x` (`\label{thm:sct-cgt-results}`). -/
theorem galoisKTrace_algebraMap {Γ R S : Type u} [Group Γ] [Fintype Γ] [CommRing R] [CommRing S]
    [Algebra R S] (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ) (x : AlgebraicK R m) :
    galoisKTrace ρ m (algebraicKMap (algebraMap R S) m x) =
      Fintype.card Γ • algebraicKMap (algebraMap R S) m x :=
  galoisKTrace_eq_card_nsmul_of_mem_fixed ρ m (algebraMap_mem_autKFixed ρ m x)

/-- Scalar idempotence `(galoisKTrace ρ m).comp (galoisKTrace ρ m) = Fintype.card Γ •
galoisKTrace ρ m` (`\label{thm:sct-cgt-results}`). -/
theorem galoisKTrace_comp_self {Γ R S : Type u} [Group Γ] [Fintype Γ] [CommRing R] [CommRing S]
    [Algebra R S] (ρ : Γ →* (S ≃ₐ[R] S)) (m : ℕ) :
    (galoisKTrace ρ m).comp (galoisKTrace ρ m) = Fintype.card Γ • galoisKTrace ρ m := by
  ext y
  dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply]
  exact galoisKTrace_eq_card_nsmul_of_mem_fixed ρ m (galoisKTrace_mem_fixed ρ m y)

/-! ### 3. Prime-to-`r` Scalar Automorphisms and Coherent Positive-Level Chern Division -/

/-- Prime-to-`r` scalar multiplication `y ↦ d • y` is an additive automorphism of
`MinLocusModPowH2 F₀ r w (m + 1)` at every positive level `m + 1`
(`\label{def:sct-cgt-carriers}`). -/
@[expose] def coprimeNsmulEquiv (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [hr : Fact r.Prime] (w : ℤ) (m : ℕ) {d : ℕ} (hcop : Nat.Coprime d r) :
    MinLocusModPowH2 F₀ r w (m + 1) ≃+ MinLocusModPowH2 F₀ r w (m + 1) := by
  have hcop_pow : Nat.Coprime d (r ^ (m + 1)) := hcop.pow_right (m + 1)
  have _ : NeZero (r ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hr.out.ne_zero⟩
  let uMod : (ZMod (r ^ (m + 1)))ˣ := ZMod.unitOfCoprime d hcop_pow
  let invD : ℕ := (uMod⁻¹ : (ZMod (r ^ (m + 1)))ˣ).val.val
  have hmodEq : Nat.ModEq (r ^ (m + 1)) (invD * d) 1 := by
    refine (ZMod.natCast_eq_natCast_iff (invD * d) 1 (r ^ (m + 1))).mp ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime d hcop_pow, Nat.cast_one]
    exact Units.inv_mul uMod
  have hbez : invD * d % (r ^ (m + 1)) = 1 :=
    Eq.trans hmodEq (Nat.mod_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero m) hr.out.one_lt))
  have hprod : ∀ y : MinLocusModPowH2 F₀ r w (m + 1), (invD * d) • y = y := fun y ↦ by
    have hkill : (r ^ (m + 1)) • y = 0 :=
      pow_nsmul_minLocusModPowH2_eq_zero F₀ r w (m + 1) y
    conv_lhs => rw [← Nat.div_add_mod (invD * d) (r ^ (m + 1))]
    rw [add_nsmul, mul_comm (r ^ (m + 1)) _, mul_nsmul', hkill, smul_zero, zero_add,
      hbez, one_nsmul]
  have hleft : ∀ y : MinLocusModPowH2 F₀ r w (m + 1), invD • (d • y) = y := fun y ↦ by
    rw [← mul_nsmul', hprod y]
  have hright : ∀ y : MinLocusModPowH2 F₀ r w (m + 1), d • (invD • y) = y := fun y ↦ by
    rw [← mul_nsmul', mul_comm d invD, hprod y]
  exact
    { toFun := fun y ↦ d • y
      invFun := fun y ↦ invD • y
      left_inv := hleft
      right_inv := hright
      map_add' := fun x y ↦ nsmul_add x y d }

/-- Pointwise evaluation `coprimeNsmulEquiv F₀ r w m hcop y = d • y`
(`\label{thm:sct-cgt-results}`). -/
@[simp]
theorem coprimeNsmulEquiv_apply (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (w : ℤ) (m : ℕ) {d : ℕ} (hcop : Nat.Coprime d r)
    (y : MinLocusModPowH2 F₀ r w (m + 1)) :
    coprimeNsmulEquiv F₀ r w m hcop y = d • y :=
  rfl

/-- Coherent `d⁻¹`-rescaled positive-level étale Chern family obtained from
`φPos : ∀ m, K →+ MinLocusModPowH2 F₀ r w (m + 1)` when `Nat.Coprime d r`
(`\label{def:sct-cgt-carriers}`). -/
@[expose] def rescaleChernPos {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    {d : ℕ} (hcop : Nat.Coprime d r)
    (φPos : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w (m + 1)) (m : ℕ) :
    K →+ MinLocusModPowH2 F₀ r w (m + 1) :=
  (coprimeNsmulEquiv F₀ r w m hcop).symm.toAddMonoidHom.comp (φPos m)

/-- Exact scalar recovery `d • rescaleChernPos F₀ r w hcop φPos m x = φPos m x`
(`\label{thm:sct-cgt-results}`). -/
@[simp]
theorem nsmul_rescaleChernPos {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    {d : ℕ} (hcop : Nat.Coprime d r)
    (φPos : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w (m + 1)) (m : ℕ) (x : K) :
    d • rescaleChernPos F₀ r w hcop φPos m x = φPos m x :=
  (coprimeNsmulEquiv F₀ r w m hcop).apply_symm_apply (φPos m x)

/-- Step coherence of `rescaleChernPos` from step coherence of `φPos`
(`\label{thm:sct-cgt-results}`). -/
theorem rescaleChernPos_coherent {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ)
    {d : ℕ} (hcop : Nat.Coprime d r)
    (φPos : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w (m + 1))
    (hcoh : ∀ (m : ℕ) (x : K),
      minLocusStep F₀ r w (Nat.le_succ (m + 1)) (φPos (m + 1) x) = φPos m x)
    (m : ℕ) (x : K) :
    minLocusStep F₀ r w (Nat.le_succ (m + 1)) (rescaleChernPos F₀ r w hcop φPos (m + 1) x) =
      rescaleChernPos F₀ r w hcop φPos m x := by
  apply (coprimeNsmulEquiv F₀ r w m hcop).injective
  rw [coprimeNsmulEquiv_apply, coprimeNsmulEquiv_apply, ← map_nsmul,
    nsmul_rescaleChernPos, hcoh m x, nsmul_rescaleChernPos]

/-- Cokernel stripping for `rescaleChernPos`: if `φPos m` hits `(d * M.factorial) • y` for every
`y`, then `rescaleChernPos` hits `M.factorial • y` for every `y`
(`\label{thm:sct-cgt-results}`). -/
theorem rescaleChernPos_coker {K : Type*} [AddCommGroup K]
    (F₀ : Type u) [Field F₀] [NumberField F₀] (r : ℕ) [Fact r.Prime] (w : ℤ) (M : ℕ)
    {d : ℕ} (hcop : Nat.Coprime d r)
    (φPos : ∀ m : ℕ, K →+ MinLocusModPowH2 F₀ r w (m + 1))
    (hcoker : ∀ (m : ℕ) (y : MinLocusModPowH2 F₀ r w (m + 1)),
      (d * M.factorial) • y ∈ (φPos m).range)
    (m : ℕ) (y : MinLocusModPowH2 F₀ r w (m + 1)) :
    M.factorial • y ∈ (rescaleChernPos F₀ r w hcop φPos m).range := by
  obtain ⟨x, hx⟩ := hcoker m y
  refine ⟨x, ?_⟩
  apply (coprimeNsmulEquiv F₀ r w m hcop).injective
  rw [coprimeNsmulEquiv_apply, coprimeNsmulEquiv_apply, nsmul_rescaleChernPos, hx]
  exact mul_nsmul' y d M.factorial

/-- Concrete ground verification over `ℚ` at `r = 5` and coprime degree `d = 4 = 5 - 1` exercising
`injective_algebraicKMap_of_retract`, `galoisKTrace`, and `coprimeNsmulEquiv`
(`\label{thm:sct-cgt-results}`). -/
theorem ground_cyclotomic_galois_transfer :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Function.Injective
      (algebraicKMap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 1) ℤ) 2) ∧
      galoisKTrace (1 : Unit →* (ℤ ≃ₐ[ℤ] ℤ)) 2
        (kvSteinbergSymbol ℤ (-1 : ℤˣ) (-1 : ℤˣ)) =
        kvSteinbergSymbol ℤ (-1 : ℤˣ) (-1 : ℤˣ) ∧
      coprimeNsmulEquiv ℚ 5 3 0
        ((Nat.coprime_self_sub_left (by omega : 1 ≤ 5)).mpr (Nat.coprime_one_left 5)) 0 = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨injective_algebraicKMap_of_retract MvPolynomial.C (augHom ℤ 1)
    (RingHom.ext fun r ↦ MvPolynomial.eval_C r) 2, ?_, map_zero _⟩
  have htr := galoisKTrace_algebraMap (1 : Unit →* (ℤ ≃ₐ[ℤ] ℤ)) 2
    (kvSteinbergSymbol ℤ (-1 : ℤˣ) (-1 : ℤˣ))
  have halg : algebraMap ℤ ℤ = RingHom.id ℤ := RingHom.ext fun _ ↦ rfl
  rw [halg, algebraicKMap_id, AddMonoidHom.id_apply, Fintype.card_unit, one_smul] at htr
  exact htr

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclotomicGaloisTransfer
