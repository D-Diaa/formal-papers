/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Flat.Basic
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarBisimplicialModel
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarSimplicialFunctor
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BicomplexPageDiff
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BicomplexSpectralNaturality
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Bar Bisimplicial `p = 0` and `p = 1` Lines in the Row-Filtration Spectral Sequence

For any simplicial `ℤ`-module `S` and commutative ring `R`, this module analyzes the rows and the
`p = 0` and `p = 1` lines of the row-filtration spectral sequence `bicomplexRowSS` attached to
`doubleComplex (barBisimplicialChains R S)`:

* **Row identification**: row `s` is canonically isomorphic to `(barSSet (S _⦋s⦌)).chainComplex R`,
  intertwining `barBisimplicialChainsPowerMap R S k` with `simplicialPowerMap (barObj (S _⦋s⦌)) k`
  and `rowVertDiff` with the alternating sum of face maps `S.δ i`.
* **Line `p = 0`**: `H₀(barSSet M; R) ≅ R` carries trivial power action (`(ψ_k)_* = 𝟙`) and
  `E³_{-2(s+1), s+1} = 0` for every `s : ℕ`.
* **Line `p = 1`**: `H₁(barSSet M; R) ≅ R ⊗_ℤ M` naturally in `M`. Consequently, when `R` is
  `ℤ`-flat and `H_{s+1}(C_•(S)) = 0`, we obtain `E³_{-1-2(s+1), s+1} = 0`; and when
  `C_•(S).d 2 1 = 0` and `C_•(S).d 1 0 = 0`, we obtain `E³_{-3, 1} ≅ R ⊗_ℤ (S _⦋1⦌)`.

## Main definitions

* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.barBisimplicialRowIso`: row `s`
  isomorphism with `(barSSet (S _⦋s⦌)).chainComplex R`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.barH0IsoR`, `barH1IsoTensor`: natural
  degree-`0` and degree-`1` homology identifications for `barSSet M`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.barBisimplicialPageThreeOneOneIso`:
  identification `E³_{-3, 1} ≅ R ⊗_ℤ (S _⦋1⦌)` when `d₂ = 0` and `d₁ = 0`.

## Main results

* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.homologyMap_barPowerMap_zero`: trivial
  power action on `H₀(barSSet M; R)`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.isZero_barBisimplicial_pageThree_zero`,
  `isZero_barBisimplicial_pageThree_one`: vanishing of `E³` on the `p = 0` and `p = 1` lines.

## References

* S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, I*, Ann. of Math. **58** (1953), 55–106.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.6.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology HomologicalComplex
open ComplexShape (down)
open scoped TensorProduct Simplicial

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarBisimplicialModel
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarSimplicialFunctor
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

private theorem prod_add_eq {a₁ b₁ a₂ b₂ c₁ c₂ : ℤ} (h1 : a₁ + a₂ = c₁) (h2 : b₁ + b₂ = c₂) :
    (a₁, b₁) + (a₂, b₂) = (c₁, c₂) :=
  Prod.ext h1 h2

variable (R : Type u) [CommRing R]

/-! ### 1. Row identification of `barBisimplicialChains R S` -/

/-- Canonical chain isomorphism identifying row `s` of
`doubleComplex (barBisimplicialChains R S)` with `(barSSet (S _⦋s⦌)).chainComplex R`. -/
def barBisimplicialRowIso (S : SimplicialObject (ModuleCat.{u} ℤ)) (s : ℕ) :
    (((eval (ModuleCat.{u} R) (down ℕ) s).mapHomologicalComplex (down ℕ)).obj
      ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj (barBisimplicialChains R S))) ≅
      (barSSet (S _⦋s⦌)).chainComplex (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
    obtain rfl : j + 1 = i := by simpa using hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    have hR := SimplicialObject.doubleComplex_obj_d_f (barBisimplicialChains R S) j s
    have hL : ((barSSet (S _⦋s⦌)).chainComplex (ModuleCat.of R R)).d (j + 1) j =
        ∑ k : Fin (j + 2), (-1 : ℤ) ^ (k : ℕ) •
          ((barBisimplicialChains R S).δ k).app (op ⦋s⦌) := by
      dsimp only [SSet.chainComplex, SSet.chainComplexFunctor]
      exact (alternatingFaceMapComplex_obj_d _ j).trans rfl
    exact hL.trans hR.symm

theorem barBisimplicialRowIso_powerMap (S : SimplicialObject (ModuleCat.{u} ℤ)) (k : ℤ) (s : ℕ) :
    ((eval (ModuleCat.{u} R) (down ℕ) s).mapHomologicalComplex (down ℕ)).map
        ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).map
          (barBisimplicialChainsPowerMap R S k)) ≫
        (barBisimplicialRowIso R S s).hom =
      (barBisimplicialRowIso R S s).hom ≫
        SSet.chainComplexMap (simplicialPowerMap (barObj.obj (S _⦋s⦌)) k) (ModuleCat.of R R) := by
  ext p : 1
  exact (Category.comp_id _).trans (Eq.trans rfl (Category.id_comp _).symm)

theorem barBisimplicialRowIso_rowVertDiff (S : SimplicialObject (ModuleCat.{u} ℤ)) (s : ℕ) :
    rowVertDiff ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj
        (barBisimplicialChains R S)) s ≫
        (barBisimplicialRowIso R S s).hom =
      (barBisimplicialRowIso R S (s + 1)).hom ≫
        ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) •
          SSet.chainComplexMap
            (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
              barSSet (S _⦋s + 1⦌) ⟶ barSSet (S _⦋s⦌)) (ModuleCat.of R R) := by
  ext p : 1
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  have hL := SimplicialObject.doubleComplex_obj_X_d (barBisimplicialChains R S) p s
  have hR : (∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) •
      SSet.chainComplexMap
        (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
          barSSet (S _⦋s + 1⦌) ⟶ barSSet (S _⦋s⦌)) (ModuleCat.of R R)).f p =
      ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • ((barBisimplicialChains R S _⦋p⦌).δ i) := by
    change (eval (ModuleCat.{u} R) (down ℕ) p).map _ = _
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Functor.map_zsmul]
    rfl
  rw [rowVertDiff_f]
  exact hL.trans hR.symm

/-! ### 2. Degree `0` (`p = 0` line) -/

/-- `d₁ : C₁(barSSet M; R) → C₀(barSSet M; R)` vanishes because `0`-simplices are subsingleton. -/
@[simp] theorem barSSet_chainComplex_d_one_zero (M : ModuleCat.{u} ℤ) :
    ((barSSet M).chainComplex (ModuleCat.of R R)).d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  refine (barSSet M).chainComplex_linearMap_ext fun v r ↦ ?_
  change (((barSSet M).ιChainComplex (R := ModuleCat.of R R) v ≫
    ((barSSet M).chainComplex (ModuleCat.of R R)).d 1 0) r) = 0
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  have hsub : ((barObj.obj M).δ (0 : Fin 2)).hom v = ((barObj.obj M).δ (1 : Fin 2)).hom v :=
    Subsingleton.elim _ _
  simp [hsub]

/-- Natural degree-`0` homology isomorphism `H₀(barSSet M; R) ≅ R`. -/
def barH0IsoR (M : ModuleCat.{u} ℤ) :
    ((barSSet M).chainComplex (ModuleCat.of R R)).homology 0 ≅ ModuleCat.of R R := by
  let K := (barSSet M).chainComplex (ModuleCat.of R R)
  have hd : K.d 1 0 = 0 := barSSet_chainComplex_d_one_zero R M
  have : IsIso (K.pOpcycles 0) := K.isIso_pOpcycles 1 0 (by simp) hd
  let v0 : (barSSet M) _⦋0⦌ := (0 : Fin 0 → M)
  have : Subsingleton ((barSSet M) _⦋0⦌) := instSubsingletonBarObjZero M
  let eX0 : K.X 0 ≅ ModuleCat.of R R :=
    { hom := ModuleCat.ofHom
        ((Finsupp.linearCombination R fun _ : (barSSet M) _⦋0⦌ ↦ (1 : R)).comp
          ((barSSet M).chainsLinearEquivFinsupp R 0).toLinearMap)
      inv := (barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 0) v0
      hom_inv_id := by
        apply ModuleCat.hom_ext
        refine (barSSet M).chainComplex_linearMap_ext fun v r ↦ ?_
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply]
        have heq : v = v0 := Subsingleton.elim _ _
        subst heq
        change ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 0) v0).hom
          ((Finsupp.linearCombination R fun _ : (barSSet M) _⦋0⦌ ↦ (1 : R))
            (((barSSet M).chainsLinearEquivFinsupp R 0)
              ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 0) v0 r))) = _
        rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.linearCombination_single]
        simp
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply]
        change (Finsupp.linearCombination R fun _ : (barSSet M) _⦋0⦌ ↦ (1 : R))
          (((barSSet M).chainsLinearEquivFinsupp R 0)
            ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 0) v0 r)) = r
        rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.linearCombination_single]
        simp }
  exact K.isoHomologyι₀ ≪≫ (asIso (K.pOpcycles 0)).symm ≪≫ eX0

theorem barH0IsoR_naturality {M N : ModuleCat.{u} ℤ} (φ : M ⟶ N) :
    homologyMap (SSet.chainComplexMap
        (Functor.whiskerRight (barObj.map φ) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
          barSSet M ⟶ barSSet N) (ModuleCat.of R R)) 0 ≫ (barH0IsoR R N).hom =
      (barH0IsoR R M).hom := by
  let KM := (barSSet M).chainComplex (ModuleCat.of R R)
  let KN := (barSSet N).chainComplex (ModuleCat.of R R)
  let f := SSet.chainComplexMap
    (Functor.whiskerRight (barObj.map φ) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
      barSSet M ⟶ barSSet N) (ModuleCat.of R R)
  have : IsIso (KN.pOpcycles 0) := KN.isIso_pOpcycles 1 0 (by simp)
    (barSSet_chainComplex_d_one_zero R N)
  have : IsIso (KM.pOpcycles 0) := KM.isIso_pOpcycles 1 0 (by simp)
    (barSSet_chainComplex_d_one_zero R M)
  apply (cancel_epi (KM.pOpcycles 0 ≫ KM.isoHomologyι₀.inv)).1
  have h1 : KM.isoHomologyι₀.inv ≫ homologyMap f 0 ≫ KN.isoHomologyι₀.hom = opcyclesMap f 0 := by
    rw [Iso.inv_comp_eq]
    exact homologyι_naturality f 0
  simp only [barH0IsoR, Iso.trans_hom, Category.assoc]
  change KM.pOpcycles 0 ≫ KM.isoHomologyι₀.inv ≫ homologyMap f 0 ≫ KN.isoHomologyι₀.hom ≫
      (asIso (KN.pOpcycles 0)).inv ≫ _ =
    KM.pOpcycles 0 ≫ KM.isoHomologyι₀.inv ≫ KM.isoHomologyι₀.hom ≫
      (asIso (KM.pOpcycles 0)).inv ≫ _
  rw [reassoc_of% h1, p_opcyclesMap_assoc, Iso.inv_hom_id_assoc]
  change f.f 0 ≫ (asIso (KN.pOpcycles 0)).hom ≫ (asIso (KN.pOpcycles 0)).inv ≫ _ =
    (asIso (KM.pOpcycles 0)).hom ≫ (asIso (KM.pOpcycles 0)).inv ≫ _
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  apply ModuleCat.hom_ext
  refine (barSSet M).chainComplex_linearMap_ext fun v r ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [show (f.f 0).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) v r) =
      (barSSet N).ιChainComplex (R := ModuleCat.of R R)
        (((Functor.whiskerRight (barObj.map φ) (CategoryTheory.forget (ModuleCat.{u} ℤ))).app
          (op ⦋0⦌)) v) r from
    congrArg (fun g : ModuleCat.of R R ⟶ _ ↦ g.hom r)
      (SSet.ι_chainComplexMap_f _ _ _ (ModuleCat.of R R) v)]
  simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, SSet.chainsLinearEquivFinsupp_ιChainComplex,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single]

/-- On `H₀(barSSet M; R)`, `simplicialPowerMap (barObj.obj M) k` acts as the identity. -/
@[simp] theorem homologyMap_barPowerMap_zero (M : ModuleCat.{u} ℤ) (k : ℤ) :
    homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) k)
      (ModuleCat.of R R)) 0 = 𝟙 _ := by
  have h1 : simplicialPowerMap (barObj.obj M) k =
      Functor.whiskerRight (barObj.map (k • 𝟙 M)) (CategoryTheory.forget (ModuleCat.{u} ℤ)) := by
    rw [barObj_map_zsmul]
    rfl
  rw [h1]
  have hnat := barH0IsoR_naturality R (k • 𝟙 M)
  exact (cancel_mono (barH0IsoR R M).hom).1 ((Category.id_comp _).trans hnat)

private theorem sum_neg_one_pow_fin_bar (n : ℕ) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) = if Even n then 0 else 1 := by
  induction n with
  | zero => simp [Fin.sum_univ_two]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rcases Nat.even_or_odd k with hk | hk
    · have hk' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hk', pow_add, hk.neg_one_pow]
    · have hk' : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [Nat.not_even_iff_odd.2 hk, hk', pow_add, hk.neg_one_pow]

private theorem d_comp_eqToHom_of_eq {ι : Type*} {c : ComplexShape ι}
    (X : HomologicalComplex (ModuleCat.{u} R) c) {i j₁ j₂ : ι} (hj : j₁ = j₂) :
    X.d i j₁ ≫ eqToHom (congrArg X.X hj) = X.d i j₂ := by
  subst hj
  simp

private theorem eqToHom_comp_d_of_eq {ι : Type*} {c : ComplexShape ι}
    (X : HomologicalComplex (ModuleCat.{u} R) c) {i₁ i₂ j : ι} (hi : i₁ = i₂) :
    eqToHom (congrArg X.X hi) ≫ X.d i₂ j = X.d i₁ j := by
  subst hi
  simp

/-- **Vanishing on the `p = 0` line at page `3`**: `E³_{-2(s+1), s+1} = 0` for every `s : ℕ`. -/
theorem isZero_barBisimplicial_pageThree_zero (S : SimplicialObject (ModuleCat.{u} ℤ)) (s : ℕ) :
    IsZero (((bicomplexRowSS ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj
      (barBisimplicialChains R S))).page 3).X (-(2 * (s + 1 : ℕ) : ℤ), (s + 1 : ℕ))) := by
  let K := (SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj (barBisimplicialChains R S)
  let p2 := (bicomplexRowSS K).page 2
  have hd_val : ∀ t : ℕ,
      (bicomplexRowFirstPageXIso K (-(0 : ℤ) - 2 * (t + 1 : ℕ)) (t + 1) 0 (by omega) ≪≫
          homologyMapIso (barBisimplicialRowIso R S (t + 1)) 0 ≪≫
          barH0IsoR R (S _⦋t + 1⦌)).inv ≫
        (p2.d (-(0 : ℤ) - 2 * (t + 1 : ℕ), (t + 1 : ℕ))
          (-(0 : ℤ) - 2 * (t + 1 : ℕ) + 2, (t + 1 : ℕ) - 1)) ≫
        eqToHom (congrArg p2.X (Prod.ext (by omega) (by omega))) ≫
        (bicomplexRowFirstPageXIso K (-(0 : ℤ) - 2 * t) t 0 (by omega) ≪≫
          homologyMapIso (barBisimplicialRowIso R S t) 0 ≪≫ barH0IsoR R (S _⦋t⦌)).hom =
      ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (0, t + 1) •
        ((if Even t then (0 : ℤ) else 1) • 𝟙 (ModuleCat.of R R)) := by
    intro t
    have hpage :
        (bicomplexRowFirstPageXIso K (-(0 : ℤ) - 2 * (t + 1 : ℕ)) (t + 1) 0 (by omega)).inv ≫
          p2.d (-(0 : ℤ) - 2 * (t + 1 : ℕ), (t + 1 : ℕ))
            (-(0 : ℤ) - 2 * (t + 1 : ℕ) + 2, (t + 1 : ℕ) - 1) ≫
          eqToHom (congrArg p2.X (Prod.ext (by omega) (by omega))) ≫
          (bicomplexRowFirstPageXIso K (-(0 : ℤ) - 2 * t) t 0 (by omega)).hom =
        ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (0, t + 1) •
          homologyMap (rowVertDiff K t) 0 :=
      bicomplexRow_pageTwo_d_eq K 0 t
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hpage, Linear.units_smul_comp, Linear.comp_units_smul, Linear.comp_units_smul]
    congr 1
    rw [homologyMapIso_hom, ← homologyMap_comp_assoc, barBisimplicialRowIso_rowVertDiff]
    have hsum : homologyMap (∑ i : Fin (t + 2), (-1 : ℤ) ^ (i : ℕ) •
        SSet.chainComplexMap
          (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
            barSSet (S _⦋t + 1⦌) ⟶ barSSet (S _⦋t⦌)) (ModuleCat.of R R)) 0 =
        ∑ i : Fin (t + 2), (-1 : ℤ) ^ (i : ℕ) •
          homologyMap (SSet.chainComplexMap
            (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
              barSSet (S _⦋t + 1⦌) ⟶ barSSet (S _⦋t⦌)) (ModuleCat.of R R)) 0 := by
      change (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (down ℕ) 0).map _ = _
      rw [Functor.map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Functor.map_zsmul (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (down ℕ) 0)
    rw [homologyMap_comp_assoc, ← homologyMapIso_hom, Iso.inv_hom_id_assoc, hsum,
      Preadditive.sum_comp, Finset.sum_congr rfl (fun i _ ↦ by
        rw [Preadditive.zsmul_comp, barH0IsoR_naturality R (S.δ i)]),
      ← Finset.sum_smul, Preadditive.comp_zsmul, Iso.inv_hom_id, sum_neg_one_pow_fin_bar]
  have hiso := (bicomplexRowSS K).iso 2 3 (-(2 * (s + 1 : ℕ) : ℤ), (s + 1 : ℕ)) rfl (by omega)
  refine IsZero.of_iso ?_ hiso.symm
  let e2 := bicomplexRowFirstPageXIso K (-(0 : ℤ) - 2 * (s + 2 : ℕ)) (s + 2) 0 (by omega) ≪≫
      homologyMapIso (barBisimplicialRowIso R S (s + 2)) 0 ≪≫ barH0IsoR R (S _⦋s + 2⦌)
  let e1 := bicomplexRowFirstPageXIso K (-(0 : ℤ) - 2 * (s + 1 : ℕ)) (s + 1) 0 (by omega) ≪≫
      homologyMapIso (barBisimplicialRowIso R S (s + 1)) 0 ≪≫ barH0IsoR R (S _⦋s + 1⦌)
  let e0 := bicomplexRowFirstPageXIso K (-(0 : ℤ) - 2 * s) s 0 (by omega) ≪≫
      homologyMapIso (barBisimplicialRowIso R S s) 0 ≪≫ barH0IsoR R (S _⦋s⦌)
  have hMid : (-(2 * (s + 1 : ℕ) : ℤ), ((s + 1 : ℕ) : ℤ)) =
      (-(0 : ℤ) - 2 * (s + 1 : ℕ), ((s + 1 : ℕ) : ℤ)) := Prod.ext (by omega) rfl
  let eMid := eqToIso (congrArg p2.X hMid) ≪≫ e1
  have hscIso : p2.sc (-(2 * (s + 1 : ℕ) : ℤ), (s + 1 : ℕ)) ≅
      ShortComplex.mk
        (ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (0, s + 2) •
          ((if Even (s + 1) then (0 : ℤ) else 1) • 𝟙 (ModuleCat.of R R)))
        (ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (0, s + 1) •
          ((if Even s then (0 : ℤ) else 1) • 𝟙 (ModuleCat.of R R)))
        (by
          rcases Nat.even_or_odd s with hs | hs
          · simp [hs]
          · have hs' : Even (s + 1) := by simpa [Nat.even_add_one] using Nat.not_even_iff_odd.2 hs
            simp [hs']) := by
    have hsc' := p2.isoSc' (-(0 : ℤ) - 2 * (s + 2 : ℕ), (s + 2 : ℕ))
      (-(2 * (s + 1 : ℕ) : ℤ), (s + 1 : ℕ)) (-(0 : ℤ) - 2 * s, s)
      ((ComplexShape.up' ((2 : ℤ), 1 - 2)).prev_eq' (prod_add_eq (by omega) (by omega)))
      ((ComplexShape.up' ((2 : ℤ), 1 - 2)).next_eq' (prod_add_eq (by omega) (by omega)))
    refine hsc' ≪≫ ShortComplex.isoMk e2 eMid e0 ?_ ?_
    · rw [← Iso.eq_inv_comp]
      have h := hd_val (s + 1)
      change _ = e2.inv ≫ p2.d (-(0 : ℤ) - 2 * (s + 2 : ℕ), (s + 2 : ℕ))
          (-(2 * (s + 1 : ℕ) : ℤ), (s + 1 : ℕ)) ≫ eqToHom (congrArg p2.X hMid) ≫ e1.hom
      rw [← Category.assoc (p2.d _ _), d_comp_eqToHom_of_eq R p2 hMid,
        ← d_comp_eqToHom_of_eq R p2
          (j₁ := (-(0 : ℤ) - 2 * ((s + 1 : ℕ) + 1 : ℕ) + 2, ((s + 1 : ℕ) + 1 : ℕ) - 1))
          (j₂ := (-(0 : ℤ) - 2 * (s + 1 : ℕ), ((s + 1 : ℕ) : ℤ)))
          (Prod.ext (by omega) (by omega)), Category.assoc]
      exact h.symm
    · rw [← Iso.eq_inv_comp]
      have h := hd_val s
      change _ = e1.inv ≫ eqToHom (congrArg p2.X hMid.symm) ≫
        p2.d (-(2 * (s + 1 : ℕ) : ℤ), (s + 1 : ℕ)) (-(0 : ℤ) - 2 * s, (s : ℤ)) ≫ e0.hom
      rw [← Category.assoc (eqToHom _), eqToHom_comp_d_of_eq R p2 hMid.symm,
        ← d_comp_eqToHom_of_eq R p2
          (j₁ := (-(0 : ℤ) - 2 * (s + 1 : ℕ) + 2, ((s + 1 : ℕ) : ℤ) - 1))
          (j₂ := (-(0 : ℤ) - 2 * s, (s : ℤ)))
          (Prod.ext (by omega) (by omega)), Category.assoc]
      exact h.symm
  refine (ShortComplex.exact_iff_isZero_homology _).1 ?_
  refine ShortComplex.exact_of_iso hscIso.symm ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  rcases Nat.even_or_odd s with hs | hs
  · have hne : ¬ Even (s + 1) := by simpa [Nat.even_add_one] using hs
    refine ⟨(ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (0, s + 2))⁻¹ • x, ?_⟩
    simp [hne]
  · have hne : ¬ Even s := Nat.not_even_iff_odd.2 hs
    simp only [hne, ↓reduceIte, one_smul, ModuleCat.hom_zsmul, ModuleCat.hom_id,
      LinearMap.smul_apply, LinearMap.id_apply, Units.smul_def] at hx
    have hx0 : x = 0 := by
      have h1 := congrArg (fun y : R ↦
        ((ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (0, s + 1))⁻¹ : ℤˣ) • y) hx
      simpa [Units.smul_def, smul_smul] using h1
    exact ⟨0, by rw [map_zero, hx0]⟩

/-! ### 3. Degree `1` (`p = 1` line) -/

private def bar1Val (M : ModuleCat.{u} ℤ) (v : (barSSet M) _⦋1⦌) : M :=
  (v : Fin 1 → M) 0

private def addHomToIntLinearMap {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [mM : Module ℤ M] [mN : Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by
    obtain rfl : mM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
    obtain rfl : mN = AddCommGroup.toIntModule N := Subsingleton.elim _ _
    exact f.toIntLinearMap.map_smul c x

/-- Natural isomorphism `H₁(barSSet M; R) ≅ R ⊗_ℤ M` for every `ℤ`-module `M` and commutative
ring `R`. -/
def barH1IsoTensor (M : ModuleCat.{u} ℤ) :
    ((barSSet M).chainComplex (ModuleCat.of R R)).homology 1 ≅
      ModuleCat.of R (R ⊗[ℤ] (M : Type u)) := by
  let K := (barSSet M).chainComplex (ModuleCat.of R R)
  have hd10 : K.d 1 0 = 0 := barSSet_chainComplex_d_one_zero R M
  let toT : K.X 1 ⟶ ModuleCat.of R (R ⊗[ℤ] (M : Type u)) :=
    ModuleCat.ofHom
      ((Finsupp.linearCombination R fun v : (barSSet M) _⦋1⦌ ↦
          (1 : R) ⊗ₜ[ℤ] bar1Val M v).comp
        ((barSSet M).chainsLinearEquivFinsupp R 1).toLinearMap)
  have htoT_ι : ∀ (v : (barSSet M) _⦋1⦌) (r : R),
      toT.hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1) v r) =
        r ⊗ₜ[ℤ] bar1Val M v := fun v r ↦ by
    change (Finsupp.linearCombination R _)
      (((barSSet M).chainsLinearEquivFinsupp R 1)
        ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1) v r)) = _
    rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.linearCombination_single,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hd2_toT : K.d 2 1 ≫ toT = 0 := by
    apply ModuleCat.hom_ext
    refine (barSSet M).chainComplex_linearMap_ext fun v r ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    change toT.hom (((barSSet M).ιChainComplex (R := ModuleCat.of R R) v ≫ K.d 2 1) r) = 0
    rw [SSet.ιChainComplex_d, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      even_two, Even.neg_pow, one_pow, ModuleCat.hom_add, ModuleCat.hom_neg, LinearMap.add_apply,
      LinearMap.neg_apply, map_add, map_neg, htoT_ι]
    have h0 : bar1Val M ((barSSet M).δ (0 : Fin 3) v) = (v : Fin 2 → M) 1 :=
      barMap_delta_zero v 0
    have h1 : bar1Val M ((barSSet M).δ (1 : Fin 3) v) = (v : Fin 2 → M) 0 + (v : Fin 2 → M) 1 :=
      (barMap_delta_succ (0 : Fin 2) v 0).trans (by simp [Fin.contractNth])
    have h2 : bar1Val M ((barSSet M).δ (2 : Fin 3) v) = (v : Fin 2 → M) 0 :=
      (barMap_delta_succ (1 : Fin 2) v 0).trans (by simp [Fin.contractNth])
    rw [h0, h1, h2, TensorProduct.tmul_add]
    abel
  let homOp : K.opcycles 1 ⟶ ModuleCat.of R (R ⊗[ℤ] (M : Type u)) :=
    K.descOpcycles toT 2 (by simp) hd2_toT
  let mk1 : M → (barSSet M) _⦋1⦌ := fun m _ ↦ m
  have hadd_op : ∀ (m₁ m₂ : M) (r : R),
      (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1)
        (mk1 (m₁ + m₂)) r) =
      (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1)
        (mk1 m₁) r) +
      (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1)
        (mk1 m₂) r) := by
    intro m₁ m₂ r
    let v2 : (barSSet M) _⦋2⦌ := (Fin.cons m₁ (fun _ : Fin 1 ↦ m₂) : Fin 2 → M)
    have hbd : (K.pOpcycles 1).hom (((barSSet M).ιChainComplex (R := ModuleCat.of R R) v2 ≫
        K.d 2 1) r) = 0 := by
      change ((barSSet M).ιChainComplex (R := ModuleCat.of R R) v2 ≫ (K.d 2 1 ≫
        K.pOpcycles 1)) r = 0
      rw [d_pOpcycles, comp_zero]
      rfl
    rw [SSet.ιChainComplex_d, Fin.sum_univ_three] at hbd
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      even_two, Even.neg_pow, one_pow, ModuleCat.hom_add, ModuleCat.hom_neg, LinearMap.add_apply,
      LinearMap.neg_apply, map_add, map_neg] at hbd
    have h0 : (barSSet M).δ (0 : Fin 3) v2 = mk1 m₂ := by
      funext i
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
      exact barMap_delta_zero v2 0
    have h1 : (barSSet M).δ (1 : Fin 3) v2 = mk1 (m₁ + m₂) := by
      funext i
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
      exact (barMap_delta_succ (0 : Fin 2) v2 0).trans (by simp [Fin.contractNth, v2, mk1])
    have h2 : (barSSet M).δ (2 : Fin 3) v2 = mk1 m₁ := by
      funext i
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
      exact (barMap_delta_succ (1 : Fin 2) v2 0).trans (by simp [Fin.contractNth, v2, mk1])
    rw [h0, h1, h2] at hbd
    have hgoal : (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1)
          (mk1 (m₁ + m₂)) r) -
        ((K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1)
          (mk1 m₁) r) +
        (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1)
          (mk1 m₂) r)) = 0 := by
      have hneg := congrArg Neg.neg hbd
      rw [neg_zero] at hneg
      rw [← hneg]
      abel
    exact sub_eq_zero.1 hgoal
  have hzero_op : ∀ r : R,
      (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1)
        (mk1 0) r) = 0 := fun r ↦ by
    let x := (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1)
      (mk1 0) r)
    have hz : x = x + x := by simpa [x] using hadd_op (0 : M) 0 r
    have hz' : x + 0 = x + x := (add_zero x).trans hz
    exact (add_left_cancel hz').symm
  let bil : R →ₗ[ℤ] (M →ₗ[ℤ] K.opcycles 1) :=
    addHomToIntLinearMap
      { toFun r := addHomToIntLinearMap
          { toFun m := (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R)
              (n := 1) (mk1 m) r)
            map_zero' := hzero_op r
            map_add' m₁ m₂ := hadd_op m₁ m₂ r }
        map_zero' := by
          ext m
          dsimp [addHomToIntLinearMap]
          rw [map_zero ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1) (mk1 m)).hom,
            map_zero]
        map_add' r₁ r₂ := by
          ext m
          dsimp [addHomToIntLinearMap]
          rw [map_add ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1) (mk1 m)).hom,
            map_add] }
  let invLin : (R ⊗[ℤ] (M : Type u)) →ₗ[R] K.opcycles 1 :=
    { toFun := TensorProduct.lift bil
      map_add' := (TensorProduct.lift bil).map_add
      map_smul' c t := by
        simp only [RingHom.id_apply]
        induction t using TensorProduct.inductionOn with
        | tmul r m =>
          rw [TensorProduct.smul_tmul', TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          change (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R)
            (n := 1) (mk1 m) (c • r)) = c • (K.pOpcycles 1).hom ((barSSet M).ιChainComplex
              (R := ModuleCat.of R R) (n := 1) (mk1 m) r)
          rw [map_smul ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1) (mk1 m)).hom,
            map_smul]
        | add u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv] }
  let invOp : ModuleCat.of R (R ⊗[ℤ] (M : Type u)) ⟶ K.opcycles 1 := ModuleCat.ofHom invLin
  let opIso : K.opcycles 1 ≅ ModuleCat.of R (R ⊗[ℤ] (M : Type u)) :=
    { hom := homOp
      inv := invOp
      hom_inv_id := by
        apply (cancel_epi (K.pOpcycles 1)).1
        rw [Category.comp_id, ← Category.assoc, p_descOpcycles]
        apply ModuleCat.hom_ext
        refine (barSSet M).chainComplex_linearMap_ext fun v r ↦ ?_
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, htoT_ι]
        change TensorProduct.lift bil (r ⊗ₜ[ℤ] bar1Val M v) = _
        rw [TensorProduct.lift.tmul]
        have hv : mk1 (bar1Val M v) = v := by
          funext i
          obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
          rfl
        change (K.pOpcycles 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := 1)
          (mk1 (bar1Val M v)) r) = _
        rw [hv]
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul r m =>
          simp only [ModuleCat.hom_id, LinearMap.id_apply]
          change homOp.hom (TensorProduct.lift bil (r ⊗ₜ[ℤ] m)) = r ⊗ₜ[ℤ] m
          rw [TensorProduct.lift.tmul]
          change (K.pOpcycles 1 ≫ homOp).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R)
            (n := 1) (mk1 m) r) = r ⊗ₜ[ℤ] m
          rw [p_descOpcycles, htoT_ι]
          rfl
        | add u v hu hv => simp only [map_add, hu, hv] }
  exact K.isoHomologyι 1 0 (by simp) hd10 ≪≫ opIso

theorem barH1IsoTensor_naturality {M N : ModuleCat.{u} ℤ} (φ : M ⟶ N) :
    homologyMap (SSet.chainComplexMap
        (Functor.whiskerRight (barObj.map φ) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
          barSSet M ⟶ barSSet N) (ModuleCat.of R R)) 1 ≫ (barH1IsoTensor R N).hom =
      (barH1IsoTensor R M).hom ≫ ModuleCat.ofHom (φ.hom.baseChange R) := by
  let KM := (barSSet M).chainComplex (ModuleCat.of R R)
  let KN := (barSSet N).chainComplex (ModuleCat.of R R)
  let f := SSet.chainComplexMap
    (Functor.whiskerRight (barObj.map φ) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
      barSSet M ⟶ barSSet N) (ModuleCat.of R R)
  have hι : (KM.isoHomologyι 1 0 (by simp) (barSSet_chainComplex_d_one_zero R M)).inv ≫
      homologyMap f 1 ≫
        (KN.isoHomologyι 1 0 (by simp) (barSSet_chainComplex_d_one_zero R N)).hom =
      opcyclesMap f 1 := by
    rw [Iso.inv_comp_eq]
    exact homologyι_naturality f 1
  apply (cancel_epi (KM.pOpcycles 1 ≫
    (KM.isoHomologyι 1 0 (by simp) (barSSet_chainComplex_d_one_zero R M)).inv)).1
  simp only [barH1IsoTensor, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hι, p_opcyclesMap_assoc, Iso.inv_hom_id_assoc, p_descOpcycles,
    p_descOpcycles_assoc]
  apply ModuleCat.hom_ext
  refine (barSSet M).chainComplex_linearMap_ext fun v r ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [show (f.f 1).hom ((barSSet M).ιChainComplex (R := ModuleCat.of R R) v r) =
      (barSSet N).ιChainComplex (R := ModuleCat.of R R)
        (((Functor.whiskerRight (barObj.map φ) (CategoryTheory.forget (ModuleCat.{u} ℤ))).app
          (op ⦋1⦌)) v) r from
    congrArg (fun g : ModuleCat.of R R ⟶ _ ↦ g.hom r)
      (SSet.ι_chainComplexMap_f _ _ _ (ModuleCat.of R R) v)]
  simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, SSet.chainsLinearEquivFinsupp_ιChainComplex,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.baseChange_tmul]
  rfl

private theorem barBisimplicial_pageTwo_one_d_eq (S : SimplicialObject (ModuleCat.{u} ℤ)) (t : ℕ) :
    let K := (SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj (barBisimplicialChains R S)
    let p2 := (bicomplexRowSS K).page 2
    let CS := (alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj S
    (bicomplexRowFirstPageXIso K (-(1 : ℤ) - 2 * (t + 1 : ℕ)) (t + 1) 1 (by omega) ≪≫
        homologyMapIso (barBisimplicialRowIso R S (t + 1)) 1 ≪≫
        barH1IsoTensor R (S _⦋t + 1⦌)).inv ≫
      (p2.d (-(1 : ℤ) - 2 * (t + 1 : ℕ), (t + 1 : ℕ))
        (-(1 : ℤ) - 2 * (t + 1 : ℕ) + 2, (t + 1 : ℕ) - 1)) ≫
      eqToHom (congrArg p2.X (Prod.ext (by omega) (by omega))) ≫
      (bicomplexRowFirstPageXIso K (-(1 : ℤ) - 2 * t) t 1 (by omega) ≪≫
        homologyMapIso (barBisimplicialRowIso R S t) 1 ≪≫ barH1IsoTensor R (S _⦋t⦌)).hom =
    ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (1, t + 1) •
      ModuleCat.ofHom ((CS.d (t + 1) t).hom.baseChange R) := by
  intro K p2 CS
  have hpage :
      (bicomplexRowFirstPageXIso K (-(1 : ℤ) - 2 * (t + 1 : ℕ)) (t + 1) 1 (by omega)).inv ≫
        p2.d (-(1 : ℤ) - 2 * (t + 1 : ℕ), (t + 1 : ℕ))
          (-(1 : ℤ) - 2 * (t + 1 : ℕ) + 2, (t + 1 : ℕ) - 1) ≫
        eqToHom (congrArg p2.X (Prod.ext (by omega) (by omega))) ≫
        (bicomplexRowFirstPageXIso K (-(1 : ℤ) - 2 * t) t 1 (by omega)).hom =
      ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (1, t + 1) •
        homologyMap (rowVertDiff K t) 1 :=
    bicomplexRow_pageTwo_d_eq K 1 t
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hpage, Linear.units_smul_comp, Linear.comp_units_smul, Linear.comp_units_smul]
  congr 1
  rw [homologyMapIso_hom, ← homologyMap_comp_assoc, barBisimplicialRowIso_rowVertDiff]
  have hsum : homologyMap (∑ i : Fin (t + 2), (-1 : ℤ) ^ (i : ℕ) •
      SSet.chainComplexMap
        (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
          barSSet (S _⦋t + 1⦌) ⟶ barSSet (S _⦋t⦌)) (ModuleCat.of R R)) 1 =
      ∑ i : Fin (t + 2), (-1 : ℤ) ^ (i : ℕ) •
        homologyMap (SSet.chainComplexMap
          (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{u} ℤ)) :
            barSSet (S _⦋t + 1⦌) ⟶ barSSet (S _⦋t⦌)) (ModuleCat.of R R)) 1 := by
    change (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (down ℕ) 1).map _ = _
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Functor.map_zsmul (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (down ℕ) 1)
  rw [homologyMap_comp_assoc, ← homologyMapIso_hom, Iso.inv_hom_id_assoc, hsum,
    Preadditive.sum_comp, Finset.sum_congr rfl (fun i _ ↦ by
      rw [Preadditive.zsmul_comp, barH1IsoTensor_naturality R (S.δ i)]),
    Preadditive.comp_sum]
  have hinv : ∀ i : Fin (t + 2),
      (barH1IsoTensor R (S _⦋t + 1⦌)).inv ≫
        ((-1 : ℤ) ^ (i : ℕ) • ((barH1IsoTensor R (S _⦋t + 1⦌)).hom ≫
          ModuleCat.ofHom ((S.δ i).hom.baseChange R))) =
        (-1 : ℤ) ^ (i : ℕ) • ModuleCat.ofHom ((S.δ i).hom.baseChange R) := fun i ↦ by
    rw [Preadditive.comp_zsmul, Iso.inv_hom_id_assoc]
  rw [Finset.sum_congr rfl (fun i _ ↦ hinv i)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, ModuleCat.hom_ofHom, CS,
      alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (map_zsmul (TensorProduct.mk ℤ R _ r) ((-1 : ℤ) ^ (i : ℕ)) ((S.δ i).hom m)).symm
  | add u v hu hv => simp only [map_add, hu, hv]

/-- **Vanishing on the `p = 1` line at page `3`**: when `R` is `ℤ`-flat and `H_{s+1}(C_•(S)) = 0`,
we have `E³_{-1-2(s+1), s+1} = 0` for `doubleComplex (barBisimplicialChains R S)`. -/
theorem isZero_barBisimplicial_pageThree_one [Module.Flat ℤ R]
    (S : SimplicialObject (ModuleCat.{u} ℤ)) (s : ℕ)
    (hS : IsZero (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj S).homology (s + 1))) :
    IsZero (((bicomplexRowSS ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj
      (barBisimplicialChains R S))).page 3).X (-(1 : ℤ) - 2 * (s + 1 : ℕ), (s + 1 : ℕ))) := by
  let K := (SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj (barBisimplicialChains R S)
  let CS := (alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj S
  let p2 := (bicomplexRowSS K).page 2
  have hiso := (bicomplexRowSS K).iso 2 3 (-(1 : ℤ) - 2 * (s + 1 : ℕ), (s + 1 : ℕ)) rfl (by omega)
  refine IsZero.of_iso ?_ hiso.symm
  have hexCS : Function.Exact (CS.d (s + 2) (s + 1)).hom (CS.d (s + 1) s).hom := by
    have hexSC : (CS.sc' (s + 2) (s + 1) s).Exact :=
      (ShortComplex.exact_iff_isZero_homology _).2
        (hS.of_iso (CS.homologyIsoSc' (s + 2) (s + 1) s (by simp) (by simp)).symm)
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hexSC
  have hexR : Function.Exact ((CS.d (s + 2) (s + 1)).hom.baseChange R)
      ((CS.d (s + 1) s).hom.baseChange R) := by
    simpa [LinearMap.baseChange_eq_lTensor] using Module.Flat.lTensor_exact R hexCS
  let e2 := bicomplexRowFirstPageXIso K (-(1 : ℤ) - 2 * (s + 2 : ℕ)) (s + 2) 1 (by omega) ≪≫
      homologyMapIso (barBisimplicialRowIso R S (s + 2)) 1 ≪≫ barH1IsoTensor R (S _⦋s + 2⦌)
  let e1 := bicomplexRowFirstPageXIso K (-(1 : ℤ) - 2 * (s + 1 : ℕ)) (s + 1) 1 (by omega) ≪≫
      homologyMapIso (barBisimplicialRowIso R S (s + 1)) 1 ≪≫ barH1IsoTensor R (S _⦋s + 1⦌)
  let e0 := bicomplexRowFirstPageXIso K (-(1 : ℤ) - 2 * s) s 1 (by omega) ≪≫
      homologyMapIso (barBisimplicialRowIso R S s) 1 ≪≫ barH1IsoTensor R (S _⦋s⦌)
  have hcomp0 :
      (ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (1, s + 2) •
        ModuleCat.ofHom ((CS.d (s + 2) (s + 1)).hom.baseChange R)) ≫
      (ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (1, s + 1) •
        ModuleCat.ofHom ((CS.d (s + 1) s).hom.baseChange R)) = 0 := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul]
    have h0 : ModuleCat.ofHom ((CS.d (s + 2) (s + 1)).hom.baseChange R) ≫
        ModuleCat.ofHom ((CS.d (s + 1) s).hom.baseChange R) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact hexR.apply_apply_eq_zero x
    rw [h0, smul_zero, smul_zero]
  have hscIso : p2.sc (-(1 : ℤ) - 2 * (s + 1 : ℕ), (s + 1 : ℕ)) ≅
      ShortComplex.mk
        (ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (1, s + 2) •
          ModuleCat.ofHom ((CS.d (s + 2) (s + 1)).hom.baseChange R))
        (ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (1, s + 1) •
          ModuleCat.ofHom ((CS.d (s + 1) s).hom.baseChange R))
        hcomp0 := by
    have hsc' := p2.isoSc' (-(1 : ℤ) - 2 * (s + 2 : ℕ), (s + 2 : ℕ))
      (-(1 : ℤ) - 2 * (s + 1 : ℕ), (s + 1 : ℕ)) (-(1 : ℤ) - 2 * s, s)
      ((ComplexShape.up' ((2 : ℤ), 1 - 2)).prev_eq' (prod_add_eq (by omega) (by omega)))
      ((ComplexShape.up' ((2 : ℤ), 1 - 2)).next_eq' (prod_add_eq (by omega) (by omega)))
    refine hsc' ≪≫ ShortComplex.isoMk e2 e1 e0 ?_ ?_
    · rw [← Iso.eq_inv_comp]
      have h := barBisimplicial_pageTwo_one_d_eq R S (s + 1)
      dsimp only at h
      change _ = e2.inv ≫
        p2.d (-(1 : ℤ) - 2 * (s + 2 : ℕ), (s + 2 : ℕ))
          (-(1 : ℤ) - 2 * (s + 1 : ℕ), (s + 1 : ℕ)) ≫ e1.hom
      rw [← d_comp_eqToHom_of_eq R p2
        (j₁ := (-(1 : ℤ) - 2 * ((s + 1 : ℕ) + 1 : ℕ) + 2, ((s + 1 : ℕ) + 1 : ℕ) - 1))
        (j₂ := (-(1 : ℤ) - 2 * (s + 1 : ℕ), ((s + 1 : ℕ) : ℤ)))
        (Prod.ext (by omega) (by omega)), Category.assoc]
      exact h.symm
    · rw [← Iso.eq_inv_comp]
      have h := barBisimplicial_pageTwo_one_d_eq R S s
      dsimp only at h
      change _ = e1.inv ≫
        p2.d (-(1 : ℤ) - 2 * (s + 1 : ℕ), (s + 1 : ℕ)) (-(1 : ℤ) - 2 * s, (s : ℤ)) ≫ e0.hom
      rw [← d_comp_eqToHom_of_eq R p2
        (j₁ := (-(1 : ℤ) - 2 * (s + 1 : ℕ) + 2, ((s + 1 : ℕ) : ℤ) - 1))
        (j₂ := (-(1 : ℤ) - 2 * s, (s : ℤ)))
        (Prod.ext (by omega) (by omega)), Category.assoc]
      exact h.symm
  refine (ShortComplex.exact_iff_isZero_homology _).1 ?_
  refine ShortComplex.exact_of_iso hscIso.symm ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : ((CS.d (s + 1) s).hom.baseChange R) x = 0 := by
    have h1 := congrArg (fun y : _ ↦
      ((ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (1, s + 1))⁻¹ : ℤˣ) • y) hx
    simpa [Units.smul_def, smul_smul] using h1
  obtain ⟨y, hy⟩ := (hexR x).1 hx'
  refine ⟨((ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (1, s + 2))⁻¹ : ℤˣ) • y, ?_⟩
  simp only [Units.smul_def, ModuleCat.hom_zsmul, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    map_zsmul, hy, smul_smul]
  norm_cast
  simp

/-- When `C_•(S)` has zero differentials `d 2 1 = 0` and `d 1 0 = 0`, we have
`E³_{-3, 1} ≅ R ⊗_ℤ (S _⦋1⦌)` for `doubleComplex (barBisimplicialChains R S)`. -/
def barBisimplicialPageThreeOneOneIso (S : SimplicialObject (ModuleCat.{u} ℤ))
    (hd2 : ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj S).d 2 1 = 0)
    (hd1 : ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj S).d 1 0 = 0) :
    (((bicomplexRowSS ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj
      (barBisimplicialChains R S))).page 3).X (-3, 1)) ≅
      ModuleCat.of R (R ⊗[ℤ] ((S _⦋1⦌) : Type u)) := by
  let K := (SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj (barBisimplicialChains R S)
  let p2 := (bicomplexRowSS K).page 2
  have hd_zero : ∀ t : ℕ, ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj S).d (t + 1) t = 0 →
      p2.d (-(1 : ℤ) - 2 * (t + 1 : ℕ), (t + 1 : ℕ))
        (-(1 : ℤ) - 2 * (t + 1 : ℕ) + 2, (t + 1 : ℕ) - 1) = 0 := by
    intro t hdt
    have h := barBisimplicial_pageTwo_one_d_eq R S t
    dsimp only at h
    rw [hdt] at h
    have h0 : ModuleCat.ofHom ((0 : S _⦋t + 1⦌ ⟶ S _⦋t⦌).hom.baseChange R) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul r m => simp
      | add u v hu hv => simp only [map_add, hu, hv, ModuleCat.hom_zero, LinearMap.zero_apply,
          add_zero]
    rw [h0, smul_zero] at h
    let eL := bicomplexRowFirstPageXIso K (-(1 : ℤ) - 2 * (t + 1 : ℕ)) (t + 1) 1 (by omega) ≪≫
      homologyMapIso (barBisimplicialRowIso R S (t + 1)) 1 ≪≫ barH1IsoTensor R (S _⦋t + 1⦌)
    let eR := eqToIso (congrArg p2.X
        (show (-(1 : ℤ) - 2 * (t + 1 : ℕ) + 2, ((t + 1 : ℕ) : ℤ) - 1) =
          (-(1 : ℤ) - 2 * t, (t : ℤ)) from Prod.ext (by omega) (by omega))) ≪≫
      bicomplexRowFirstPageXIso K (-(1 : ℤ) - 2 * t) t 1 (by omega) ≪≫
      homologyMapIso (barBisimplicialRowIso R S t) 1 ≪≫ barH1IsoTensor R (S _⦋t⦌)
    have h' : eL.inv ≫ p2.d (-(1 : ℤ) - 2 * (t + 1 : ℕ), (t + 1 : ℕ))
        (-(1 : ℤ) - 2 * (t + 1 : ℕ) + 2, (t + 1 : ℕ) - 1) ≫ eR.hom = 0 := by
      simpa [eL, eR, K, p2] using h
    have h1 : p2.d (-(1 : ℤ) - 2 * (t + 1 : ℕ), (t + 1 : ℕ))
        (-(1 : ℤ) - 2 * (t + 1 : ℕ) + 2, (t + 1 : ℕ) - 1) ≫ eR.hom = 0 :=
      (cancel_epi eL.inv).1 (h'.trans (comp_zero).symm)
    exact (cancel_mono eR.hom).1 (h1.trans (zero_comp).symm)
  have h1 : p2.d (-5, 2) (-3, 1) = 0 := by simpa using hd_zero 1 hd2
  have h2 : p2.d (-3, 1) (-1, 0) = 0 := by simpa using hd_zero 0 hd1
  exact ((bicomplexRowSS K).iso 2 3 (-3, 1) rfl (by omega)).symm ≪≫
    (p2.homologyIsoSc' (-5, 2) (-3, 1) (-1, 0)
      ((ComplexShape.up' ((2 : ℤ), 1 - 2)).prev_eq' (by rfl))
      ((ComplexShape.up' ((2 : ℤ), 1 - 2)).next_eq' (by rfl))) ≪≫
    (ShortComplex.HomologyData.ofZeros (p2.sc' (-5, 2) (-3, 1) (-1, 0)) h1 h2).left.homologyIso ≪≫
    bicomplexRowFirstPageXIso K (-3) 1 1 (by omega) ≪≫
    homologyMapIso (barBisimplicialRowIso R S 1) 1 ≪≫
    barH1IsoTensor R (S _⦋1⦌)

/-- The `1`-st power map acts as the identity on `H_p(barSSet M; R)`. -/
theorem barPowerHomologyMap_one (M : ModuleCat.{u} ℤ) (p : ℕ) :
    homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) 1)
      (ModuleCat.of R R)) p = 𝟙 _ := by
  rw [simplicialPowerMap_one]
  change (homologyFunctor (ModuleCat.{u} R) (down ℕ) p).map
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map (𝟙 _)) = 𝟙 _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- Multiplicativity of the power map on `H_p(barSSet M; R)`. -/
theorem barPowerHomologyMap_mul (M : ModuleCat.{u} ℤ) (k l : ℤ) (p : ℕ) :
    homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) (k * l))
      (ModuleCat.of R R)) p =
      homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) l)
        (ModuleCat.of R R)) p ≫
      homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) k)
        (ModuleCat.of R R)) p := by
  rw [simplicialPowerMap_mul]
  change (homologyFunctor (ModuleCat.{u} R) (down ℕ) p).map
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map (_ ≫ _)) = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- `HomologicalComplex₂.total.map` preserves `R`-linear combinations of bicomplex morphisms. -/
theorem total_map_sum_smul {R' : Type u} [CommRing R'] {ι : Type*} (s : Finset ι)
    {K L : HomologicalComplex₂ (ModuleCat.{u} R') (down ℕ) (down ℕ)}
    (c : ι → R') (f : ι → (K ⟶ L)) :
    HomologicalComplex₂.total.map (∑ i ∈ s, c i • f i) (down ℕ) =
      ∑ i ∈ s, c i • HomologicalComplex₂.total.map (f i) (down ℕ) := by
  ext n : 1
  refine HomologicalComplex₂.total.hom_ext _ fun a b hab ↦ ?_
  have hL : (∑ i ∈ s, c i • HomologicalComplex₂.total.map (f i) (down ℕ)).f n =
      ∑ i ∈ s, c i • (HomologicalComplex₂.total.map (f i) (down ℕ)).f n := by
    change (eval (ModuleCat.{u} R') (down ℕ) n).map _ = _
    rw [Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  have hR : ((∑ i ∈ s, c i • f i).f a).f b = ∑ i ∈ s, c i • ((f i).f a).f b := by
    have h1 : (∑ i ∈ s, c i • f i).f a = ∑ i ∈ s, c i • (f i).f a := by
      change (eval _ (down ℕ) a).map _ = _
      rw [Functor.map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    rw [h1]
    change (eval (ModuleCat.{u} R') (down ℕ) b).map _ = _
    rw [Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [HomologicalComplex₂.ιTotal_map, hL, hR, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Linear.comp_smul, Linear.smul_comp, HomologicalComplex₂.ιTotal_map]

/-- The differential `d 2 1` of the alternating face map complex of `barObj.obj M` vanishes. -/
theorem barObj_d_two_one_zero (M : ModuleCat.{u} ℤ) :
    ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barObj.obj M)).d 2 1 = 0 := by
  let K := (alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barObj.obj M)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext i
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
  have hsum : (K.d 2 1).hom v =
      ((barObj.obj M).δ (0 : Fin 3)).hom v - ((barObj.obj M).δ (1 : Fin 3)).hom v +
        ((barObj.obj M).δ (2 : Fin 3)).hom v := by
    simp [K, AlternatingFaceMapComplex.objD, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]
  have h0 : ((barObj.obj M).δ (0 : Fin 3)).hom v 0 = v 1 := barMap_delta_zero v 0
  have h1 : ((barObj.obj M).δ (1 : Fin 3)).hom v 0 = v 0 + v 1 :=
    (barMap_delta_succ (0 : Fin 2) v 0).trans (by simp [Fin.contractNth])
  have h2 : ((barObj.obj M).δ (2 : Fin 3)).hom v 0 = v 0 :=
    (barMap_delta_succ (1 : Fin 2) v 0).trans (by simp [Fin.contractNth])
  rw [hsum]
  change ((barObj.obj M).δ (0 : Fin 3)).hom v 0 - ((barObj.obj M).δ (1 : Fin 3)).hom v 0 +
    ((barObj.obj M).δ (2 : Fin 3)).hom v 0 = 0
  rw [h0, h1, h2]
  abel

/-- The differential `d 1 0` of the alternating face map complex of `barObj.obj M` vanishes. -/
theorem barObj_d_one_zero_zero (M : ModuleCat.{u} ℤ) :
    ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barObj.obj M)).d 1 0 = 0 := by
  have : Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barObj.obj M)).X 0) :=
    instSubsingletonBarObjZero M
  exact (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
