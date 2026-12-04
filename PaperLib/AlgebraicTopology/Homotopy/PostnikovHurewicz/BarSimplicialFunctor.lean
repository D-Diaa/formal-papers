/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# The Simplicial Bar Functor on Abelian Groups

This module constructs the simplicial bar functor
`barObj : ModuleCat ℤ ⥤ SimplicialObject (ModuleCat ℤ)` sending a `ℤ`-module `M` to the simplicial
abelian group `[p] ↦ (Fin p → M)`, together with its contractible total space `barTotalObj` and
canonical chain isomorphism with inhomogeneous group-homology chains.

## Main definitions

* `barObj`: simplicial bar functor `M ↦ ([p] ↦ M^p)`.
* `barChainsIsoInhomogeneousChains`: natural chain
  isomorphism identifying the `R`-chains of `barObj.obj M` with `groupHomology.inhomogeneousChains`
  of `Multiplicative M`.
* `barTotalObj`: contractible simplicial bar complex
  `E(M)_p = (Fin (p + 1) → M)`, with short exact sequence `const(M) ⟶ E(M) ⟶ barObj(M)`.
* `homologyOneBarObjIso`: canonical isomorphism
  `H_1(C_•(barObj.obj M)) ≅ M`.

## Main results

* `barChainsIsoInhomogeneousChains_homology_zpow`:
  `barChainsIsoInhomogeneousChains` intertwines `simplicialPowerMap (barObj.obj M) k` with
  `groupHomologyZpowMap R (Multiplicative M) k p`.
* `isZero_homology_barObj`: the alternating face map
  homology of `barObj.obj M` vanishes in every degree `p ≠ 1`.

## References

* S. Mac Lane, *Homology*, Grundlehren der mathematischen Wissenschaften **114**, Springer, 1963,
  Chapter IV.
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, 2009, Chapter III.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology HomologicalComplex
open scoped Simplicial

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarSimplicialFunctor

/-! ### 1. The simplicial bar functor `barObj` -/

/-- Cumulative prefix sum `cumSum v k = ∑_{j < k} v_j` for `v : Fin p → M` and `k : Fin (p + 1)`. -/
def cumSum {M : Type u} [AddCommGroup M] {p : ℕ} (v : Fin p → M) (k : Fin (p + 1)) : M :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.castSucc < k), v j

private theorem cumSum_zero {M : Type u} [AddCommGroup M] {p : ℕ} (v : Fin p → M) :
    cumSum v 0 = 0 := by
  unfold cumSum
  have hempty : Finset.univ.filter (fun j : Fin p ↦ j.castSucc < (0 : Fin (p + 1))) = ∅ := by
    ext j
    simp
  rw [hempty, Finset.sum_empty]

private theorem cumSum_succ {M : Type u} [AddCommGroup M] {p : ℕ} (v : Fin p → M) (k : Fin p) :
    cumSum v k.succ = v k + cumSum v k.castSucc := by
  unfold cumSum
  have hfilt : Finset.univ.filter (fun j : Fin p ↦ j.castSucc < k.succ) =
      insert k (Finset.univ.filter (fun j : Fin p ↦ j.castSucc < k.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · omega
      · omega
  have hnot : k ∉ Finset.univ.filter (fun j : Fin p ↦ j.castSucc < k.castSucc) := by
    simp
  rw [hfilt, Finset.sum_insert hnot]

private theorem cumSum_succ_sub {M : Type u} [AddCommGroup M] {p : ℕ} (v : Fin p → M) (k : Fin p) :
    cumSum v k.succ - cumSum v k.castSucc = v k := by
  rw [cumSum_succ, add_sub_cancel_right]

private theorem cumSum_add {M : Type u} [AddCommGroup M] {p : ℕ} (u v : Fin p → M)
    (k : Fin (p + 1)) : cumSum (u + v) k = cumSum u k + cumSum v k := by
  simp [cumSum, Finset.sum_add_distrib]

private theorem cumSum_smul {M : Type u} [AddCommGroup M] {p : ℕ} (c : ℤ) (v : Fin p → M)
    (k : Fin (p + 1)) : cumSum (c • v) k = c • cumSum v k := by
  simp [cumSum, Finset.smul_sum]

private theorem cumSum_map {M N : Type u} [AddCommGroup M] [AddCommGroup N] (φ : M →ₗ[ℤ] N)
    {p : ℕ} (v : Fin p → M) (k : Fin (p + 1)) :
    cumSum (fun i ↦ φ (v i)) k = φ (cumSum v k) := by
  simp [cumSum, map_sum]

/-- Simplicial structure map `(Fin p → M) →ₗ[ℤ] (Fin q → M)` induced by `α : ⦋q⦌ ⟶ ⦋p⦌`. -/
def barMap {M : Type u} [AddCommGroup M] {p q : ℕ} (α : ⦋q⦌ ⟶ ⦋p⦌) :
    (Fin p → M) →ₗ[ℤ] (Fin q → M) where
  toFun v i := cumSum v (α.toOrderHom i.succ) - cumSum v (α.toOrderHom i.castSucc)
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, cumSum_add]
    abel
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, cumSum_smul, RingHom.id_apply, smul_sub]

private theorem cumSum_barMap {M : Type u} [AddCommGroup M] {p q : ℕ} (α : ⦋q⦌ ⟶ ⦋p⦌)
    (v : Fin p → M) (k : Fin (q + 1)) :
    cumSum (barMap (M := M) α v) k = cumSum v (α.toOrderHom k) - cumSum v (α.toOrderHom 0) := by
  induction k using Fin.induction with
  | zero => rw [cumSum_zero, sub_self]
  | succ j ih =>
    rw [cumSum_succ, ih]
    change (cumSum v (α.toOrderHom j.succ) - cumSum v (α.toOrderHom j.castSucc)) +
      (cumSum v (α.toOrderHom j.castSucc) - cumSum v (α.toOrderHom 0)) = _
    abel

private theorem barMap_id {M : Type u} [AddCommGroup M] (p : ℕ) :
    barMap (M := M) (𝟙 ⦋p⦌) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  exact cumSum_succ_sub v i

private theorem barMap_comp {M : Type u} [AddCommGroup M] {p q r : ℕ}
    (α : ⦋r⦌ ⟶ ⦋q⦌) (β : ⦋q⦌ ⟶ ⦋p⦌) :
    barMap (M := M) (α ≫ β) = (barMap (M := M) α).comp (barMap (M := M) β) := by
  apply LinearMap.ext
  intro v
  funext i
  change cumSum v (β.toOrderHom (α.toOrderHom i.succ)) -
      cumSum v (β.toOrderHom (α.toOrderHom i.castSucc)) =
    cumSum (barMap (M := M) β v) (α.toOrderHom i.succ) -
      cumSum (barMap (M := M) β v) (α.toOrderHom i.castSucc)
  rw [cumSum_barMap, cumSum_barMap]
  abel

@[simp]
theorem barMap_delta_zero {M : Type u} [AddCommGroup M] {p : ℕ} (v : Fin (p + 1) → M) (i : Fin p) :
    barMap (M := M) (SimplexCategory.δ (0 : Fin (p + 2))) v i = v i.succ := by
  change cumSum v ((0 : Fin (p + 2)).succAbove i.succ) -
    cumSum v ((0 : Fin (p + 2)).succAbove i.castSucc) = v i.succ
  simp only [Fin.succAbove_zero]
  have h : i.castSucc.succ = i.succ.castSucc := by
    ext
    simp
  rw [h, cumSum_succ_sub]

theorem barMap_delta_succ {M : Type u} [AddCommGroup M] {p : ℕ} (j : Fin (p + 1))
    (v : Fin (p + 1) → M) (i : Fin p) :
    barMap (M := M) (SimplexCategory.δ j.succ) v i = Fin.contractNth j (· + ·) v i := by
  change cumSum v (j.succ.succAbove i.succ) - cumSum v (j.succ.succAbove i.castSucc) = _
  rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
  · rw [Fin.contractNth_apply_of_lt j _ v i hlt]
    have h1 : i.succ.castSucc < j.succ := Fin.lt_def.2 (by
      simp
      omega)
    have h2 : i.castSucc.castSucc < j.succ := Fin.lt_def.2 (by
      simp
      omega)
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    have h3 : i.succ.castSucc = i.castSucc.succ := by
      ext
      simp
    rw [h3, cumSum_succ_sub]
  · rw [Fin.contractNth_apply_of_eq j _ v i heq]
    have h1 : j.succ ≤ i.succ.castSucc := Fin.le_def.2 (by
      simp
      omega)
    have h2 : i.castSucc.castSucc < j.succ := Fin.lt_def.2 (by
      simp
      omega)
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    have h3 : i.succ.castSucc = i.castSucc.succ := by
      ext
      simp
    rw [cumSum_succ, h3, cumSum_succ]
    abel
  · rw [Fin.contractNth_apply_of_gt j _ v i hgt]
    have h1 : j.succ ≤ i.succ.castSucc := Fin.le_def.2 (by
      simp
      omega)
    have h2 : j.succ ≤ i.castSucc.castSucc := Fin.le_def.2 (by
      simp
      omega)
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
    have h3 : i.castSucc.succ = i.succ.castSucc := by
      ext
      simp
    rw [h3, cumSum_succ_sub]

/-- The simplicial bar functor `barObj : ModuleCat ℤ ⥤ SimplicialObject (ModuleCat ℤ)` sending `M`
to the simplicial `ℤ`-module `[p] ↦ (Fin p → M)`. -/
@[expose] def barObj : ModuleCat.{u} ℤ ⥤ SimplicialObject (ModuleCat.{u} ℤ) where
  obj M :=
    { obj n := ModuleCat.of ℤ (Fin n.unop.len → M)
      map f := ModuleCat.ofHom (barMap (M := M) f.unop)
      map_id n := by exact ModuleCat.hom_ext (barMap_id n.unop.len)
      map_comp f g := by exact ModuleCat.hom_ext (barMap_comp g.unop f.unop) }
  map {M N} φ :=
    { app n := ModuleCat.ofHom
        { toFun v i := φ.hom (v i)
          map_add' _ _ := by
            funext i
            exact map_add φ.hom _ _
          map_smul' c v := by
            funext i
            exact map_zsmul φ.hom c (v i) }
      naturality n m f := by
        refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ funext fun i ↦ ?_)
        change φ.hom (cumSum v _ - cumSum v _) =
          cumSum (fun j ↦ φ.hom (v j)) _ - cumSum (fun j ↦ φ.hom (v j)) _
        simp only [cumSum, map_sub, map_sum] }
  map_id M := by
    ext n : 2
    apply LinearMap.ext
    intro v
    rfl
  map_comp f g := by
    ext n : 2
    apply LinearMap.ext
    intro v
    rfl

theorem barObj_obj_X (M : ModuleCat.{u} ℤ) (p : ℕ) :
    (barObj.obj M) _⦋p⦌ = ModuleCat.of ℤ (Fin p → M) := by
  exact rfl

instance instSubsingletonBarObjZero (M : ModuleCat.{u} ℤ) :
    Subsingleton ((barObj.obj M) _⦋0⦌) :=
  inferInstanceAs (Subsingleton (Fin 0 → M))

@[simp]
theorem barObj_map_zsmul (M : ModuleCat.{u} ℤ) (k : ℤ) :
    barObj.map (k • 𝟙 M) = k • 𝟙 (barObj.obj M) := by
  ext n : 2
  apply LinearMap.ext
  intro v
  funext i
  rfl

/-! ### 2. Identification of `R`-chains of `barObj` with inhomogeneous group-homology chains -/

/-- The underlying simplicial set of `barObj.obj M`. -/
abbrev barSSet (M : ModuleCat.{u} ℤ) : SSet.{u} :=
  barObj.obj M ⋙ forget (ModuleCat.{u} ℤ)

/-- Degreewise linear equivalence between `R`-chains on `barObj.obj M` and inhomogeneous
group-homology chains of `Multiplicative M`. -/
private def barChainsDegreeIso (R : Type u) [CommRing R] (M : ModuleCat.{u} ℤ) (p : ℕ) :
    (((barSSet M).chainComplex (ModuleCat.of R R)).X p) ≅
      (groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative M) R)).X p :=
  let e₁ : ((barSSet M).chainComplex (ModuleCat.of R R)).X p ≃ₗ[R] ((barSSet M) _⦋p⦌ →₀ R) :=
    (barSSet M).chainsLinearEquivFinsupp R p
  let e₂ : ((barSSet M) _⦋p⦌ →₀ R) ≃ₗ[R] ((Fin p → Multiplicative M) →₀ R) :=
    Finsupp.domLCongr (R := R) (Equiv.piCongrRight fun _ : Fin p ↦ Multiplicative.ofAdd)
  (e₁ ≪≫ₗ e₂).toModuleIso

private theorem barChainsDegreeIso_hom_iota (R : Type u) [CommRing R] (M : ModuleCat.{u} ℤ)
    (p : ℕ) (v : (barSSet M) _⦋p⦌) (r : R) :
    (barChainsDegreeIso R M p).hom.hom
        ((barSSet M).ιChainComplex (R := ModuleCat.of R R) (n := p) v r) =
      Finsupp.single (fun i : Fin p ↦ Multiplicative.ofAdd ((v : Fin p → M) i)) r := by
  dsimp only [barChainsDegreeIso]
  change Finsupp.domLCongr (R := R) (Equiv.piCongrRight fun _ : Fin p ↦ Multiplicative.ofAdd)
    ((barSSet M).chainsLinearEquivFinsupp R p
      ((barSSet M).ιChainComplex (R := ModuleCat.of R R) v r)) = _
  erw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.domLCongr_single]
  rfl

/-- Natural chain isomorphism identifying the `R`-chains on `barObj.obj M` with
`groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative M) R)`. -/
def barChainsIsoInhomogeneousChains (R : Type u) [CommRing R] (M : ModuleCat.{u} ℤ) :
    (barSSet M).chainComplex (ModuleCat.of R R) ≅
      groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative M) R) :=
  HomologicalComplex.Hom.isoOfComponents (barChainsDegreeIso R M) fun i j hij ↦ by
    obtain rfl : j + 1 = i := by simpa using hij
    apply ModuleCat.hom_ext
    refine (barSSet M).chainComplex_linearMap_ext fun v r ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    symm
    change (barChainsDegreeIso R M j).hom.hom
        ((((barSSet M).chainComplex (ModuleCat.of R R)).d (j + 1) j).hom
          ((barSSet M).ιChainComplex (R := ModuleCat.of R R) v r)) =
      ((groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative M) R)).d (j + 1) j).hom
        ((barChainsDegreeIso R M (j + 1)).hom.hom
          ((barSSet M).ιChainComplex (R := ModuleCat.of R R) v r))
    rw [barChainsDegreeIso_hom_iota, groupHomology.inhomogeneousChains.d_def,
      groupHomology.inhomogeneousChains.d_single]
    have hd : ((barSSet M).ιChainComplex (R := ModuleCat.of R R) v ≫
          ((barSSet M).chainComplex (ModuleCat.of R R)).d (j + 1) j) r =
        ∑ k : Fin (j + 2), (-1 : ℤ) ^ (k : ℕ) •
          (barSSet M).ιChainComplex (R := ModuleCat.of R R) ((barSSet M).δ k v) r := by
      rw [SSet.ιChainComplex_d]
      simp [ModuleCat.hom_sum]
    change (barChainsDegreeIso R M j).hom.hom
        (((barSSet M).ιChainComplex (R := ModuleCat.of R R) v ≫
          ((barSSet M).chainComplex (ModuleCat.of R R)).d (j + 1) j) r) = _
    rw [hd, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, map_zsmul]
    congr 1
    · have hδ0 : ((barSSet M).δ (0 : Fin (j + 2)) v : Fin j → M) =
          fun k : Fin j ↦ (v : Fin (j + 1) → M) k.succ := by
        funext k
        exact barMap_delta_zero v k
      rw [barChainsDegreeIso_hom_iota, hδ0]
      rfl
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hδs : ((barSSet M).δ k.succ v : Fin j → M) =
          Fin.contractNth k (· + ·) (v : Fin (j + 1) → M) := by
        funext l
        exact barMap_delta_succ k v l
      let g : Fin j → Multiplicative M :=
        fun l ↦ Multiplicative.ofAdd (Fin.contractNth k (· + ·) (v : Fin (j + 1) → M) l)
      have hzsmul : ((-1 : ℤ) ^ ((k : ℕ) + 1)) • Finsupp.single g r =
          ((-1 : R) ^ ((k : ℕ) + 1)) • Finsupp.single g r := by
        rw [← Int.cast_smul_eq_zsmul R]
        simp
      rw [barChainsDegreeIso_hom_iota, hδs, hzsmul]
      congr 1

/-- Naturality of `barChainsIsoInhomogeneousChains` under any `ℤ`-linear map `φ : M ⟶ N`. -/
theorem barChainsIsoInhomogeneousChains_naturality (R : Type u) [CommRing R]
    {M N : ModuleCat.{u} ℤ} (φ : M ⟶ N) :
    SSet.chainComplexMap
        (Functor.whiskerRight (barObj.map φ) (forget (ModuleCat.{u} ℤ)) : barSSet M ⟶ barSSet N)
        (ModuleCat.of R R) ≫ (barChainsIsoInhomogeneousChains R N).hom =
      (barChainsIsoInhomogeneousChains R M).hom ≫
        groupHomology.chainsMap (AddMonoidHom.toMultiplicative φ.hom.toAddMonoidHom)
          (trivialResHom R (AddMonoidHom.toMultiplicative φ.hom.toAddMonoidHom)) := by
  ext p : 1
  apply ModuleCat.hom_ext
  refine (barSSet M).chainComplex_linearMap_ext fun v r ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (barChainsDegreeIso R N p).hom.hom
      (((barSSet M).ιChainComplex (R := ModuleCat.of R R) v ≫
        (SSet.chainComplexMap
          (Functor.whiskerRight (barObj.map φ) (forget (ModuleCat.{u} ℤ)) : barSSet M ⟶ barSSet N)
          (ModuleCat.of R R)).f p) r) =
    ((groupHomology.chainsMap (AddMonoidHom.toMultiplicative φ.hom.toAddMonoidHom)
        (trivialResHom R (AddMonoidHom.toMultiplicative φ.hom.toAddMonoidHom))).f p).hom
      ((barChainsDegreeIso R M p).hom.hom
        ((barSSet M).ιChainComplex (R := ModuleCat.of R R) v r))
  rw [SSet.ι_chainComplexMap_f, barChainsDegreeIso_hom_iota, barChainsDegreeIso_hom_iota,
    groupHomology.chainsMap_f_single, trivialResHom_apply]
  rfl

/-- Naturality of `barChainsIsoInhomogeneousChains` under `simplicialPowerMap (barObj.obj M) k`
and `groupHomologyZpowMap R (Multiplicative M) k p`. -/
theorem barChainsIsoInhomogeneousChains_homology_zpow (R : Type u) [CommRing R]
    (M : ModuleCat.{u} ℤ) (k : ℤ) (p : ℕ) :
    HomologicalComplex.homologyMap
        (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) k) (ModuleCat.of R R)) p ≫
        (HomologicalComplex.homologyMapIso (barChainsIsoInhomogeneousChains R M) p).hom =
      (HomologicalComplex.homologyMapIso (barChainsIsoInhomogeneousChains R M) p).hom ≫
        groupHomologyZpowMap R (Multiplicative M) k p := by
  have h1 : simplicialPowerMap (barObj.obj M) k =
      Functor.whiskerRight (barObj.map (k • 𝟙 M)) (forget (ModuleCat.{u} ℤ)) := by
    rw [barObj_map_zsmul]
    rfl
  have hφ : AddMonoidHom.toMultiplicative (k • 𝟙 M).hom.toAddMonoidHom =
      zpowGroupHom (Multiplicative M) k := by
    apply MonoidHom.ext
    intro x
    change Multiplicative.ofAdd (k • Multiplicative.toAdd x) = x ^ k
    exact (ofAdd_zsmul k (Multiplicative.toAdd x)).trans (by rw [ofAdd_toAdd])
  have hnat := barChainsIsoInhomogeneousChains_naturality R (k • 𝟙 M)
  rw [← h1] at hnat
  have hcm : groupHomology.chainsMap (AddMonoidHom.toMultiplicative (k • 𝟙 M).hom.toAddMonoidHom)
      (trivialResHom R (AddMonoidHom.toMultiplicative (k • 𝟙 M).hom.toAddMonoidHom)) =
      groupHomology.chainsMap (zpowGroupHom (Multiplicative M) k)
        (trivialResHom R (zpowGroupHom (Multiplicative M) k)) :=
    groupHomology.chainsMap_congr hφ rfl
  rw [hcm] at hnat
  have hhom := congrArg (fun f ↦ HomologicalComplex.homologyMap f p) hnat
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hhom
  exact hhom

/-! ### 3. Contractible total bar space `barTotalObj` and homology of `C_•(barObj.obj M)` -/

/-- The contractible bar simplicial `ℤ`-module `E(M)_p = (Fin (p + 1) → M)`. -/
def barTotalObj : ModuleCat.{u} ℤ ⥤ SimplicialObject (ModuleCat.{u} ℤ) where
  obj M :=
    { obj n := ModuleCat.of ℤ (Fin (n.unop.len + 1) → M)
      map f := ModuleCat.ofHom
        { toFun g i := g (f.unop.toOrderHom i)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  map {M N} φ :=
    { app n := ModuleCat.ofHom
        { toFun g i := φ.hom (g i)
          map_add' _ _ := by
            funext i
            exact map_add φ.hom _ _
          map_smul' c g := by
            funext i
            exact map_zsmul φ.hom c (g i) }
      naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  map_id _ := by
    ext _ : 2
    exact LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := by
    ext _ : 2
    exact LinearMap.ext fun _ ↦ rfl

/-- Constant simplicial `ℤ`-module `const(M)_p = M`. -/
abbrev constSimpObj : ModuleCat.{u} ℤ ⥤ SimplicialObject (ModuleCat.{u} ℤ) :=
  Functor.const SimplexCategoryᵒᵖ

/-- Lift an additive homomorphism between `ModuleCat ℤ` objects to a `ℤ`-linear morphism,
independent of the particular `Module ℤ` instances. -/
private def mkIntModuleHom {A B : ModuleCat.{u} ℤ} (f : A →+ B) : A ⟶ B :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply]
        induction r using Int.induction_on with
        | zero => rw [A.isModule.zero_smul, B.isModule.zero_smul, map_zero]
        | succ n ih =>
          rw [A.isModule.add_smul, B.isModule.add_smul, A.isModule.one_smul, B.isModule.one_smul,
            map_add, ih]
        | pred n ih =>
          have hA := A.isModule.add_smul (-(n : ℤ) - 1) 1 a
          rw [sub_add_cancel, A.isModule.one_smul] at hA
          have hB := B.isModule.add_smul (-(n : ℤ) - 1) 1 (f a)
          rw [sub_add_cancel, B.isModule.one_smul] at hB
          have hmap := congrArg f hA
          rw [map_add, ih, hB] at hmap
          exact add_right_cancel hmap.symm }

/-- Natural inclusion `const(M) ⟶ E(M)` sending `m` to the constant tuple. -/
def barTotalIncl : constSimpObj.{u} ⟶ barTotalObj.{u} where
  app M :=
    { app n := mkIntModuleHom
        { toFun (m : M) (_ : Fin (n.unop.len + 1)) := m
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  naturality _ _ _ := by
    ext _ : 2
    exact LinearMap.ext fun _ ↦ rfl

/-- Natural projection `E(M) ⟶ barObj(M)` taking consecutive differences `g(i+1) - g(i)`. -/
def barTotalProj : barTotalObj.{u} ⟶ barObj.{u} where
  app M :=
    { app n := mkIntModuleHom
        { toFun (g : Fin (n.unop.len + 1) → M) (i : Fin n.unop.len) := g i.succ - g i.castSucc
          map_zero' := by
            funext _
            exact sub_self 0
          map_add' u v := by
            funext i
            change (u i.succ + v i.succ) - (u i.castSucc + v i.castSucc) =
              (u i.succ - u i.castSucc) + (v i.succ - v i.castSucc)
            abel }
      naturality n m f := by
        refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ funext fun i ↦ ?_)
        let d : Fin n.unop.len → M := fun j ↦ g j.succ - g j.castSucc
        have hdiff : ∀ k : Fin (n.unop.len + 1), cumSum d k = g k - g 0 := fun k ↦ by
          induction k using Fin.induction with
          | zero => rw [cumSum_zero, sub_self]
          | succ j ih =>
            rw [cumSum_succ, ih]
            dsimp only [d]
            abel
        change g (f.unop.toOrderHom i.succ) - g (f.unop.toOrderHom i.castSucc) =
          cumSum d (f.unop.toOrderHom i.succ) - cumSum d (f.unop.toOrderHom i.castSucc)
        rw [hdiff, hdiff]
        abel }
  naturality _ _ φ := by
    ext _ : 2
    apply LinearMap.ext
    intro g
    funext i
    exact (map_sub φ.hom _ _).symm

/-- `C_•(E(M))` is contractible (acyclic in every degree `p ≥ 0`). -/
theorem isZero_homology_barTotalObj (M : ModuleCat.{u} ℤ) (p : ℕ) :
    IsZero (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barTotalObj.obj M)).homology p) :=
  by
  let K := (alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barTotalObj.obj M)
  let s (n : ℕ) : K.X n ⟶ K.X (n + 1) :=
    mkIntModuleHom
      { toFun (g : Fin (n + 1) → M) := Fin.cons (α := fun _ ↦ (M : Type u)) 0 g
        map_zero' := by
          funext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        map_add' u v := by
          funext i
          refine Fin.cases ?_ (fun _ ↦ rfl) i
          exact (zero_add (0 : M)).symm }
  have hδ0 : ∀ n (g : K.X n),
      ((barTotalObj.obj M).δ (0 : Fin (n + 2))).hom ((s n).hom g) = g := fun n g ↦ by
    funext i
    exact Fin.cons_succ (α := fun _ ↦ (M : Type u)) 0 g i
  have hδs : ∀ n (j : Fin (n + 2)) (g : K.X (n + 1)),
      ((barTotalObj.obj M).δ j.succ).hom ((s (n + 1)).hom g) =
        (s n).hom (((barTotalObj.obj M).δ j).hom g) := fun n j g ↦ by
    funext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · change Fin.cons (α := fun _ ↦ (M : Type u)) 0 g (j.succ.succAbove 0) = 0
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)]
      rfl
    · change Fin.cons (α := fun _ ↦ (M : Type u)) 0 g (j.succ.succAbove k.succ) =
        g (j.succAbove k)
      rw [Fin.succ_succAbove_succ]
      rfl
  have hH : Homotopy (𝟙 K) (0 : K ⟶ K) :=
    { hom i j := if h : i + 1 = j then s i ≫ eqToHom (congrArg K.X h) else 0
      zero _ _ h := dite_eq_right fun h' ↦ absurd h' h
      comm i := by
        cases i with
        | zero =>
          simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, ↓reduceDIte,
            eqToHom_refl, Category.comp_id, HomologicalComplex.id_f,
            HomologicalComplex.zero_f_apply, zero_add, add_zero]
          refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
          have hsum : ((s 0 ≫ K.d 1 0).hom g) =
              ((barTotalObj.obj M).δ (0 : Fin 2)).hom ((s 0).hom g) -
                ((barTotalObj.obj M).δ (1 : Fin 2)).hom ((s 0).hom g) := by
            simp only [K, alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
              ModuleCat.hom_comp, LinearMap.comp_apply, Fin.sum_univ_succ]
            simp [sub_eq_add_neg]
          have h1 : ((barTotalObj.obj M).δ (1 : Fin 2)).hom ((s 0).hom g) = 0 := by
            funext x
            obtain rfl : x = 0 := Fin.ext (Nat.lt_one_iff.1 x.2)
            rfl
          change g = ((s 0 ≫ K.d 1 0).hom g)
          rw [hsum, hδ0 0 g, h1, sub_zero]
        | succ n =>
          simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, ↓reduceDIte,
            eqToHom_refl, Category.comp_id, HomologicalComplex.id_f,
            HomologicalComplex.zero_f_apply, add_zero]
          refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
          have hsum1 : ((s (n + 1) ≫ K.d (n + 2) (n + 1)).hom g) =
              ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) •
                ((barTotalObj.obj M).δ j).hom ((s (n + 1)).hom g) := by
            simp [K, AlternatingFaceMapComplex.objD, ModuleCat.hom_sum]
          have hsum2 : ((K.d (n + 1) n ≫ s n).hom g) =
              ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
                (s n).hom (((barTotalObj.obj M).δ j).hom g) := by
            simp [K, AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, map_sum]
          simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_add, LinearMap.add_apply]
          rw [add_comm ((K.d (n + 1) n ≫ s n).hom g), hsum1, hsum2, Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, one_smul, hδ0 (n + 1) g, Fin.val_succ, hδs n _ g,
            pow_succ, mul_neg_one, add_assoc]
          rw [← Finset.sum_add_distrib]
          have h0 : ∀ x : Fin (n + 2),
              (-(-1 : ℤ) ^ (x : ℕ)) • (s n).hom (((barTotalObj.obj M).δ x).hom g) +
                ((-1 : ℤ) ^ (x : ℕ)) • (s n).hom (((barTotalObj.obj M).δ x).hom g) = 0 :=
            fun x ↦ by rw [neg_zsmul, neg_add_cancel]
          simp only [h0, Finset.sum_const_zero, add_zero] }
  have hid : 𝟙 (K.homology p) = 0 := by
    simpa using hH.homologyMap_eq p
  exact Limits.IsZero.iff_id_eq_zero _ |>.2 hid

private theorem sum_neg_one_pow_fin (n : ℕ) :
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

/-- `C_•(const(M))` has zero homology in every positive degree `p ≥ 1`. -/
private theorem isZero_homology_constSimpObj (M : ModuleCat.{u} ℤ) {p : ℕ} (hp : 1 ≤ p) :
    IsZero (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (constSimpObj.obj M)).homology p) :=
  by
  let K := (alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (constSimpObj.obj M)
  have hd : ∀ n : ℕ, K.d (n + 1) n = if Even n then 0 else 𝟙 M := fun n ↦ by
    have hdef : K.d (n + 1) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (𝟙 M) := by
      simp [K, AlternatingFaceMapComplex.objD, SimplicialObject.δ, constSimpObj]
    rw [hdef, ← Finset.sum_smul, sum_neg_one_pow_fin]
    split_ifs
    · simp only [zero_smul]
    · simp only [one_smul]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  refine IsZero.of_iso ?_ (K.homologyIsoSc' (m + 2) (m + 1) m (by simp) (by simp))
  refine (ShortComplex.exact_iff_isZero_homology _).1 ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  rcases Nat.even_or_odd m with hm | hm
  · have hm' : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
    refine ⟨x, ?_⟩
    change (K.d (m + 2) (m + 1)).hom x = x
    rw [hd (m + 1), ite_eq_right hm']
    rfl
  · have hne : ¬ Even m := Nat.not_even_iff_odd.2 hm
    change (K.d (m + 1) m).hom x = 0 at hx
    rw [hd m, ite_eq_right hne] at hx
    exact ⟨0, by
      rw [map_zero]
      exact hx.symm⟩

/-- Degreewise short exactness of `0 ⟶ const(M)_n ⟶ E(M)_n ⟶ barObj(M)_n ⟶ 0`. -/
theorem barTotalShortExactDegree (M : ModuleCat.{u} ℤ) (n : ℕ) :
    (ShortComplex.mk
      ((barTotalIncl.app M).app (op ⦋n⦌))
      ((barTotalProj.app M).app (op ⦋n⦌))
      (by
        refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ funext fun _ ↦ ?_)
        exact sub_self m)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro g hg
    refine ⟨g 0, ?_⟩
    funext i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h0 : g j.succ - g j.castSucc = 0 := congrFun hg j
      exact ih.trans (sub_eq_zero.1 h0).symm
  · rw [ModuleCat.mono_iff_injective]
    intro a b hab
    exact congrFun hab 0
  · rw [ModuleCat.epi_iff_surjective]
    intro v
    refine ⟨fun k ↦ cumSum v k, ?_⟩
    funext i
    exact cumSum_succ_sub v i

/-- Degreewise split short exact sequence `0 ⟶ C_•(const M) ⟶ C_•(E M) ⟶ C_•(barObj M) ⟶ 0`. -/
theorem barTotalShortExact (M : ModuleCat.{u} ℤ) :
    (ShortComplex.mk
      ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).map (barTotalIncl.app M))
      ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).map (barTotalProj.app M))
      (by
        ext n : 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
          alternatingFaceMapComplex_map_f, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.hom_zero, LinearMap.zero_apply]
        funext _
        exact sub_self m)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ barTotalShortExactDegree M n

/-- The alternating face map homology of `barObj.obj M` vanishes in every degree `p ≠ 1`. -/
theorem isZero_homology_barObj (M : ModuleCat.{u} ℤ) {p : ℕ} (hp : p ≠ 1) :
    IsZero (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barObj.obj M)).homology p) := by
  rcases p with _ | p
  · have : Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj
        (barObj.obj M)).sc 0).X₂ := instSubsingletonBarObjZero M
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton _)
  · rcases p with _ | p
    · exact absurd rfl hp
    · have hse := barTotalShortExact M
      have hex := hse.homology_exact₃ (p + 2) (p + 1) rfl
      exact hex.isZero_X₂
        ((isZero_homology_barTotalObj M (p + 2)).eq_of_src _ _)
        ((isZero_homology_constSimpObj M (show 1 ≤ p + 1 by omega)).eq_of_tgt _ _)

/-- The degree-`1` alternating face map homology of `barObj.obj M` is canonically isomorphic
to `M`. -/
def homologyOneBarObjIso (M : ModuleCat.{u} ℤ) :
    ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barObj.obj M)).homology 1 ≅ M :=
  let K := (alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (barObj.obj M)
  have hf : K.d 2 1 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ funext fun i ↦ ?_)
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
  have hg : K.d 1 0 = 0 := by
    have : Subsingleton (K.X 0) := instSubsingletonBarObjZero M
    exact (ModuleCat.isZero_of_subsingleton (K.X 0)).eq_of_tgt _ _
  let eEval : K.X 1 ≅ M :=
    { hom := mkIntModuleHom
        { toFun (v : Fin 1 → M) := v 0
          map_zero' := rfl
          map_add' _ _ := rfl }
      inv := mkIntModuleHom
        { toFun (m : M) (_ : Fin 1) := m
          map_zero' := rfl
          map_add' _ _ := rfl }
      hom_inv_id := by
        refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ funext fun i ↦ ?_)
        obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
        rfl
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro _
        rfl }
  (K.homologyIsoSc' 2 1 0 (by simp) (by simp)) ≪≫
    (ShortComplex.HomologyData.ofZeros (K.sc' 2 1 0) hf hg).left.homologyIso ≪≫
    eEval

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarSimplicialFunctor
