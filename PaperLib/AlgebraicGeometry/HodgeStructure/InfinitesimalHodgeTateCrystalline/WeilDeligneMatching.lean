/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.InfinitesimalHodgeTateCrystalline.FaltingsFontaineCrystalline
public import PaperLib.RepresentationTheory.Langlands.LFactor
public import PaperLib.RepresentationTheory.Langlands.SatakeParameter
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.RingTheory.LaurentSeries.Rescale

import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.NumberTheory.NewtonPolygon.Mul
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Unramified Weil--Deligne Functor, Eichler--Shimura Matching, and Laurent Realizations

Under standard Lean axioms, this module develops:
1. The unramified Weil--Deligne functor (`unramifiedFrobPower`, `weilDeligneOfCrystalline`) and
   its inverse local $L$-factor (`weilDeligneInvLFactor_weilDeligneOfCrystalline`).
2. Eichler--Shimura / Satake $L$-polynomial and Newton slope matching
   (`eichlerShimuraPoly`, `eichlerShimuraInvLPoly`,
   `weilDeligneInvLFactor_eq_eichlerShimuraInvLPoly_of_charpoly_eq`,
   `satakeInvLPoly_satakeTwistChar`, `newtonSlopes_eichlerShimuraInvLPoly`).
3. Cyclotomic Laurent-series crystalline period pairs (`CyclotomicScaleGroup`,
   `laurentCrystallinePeriodPair`, `laurentFontainePeriodElement`) with positive and negative
   admissibility witnesses (`isWeaklyAdmissible_laurentCyclotomicRep`,
   `not_isPeriodAdmissible_laurentNegOneRep`).

## Main declarations

* `PaperLib.FilteredPhiNModule.weilDeligneOfCrystalline`,
  `PaperLib.FilteredPhiNModule.weilDeligneInvLFactor_weilDeligneOfCrystalline`.
* `PaperLib.PadicHodge.eichlerShimuraPoly`, `PaperLib.PadicHodge.eichlerShimuraInvLPoly`,
  `PaperLib.PadicHodge.weilDeligneInvLFactor_eq_eichlerShimuraInvLPoly_of_charpoly_eq`,
  `PaperLib.PadicHodge.satakeInvLPoly_satakeTwistChar`.
* `PaperLib.PadicHodge.CyclotomicScaleGroup`, `PaperLib.PadicHodge.laurentCrystallinePeriodPair`,
  `PaperLib.PadicHodge.laurentFontainePeriodElement`,
  `PaperLib.PadicHodge.isWeaklyAdmissible_laurentCyclotomicRep`,
  `PaperLib.PadicHodge.not_isPeriodAdmissible_laurentNegOneRep`.

## References

* J.-M. Fontaine, *Représentations $p$-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. 151, Princeton Univ. Press, 2001.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) 173 (2011), 1645–1741.

## Formalization notes

* All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped TensorProduct
open _root_.PadicHodge

namespace PaperLib

/-! ### 4. The Unramified Weil--Deligne Functor on Crystalline Modules -/

namespace FilteredPhiNModule

section UnramifiedWeilDeligne

variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K]
  {D : Type*} [AddCommGroup D] [Module K₀ D]

private theorem frobenius_iterate_add (M : FilteredPhiNModule p K₀ σ K D) (n : ℕ) (x y : D) :
    M.frobenius^[n] (x + y) = M.frobenius^[n] x + M.frobenius^[n] y := by
  induction n generalizing x y with
  | zero => rfl | succ n ih => simp only [Function.iterate_succ_apply, map_add, ih]

private theorem frobenius_iterate_smul (M : FilteredPhiNModule p K₀ σ K D) (n : ℕ) (a : K₀)
    (x : D) : M.frobenius^[n] (a • x) = (σ ^ n) a • M.frobenius^[n] x := by
  induction n generalizing a x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, M.frobenius.map_smulₛₗ,
      ← Function.iterate_succ_apply' (f := ⇑M.frobenius), pow_succ']; rfl

/-- For an unramified Frobenius automorphism $\sigma^f = 1$, the $f$-th iterate $\varphi^f$ is a
$K_0$-linear automorphism of $D$. -/
def unramifiedFrobPower (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ) (hσ : σ ^ f = 1) :
    D ≃ₗ[K₀] D where
  toFun := M.frobenius^[f]; invFun := M.frobenius.symm^[f]
  left_inv := M.frobenius.left_inv.iterate f; right_inv := M.frobenius.right_inv.iterate f
  map_add' := frobenius_iterate_add M f
  map_smul' a x := by rw [frobenius_iterate_smul, hσ]; rfl

@[simp, grind =] theorem unramifiedFrobPower_apply (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ)
    (hσ : σ ^ f = 1) (x : D) : unramifiedFrobPower M f hσ x = M.frobenius^[f] x := by rfl

@[simp, grind =] theorem unramifiedFrobPower_symm_apply (M : FilteredPhiNModule p K₀ σ K D)
    (f : ℕ) (hσ : σ ^ f = 1) (x : D) :
    (unramifiedFrobPower M f hσ).symm x = M.frobenius.symm^[f] x := by rfl

/-- The unramified Weil--Deligne representation of $\mathbb{Z}$ attached to a crystalline
filtered $(\varphi, N)$-module with $\sigma^f = 1$, sending $1 \in \mathbb{Z}$ to $\varphi^f$. -/
def weilDeligneOfCrystalline (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ) (hσ : σ ^ f = 1) :
    Representation K₀ (Multiplicative ℤ) D :=
  (Units.coeHom (Module.End K₀ D)).comp <| zpowersHom _
    ⟨(unramifiedFrobPower M f hσ).toLinearMap, (unramifiedFrobPower M f hσ).symm.toLinearMap,
      LinearMap.ext (unramifiedFrobPower M f hσ).apply_symm_apply,
      LinearMap.ext (unramifiedFrobPower M f hσ).symm_apply_apply⟩

@[simp, grind =] theorem weilDeligneOfCrystalline_ofAdd_one (M : FilteredPhiNModule p K₀ σ K D)
    (f : ℕ) (hσ : σ ^ f = 1) : weilDeligneOfCrystalline M f hσ (Multiplicative.ofAdd 1) =
      (unramifiedFrobPower M f hσ).toLinearMap := by
  simp [weilDeligneOfCrystalline, zpowersHom_apply]

/-- Action of `Multiplicative.ofAdd k` under `weilDeligneOfCrystalline`. -/
theorem weilDeligneOfCrystalline_ofAdd_natCast (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ)
    (hσ : σ ^ f = 1) (k : ℕ) : weilDeligneOfCrystalline M f hσ (Multiplicative.ofAdd (k : ℤ)) =
      (unramifiedFrobPower M f hσ).toLinearMap ^ k := by
  simp [weilDeligneOfCrystalline, zpowersHom_apply]

/-- Action of `Multiplicative.ofAdd (-1)` under `weilDeligneOfCrystalline`. -/
theorem weilDeligneOfCrystalline_ofAdd_neg_one (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ)
    (hσ : σ ^ f = 1) : weilDeligneOfCrystalline M f hσ (Multiplicative.ofAdd (-1)) =
      (unramifiedFrobPower M f hσ).symm.toLinearMap := by
  simp [weilDeligneOfCrystalline, zpowersHom_apply]

/-- With trivial monodromy $N = 0$, `weilDeligneOfCrystalline M f hσ` is a Weil--Deligne
representation for any scaling character $\chi$. -/
theorem isWeilDeligne_weilDeligneOfCrystalline (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ)
    (hσ : σ ^ f = 1) (χ : Multiplicative ℤ →* K₀ˣ) :
    (weilDeligneOfCrystalline M f hσ).IsWeilDeligne χ 0 :=
  Representation.isWeilDeligne_zero χ (weilDeligneOfCrystalline M f hσ)

/-- Every element of $D$ lies in the unramified $N = 0$ subspace of
`weilDeligneOfCrystalline`. -/
@[simp] theorem unramifiedMonodromySubmodule_weilDeligneOfCrystalline_eq_top
    (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ) (hσ : σ ^ f = 1) :
    Representation.unramifiedMonodromySubmodule ⊥ (weilDeligneOfCrystalline M f hσ) 0 = ⊤ := by
  rw [eq_top_iff]; intro v _; rw [Representation.mem_unramifiedMonodromySubmodule_iff]
  exact ⟨fun s hs ↦ by rw [Subgroup.mem_bot.mp hs, map_one]; rfl, rfl⟩

/-- Canonical $K_0$-linear isomorphism identifying the unramified $N = 0$ subspace of
`weilDeligneOfCrystalline M f hσ` with $D$. -/
def unramifiedWeilDeligneEquiv (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ) (hσ : σ ^ f = 1) :
    Representation.unramifiedMonodromySubmodule ⊥ (weilDeligneOfCrystalline M f hσ) 0 ≃ₗ[K₀] D
    where
  toFun := Subtype.val
  invFun v := ⟨v, by rw [unramifiedMonodromySubmodule_weilDeligneOfCrystalline_eq_top]; trivial⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem unramifiedWeilDeligneEquiv_apply (M : FilteredPhiNModule p K₀ σ K D)
    (f : ℕ) (hσ : σ ^ f = 1)
    (x : Representation.unramifiedMonodromySubmodule ⊥ (weilDeligneOfCrystalline M f hσ) 0) :
    unramifiedWeilDeligneEquiv M f hσ x = x.1 := by rfl

@[simp, grind =] theorem unramifiedWeilDeligneEquiv_symm_apply
    (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ) (hσ : σ ^ f = 1) (v : D) :
    ((unramifiedWeilDeligneEquiv M f hσ).symm v : D) = v := by rfl

/-- The inverse local $L$-factor of `weilDeligneOfCrystalline` at Frobenius equals the
projective reverse characteristic polynomial of $\varphi^f$. -/
theorem weilDeligneInvLFactor_weilDeligneOfCrystalline [FiniteDimensional K₀ D]
    (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ) (hσ : σ ^ f = 1)
    (χ : Multiplicative ℤ →* K₀ˣ) : Representation.weilDeligneInvLFactor ⊥
        (isWeilDeligne_weilDeligneOfCrystalline M f hσ χ).isMonodromy (Multiplicative.ofAdd 1) =
      LinearMap.projectiveCharpolyRev (unramifiedFrobPower M f hσ).toLinearMap := by
  rw [Representation.weilDeligneInvLFactor_def]
  have hconj := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
    (unramifiedWeilDeligneEquiv M f hσ)
    (f := Representation.frobeniusUnramifiedEndo ⊥
      (isWeilDeligne_weilDeligneOfCrystalline M f hσ χ).isMonodromy (Multiplicative.ofAdd 1))
    (g := (unramifiedFrobPower M f hσ).toLinearMap) fun x ↦ by
      simp [Representation.coe_frobeniusUnramifiedEndo_apply]
  rw [Polynomial.map_id] at hconj; exact hconj.symm

end UnramifiedWeilDeligne

end FilteredPhiNModule

/-! ### 5. Eichler--Shimura / Satake $L$-Polynomial and Newton Slope Matching -/

namespace PadicHodge

section EichlerShimuraMatching

open scoped Polynomial

/-- The Eichler--Shimura polynomial $\prod_{j=0}^{n-1} (X - q_w^{(n-1)/2} \alpha_j)$. -/
noncomputable def eichlerShimuraPoly {R : Type*} [CommRing R] (n : ℕ) (qwHalf : R)
    (α : Fin n → R) : R[X] := ∏ j : Fin n, (Polynomial.X - Polynomial.C (qwHalf * α j))

/-- Unfolded definition of `eichlerShimuraPoly`. -/
theorem eichlerShimuraPoly_def {R : Type*} [CommRing R] (n : ℕ) (qwHalf : R) (α : Fin n → R) :
    eichlerShimuraPoly n qwHalf α =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (qwHalf * α j)) := by rfl

/-- `eichlerShimuraPoly n qwHalf α` is monic. -/
theorem monic_eichlerShimuraPoly {R : Type*} [CommRing R] (n : ℕ) (qwHalf : R) (α : Fin n → R) :
    (eichlerShimuraPoly n qwHalf α).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- The Eichler--Shimura inverse $L$-polynomial
$\prod_{j=0}^{n-1} (1 - q_w^{(n-1)/2} \alpha_j X)$. -/
noncomputable def eichlerShimuraInvLPoly {R : Type*} [CommRing R] (n : ℕ) (qwHalf : R)
    (α : Fin n → R) : R[X] := ∏ j : Fin n, (1 - Polynomial.C (qwHalf * α j) * Polynomial.X)

/-- Unfolded definition of `eichlerShimuraInvLPoly`. -/
theorem eichlerShimuraInvLPoly_def {R : Type*} [CommRing R] (n : ℕ) (qwHalf : R)
    (α : Fin n → R) : eichlerShimuraInvLPoly n qwHalf α =
      ∏ j : Fin n, (1 - Polynomial.C (qwHalf * α j) * Polynomial.X) := by rfl

private theorem reverse_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    (Polynomial.X - Polynomial.C c).reverse = 1 - Polynomial.C c * Polynomial.X := by
  ext m; rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]; rcases m with _ | _ | m
  · change (Polynomial.X - Polynomial.C c).coeff (if 0 ≤ 1 then 1 - 0 else 0) = _; simp
  · change (Polynomial.X - Polynomial.C c).coeff (if 1 ≤ 1 then 1 - 1 else 1) = _
    simp [Polynomial.coeff_one]
  · rw [show (Polynomial.revAt 1) (m + 2) = m + 2 by
      change (if m + 2 ≤ 1 then 1 - (m + 2) else m + 2) = m + 2; split_ifs <;> omega]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- Reversing `eichlerShimuraPoly` yields `eichlerShimuraInvLPoly`. -/
@[simp] theorem reverse_eichlerShimuraPoly {R : Type*} [CommRing R] (n : ℕ) (qwHalf : R)
    (α : Fin n → R) :
    (eichlerShimuraPoly n qwHalf α).reverse = eichlerShimuraInvLPoly n qwHalf α := by
  rcases subsingleton_or_nontrivial R with _ | _; · exact Subsingleton.elim _ _
  · rw [eichlerShimuraPoly_def, eichlerShimuraInvLPoly_def]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, ← Polynomial.C_1, Polynomial.reverse_C]
    | @insert a s ha ih =>
      have hmon : (∏ j ∈ s, (Polynomial.X - Polynomial.C (qwHalf * α j))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.reverse_mul,
        reverse_X_sub_C, ih]
      · rw [(Polynomial.monic_X_sub_C _).leadingCoeff, hmon.leadingCoeff, mul_one]
        exact one_ne_zero

/-- When the characteristic polynomial of $\varphi^f$ equals `eichlerShimuraPoly n qwHalf α`, its
projective reverse characteristic polynomial equals `eichlerShimuraInvLPoly n qwHalf α`. -/
theorem projectiveCharpolyRev_eq_eichlerShimuraRev_of_charpoly_eq {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ)
    (hσ : σ ^ f = 1) {n : ℕ} (qwHalf : K₀) (α : Fin n → K₀)
    (hcp : (FilteredPhiNModule.unramifiedFrobPower M f hσ).toLinearMap.charpoly =
      eichlerShimuraPoly n qwHalf α) : LinearMap.projectiveCharpolyRev
        (FilteredPhiNModule.unramifiedFrobPower M f hσ).toLinearMap =
      eichlerShimuraInvLPoly n qwHalf α := by
  rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, hcp, reverse_eichlerShimuraPoly]

/-- When the characteristic polynomial of $\varphi^f$ equals `eichlerShimuraPoly n qwHalf α`, the
Weil--Deligne inverse local $L$-factor matches `eichlerShimuraInvLPoly n qwHalf α`. -/
theorem weilDeligneInvLFactor_eq_eichlerShimuraInvLPoly_of_charpoly_eq {p : ℕ} {K₀ : Type*}
    [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ)
    (hσ : σ ^ f = 1) (χ : Multiplicative ℤ →* K₀ˣ) {n : ℕ} (qwHalf : K₀) (α : Fin n → K₀)
    (hcp : (FilteredPhiNModule.unramifiedFrobPower M f hσ).toLinearMap.charpoly =
      eichlerShimuraPoly n qwHalf α) : Representation.weilDeligneInvLFactor ⊥
        (FilteredPhiNModule.isWeilDeligne_weilDeligneOfCrystalline M f hσ χ).isMonodromy
        (Multiplicative.ofAdd 1) = eichlerShimuraInvLPoly n qwHalf α := by
  rw [FilteredPhiNModule.weilDeligneInvLFactor_weilDeligneOfCrystalline,
    projectiveCharpolyRev_eq_eichlerShimuraRev_of_charpoly_eq M f hσ qwHalf α hcp]

/-- Direct matching between `eichlerShimuraInvLPoly` and `HeckeCosetModule.satakeInvLPoly`. -/
theorem eichlerShimuraInvLPoly_eq_satakeInvLPoly {R Λ : Type*} [CommRing R] [Monoid Λ]
    {n : ℕ} (qwHalf : R) (α : Fin n → R) (χ : Λ →* Rˣ) (μ : Fin n → Λ)
    (hmatch : ∀ j : Fin n, qwHalf * α j = (χ (μ j) : R)) :
    eichlerShimuraInvLPoly n qwHalf α = HeckeCosetModule.satakeInvLPoly χ μ := by
  rw [eichlerShimuraInvLPoly_def, HeckeCosetModule.satakeInvLPoly_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [hmatch j]

/-- Twisting a Satake parameter character $\chi$ by a scalar $q_w^{(n-1)/2}$ along a degree
homomorphism $d \colon \Lambda \to \mathbb{Z}$. -/
def satakeTwistChar {R Λ : Type*} [CommMonoid R] [Monoid Λ]
    (qwHalf : Rˣ) (d : Λ →* Multiplicative ℤ) (χ : Λ →* Rˣ) : Λ →* Rˣ where
  toFun x := qwHalf ^ (d x).toAdd * χ x; map_one' := by simp
  map_mul' x y := by simp only [map_mul, toAdd_mul, zpow_add]; exact mul_mul_mul_comm _ _ _ _

@[simp, grind =] theorem satakeTwistChar_apply {R Λ : Type*} [CommMonoid R] [Monoid Λ]
    (qwHalf : Rˣ) (d : Λ →* Multiplicative ℤ) (χ : Λ →* Rˣ) (x : Λ) :
    satakeTwistChar qwHalf d χ x = qwHalf ^ (d x).toAdd * χ x := by rfl

/-- Shifting a Satake character by `satakeTwistChar` turns `satakeInvLPoly` into
`eichlerShimuraInvLPoly`. -/
theorem satakeInvLPoly_satakeTwistChar {R Λ : Type*} [CommRing R] [Monoid Λ]
    {n : ℕ} (qwHalf : Rˣ) (d : Λ →* Multiplicative ℤ) (χ : Λ →* Rˣ) (μ : Fin n → Λ)
    (hd : ∀ j : Fin n, d (μ j) = Multiplicative.ofAdd 1) :
    HeckeCosetModule.satakeInvLPoly (satakeTwistChar qwHalf d χ) μ =
      eichlerShimuraInvLPoly n (qwHalf : R) (fun j ↦ (χ (μ j) : R)) :=
  (eichlerShimuraInvLPoly_eq_satakeInvLPoly (qwHalf : R) _ _ μ fun j ↦ by simp [hd j]).symm

/-- The multiset of Newton slopes of `eichlerShimuraPoly n qwHalf α` equals
$\{-v(q_w^{(n-1)/2} \alpha_j)\}_{j=0}^{n-1}$. -/
theorem newtonSlopes_eichlerShimuraPoly {R : Type*} [CommRing R] (v : AddValuation R (WithTop ℝ))
    {n : ℕ} (qwHalf : R) (α : Fin n → R) (hα : ∀ j : Fin n, v (qwHalf * α j) ≠ ⊤) :
    (eichlerShimuraPoly n qwHalf α).newtonSlopes v =
      Finset.univ.val.map (fun j ↦ -(v (qwHalf * α j)).untop₀) := by
  rw [eichlerShimuraPoly_def, Polynomial.newtonSlopes_prod v Finset.univ _ fun _ _ ↦
    (Polynomial.monic_X_sub_C _).newtonPolygon_ne_top v]
  simp_rw [Polynomial.newtonSlopes_X_sub_C v (hα _)]
  rw [Finset.sum_eq_multiset_sum, show (fun x : Fin n ↦
      ({-(v (qwHalf * α x)).untop₀} : Multiset ℝ)) =
    (fun a : ℝ ↦ ({a} : Multiset ℝ)) ∘ (fun j ↦ -(v (qwHalf * α j)).untop₀) from rfl,
    ← Multiset.map_map, Multiset.sum_map_singleton]

/-- The multiset of Newton slopes of `eichlerShimuraInvLPoly n qwHalf α` equals
$\{v(q_w^{(n-1)/2} \alpha_j)\}_{j=0}^{n-1}$. -/
theorem newtonSlopes_eichlerShimuraInvLPoly {R : Type*} [CommRing R]
    (v : AddValuation R (WithTop ℝ)) {n : ℕ} (qwHalf : R) (α : Fin n → R)
    (hα : ∀ j : Fin n, v (qwHalf * α j) ≠ ⊤) :
    (eichlerShimuraInvLPoly n qwHalf α).newtonSlopes v =
      Finset.univ.val.map (fun j ↦ (v (qwHalf * α j)).untop₀) := by
  rw [← reverse_eichlerShimuraPoly, Polynomial.newtonSlopes_reverse,
    newtonSlopes_eichlerShimuraPoly v qwHalf α hα, Multiset.map_map]; simp

end EichlerShimuraMatching

/-! ### 6. Cyclotomic Laurent-Series Realizations and Positive/Negative Witnesses -/

section LaurentRealizations

open scoped Polynomial LaurentSeries RatFunc

/-- Infinite cyclic group $\mathbb{Z}$ acting by rescaling $T \mapsto 2^g T$. -/
@[ext] structure CyclotomicScaleGroup where
  /-- Underlying integer exponent. -/
  toInt : ℤ
  deriving DecidableEq

namespace CyclotomicScaleGroup

/-- Additive group structure on `CyclotomicScaleGroup` written multiplicatively. -/
instance instCommGroup : CommGroup CyclotomicScaleGroup where
  one := ⟨0⟩; mul a b := ⟨a.toInt + b.toInt⟩; inv a := ⟨-a.toInt⟩
  mul_assoc _ _ _ := CyclotomicScaleGroup.ext (add_assoc _ _ _)
  one_mul _ := CyclotomicScaleGroup.ext (zero_add _)
  mul_one _ := CyclotomicScaleGroup.ext (add_zero _)
  inv_mul_cancel _ := CyclotomicScaleGroup.ext (neg_add_cancel _)
  mul_comm _ _ := CyclotomicScaleGroup.ext (add_comm _ _)

/-- Identity exponent of `CyclotomicScaleGroup`. -/
@[simp, grind =] theorem toInt_one : (1 : CyclotomicScaleGroup).toInt = 0 := by rfl

/-- Product exponent of `CyclotomicScaleGroup`. -/
@[simp, grind =] theorem toInt_mul (a b : CyclotomicScaleGroup) :
    (a * b).toInt = a.toInt + b.toInt := by rfl

/-- Inverse exponent of `CyclotomicScaleGroup`. -/
@[simp, grind =] theorem toInt_inv (a : CyclotomicScaleGroup) : a⁻¹.toInt = -a.toInt := by rfl

end CyclotomicScaleGroup

/-- The unit $2 \in F^\times$ over a characteristic-zero field $F$. -/
def twoUnit (F : Type*) [Field F] [CharZero F] : Fˣ := Units.mk0 (2 : F) two_ne_zero

/-- Coercion of `twoUnit F` to `F`. -/
@[simp, grind =] theorem coe_twoUnit (F : Type*) [Field F] [CharZero F] :
    (twoUnit F : F) = 2 := by rfl

private theorem natCast_unit_zpow_ne_one {F : Type*} [Field F] [CharZero F] {m : ℕ}
    (hm : 2 ≤ m) {n : ℤ} (hn : n ≠ 0) :
    Units.mk0 (m : F) (Nat.cast_ne_zero.mpr (by omega)) ^ n ≠ 1 := by
  have hpow : ∀ k : ℕ, k ≠ 0 → (m : F) ^ k ≠ 1 := fun k hk h1 ↦ (one_lt_pow₀ (by omega) hk).ne'
    (Nat.cast_injective (by simpa using h1 : ((m ^ k : ℕ) : F) = ((1 : ℕ) : F)))
  cases n with
  | ofNat k => exact fun h1 ↦ hpow k (by simpa using hn) (by simpa using congrArg Units.val h1)
  | negSucc k =>
    exact fun h1 ↦ hpow (k + 1) (Nat.succ_ne_zero k)
      (by rw [zpow_negSucc, inv_eq_one] at h1; simpa using congrArg Units.val h1)

private theorem twoUnit_zpow_ne_neg_one {F : Type*} [Field F] [CharZero F] (n : ℤ) :
    ((twoUnit F ^ n : Fˣ) : F) ≠ -1 := fun hneg ↦ by
  have h2n : 2 * n = 0 := by_contra fun hne ↦ natCast_unit_zpow_ne_one (F := F) le_rfl hne <| by
    rw [mul_comm, zpow_mul]; ext; change ((twoUnit F ^ n : Fˣ) : F) ^ 2 = 1; rw [hneg]; norm_num
  obtain rfl : n = 0 := by omega
  simp only [zpow_zero, Units.val_one] at hneg; norm_num at hneg

/-- Rescaling automorphism of $\mathrm{RatFunc}(F)$ sending $X \mapsto c \cdot X$. -/
noncomputable def ratFuncScale (F : Type*) [Field F] (c : Fˣ) :
    RatFunc F ≃ₐ[F] RatFunc F :=
  RatFunc.mobiusAutOf (a := (c : F)) (b := 0) (c := 0) (d := 1) (by simp [c.ne_zero])

/-- Evaluation of `ratFuncScale` on `RatFunc.X`. -/
@[simp] theorem ratFuncScale_X {F : Type*} [Field F] (c : Fˣ) :
    ratFuncScale F c RatFunc.X = (c : F) • RatFunc.X := by
  rw [ratFuncScale, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def]
  simp [Algebra.smul_def, RatFunc.algebraMap_eq_C]

private theorem ratFuncScale_smul {F : Type*} [Field F] (c : Fˣ) (a : F) (x : RatFunc F) :
    ratFuncScale F c (a • x) = a • ratFuncScale F c x := by
  rw [Algebra.smul_def, map_mul, (ratFuncScale F c).commutes, ← Algebra.smul_def]

private theorem ratFunc_algHom_ext {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {f g : RatFunc F →ₐ[F] A} (hX : f RatFunc.X = g RatFunc.X) : f = g :=
  IsLocalization.algHom_ext (nonZeroDivisors F[X]) <| Polynomial.algHom_ext <| by
    change f (algebraMap F[X] (RatFunc F) Polynomial.X) =
      g (algebraMap F[X] (RatFunc F) Polynomial.X); rwa [RatFunc.algebraMap_X]

private theorem ratFuncScale_one {F : Type*} [Field F] (x : RatFunc F) :
    ratFuncScale F (1 : Fˣ) x = x := congrArg (· x)
  (ratFunc_algHom_ext (by simp [ratFuncScale_X]) :
    (ratFuncScale F (1 : Fˣ)).toAlgHom = AlgHom.id F (RatFunc F))

private theorem ratFuncScale_mul {F : Type*} [Field F] (c₁ c₂ : Fˣ) (x : RatFunc F) :
    ratFuncScale F (c₁ * c₂) x = ratFuncScale F c₁ (ratFuncScale F c₂ x) := congrArg (· x)
  (ratFunc_algHom_ext (by
    change ratFuncScale F (c₁ * c₂) RatFunc.X = ratFuncScale F c₁ (ratFuncScale F c₂ RatFunc.X)
    simp [ratFuncScale_X, smul_smul, mul_comm]) :
    (ratFuncScale F (c₁ * c₂)).toAlgHom =
      (ratFuncScale F c₁).toAlgHom.comp (ratFuncScale F c₂).toAlgHom)

/-- Canonical $F$-algebra embedding $\mathrm{RatFunc}(F) \hookrightarrow \mathrm{LaurentSeries}(F)$
underlying Mathlib's `RatFunc.coeToLaurentSeries`. -/
noncomputable def ratFuncToLaurentAlgHom (F : Type*) [Field F] :
    RatFunc F →ₐ[F] LaurentSeries F where
  toRingHom := algebraMap (RatFunc F) (LaurentSeries F)
  commutes' a := by
    change algebraMap (RatFunc F) (LaurentSeries F) (algebraMap F (RatFunc F) a) =
      algebraMap F (LaurentSeries F) a
    rw [RatFunc.algebraMap_eq_C]
    change algebraMap (RatFunc F) (LaurentSeries F) (RatFunc.C a) = _
    rw [← RatFunc.algebraMap_C,
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) (LaurentSeries F),
      HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply',
      ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply F F[X] (PowerSeries F)]

/-- `ratFuncToLaurentAlgHom F` is injective. -/
theorem injective_ratFuncToLaurentAlgHom (F : Type*) [Field F] :
    Function.Injective (ratFuncToLaurentAlgHom F) :=
  RingHom.injective (ratFuncToLaurentAlgHom F).toRingHom

/-- Evaluation of `ratFuncToLaurentAlgHom` on `RatFunc.X`. -/
@[simp] theorem ratFuncToLaurentAlgHom_X (F : Type*) [Field F] :
    ratFuncToLaurentAlgHom F RatFunc.X = HahnSeries.single (1 : ℤ) (1 : F) :=
  RatFunc.coe_X

private theorem ratFuncToLaurentAlgHom_scale {F : Type*} [Field F] (c : Fˣ) (x : RatFunc F) :
    ratFuncToLaurentAlgHom F (ratFuncScale F c x) =
      TauCeti.LaurentSeries.rescale c (ratFuncToLaurentAlgHom F x) := congrArg (· x)
  (ratFunc_algHom_ext (by
    change ratFuncToLaurentAlgHom F (ratFuncScale F c RatFunc.X) =
      TauCeti.LaurentSeries.rescale c (ratFuncToLaurentAlgHom F RatFunc.X)
    rw [ratFuncScale_X, Algebra.smul_def, map_mul, (ratFuncToLaurentAlgHom F).commutes,
      ratFuncToLaurentAlgHom_X, TauCeti.LaurentSeries.rescale_single, mul_one]
    ext n
    rw [TauCeti.LaurentSeries.coeff_algebraMap_mul, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    split_ifs <;> simp) :
    (ratFuncToLaurentAlgHom F).comp (ratFuncScale F c).toAlgHom =
      (TauCeti.LaurentSeries.rescale c).toAlgHom.comp (ratFuncToLaurentAlgHom F))

/-- The $T$-adic order filtration $\mathrm{Fil}^i \mathrm{LaurentSeries}(F)$. -/
def laurentFiltration (F : Type*) [Field F] (i : ℤ) : Submodule F (LaurentSeries F) where
  carrier := {x | ∀ n < i, x.coeff n = 0}; zero_mem' _ _ := rfl
  add_mem' hx hy n hn := by simp [hx n hn, hy n hn]
  smul_mem' a x hx n hn := by simp [hx n hn]

/-- Membership characterization of `laurentFiltration`. -/
@[grind =] theorem mem_laurentFiltration_iff {F : Type*} [Field F] {i : ℤ}
    {x : LaurentSeries F} : x ∈ laurentFiltration F i ↔ ∀ n < i, x.coeff n = 0 := by rfl

/-- `laurentFiltration F` is exhaustive, separated, and decreasing. -/
theorem isExhaustiveSeparatedDecreasing_laurentFiltration (F : Type*) [Field F] :
    Submodule.IsExhaustiveSeparatedDecreasing (laurentFiltration F) :=
  ⟨fun _ _ hij _ hx n hn ↦ hx n (lt_of_lt_of_le hn hij), eq_top_iff.mpr fun x _ ↦ by
    by_cases hx : x = 0; · subst hx; exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem x.order fun n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order hn,
    eq_bot_iff.mpr fun x hx ↦ HahnSeries.ext <| funext fun n ↦
      (Submodule.mem_iInf _).mp hx (n + 1) n (by omega)⟩

/-- Rescaling preserves every step of the $T$-adic order filtration `laurentFiltration F`. -/
theorem rescale_mem_laurentFiltration {F : Type*} [Field F] (c : Fˣ) {i : ℤ}
    {x : LaurentSeries F} (hx : x ∈ laurentFiltration F i) :
    TauCeti.LaurentSeries.rescale c x ∈ laurentFiltration F i := fun n hn ↦ by
  rw [TauCeti.LaurentSeries.coeff_rescale, hx n hn, mul_zero]

private theorem laurentFiltration_mul {F : Type*} [Field F] {i j : ℤ} {x y : LaurentSeries F}
    (hx : x ∈ laurentFiltration F i) (hy : y ∈ laurentFiltration F j) :
    x * y ∈ laurentFiltration F (i + j) := fun n hn ↦ by
  rw [HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hsum : pq.1 + pq.2 = n := (Finset.mem_antidiagonal.mp hpq).2.2
  exact (lt_or_ge pq.1 i).elim (fun hp ↦ by rw [hx pq.1 hp, zero_mul])
    (fun hp ↦ by rw [hy pq.2 (by omega), mul_zero])

/-- Cyclotomic scaling action of `CyclotomicScaleGroup` on `RatFunc F` via $X \mapsto 2^g X$. -/
noncomputable instance instMulSemiringActionCyclotomicScaleRatFunc (F : Type*) [Field F]
    [CharZero F] : MulSemiringAction CyclotomicScaleGroup (RatFunc F) where
  smul g x := ratFuncScale F (twoUnit F ^ g.toInt) x
  one_smul x := by change ratFuncScale F (twoUnit F ^ (0 : ℤ)) x = x; simp [ratFuncScale_one]
  mul_smul g h x := by
    change ratFuncScale F (twoUnit F ^ (g.toInt + h.toInt)) x = _
    rw [zpow_add, ratFuncScale_mul]; rfl
  smul_zero _ := map_zero _; smul_add _ _ _ := map_add _ _ _
  smul_one _ := map_one _; smul_mul _ _ _ := map_mul _ _ _

/-- Scalar commutativity between `CyclotomicScaleGroup` and `F` on `RatFunc F`. -/
instance instSMulCommClassCyclotomicScaleRatFunc (F : Type*) [Field F] [CharZero F] :
    SMulCommClass CyclotomicScaleGroup F (RatFunc F) where
  smul_comm g a x := ratFuncScale_smul (twoUnit F ^ g.toInt) a x

/-- Cyclotomic scaling action of `CyclotomicScaleGroup` on `LaurentSeries F` via
`TauCeti.LaurentSeries.rescale`. -/
noncomputable instance instMulSemiringActionCyclotomicScaleLaurent (F : Type*) [Field F]
    [CharZero F] : MulSemiringAction CyclotomicScaleGroup (LaurentSeries F) where
  smul g x := TauCeti.LaurentSeries.rescale (twoUnit F ^ g.toInt) x
  one_smul x := by change TauCeti.LaurentSeries.rescale (twoUnit F ^ (0 : ℤ)) x = x; simp
  mul_smul g h x := by
    change TauCeti.LaurentSeries.rescale (twoUnit F ^ (g.toInt + h.toInt)) x = _
    rw [zpow_add, map_mul]; rfl
  smul_zero _ := map_zero _; smul_add _ _ _ := map_add _ _ _
  smul_one _ := map_one _; smul_mul _ _ _ := map_mul _ _ _

/-- Scalar commutativity between `CyclotomicScaleGroup` and `F` on `LaurentSeries F`. -/
instance instSMulCommClassCyclotomicScaleLaurent (F : Type*) [Field F] [CharZero F] :
    SMulCommClass CyclotomicScaleGroup F (LaurentSeries F) where
  smul_comm g a x := by
    ext n
    change (TauCeti.LaurentSeries.rescale (twoUnit F ^ g.toInt) (a • x)).coeff n =
      (a • TauCeti.LaurentSeries.rescale (twoUnit F ^ g.toInt) x).coeff n
    rw [TauCeti.LaurentSeries.coeff_rescale, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
      TauCeti.LaurentSeries.coeff_rescale, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- Algebra-scalar commutativity between `CyclotomicScaleGroup` and `F` on `LaurentSeries F`. -/
instance instSMulCommClassCyclotomicScaleLaurentAlg (F : Type*) [Field F] [CharZero F] :
    @SMulCommClass CyclotomicScaleGroup F (LaurentSeries F) _ Algebra.toSMul :=
  @SMulCommClass.mk _ _ _ _ Algebra.toSMul fun g a x ↦ by
    ext n; change (TauCeti.LaurentSeries.rescale (twoUnit F ^ g.toInt)
        (algebraMap F (LaurentSeries F) a * x)).coeff n = (algebraMap F (LaurentSeries F) a *
      TauCeti.LaurentSeries.rescale (twoUnit F ^ g.toInt) x).coeff n
    rw [TauCeti.LaurentSeries.coeff_rescale, TauCeti.LaurentSeries.coeff_algebraMap_mul,
      TauCeti.LaurentSeries.coeff_algebraMap_mul, TauCeti.LaurentSeries.coeff_rescale,
      mul_left_comm]

private theorem laurentRescale_fixed_coeff_eq_zero {F : Type*} [Field F] {c : Fˣ}
    {f : LaurentSeries F} {n : ℤ} (hfix : TauCeti.LaurentSeries.rescale c f = f)
    (hc : c ^ n ≠ 1) : f.coeff n = 0 := by
  have hcoeff := congrArg (fun g : LaurentSeries F ↦ g.coeff n) hfix
  rw [TauCeti.LaurentSeries.coeff_rescale] at hcoeff
  have hsub : (((c ^ n : Fˣ) : F) - 1) * f.coeff n = 0 := by rw [sub_mul, one_mul, hcoeff, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦ hc (Units.ext (sub_eq_zero.mp h0))

private theorem laurent_periodFixed_eq_algebraMap {F : Type*} [Field F] [CharZero F]
    (k : periodFixedField CyclotomicScaleGroup F (LaurentSeries F)) :
    (k : LaurentSeries F) = algebraMap F (LaurentSeries F) ((k : LaurentSeries F).coeff 0) := by
  ext n; by_cases hn : n = 0
  · subst hn; simpa using (TauCeti.LaurentSeries.coeff_algebraMap_mul
      ((k : LaurentSeries F).coeff 0) (1 : LaurentSeries F) 0).symm
  · have hc0 : (algebraMap F (LaurentSeries F) ((k : LaurentSeries F).coeff 0)).coeff n = 0 := by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]
    rw [hc0]
    have hfix : TauCeti.LaurentSeries.rescale (twoUnit F) (k : LaurentSeries F) = k := by
      have h : TauCeti.LaurentSeries.rescale (twoUnit F ^ (1 : ℤ)) (k : LaurentSeries F) = k :=
        k.2 ⟨1⟩; rwa [zpow_one] at h
    exact laurentRescale_fixed_coeff_eq_zero hfix (natCast_unit_zpow_ne_one (F := F) le_rfl hn)

private theorem ratFunc_periodFixed_eq_algebraMap {F : Type*} [Field F] [CharZero F]
    (k : periodFixedField CyclotomicScaleGroup F (RatFunc F)) :
    (k : RatFunc F) =
      algebraMap F (RatFunc F) ((ratFuncToLaurentAlgHom F (k : RatFunc F)).coeff 0) := by
  apply injective_ratFuncToLaurentAlgHom F; rw [(ratFuncToLaurentAlgHom F).commutes]
  exact laurent_periodFixed_eq_algebraMap ⟨ratFuncToLaurentAlgHom F (k : RatFunc F), fun g ↦ by
    change TauCeti.LaurentSeries.rescale (twoUnit F ^ g.toInt)
        (ratFuncToLaurentAlgHom F (k : RatFunc F)) = ratFuncToLaurentAlgHom F (k : RatFunc F)
    rw [← ratFuncToLaurentAlgHom_scale]; exact congrArg (ratFuncToLaurentAlgHom F) (k.2 g)⟩

private theorem ratFunc_algebraMap_coeff_zero {F : Type*} [Field F] (a : F) :
    (ratFuncToLaurentAlgHom F (algebraMap F (RatFunc F) a)).coeff 0 = a := by
  rw [(ratFuncToLaurentAlgHom F).commutes]
  simpa using TauCeti.LaurentSeries.coeff_algebraMap_mul a (1 : LaurentSeries F) 0

/-- Over characteristic-zero $F$, `CyclotomicScaleGroup`-invariants of $\mathrm{RatFunc}(F)$
are canonically $F$-isomorphic to $F$. -/
noncomputable def ratFuncFixedEquiv (F : Type*) [Field F] [CharZero F] :
    periodFixedField CyclotomicScaleGroup F (RatFunc F) ≃ₐ[F] F where
  toFun k := (ratFuncToLaurentAlgHom F (k : RatFunc F)).coeff 0; invFun a := algebraMap F _ a
  left_inv k := Subtype.ext (ratFunc_periodFixed_eq_algebraMap k).symm
  right_inv := ratFunc_algebraMap_coeff_zero
  map_mul' x y := by
    have hx := ratFunc_periodFixed_eq_algebraMap x; have hy := ratFunc_periodFixed_eq_algebraMap y
    change (ratFuncToLaurentAlgHom F (x.1 * y.1)).coeff 0 = _
    conv_lhs => rw [hx, hy, ← map_mul, (ratFuncToLaurentAlgHom F).commutes]
    simpa using TauCeti.LaurentSeries.coeff_algebraMap_mul
      ((ratFuncToLaurentAlgHom F x.1).coeff 0 * (ratFuncToLaurentAlgHom F y.1).coeff 0) 1 0
  map_add' x y := by change (ratFuncToLaurentAlgHom F (x.1 + y.1)).coeff 0 = _; simp [map_add]
  commutes' := ratFunc_algebraMap_coeff_zero

/-- Forward evaluation of `ratFuncFixedEquiv`. -/
@[simp, grind =] theorem ratFuncFixedEquiv_apply (F : Type*) [Field F] [CharZero F]
    (k : periodFixedField CyclotomicScaleGroup F (RatFunc F)) :
    ratFuncFixedEquiv F k = (ratFuncToLaurentAlgHom F (k : RatFunc F)).coeff 0 := by rfl

/-- Inverse evaluation of `ratFuncFixedEquiv`. -/
@[simp, grind =] theorem ratFuncFixedEquiv_symm_apply (F : Type*) [Field F] [CharZero F]
    (a : F) : (ratFuncFixedEquiv F).symm a = algebraMap F _ a := by rfl

/-- Crystalline period pair `(RatFunc F, LaurentSeries F)` with Frobenius $X \mapsto c X$ and
cyclotomic Galois scaling $X \mapsto 2^g X$. -/
noncomputable def laurentCrystallinePeriodPair {F : Type*} [Field F] [CharZero F] (c : Fˣ) :
    CrystallinePeriodPair F CyclotomicScaleGroup (RatFunc F) (LaurentSeries F) where
  frob := (ratFuncScale F c).toRingEquiv; frob_algebraMap a := (ratFuncScale F c).commutes a
  frob_comm_smul g b := by
    change ratFuncScale F c (ratFuncScale F (twoUnit F ^ g.toInt) b) =
      ratFuncScale F (twoUnit F ^ g.toInt) (ratFuncScale F c b)
    rw [← ratFuncScale_mul, ← ratFuncScale_mul, mul_comm]
  embed := ratFuncToLaurentAlgHom F; embed_smul _ _ := ratFuncToLaurentAlgHom_scale _ _
  fil i := @Submodule.mk F (LaurentSeries F) _ _ Algebra.toModule
    { carrier := {x | ∀ n < i, x.coeff n = 0}, zero_mem' := fun _ _ ↦ rfl,
      add_mem' := fun hx hy n hn ↦ by simp [hx n hn, hy n hn] }
    fun a _ hx n hn ↦ by
      change (algebraMap F (LaurentSeries F) a * _).coeff n = 0
      rw [TauCeti.LaurentSeries.coeff_algebraMap_mul, hx n hn, mul_zero]
  fil_smul _ _ _ hx := rescale_mem_laurentFiltration _ hx
  fil_exhaustiveSeparatedDecreasing :=
    ⟨fun _ _ hij _ hx n hn ↦ hx n (lt_of_lt_of_le hn hij), eq_top_iff.mpr fun x _ ↦ by
      by_cases hx : x = 0
      · subst hx; exact @Submodule.zero_mem F (LaurentSeries F) _ _ Algebra.toModule _
      · exact @Submodule.mem_iSup_of_mem _ _ _ _ Algebra.toModule ℤ x _ x.order
          fun n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order hn,
      eq_bot_iff.mpr fun x hx ↦ HahnSeries.ext <| funext fun n ↦
        (@Submodule.mem_iInf _ _ _ _ Algebra.toModule ℤ _ x).mp hx (n + 1) n (by omega)⟩
  fil_mul_periodFixed i k x hx n hn := by
    rw [laurent_periodFixed_eq_algebraMap k, TauCeti.LaurentSeries.coeff_algebraMap_mul,
      hx n hn, mul_zero]

private theorem single_one_ne_zero {F : Type*} [Field F] :
    HahnSeries.single (1 : ℤ) (1 : F) ≠ 0 := fun h0 ↦ by
  have := congrArg (fun f : LaurentSeries F ↦ f.coeff 1) h0; simp at this

private theorem single_one_zpow {F : Type*} [Field F] (r : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : F)) ^ r = HahnSeries.single r 1 := by
  induction r using Int.induction_on with
  | zero => simp [HahnSeries.single_zero_one]
  | succ i ih =>
    rw [zpow_add₀ single_one_ne_zero, ih, zpow_one, HahnSeries.single_mul_single, one_mul]
  | pred i ih => rw [sub_eq_add_neg, zpow_add₀ single_one_ne_zero, ih, zpow_neg, zpow_one,
      inv_eq_of_mul_eq_one_left (by
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]),
      HahnSeries.single_mul_single, one_mul]

private theorem mem_laurentFiltration_iff_single_mul {F : Type*} [Field F] (i r : ℤ)
    (x : LaurentSeries F) : x ∈ laurentFiltration F i ↔
      HahnSeries.single (1 : ℤ) (1 : F) ^ r * x ∈ laurentFiltration F (i + r) := by
  rw [single_one_zpow, mem_laurentFiltration_iff, mem_laurentFiltration_iff]
  exact ⟨fun hx n hn ↦ by rw [show n = (n - r) + r by omega, HahnSeries.coeff_single_mul_add,
      one_mul, hx (n - r) (by omega)],
    fun h m hm ↦ by simpa [HahnSeries.coeff_single_mul_add] using h (m + r) (by omega)⟩

private theorem ratFunc_X_ne_zero {F : Type*} [Field F] :
    (RatFunc.X : RatFunc F) ≠ 0 := fun h0 ↦ by
  rw [← RatFunc.algebraMap_X] at h0; exact Polynomial.X_ne_zero
    (IsFractionRing.injective F[X] (RatFunc F) (h0.trans (map_zero _).symm))

/-- Fontaine period element $t = X \in \mathrm{RatFunc}(F)^\times$ satisfying $\varphi(t) = p t$
and the fundamental exact sequence property for `laurentCrystallinePeriodPair`. -/
noncomputable def laurentFontainePeriodElement (p : ℕ) {F : Type*} [Field F] [CharZero F]
    (hp : 2 ≤ p) : HasFontainePeriodElement p
      (laurentCrystallinePeriodPair (Units.mk0 (p : F) (Nat.cast_ne_zero.mpr (by omega)))) where
  t := Units.mk0 RatFunc.X ratFunc_X_ne_zero
  fil_mul hx hy := laurentFiltration_mul hx hy
  frob_t := by
    change ratFuncScale F (Units.mk0 (p : F) _) RatFunc.X = (p : RatFunc F) * RatFunc.X
    rw [ratFuncScale_X, Algebra.smul_def, Units.val_mk0, map_natCast]
  one_mem_fil_zero _ hn := by simp [HahnSeries.coeff_one, ne_of_lt hn]
  fil_inv_mem_zero x hx := by
    by_cases hx0 : x = 0; · subst hx0; simp
    · have hlt : x.order < 1 := by
        rw [HahnSeries.order_lt_iff_exists hx0]; by_contra hnot; push Not at hnot; exact hx hnot
      have hord : x.order + x⁻¹.order = 0 := by
        rw [← HahnSeries.order_mul hx0 (inv_ne_zero hx0), mul_inv_cancel₀ hx0,
          HahnSeries.order_one]
      exact fun m hm ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  fil_shift i r x := by
    change x ∈ laurentFiltration F i ↔
      (ratFuncToLaurentAlgHom F (RatFunc.X : RatFunc F)) ^ r * x ∈ laurentFiltration F (i + r)
    rw [ratFuncToLaurentAlgHom_X]; exact mem_laurentFiltration_iff_single_mul i r x
  be_inter_fil_one_eq_zero x hfrob hfil := by
    apply injective_ratFuncToLaurentAlgHom F; rw [map_zero]
    refine HahnSeries.ext <| funext fun n ↦ ?_
    by_cases hn : n = 0; · subst hn; exact (mem_laurentFiltration_iff.mp hfil) 0 (by omega)
    · let pu : Fˣ := Units.mk0 (p : F) (Nat.cast_ne_zero.mpr (by omega))
      exact laurentRescale_fixed_coeff_eq_zero
        ((ratFuncToLaurentAlgHom_scale pu x).symm.trans (congrArg (ratFuncToLaurentAlgHom F) hfrob))
        (natCast_unit_zpow_ne_one (F := F) hp hn)

/-- $p$-adic Laurent-series crystalline period pair with $\varphi(X) = p X$. -/
noncomputable def padicLaurentCrystallinePeriodPair (p : ℕ) [hp : Fact p.Prime] :
    CrystallinePeriodPair ℚ_[p] CyclotomicScaleGroup (RatFunc ℚ_[p]) (LaurentSeries ℚ_[p]) :=
  laurentCrystallinePeriodPair (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero))

/-- The $1$-dimensional cyclotomic scaling representation $g \mapsto 2^{-r g}$ on $F$. -/
def laurentCyclotomicRep (F : Type*) [Field F] [CharZero F] (r : ℤ) :
    Representation F CyclotomicScaleGroup F where
  toFun g := LinearMap.mul F F ((twoUnit F ^ (-r * g.toInt) : Fˣ) : F)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_add, zpow_add]

/-- Evaluation of `laurentCyclotomicRep`. -/
@[simp, grind =] theorem laurentCyclotomicRep_apply (F : Type*) [Field F] [CharZero F] (r : ℤ)
    (g : CyclotomicScaleGroup) (x : F) :
    laurentCyclotomicRep F r g x = ((twoUnit F ^ (-r * g.toInt) : Fˣ) : F) * x := by rfl

/-- The sign character representation $g \mapsto (-1)^g$ on $F$. -/
def laurentNegOneRep (F : Type*) [Field F] :
    Representation F CyclotomicScaleGroup F where
  toFun g := LinearMap.mul F F (((-1 : Fˣ) ^ g.toInt : Fˣ) : F)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [zpow_add]

/-- Evaluation of `laurentNegOneRep`. -/
@[simp, grind =] theorem laurentNegOneRep_apply (F : Type*) [Field F]
    (g : CyclotomicScaleGroup) (x : F) :
    laurentNegOneRep F g x = (((-1 : Fˣ) ^ g.toInt : Fˣ) : F) * x := by rfl

/-- The $p$-adic valuation on `periodFixedField CyclotomicScaleGroup ℚ_[p] (RatFunc ℚ_[p])`
pulled back along `ratFuncFixedEquiv ℚ_[p]`. -/
noncomputable def laurentPadicAddValuation (p : ℕ) [hp : Fact p.Prime] :
    AddValuation (periodFixedField CyclotomicScaleGroup ℚ_[p] (RatFunc ℚ_[p])) (WithTop ℤ) :=
  (Padic.addValuation (p := p)).comap (ratFuncFixedEquiv ℚ_[p]).toRingHom

/-- Evaluation of `laurentPadicAddValuation`. -/
@[simp, grind =] theorem laurentPadicAddValuation_apply (p : ℕ) [hp : Fact p.Prime]
    (k : periodFixedField CyclotomicScaleGroup ℚ_[p] (RatFunc ℚ_[p])) :
    laurentPadicAddValuation p k = Padic.addValuation (ratFuncFixedEquiv ℚ_[p] k) := by rfl

private theorem isUnramified_laurentPadicAddValuation (p : ℕ) [hp : Fact p.Prime] :
    (laurentPadicAddValuation p).IsUnramifiedPadicValuation p
      (padicLaurentCrystallinePeriodPair p).fixedFieldFrobenius.toRingHom := by
  rw [AddValuation.isUnramifiedPadicValuation_iff]; refine ⟨?_, fun k ↦ ?_⟩
  · rw [laurentPadicAddValuation_apply, map_natCast]
    exact (AddValuation.isUnramifiedPadicValuation_padic p).1
  · exact congrArg (laurentPadicAddValuation p) <| Subtype.ext <| by
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        CrystallinePeriodPair.coe_fixedFieldFrobenius_apply]
      rw [ratFunc_periodFixed_eq_algebraMap k,
        (padicLaurentCrystallinePeriodPair p).frob_algebraMap]

private theorem ratFunc_smul_X_zpow (F : Type*) [Field F] [CharZero F]
    (g : CyclotomicScaleGroup) (r : ℤ) : g • ((RatFunc.X : RatFunc F) ^ r) =
      ((twoUnit F ^ (r * g.toInt) : Fˣ) : F) • ((RatFunc.X : RatFunc F) ^ r) := by
  have hg1 : g • (RatFunc.X : RatFunc F) =
      ((twoUnit F ^ g.toInt : Fˣ) : F) • (RatFunc.X : RatFunc F) := ratFuncScale_X _
  rw [← MulSemiringAction.toRingHom_apply, map_zpow₀, MulSemiringAction.toRingHom_apply, hg1,
    Algebra.smul_def, mul_zpow, ← map_zpow₀, ← Units.val_zpow_eq_zpow_val, ← zpow_mul,
    mul_comm g.toInt r, Units.val_zpow_eq_zpow_val, ← Algebra.smul_def]

/-- Admissibility and weak admissibility of the $p$-adic cyclotomic representation
`laurentCyclotomicRep ℚ_[p] r`: it is `(RatFunc ℚ_[p])`-admissible and induces a crystalline,
weakly admissible filtered $(\varphi, N)$-module of equal Hodge and Newton endpoints $r$. -/
theorem isWeaklyAdmissible_laurentCyclotomicRep (p : ℕ) [hp : Fact p.Prime] (r : ℤ) :
    ∃ hAdm : IsPeriodAdmissible (RatFunc ℚ_[p]) (laurentCyclotomicRep ℚ_[p] r),
      let P := padicLaurentCrystallinePeriodPair p; let _ := P.fixedFieldAlgebra
      let _ := finiteDimensional_fontaineDieudonne (RatFunc ℚ_[p]) (laurentCyclotomicRep ℚ_[p] r)
      let M := crystallineFilteredPhiModule p P (laurentCyclotomicRep ℚ_[p] r) hAdm
      M.IsCrystalline ∧ M.hodgeEndpoint = r ∧
        M.newtonEndpoint (laurentPadicAddValuation p) = r ∧
        M.IsWeaklyAdmissible (laurentPadicAddValuation p) := by
  let P := padicLaurentCrystallinePeriodPair p; let ρ := laurentCyclotomicRep ℚ_[p] r
  let d : fontaineDieudonne (RatFunc ℚ_[p]) ρ :=
    ⟨((RatFunc.X : RatFunc ℚ_[p]) ^ r) ⊗ₜ[ℚ_[p]] 1, (mem_fontaineDieudonne_iff _).mpr fun g ↦ by
      rw [periodDiagLin_tmul, laurentCyclotomicRep_apply, mul_one, ratFunc_smul_X_zpow,
        TensorProduct.smul_tmul, smul_eq_mul, ← Units.val_mul, ← zpow_add, neg_mul,
        add_neg_cancel, zpow_zero, Units.val_one]⟩
  have hd_ne : d ≠ 0 := fun h0 ↦ zpow_ne_zero r ratFunc_X_ne_zero <| by
    simpa [d] using congrArg (TensorProduct.rid ℚ_[p] _) (congrArg Subtype.val h0)
  have _ := finiteDimensional_fontaineDieudonne (RatFunc ℚ_[p]) ρ
  have hAdm : IsPeriodAdmissible (RatFunc ℚ_[p]) ρ := ⟨inferInstance, by
    have hle := finrank_fontaineDieudonne_le (B := RatFunc ℚ_[p]) ρ
    have hne0 : Module.finrank (periodFixedField CyclotomicScaleGroup ℚ_[p] (RatFunc ℚ_[p]))
        (fontaineDieudonne (RatFunc ℚ_[p]) ρ) ≠ 0 := Submodule.finrank_eq_zero.not.mpr fun hb ↦
      hd_ne (Subtype.ext ((Submodule.eq_bot_iff _).mp hb d.1 d.2))
    rw [Module.finrank_self] at hle ⊢; omega⟩
  refine ⟨hAdm, ?_⟩; let _ := P.fixedFieldAlgebra
  let H := laurentFontainePeriodElement p (F := ℚ_[p]) hp.out.two_le
  have hfrobX : P.frob (RatFunc.X : RatFunc ℚ_[p]) = (p : RatFunc ℚ_[p]) * RatFunc.X := H.frob_t
  have hfrob_d : fontaineFrobenius P ρ d =
      (((p : periodFixedField CyclotomicScaleGroup ℚ_[p] (RatFunc ℚ_[p])) ^ r * 1) • d) :=
    Subtype.ext <| by
      rw [coe_fontaineFrobenius_apply, SetLike.val_smul, mul_one]
      dsimp only [d]; rw [fontaineFrobeniusOnTensor_tmul, ← RingEquiv.coe_toRingHom, map_zpow₀,
        RingEquiv.coe_toRingHom, hfrobX, mul_zpow]
      let K₀ := periodFixedField CyclotomicScaleGroup ℚ_[p] (RatFunc ℚ_[p])
      have htmul : ∀ (c : K₀) (x : RatFunc ℚ_[p]),
          c • (x ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) = (K₀.val c * x) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) :=
        fun _ _ ↦ rfl
      rw [htmul, map_zpow₀, map_natCast]
  have hEnd := hodgeEndpoint_eq_newtonEndpoint_and_isWeaklyAdmissible_of_rankOne H
    (Module.finrank_self ℚ_[p]) ρ hAdm (laurentPadicAddValuation p)
    (isUnramified_laurentPadicAddValuation p) (n := r) (u := 1)
    (by simp [AddValuation.map_one]) ⟨1, by simp [H.one_mem_fil_zero]⟩ ⟨d, hd_ne, hfrob_d⟩
  exact ⟨isCrystalline_crystallineFilteredPhiModule p P ρ hAdm, hEnd.1, hEnd.2.1, hEnd.2.2⟩

private theorem negOne_laurent_vanish {F : Type*} [Field F] [CharZero F] (b : RatFunc F)
    (hb : ratFuncScale F (twoUnit F) b = -b) : b = 0 := by
  apply injective_ratFuncToLaurentAlgHom F; rw [map_zero]
  refine HahnSeries.ext <| funext fun n ↦ ?_
  have h := congrArg (fun f : LaurentSeries F ↦ f.coeff n)
    ((ratFuncToLaurentAlgHom_scale (twoUnit F) b).symm.trans (by rw [hb, map_neg]))
  rw [TauCeti.LaurentSeries.coeff_rescale, HahnSeries.coeff_neg] at h
  have hadd : (((twoUnit F ^ n : Fˣ) : F) + 1) * (ratFuncToLaurentAlgHom F b).coeff n = 0 := by
    rw [add_mul, one_mul, h, neg_add_cancel]
  exact (mul_eq_zero.mp hadd).resolve_left fun hn' ↦
    twoUnit_zpow_ne_neg_one n (eq_neg_iff_add_eq_zero.mpr hn')

/-- The sign representation `laurentNegOneRep F` has trivial Dieudonné module
$D_{\mathrm{cris}}(V) = \perp$. -/
theorem fontaineDieudonne_laurentNegOneRep_eq_bot (F : Type*) [Field F] [CharZero F] :
    fontaineDieudonne (RatFunc F) (laurentNegOneRep F) = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]; rw [mem_fontaineDieudonne_iff] at hz
  let e := TensorProduct.rid F (RatFunc F)
  have hb_eq : ∀ w : RatFunc F ⊗[F] F, e (periodDiagLin (RatFunc F) (laurentNegOneRep F) ⟨1⟩ w) =
      -(ratFuncScale F (twoUnit F) (e w)) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul r a =>
      simp only [periodDiagLin_tmul, laurentNegOneRep_apply, zpow_one, Units.val_neg,
        Units.val_one, neg_mul, one_mul, e, TensorProduct.rid_tmul]
      have hsmul : ({ toInt := 1 } : CyclotomicScaleGroup) • r =
          ratFuncScale F (twoUnit F ^ (1 : ℤ)) r := rfl
      rw [neg_smul, hsmul, zpow_one, ratFuncScale_smul]
    | add _ _ hx hy => simp only [map_add, hx, hy, neg_add]
  have hfix : ratFuncScale F (twoUnit F) (e z) = -(e z) :=
    neg_eq_iff_eq_neg.mp ((hb_eq z).symm.trans (congrArg e (hz ⟨1⟩)))
  exact e.injective (by simp [negOne_laurent_vanish (e z) hfix])

/-- Negative witness: the sign representation `laurentNegOneRep F` is not
`(RatFunc F)`-admissible. -/
theorem not_isPeriodAdmissible_laurentNegOneRep (F : Type*) [Field F] [CharZero F] :
    ¬ IsPeriodAdmissible (RatFunc F) (laurentNegOneRep F) := fun hAdm ↦ by
  have _ := finiteDimensional_fontaineDieudonne (RatFunc F) (laurentNegOneRep F)
  have h0 : Module.finrank (periodFixedField CyclotomicScaleGroup F (RatFunc F))
      (fontaineDieudonne (RatFunc F) (laurentNegOneRep F)) = 0 :=
    Submodule.finrank_eq_zero.mpr (fontaineDieudonne_laurentNegOneRep_eq_bot F)
  have h1 := hAdm.2; rw [h0, Module.finrank_self] at h1; exact zero_ne_one h1

end LaurentRealizations

end PadicHodge

end PaperLib
