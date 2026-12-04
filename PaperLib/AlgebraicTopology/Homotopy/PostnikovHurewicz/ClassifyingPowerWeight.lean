/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import PaperLib.AlgebraicTopology.EilenbergMacLane.DoldKanModel
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Functoriality
public import TauCeti.AlgebraicTopology.Singular.Basic

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.CyclicPowerWeight
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightProduct
import TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison
import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic
import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Power-Map Eigenweights on Group Homology `H_q(G, R)` and Classifying Spaces `K(G, 1)`

For any commutative group `G` and integer `k : ℤ`, let `zpowGroupHom G k : G →* G` be the `k`-th
power endomorphism `g ↦ g ^ k`. This module proves the full degree-`m = 1` Power-Map Eigenweight
Theorem on group homology `H_q(G, R)` and transfers it to singular homology `H_q(X; R)` of
Milnor's classifying space `BG`, every topological `K(G, 1)` space (including the functorial
Dold--Kan model `doldKanSpace (Multiplicative A) 1`), and the bar model `emBarSSet G 1`:

* **Degree `1`**: `(ψ_k)_* = k • 𝟙` on `H₁(G, R)` for every commutative group `G` and every
  commutative ring `R`.
* **Finite cyclic groups**: `(ψ_k)_* = k^j • 𝟙` on `H_{2j-1}(G, R)` (`j ≥ 1`) and on
  `H_{2j}(G, R)` for every commutative ring `R`.
* **Free abelian groups**: `(ψ_k)_* = k^q • 𝟙` on `H_q(ℤ^d, R)`.
* **General commutative groups (zero weight-`1` component in `q ≥ 2`)**: for every commutative
  group `G`, every `k : ℤ`, every `q ≥ 2`, and every commutative ring `R` in which nonzero
  natural numbers are non-zerodivisors (in particular `R = ℤ` and `R = ℤ_{(r)}`),
  `∏_{w=2}^q ((ψ_k)_* - k^w) = 0` on `H_q(G, R)`.
* **Singular homology of classifying spaces and `K(G, 1)` models**: for every commutative group
  `G`, every topological Eilenberg--Mac Lane space `K(G, 1)` (in particular `classifyingSpace G`
  and the Dold--Kan model `doldKanSpace (Multiplicative A) 1`), `k : ℤ`, `q ≥ 2`, and regular
  coefficient ring `R`, `∏_{w=2}^q (φ_* - k^w) = 0` on `H_q(X; R)`.
* **Concrete ground checks & sharpness**: explicit verification on `H₁(ℤ, ℤ)` and `H₃(ℤ/5, ℤ)`,
  and sharpness on `H₂(ℤ/5, ZMod 5)` where `(ψ_k)_* = k • 𝟙` has pure weight `1`.

## References

* D. Arlettaz, *The Hurewicz homomorphism in algebraic K-theory*, K-Theory **6** (1992), 347–361.
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapters I, III, and V.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.B.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. (2) **58**
  (1953), 258–294.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Representation TauCeti
open scoped TensorProduct Topology Topology.Homotopy

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.CyclicPowerWeight
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightProduct

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ClassifyingPowerWeight

/-! ### 1. Transport along group isomorphisms -/

private theorem groupHomologyZpowMap_eq_of_mulEquiv (R : Type u) [CommRing R] {G H : Type u}
    [CommGroup G] [CommGroup H] (e : G ≃* H) (k : ℤ) (q : ℕ) (c : R)
    (hH : groupHomologyZpowMap R H k q = c • 𝟙 _) :
    groupHomologyZpowMap R G k q = c • 𝟙 _ := by
  let iso := groupHomology.mapIso (A := Rep.trivial R G R) (B := Rep.trivial R H R) e
    (LinearEquiv.refl R R) (fun _ ↦ by
      ext
      simp) q
  have hnat : groupHomologyZpowMap R G k q ≫ iso.hom = iso.hom ≫ groupHomologyZpowMap R H k q :=
    groupHomologyZpowMap_naturality R (e : G →* H) k q
  rw [hH, Linear.comp_smul, Category.comp_id, ← Category.id_comp iso.hom,
    ← Linear.smul_comp] at hnat
  exact (cancel_mono iso.hom).1 hnat

private theorem aeval_weightAnnPoly_of_mulEquiv (R : Type u) [CommRing R] {G H : Type u}
    [CommGroup G] [CommGroup H] (e : G ≃* H) (k : ℤ) (q : ℕ)
    (hH : Polynomial.aeval (groupHomologyZpowMap R H k q).hom (weightAnnPoly R k q) = 0) :
    Polynomial.aeval (groupHomologyZpowMap R G k q).hom (weightAnnPoly R k q) = 0 := by
  let iso := groupHomology.mapIso (A := Rep.trivial R G R) (B := Rep.trivial R H R) e
    (LinearEquiv.refl R R) (fun _ ↦ by
      ext
      simp) q
  have hnat : groupHomologyZpowMap R G k q ≫ iso.hom = iso.hom ≫ groupHomologyZpowMap R H k q :=
    groupHomologyZpowMap_naturality R (e : G →* H) k q
  have hcomm : iso.hom.hom.comp (groupHomologyZpowMap R G k q).hom =
      (groupHomologyZpowMap R H k q).hom.comp iso.hom.hom :=
    (ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom hnat).trans (ModuleCat.hom_comp _ _))
  have hc := comp_aeval_of_comm (R := R) iso.hom.hom hcomm (weightAnnPoly R k q)
  rw [hH, LinearMap.zero_comp] at hc
  apply LinearMap.ext
  intro x
  apply (ModuleCat.mono_iff_injective iso.hom).1 inferInstance
  exact (LinearMap.congr_fun hc x).trans (map_zero _).symm

/-! ### 2. Degree `1` and finite cyclic classifying spaces -/

/-- On `H₁(G, R)` for any commutative group `G` and commutative ring `R`, the `k`-th power map
acts as multiplication by `k`. -/
theorem groupHomologyZpowMap_one (R : Type u) [CommRing R] (G : Type u) [CommGroup G] (k : ℤ) :
    groupHomologyZpowMap R G k 1 = k • 𝟙 (groupHomology (Rep.trivial R G R) 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  apply (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial R G R)).injective
  have hmap := TauCeti.groupHomology.H1AddEquivOfIsTrivial_map (R := R)
    (A := Rep.trivial R G R) (B := Rep.trivial R G R) (zpowGroupHom G k)
    (trivialResHom R (zpowGroupHom G k)) y
  change (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial R G R))
      (groupHomology.map (zpowGroupHom G k) (trivialResHom R (zpowGroupHom G k)) 1 y) = _
  rw [hmap]
  simp only [ModuleCat.hom_zsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    map_zsmul]
  generalize groupHomology.H1AddEquivOfIsTrivial (Rep.trivial R G R) y = t
  induction t using TensorProduct.inductionOn with
  | tmul x a =>
    obtain ⟨g, rfl⟩ : ∃ g : G, Additive.ofMul (Group.Abelianization.of g) = x :=
      QuotientGroup.mk'_surjective _ x.toMul
    simp only [TensorProduct.map_tmul, AddMonoidHom.coe_toIntLinearMap,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of,
      PureWeightResolution.zpowGroupHom_apply, map_zpow]
    change (k • Additive.ofMul (Group.Abelianization.of g)) ⊗ₜ[ℤ] a = _
    rw [TensorProduct.smul_tmul']
  | add t₁ t₂ h₁ h₂ => rw [map_add, smul_add, h₁, h₂]

/-! ### 3. Finite products, free abelian groups, and finitely generated abelian groups -/

private def finPiSuccMulEquiv {m : ℕ} {F : Fin (m + 1) → Type u} [∀ a, CommGroup (F a)] :
    ((a : Fin (m + 1)) → F a) ≃* F 0 × ((a : Fin m) → F a.succ) where
  toFun f := (f 0, fun a ↦ f a.succ)
  invFun p a := Fin.cases p.1 p.2 a
  left_inv f := by
    ext a
    refine Fin.cases rfl (fun _ ↦ rfl) a
  right_inv _ := Prod.ext rfl rfl
  map_mul' _ _ := Prod.ext rfl rfl

private theorem exists_mulEquiv_pureWeightRes_finPi (R : Type u) [CommRing R] :
    ∀ (m : ℕ) (F : Fin m → Type u) [∀ a, CommGroup (F a)],
      (∀ a, Nonempty (PureWeightRes R (F a))) →
      ∃ (K : Type u) (_ : CommGroup K),
        Nonempty (((a : Fin m) → F a) ≃* K) ∧ Nonempty (PureWeightRes R K) := by
  intro m
  induction m with
  | zero =>
    intro F _ _
    refine ⟨PUnit.{u + 1}, inferInstance, ⟨{
      toFun _ := PUnit.unit
      invFun _ a := a.elim0
      left_inv f := funext fun a ↦ a.elim0
      right_inv _ := rfl
      map_mul' _ _ := rfl }⟩, ⟨pureWeightResPUnit R⟩⟩
  | succ m ih =>
    intro F _ hF
    obtain ⟨K', hK', ⟨e'⟩, ⟨WK'⟩⟩ := ih (fun a ↦ F a.succ) fun a ↦ hF a.succ
    obtain ⟨W0⟩ := hF 0
    refine ⟨F 0 × K', inferInstance,
      ⟨finPiSuccMulEquiv.trans (MulEquiv.prodCongr (MulEquiv.refl (F 0)) e')⟩,
      ⟨pureWeightResProd W0 WK'⟩⟩

private theorem exists_mulEquiv_pureWeightRes_finPi_succ_of_isPureDeg (R : Type u) [CommRing R] :
    ∀ (m : ℕ) (F : Fin (m + 1) → Type u) [∀ a, CommGroup (F a)]
      (W : ∀ a, PureWeightRes R (F a)), (∀ a, (W a).IsPureDeg) →
      ∃ (K : Type u) (_ : CommGroup K),
        Nonempty (((a : Fin (m + 1)) → F a) ≃* K) ∧
        ∃ WK : PureWeightRes R K, WK.IsPureDeg := by
  intro m
  induction m with
  | zero =>
    intro F _ W hW
    refine ⟨F 0, inferInstance, ⟨{
      toFun f := f 0
      invFun x a := cast (congrArg F (Fin.ext (by omega))) x
      left_inv f := by
        funext a
        exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq f (Fin.ext (by omega))))
      right_inv _ := rfl
      map_mul' _ _ := rfl }⟩, W 0, hW 0⟩
  | succ m ih =>
    intro F _ W hW
    obtain ⟨K', hK', ⟨e'⟩, WK', hWK'⟩ := ih (fun a ↦ F a.succ) (fun a ↦ W a.succ) fun a ↦ hW a.succ
    refine ⟨F 0 × K', inferInstance,
      ⟨finPiSuccMulEquiv.trans (MulEquiv.prodCongr (MulEquiv.refl (F 0)) e')⟩,
      pureWeightResProd (W 0) WK', pureWeightResProd_isPureDeg (hW 0) hWK'⟩

private def pureWeightResULiftInt (R : Type u) [CommRing R] :
    PureWeightRes R (ULift.{u} (Multiplicative ℤ)) :=
  pureWeightResInfiniteCyclic R (ULift.up (Multiplicative.ofAdd (1 : ℤ)))
    (fun ⟨x⟩ ↦ ⟨Multiplicative.toAdd x, by
      change ULift.up (Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd x) = ULift.up x
      congr 1
      rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd]⟩)
    (fun hfin ↦ by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin
      obtain ⟨n, hn, hpow⟩ := hfin
      have h1 : (Multiplicative.ofAdd (1 : ℤ)) ^ n = 1 := congrArg ULift.down hpow
      have h2 : n • (1 : ℤ) = 0 := by simpa [← ofAdd_nsmul] using h1
      rw [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h2
      omega)

private theorem pureWeightResULiftInt_isPureDeg (R : Type u) [CommRing R] :
    (pureWeightResULiftInt R).IsPureDeg :=
  pureWeightResInfiniteCyclic_isPureDeg R _ _ _

/-- On `H_q(Fin d → Multiplicative ℤ, R)` for any `d : ℕ` and any commutative ring `R`, the `k`-th
power map acts as scalar multiplication by `k ^ q`. -/
theorem groupHomologyZpowMap_freeAbelian (R : Type) [CommRing R] (d : ℕ) (k : ℤ) (q : ℕ) :
    groupHomologyZpowMap R (Fin d → Multiplicative ℤ) k q =
      (k : R) ^ q • 𝟙 (groupHomology (Rep.trivial R (Fin d → Multiplicative ℤ) R) q) := by
  cases d with
  | zero =>
    let G := Fin 0 → Multiplicative ℤ
    have hzpow : ∀ a : ℤ, groupHomologyZpowMap R G a q = 𝟙 _ := fun a ↦ by
      have hφ : zpowGroupHom G a = MonoidHom.id G := by
        apply MonoidHom.ext
        intro x
        funext i
        exact i.elim0
      have hcm : groupHomology.chainsMap (zpowGroupHom G a) (trivialResHom R (zpowGroupHom G a)) =
          groupHomology.chainsMap (MonoidHom.id G) (𝟙 (Rep.trivial R G R)) :=
        groupHomology.chainsMap_congr hφ rfl
      change HomologicalComplex.homologyMap
        (groupHomology.chainsMap (zpowGroupHom G a) (trivialResHom R (zpowGroupHom G a))) q = 𝟙 _
      rw [hcm, groupHomology.chainsMap_id, HomologicalComplex.homologyMap_id]
    rcases q with _ | q'
    · rw [hzpow k, pow_zero, one_smul]
    · have hg : ∀ x : G, x ∈ Subgroup.zpowers (1 : G) := fun x ↦ ⟨0, Subsingleton.elim _ _⟩
      have hid0 : 𝟙 (groupHomology (Rep.trivial R G R) (q' + 1)) = 0 := by
        rcases Nat.even_or_odd (q' + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
        · have heq : q' + 1 = 2 * j := by omega
          have h0 := groupHomologyZpowMap_finiteCyclic_even R (1 : G) hg 0 j
          rw [← heq, hzpow 0, Int.cast_zero, zero_pow (by omega), zero_smul] at h0
          exact h0
        · have heq : q' + 1 = 2 * (j + 1) - 1 := by omega
          have h0 := groupHomologyZpowMap_finiteCyclic_odd R (1 : G) hg 0 (j + 1) (by omega)
          rw [← heq, hzpow 0, Int.cast_zero, zero_pow (by omega), zero_smul] at h0
          exact h0
      rw [hzpow k, hid0, smul_zero]
  | succ d =>
    obtain ⟨K, hK, ⟨e⟩, WK, hWK⟩ := exists_mulEquiv_pureWeightRes_finPi_succ_of_isPureDeg R d
      (fun _ ↦ ULift.{0} (Multiplicative ℤ)) (fun _ ↦ pureWeightResULiftInt R)
      (fun _ ↦ pureWeightResULiftInt_isPureDeg R)
    let e0 : (Fin (d + 1) → Multiplicative ℤ) ≃* (Fin (d + 1) → ULift.{0} (Multiplicative ℤ)) :=
      MulEquiv.piCongrRight fun _ ↦ MulEquiv.ulift.symm
    exact groupHomologyZpowMap_eq_of_mulEquiv R (e0.trans e) k q ((k : R) ^ q)
      (WK.groupHomologyZpowMap_of_pureDeg hWK k q)

private theorem exists_mulEquiv_pureWeightRes_fg (R : Type u) [CommRing R]
    (hreg : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    {G : Type u} [CommGroup G] [Group.FG G] :
    ∃ (K : Type u) (_ : CommGroup K),
      Nonempty (G ≃* K) ∧ Nonempty (PureWeightRes R K) := by
  obtain ⟨ι, j, hι, hj, p, hp, e, ⟨eG⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let ej : j ≃ Fin (Fintype.card j) := Fintype.equivFin j
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eFree : (j → Multiplicative ℤ) ≃*
      (Fin (Fintype.card j) → ULift.{u} (Multiplicative ℤ)) :=
    { toFun f a := ULift.up (f (ej.symm a))
      invFun g x := (g (ej x)).down
      left_inv f := by
        ext x
        simp
      right_inv g := by
        ext a
        simp
      map_mul' _ _ := by
        ext a
        rfl }
  let Ftor (a : Fin (Fintype.card ι)) : Type u :=
    ULift.{u} (Multiplicative (ZMod (p (eι.symm a) ^ e (eι.symm a))))
  let eTor : ((i : ι) → Multiplicative (ZMod (p i ^ e i))) ≃*
      ((a : Fin (Fintype.card ι)) → Ftor a) :=
    { toFun f a := ULift.up (f (eι.symm a))
      invFun g i :=
        cast (congrArg (fun k ↦ Multiplicative (ZMod (p k ^ e k))) (eι.symm_apply_apply i))
          (g (eι i)).down
      left_inv f := by
        funext i
        exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq f (eι.symm_apply_apply i)))
      right_inv g := by
        funext a
        apply ULift.ext
        refine eq_of_heq ((cast_heq _ _).trans ?_)
        have h := eι.apply_symm_apply a
        generalize eι (eι.symm a) = b at h ⊢
        subst h
        rfl
      map_mul' _ _ := by
        ext a
        rfl }
  obtain ⟨K₁, hK₁, ⟨eK₁⟩, ⟨WK₁⟩⟩ := exists_mulEquiv_pureWeightRes_finPi R (Fintype.card j)
    (fun _ ↦ ULift.{u} (Multiplicative ℤ)) (fun _ ↦ ⟨pureWeightResULiftInt R⟩)
  have hTorRes : ∀ a : Fin (Fintype.card ι), Nonempty (PureWeightRes R (Ftor a)) := fun a ↦ by
    let m := p (eι.symm a) ^ e (eι.symm a)
    have hm : m ≠ 0 := pow_ne_zero _ (hp (eι.symm a)).ne_zero
    have : NeZero m := ⟨hm⟩
    let g₀ : Ftor a := ULift.up (Multiplicative.ofAdd (1 : ZMod m))
    have hg₀ : ∀ x : Ftor a, x ∈ Subgroup.zpowers g₀ := fun ⟨x⟩ ↦ by
      refine ⟨(Multiplicative.toAdd x).val, ?_⟩
      change ULift.up ((Multiplicative.ofAdd (1 : ZMod m)) ^ ((Multiplicative.toAdd x).val : ℤ)) =
        ULift.up x
      congr 1
      rw [zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
        ofAdd_toAdd]
    have hcard : Nat.card (Ftor a) = m := by
      rw [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_multiplicative, ZMod.card]
    exact ⟨pureWeightResFiniteCyclic R g₀ hg₀ (hcard ▸ hreg m hm)⟩
  obtain ⟨K₂, hK₂, ⟨eK₂⟩, ⟨WK₂⟩⟩ := exists_mulEquiv_pureWeightRes_finPi R (Fintype.card ι)
    Ftor hTorRes
  refine ⟨K₁ × K₂, inferInstance,
    ⟨eG.trans (MulEquiv.prodCongr (eFree.trans eK₁) (eTor.trans eK₂))⟩,
    ⟨pureWeightResProd WK₁ WK₂⟩⟩

/-- **Degree-`1` Power-Map Eigenweight Theorem on group homology**: for ANY commutative group `G`,
any integer `k : ℤ`, any `q ≥ 2`, and any commutative ring `R` in which every nonzero natural
number is a non-zerodivisor (in particular `R = ℤ` or `R = IntLocalizedAt r hr`), the polynomial
`∏_{w=2}^q (X - k^w)` annihilates `(zpowGroupHom G k)_*` on `H_q(G, R)`. -/
theorem aeval_weightAnnPoly_groupHomology_eq_zero (R : Type u) [CommRing R]
    (hreg : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (G : Type u) [CommGroup G] (k : ℤ) {q : ℕ} (hq : 2 ≤ q) :
    Polynomial.aeval (groupHomologyZpowMap R G k q).hom (weightAnnPoly R k q) = 0 := by
  classical
  let S : Finset G → Subgroup G := fun s ↦ Subgroup.closure (s : Set G)
  have hS : Directed (· ≤ ·) S := fun s₁ s₂ ↦
    ⟨s₁ ∪ s₂, Subgroup.closure_mono (by simp), Subgroup.closure_mono (by simp)⟩
  have htop : ⨆ s : Finset G, S s = ⊤ :=
    eq_top_iff.2 fun g _ ↦ Subgroup.mem_iSup_of_mem {g} (Subgroup.subset_closure (by simp))
  apply LinearMap.ext
  intro x
  obtain ⟨s, y, rfl⟩ := groupHomology.exists_map_subtype_eq (A := Rep.trivial R G R) hS htop x
  have : Group.FG (S s) := Subgroup.isMulFG_iff.2 ⟨s, rfl⟩
  obtain ⟨K, hK, ⟨eK⟩, ⟨WK⟩⟩ := exists_mulEquiv_pureWeightRes_fg R hreg (G := S s)
  have hfg : Polynomial.aeval (groupHomologyZpowMap R (S s) k q).hom (weightAnnPoly R k q) = 0 :=
    aeval_weightAnnPoly_of_mulEquiv R eK k q (WK.aeval_weightAnnPoly_eq_zero k hq)
  let ι : groupHomology (Rep.trivial R (S s) R) q ⟶ groupHomology (Rep.trivial R G R) q :=
    groupHomology.map (S s).subtype (trivialResHom R (S s).subtype) q
  have hnat : groupHomologyZpowMap R (S s) k q ≫ ι = ι ≫ groupHomologyZpowMap R G k q :=
    groupHomologyZpowMap_naturality R (S s).subtype k q
  have hcomm : ι.hom.comp (groupHomologyZpowMap R (S s) k q).hom =
      (groupHomologyZpowMap R G k q).hom.comp ι.hom :=
    (ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom hnat).trans (ModuleCat.hom_comp _ _))
  have hc := comp_aeval_of_comm (R := R) ι.hom hcomm (weightAnnPoly R k q)
  rw [hfg, LinearMap.comp_zero] at hc
  exact (LinearMap.congr_fun hc y).symm

/-- Specialization of `aeval_weightAnnPoly_groupHomology_eq_zero` to integral domains of
characteristic zero (in particular `ℤ`, `ℚ`, and `IntLocalizedAt r hr`). -/
theorem aeval_weightAnnPoly_groupHomology_eq_zero_of_charZero (R : Type u) [CommRing R]
    [IsDomain R] [CharZero R] (G : Type u) [CommGroup G] (k : ℤ) {q : ℕ} (hq : 2 ≤ q) :
    Polynomial.aeval (groupHomologyZpowMap R G k q).hom (weightAnnPoly R k q) = 0 :=
  aeval_weightAnnPoly_groupHomology_eq_zero R
    (fun _ hn ↦ IsSMulRegular.of_ne_zero (Nat.cast_ne_zero.2 hn)) G k hq

/-! ### 4. Concrete ground checks and sharpness counterexample -/

private theorem mem_zpowers_multiplicative_zmod (n : ℕ) [NeZero n] (x : Multiplicative (ZMod n)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod n)) := by
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change (Multiplicative.ofAdd (1 : ZMod n)) ^ ((Multiplicative.toAdd x).val : ℤ) = x
  rw [zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

private theorem mem_zpowers_multiplicative_int (x : Multiplicative ℤ) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) := by
  refine ⟨Multiplicative.toAdd x, ?_⟩
  change (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) = x
  rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd]

private theorem not_isOfFinOrder_multiplicative_int :
    ¬IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have h2 : n • (1 : ℤ) = 0 := by simpa [← ofAdd_nsmul] using hpow
  rw [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h2
  omega

/-- **Ground check on `ℤ`**: `H₁(ℤ, ℤ)` is nontrivial with `(ψ_k)_* = k • 𝟙`, while
`H_{q+2}(ℤ, ℤ) = 0` for every `q : ℕ`. -/
theorem groupHomologyZpowMap_int_ground :
    Nontrivial (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) 1) ∧
    (∀ k : ℤ, groupHomologyZpowMap ℤ (Multiplicative ℤ) k 1 = k • 𝟙 _) ∧
    (∀ q : ℕ, IsZero (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) (q + 2))) := by
  let g : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  have hg := mem_zpowers_multiplicative_int
  have hinf := not_isOfFinOrder_multiplicative_int
  have hnt : Nontrivial (groupHomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) 1) := by
    let iso := Rep.InfiniteCyclicGroup.groupHomologyIso₁ (Rep.trivial ℤ (Multiplicative ℤ) ℤ)
      hg hinf
    have hmem : (1 : ℤ) ∈ LinearMap.ker
        ((Rep.trivial ℤ (Multiplicative ℤ) ℤ).ρ g - LinearMap.id) := by
      simp [LinearMap.mem_ker]
    have hne : (⟨(1 : ℤ), hmem⟩ :
        LinearMap.ker ((Rep.trivial ℤ (Multiplicative ℤ) ℤ).ρ g - LinearMap.id)) ≠ 0 := by
      intro h
      exact one_ne_zero (congrArg Subtype.val h)
    exact ⟨⟨iso.inv.hom ⟨1, hmem⟩, iso.inv.hom 0, fun h ↦
      hne ((ModuleCat.mono_iff_injective iso.inv).1 inferInstance h)⟩⟩
  exact ⟨hnt, fun k ↦ groupHomologyZpowMap_one ℤ (Multiplicative ℤ) k,
    fun q ↦ Rep.InfiniteCyclicGroup.isZero_groupHomology_add_two _ hg hinf q⟩

private theorem int_algebra_eq {A : Type*} [Ring A] (a₁ a₂ : Algebra ℤ A) : a₁ = a₂ :=
  Algebra.algebra_ext a₁ a₂ fun r ↦ DFunLike.congr_fun (RingHom.ext_int _ _) r

/-- **Ground check on `ℤ/5` at degree `3`**: `H₃(ℤ/5, ℤ) ≃ ZMod 5` is nontrivial,
`(ψ_k)_* = k² • 𝟙` has pure weight `2`, `(ψ_2)_* - 2 • 𝟙 ≠ 0`, and `weightAnnPoly ℤ 2 3`
annihilates `(ψ_2)_*`. -/
theorem groupHomologyZpowMap_zmod_five_three_ground :
    Nontrivial (groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 5)) ℤ) 3) ∧
    (∀ k : ℤ, groupHomologyZpowMap ℤ (Multiplicative (ZMod 5)) k 3 = (k ^ 2 : ℤ) • 𝟙 _) ∧
    groupHomologyZpowMap ℤ (Multiplicative (ZMod 5)) 2 3 -
      (2 : ℤ) • 𝟙 (groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 5)) ℤ) 3) ≠ 0 ∧
    Polynomial.aeval (groupHomologyZpowMap ℤ (Multiplicative (ZMod 5)) 2 3).hom
      (weightAnnPoly ℤ 2 3) = 0 := by
  let g : Multiplicative (ZMod 5) := Multiplicative.ofAdd (1 : ZMod 5)
  have hg := mem_zpowers_multiplicative_zmod 5
  have hact : ∀ k : ℤ, groupHomologyZpowMap ℤ (Multiplicative (ZMod 5)) k 3 = (k ^ 2 : ℤ) • 𝟙 _ :=
    fun k ↦ by
      have h := groupHomologyZpowMap_finiteCyclic_odd ℤ g hg k 2 (by omega)
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx := congrArg
        (fun φ : groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 5)) ℤ) 3 ⟶
          groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 5)) ℤ) 3 ↦ φ.hom x) h
      simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
        LinearMap.id_apply, Int.cast_id] at hx ⊢
      convert hx
      exact Subsingleton.elim _ _
  have hcard : Nat.card (Multiplicative (ZMod 5)) = 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let e : groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 5)) ℤ) 3 ≃ₗ[ℤ] ZMod 5 :=
    (Rep.FiniteCyclicGroup.groupHomologyTrivialIntLinearEquivOdd g hg 3 ⟨1, rfl⟩).trans
      (ZMod.ringEquivCongr hcard).toAddEquiv.toIntLinearEquiv
  have h10 : (1 : ZMod 5) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    change 1 = 0 at hv
    omega
  have : Nontrivial (ZMod 5) := ⟨⟨1, 0, h10⟩⟩
  have hnt : Nontrivial (groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 5)) ℤ) 3) :=
    e.symm.injective.nontrivial
  have hann : Polynomial.aeval (groupHomologyZpowMap ℤ (Multiplicative (ZMod 5)) 2 3).hom
      (weightAnnPoly ℤ 2 3) = 0 := by
    convert aeval_weightAnnPoly_groupHomology_eq_zero_of_charZero ℤ (Multiplicative (ZMod 5)) 2
      (q := 3) (by omega)
    all_goals exact int_algebra_eq _ _
  refine ⟨hnt, hact, ?_, hann⟩
  intro hsub
  have hval := congrArg
    (fun φ : groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 5)) ℤ) 3 ⟶
      groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 5)) ℤ) 3 ↦ e (φ.hom (e.symm 1))) hsub
  rw [hact 2] at hval
  simp only [ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
    map_sub, map_zero, map_zsmul, LinearEquiv.apply_symm_apply] at hval
  have hne : ((2 ^ 2 : ℤ) • (1 : ZMod 5) - (2 : ℤ) • (1 : ZMod 5)) ≠ 0 := by
    intro h0
    have h2 : ((2 ^ 2 : ℤ) • (1 : ZMod 5) - (2 : ℤ) • (1 : ZMod 5)) = (2 : ZMod 5) := by
      simp only [zsmul_eq_mul, mul_one]
      norm_num
    rw [h2] at h0
    have hval0 := congrArg ZMod.val h0
    change 2 = 0 at hval0
    omega
  exact hne hval

/-- **Sharpness counterexample**: on `H₂(ℤ/5, ZMod 5)`, the coefficient ring `ZMod 5` has
`5`-torsion, `H₂(ℤ/5, ZMod 5) ≃ ZMod 5` is nontrivial, `(ψ_k)_* = k • 𝟙` has pure weight `1`,
and `weightAnnPoly (ZMod 5) 2 2 = X - 4` does not annihilate `(ψ_2)_*`. -/
theorem groupHomologyZpowMap_zmod_five_two_sharp :
    Nontrivial (groupHomology (Rep.trivial (ZMod 5) (Multiplicative (ZMod 5)) (ZMod 5)) 2) ∧
    (∀ k : ℤ, groupHomologyZpowMap (ZMod 5) (Multiplicative (ZMod 5)) k 2 = (k : ZMod 5) • 𝟙 _) ∧
    Polynomial.aeval (groupHomologyZpowMap (ZMod 5) (Multiplicative (ZMod 5)) 2 2).hom
      (weightAnnPoly (ZMod 5) 2 2) ≠ 0 := by
  let g : Multiplicative (ZMod 5) := Multiplicative.ofAdd (1 : ZMod 5)
  have hg := mem_zpowers_multiplicative_zmod 5
  have hact : ∀ k : ℤ, groupHomologyZpowMap (ZMod 5) (Multiplicative (ZMod 5)) k 2 =
      (k : ZMod 5) • 𝟙 _ := fun k ↦ by
    simpa [pow_one] using groupHomologyZpowMap_finiteCyclic_even (ZMod 5) g hg k 1
  have hnt : Nontrivial
      (groupHomology (Rep.trivial (ZMod 5) (Multiplicative (ZMod 5)) (ZMod 5)) 2) := by
    have : NeZero (2 : ℕ) := ⟨by omega⟩
    let e := Rep.FiniteCyclicGroup.groupHomologyTrivialLinearEquivEven
      (ZMod 5) (ZMod 5) g hg 2 ⟨1, rfl⟩
    have hcard : (Nat.card (Multiplicative (ZMod 5)) : ZMod 5) = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
      rfl
    have hmem : (1 : ZMod 5) ∈
        Submodule.torsionBy (ZMod 5) (ZMod 5) (Nat.card (Multiplicative (ZMod 5)) : ZMod 5) := by
      rw [Submodule.mem_torsionBy_iff, hcard, zero_smul]
    have h10 : (1 : ZMod 5) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      change 1 = 0 at hv
      omega
    have hne : (⟨(1 : ZMod 5), hmem⟩ :
        Submodule.torsionBy (ZMod 5) (ZMod 5) (Nat.card (Multiplicative (ZMod 5)) : ZMod 5)) ≠ 0 :=
      fun h ↦ h10 (congrArg Subtype.val h)
    exact ⟨⟨e.symm ⟨1, hmem⟩, e.symm 0, fun h ↦ hne (e.symm.injective h)⟩⟩
  refine ⟨hnt, hact, fun hann ↦ ?_⟩
  have hpoly : weightAnnPoly (ZMod 5) 2 2 = Polynomial.X - Polynomial.C (4 : ZMod 5) := by
    change ∏ w ∈ Finset.Icc 2 2, (Polynomial.X - Polynomial.C ((2 : ZMod 5) ^ w)) = _
    rw [Finset.Icc_self, Finset.prod_singleton]
    norm_num
  rw [hpoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hact 2] at hann
  obtain ⟨x, y, hxy⟩ := hnt
  have h0 := LinearMap.congr_fun hann (x - y)
  simp only [LinearMap.sub_apply, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, Algebra.algebraMap_eq_smul_one, one_apply_eq_self,
    LinearMap.zero_apply, ← sub_smul] at h0
  have hunit : IsUnit ((2 : ZMod 5) - (4 : ZMod 5)) :=
    isUnit_iff_exists_inv.2 ⟨(2 : ZMod 5), by
      have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
      calc
        ((2 : ZMod 5) - 4) * 2 = 1 - (5 : ZMod 5) := by ring
        _ = 1 := by rw [h5, sub_zero]⟩
  have hxy0 : x - y = 0 := by
    have h1 := congrArg (fun z ↦ hunit.unit⁻¹.val • z) h0
    simpa [smul_smul, hunit.unit.inv_mul] using h1
  exact hxy (sub_eq_zero.1 hxy0)

/-! ### 5. Singular homology of classifying spaces and topological `K(G, 1)` models -/

/-- **Classifying-space singular-homology weight annihilation**: for any regular commutative ring
`R`, any commutative group `G`, `k : ℤ`, and `q ≥ 2`, `weightAnnPoly R k q` annihilates the
endomorphism induced by `(zpowGroupHom G k).classifyingSpaceMap` on
`H_q(classifyingSpace G; R)`. -/
theorem aeval_weightAnnPoly_classifyingSpace_eq_zero (R : Type u) [CommRing R]
    (hreg : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (G : Type u) [CommGroup G] (k : ℤ) {q : ℕ} (hq : 2 ≤ q) :
    Polynomial.aeval
      ((((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (zpowGroupHom G k).classifyingSpaceMap)).hom)
      (weightAnnPoly R k q) = 0 := by
  let iso := classifyingSpaceSingularHomologyIsoGroupHomology R G q
  have hnat :
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (zpowGroupHom G k).classifyingSpaceMap)) ≫ iso.hom =
        iso.hom ≫ groupHomologyZpowMap R G k q :=
    (zpowGroupHom G k).classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality R q
  have hcomm :
      iso.hom.hom.comp
          ((((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
            (TopCat.ofHom (zpowGroupHom G k).classifyingSpaceMap)).hom) =
        (groupHomologyZpowMap R G k q).hom.comp iso.hom.hom :=
    (ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom hnat).trans (ModuleCat.hom_comp _ _))
  have hc := comp_aeval_of_comm (R := R) iso.hom.hom hcomm (weightAnnPoly R k q)
  rw [aeval_weightAnnPoly_groupHomology_eq_zero R hreg G k hq, LinearMap.zero_comp] at hc
  apply LinearMap.ext
  intro x
  apply (ModuleCat.mono_iff_injective iso.hom).1 inferInstance
  exact (LinearMap.congr_fun hc x).trans (map_zero _).symm

private theorem exists_iso_singularHomology_of_aspherical_pi1
    (R : Type u) [CommRing R] {G : Type u} [Group G] (φ : G →* G)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (hX : IsAspherical X x) (hY : IsAspherical Y y)
    (eX : FundamentalGroup X x ≃* G) (eY : FundamentalGroup Y y ≃* G)
    (fX : C(X, X)) (hfX : fX x = x)
    (hfXπ : ∀ γ, eX (FundamentalGroup.mapOfEq fX hfX γ) = φ (eX γ))
    (fY : C(Y, Y)) (hfY : fY y = y)
    (hfYπ : ∀ γ, eY (FundamentalGroup.mapOfEq fY hfY γ) = φ (eY γ))
    (q : ℕ) :
    ∃ eH : ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of X) ≅
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (TopCat.of Y),
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
          (TopCat.ofHom fX) ≫ eH.hom =
        eH.hom ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
            (TopCat.ofHom fY) := by
  obtain ⟨CR, _, _, hKC⟩ := exists_isEilenbergMacLaneSpaceOne_cellularClassifyingSpace.{u} G
  let C := cellularClassifyingSpace CR
  let c : C := cellularClassifyingSpaceBasepoint CR
  obtain ⟨eC⟩ := hKC.nonempty_fundamentalGroupMulEquiv
  have hC_asph : IsAspherical C c := hKC.isAspherical
  have hC_hi : ∀ k, 2 ≤ k → Subsingleton (π_ k C c) := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hC_asph.subsingleton_homotopyGroup n
  have hX_hi : ∀ k, 2 ≤ k → Subsingleton (π_ k X x) := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hX.subsingleton_homotopyGroup n
  have hY_hi : ∀ k, 2 ≤ k → Subsingleton (π_ k Y y) := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hY.subsingleton_homotopyGroup n
  obtain ⟨ψ, hψc, hψπ⟩ := exists_mapOfEq_cellularClassifyingSpace CR hC_hi
    ((eC.symm.toMonoidHom.comp φ).comp eC.toMonoidHom)
  obtain ⟨α, hαc, hαπ⟩ := exists_mapOfEq_cellularClassifyingSpace CR hX_hi
    (eX.symm.toMonoidHom.comp eC.toMonoidHom)
  obtain ⟨β, hβc, hβπ⟩ := exists_mapOfEq_cellularClassifyingSpace CR hY_hi
    (eY.symm.toMonoidHom.comp eC.toMonoidHom)
  have hα_we : α.IsWeakHomotopyEquivalence :=
    (hC_asph.isWeakHomotopyEquivalence_iff hX hαc).2
      (hαπ ▸ (eX.symm.bijective.comp eC.bijective))
  have hβ_we : β.IsWeakHomotopyEquivalence :=
    (hC_asph.isWeakHomotopyEquivalence_iff hY hβc).2
      (hβπ ▸ (eY.symm.bijective.comp eC.bijective))
  have hhomX : (fX.comp α).Homotopic (α.comp ψ) :=
    (homotopicRel_of_mapOfEq_eq_cellularClassifyingSpace CR
      (fun z n ↦ (hX.of_basepoint z).subsingleton_homotopyGroup n) (z := x)
      (show (fX.comp α) c = x by dsimp only [ContinuousMap.comp_apply, c]; rw [hαc, hfX])
      (show (α.comp ψ) c = x by dsimp only [ContinuousMap.comp_apply, c]; rw [hψc, hαc])
      (MonoidHom.ext fun γ ↦ by
        rw [← FundamentalGroup.mapOfEq_comp (hg := hfX) (hf := hαc),
          ← FundamentalGroup.mapOfEq_comp (hg := hαc) (hf := hψc)]
        apply eX.injective
        simp [hfXπ, hαπ, hψπ])).homotopic
  have hhomY : (fY.comp β).Homotopic (β.comp ψ) :=
    (homotopicRel_of_mapOfEq_eq_cellularClassifyingSpace CR
      (fun z n ↦ (hY.of_basepoint z).subsingleton_homotopyGroup n) (z := y)
      (show (fY.comp β) c = y by dsimp only [ContinuousMap.comp_apply, c]; rw [hβc, hfY])
      (show (β.comp ψ) c = y by dsimp only [ContinuousMap.comp_apply, c]; rw [hψc, hβc])
      (MonoidHom.ext fun γ ↦ by
        rw [← FundamentalGroup.mapOfEq_comp (hg := hfY) (hf := hβc),
          ← FundamentalGroup.mapOfEq_comp (hg := hβc) (hf := hψc)]
        apply eY.injective
        simp [hfYπ, hβπ, hψπ])).homotopic
  let F := (singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)
  have hIsoα : IsIso (F.map (TopCat.ofHom α)) :=
    hα_we.isIso_singularHomologyMap (ModuleCat.of R R) q
  have hIsoβ : IsIso (F.map (TopCat.ofHom β)) :=
    hβ_we.isIso_singularHomologyMap (ModuleCat.of R R) q
  have hsqX : F.map (TopCat.ofHom α) ≫ F.map (TopCat.ofHom fX) =
      F.map (TopCat.ofHom ψ) ≫ F.map (TopCat.ofHom α) := by
    rw [← F.map_comp, ← F.map_comp]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor hhomX.some
      (ModuleCat.of R R) q
  have hsqY : F.map (TopCat.ofHom β) ≫ F.map (TopCat.ofHom fY) =
      F.map (TopCat.ofHom ψ) ≫ F.map (TopCat.ofHom β) := by
    rw [← F.map_comp, ← F.map_comp]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor hhomY.some
      (ModuleCat.of R R) q
  let eH := (asIso (F.map (TopCat.ofHom α))).symm ≪≫ asIso (F.map (TopCat.ofHom β))
  refine ⟨eH, ?_⟩
  change F.map (TopCat.ofHom fX) ≫ eH.hom = eH.hom ≫ F.map (TopCat.ofHom fY)
  dsimp only [eH]
  rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc]
  apply (cancel_epi (F.map (TopCat.ofHom α))).1
  rw [← Category.assoc, hsqX, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
    IsIso.hom_inv_id, Category.id_comp, hsqY]

/-- **Unconditional topological `K(G, 1)` singular-homology power-weight theorem**: for every
regular commutative ring `R`, every commutative group `G` (without finite-generation assumptions),
every topological Eilenberg--Mac Lane space `IsEilenbergMacLaneSpace G 1 F y₀`, every based
self-map `φ : F ⟶ F` inducing `a ↦ a ^ k` on `π₁(F, y₀)`, and every `q ≥ 2`, the squarefree
polynomial `weightAnnPoly R k q = ∏_{w=2}^q (X - k^w)` annihilates `φ_*` on `H_q(F; R)`. -/
theorem aeval_weightAnnPoly_eilenbergMacLane_one_eq_zero
    (R : Type u) [CommRing R] (hreg : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    {G : Type u} [CommGroup G] {F : TopCat.{u}} {y₀ : F}
    (hF : IsEilenbergMacLaneSpace G 1 F y₀)
    (φ : F ⟶ F) (hφ : φ y₀ = y₀) (k : ℤ)
    (hact : ∀ a : π_ 1 F y₀, HomotopyGroup.map φ.hom hφ a = a ^ k)
    {q : ℕ} (hq : 2 ≤ q) :
    Polynomial.aeval
      ((((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map φ).hom)
      (weightAnnPoly R k q) = 0 := by
  have hF₁ : IsEilenbergMacLaneSpaceOne G F y₀ := isEilenbergMacLaneSpace_one_iff.1 hF
  obtain ⟨eF⟩ := hF₁.nonempty_fundamentalGroupMulEquiv
  have hφπ : ∀ γ : FundamentalGroup F y₀,
      eF (FundamentalGroup.mapOfEq φ.hom hφ γ) = zpowGroupHom G k (eF γ) := by
    intro γ
    obtain ⟨a, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective γ
    have hmap : FundamentalGroup.mapOfEq φ.hom hφ (HomotopyGroup.pi1MulEquivFundamentalGroup a) =
        HomotopyGroup.pi1MulEquivFundamentalGroup (HomotopyGroup.map φ.hom hφ a) :=
      (HomotopyGroup.pi1EquivFundamentalGroup_map φ.hom hφ a).symm
    rw [hmap, hact a, map_zpow, map_zpow]
    rfl
  obtain ⟨eH, heH⟩ := exists_iso_singularHomology_of_aspherical_pi1 R (zpowGroupHom G k)
    (isEilenbergMacLaneSpaceOne_classifyingSpace G).isAspherical hF₁.isAspherical
    (classifyingSpaceFundamentalGroupMulEquiv G) eF
    (zpowGroupHom G k).classifyingSpaceMap (zpowGroupHom G k).classifyingSpaceMap_basepoint
    (fun γ ↦ (zpowGroupHom G k).classifyingSpaceFundamentalGroupMulEquiv_mapOfEq γ)
    φ.hom hφ hφπ q
  have hcomm :
      eH.hom.hom.comp
          ((((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
            (TopCat.ofHom (zpowGroupHom G k).classifyingSpaceMap)).hom) =
        ((((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map φ).hom).comp
          eH.hom.hom :=
    (ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom heH).trans (ModuleCat.hom_comp _ _))
  have hc := comp_aeval_of_comm (R := R) eH.hom.hom hcomm (weightAnnPoly R k q)
  rw [aeval_weightAnnPoly_classifyingSpace_eq_zero R hreg G k hq, LinearMap.comp_zero] at hc
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective eH.hom).1 inferInstance y
  exact (LinearMap.congr_fun hc x).symm

/-- **Dold--Kan `K(A, 1)` singular-homology power-weight theorem**: for every regular commutative
ring `R`, every abelian group `A` (without finite-generation assumptions), every `k : ℤ`, and every
`q ≥ 2`, `weightAnnPoly R k q = ∏_{w=2}^q (X - k^w)` annihilates the endomorphism induced by
`doldKanMap (zpowGroupHom (Multiplicative A) k) 1` on
`H_q(doldKanSpace (Multiplicative A) 1; R)`. -/
theorem aeval_weightAnnPoly_doldKanMap_zpow_eq_zero_one
    (R : Type u) [CommRing R] (hreg : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (A : Type u) [AddCommGroup A] (k : ℤ) {q : ℕ} (hq : 2 ≤ q) :
    Polynomial.aeval
      ((((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (AlgebraicTopology.EilenbergMacLane.doldKanMap
          (zpowGroupHom (Multiplicative A) k) 1))).hom)
      (weightAnnPoly R k q) = 0 := by
  have hK1 := AlgebraicTopology.EilenbergMacLane.isEilenbergMacLaneSpace_doldKanSpace
    (Multiplicative A) 1
  have hact : ∀ a : π_ 1 (TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace
      (Multiplicative A) 1)) (AlgebraicTopology.EilenbergMacLane.doldKanBasepoint
      (Multiplicative A) 1),
      HomotopyGroup.map
        (TopCat.ofHom (AlgebraicTopology.EilenbergMacLane.doldKanMap
          (zpowGroupHom (Multiplicative A) k) 1)).hom
        (AlgebraicTopology.EilenbergMacLane.doldKanMap_basepoint _ 1) a = a ^ k := by
    intro a
    apply (AlgebraicTopology.EilenbergMacLane.doldKanPiMulEquiv (Multiplicative A) 1).injective
    dsimp only [TopCat.hom_ofHom]
    rw [AlgebraicTopology.EilenbergMacLane.doldKanPiMulEquiv_map, map_zpow]
    rfl
  exact aeval_weightAnnPoly_eilenbergMacLane_one_eq_zero R hreg hK1 _
    (AlgebraicTopology.EilenbergMacLane.doldKanMap_basepoint _ 1) k hact hq

/-- Specialization of `aeval_weightAnnPoly_doldKanMap_zpow_eq_zero_one` to integral domains of
characteristic zero (in particular `ℤ`, `ℚ`, and `IntLocalizedAt r hr`). -/
theorem aeval_weightAnnPoly_doldKanMap_zpow_eq_zero_one_of_charZero
    (R : Type u) [CommRing R] [IsDomain R] [CharZero R]
    (A : Type u) [AddCommGroup A] (k : ℤ) {q : ℕ} (hq : 2 ≤ q) :
    Polynomial.aeval
      ((((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (AlgebraicTopology.EilenbergMacLane.doldKanMap
          (zpowGroupHom (Multiplicative A) k) 1))).hom)
      (weightAnnPoly R k q) = 0 :=
  aeval_weightAnnPoly_doldKanMap_zpow_eq_zero_one R
    (fun _ hn ↦ IsSMulRegular.of_ne_zero (Nat.cast_ne_zero.2 hn)) A k hq

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ClassifyingPowerWeight
