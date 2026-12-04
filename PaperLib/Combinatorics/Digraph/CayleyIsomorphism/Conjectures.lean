/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic
public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.ExtendedDihedral

import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Primary

/-!
# Open Conjectures and Base / Sharpness Witnesses in Cayley Isomorphism Theory

This module defines canonical `Prop` statements for the central open conjectures in Cayley
isomorphism theory (strictly under standard Lean axioms), together with their universe-polymorphic
equivalences, conditional reduction results, and unconditional small-order base and sharpness
witnesses:

1. **Kovács--Muzychuk--Dobson Coprime Direct-Product Conjecture**:
   `Group.KovacsMuzychukCoprimeDCIConjecture`, asserting that the direct product of two finite
   DCI-groups of coprime orders is again a DCI-group, equipped with `_def`, `@[simp, grind =] _iff`,
   universe-polymorphic `_iff_universes`,
   `Group.isDCIGroup_prod_of_kovacsMuzychukCoprimeDCIConjecture`,
   `Group.isDCIGroup_pi_of_kovacsMuzychukCoprimeDCIConjecture`,
   `Group.isDCIGroup_iff_forall_factor_of_kovacsMuzychukCoprimeDCIConjecture`, and the conditional
   reduction `Group.exists_coprimeIndecomposable_decomposition_isDCIGroup_iff` to
   coprime-indecomposable factors.
2. **Square-Free Extended Dihedral DCI Conjecture**:
   `Group.ExtendedDihedralSquarefreeDCIConjecture`, asserting that `ExtendedDihedralGroup m` is
   a DCI-group for every odd square-free `m`, equipped with `_def`, `@[simp, grind =] _iff`, the
   unconditional `m = 1` base case `Group.isDCIGroup_extendedDihedralGroup_one` (via
   `ExtendedDihedralGroup.mulEquivMultiplicativeZModFour` and
   `Group.isDCIGroup_multiplicative_zmod_four`), and the unconditional `m = 2` sharpness witness
   `Group.not_isDCIGroup_extendedDihedralGroup_two` showing necessity of oddness.
3. **Small Dihedral and Cyclic Base Cases and Sharpness Witnesses**:
   the unconditional base cases `Group.isDCIGroup_multiplicative_zmod_two_pow_base` (`k ≤ 1`) and
   `DihedralGroup.isDCIGroup_one_base` (via `DihedralGroup.mulEquivMultiplicativeZModTwo`), and
   the unconditional sharpness witnesses `DihedralGroup.not_isDCIGroup_six_sharp` (`m = 6`, even
   square-free) and `DihedralGroup.not_isDCIGroup_nine_sharp` (`m = 9`, odd non-square-free).

## Main definitions

* `Group.KovacsMuzychukCoprimeDCIConjecture`: open conjecture that finite DCI-groups of coprime
  orders have DCI direct product.
* `Group.ExtendedDihedralSquarefreeDCIConjecture`: open conjecture that `ExtendedDihedralGroup m`
  is a DCI-group for odd square-free `m`.
* `ExtendedDihedralGroup.mulEquivMultiplicativeZModFour`: canonical isomorphism
  `ExtendedDihedralGroup 1 ≃* Multiplicative (ZMod 4)`.
* `DihedralGroup.mulEquivMultiplicativeZModTwo`: canonical isomorphism
  `DihedralGroup 1 ≃* Multiplicative (ZMod 2)`.

## Main results

* `Group.kovacsMuzychukCoprimeDCIConjecture_iff_universes`,
  `Group.isDCIGroup_prod_of_kovacsMuzychukCoprimeDCIConjecture`,
  `Group.isDCIGroup_pi_of_kovacsMuzychukCoprimeDCIConjecture`,
  `Group.isDCIGroup_iff_forall_factor_of_kovacsMuzychukCoprimeDCIConjecture`,
  `Group.exists_coprimeIndecomposable_decomposition_isDCIGroup_iff`:
  universe-polymorphic equivalences and conditional coprime-factorization DCI reductions.
* `Group.isDCIGroup_multiplicative_zmod_four`, `Group.isDCIGroup_extendedDihedralGroup_one`,
  `Group.not_isCIGroup_extendedDihedralGroup_two`,
  `Group.not_isDCIGroup_extendedDihedralGroup_two`:
  unconditional `m = 1` base case and `m = 2` sharpness witness for extended dihedral groups.
* `Group.isDCIGroup_multiplicative_zmod_two_pow_base`, `DihedralGroup.isDCIGroup_one_base`,
  `DihedralGroup.not_isDCIGroup_six_sharp`, `DihedralGroup.not_isDCIGroup_nine_sharp`:
  unconditional small-order base cases and `D_{12}` / `D_{18}` sharpness witnesses.

## References

* I. Kovács and M. Muzychuk, *The group $\mathbb{Z}_p^2 \times \mathbb{Z}_q$ is a CI-group*,
  Comm. Algebra **37** (2009), no. 10, 3500--3515, `doi:10.1080/00927870802504957`.
* T. Dobson, *Some new groups which are not CI-groups with respect to graphs*,
  Electron. J. Combin. **25** (2018), no. 1, `doi:10.37236/6541`.
* C. H. Li, Z. P. Lu, and P. P. Pálfy, *Further restrictions on the structure of finite
  CI-groups*, J. Algebraic Combin. **26** (2007), no. 2, 161--181,
  `doi:10.1007/s10801-006-0052-1`.
* E. Dobson, J. Morris, and P. Spiga, *Further restrictions on the structure of finite DCI-groups:
  an addendum*, J. Algebraic Combin. **42** (2015), no. 4, 959--969,
  `doi:10.1007/s10801-015-0612-3`.
* C. H. Li, *On isomorphisms of finite Cayley graphs -- a survey*,
  Discrete Math. **256** (2002), no. 1-2, 301--334, `doi:10.1016/s0012-365x(01)00438-1`.
* B. Bollobás, *Modern Graph Theory*, Springer, 1998, `doi:10.1007/978-1-4612-0619-4`.
* G. Chartrand, L. Lesniak, and P. Zhang, *Graphs and Digraphs*, Chapman and Hall/CRC, 2015,
  `doi:10.1201/b19731`.
-/

public section

open scoped Pointwise

universe u

namespace Group

/-! ### 1. Kovács--Muzychuk--Dobson Coprime Direct-Product Conjecture -/

section CoprimeProductConjecture

/-- **Kovács--Muzychuk--Dobson Coprime Direct-Product Conjecture**: if `G₁` and `G₂` are finite
DCI-groups of coprime orders, then `G₁ × G₂` is also a DCI-group (Kovács and Muzychuk,
*Comm. Algebra* 37 (2009), 3500--3515; Dobson, *Electron. J. Combin.* 25 (2018),
`doi:10.37236/6541`). -/
@[expose] def KovacsMuzychukCoprimeDCIConjecture : Prop :=
  ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂],
    Nat.Coprime (Nat.card G₁) (Nat.card G₂) →
    IsDCIGroup G₁ → IsDCIGroup G₂ → IsDCIGroup (G₁ × G₂)

/-- Definitional unfolding of `Group.KovacsMuzychukCoprimeDCIConjecture`. -/
lemma kovacsMuzychukCoprimeDCIConjecture_def :
    KovacsMuzychukCoprimeDCIConjecture =
      ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂],
        Nat.Coprime (Nat.card G₁) (Nat.card G₂) →
        IsDCIGroup G₁ → IsDCIGroup G₂ → IsDCIGroup (G₁ × G₂) :=
  rfl

/-- Characterization of `Group.KovacsMuzychukCoprimeDCIConjecture` in terms of `Type 0` finite
DCI-groups of coprime orders. -/
@[simp, grind =]
theorem kovacsMuzychukCoprimeDCIConjecture_iff :
    KovacsMuzychukCoprimeDCIConjecture ↔
      ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂],
        Nat.Coprime (Nat.card G₁) (Nat.card G₂) →
        IsDCIGroup G₁ → IsDCIGroup G₂ → IsDCIGroup (G₁ × G₂) :=
  Iff.rfl

private structure FinWrap (n : ℕ) : Type where
  val : Fin n

private lemma exists_mulEquiv_typeZero (G : Type u) [Group G] [Finite G] :
    ∃ (H : Type) (_ : Group H) (_ : Finite H), Nonempty (G ≃* H) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  let eW : G ≃ FinWrap n :=
    { toFun := fun g ↦ ⟨e g⟩
      invFun := fun w ↦ e.symm w.val
      left_inv := e.symm_apply_apply
      right_inv := fun ⟨_⟩ ↦ congrArg FinWrap.mk (e.apply_symm_apply _) }
  have instFin : Finite (FinWrap n) := Finite.of_equiv (Fin n)
    { toFun := FinWrap.mk, invFun := FinWrap.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let instG : Group (FinWrap n) :=
    { mul := fun x y ↦ eW (eW.symm x * eW.symm y)
      mul_assoc := fun x y z ↦ by
        change eW (eW.symm (eW (eW.symm x * eW.symm y)) * eW.symm z) =
          eW (eW.symm x * eW.symm (eW (eW.symm y * eW.symm z)))
        simp [mul_assoc]
      one := eW 1
      one_mul := fun x ↦ by
        change eW (eW.symm (eW 1) * eW.symm x) = x
        simp
      mul_one := fun x ↦ by
        change eW (eW.symm x * eW.symm (eW 1)) = x
        simp
      inv := fun x ↦ eW (eW.symm x)⁻¹
      inv_mul_cancel := fun x ↦ by
        change eW (eW.symm (eW (eW.symm x)⁻¹) * eW.symm x) = eW 1
        simp }
  refine ⟨FinWrap n, instG, instFin,
    ⟨@MulEquiv.mk G (FinWrap n) _ instG.toMul eW (fun x y ↦ ?_)⟩⟩
  change eW (x * y) = eW (eW.symm (eW x) * eW.symm (eW y))
  simp

private def uliftMulEquiv (G : Type) [Group G] : ULift.{u, 0} G ≃* G where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Conditional on `Group.KovacsMuzychukCoprimeDCIConjecture`, the direct product of two finite
DCI-groups of coprime orders in arbitrary universes is a DCI-group. -/
theorem isDCIGroup_prod_of_kovacsMuzychukCoprimeDCIConjecture.{u₁, u₂}
    (hconj : KovacsMuzychukCoprimeDCIConjecture)
    {G₁ : Type u₁} {G₂ : Type u₂} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂))
    (hG₁ : IsDCIGroup G₁) (hG₂ : IsDCIGroup G₂) :
    IsDCIGroup (G₁ × G₂) := by
  obtain ⟨H₁, _, _, ⟨e₁⟩⟩ := exists_mulEquiv_typeZero G₁
  obtain ⟨H₂, _, _, ⟨e₂⟩⟩ := exists_mulEquiv_typeZero G₂
  have hc₁ : Nat.card H₁ = Nat.card G₁ := Nat.card_congr e₁.symm.toEquiv
  have hc₂ : Nat.card H₂ = Nat.card G₂ := Nat.card_congr e₂.symm.toEquiv
  have hprod := hconj H₁ H₂ (hc₁ ▸ hc₂ ▸ hcop)
    ((MulEquiv.isDCIGroup_iff e₁).mp hG₁) ((MulEquiv.isDCIGroup_iff e₂).mp hG₂)
  exact (MulEquiv.isDCIGroup_iff (e₁.prodCongr e₂)).mpr hprod

/-- Universe-polymorphic characterization of `Group.KovacsMuzychukCoprimeDCIConjecture` across
arbitrary universes `u₁` and `u₂`. -/
theorem kovacsMuzychukCoprimeDCIConjecture_iff_universes.{u₁, u₂} :
    KovacsMuzychukCoprimeDCIConjecture ↔
      ∀ (G₁ : Type u₁) (G₂ : Type u₂) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂],
        Nat.Coprime (Nat.card G₁) (Nat.card G₂) →
        IsDCIGroup G₁ → IsDCIGroup G₂ → IsDCIGroup (G₁ × G₂) := by
  refine ⟨fun h G₁ G₂ _ _ _ _ hcop hG₁ hG₂ ↦
    isDCIGroup_prod_of_kovacsMuzychukCoprimeDCIConjecture h hcop hG₁ hG₂, fun h G₁ G₂ _ _ _ _ hcop
      hG₁ hG₂ ↦ ?_⟩
  let e₁ : ULift.{u₁, 0} G₁ ≃* G₁ := uliftMulEquiv G₁
  let e₂ : ULift.{u₂, 0} G₂ ≃* G₂ := uliftMulEquiv G₂
  have hc₁ : Nat.card (ULift.{u₁, 0} G₁) = Nat.card G₁ := Nat.card_congr e₁.toEquiv
  have hc₂ : Nat.card (ULift.{u₂, 0} G₂) = Nat.card G₂ := Nat.card_congr e₂.toEquiv
  have hprod := h (ULift.{u₁, 0} G₁) (ULift.{u₂, 0} G₂) (hc₁ ▸ hc₂ ▸ hcop)
    ((MulEquiv.isDCIGroup_iff e₁).mpr hG₁) ((MulEquiv.isDCIGroup_iff e₂).mpr hG₂)
  exact (MulEquiv.isDCIGroup_iff (e₁.prodCongr e₂)).mp hprod

private def piSuccMulEquiv {k : ℕ} (F : Fin (k + 1) → Type*) [∀ i, Group (F i)] :
    (∀ i, F i) ≃* F 0 × (∀ j : Fin k, F j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Conditional on `Group.KovacsMuzychukCoprimeDCIConjecture`, any finite direct product of
pairwise-coprime-order finite DCI-groups is a DCI-group. -/
theorem isDCIGroup_pi_of_kovacsMuzychukCoprimeDCIConjecture
    (hconj : KovacsMuzychukCoprimeDCIConjecture)
    {k : ℕ} {F : Fin k → Type*} [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (hpair : Pairwise (fun i j ↦ Nat.Coprime (Nat.card (F i)) (Nat.card (F j))))
    (hF : ∀ i, IsDCIGroup (F i)) :
    IsDCIGroup (∀ i, F i) := by
  induction k with
  | zero => exact isDCIGroup_of_subsingleton
  | succ k ih =>
    have htail : IsDCIGroup (∀ j : Fin k, F j.succ) :=
      ih (fun i j hij ↦ hpair (Fin.succ_injective k |>.ne hij)) (fun j ↦ hF j.succ)
    have hcop : Nat.Coprime (Nat.card (F 0)) (Nat.card (∀ j : Fin k, F j.succ)) := by
      rw [Nat.card_pi]
      exact Nat.Coprime.prod_right fun j _ ↦ hpair (Fin.succ_ne_zero j).symm
    exact (MulEquiv.isDCIGroup_iff (piSuccMulEquiv F)).mpr
      (isDCIGroup_prod_of_kovacsMuzychukCoprimeDCIConjecture hconj hcop (hF 0) htail)

/-- **Conditional reduction of the DCI property to pairwise-coprime direct factors**: assuming
`Group.KovacsMuzychukCoprimeDCIConjecture`, a finite group `G` isomorphic to a direct product
`∀ i, F i` of pairwise-coprime-order finite groups is a DCI-group if and only if each factor
`F i` is a DCI-group. -/
theorem isDCIGroup_iff_forall_factor_of_kovacsMuzychukCoprimeDCIConjecture
    (hconj : KovacsMuzychukCoprimeDCIConjecture)
    (G : Type*) [Group G] {k : ℕ} {F : Fin k → Type*}
    [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (hpair : Pairwise (fun i j ↦ Nat.Coprime (Nat.card (F i)) (Nat.card (F j))))
    (hequiv : Nonempty (G ≃* ∀ i, F i)) :
    IsDCIGroup G ↔ ∀ i, IsDCIGroup (F i) := by
  obtain ⟨e⟩ := hequiv
  rw [MulEquiv.isDCIGroup_iff e]
  refine ⟨fun hPi i ↦ ?_, fun hF ↦
    isDCIGroup_pi_of_kovacsMuzychukCoprimeDCIConjecture hconj hpair hF⟩
  classical
  let singleHom : F i →* ∀ j, F j :=
    { toFun := fun x j ↦ if h : j = i then h ▸ x else 1
      map_one' := funext fun j ↦ by
        split_ifs with h
        · subst h; rfl
        · rfl
      map_mul' := fun x y ↦ funext fun j ↦ by
        dsimp only [Pi.mul_apply]
        split_ifs with h
        · subst h; simp
        · simp }
  let eSingle : F i ≃* singleHom.range :=
    MulEquiv.ofBijective singleHom.rangeRestrict
      ⟨fun a b h ↦ by
        have h' := congrFun (congrArg Subtype.val h) i
        simpa [singleHom] using h',
       fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩
  exact (MulEquiv.isDCIGroup_iff eSingle).mpr (hPi.subgroup singleHom.range)

/-- Conditional on `Group.KovacsMuzychukCoprimeDCIConjecture`, every finite group `G : Type u`
admits a finite decomposition into pairwise-coprime-order coprime-indecomposable factors `F i`
such that `G` is a DCI-group if and only if every `F i` is a DCI-group. -/
theorem exists_coprimeIndecomposable_decomposition_isDCIGroup_iff
    (hconj : KovacsMuzychukCoprimeDCIConjecture) (G : Type u) [Group G] [Finite G] :
    ∃ (k : ℕ) (F : Fin k → Type u) (_ : ∀ i, Group (F i)) (_ : ∀ i, Finite (F i)),
      (∀ i, IsCoprimeIndecomposable (F i)) ∧
      Pairwise (fun i j ↦ Nat.Coprime (Nat.card (F i)) (Nat.card (F j))) ∧
      Nonempty (G ≃* ∀ i, F i) ∧
      (IsDCIGroup G ↔ ∀ i, IsDCIGroup (F i)) := by
  obtain ⟨k, F, hG, hFin, hci, hpair, hequiv⟩ := exists_mulEquiv_pi_isCoprimeIndecomposable G
  exact ⟨k, F, hG, hFin, hci, hpair, hequiv,
    isDCIGroup_iff_forall_factor_of_kovacsMuzychukCoprimeDCIConjecture hconj G hpair hequiv⟩

end CoprimeProductConjecture

/-! ### 2. Square-Free Extended Dihedral DCI Conjecture and Base / Sharpness Witnesses -/

section ExtendedDihedralConjecture

/-- **Square-Free Extended Dihedral DCI Conjecture**: for every odd square-free natural number `m`,
the extended dihedral group `ExtendedDihedralGroup m` is a DCI-group
(Pálfy, 2026). -/
@[expose] def ExtendedDihedralSquarefreeDCIConjecture : Prop :=
  ∀ m : ℕ, Odd m → Squarefree m → IsDCIGroup (ExtendedDihedralGroup m)

/-- Definitional unfolding of `Group.ExtendedDihedralSquarefreeDCIConjecture`. -/
lemma extendedDihedralSquarefreeDCIConjecture_def :
    ExtendedDihedralSquarefreeDCIConjecture =
      ∀ m : ℕ, Odd m → Squarefree m → IsDCIGroup (ExtendedDihedralGroup m) :=
  rfl

/-- Characterization of `Group.ExtendedDihedralSquarefreeDCIConjecture` over odd square-free
natural numbers `m`. -/
@[simp, grind =]
theorem extendedDihedralSquarefreeDCIConjecture_iff :
    ExtendedDihedralSquarefreeDCIConjecture ↔
      ∀ m : ℕ, Odd m → Squarefree m → IsDCIGroup (ExtendedDihedralGroup m) :=
  Iff.rfl

end ExtendedDihedralConjecture

end Group

namespace ExtendedDihedralGroup

/-- Canonical isomorphism `ExtendedDihedralGroup 1 ≃* Multiplicative (ZMod 4)`. -/
@[expose] def mulEquivMultiplicativeZModFour :
    ExtendedDihedralGroup 1 ≃* Multiplicative (ZMod 4) where
  toFun g := Multiplicative.ofAdd g.stepExp
  invFun x := ⟨0, Multiplicative.toAdd x⟩
  left_inv g := by
    ext
    · exact Subsingleton.elim _ _
    · rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `ExtendedDihedralGroup.mulEquivMultiplicativeZModFour`. -/
@[simp]
theorem mulEquivMultiplicativeZModFour_apply (g : ExtendedDihedralGroup 1) :
    mulEquivMultiplicativeZModFour g = Multiplicative.ofAdd g.stepExp :=
  rfl

/-- Evaluation of the inverse of `ExtendedDihedralGroup.mulEquivMultiplicativeZModFour`. -/
@[simp]
theorem mulEquivMultiplicativeZModFour_symm_apply (x : Multiplicative (ZMod 4)) :
    mulEquivMultiplicativeZModFour.symm x = ⟨0, Multiplicative.toAdd x⟩ :=
  rfl

end ExtendedDihedralGroup

namespace Group

section ExtendedDihedralBaseAndSharpness

private lemma ncard_eq_of_cayleyIso {G : Type*} [Group G] {S T : Set G}
    (φ : (Digraph.cayley G S).Iso (Digraph.cayley G T)) : S.ncard = T.ncard := by
  classical
  let e : (Digraph.cayley G S).outNeighborSet 1 ≃
      (Digraph.cayley G T).outNeighborSet (φ 1) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, φ.map_rel_iff.mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y,
        (φ.map_rel_iff (a := 1) (b := φ.symm y)).mp
          (by rw [RelIso.apply_symm_apply]; exact hy)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y) }
  rw [← Digraph.ncard_outNeighborSet_cayley S 1, ← Digraph.ncard_outNeighborSet_cayley T (φ 1)]
  simpa [Set.ncard_def] using Nat.card_congr e

private lemma inv_eq_self_iff_of_cayleyIso {G : Type*} [Group G] {S T : Set G}
    (φ : (Digraph.cayley G S).Iso (Digraph.cayley G T)) : S⁻¹ = S ↔ T⁻¹ = T := by
  have hchar (U : Set G) : U⁻¹ = U ↔ ∀ x y : G,
      (Digraph.cayley G U).Adj x y → (Digraph.cayley G U).Adj y x := by
    refine ⟨fun hU x y hxy ↦ ?_, fun hU ↦ ?_⟩
    · rw [Digraph.cayley_adj] at hxy ⊢
      have hinv : (x⁻¹ * y)⁻¹ ∈ U := by rw [← hU]; exact Set.inv_mem_inv.mpr hxy
      simpa [mul_inv_rev] using hinv
    · ext x
      have hsub : ∀ u : G, u ∈ U → u⁻¹ ∈ U := fun u hu ↦ by
        simpa [Digraph.cayley_adj] using hU 1 u (by simpa [Digraph.cayley_adj] using hu)
      exact ⟨fun hx ↦ by simpa using hsub x⁻¹ hx, fun hx ↦ Set.mem_inv.mpr (hsub x hx)⟩
  rw [hchar S, hchar T]
  exact ⟨fun h x y hxy ↦ by
      simpa using φ.map_rel_iff.mpr
        (h (φ.symm x) (φ.symm y) (φ.map_rel_iff.mp (by simpa using hxy))),
    fun h x y hxy ↦ φ.map_rel_iff.mp (h (φ x) (φ y) (φ.map_rel_iff.mpr hxy))⟩

private lemma inv_ne_self_of_mem_of_inv_not_mem {G : Type*} [Group G] {U : Set G} {a b : G}
    (hinv : a⁻¹ = b) (ha : a ∈ U) (hb : b ∉ U) : U⁻¹ ≠ U := fun h ↦ by
  have hm : b ∈ U⁻¹ := by rw [← hinv, Set.mem_inv, inv_inv]; exact ha
  exact hb (h ▸ hm)

private lemma zmod4_loopless_orbit_classify (U : Set (Multiplicative (ZMod 4)))
    (h1 : (1 : Multiplicative (ZMod 4)) ∉ U) :
    let e1 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    let e2 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
    let e3 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 3
    (U.ncard = 0 ∧ U⁻¹ = U ∧ U = ∅) ∨
    (U.ncard = 3 ∧ U⁻¹ = U ∧ U = {e1, e2, e3}) ∨
    (U.ncard = 1 ∧ U⁻¹ = U ∧ U = {e2}) ∨
    (U.ncard = 1 ∧ U⁻¹ ≠ U ∧ (U = {e1} ∨ U = {e3})) ∨
    (U.ncard = 2 ∧ U⁻¹ = U ∧ U = {e1, e3}) ∨
    (U.ncard = 2 ∧ U⁻¹ ≠ U ∧ (U = {e1, e2} ∨ U = {e2, e3})) := by
  classical
  dsimp only
  let e1 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let e2 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  let e3 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 3
  have hexh : ∀ x : Multiplicative (ZMod 4), x = 1 ∨ x = e1 ∨ x = e2 ∨ x = e3 := by
    intro x
    obtain ⟨a, rfl⟩ := Multiplicative.toAdd.symm.surjective x
    have hz : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases hz a with rfl | rfl | rfl | rfl <;> simp [e1, e2, e3]
  have h_inv_e1 : e1⁻¹ = e3 := by decide
  have h_inv_e3 : e3⁻¹ = e1 := by decide
  have hne01 : (1 : Multiplicative (ZMod 4)) ≠ e1 := by decide
  have hne02 : (1 : Multiplicative (ZMod 4)) ≠ e2 := by decide
  have hne03 : (1 : Multiplicative (ZMod 4)) ≠ e3 := by decide
  have hne12 : e1 ≠ e2 := by decide
  have hne13 : e1 ≠ e3 := by decide
  have hne23 : e2 ≠ e3 := by decide
  have hfin (s : Finset (Multiplicative (ZMod 4))) :
      (s : Set (Multiplicative (ZMod 4))).ncard = s.card :=
    Set.ncard_coe_finset s
  by_cases h1U : e1 ∈ U <;> by_cases h2U : e2 ∈ U <;> by_cases h3U : e3 ∈ U
  · have hEq : U = ({e1, e2, e3} : Finset (Multiplicative (ZMod 4))) := by
      ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp [h1, h1U, h2U, h3U, hne01, hne02, hne03, hne12, hne13, hne23,
          hne12.symm, hne13.symm, hne23.symm]
    have hinv : U⁻¹ = U := by
      rw [hEq]; ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp only [Set.mem_inv, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          e1, e2, e3] <;> decide
    refine Or.inr (Or.inl ⟨?_, hinv, by simpa [Finset.coe_insert, Finset.coe_singleton] using hEq⟩)
    rw [hEq, hfin]; decide
  · have hEq : U = ({e1, e2} : Finset (Multiplicative (ZMod 4))) := by
      ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp [h1, h1U, h2U, h3U, hne01, hne02, hne12, hne13.symm, hne23.symm]
    have hinv : U⁻¹ ≠ U := inv_ne_self_of_mem_of_inv_not_mem h_inv_e1 h1U h3U
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hinv,
      Or.inl (by simpa [Finset.coe_insert, Finset.coe_singleton] using hEq)⟩))))
    rw [hEq, hfin]; decide
  · have hEq : U = ({e1, e3} : Finset (Multiplicative (ZMod 4))) := by
      ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp [h1, h1U, h2U, h3U, hne01, hne03, hne12.symm, hne13, hne23]
    have hinv : U⁻¹ = U := by
      rw [hEq]; ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp only [Set.mem_inv, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          e1, e2, e3] <;> decide
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hinv,
      by simpa [Finset.coe_insert, Finset.coe_singleton] using hEq⟩))))
    rw [hEq, hfin]; decide
  · have hEq : U = ({e1} : Finset (Multiplicative (ZMod 4))) := by
      ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp [h1, h1U, h2U, h3U, hne01, hne12.symm, hne13.symm]
    have hinv : U⁻¹ ≠ U := inv_ne_self_of_mem_of_inv_not_mem h_inv_e1 h1U h3U
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hinv,
      Or.inl (by simpa [Finset.coe_singleton] using hEq)⟩)))
    rw [hEq, hfin]; decide
  · have hEq : U = ({e2, e3} : Finset (Multiplicative (ZMod 4))) := by
      ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp [h1, h1U, h2U, h3U, hne02, hne03, hne12, hne13, hne23]
    have hinv : U⁻¹ ≠ U := inv_ne_self_of_mem_of_inv_not_mem h_inv_e3 h3U h1U
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hinv,
      Or.inr (by simpa [Finset.coe_insert, Finset.coe_singleton] using hEq)⟩))))
    rw [hEq, hfin]; decide
  · have hEq : U = ({e2} : Finset (Multiplicative (ZMod 4))) := by
      ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp [h1, h1U, h2U, h3U, hne02, hne12, hne23.symm]
    have hinv : U⁻¹ = U := by
      rw [hEq]; ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp only [Set.mem_inv, Finset.mem_coe, Finset.mem_singleton, e1, e2, e3] <;> decide
    refine Or.inr (Or.inr (Or.inl ⟨?_, hinv, by simpa [Finset.coe_singleton] using hEq⟩))
    rw [hEq, hfin]; decide
  · have hEq : U = ({e3} : Finset (Multiplicative (ZMod 4))) := by
      ext x; rcases hexh x with rfl | rfl | rfl | rfl <;>
        simp [h1, h1U, h2U, h3U, hne03, hne13, hne23]
    have hinv : U⁻¹ ≠ U := inv_ne_self_of_mem_of_inv_not_mem h_inv_e3 h3U h1U
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hinv,
      Or.inr (by simpa [Finset.coe_singleton] using hEq)⟩)))
    rw [hEq, hfin]; decide
  · have hEq : U = ∅ := by
      ext x; rcases hexh x with rfl | rfl | rfl | rfl <;> simp [h1, h1U, h2U, h3U]
    refine Or.inl ⟨by simp [hEq], by simp [hEq], hEq⟩

/-- Unconditional theorem under standard Lean axioms: the cyclic group
`Multiplicative (ZMod 4)` is a DCI-group. -/
theorem isDCIGroup_multiplicative_zmod_four : IsDCIGroup (Multiplicative (ZMod 4)) := by
  rw [isDCIGroup_iff_loopless]
  intro S T h1S h1T ⟨φ⟩
  have hcard := ncard_eq_of_cayleyIso φ
  have hsymm := inv_eq_self_iff_of_cayleyIso φ
  let αInv : MulAut (Multiplicative (ZMod 4)) :=
    { toFun := fun x ↦ x⁻¹, invFun := fun x ↦ x⁻¹, left_inv := inv_inv, right_inv := inv_inv
      map_mul' := fun x y ↦ mul_comm x⁻¹ y⁻¹ ▸ mul_inv_rev x y }
  have hInv_e1 : αInv (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 3 := by decide
  have hInv_e2 : αInv (Multiplicative.ofAdd 2) = Multiplicative.ofAdd 2 := by decide
  have hInv_e3 : αInv (Multiplicative.ofAdd 3) = Multiplicative.ofAdd 1 := by decide
  have h13 : αInv '' ({Multiplicative.ofAdd 1} : Set (Multiplicative (ZMod 4))) =
      {Multiplicative.ofAdd 3} := by rw [Set.image_singleton, hInv_e1]
  have h31 : αInv '' ({Multiplicative.ofAdd 3} : Set (Multiplicative (ZMod 4))) =
      {Multiplicative.ofAdd 1} := by rw [Set.image_singleton, hInv_e3]
  have h12_23 : αInv '' ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} :
      Set (Multiplicative (ZMod 4))) =
      {Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} := by
    rw [Set.image_pair, hInv_e1, hInv_e2, Set.pair_comm]
  have h23_12 : αInv '' ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} :
      Set (Multiplicative (ZMod 4))) =
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} := by
    rw [Set.image_pair, hInv_e2, hInv_e3, Set.pair_comm]
  rcases zmod4_loopless_orbit_classify S h1S with
      ⟨hcS, hsS, rfl⟩ | ⟨hcS, hsS, rfl⟩ | ⟨hcS, hsS, rfl⟩ | ⟨hcS, hsS, rfl | rfl⟩ |
      ⟨hcS, hsS, rfl⟩ | ⟨hcS, hsS, rfl | rfl⟩ <;>
    rcases zmod4_loopless_orbit_classify T h1T with
      ⟨hcT, hsT, rfl⟩ | ⟨hcT, hsT, rfl⟩ | ⟨hcT, hsT, rfl⟩ | ⟨hcT, hsT, rfl | rfl⟩ |
      ⟨hcT, hsT, rfl⟩ | ⟨hcT, hsT, rfl | rfl⟩
  all_goals
    first
    | exact False.elim (by omega)
    | exact False.elim (hsS (hsymm.mpr hsT))
    | exact False.elim (hsT (hsymm.mp hsS))
    | (refine ⟨1, ?_⟩; rw [MulAut.coe_one, Set.image_id]; done)
    | exact ⟨αInv, h13⟩
    | exact ⟨αInv, h31⟩
    | exact ⟨αInv, h12_23⟩
    | exact ⟨αInv, h23_12⟩

/-- Base case (`m = 1`) under standard Lean axioms for
`Group.ExtendedDihedralSquarefreeDCIConjecture`: `ExtendedDihedralGroup 1` is a DCI-group. -/
theorem isDCIGroup_extendedDihedralGroup_one : IsDCIGroup (ExtendedDihedralGroup 1) :=
  (MulEquiv.isDCIGroup_iff ExtendedDihedralGroup.mulEquivMultiplicativeZModFour).mpr
    isDCIGroup_multiplicative_zmod_four

/-- Sharpness witness (`m = 2`, square-free even) under standard Lean axioms:
`ExtendedDihedralGroup 2` is not a CI-group. -/
theorem not_isCIGroup_extendedDihedralGroup_two : ¬ IsCIGroup (ExtendedDihedralGroup 2) := by
  intro hCI
  have hcard : Nat.card (Subgroup.zpowers (ExtendedDihedralGroup.a 2)) =
      Nat.card (Subgroup.zpowers ((ExtendedDihedralGroup.b 2) ^ 2)) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, ExtendedDihedralGroup.orderOf_a,
      ExtendedDihedralGroup.orderOf_b_sq]
  obtain ⟨α, hα⟩ := hCI.exists_mulAut_map_subgroup_eq_of_natCard_eq hcard
  have hmem : α (ExtendedDihedralGroup.a 2) ∈
      Subgroup.zpowers ((ExtendedDihedralGroup.b 2) ^ 2) := by
    rw [← hα]
    exact Subgroup.mem_map_of_mem α.toMonoidHom (Subgroup.mem_zpowers _)
  rw [← ExtendedDihedralGroup.centerTwoSubgroup_def,
    ExtendedDihedralGroup.mem_centerTwoSubgroup_iff] at hmem
  rcases hmem with h1 | hsq
  · have ha1 : ExtendedDihedralGroup.a 2 = 1 := α.injective (h1.trans (map_one α).symm)
    have hr := congrArg ExtendedDihedralGroup.rotExp ha1
    revert hr; decide
  · have ha_sq : ExtendedDihedralGroup.a 2 = (α.symm (ExtendedDihedralGroup.b 2)) ^ 2 := by
      apply α.injective
      rw [map_pow, α.apply_symm_apply, hsq]
    have hrot_sq (g : ExtendedDihedralGroup 2) : (g ^ 2).rotExp = 0 := by
      rw [pow_two, ExtendedDihedralGroup.rotExp_mul]
      rcases g with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> decide
    have hr := congrArg ExtendedDihedralGroup.rotExp ha_sq
    rw [ExtendedDihedralGroup.rotExp_a, hrot_sq] at hr
    revert hr; decide

/-- Sharpness witness (`m = 2`, square-free even) under standard Lean axioms:
`ExtendedDihedralGroup 2` is not a DCI-group, showing that oddness of `m` cannot be dropped in
`Group.ExtendedDihedralSquarefreeDCIConjecture`. -/
theorem not_isDCIGroup_extendedDihedralGroup_two : ¬ IsDCIGroup (ExtendedDihedralGroup 2) :=
  fun hDCI ↦ not_isCIGroup_extendedDihedralGroup_two hDCI.isCIGroup

end ExtendedDihedralBaseAndSharpness

/-! ### 3. Small Dihedral and Cyclic Base Cases and Sharpness Witnesses -/

section DihedralBaseCases

/-- Base case under standard Lean axioms for cyclic `2`-groups: `Multiplicative (ZMod (2 ^ k))`
is a DCI-group for `k ≤ 1`. -/
theorem isDCIGroup_multiplicative_zmod_two_pow_base {k : ℕ} (hk : k ≤ 1) :
    IsDCIGroup (Multiplicative (ZMod (2 ^ k))) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · rw [pow_zero]
    exact isDCIGroup_of_subsingleton
  · simpa using isDCIGroup_multiplicative_zmod_prime Nat.prime_two

end DihedralBaseCases

end Group

namespace DihedralGroup

section DihedralBaseAndSharpness

/-- Canonical group isomorphism `DihedralGroup 1 ≃* Multiplicative (ZMod 2)`. -/
@[expose] def mulEquivMultiplicativeZModTwo :
    DihedralGroup 1 ≃* Multiplicative (ZMod 2) where
  toFun := TauCeti.dihedralReflectionParity 1
  invFun x := if Multiplicative.toAdd x = 0 then DihedralGroup.r 0 else DihedralGroup.sr 0
  left_inv x := by
    rcases x with i | i
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp only [TauCeti.dihedralReflectionParity_r, toAdd_one, ↓reduceIte]
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp only [TauCeti.dihedralReflectionParity_sr, toAdd_ofAdd]
      rw [ite_eq_right (by decide)]
  right_inv x := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hz : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    rcases hz a with rfl | rfl
    · simp only [toAdd_ofAdd, ↓reduceIte, TauCeti.dihedralReflectionParity_r]
      rw [ofAdd_zero]
    · simp only [toAdd_ofAdd]
      rw [ite_eq_right (by decide), TauCeti.dihedralReflectionParity_sr]
  map_mul' := (TauCeti.dihedralReflectionParity 1).map_mul

/-- Evaluation of `DihedralGroup.mulEquivMultiplicativeZModTwo`. -/
@[simp]
theorem mulEquivMultiplicativeZModTwo_apply (g : DihedralGroup 1) :
    mulEquivMultiplicativeZModTwo g = TauCeti.dihedralReflectionParity 1 g :=
  rfl

/-- Base case (`m = 1`) under standard Lean axioms: `DihedralGroup 1` (`D_2`) is a DCI-group. -/
theorem isDCIGroup_one_base : Group.IsDCIGroup (DihedralGroup 1) :=
  (MulEquiv.isDCIGroup_iff mulEquivMultiplicativeZModTwo).mpr
    (Group.isDCIGroup_multiplicative_zmod_prime Nat.prime_two)

private def d12Swap : DihedralGroup 6 → DihedralGroup 6
  | .r i => match i.val with
    | 0 => .r 0 | 1 => .r 1 | 2 => .r 2
    | 3 => .sr 0 | 4 => .sr 5 | _ => .sr 4
  | .sr i => match i.val with
    | 0 => .r 3 | 1 => .r 4 | 2 => .r 5
    | 3 => .sr 3 | 4 => .sr 2 | _ => .sr 1

private def d12SwapInv : DihedralGroup 6 → DihedralGroup 6
  | .r i => match i.val with
    | 0 => .r 0 | 1 => .r 1 | 2 => .r 2
    | 3 => .sr 0 | 4 => .sr 1 | _ => .sr 2
  | .sr i => match i.val with
    | 0 => .r 3 | 1 => .sr 5 | 2 => .sr 4
    | 3 => .sr 3 | 4 => .r 5 | _ => .r 4

/-- Sharpness witness (`m = 6`, square-free even) under standard Lean axioms:
`DihedralGroup 6` (`D_{12}`) is not a DCI-group, showing that oddness of `m` is necessary for
`DihedralGroup m` (`m ≥ 3`) to be a DCI-group. -/
theorem not_isDCIGroup_six_sharp : ¬ Group.IsDCIGroup (DihedralGroup 6) := by
  intro hDCI
  have hleft : ∀ x : DihedralGroup 6, d12SwapInv (d12Swap x) = x := by
    rintro (i | i) <;> fin_cases i <;> decide
  have hright : ∀ y : DihedralGroup 6, d12Swap (d12SwapInv y) = y := by
    rintro (i | i) <;> fin_cases i <;> decide
  have hequiv : ∀ x : DihedralGroup 6, d12Swap (x * .r 3) = d12Swap x * .sr 0 := by
    rintro (i | i) <;> fin_cases i <;> decide
  let φ : (Digraph.cayley (DihedralGroup 6) {.r 3}).Iso
      (Digraph.cayley (DihedralGroup 6) {.sr 0}) :=
    { toFun := d12Swap
      invFun := d12SwapInv
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk, Digraph.cayley_adj, Set.mem_singleton_iff,
          inv_mul_eq_iff_eq_mul, ← hequiv x]
        exact ⟨fun h ↦ hleft y ▸ hleft (x * .r 3) ▸ congrArg d12SwapInv h,
          fun h ↦ congrArg d12Swap h⟩ }
  obtain ⟨α, hα⟩ := hDCI {.r 3} {.sr 0} ⟨φ⟩
  rw [Set.image_singleton, Set.singleton_eq_singleton_iff] at hα
  have hcomm : ∀ g : DihedralGroup 6, DihedralGroup.r 3 * g = g * DihedralGroup.r 3 := by
    rintro (i | i) <;> fin_cases i <;> decide
  have hsr_comm : DihedralGroup.sr (0 : ZMod 6) * DihedralGroup.r 1 =
      DihedralGroup.r 1 * DihedralGroup.sr 0 := by
    have hc := congrArg α (hcomm (α.symm (.r 1)))
    simpa [map_mul, hα] using hc
  revert hsr_comm; decide

/-- Sharpness witness (`m = 9`, non-square-free odd) under standard Lean axioms:
`DihedralGroup 9` (`D_{18}`) is not a DCI-group, showing that square-freeness of `m` is necessary
for `DihedralGroup m` to be a DCI-group. -/
theorem not_isDCIGroup_nine_sharp : ¬ Group.IsDCIGroup (DihedralGroup 9) := by
  intro hDCI
  have hrot : Group.IsDCIGroup (TauCeti.dihedralRotations 9) :=
    hDCI.subgroup (TauCeti.dihedralRotations 9)
  exact Group.not_isDCIGroup_multiplicative_zmod_nine
    ((MulEquiv.isDCIGroup_iff (TauCeti.dihedralRotationsMulEquiv 9)).mp hrot)

end DihedralBaseAndSharpness

end DihedralGroup
