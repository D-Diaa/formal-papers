module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.KNOS
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import TauCeti.LinearAlgebra.RootSystem.Isomorphism
import TauCeti.LinearAlgebra.RootSystem.Weyl.ReflectionPerm
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# Rational Base-Change Comparison for Semi-Infinite Flag Combinatorics

Compares an arbitrary finite irreducible reduced crystallographic root system `(P, b)` over a
characteristic-zero field `R` with the pinned rational root system
`(t.rationalRootSystem ht, t.rationalBase ht)` over `ℚ` of the same Cartan–Killing Dynkin type `t`,
using `TauCeti.rootPairingBaseChange` and Cartan–Killing rigidity
(`TauCeti.map_equivOfCartanMatrixEq`). Establishes compatibility of heights, coroot heights,
Coxeter lengths, maximal-parabolic intertwining Weyl elements, weight and coroot lattices,
`rootToCorootEquiv`, minuscule weights, and the KNOS minuscule inverse $K$-Chevalley walk sum
`knosWalkSum`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.exists_rationalBaseChange_comparison`
* `RootPairing.SemiInfiniteFlag.baseSupportEquiv`
* `RootPairing.SemiInfiniteFlag.rationalBaseChange_height`, `rationalBaseChange_flip_height`
* `RootPairing.SemiInfiniteFlag.rationalBaseChange_wordProd_and_length`
* `RootPairing.SemiInfiniteFlag.rationalBaseChange_intertwiningWeyl`
* `RootPairing.SemiInfiniteFlag.rationalBaseChange_weightLattice_and_corootSpan`
* `RootPairing.SemiInfiniteFlag.rationalBaseChange_knosWalkSum`
-/

public section

namespace RootPairing.SemiInfiniteFlag

section RationalBaseChange

private lemma inversions_injective {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    {u v : P.weylGroup} (h : TauCeti.inversions P b u = TauCeti.inversions P b v) : u = v := by
  have hempty : TauCeti.inversions P b (u * v⁻¹) = ∅ := by
    ext α
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hα
    obtain ⟨hα_pos, hα_neg⟩ := (TauCeti.mem_inversions P b (u * v⁻¹) α).mp hα
    set β := P.weylGroupToPerm v⁻¹ α
    have hmul : P.weylGroupToPerm (u * v⁻¹) α = P.weylGroupToPerm u β := by
      rw [map_mul, Equiv.Perm.mul_apply]
    rw [hmul] at hα_neg
    have hvβ : P.weylGroupToPerm v β = α := by
      dsimp only [β]; rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    by_cases hβ : b.IsPos β
    · have hmem_u : β ∈ TauCeti.inversions P b u :=
        (TauCeti.mem_inversions P b u β).mpr ⟨hβ, hα_neg⟩
      rw [h, TauCeti.mem_inversions, hvβ] at hmem_u
      exact hmem_u.2 hα_pos
    · have hneg_pos : b.IsPos (P.reflectionPerm β β) :=
        (TauCeti.isPos_reflectionPerm_self_iff P b β).mpr hβ
      have hv_neg : ¬ b.IsPos (P.weylGroupToPerm v (P.reflectionPerm β β)) := by
        rw [TauCeti.weylGroupToPerm_reflectionPerm_self, hvβ,
          TauCeti.isPos_reflectionPerm_self_iff, not_not]
        exact hα_pos
      have hmem_v : P.reflectionPerm β β ∈ TauCeti.inversions P b v :=
        (TauCeti.mem_inversions P b v _).mpr ⟨hneg_pos, hv_neg⟩
      rw [← h, TauCeti.mem_inversions, TauCeti.weylGroupToPerm_reflectionPerm_self] at hmem_v
      have h2 := hmem_v.2
      rw [TauCeti.isPos_reflectionPerm_self_iff, not_not] at h2
      exact hα_neg h2
  exact mul_inv_eq_one.mp ((TauCeti.inversions_eq_empty_iff_eq_one (P := P) (b := b)).mp hempty)

/-- Existence of a base-change comparison from the pinned rational root system
`((classifiedDynkinType b).rationalRootSystem _, (classifiedDynkinType b).rationalBase _)` over `ℚ`
to any finite irreducible reduced crystallographic root system `(P, b)` over a characteristic-zero
field `R`, compatible with roots, coroots, pairings, `ℚ`-scaling, simple supports, and Weyl group
actions. -/
theorem exists_rationalBaseChange_comparison
    {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] :
    let t := TauCeti.classifiedDynkinType b
    let ht := TauCeti.valid_classifiedDynkinType b
    let P₀ := t.rationalRootSystem ht
    let b₀ := t.rationalBase ht
    ∃ (eι : Fin t.numRoots ≃ ι)
      (eW : P₀.weylGroup ≃* P.weylGroup)
      (fM : (Fin t.rank → ℚ) →+ M) (fN : (Fin t.rank → ℚ) →+ N),
      (∀ i, fM (P₀.root i) = P.root (eι i)) ∧
      (∀ i, fN (P₀.coroot i) = P.coroot (eι i)) ∧
      (∀ x y, P.toLinearMap (fM x) (fN y) = ((P₀.toLinearMap x y : ℚ) : R)) ∧
      (∀ (q : ℚ) (x : Fin t.rank → ℚ), fM (q • x) = (q : R) • fM x) ∧
      (∀ (q : ℚ) (y : Fin t.rank → ℚ), fN (q • y) = (q : R) • fN y) ∧
      (∀ i, i ∈ b₀.support ↔ eι i ∈ b.support) ∧
      (∀ i, eW (RootPairing.weylGroup.ofIdx P₀ i) = RootPairing.weylGroup.ofIdx P (eι i)) ∧
      (∀ w i, P.weylGroupToPerm (eW w) (eι i) = eι (P₀.weylGroupToPerm w i)) ∧
      (∀ w x, fM (w • x) = eW w • fM x) := by
  classical
  dsimp only
  set t := TauCeti.classifiedDynkinType b
  have ht : t.Valid := TauCeti.valid_classifiedDynkinType b
  set P₀ := t.rationalRootSystem ht
  set b₀ := t.rationalBase ht
  have hdot : ∀ x y : Fin t.rank → ℚ, P₀.toLinearMap x y = x ⬝ᵥ y :=
    TauCeti.DynkinType.toLinearMap_rationalRootSystem t ht
  have _ : FaithfulSMul ℚ R := (faithfulSMul_iff_algebraMap_injective ℚ R).mpr Rat.cast_injective
  set P₀R := TauCeti.rootPairingBaseChange R P₀ hdot
  set b₀R := TauCeti.rootPairingBaseChangeBase R P₀ hdot b₀
  have _ : P₀R.IsCrystallographic := TauCeti.isCrystallographic_rootPairingBaseChange R P₀ hdot
  have _ : P₀R.IsReduced := TauCeti.isReduced_rootPairingBaseChange R P₀ hdot
  have _ : P₀R.IsRootSystem :=
    ⟨TauCeti.span_range_root_rootPairingBaseChange_eq_top R P₀ hdot
        (TauCeti.DynkinType.span_range_root_rationalRootSystem_eq_top t ht),
     TauCeti.span_range_coroot_rootPairingBaseChange_eq_top R P₀ hdot
        (TauCeti.DynkinType.span_range_coroot_rationalRootSystem_eq_top t ht)⟩
  have hct0R : TauCeti.HasCartanType P₀R b₀R t := by
    obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b₀ t).mp
      (TauCeti.DynkinType.hasCartanType_rationalRootSystem t ht)
    refine (TauCeti.hasCartanType_iff b₀R t).mpr
      ⟨(TauCeti.supportEquivRootPairingBaseChangeBase R P₀ hdot b₀).trans e, fun i j ↦ ?_⟩
    rw [TauCeti.cartanMatrix_rootPairingBaseChangeBase, Equiv.trans_apply, Equiv.trans_apply]
    exact he _ _
  obtain ⟨es, hes⟩ := hct0R.exists_supportEquiv_cartanMatrix_eq
    (TauCeti.hasCartanType_classifiedDynkinType b)
  let E : P₀R.Equiv P := b₀R.equivOfCartanMatrixEq b es hes
  have hmap : b₀R.map E = b := TauCeti.map_equivOfCartanMatrixEq b₀R b es hes
  have hrefl_eq : P₀.reflectionPerm = P₀R.reflectionPerm :=
    (TauCeti.reflectionPerm_rootPairingBaseChange R P₀ hdot).symm
  let eW0 : P₀.weylGroup ≃* P₀R.weylGroup :=
    RootPairing.weylGroupEquivOfReflectionPermEq P₀ P₀R hrefl_eq
      (RootPairing.weylGroupToPerm_injective P₀) (RootPairing.weylGroupToPerm_injective P₀R)
  let eW : P₀.weylGroup ≃* P.weylGroup := eW0.trans E.weylGroupEquiv
  let φ : (Fin t.rank → ℚ) →+ (Fin t.rank → R) := (Pi.algebraMap (Fin t.rank) ℚ R).toAddMonoidHom
  let fM : (Fin t.rank → ℚ) →+ M := E.weightEquiv.toAddEquiv.toAddMonoidHom.comp φ
  let fN : (Fin t.rank → ℚ) →+ N := E.coweightEquiv.symm.toAddEquiv.toAddMonoidHom.comp φ
  have hfM_root : ∀ i, fM (P₀.root i) = P.root (E.indexEquiv i) := fun i ↦ by
    change E.weightEquiv (Pi.algebraMap (Fin t.rank) ℚ R (P₀.root i)) = P.root (E.indexEquiv i)
    rw [← TauCeti.root_rootPairingBaseChange R P₀ hdot i]
    exact RootPairing.Hom.root_weightMap_apply P₀R P i E.toHom
  have hfN_coroot : ∀ i, fN (P₀.coroot i) = P.coroot (E.indexEquiv i) := fun i ↦ by
    change E.coweightEquiv.symm (Pi.algebraMap (Fin t.rank) ℚ R (P₀.coroot i)) =
      P.coroot (E.indexEquiv i)
    rw [← TauCeti.coroot_rootPairingBaseChange R P₀ hdot i]
    apply E.coweightEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := (RootPairing.Hom.coroot_coweightMap_apply P₀R P (E.indexEquiv i) E.toHom).symm
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hpair : ∀ x y, P.toLinearMap (fM x) (fN y) = ((P₀.toLinearMap x y : ℚ) : R) := fun x y ↦ by
    change P.toLinearMap (E.weightEquiv (φ x)) (E.coweightEquiv.symm (φ y)) = _
    rw [E.toLinearMap_weightEquiv, LinearEquiv.apply_symm_apply, hdot,
      TauCeti.toLinearMap_rootPairingBaseChange]
    simp [φ, Pi.algebraMap, ← RingHom.map_dotProduct]
  have hfM_smul : ∀ (q : ℚ) (x : Fin t.rank → ℚ), fM (q • x) = (q : R) • fM x := fun q x ↦ by
    have hq : φ (q • x) = (q : R) • φ x := by
      ext k; simp [φ, TauCeti.piAlgebraMap_apply, Pi.smul_apply, smul_eq_mul]
    change E.weightEquiv (φ (q • x)) = (q : R) • E.weightEquiv (φ x)
    rw [hq, map_smul]
  have hfN_smul : ∀ (q : ℚ) (y : Fin t.rank → ℚ), fN (q • y) = (q : R) • fN y := fun q y ↦ by
    have hq : φ (q • y) = (q : R) • φ y := by
      ext k; simp [φ, TauCeti.piAlgebraMap_apply, Pi.smul_apply, smul_eq_mul]
    change E.coweightEquiv.symm (φ (q • y)) = (q : R) • E.coweightEquiv.symm (φ y)
    rw [hq, map_smul]
  have hsupp : ∀ i, i ∈ b₀.support ↔ E.indexEquiv i ∈ b.support := fun i ↦ by
    rw [← hmap, b₀R.support_map_eq, Finset.mem_image,
      TauCeti.support_rootPairingBaseChangeBase R P₀ hdot b₀]
    exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ ↦ E.indexEquiv.injective hji ▸ hj⟩
  have heW_ofIdx : ∀ i,
      eW (RootPairing.weylGroup.ofIdx P₀ i) = RootPairing.weylGroup.ofIdx P (E.indexEquiv i) :=
    fun i ↦ by
      simp only [eW, eW0, MulEquiv.trans_apply,
        RootPairing.weylGroupEquivOfReflectionPermEq_ofIdx, RootPairing.Equiv.weylGroupEquiv_ofIdx]
  have heW_perm : ∀ w i, P.weylGroupToPerm (eW w) (E.indexEquiv i) =
      E.indexEquiv (P₀.weylGroupToPerm w i) := fun w i ↦ by
    change P.weylGroupToPerm (E.weylGroupEquiv (eW0 w)) (E.indexEquiv i) = _
    rw [E.weylGroupToPerm_weylGroupEquiv, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg E.indexEquiv
      (congrFun (congrArg DFunLike.coe
        (RootPairing.weylGroupToPerm_weylGroupEquivOfReflectionPermEq P₀ P₀R hrefl_eq
          (RootPairing.weylGroupToPerm_injective P₀)
          (RootPairing.weylGroupToPerm_injective P₀R) w)) i)
  have hfM_refl : ∀ i x, fM (P₀.reflection i x) = P.reflection (E.indexEquiv i) (fM x) :=
    fun i x ↦ by
      rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, hfM_smul, hfM_root]
      congr 2
      change ((P₀.toLinearMap x (P₀.coroot i) : ℚ) : R) =
        P.toLinearMap (fM x) (P.coroot (E.indexEquiv i))
      rw [← hfN_coroot i, hpair]
  have hfM_smul_weyl : ∀ w x, fM (w • x) = eW w • fM x := fun w ↦ by
    obtain ⟨ω, -, hprod⟩ := (TauCeti.weylCoxeterSystem P₀ b₀).exists_isReduced w
    rw [hprod]
    clear hprod w
    induction ω with
    | nil => intro x; simp
    | cons a ω ih =>
      intro x
      rw [CoxeterSystem.wordProd_cons, mul_smul, map_mul, mul_smul, ← ih x,
        TauCeti.weylCoxeterSystem_simple, heW_ofIdx]
      exact hfM_refl a.1 _
  exact ⟨E.indexEquiv, eW, fM, fN, hfM_root, hfN_coroot, hpair, hfM_smul, hfN_smul, hsupp,
    heW_ofIdx, heW_perm, hfM_smul_weyl⟩

/-- Bijection between simple-root supports induced by a root-index equivalence preserving support
membership. -/
def baseSupportEquiv {ι₀ ι : Type*} {s₀ : Finset ι₀} {s : Finset ι} (eι : ι₀ ≃ ι)
    (hsupp : ∀ i, i ∈ s₀ ↔ eι i ∈ s) : s₀ ≃ s where
  toFun k := ⟨eι k.1, (hsupp k.1).mp k.2⟩
  invFun k := ⟨eι.symm k.1, (hsupp (eι.symm k.1)).mpr (by simp [k.2])⟩
  left_inv k := Subtype.ext (eι.symm_apply_apply k.1)
  right_inv k := Subtype.ext (eι.apply_symm_apply k.1)

@[simp] theorem baseSupportEquiv_coe_apply {ι₀ ι : Type*} {s₀ : Finset ι₀} {s : Finset ι}
    (eι : ι₀ ≃ ι) (hsupp : ∀ i, i ∈ s₀ ↔ eι i ∈ s) (k : s₀) :
    (baseSupportEquiv eι hsupp k : ι) = eι k.1 := by rfl

@[simp] theorem baseSupportEquiv_coe_symm_apply {ι₀ ι : Type*} {s₀ : Finset ι₀} {s : Finset ι}
    (eι : ι₀ ≃ ι) (hsupp : ∀ i, i ∈ s₀ ↔ eι i ∈ s) (k : s) :
    ((baseSupportEquiv eι hsupp).symm k : ι₀) = eι.symm k.1 := by rfl

/-- Preservation of root heights under a rational base-change comparison. -/
theorem rationalBaseChange_height {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base)
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) {eι : ι₀ ≃ ι} {fM : M₀ →+ M}
    (hfM_root : ∀ i, fM (P₀.root i) = P.root (eι i))
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support) (i : ι₀) :
    b.height (eι i) = b₀.height i := by
  obtain ⟨f, -, -, hf⟩ := b₀.exists_root_eq_sum_int i
  rw [b₀.height_eq_sum hf]
  have hsum : P.root (eι i) = ∑ j ∈ b.support, f (eι.symm j) • P.root j := by
    rw [← hfM_root, hf, map_sum]
    refine Finset.sum_nbij (fun j ↦ eι j) (fun j hj ↦ (hsupp j).mp hj)
      (fun _ _ _ _ h ↦ eι.injective h)
      (fun k hk ↦ ⟨eι.symm k, (hsupp _).mpr (by rw [eι.apply_symm_apply]; exact hk),
        eι.apply_symm_apply k⟩)
      fun j _ ↦ ?_
    rw [map_zsmul, hfM_root, eι.symm_apply_apply]
  rw [b.height_eq_sum hsum]
  refine (Finset.sum_nbij (fun j ↦ eι j) (fun j hj ↦ (hsupp j).mp hj)
    (fun _ _ _ _ h ↦ eι.injective h)
    (fun k hk ↦ ⟨eι.symm k, (hsupp _).mpr (by rw [eι.apply_symm_apply]; exact hk),
      eι.apply_symm_apply k⟩)
    fun j _ ↦ by rw [eι.symm_apply_apply]).symm

/-- Preservation of coroot heights under a rational base-change comparison. -/
theorem rationalBaseChange_flip_height {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base)
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) {eι : ι₀ ≃ ι} {fN : N₀ →+ N}
    (hfN_coroot : ∀ i, fN (P₀.coroot i) = P.coroot (eι i))
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support) (i : ι₀) :
    b.flip.height (eι i) = b₀.flip.height i := by
  obtain ⟨f, -, -, hf⟩ := b₀.flip.exists_root_eq_sum_int i
  rw [b₀.flip.height_eq_sum hf]
  have hsum : P.flip.root (eι i) = ∑ j ∈ b.flip.support, f (eι.symm j) • P.flip.root j := by
    change P.coroot (eι i) = ∑ j ∈ b.support, f (eι.symm j) • P.coroot j
    rw [← hfN_coroot]
    change fN (P₀.flip.root i) = _
    rw [hf, map_sum]
    refine Finset.sum_nbij (fun j ↦ eι j) (fun j hj ↦ (hsupp j).mp hj)
      (fun _ _ _ _ h ↦ eι.injective h)
      (fun k hk ↦ ⟨eι.symm k, (hsupp _).mpr (by rw [eι.apply_symm_apply]; exact hk),
        eι.apply_symm_apply k⟩)
      fun j _ ↦ ?_
    rw [map_zsmul, eι.symm_apply_apply]; exact congrArg (f j • ·) (hfN_coroot j)
  rw [b.flip.height_eq_sum hsum]
  refine (Finset.sum_nbij (fun j ↦ eι j) (fun j hj ↦ (hsupp j).mp hj)
    (fun _ _ _ _ h ↦ eι.injective h)
    (fun k hk ↦ ⟨eι.symm k, (hsupp _).mpr (by rw [eι.apply_symm_apply]; exact hk),
      eι.apply_symm_apply k⟩)
    fun j _ ↦ by rw [eι.symm_apply_apply]).symm

/-- Preservation of Coxeter word products and lengths under a rational base-change comparison. -/
theorem rationalBaseChange_wordProd_and_length {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base) [Finite ι₀]
    [P₀.IsCrystallographic] [P₀.IsReduced]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsCrystallographic] [P.IsReduced]
    {eι : ι₀ ≃ ι} {eW : P₀.weylGroup ≃* P.weylGroup}
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support)
    (heW_ofIdx : ∀ i,
      eW (RootPairing.weylGroup.ofIdx P₀ i) = RootPairing.weylGroup.ofIdx P (eι i)) :
    (∀ ω : List b₀.support,
      (TauCeti.weylCoxeterSystem P b).wordProd (ω.map (baseSupportEquiv eι hsupp)) =
        eW ((TauCeti.weylCoxeterSystem P₀ b₀).wordProd ω)) ∧
    (∀ w : P₀.weylGroup,
      (TauCeti.weylCoxeterSystem P b).length (eW w) =
        (TauCeti.weylCoxeterSystem P₀ b₀).length w) := by
  let esupp := baseSupportEquiv eι hsupp
  have hwp : ∀ ω : List b₀.support,
      (TauCeti.weylCoxeterSystem P b).wordProd (ω.map esupp) =
        eW ((TauCeti.weylCoxeterSystem P₀ b₀).wordProd ω) := by
    intro ω; induction ω with
    | nil => simp
    | cons a ω ih =>
      rw [List.map_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, map_mul, ih,
        TauCeti.weylCoxeterSystem_simple, TauCeti.weylCoxeterSystem_simple, heW_ofIdx]; rfl
  refine ⟨hwp, fun w ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨ω, hred, hprod⟩ := (TauCeti.weylCoxeterSystem P₀ b₀).exists_isReduced w
    have hlen_w : (TauCeti.weylCoxeterSystem P₀ b₀).length w = ω.length := by
      rw [hprod]; exact hred.eq
    calc (TauCeti.weylCoxeterSystem P b).length (eW w)
        = (TauCeti.weylCoxeterSystem P b).length
            ((TauCeti.weylCoxeterSystem P b).wordProd (ω.map esupp)) := by rw [hwp, ← hprod]
      _ ≤ (ω.map esupp).length := (TauCeti.weylCoxeterSystem P b).length_wordProd_le _
      _ = ω.length := List.length_map _
      _ = (TauCeti.weylCoxeterSystem P₀ b₀).length w := hlen_w.symm
  · obtain ⟨ω, hred, hprod⟩ := (TauCeti.weylCoxeterSystem P b).exists_isReduced (eW w)
    have hlen_w : (TauCeti.weylCoxeterSystem P b).length (eW w) = ω.length := by
      rw [hprod]; exact hred.eq
    have hback : (ω.map esupp.symm).map esupp = ω := by rw [List.map_map]; simp
    have hprod₀ : (TauCeti.weylCoxeterSystem P₀ b₀).wordProd (ω.map esupp.symm) = w :=
      eW.injective (by rw [← hwp, hback, ← hprod])
    calc (TauCeti.weylCoxeterSystem P₀ b₀).length w
        = (TauCeti.weylCoxeterSystem P₀ b₀).length
            ((TauCeti.weylCoxeterSystem P₀ b₀).wordProd (ω.map esupp.symm)) := by rw [hprod₀]
      _ ≤ (ω.map esupp.symm).length := (TauCeti.weylCoxeterSystem P₀ b₀).length_wordProd_le _
      _ = ω.length := List.length_map _
      _ = (TauCeti.weylCoxeterSystem P b).length (eW w) := hlen_w.symm

/-- Preservation of parabolic intertwining Weyl elements `w_∘ w_J^∘` under a rational base-change
comparison. -/
theorem rationalBaseChange_intertwiningWeyl {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base) [Finite ι₀]
    [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    {eι : ι₀ ≃ ι} {eW : P₀.weylGroup ≃* P.weylGroup}
    {fM : M₀ →+ M} (hfM_inj : Function.Injective fM)
    (hfM_root : ∀ i, fM (P₀.root i) = P.root (eι i))
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support)
    (heW_perm : ∀ w i, P.weylGroupToPerm (eW w) (eι i) = eι (P₀.weylGroupToPerm w i))
    (hisPos : ∀ i, b.IsPos (eι i) ↔ b₀.IsPos i) (J : Set b₀.support) :
    eW (b₀.intertwiningWeyl J) = b.intertwiningWeyl (baseSupportEquiv eι hsupp '' J) := by
  let esupp := baseSupportEquiv eι hsupp
  refine inversions_injective P b ?_
  ext j
  obtain ⟨i, rfl⟩ := eι.surjective j
  have hinv_mem : eι i ∈ TauCeti.inversions P b (eW (b₀.intertwiningWeyl J)) ↔
      i ∈ TauCeti.inversions P₀ b₀ (b₀.intertwiningWeyl J) := by
    simp only [TauCeti.mem_inversions, hisPos, heW_perm]
  rw [hinv_mem, b₀.inversions_intertwiningWeyl, b.inversions_intertwiningWeyl,
    b₀.mem_unipotentRadicalRoots, b.mem_unipotentRadicalRoots, hisPos]
  refine and_congr_right fun _ ↦ not_congr ?_
  rw [P₀.mem_leviSet_iff, P.mem_leviSet_iff]
  have himg : fM '' (P₀.root '' (Subtype.val '' J)) =
      P.root '' (Subtype.val '' (esupp '' J)) := by
    ext v
    constructor
    · rintro ⟨_, ⟨_, ⟨a, haJ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(esupp a).1, ⟨esupp a, ⟨a, haJ, rfl⟩, rfl⟩, (hfM_root a.1).symm⟩
    · rintro ⟨_, ⟨_, ⟨a, haJ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨P₀.root a.1, ⟨a.1, ⟨a, haJ, rfl⟩, rfl⟩, hfM_root a.1⟩
  have hmap := Submodule.map_span fM.toIntLinearMap (P₀.root '' (Subtype.val '' J))
  rw [show (fM.toIntLinearMap '' (P₀.root '' (Subtype.val '' J))) =
      fM '' (P₀.root '' (Subtype.val '' J)) from rfl, himg] at hmap
  rw [← hfM_root, ← hmap, Submodule.mem_map]
  exact ⟨fun hi ↦ ⟨P₀.root i, hi, rfl⟩, fun ⟨x, hx, hfx⟩ ↦ hfM_inj hfx ▸ hx⟩

/-- Compatibility of injectivity, fundamental weights, `intPairing`, `weightLattice`, `corootSpan`,
`rootToCorootEquiv`, and `IsMinusculeWeight` under a rational base-change comparison. -/
theorem rationalBaseChange_weightLattice_and_corootSpan {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base) [P₀.IsRootSystem]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [P.IsRootSystem]
    {eι : ι₀ ≃ ι} {fM : M₀ →+ M} {fN : N₀ →+ N}
    (hfM_root : ∀ i, fM (P₀.root i) = P.root (eι i))
    (hfN_coroot : ∀ i, fN (P₀.coroot i) = P.coroot (eι i))
    (hpair : ∀ x y, P.toLinearMap (fM x) (fN y) = ((P₀.toLinearMap x y : ℚ) : R))
    (hfM_smul : ∀ (q : ℚ) (x : M₀), fM (q • x) = (q : R) • fM x)
    (hfN_smul : ∀ (q : ℚ) (y : N₀), fN (q • y) = (q : R) • fN y)
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support) :
    Function.Injective fM ∧
    Function.Injective fN ∧
    (∀ k, fM (b₀.fundamentalWeightBasis k) =
      b.fundamentalWeightBasis (baseSupportEquiv eι hsupp k)) ∧
    (∀ x y, intPairing P (fM x) (fN y) = intPairing P₀ x y) ∧
    (∀ x ∈ P₀.weightLattice, fM x ∈ P.weightLattice) ∧
    (∀ y ∈ P.weightLattice, ∃ x ∈ P₀.weightLattice, fM x = y) ∧
    (∀ y ∈ P₀.corootSpan ℤ, fN y ∈ P.corootSpan ℤ) ∧
    (∀ z ∈ P.corootSpan ℤ, ∃ y ∈ P₀.corootSpan ℤ, fN y = z) ∧
    (∀ x, fN (rootToCorootEquiv P₀ b₀ x) = rootToCorootEquiv P b (fM x)) ∧
    (∀ x, P.IsMinusculeWeight (fM x) ↔ P₀.IsMinusculeWeight x) := by
  classical
  let esupp := baseSupportEquiv eι hsupp
  have hfM_inj : Function.Injective fM := by
    refine (injective_iff_map_eq_zero fM).mpr fun x hx ↦ ?_
    refine (LinearMap.IsPerfPair.bijective_left P₀.toLinearMap).injective (LinearMap.ext fun y ↦ ?_)
    apply Rat.cast_injective (α := R)
    have h0 : P.toLinearMap (fM x) (fN y) = 0 := by rw [hx, map_zero, LinearMap.zero_apply]
    rw [hpair] at h0
    simpa using h0
  have hfN_inj : Function.Injective fN := by
    refine (injective_iff_map_eq_zero fN).mpr fun y hy ↦ ?_
    refine (LinearMap.IsPerfPair.bijective_right P₀.toLinearMap).injective
      (LinearMap.ext fun x ↦ ?_)
    apply Rat.cast_injective (α := R)
    have h0 : P.toLinearMap (fM x) (fN y) = 0 := by rw [hy, map_zero]
    rw [hpair] at h0
    simpa using h0
  have hfw : ∀ k : b₀.support,
      fM (b₀.fundamentalWeightBasis k) = b.fundamentalWeightBasis (esupp k) := by
    intro k
    refine (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
      (b.toCoweightBasis.ext fun j ↦ ?_)
    rw [b.toCoweightBasis_apply]
    obtain ⟨i, rfl⟩ := esupp.surjective j
    change P.toLinearMap (fM (b₀.fundamentalWeightBasis k)) (P.coroot (eι i.1)) =
      P.toLinearMap (b.fundamentalWeightBasis (esupp k)) (P.coroot (esupp i).1)
    rw [← hfN_coroot, hpair, b₀.toLinearMap_fundamentalWeightBasis_coroot,
      b.toLinearMap_fundamentalWeightBasis_coroot]
    split_ifs with h1 h2 h2
    · simp
    · exact (h2 (congrArg esupp h1)).elim
    · exact (h1 (esupp.injective h2)).elim
    · simp
  have hint : ∀ x y, intPairing P (fM x) (fN y) = intPairing P₀ x y := fun x y ↦ by
    by_cases h : ∃ z : ℤ, (z : ℚ) = P₀.toLinearMap x y
    · obtain ⟨z, hz⟩ := h
      rw [intPairing_eq_of_eq P₀ hz]
      exact intPairing_eq_of_eq P (by rw [hpair, ← hz]; simp)
    · have h' : ¬ ∃ z : ℤ, (z : R) = P.toLinearMap (fM x) (fN y) := by
        rintro ⟨z, hz⟩; apply h
        exact ⟨z, Rat.cast_injective (α := R) (by rw [← hpair, ← hz]; simp)⟩
      rw [intPairing_def, intPairing_def, dite_eq_right h, dite_eq_right h']
  have hfw_mem : ∀ x ∈ P₀.weightLattice, fM x ∈ P.weightLattice := fun x hx ↦ by
    rw [RootPairing.mem_weightLattice] at hx ⊢
    intro j; obtain ⟨i, rfl⟩ := eι.surjective j; obtain ⟨z, hz⟩ := hx i
    refine ⟨z, ?_⟩
    change P.toLinearMap (fM x) (P.coroot (eι i)) = (z : R)
    rw [← hfN_coroot, hpair]
    change ((P₀.coroot' i x : ℚ) : R) = (z : R); rw [hz]; simp
  have hfw_surj : ∀ y ∈ P.weightLattice, ∃ x ∈ P₀.weightLattice, fM x = y := fun y hy ↦ by
    let x : M₀ := ∑ k : b₀.support,
      intPairing P y (P.coroot (esupp k).1) • b₀.fundamentalWeightBasis k
    refine ⟨x, Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (b₀.fundamentalWeightBasis_mem_weightLattice k), ?_⟩
    refine (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
      (b.toCoweightBasis.ext fun j ↦ ?_)
    rw [b.toCoweightBasis_apply]
    obtain ⟨i, rfl⟩ := esupp.surjective j
    change P.toLinearMap (fM x) (P.coroot (esupp i).1) = P.toLinearMap y (P.coroot (esupp i).1)
    dsimp only [x]
    rw [map_sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [map_zsmul, hfw, map_zsmul, LinearMap.smul_apply,
        b.toLinearMap_fundamentalWeightBasis_coroot, ite_eq_left rfl, zsmul_eq_mul, mul_one]
      exact cast_intPairing P hy (Submodule.subset_span ⟨_, rfl⟩)
    · intro k _ hki
      rw [map_zsmul, hfw, map_zsmul, LinearMap.smul_apply,
        b.toLinearMap_fundamentalWeightBasis_coroot,
        ite_eq_right (fun h ↦ hki (esupp.injective h)), smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcor_mem : ∀ y ∈ P₀.corootSpan ℤ, fN y ∈ P.corootSpan ℤ := fun y hy ↦
    Submodule.span_induction (p := fun y _ ↦ fN y ∈ P.corootSpan ℤ)
      (by rintro _ ⟨i, rfl⟩; rw [hfN_coroot]; exact Submodule.subset_span ⟨eι i, rfl⟩)
      (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
      (fun a _ _ h1 ↦ by rw [map_zsmul]; exact Submodule.smul_mem _ a h1) hy
  have hcor_surj : ∀ z ∈ P.corootSpan ℤ, ∃ y ∈ P₀.corootSpan ℤ, fN y = z := fun z hz ↦
    Submodule.span_induction (p := fun z _ ↦ ∃ y ∈ P₀.corootSpan ℤ, fN y = z)
      (by rintro _ ⟨j, rfl⟩
          exact ⟨P₀.coroot (eι.symm j), Submodule.subset_span ⟨_, rfl⟩,
            by rw [hfN_coroot, eι.apply_symm_apply]⟩)
      ⟨0, zero_mem _, map_zero _⟩
      (fun _ _ _ _ ⟨y₁, hy₁, h1⟩ ⟨y₂, hy₂, h2⟩ ↦
        ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, h1, h2]⟩)
      (fun a _ _ ⟨y, hy, h1⟩ ↦ ⟨a • y, Submodule.smul_mem _ a hy, by rw [map_zsmul, h1]⟩) hz
  have hrtc : ∀ x : M₀, fN (rootToCorootEquiv P₀ b₀ x) = rootToCorootEquiv P b (fM x) := fun x ↦ by
    have hrep := b₀.toWeightBasis.sum_repr x
    rw [← hrep, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [b₀.toWeightBasis_apply, map_smul, hfN_smul, hfM_smul, map_smul,
      rootToCorootEquiv_root_of_mem_support P₀ b₀ k.2, hfN_coroot, hfM_root,
      rootToCorootEquiv_root_of_mem_support P b ((hsupp k.1).mp k.2)]
  have hmin_iff : ∀ x : M₀, P.IsMinusculeWeight (fM x) ↔ P₀.IsMinusculeWeight x := fun x ↦ by
    simp only [RootPairing.isMinusculeWeight_iff]
    constructor
    · intro h i; obtain ⟨z, hz1, hz2⟩ := h (eι i)
      refine ⟨z, hz1, Rat.cast_injective (α := R) ?_⟩
      change ((P₀.toLinearMap x (P₀.coroot i) : ℚ) : R) = ((z : ℚ) : R)
      rw [← hpair, hfN_coroot, Rat.cast_intCast]; exact hz2
    · intro h j; obtain ⟨i, rfl⟩ := eι.surjective j; obtain ⟨z, hz1, hz2⟩ := h i
      refine ⟨z, hz1, ?_⟩
      change P.toLinearMap (fM x) (P.coroot (eι i)) = (z : R)
      rw [← hfN_coroot, hpair]
      change ((P₀.coroot' i x : ℚ) : R) = (z : R); rw [hz2]; simp
  exact ⟨hfM_inj, hfN_inj, hfw, hint, hfw_mem, hfw_surj, hcor_mem, hcor_surj, hrtc, hmin_iff⟩

/-- Preservation of the KNOS minuscule inverse $K$-Chevalley walk sum `knosWalkSum` under a
rational base-change comparison. -/
theorem rationalBaseChange_knosWalkSum {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base) [Finite ι₀]
    [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    {eι : ι₀ ≃ ι} {eW : P₀.weylGroup ≃* P.weylGroup}
    {fM : M₀ →+ M} {fN : N₀ →+ N}
    {eP : P₀.weightLattice ≃+ P.weightLattice} {eQ : P₀.corootSpan ℤ ≃+ P.corootSpan ℤ}
    (heP_val : ∀ x, (eP x : M) = fM x.1) (heQ_val : ∀ y, (eQ y : N) = fN y.1)
    (hfM_root : ∀ i, fM (P₀.root i) = P.root (eι i))
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support)
    (heW_ofIdx : ∀ i,
      eW (RootPairing.weylGroup.ofIdx P₀ i) = RootPairing.weylGroup.ofIdx P (eι i))
    (heW_perm : ∀ w i, P.weylGroupToPerm (eW w) (eι i) = eι (P₀.weylGroupToPerm w i))
    (hfM_weyl : ∀ w x, fM (w • x) = eW w • fM x)
    (hrefl_perm : ∀ i j, eι (P₀.reflectionPerm i j) = P.reflectionPerm (eι i) (eι j))
    (hposAbs : ∀ i, TauCeti.posRootAbs P b (eι i) = eι (TauCeti.posRootAbs P₀ b₀ i))
    (hqbg : ∀ u α, TauCeti.QBGEdge P b (eW u) (eι α) ↔ TauCeti.QBGEdge P₀ b₀ u α)
    (hw₀ : eW (TauCeti.longestElement P₀ b₀) = TauCeti.longestElement P b)
    (hrtc : ∀ x, fN (rootToCorootEquiv P₀ b₀ x) = rootToCorootEquiv P b (fM x))
    (hintForm : ∀ x y, intForm P b (fM x) (fM y) = intForm P₀ b₀ x y)
    (hcomm₀ : ∀ i j, P₀.pairingIn ℤ i j = P₀.pairingIn ℤ j i)
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (hfw_mem : ∀ x ∈ P₀.weightLattice, fM x ∈ P.weightLattice)
    (lam : M₀) (hlam : lam ∈ P₀.weightLattice) (ωx ωy : List b₀.support) (w : P₀.weylGroup) :
    let eK : SemiInfKGroup P₀ ≃ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
      Finsupp.domLCongr (eW.toEquiv.prodCongr (eQ.toEquiv.prodCongr eP.toEquiv))
    eK (knosWalkSum P₀ b₀ lam hlam ωx ωy w) =
      knosWalkSum P b (fM lam) (hfw_mem lam hlam)
        (ωx.map (baseSupportEquiv eι hsupp)) (ωy.map (baseSupportEquiv eι hsupp)) (eW w) := by
  classical
  dsimp only
  let esupp := baseSupportEquiv eι hsupp
  let eIdx := eW.toEquiv.prodCongr (eQ.toEquiv.prodCongr eP.toEquiv)
  let eK : SemiInfKGroup P₀ ≃ₗ[LaurentPolynomial ℤ] SemiInfKGroup P := Finsupp.domLCongr eIdx
  obtain ⟨hwordProd, hlength⟩ :=
    rationalBaseChange_wordProd_and_length P₀ b₀ P b hsupp heW_ofIdx
  have hknos_seq : knosRootSeq P b (ωx.map esupp) (ωy.map esupp) =
      (knosRootSeq P₀ b₀ ωx ωy).map eι := by
    rw [knosRootSeq_def, knosRootSeq_def, List.map_append]
    congr 1
    · refine List.ext_getElem (by simp) fun t ht1 ht2 ↦ ?_
      rw [getElem_minusculePrefixRoots, List.getElem_map (f := eι), getElem_minusculePrefixRoots,
        ← List.map_take, hwordProd]
      have hget_x : ((ωx.map esupp)[t]'(by simpa using ht1)).1 =
          eι (ωx[t]'(by simpa using ht1)).1 := by simp [esupp]
      rw [hget_x]
      exact heW_perm _ _
    · refine List.ext_getElem (by simp) fun t ht1 ht2 ↦ ?_
      rw [getElem_minusculeSuffixRoots, List.getElem_map, getElem_minusculeSuffixRoots,
        RootPairing.Base.reducedWordRoot_def, RootPairing.Base.reducedWordRoot_def,
        ← List.map_drop, hwordProd, ← map_inv]
      have hget_y : ((ωy.map esupp)[t]'(by simpa using ht1)).1 =
          eι (ωy[t]'(by simpa using ht1)).1 := by simp [esupp]
      change P.weylGroupToPerm _ ((ωy.map esupp)[t]'(by simpa using ht1)).1 = _
      rw [hget_y]
      exact heW_perm _ _
  have hlen : (knosRootSeq P₀ b₀ ωx ωy).length =
      (knosRootSeq P b (ωx.map esupp) (ωy.map esupp)).length := by simp
  let fIdx : Fin (knosRootSeq P₀ b₀ ωx ωy).length ≃
      Fin (knosRootSeq P b (ωx.map esupp) (ωy.map esupp)).length := finCongr hlen
  let fVtx : Fin ((knosRootSeq P₀ b₀ ωx ωy).length + 1) ≃
      Fin ((knosRootSeq P b (ωx.map esupp) (ωy.map esupp)).length + 1) := finCongr (by omega)
  have hget : ∀ t : Fin (knosRootSeq P₀ b₀ ωx ωy).length,
      (knosRootSeq P b (ωx.map esupp) (ωy.map esupp))[fIdx t] =
        eι (knosRootSeq P₀ b₀ ωx ωy)[t] := fun t ↦ by
    have h1 : ((knosRootSeq P₀ b₀ ωx ωy).map eι)[t.1]'(by simpa using t.2) =
        eι (knosRootSeq P₀ b₀ ωx ωy)[t] := List.getElem_map ..
    simpa [fIdx, ← hknos_seq] using h1
  have hwalk_iff : ∀ (ws : Fin ((knosRootSeq P₀ b₀ ωx ωy).length + 1) → P₀.weylGroup),
      IsQuantumWalk P b (knosRootSeq P b (ωx.map esupp) (ωy.map esupp)) (eW w)
          (fun k ↦ eW (ws (fVtx.symm k))) ↔
        IsQuantumWalk P₀ b₀ (knosRootSeq P₀ b₀ ωx ωy) w ws := fun ws ↦ by
    rw [isQuantumWalk_iff, isQuantumWalk_iff]
    refine and_congr (by simp [fVtx]) ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
    · have ht := h (fIdx t)
      have hcs : fVtx.symm (fIdx t).castSucc = t.castSucc := Fin.ext rfl
      have hsc : fVtx.symm (fIdx t).succ = t.succ := Fin.ext rfl
      rw [hcs, hsc, hget] at ht
      rcases ht with hst | ⟨hmul, hedge⟩
      · exact Or.inl (eW.injective hst)
      · right
        refine ⟨eW.injective (by rw [map_mul, heW_ofIdx]; exact hmul), ?_⟩
        rw [← map_inv, heW_perm, hposAbs] at hedge
        exact (hqbg _ _).mp hedge
    · obtain ⟨u, rfl⟩ := fIdx.surjective t
      have hcs : fVtx.symm (fIdx u).castSucc = u.castSucc := Fin.ext rfl
      have hsc : fVtx.symm (fIdx u).succ = u.succ := Fin.ext rfl
      rw [hcs, hsc, hget]
      rcases h u with hst | ⟨hmul, hedge⟩
      · exact Or.inl (congrArg eW hst)
      · right
        refine ⟨by rw [hmul, map_mul, heW_ofIdx], ?_⟩
        rw [← map_inv, heW_perm, hposAbs]
        exact (hqbg _ _).mpr hedge
  have hstayN : ∀ (ws : Fin ((knosRootSeq P₀ b₀ ωx ωy).length + 1) → P₀.weylGroup)
      (t : Fin (knosRootSeq P₀ b₀ ωx ωy).length),
      fIdx t ∈ knosStayNegSet P b (ωx.map esupp) (ωy.map esupp)
          (fun k ↦ eW (ws (fVtx.symm k))) ↔
        t ∈ knosStayNegSet P₀ b₀ ωx ωy ws := fun ws t ↦ by
    have hcs : fVtx.symm (fIdx t).castSucc = t.castSucc := Fin.ext rfl
    have hsc : fVtx.symm (fIdx t).succ = t.succ := Fin.ext rfl
    rw [mem_knosStayNegSet, mem_knosStayNegSet, List.length_map, hcs, hsc, hget,
      eW.injective.eq_iff, ← map_inv, heW_perm, ← hsupp]; rfl
  have hstayP : ∀ (ws : Fin ((knosRootSeq P₀ b₀ ωx ωy).length + 1) → P₀.weylGroup)
      (t : Fin (knosRootSeq P₀ b₀ ωx ωy).length),
      fIdx t ∈ knosStayPosSet P b (ωx.map esupp) (ωy.map esupp)
          (fun k ↦ eW (ws (fVtx.symm k))) ↔
        t ∈ knosStayPosSet P₀ b₀ ωx ωy ws := fun ws t ↦ by
    have hcs : fVtx.symm (fIdx t).castSucc = t.castSucc := Fin.ext rfl
    have hsc : fVtx.symm (fIdx t).succ = t.succ := Fin.ext rfl
    rw [mem_knosStayPosSet, mem_knosStayPosSet, List.length_map, hcs, hsc, hget,
      eW.injective.eq_iff, ← map_inv, heW_perm, ← hrefl_perm, ← hsupp]; rfl
  have hstay : ∀ (ws : Fin ((knosRootSeq P₀ b₀ ωx ωy).length + 1) → P₀.weylGroup)
      (t : Fin (knosRootSeq P₀ b₀ ωx ωy).length),
      fIdx t ∈ knosStaySet P b (ωx.map esupp) (ωy.map esupp)
          (fun k ↦ eW (ws (fVtx.symm k))) ↔
        t ∈ knosStaySet P₀ b₀ ωx ωy ws := fun ws t ↦ by
    rw [mem_knosStaySet, mem_knosStaySet, hstayN, hstayP]
  let eWalk : KNOSDecoratedWalk P₀ b₀ ωx ωy w ≃
      KNOSDecoratedWalk P b (ωx.map esupp) (ωy.map esupp) (eW w) :=
    { toFun := fun d ↦
        ⟨(fun k ↦ eW (d.1.1 (fVtx.symm k)), fun t ↦ d.1.2 (fIdx.symm t)),
         ⟨(hwalk_iff d.1.1).mpr d.2.1, fun t ht ↦ by
            obtain ⟨u, rfl⟩ := fIdx.surjective t
            change d.1.2 (fIdx.symm (fIdx u)) = false
            rw [Equiv.symm_apply_apply]
            exact d.2.2 u (mt (hstay d.1.1 u).mpr ht)⟩⟩
      invFun := fun d ↦
        ⟨(fun k ↦ eW.symm (d.1.1 (fVtx k)), fun t ↦ d.1.2 (fIdx t)),
         ⟨(hwalk_iff _).mp (by convert d.2.1 using 1; ext k; simp), fun u hu ↦ by
            refine d.2.2 (fIdx u) fun hmem ↦ hu ?_
            apply (hstay (fun k ↦ eW.symm (d.1.1 (fVtx k))) u).mp
            convert hmem using 2; ext k; simp⟩⟩
      left_inv := fun d ↦ Subtype.ext (Prod.ext (funext fun k ↦ by simp) (funext fun t ↦ by simp))
      right_inv := fun d ↦
        Subtype.ext (Prod.ext (funext fun k ↦ by simp) (funext fun t ↦ by simp)) }
  rw [knosWalkSum_def, knosWalkSum_def, map_sum]
  refine Fintype.sum_equiv eWalk _ _ fun d ↦ ?_
  let ws' := (eWalk d).1.1
  let bb' := (eWalk d).1.2
  have hdown : ∀ t : Fin (knosRootSeq P₀ b₀ ωx ωy).length,
      fIdx t ∈ downStepSet P b (knosRootSeq P b (ωx.map esupp) (ωy.map esupp)) ws' ↔
        t ∈ downStepSet P₀ b₀ (knosRootSeq P₀ b₀ ωx ωy) d.1.1 := fun t ↦ by
    have hcs : fVtx.symm (fIdx t).castSucc = t.castSucc := Fin.ext rfl
    have hsc : fVtx.symm (fIdx t).succ = t.succ := Fin.ext rfl
    rw [mem_downStepSet, mem_downStepSet]
    change (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx t).succ))) <
        (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx t).castSucc))) ↔ _
    rw [hcs, hsc, hlength, hlength]
  have hsign : knosSign P b (ωx.map esupp) (ωy.map esupp) ws' bb' =
      knosSign P₀ b₀ ωx ωy d.1.1 d.1.2 := by
    rw [knosSign_def, knosSign_def]
    have hp1 : (∏ _t ∈ @Finset.filter _
          (fun t : Fin (knosRootSeq P b (ωx.map esupp) (ωy.map esupp)).length ↦
            t.1 < (ωx.map esupp).length ∧
            (TauCeti.weylCoxeterSystem P b).length (ws' t.succ) <
              (TauCeti.weylCoxeterSystem P b).length (ws' t.castSucc))
          (Classical.decPred _) Finset.univ, (-1 : ℤ)) =
        ∏ _t ∈ @Finset.filter _ (fun t : Fin (knosRootSeq P₀ b₀ ωx ωy).length ↦
          t.1 < ωx.length ∧
          (TauCeti.weylCoxeterSystem P₀ b₀).length (d.1.1 t.succ) <
            (TauCeti.weylCoxeterSystem P₀ b₀).length (d.1.1 t.castSucc))
          (Classical.decPred _) Finset.univ, (-1 : ℤ) := by
      refine (Finset.prod_nbij (fun t ↦ fIdx t) ?_ (fun _ _ _ _ h ↦ fIdx.injective h) ?_
        (fun _ _ ↦ rfl)).symm
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hcs : fVtx.symm (fIdx t).castSucc = t.castSucc := Fin.ext rfl
        have hsc : fVtx.symm (fIdx t).succ = t.succ := Fin.ext rfl
        exact ⟨by simpa [fIdx] using ht.1, by
          change (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx t).succ))) <
            (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx t).castSucc)))
          rw [hcs, hsc, hlength, hlength]; exact ht.2⟩
      · intro t ht; obtain ⟨u, rfl⟩ := fIdx.surjective t
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          List.length_map] at ht
        have hcs : fVtx.symm (fIdx u).castSucc = u.castSucc := Fin.ext rfl
        have hsc : fVtx.symm (fIdx u).succ = u.succ := Fin.ext rfl
        refine ⟨u, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 := ht.2
        change (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx u).succ))) <
          (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx u).castSucc))) at h2
        rw [hcs, hsc, hlength, hlength] at h2
        exact ⟨ht.1, h2⟩
    have hp2 : (∏ _t ∈ @Finset.filter _
          (fun t : Fin (knosRootSeq P b (ωx.map esupp) (ωy.map esupp)).length ↦
            (ωx.map esupp).length ≤ t.1 ∧
            (TauCeti.weylCoxeterSystem P b).length (ws' t.castSucc) <
              (TauCeti.weylCoxeterSystem P b).length (ws' t.succ))
          (Classical.decPred _) Finset.univ, (-1 : ℤ)) =
        ∏ _t ∈ @Finset.filter _ (fun t : Fin (knosRootSeq P₀ b₀ ωx ωy).length ↦
          ωx.length ≤ t.1 ∧
          (TauCeti.weylCoxeterSystem P₀ b₀).length (d.1.1 t.castSucc) <
            (TauCeti.weylCoxeterSystem P₀ b₀).length (d.1.1 t.succ))
          (Classical.decPred _) Finset.univ, (-1 : ℤ) := by
      refine (Finset.prod_nbij (fun t ↦ fIdx t) ?_ (fun _ _ _ _ h ↦ fIdx.injective h) ?_
        (fun _ _ ↦ rfl)).symm
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hcs : fVtx.symm (fIdx t).castSucc = t.castSucc := Fin.ext rfl
        have hsc : fVtx.symm (fIdx t).succ = t.succ := Fin.ext rfl
        exact ⟨by simpa [fIdx] using ht.1, by
          change (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx t).castSucc))) <
            (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx t).succ)))
          rw [hcs, hsc, hlength, hlength]; exact ht.2⟩
      · intro t ht; obtain ⟨u, rfl⟩ := fIdx.surjective t
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          List.length_map] at ht
        have hcs : fVtx.symm (fIdx u).castSucc = u.castSucc := Fin.ext rfl
        have hsc : fVtx.symm (fIdx u).succ = u.succ := Fin.ext rfl
        refine ⟨u, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 := ht.2
        change (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx u).castSucc))) <
          (TauCeti.weylCoxeterSystem P b).length (eW (d.1.1 (fVtx.symm (fIdx u).succ))) at h2
        rw [hcs, hsc, hlength, hlength] at h2
        exact ⟨ht.1, h2⟩
    have hp3 : (∏ t ∈ knosStaySet P b (ωx.map esupp) (ωy.map esupp) ws',
          if bb' t then (-1 : ℤ) else 1) =
        ∏ t ∈ knosStaySet P₀ b₀ ωx ωy d.1.1, if d.1.2 t then (-1 : ℤ) else 1 := by
      refine (Finset.prod_nbij (fun t ↦ fIdx t)
        (fun t ht ↦ (hstay d.1.1 t).mpr ht) (fun _ _ _ _ h ↦ fIdx.injective h)
        (fun t ht ↦ let ⟨u, hu⟩ := fIdx.surjective t; ⟨u, (hstay d.1.1 u).mp (hu ▸ ht), hu⟩)
        fun t _ ↦ by simp [bb', eWalk]).symm
    rw [hp1, hp2, hp3]
  have hwtStep : ∀ t : Fin (knosRootSeq P₀ b₀ ωx ωy).length,
      knosWtStep P b (ωx.map esupp) (ωy.map esupp) ws' bb' (fIdx t) =
        fM (knosWtStep P₀ b₀ ωx ωy d.1.1 d.1.2 t) := fun t ↦ by
    have hv : TauCeti.longestElement P b •
          P.root (P.weylGroupToPerm (ws' (fIdx t).castSucc)⁻¹
            (knosRootSeq P b (ωx.map esupp) (ωy.map esupp))[fIdx t]) =
        fM (TauCeti.longestElement P₀ b₀ •
          P₀.root (P₀.weylGroupToPerm (d.1.1 t.castSucc)⁻¹ (knosRootSeq P₀ b₀ ωx ωy)[t])) := by
      rw [hfM_weyl, hw₀, hfM_root]
      change TauCeti.longestElement P b • P.root (P.weylGroupToPerm (eW (d.1.1 t.castSucc))⁻¹
        (knosRootSeq P b (ωx.map esupp) (ωy.map esupp))[fIdx t]) = _
      rw [hget, ← map_inv, heW_perm]
    rw [knosWtStep_def, knosWtStep_def]; dsimp only
    have hbb : bb' (fIdx t) = d.1.2 t := by simp [bb', eWalk]
    by_cases h1 : t ∈ knosStayNegSet P₀ b₀ ωx ωy d.1.1
    · have h1' : fIdx t ∈ knosStayNegSet P b (ωx.map esupp) (ωy.map esupp) ws' :=
        (hstayN d.1.1 t).mpr h1
      rw [ite_eq_left h1', ite_eq_left h1, hbb]
      cases d.1.2 t
      · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
      · simp only [↓reduceIte, map_neg, hv]
    · have h1' : fIdx t ∉ knosStayNegSet P b (ωx.map esupp) (ωy.map esupp) ws' :=
        mt (hstayN d.1.1 t).mp h1
      rw [ite_eq_right h1', ite_eq_right h1]
      by_cases h2 : t ∈ knosStayPosSet P₀ b₀ ωx ωy d.1.1
      · have h2' : fIdx t ∈ knosStayPosSet P b (ωx.map esupp) (ωy.map esupp) ws' :=
          (hstayP d.1.1 t).mpr h2
        rw [ite_eq_left h2', ite_eq_left h2, hbb]
        cases d.1.2 t
        · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
        · simp only [↓reduceIte, hv]
      · have h2' : fIdx t ∉ knosStayPosSet P b (ωx.map esupp) (ωy.map esupp) ws' :=
          mt (hstayP d.1.1 t).mp h2
        rw [ite_eq_right h2', ite_eq_right h2]
        by_cases h3 : t ∈ downStepSet P₀ b₀ (knosRootSeq P₀ b₀ ωx ωy) d.1.1
        · rw [ite_eq_left ((hdown t).mpr h3), ite_eq_left h3, hv]
        · rw [ite_eq_right (mt (hdown t).mp h3), ite_eq_right h3, map_zero]
  have hwtPref : ∀ k : ℕ,
      knosWtPrefix P b (ωx.map esupp) (ωy.map esupp) ws' bb' k =
        fM (knosWtPrefix P₀ b₀ ωx ωy d.1.1 d.1.2 k) := fun k ↦ by
    rw [knosWtPrefix_def, knosWtPrefix_def, map_sum]
    refine (Finset.sum_nbij (fun t ↦ fIdx t)
      (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht)
      (fun _ _ _ _ h ↦ fIdx.injective h)
      (fun t ht ↦ let ⟨u, hu⟩ := fIdx.surjective t
        ⟨u, by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          have hval : (fIdx u).1 = u.1 := rfl
          rw [← hu, hval] at ht; exact ht, hu⟩)
      fun t _ ↦ (hwtStep t).symm).symm
  have hwt : knosWt P b (ωx.map esupp) (ωy.map esupp) ws' bb' =
      fM (knosWt P₀ b₀ ωx ωy d.1.1 d.1.2) := by
    rw [knosWt_def, knosWt_def, ← hlen]; exact hwtPref (knosRootSeq P₀ b₀ ωx ωy).length
  have hwa : ws' ⟨(ωx.map esupp).length, by simp⟩ = eW (d.1.1 ⟨ωx.length, by simp⟩) :=
    congrArg (fun k ↦ eW (d.1.1 k)) (Fin.ext (by simp [fVtx]))
  have hdeg : knosDeg P b (ωx.map esupp) (ωy.map esupp) ws' bb' (fM lam) =
      knosDeg P₀ b₀ ωx ωy d.1.1 d.1.2 lam := by
    rw [knosDeg_eq_half_intForm_add P b (ωx.map esupp) (ωy.map esupp) ws' bb' hcomm,
      knosDeg_eq_half_intForm_add P₀ b₀ ωx ωy d.1.1 d.1.2 hcomm₀, hwt, hintForm, hwa,
      List.length_map, hwtPref]
    have hmid : -(TauCeti.longestElement P b • (eW (d.1.1 ⟨ωx.length, by simp⟩))⁻¹ • fM lam) =
        fM (-(TauCeti.longestElement P₀ b₀ • (d.1.1 ⟨ωx.length, by simp⟩)⁻¹ • lam)) := by
      rw [map_neg, hfM_weyl, hw₀, hfM_weyl, map_inv]
    rw [hmid, hintForm]
  have heK_sb : ∀ u ξ ν,
      eK (schubertLineBundle P₀ u ξ ν) = schubertLineBundle P (eW u) (eQ ξ) (eP ν) :=
    fun u ξ ν ↦ by
      rw [schubertLineBundle_def, schubertLineBundle_def]
      exact Finsupp.equivMapDomain_single eIdx (u, ξ, ν) 1
  have hend : eW (walkEnd P₀ d.1.1) = walkEnd P ws' := by
    rw [walkEnd_def, walkEnd_def]
    exact congrArg (fun k ↦ eW (d.1.1 k)) (Fin.ext (by simp [fVtx]))
  rw [knosWalkTerm_def, knosWalkTerm_def, map_smul, heK_sb, hsign, hdeg, hend]
  congr 1
  refine congrArg₂ (schubertLineBundle P (walkEnd P ws')) (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [heQ_val]; dsimp only; rw [hrtc, map_neg, hfM_weyl, hw₀, hwt]
  · rw [heP_val]; dsimp only
    rw [map_add, map_neg, hfM_weyl, hw₀, hfM_weyl, map_inv, hwt]
    change -(TauCeti.longestElement P b • (eW (d.1.1 ⟨ωx.length, by simp⟩))⁻¹ • fM lam) + _ =
      -(TauCeti.longestElement P b • (ws' ⟨(ωx.map esupp).length, by simp⟩)⁻¹ • fM lam) + _
    rw [hwa]

end RationalBaseChange

end RootPairing.SemiInfiniteFlag
