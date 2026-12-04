module

public import PaperLib.GroupTheory.ArithmeticLattice.Arithmetic
public import Mathlib.GroupTheory.SemidirectProduct

import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Just Infinite and Hereditarily Just Infinite Discrete Groups

An infinite group $G$ is **just infinite** (`Group.IsJustInfinite`, reused from
`PaperLib.GroupTheory.ArithmeticLattice.Arithmetic`) if every nontrivial normal subgroup
$N \trianglelefteq G$ has finite index (equivalently, every normal subgroup is either trivial or of
finite index). It is **hereditarily just infinite** (`PaperLib.Group.IsHereditarilyJustInfinite`)
if it is residually finite and every finite-index subgroup $H \le G$ is just infinite.

## Main definitions

* `PaperLib.Group.IsHereditarilyJustInfinite`: canonical `Prop` class extending
  `Group.IsJustInfinite` for residually finite groups whose finite-index subgroups are all just
  infinite.
* `PaperLib.Group.z2Rot4Step`: the $90^\circ$ rotation automorphism `(x, y) ↦ (-y, x)` of
  `Multiplicative (Fin 2 → ℤ)`.
* `PaperLib.Group.z2Rot4Aut`: the $90^\circ$ rotation action of `Multiplicative (ZMod 4)` on
  `Multiplicative (Fin 2 → ℤ)`.
* `PaperLib.Group.z2Rot4Group`: the crystallographic semidirect product
  `Multiplicative (Fin 2 → ℤ) ⋊[z2Rot4Aut] Multiplicative (ZMod 4)`.

## Main results

* Helper API and characterizations for `Group.IsJustInfinite`:
  `PaperLib.Group.IsJustInfinite.finiteIndex_of_normal_of_ne_bot`,
  `PaperLib.Group.IsJustInfinite.finite_quotient_of_normal_of_ne_bot`,
  `PaperLib.Group.IsJustInfinite.infinite_of_normal_of_ne_bot`,
  `PaperLib.Group.isJustInfinite_iff_finiteIndex`,
  `PaperLib.Group.isJustInfinite_iff_finite_quotient`,
  `PaperLib.Group.IsJustInfinite.eq_bot_of_normal_of_finite`,
  `PaperLib.Group.IsJustInfinite.eq_bot_of_normal_of_infinite_quotient`,
  `PaperLib.Group.IsJustInfinite.of_mulEquiv`.
* Infinite simple groups:
  `PaperLib.IsSimpleGroup.isJustInfinite`,
  `PaperLib.IsSimpleGroup.not_residuallyFinite`,
  `PaperLib.IsSimpleGroup.not_isHereditarilyJustInfinite`.
* Characterization and isomorphism invariance of hereditarily just infinite groups:
  `PaperLib.Group.isHereditarilyJustInfinite_def`,
  `PaperLib.Group.isHereditarilyJustInfinite_iff`,
  `PaperLib.Group.IsHereditarilyJustInfinite.of_mulEquiv`,
  `PaperLib.MulEquiv.isHereditarilyJustInfinite_iff`.
* Concrete positive, negative, and separating witnesses:
  `PaperLib.Group.isJustInfinite_multiplicative_int`,
  `PaperLib.Group.isHereditarilyJustInfinite_multiplicative_int`,
  `PaperLib.Group.isHereditarilyJustInfinite_dihedralGroup_zero`,
  `PaperLib.Group.not_isJustInfinite_of_finite`,
  `PaperLib.Group.not_isJustInfinite_fin_two_multiplicative_int`,
  `PaperLib.Group.z2Rot4Step_def`, `PaperLib.Group.z2Rot4Step_apply`,
  `PaperLib.Group.z2Rot4Aut_def`, `PaperLib.Group.z2Rot4Aut_ofAdd_one`,
  `PaperLib.Group.fg_z2Rot4Group`, `PaperLib.Group.residuallyFinite_z2Rot4Group`,
  `PaperLib.Group.isJustInfinite_z2Rot4Group`,
  `PaperLib.Group.not_isHereditarilyJustInfinite_z2Rot4Group`.

## References

* J. S. Wilson, *Groups with every proper quotient finite*, Math. Proc. Cambridge Philos. Soc.
  **69** (1971), 373–391. DOI: 10.1017/S0305004100046818.
* J. S. Wilson, *Profinite Groups*, London Math. Soc. Monogr. (N.S.) **19**, Clarendon Press,
  Oxford, 1998. DOI: 10.1093/oso/9780198500827.001.0001.
* R. I. Grigorchuk, *Just Infinite Branch Groups*, in *New Horizons in pro-p Groups*, Progr. Math.
  **184**, Birkhäuser Boston, 2000, pp. 121–179. DOI: 10.1007/978-1-4612-1380-2_4.
* J. S. Wilson, *On Just Infinite Abstract and Profinite Groups*, in *New Horizons in pro-p
  Groups*, Progr. Math. **184**, Birkhäuser Boston, 2000, pp. 181–203.
  DOI: 10.1007/978-1-4612-1380-2_5.
-/

public section

namespace PaperLib

namespace Group

open _root_.Group

/-! ### 1. Helper API for Just Infinite Groups and Hereditarily Just Infinite Groups -/

section JustInfiniteAPI

variable {G : Type*} [Group G]

/-- In a just infinite group `G`, every nontrivial normal subgroup has finite index. -/
theorem IsJustInfinite.finiteIndex_of_normal_of_ne_bot [hG : IsJustInfinite G]
    {N : Subgroup G} (hN : N.Normal) (hN_ne : N ≠ ⊥) : N.FiniteIndex :=
  (hG.eq_bot_or_finiteIndex N).resolve_left hN_ne

/-- In a just infinite group `G`, the quotient by any nontrivial normal subgroup is finite. -/
theorem IsJustInfinite.finite_quotient_of_normal_of_ne_bot [IsJustInfinite G]
    {N : Subgroup G} (hN : N.Normal) (hN_ne : N ≠ ⊥) : Finite (G ⧸ N) :=
  @Subgroup.finite_quotient_of_finiteIndex G _ N
    (IsJustInfinite.finiteIndex_of_normal_of_ne_bot hN hN_ne)

/-- In a just infinite group `G`, every nontrivial normal subgroup is itself infinite. -/
theorem IsJustInfinite.infinite_of_normal_of_ne_bot [IsJustInfinite G]
    {N : Subgroup G} (hN : N.Normal) (hN_ne : N ≠ ⊥) : Infinite N := by
  have hfi : N.FiniteIndex := IsJustInfinite.finiteIndex_of_normal_of_ne_bot hN hN_ne
  rw [← not_finite_iff_infinite]
  intro hN_fin
  have hG_fin : Finite G := N.finite_iff_finite_and_finiteIndex.mpr ⟨hN_fin, hfi⟩
  exact not_finite G

/-- `G` is just infinite if and only if `G` is infinite and every nontrivial normal subgroup of
`G` has finite index. -/
theorem isJustInfinite_iff_finiteIndex :
    IsJustInfinite G ↔ Infinite G ∧ ∀ (N : Subgroup G), N.Normal → N ≠ ⊥ → N.FiniteIndex := by
  rw [isJustInfinite_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun N _ ↦ ?_
  exact or_iff_not_imp_left

/-- `G` is just infinite if and only if `G` is infinite and every nontrivial normal subgroup of
`G` has finite quotient. -/
theorem isJustInfinite_iff_finite_quotient :
    IsJustInfinite G ↔ Infinite G ∧ ∀ (N : Subgroup G), N.Normal → N ≠ ⊥ → Finite (G ⧸ N) := by
  rw [isJustInfinite_iff_finiteIndex]
  refine and_congr_right fun _ ↦ forall₂_congr fun N _ ↦ imp_congr_right fun _ ↦ ?_
  exact Subgroup.finiteIndex_iff_finite_quotient

/-- A just infinite group has no nontrivial finite normal subgroup. -/
theorem IsJustInfinite.eq_bot_of_normal_of_finite [IsJustInfinite G]
    {N : Subgroup G} (hN : N.Normal) (hN_fin : Finite N) : N = ⊥ := by
  by_contra hne
  have hinf : Infinite N := IsJustInfinite.infinite_of_normal_of_ne_bot hN hne
  exact not_finite N

/-- In a just infinite group, any normal subgroup with infinite quotient is trivial. -/
theorem IsJustInfinite.eq_bot_of_normal_of_infinite_quotient [IsJustInfinite G]
    {N : Subgroup G} (hN : N.Normal) (hQ_inf : Infinite (G ⧸ N)) : N = ⊥ := by
  by_contra hne
  have hQ_fin : Finite (G ⧸ N) := IsJustInfinite.finite_quotient_of_normal_of_ne_bot hN hne
  exact not_finite (G ⧸ N)

/-- `Group.IsJustInfinite` transfers forward along a group isomorphism. -/
theorem IsJustInfinite.of_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    (hG : IsJustInfinite G) : IsJustInfinite H :=
  (e.isJustInfinite_iff).mp hG

end JustInfiniteAPI

end Group

namespace IsSimpleGroup

open _root_.Group

/-- Every infinite simple group is just infinite. -/
theorem isJustInfinite {G : Type*} [Group G] [IsSimpleGroup G] [Infinite G] :
    IsJustInfinite G :=
  ⟨inferInstance, fun N hN ↦
    hN.eq_bot_or_eq_top.imp id fun (htop : N = ⊤) ↦
      htop ▸ (inferInstance : (⊤ : Subgroup G).FiniteIndex)⟩

/-- Every infinite simple group is not residually finite. -/
theorem not_residuallyFinite {G : Type*} [Group G] [IsSimpleGroup G]
    [Infinite G] : ¬ ResiduallyFinite G := by
  rw [residuallyFinite_iff_forall_finiteIndex]
  intro h
  obtain ⟨x, hx1⟩ : ∃ x : G, x ≠ 1 := exists_ne 1
  apply hx1
  refine h x fun K hK ↦ ?_
  rcases ‹IsSimpleGroup G›.eq_bot_or_eq_top_of_normal K.normalCore with hbot | htop
  · exfalso
    have hbot_fi : (⊥ : Subgroup G).FiniteIndex := hbot ▸ inferInstance
    have : Finite G := Subgroup.finiteIndex_bot_iff.mp hbot_fi
    exact not_finite G
  · exact K.normalCore_le (htop ▸ Subgroup.mem_top x)

end IsSimpleGroup

namespace Group

open _root_.Group

/-- A group `G` is **hereditarily just infinite** if it is just infinite, residually finite, and
every finite-index subgroup of `G` is also just infinite. -/
class IsHereditarilyJustInfinite (G : Type*) [Group G] : Prop extends IsJustInfinite G where
  /-- A hereditarily just infinite group is residually finite. -/
  residuallyFinite : ResiduallyFinite G
  /-- Every finite-index subgroup of `G` is just infinite. -/
  isJustInfinite_of_finiteIndex : ∀ (H : Subgroup G), H.FiniteIndex → IsJustInfinite H

attribute [scoped instance] IsHereditarilyJustInfinite.residuallyFinite

section HereditarilyJustInfinite

variable {G : Type*} [Group G]

/-- Propositional equality unfolding `PaperLib.Group.IsHereditarilyJustInfinite`. -/
theorem isHereditarilyJustInfinite_def :
    IsHereditarilyJustInfinite G =
      (ResiduallyFinite G ∧ ∀ (H : Subgroup G), H.FiniteIndex → IsJustInfinite H) :=
  propext
    ⟨fun h ↦ ⟨h.residuallyFinite, h.isJustInfinite_of_finiteIndex⟩,
      fun ⟨hRF, hFI⟩ ↦
        let hTop : IsJustInfinite (⊤ : Subgroup G) := hFI ⊤ inferInstance
        { toIsJustInfinite := IsJustInfinite.of_mulEquiv Subgroup.topEquiv hTop
          residuallyFinite := hRF
          isJustInfinite_of_finiteIndex := hFI }⟩

/-- `G` is hereditarily just infinite if and only if `G` is residually finite and every
finite-index subgroup of `G` is just infinite. -/
@[grind =]
theorem isHereditarilyJustInfinite_iff :
    IsHereditarilyJustInfinite G ↔
      ResiduallyFinite G ∧ ∀ (H : Subgroup G), H.FiniteIndex → IsJustInfinite H :=
  ⟨fun h ↦ ⟨h.residuallyFinite, h.isJustInfinite_of_finiteIndex⟩,
    fun ⟨hRF, hFI⟩ ↦
      let hTop : IsJustInfinite (⊤ : Subgroup G) := hFI ⊤ inferInstance
      { toIsJustInfinite := IsJustInfinite.of_mulEquiv Subgroup.topEquiv hTop
        residuallyFinite := hRF
        isJustInfinite_of_finiteIndex := hFI }⟩

/-- `PaperLib.Group.IsHereditarilyJustInfinite` transfers forward along a group isomorphism. -/
theorem IsHereditarilyJustInfinite.of_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    (hG : IsHereditarilyJustInfinite G) : IsHereditarilyJustInfinite H := by
  have hRF_H : ResiduallyFinite H := by
    have _ : ResiduallyFinite G := hG.residuallyFinite
    rw [residuallyFinite_iff_forall_finiteIndex]
    intro y hy
    apply e.symm.injective
    rw [map_one]
    refine (residuallyFinite_iff_forall_finiteIndex.mp hG.residuallyFinite) (e.symm y)
      fun K _ ↦ ?_
    exact hy (K.comap (e.symm : H →* G))
  refine isHereditarilyJustInfinite_iff.mpr ⟨hRF_H, fun U hU_fin ↦ ?_⟩
  let V : Subgroup G := U.comap (e : G →* H)
  have hV_fin : V.FiniteIndex := inferInstance
  have hV_ji : IsJustInfinite V := hG.isJustInfinite_of_finiteIndex V hV_fin
  let eVU : V ≃* U :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨e g, hg⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨e.symm h, by simpa [V] using hh⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.symm_apply_apply g)
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (e.apply_symm_apply h)
      map_mul' := fun ⟨g₁, _⟩ ⟨g₂, _⟩ ↦ Subtype.ext (e.map_mul g₁ g₂) }
  exact IsJustInfinite.of_mulEquiv eVU hV_ji

end HereditarilyJustInfinite

end Group

namespace MulEquiv

open _root_.Group PaperLib.Group

/-- `PaperLib.Group.IsHereditarilyJustInfinite` is invariant under group isomorphism. -/
theorem isHereditarilyJustInfinite_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    IsHereditarilyJustInfinite G ↔ IsHereditarilyJustInfinite H :=
  ⟨IsHereditarilyJustInfinite.of_mulEquiv e, IsHereditarilyJustInfinite.of_mulEquiv e.symm⟩

end MulEquiv

namespace IsSimpleGroup

open _root_.Group PaperLib.Group

/-- Every infinite simple group is not hereditarily just infinite. -/
theorem not_isHereditarilyJustInfinite {G : Type*} [Group G] [IsSimpleGroup G]
    [Infinite G] : ¬ IsHereditarilyJustInfinite G := fun h ↦
  let _ : ResiduallyFinite G := h.residuallyFinite
  not_residuallyFinite ‹_›

end IsSimpleGroup

namespace Group

open _root_.Group

/-! ### 2. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma subgroup_multiplicative_int_eq_zpowers (H : Subgroup (Multiplicative ℤ)) :
    ∃ k : ℤ, H = Subgroup.zpowers (Multiplicative.ofAdd k) := by
  have hgen : Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨Multiplicative.toAdd x, ?_⟩
    apply Multiplicative.toAdd.injective
    simp
  obtain ⟨k, hk⟩ := Subgroup.exists_zpowers_eq_of_zpowers_eq_top hgen H
  refine ⟨k, ?_⟩
  rw [← hk]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

private lemma finiteIndex_zpowers_multiplicative_int {k : ℤ} (hk : k ≠ 0) :
    (Subgroup.zpowers (Multiplicative.ofAdd k)).FiniteIndex := by
  let m : ℕ := k.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hk
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  let φ : Multiplicative ℤ →* Multiplicative (ZMod m) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))
  have hker : φ.ker = Subgroup.zpowers (Multiplicative.ofAdd k) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
    change Multiplicative.ofAdd (((Multiplicative.toAdd x : ℤ) : ZMod m)) = 1 ↔
      ∃ z : ℤ, (Multiplicative.ofAdd k) ^ z = x
    rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hdvd
      obtain ⟨z, hz⟩ := Int.natAbs_dvd.mp hdvd
      refine ⟨z, Multiplicative.toAdd.injective ?_⟩
      simp [hz, mul_comm]
    · rintro ⟨z, rfl⟩
      have hdiv : (m : ℤ) ∣ z * k := dvd_mul_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl) z
      simpa [zsmul_eq_mul] using hdiv
  rw [← hker]
  exact Subgroup.finiteIndex_ker φ

/-- Positive witness: the infinite cyclic group `Multiplicative ℤ` is just infinite. -/
theorem isJustInfinite_multiplicative_int : IsJustInfinite (Multiplicative ℤ) := by
  refine ⟨inferInstance, fun N _ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := subgroup_multiplicative_int_eq_zpowers N
  by_cases hk0 : k = 0
  · refine Or.inl ?_
    rw [hk0, ofAdd_zero, Subgroup.zpowers_one_eq_bot]
  · exact Or.inr (finiteIndex_zpowers_multiplicative_int hk0)

private lemma residuallyFinite_multiplicative_int : ResiduallyFinite (Multiplicative ℤ) := by
  refine residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  let n : ℤ := Multiplicative.toAdd g
  have hn : n ≠ 0 := fun h ↦ hg (Multiplicative.toAdd.injective h)
  let M : ℕ := n.natAbs + 1
  have _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  refine ⟨Multiplicative (ZMod M), inferInstance, inferInstance,
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod M)), fun hcast ↦ ?_⟩
  have hcast0 : (n : ZMod M) = 0 := Multiplicative.ofAdd.injective hcast
  have hdvd : (M : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n M).mp hcast0
  have hle : M ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hdvd)
  omega

/-- Positive witness: the infinite cyclic group `Multiplicative ℤ` is hereditarily just
infinite. -/
theorem isHereditarilyJustInfinite_multiplicative_int :
    IsHereditarilyJustInfinite (Multiplicative ℤ) := by
  refine isHereditarilyJustInfinite_iff.mpr ⟨residuallyFinite_multiplicative_int, fun H hH ↦ ?_⟩
  obtain ⟨k, rfl⟩ := subgroup_multiplicative_int_eq_zpowers H
  have hk0 : k ≠ 0 := by
    intro hzero
    rw [hzero, ofAdd_zero, Subgroup.zpowers_one_eq_bot] at hH
    have _ : Finite (Multiplicative ℤ) := Subgroup.finiteIndex_bot_iff.mp hH
    exact not_finite (Multiplicative ℤ)
  let f : Multiplicative ℤ →* Subgroup.zpowers (Multiplicative.ofAdd k) :=
    { toFun := fun z ↦
        ⟨(Multiplicative.ofAdd k) ^ Multiplicative.toAdd z, Subgroup.zpow_mem_zpowers _ _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [zpow_add]) }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hval := congrArg (fun u : Subgroup.zpowers (Multiplicative.ofAdd k) ↦
          Multiplicative.toAdd (u : Multiplicative ℤ)) hab
      have hmul : Multiplicative.toAdd a * k = Multiplicative.toAdd b * k := by
        simpa [f, zsmul_eq_mul] using hval
      exact Multiplicative.toAdd.injective (mul_right_cancel₀ hk0 hmul)
    · obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ⟨Multiplicative.ofAdd z, Subtype.ext (by simp [f])⟩
  exact IsJustInfinite.of_mulEquiv (MulEquiv.ofBijective f hf_bij) isJustInfinite_multiplicative_int

private def dihedralCastHom (M : ℕ) : DihedralGroup 0 →* DihedralGroup M where
  toFun
    | .r i => .r (ZMod.castHom (dvd_zero M) (ZMod M) i)
    | .sr i => .sr (ZMod.castHom (dvd_zero M) (ZMod M) i)
  map_one' := by
    change DihedralGroup.r (ZMod.castHom (dvd_zero M) (ZMod M) 0) = DihedralGroup.r 0
    rw [map_zero]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;> simp [map_add, map_sub]

private lemma residuallyFinite_dihedralGroup_zero : ResiduallyFinite (DihedralGroup 0) := by
  refine residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  rcases g with i | i
  · let z : ℤ := ZMod.cast i
    have hz_cast : (z : ZMod 0) = i := ZMod.intCast_zmod_cast i
    have hz : z ≠ 0 := fun h0 ↦ hg (by
      rw [← hz_cast, h0]
      change DihedralGroup.r (0 : ZMod 0) = 1
      exact DihedralGroup.r_zero)
    let M : ℕ := z.natAbs + 1
    have _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
    refine ⟨DihedralGroup M, inferInstance, inferInstance, dihedralCastHom M, fun h1 ↦ ?_⟩
    have hcast : ZMod.castHom (dvd_zero M) (ZMod M) i = 0 :=
      DihedralGroup.r.inj h1
    have hcast' : (z : ZMod M) = 0 := by
      simpa [z, ZMod.castHom_apply] using hcast
    have hdvd : (M : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z M).mp hcast'
    have hle : M ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hdvd)
    omega
  · have _ : NeZero 2 := ⟨by decide⟩
    refine ⟨DihedralGroup 2, inferInstance, inferInstance, dihedralCastHom 2, fun h1 ↦ ?_⟩
    rw [DihedralGroup.one_def] at h1
    cases h1

/-- Positive witness: the infinite dihedral group `DihedralGroup 0` is hereditarily just
infinite (extending `DihedralGroup.instIsJustInfiniteZero`). -/
theorem isHereditarilyJustInfinite_dihedralGroup_zero :
    IsHereditarilyJustInfinite (DihedralGroup 0) := by
  refine isHereditarilyJustInfinite_iff.mpr ⟨residuallyFinite_dihedralGroup_zero, fun H hH ↦ ?_⟩
  let R₀ := TauCeti.dihedralRotations 0
  have hK_fi : (H ⊓ R₀).FiniteIndex := inferInstance
  obtain ⟨m, hm_pos, _, hm_mem⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hK_fi.index_ne_zero (DihedralGroup.r 1)
  have hm_H : DihedralGroup.r (m : ZMod 0) ∈ H := by
    have hm_r : (DihedralGroup.r (1 : ZMod 0)) ^ m = DihedralGroup.r (m : ZMod 0) := by
      simp [DihedralGroup.r_pow]
    exact hm_r ▸ (Subgroup.mem_inf.mp hm_mem).1
  let S : AddSubgroup ℤ :=
    { carrier := {z : ℤ | DihedralGroup.r (Int.castRingHom (ZMod 0) z) ∈ H}
      zero_mem' := by simp [DihedralGroup.r_zero]
      add_mem' := fun {a b} ha hb ↦ by
        change DihedralGroup.r (Int.castRingHom (ZMod 0) (a + b)) ∈ H
        rw [map_add, ← DihedralGroup.r_mul_r]
        exact H.mul_mem ha hb
      neg_mem' := fun {a} ha ↦ by
        change DihedralGroup.r (Int.castRingHom (ZMod 0) (-a)) ∈ H
        rw [map_neg, ← DihedralGroup.inv_r]
        exact H.inv_mem ha }
  obtain ⟨k, hk⟩ := subgroup_multiplicative_int_eq_zpowers S.toSubgroup
  let d : ℤ := k
  have hm_S : (m : ℤ) ∈ S := by
    change DihedralGroup.r (Int.castRingHom (ZMod 0) m) ∈ H
    simpa using hm_H
  have hd0 : d ≠ 0 := by
    intro hd_zero
    have hm_zpow : Multiplicative.ofAdd (m : ℤ) ∈
        Subgroup.zpowers (Multiplicative.ofAdd d) := hk ▸ hm_S
    rw [hd_zero, ofAdd_zero, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hm_zpow
    have hm0 : (m : ℤ) = 0 := Multiplicative.ofAdd.injective hm_zpow
    omega
  let d₀ : ZMod 0 := Int.castRingHom (ZMod 0) d
  have hd_S : d ∈ S := by
    change Multiplicative.ofAdd d ∈ S.toSubgroup
    rw [hk]
    exact Subgroup.mem_zpowers (Multiplicative.ofAdd d)
  have hd_H : DihedralGroup.r d₀ ∈ H := hd_S
  let c : H := ⟨DihedralGroup.r d₀, hd_H⟩
  have hc_pow : ∀ z : ℤ, (c ^ z).1 = DihedralGroup.r (Int.castRingHom (ZMod 0) (z * d)) :=
    fun z ↦ by
      change (DihedralGroup.r d₀) ^ z = DihedralGroup.r (Int.castRingHom (ZMod 0) (z * d))
      rw [DihedralGroup.r_zpow, map_mul, mul_comm]
      rfl
  have hc_order : orderOf c = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n hn hcn
    have hval : (c ^ (n : ℤ)).1 = (1 : DihedralGroup 0) := by
      rw [zpow_natCast, hcn, OneMemClass.coe_one]
    rw [hc_pow (n : ℤ), DihedralGroup.one_def, DihedralGroup.r.injEq] at hval
    have hzero : ((n : ℤ) * d) = 0 := by
      apply Int.cast_injective (α := ZMod 0)
      simpa using hval
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hd0) hzero
  have hrot_gen : ∀ (i : ZMod 0) (hi : DihedralGroup.r i ∈ H),
      ∃ z : ℤ, c ^ z = ⟨DihedralGroup.r i, hi⟩ := fun i hi ↦ by
    have hi_S : Multiplicative.ofAdd (ZMod.cast i) ∈ S.toSubgroup := by
      change DihedralGroup.r (Int.castRingHom (ZMod 0) (ZMod.cast i)) ∈ H
      have hcast : Int.castRingHom (ZMod 0) (ZMod.cast i) = i := ZMod.intCast_zmod_cast i
      rwa [hcast]
    rw [hk, Subgroup.mem_zpowers_iff] at hi_S
    obtain ⟨z, hz⟩ := hi_S
    have hmul : z * d = ZMod.cast i := by
      have hz' := congrArg Multiplicative.toAdd hz
      simpa [zsmul_eq_mul] using hz'
    refine ⟨z, Subtype.ext ?_⟩
    rw [hc_pow, hmul]
    exact congrArg DihedralGroup.r (ZMod.intCast_zmod_cast i)
  by_cases hrefl : ∃ a : ZMod 0, DihedralGroup.sr a ∈ H
  · obtain ⟨a, ha⟩ := hrefl
    let s : H := ⟨DihedralGroup.sr a, ha⟩
    let t : H := s * c
    have hs_sq : s * s = 1 := Subtype.ext (DihedralGroup.sr_mul_self a)
    have ht_val : t.1 = DihedralGroup.sr (a + d₀) := by
      change DihedralGroup.sr a * DihedralGroup.r d₀ = DihedralGroup.sr (a + d₀)
      rw [DihedralGroup.sr_mul_r]
    have ht_sq : t * t = 1 :=
      Subtype.ext (by change t.1 * t.1 = 1; rw [ht_val, DihedralGroup.sr_mul_self])
    have hs1 : s ≠ 1 := fun h ↦ TauCeti.dihedralSr_ne_one a (congrArg Subtype.val h)
    have ht1 : t ≠ 1 := fun h ↦
      TauCeti.dihedralSr_ne_one (a + d₀) (ht_val ▸ congrArg Subtype.val h)
    have hst : s * t = c := by
      calc
        s * t = (s * s) * c := (mul_assoc s s c).symm
        _ = c := by rw [hs_sq, one_mul]
    have hst_ord : orderOf (s * t) = 0 := hst ▸ hc_order
    have hgen : Subgroup.closure ({s, t} : Set H) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hs_mem : s ∈ Subgroup.closure ({s, t} : Set H) := Subgroup.subset_closure (by simp)
      have hc_mem : c ∈ Subgroup.closure ({s, t} : Set H) := by
        rw [← hst]
        exact Subgroup.mul_mem _ hs_mem (Subgroup.subset_closure (by simp))
      rcases hx_eq : x.1 with i | j
      · have hr_mem : DihedralGroup.r i ∈ H := hx_eq ▸ x.2
        obtain ⟨z, hz⟩ := hrot_gen i hr_mem
        have hx_c : x = c ^ z := (hz.trans (Subtype.ext hx_eq.symm)).symm
        rw [hx_c]
        exact Subgroup.zpow_mem _ hc_mem z
      · have hsx_mem : (s * x).1 = DihedralGroup.r (j - a) := by
          change DihedralGroup.sr a * x.1 = DihedralGroup.r (j - a)
          rw [hx_eq, DihedralGroup.sr_mul_sr]
        have hr_mem : DihedralGroup.r (j - a) ∈ H := hsx_mem ▸ (H.mul_mem ha x.2)
        obtain ⟨z, hz⟩ := hrot_gen (j - a) hr_mem
        have hsx_c : s * x = c ^ z := (hz.trans (Subtype.ext hsx_mem.symm)).symm
        have hx_sc : x = s * c ^ z := by
          calc
            x = (s * s) * x := by rw [hs_sq, one_mul]
            _ = s * (s * x) := mul_assoc s s x
            _ = s * c ^ z := by rw [hsx_c]
        rw [hx_sc]
        exact Subgroup.mul_mem _ hs_mem (Subgroup.zpow_mem _ hc_mem z)
    let e : DihedralGroup 0 ≃* H :=
      TauCeti.dihedralGroupMulEquiv hs_sq ht_sq hs1 ht1 hst_ord hgen
    exact IsJustInfinite.of_mulEquiv e DihedralGroup.instIsJustInfiniteZero
  · push Not at hrefl
    let f : Multiplicative ℤ →* H :=
      { toFun := fun z ↦ c ^ (Multiplicative.toAdd z)
        map_one' := by simp
        map_mul' := fun x y ↦ by simp [zpow_add] }
    have hf_bij : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
      · have hpow : c ^ (Multiplicative.toAdd x - Multiplicative.toAdd y) = 1 := by
          rw [zpow_sub]
          change c ^ Multiplicative.toAdd x = c ^ Multiplicative.toAdd y at hxy
          rw [hxy, mul_inv_cancel]
        have hval := congrArg Subtype.val hpow
        rw [hc_pow, OneMemClass.coe_one, DihedralGroup.one_def, DihedralGroup.r.injEq] at hval
        have hzero : (Multiplicative.toAdd x - Multiplicative.toAdd y) * d = 0 :=
          Int.cast_injective (α := ZMod 0) (by simpa using hval)
        have hsub : Multiplicative.toAdd x = Multiplicative.toAdd y :=
          sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hd0)
        exact Multiplicative.toAdd.injective hsub
      · rcases hx_eq : x.1 with i | j
        · have hr_mem : DihedralGroup.r i ∈ H := hx_eq ▸ x.2
          obtain ⟨z, hz⟩ := hrot_gen i hr_mem
          exact ⟨Multiplicative.ofAdd z, hz.trans (Subtype.ext hx_eq.symm)⟩
        · exact (hrefl j (hx_eq ▸ x.2)).elim
    exact IsJustInfinite.of_mulEquiv (MulEquiv.ofBijective f hf_bij)
      isJustInfinite_multiplicative_int

/-- Negative witness: no finite group is just infinite. -/
theorem not_isJustInfinite_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ IsJustInfinite G := fun hG ↦
  let _ : Infinite G := hG.infinite
  not_finite G

/-- Negative witness: the free abelian group `Fin 2 → Multiplicative ℤ` of rank `2` is not just
infinite. -/
theorem not_isJustInfinite_fin_two_multiplicative_int :
    ¬ IsJustInfinite (Fin 2 → Multiplicative ℤ) := by
  intro hji
  let φ : (Fin 2 → Multiplicative ℤ) →* Multiplicative ℤ :=
    Pi.evalMonoidHom (fun _ : Fin 2 ↦ Multiplicative ℤ) 0
  let N : Subgroup (Fin 2 → Multiplicative ℤ) := φ.ker
  have hsurj : Function.Surjective φ := fun z ↦
    ⟨fun i ↦ if i = 0 then z else 1, by simp [φ]⟩
  have hQ_inf : Infinite ((Fin 2 → Multiplicative ℤ) ⧸ N) :=
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).symm.toEquiv.infinite_iff.mp
      inferInstance
  have hbot : N = ⊥ :=
    @IsJustInfinite.eq_bot_of_normal_of_infinite_quotient _ _ hji _ φ.normal_ker hQ_inf
  let f₀ : Fin 2 → Multiplicative ℤ := fun i ↦ if i = 0 then 1 else Multiplicative.ofAdd (1 : ℤ)
  have hf₀_mem : f₀ ∈ N := by
    change φ f₀ = 1
    simp [φ, f₀]
  rw [hbot, Subgroup.mem_bot] at hf₀_mem
  have h1 := congrFun hf₀_mem 1
  simp only [f₀, Fin.one_eq_zero_iff, Pi.one_apply] at h1
  exact (by decide : (1 : ℤ) ≠ 0) (Multiplicative.ofAdd.injective h1)

/-- The $90^\circ$ rotation automorphism `(x, y) ↦ (-y, x)` of `Multiplicative (Fin 2 → ℤ)`. -/
@[expose]
def z2Rot4Step : MulAut (Multiplicative (Fin 2 → ℤ)) where
  toFun v := Multiplicative.ofAdd fun i ↦
    if i = 0 then -(Multiplicative.toAdd v 1) else Multiplicative.toAdd v 0
  invFun v := Multiplicative.ofAdd fun i ↦
    if i = 0 then Multiplicative.toAdd v 1 else -(Multiplicative.toAdd v 0)
  left_inv v := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp
  right_inv v := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp [add_comm]

/-- Definitional unfolding of `PaperLib.Group.z2Rot4Step`. -/
theorem z2Rot4Step_def (v : Multiplicative (Fin 2 → ℤ)) :
    z2Rot4Step v = Multiplicative.ofAdd fun i ↦
      if i = 0 then -(Multiplicative.toAdd v 1) else Multiplicative.toAdd v 0 :=
  rfl

/-- Coordinate evaluation of `PaperLib.Group.z2Rot4Step`. -/
@[simp, grind =]
theorem z2Rot4Step_apply (v : Multiplicative (Fin 2 → ℤ)) (i : Fin 2) :
    Multiplicative.toAdd (z2Rot4Step v) i =
      if i = 0 then -(Multiplicative.toAdd v 1) else Multiplicative.toAdd v 0 :=
  rfl

private lemma z2Rot4Step_pow_four : z2Rot4Step ^ 4 = 1 := by
  ext v i
  change Multiplicative.toAdd ((z2Rot4Step * z2Rot4Step * z2Rot4Step * z2Rot4Step) v) i =
    Multiplicative.toAdd v i
  fin_cases i <;> simp [MulAut.mul_apply]

/-- The $90^\circ$ rotation action of `Multiplicative (ZMod 4)` on
`Multiplicative (Fin 2 → ℤ)`, sending the generator `ofAdd 1` to `(x, y) ↦ (-y, x)`. -/
@[expose]
def z2Rot4Aut : Multiplicative (ZMod 4) →* MulAut (Multiplicative (Fin 2 → ℤ)) where
  toFun k := z2Rot4Step ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    have hmod :
        (Multiplicative.toAdd (a * b)).val =
          ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % 4 := by
      simp [toAdd_mul, ZMod.val_add]
    rw [hmod]
    have hdiv :
        ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) =
          4 * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) / 4) +
            ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % 4 :=
      (Nat.div_add_mod _ 4).symm
    have hpow :
        z2Rot4Step ^ ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) =
          z2Rot4Step ^
            (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % 4) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, z2Rot4Step_pow_four, one_pow, one_mul]
    rw [← hpow, pow_add]

/-- Definitional unfolding of `PaperLib.Group.z2Rot4Aut`. -/
theorem z2Rot4Aut_def (k : Multiplicative (ZMod 4)) :
    z2Rot4Aut k = z2Rot4Step ^ (Multiplicative.toAdd k).val :=
  rfl

/-- Evaluating `PaperLib.Group.z2Rot4Aut` at the generator `Multiplicative.ofAdd 1` returns
`PaperLib.Group.z2Rot4Step`. -/
@[simp, grind =]
theorem z2Rot4Aut_ofAdd_one :
    z2Rot4Aut (Multiplicative.ofAdd (1 : ZMod 4)) = z2Rot4Step := by
  rw [z2Rot4Aut_def]
  have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4))).val = 1 := by decide
  rw [h1, pow_one]

/-- The crystallographic semidirect product `ℤ² ⋊ (ℤ/4ℤ)` with $90^\circ$ rotation action
`PaperLib.Group.z2Rot4Aut`. It is finitely generated, residually finite, and just infinite, yet not
hereditarily just infinite. -/
abbrev z2Rot4Group : Type :=
  Multiplicative (Fin 2 → ℤ) ⋊[z2Rot4Aut] Multiplicative (ZMod 4)

/-- `PaperLib.Group.z2Rot4Group` is finitely generated. -/
theorem fg_z2Rot4Group : _root_.Group.FG z2Rot4Group := by
  let v₁ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let v₂ : Fin 2 → ℤ := fun i ↦ if i = 1 then 1 else 0
  let e₁ : z2Rot4Group := SemidirectProduct.inl (Multiplicative.ofAdd v₁)
  let e₂ : z2Rot4Group := SemidirectProduct.inl (Multiplicative.ofAdd v₂)
  let r : z2Rot4Group := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))
  let S : Finset z2Rot4Group := {e₁, e₂, r}
  refine _root_.Group.isMulFG_iff.mpr ⟨S, ?_⟩
  rw [eq_top_iff]
  intro x _
  have he₁ : e₁ ∈ Subgroup.closure (S : Set z2Rot4Group) :=
    Subgroup.subset_closure (by simp [S])
  have he₂ : e₂ ∈ Subgroup.closure (S : Set z2Rot4Group) :=
    Subgroup.subset_closure (by simp [S])
  have hr : r ∈ Subgroup.closure (S : Set z2Rot4Group) :=
    Subgroup.subset_closure (by simp [S])
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  refine Subgroup.mul_mem _ ?_ ?_
  · let w : Fin 2 → ℤ := Multiplicative.toAdd x.left
    have hleft :
        SemidirectProduct.inl (φ := z2Rot4Aut) x.left = e₁ ^ w 0 * e₂ ^ w 1 := by
      have hw : x.left =
          (Multiplicative.ofAdd v₁) ^ w 0 * (Multiplicative.ofAdd v₂) ^ w 1 := by
        apply Multiplicative.toAdd.injective
        ext i
        fin_cases i <;> simp [w, v₁, v₂]
      rw [hw, map_mul, map_zpow, map_zpow]
    rw [hleft]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ he₁ (w 0)) (Subgroup.zpow_mem _ he₂ (w 1))
  · have hright :
        SemidirectProduct.inr (φ := z2Rot4Aut) x.right =
          r ^ (Multiplicative.toAdd x.right).val := by
      rw [← map_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd x.right = (Multiplicative.toAdd x.right).val • (1 : ZMod 4)
      simp [nsmul_eq_mul]
    rw [hright]
    exact Subgroup.pow_mem _ hr (Multiplicative.toAdd x.right).val

private def z2ModRot4Step (M : ℕ) : MulAut (Multiplicative (Fin 2 → ZMod M)) where
  toFun v := Multiplicative.ofAdd fun i ↦
    if i = 0 then -(Multiplicative.toAdd v 1) else Multiplicative.toAdd v 0
  invFun v := Multiplicative.ofAdd fun i ↦
    if i = 0 then Multiplicative.toAdd v 1 else -(Multiplicative.toAdd v 0)
  left_inv v := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp
  right_inv v := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp [add_comm]

private lemma z2ModRot4Step_pow_four (M : ℕ) : z2ModRot4Step M ^ 4 = 1 := by
  ext v i
  change Multiplicative.toAdd
      ((z2ModRot4Step M * z2ModRot4Step M * z2ModRot4Step M * z2ModRot4Step M) v) i =
    Multiplicative.toAdd v i
  fin_cases i <;> simp [MulAut.mul_apply, z2ModRot4Step]

private def z2ModRot4Aut (M : ℕ) :
    Multiplicative (ZMod 4) →* MulAut (Multiplicative (Fin 2 → ZMod M)) where
  toFun k := z2ModRot4Step M ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    have hmod :
        (Multiplicative.toAdd (a * b)).val =
          ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % 4 := by
      simp [toAdd_mul, ZMod.val_add]
    rw [hmod]
    have hdiv :
        ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) =
          4 * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) / 4) +
            ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % 4 :=
      (Nat.div_add_mod _ 4).symm
    have hpow :
        z2ModRot4Step M ^ ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) =
          z2ModRot4Step M ^
            (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % 4) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, z2ModRot4Step_pow_four M, one_pow, one_mul]
    rw [← hpow, pow_add]

private def z2Rot4ModHom (M : ℕ) :
    z2Rot4Group →*
      (Multiplicative (Fin 2 → ZMod M) ⋊[z2ModRot4Aut M] Multiplicative (ZMod 4)) :=
  let fN : Multiplicative (Fin 2 → ℤ) →* Multiplicative (Fin 2 → ZMod M) :=
    { toFun := fun v ↦ Multiplicative.ofAdd fun i ↦ ((Multiplicative.toAdd v i : ℤ) : ZMod M)
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext i
        simp
      map_mul' := fun u v ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        simp }
  SemidirectProduct.map fN (MonoidHom.id (Multiplicative (ZMod 4))) fun g ↦ by
    refine MonoidHom.ext fun v ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.id_apply]
    have hstep : ∀ (w : Multiplicative (Fin 2 → ℤ)),
        fN (z2Rot4Step w) = z2ModRot4Step M (fN w) := fun w ↦ by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i <;> simp [fN, z2ModRot4Step]
    have hpow : ∀ (n : ℕ) (w : Multiplicative (Fin 2 → ℤ)),
        fN ((z2Rot4Step ^ n) w) = (z2ModRot4Step M ^ n) (fN w) := by
      intro n
      induction n with
      | zero => intro w; simp
      | succ n ih =>
        intro w
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hstep, ih]
    exact hpow (Multiplicative.toAdd g).val v

/-- `PaperLib.Group.z2Rot4Group` is residually finite. -/
theorem residuallyFinite_z2Rot4Group : ResiduallyFinite z2Rot4Group := by
  refine residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun x hx ↦ ?_
  by_cases hright : x.right = 1
  · let v : Fin 2 → ℤ := Multiplicative.toAdd x.left
    have hv : v ≠ 0 :=
      fun hv0 ↦ hx (SemidirectProduct.ext (Multiplicative.toAdd.injective hv0) hright)
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, v i ≠ 0 := Function.ne_iff.mp hv
    let M : ℕ := (v i).natAbs + 1
    have _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
    have _ : Finite (Multiplicative (Fin 2 → ZMod M) ⋊[z2ModRot4Aut M]
        Multiplicative (ZMod 4)) :=
      Finite.of_equiv _ SemidirectProduct.equivProd.symm
    refine ⟨_, inferInstance, inferInstance, z2Rot4ModHom M, fun h1 ↦ ?_⟩
    have hleft1 := congrArg SemidirectProduct.left h1
    have hcoord := congrFun (congrArg (Multiplicative.toAdd (α := Fin 2 → ZMod M)) hleft1) i
    change ((v i : ℤ) : ZMod M) = 0 at hcoord
    have hdvd : (M : ℤ) ∣ v i := (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) M).mp hcoord
    have hle : M ≤ (v i).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp hdvd)
    omega
  · have _ : NeZero 1 := ⟨by decide⟩
    have _ : Finite (Multiplicative (Fin 2 → ZMod 1) ⋊[z2ModRot4Aut 1]
        Multiplicative (ZMod 4)) :=
      Finite.of_equiv _ SemidirectProduct.equivProd.symm
    refine ⟨_, inferInstance, inferInstance, z2Rot4ModHom 1, fun h1 ↦ hright ?_⟩
    exact congrArg SemidirectProduct.right h1

/-- `PaperLib.Group.z2Rot4Group` is just infinite. -/
theorem isJustInfinite_z2Rot4Group : IsJustInfinite z2Rot4Group := by
  have hinf : Infinite z2Rot4Group :=
    Infinite.of_injective (SemidirectProduct.inl (φ := z2Rot4Aut))
      SemidirectProduct.inl_injective
  refine ⟨hinf, fun N hN ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_⟩
  let L : Subgroup z2Rot4Group := (SemidirectProduct.inl (φ := z2Rot4Aut)).range
  have hL_norm : L.Normal := by
    dsimp only [L]
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact MonoidHom.normal_ker _
  have hNL_ne : N ⊓ L ≠ ⊥ := by
    intro hNL_bot
    obtain ⟨g, hgN, hg1⟩ : ∃ g ∈ N, g ≠ 1 := by
      by_contra! hall
      exact hne ((Subgroup.eq_bot_iff_forall N).mpr hall)
    have hg_right : g.right ≠ 1 := by
      intro hr1
      have hgL : g ∈ L := by
        dsimp only [L]
        rw [SemidirectProduct.range_inl_eq_ker_rightHom]
        exact hr1
      exact hg1 (Subgroup.mem_bot.mp (hNL_bot ▸ Subgroup.mem_inf.mpr ⟨hgN, hgL⟩))
    let w : Multiplicative (Fin 2 → ℤ) :=
      Multiplicative.ofAdd fun i : Fin 2 ↦ if i = 0 then 1 else 0
    have hcomm : g * SemidirectProduct.inl w * g⁻¹ * (SemidirectProduct.inl w)⁻¹ ∈ N ⊓ L := by
      refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
      · have h1' : g * (SemidirectProduct.inl w) * g⁻¹ * (SemidirectProduct.inl w)⁻¹ =
            g * (SemidirectProduct.inl w * g⁻¹ * (SemidirectProduct.inl w)⁻¹) := by group
        have h3 : SemidirectProduct.inl w * g⁻¹ * (SemidirectProduct.inl w)⁻¹ ∈ N :=
          hN.conj_mem g⁻¹ (N.inv_mem hgN) (SemidirectProduct.inl w)
        exact h1' ▸ N.mul_mem hgN h3
      · exact L.mul_mem (hL_norm.conj_mem _ ⟨w, rfl⟩ g) (L.inv_mem ⟨w, rfl⟩)
    rw [hNL_bot, Subgroup.mem_bot, mul_inv_eq_one] at hcomm
    have hconj : g * SemidirectProduct.inl w * g⁻¹ =
        SemidirectProduct.inl (z2Rot4Aut g.right w) := by
      have hcomm_left :
          SemidirectProduct.inl (φ := z2Rot4Aut) g.left *
            SemidirectProduct.inl (z2Rot4Aut g.right w) =
          SemidirectProduct.inl (z2Rot4Aut g.right w) *
            SemidirectProduct.inl g.left := by
        rw [← map_mul, ← map_mul, mul_comm]
      have hg_fac : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
        (SemidirectProduct.inl_left_mul_inr_right g).symm
      calc
        g * SemidirectProduct.inl w * g⁻¹
          = (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) *
              SemidirectProduct.inl w *
              (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right)⁻¹ := by
              rw [← hg_fac]
        _ = SemidirectProduct.inl g.left *
              (SemidirectProduct.inr g.right * SemidirectProduct.inl w *
                SemidirectProduct.inr g.right⁻¹) * (SemidirectProduct.inl g.left)⁻¹ := by
              rw [map_inv]; group
        _ = SemidirectProduct.inl g.left * SemidirectProduct.inl (z2Rot4Aut g.right w) *
              (SemidirectProduct.inl g.left)⁻¹ := by
              rw [← SemidirectProduct.inl_aut]
        _ = SemidirectProduct.inl (z2Rot4Aut g.right w) := by
              rw [hcomm_left, mul_inv_cancel_right]
    have hfix : z2Rot4Aut g.right w = w :=
      SemidirectProduct.inl_injective (hconj.symm.trans hcomm)
    have hfix0 := congrFun (congrArg (Multiplicative.toAdd (α := Fin 2 → ℤ)) hfix) 0
    have hfix1 := congrFun (congrArg (Multiplicative.toAdd (α := Fin 2 → ℤ)) hfix) 1
    let k : ZMod 4 := Multiplicative.toAdd g.right
    have hk0 : k ≠ 0 := fun h ↦ hg_right (Multiplicative.toAdd.injective h)
    rcases (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) k with
      hk | hk | hk | hk
    · exact hk0 hk
    · have hk' : g.right = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hk
      rw [hk', z2Rot4Aut_ofAdd_one] at hfix0
      simp only [w, z2Rot4Step_apply] at hfix0
      revert hfix0; decide
    · have h2 : (Multiplicative.toAdd g.right).val = 2 := by
        change k.val = 2; rw [hk]; decide
      rw [z2Rot4Aut_def, h2] at hfix0
      change Multiplicative.toAdd ((z2Rot4Step * z2Rot4Step) w) 0 =
          Multiplicative.toAdd w 0 at hfix0
      simp only [MulAut.mul_apply, z2Rot4Step_apply, w] at hfix0
      revert hfix0; decide
    · have h3 : (Multiplicative.toAdd g.right).val = 3 := by
        change k.val = 3; rw [hk]; decide
      rw [z2Rot4Aut_def, h3] at hfix1
      change Multiplicative.toAdd ((z2Rot4Step * z2Rot4Step * z2Rot4Step) w) 1 =
          Multiplicative.toAdd w 1 at hfix1
      simp only [MulAut.mul_apply, z2Rot4Step_apply, w] at hfix1
      revert hfix1; decide
  obtain ⟨x, hx_NL, hx1⟩ : ∃ x ∈ N ⊓ L, x ≠ 1 := by
    by_contra! hall
    exact hNL_ne ((Subgroup.eq_bot_iff_forall (N ⊓ L)).mpr hall)
  have hxN : x ∈ N := (Subgroup.mem_inf.mp hx_NL).1
  have hxL : x ∈ L := (Subgroup.mem_inf.mp hx_NL).2
  obtain ⟨u, rfl⟩ := hxL
  let v : Fin 2 → ℤ := Multiplicative.toAdd u
  let a : ℤ := v 0
  let b : ℤ := v 1
  have hv0 : v ≠ 0 := fun h ↦ hx1 (by
    have hu1 : u = 1 := Multiplicative.toAdd.injective h
    rw [hu1, map_one])
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hzero
    exact hv0 (funext fun i ↦ by fin_cases i <;> [exact hzero.1; exact hzero.2])
  let d : ℤ := a ^ 2 + b ^ 2
  have hd_pos : 0 < d := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  let r : z2Rot4Group := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))
  let y : z2Rot4Group := r * SemidirectProduct.inl u * r⁻¹
  have hyN : y ∈ N := hN.conj_mem _ hxN r
  have hy_eq : y = SemidirectProduct.inl (z2Rot4Aut (Multiplicative.ofAdd 1) u) := by
    dsimp only [y, r]
    rw [← map_inv, ← SemidirectProduct.inl_aut]
  let w : Fin 2 → ℤ := Multiplicative.toAdd (z2Rot4Aut (Multiplicative.ofAdd 1) u)
  have hw0 : w 0 = -b := by simp [w, b, v]
  have hw1 : w 1 = a := by simp [w, a, v]
  let e1 : z2Rot4Group :=
    SemidirectProduct.inl (Multiplicative.ofAdd fun i : Fin 2 ↦ if i = 0 then d else 0)
  let e2 : z2Rot4Group :=
    SemidirectProduct.inl (Multiplicative.ofAdd fun i : Fin 2 ↦ if i = 1 then d else 0)
  have he1_eq : (SemidirectProduct.inl u) ^ a * (y ^ b)⁻¹ = e1 := by
    rw [hy_eq, ← map_zpow, ← map_zpow, ← map_inv, ← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i
    · simp only [toAdd_mul, toAdd_inv, toAdd_zpow, zsmul_eq_mul, Pi.add_apply, Pi.neg_apply,
        toAdd_ofAdd]
      change a * a + -(b * w 0) = d
      rw [hw0]; ring
    · simp only [toAdd_mul, toAdd_inv, toAdd_zpow, zsmul_eq_mul, Pi.add_apply, Pi.neg_apply,
        toAdd_ofAdd]
      change a * b + -(b * w 1) = 0
      rw [hw1]; ring
  have he2_eq : (SemidirectProduct.inl u) ^ b * y ^ a = e2 := by
    rw [hy_eq, ← map_zpow, ← map_zpow, ← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i
    · simp only [toAdd_mul, toAdd_zpow, zsmul_eq_mul, Pi.add_apply, toAdd_ofAdd]
      change b * a + a * w 0 = 0
      rw [hw0]; ring
    · simp only [toAdd_mul, toAdd_zpow, zsmul_eq_mul, Pi.add_apply, toAdd_ofAdd]
      change b * b + a * w 1 = d
      rw [hw1]; ring
  have he1N : e1 ∈ N := he1_eq ▸ N.mul_mem (N.zpow_mem hxN a) (N.inv_mem (N.zpow_mem hyN b))
  have he2N : e2 ∈ N := he2_eq ▸ N.mul_mem (N.zpow_mem hxN b) (N.zpow_mem hyN a)
  let m : ℕ := d.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hd_pos.ne'
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  have hm_eq : (m : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
  have _ : Finite (Multiplicative (Fin 2 → ZMod m) ⋊[z2ModRot4Aut m]
      Multiplicative (ZMod 4)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hker_le : (z2Rot4ModHom m).ker ≤ N := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hg_right : g.right = 1 := congrArg SemidirectProduct.right hg
    have hg_left : ∀ i : Fin 2, ((Multiplicative.toAdd g.left i : ℤ) : ZMod m) = 0 := fun i ↦
      congrFun (congrArg (Multiplicative.toAdd (α := Fin 2 → ZMod m))
        (congrArg SemidirectProduct.left hg)) i
    obtain ⟨q₀, hq₀⟩ : d ∣ Multiplicative.toAdd g.left 0 :=
      hm_eq ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (hg_left 0)
    obtain ⟨q₁, hq₁⟩ : d ∣ Multiplicative.toAdd g.left 1 :=
      hm_eq ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (hg_left 1)
    have hg_eq : g = e1 ^ q₀ * e2 ^ q₁ := by
      apply SemidirectProduct.ext
      · rw [SemidirectProduct.mul_left]
        simp only [e1, e2, ← map_zpow, SemidirectProduct.right_inl, map_one, MulAut.one_apply,
          SemidirectProduct.left_inl]
        apply Multiplicative.toAdd.injective
        ext i
        fin_cases i
        · simp [hq₀, mul_comm]
        · simp [hq₁, mul_comm]
      · simp [e1, e2, hg_right, ← map_zpow]
    rw [hg_eq]
    exact N.mul_mem (N.zpow_mem he1N q₀) (N.zpow_mem he2N q₁)
  exact Subgroup.finiteIndex_of_le hker_le

/-- `PaperLib.Group.z2Rot4Group` is NOT hereditarily just infinite, witnessed by its index-`4`
subgroup `ℤ²`. -/
theorem not_isHereditarilyJustInfinite_z2Rot4Group :
    ¬ IsHereditarilyJustInfinite z2Rot4Group := by
  intro hHJI
  let L : Subgroup z2Rot4Group := (SemidirectProduct.inl (φ := z2Rot4Aut)).range
  have hL_fi : L.FiniteIndex := by
    dsimp only [L]
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Subgroup.finiteIndex_ker _
  have hL_ji : IsJustInfinite L := hHJI.isJustInfinite_of_finiteIndex L hL_fi
  let e₁ : Multiplicative (Fin 2 → ℤ) ≃* L :=
    MonoidHom.ofInjective (f := SemidirectProduct.inl (φ := z2Rot4Aut))
      SemidirectProduct.inl_injective
  let e₂ : (Fin 2 → Multiplicative ℤ) ≃* Multiplicative (Fin 2 → ℤ) :=
    { toFun := fun f ↦ Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd (f i)
      invFun := fun v i ↦ Multiplicative.ofAdd (Multiplicative.toAdd v i)
      left_inv := fun f ↦ funext fun i ↦ rfl
      right_inv := fun v ↦ rfl
      map_mul' := fun f g ↦ rfl }
  exact not_isJustInfinite_fin_two_multiplicative_int
    (IsJustInfinite.of_mulEquiv (e₂.trans e₁).symm hL_ji)

end Witnesses

end Group

end PaperLib
