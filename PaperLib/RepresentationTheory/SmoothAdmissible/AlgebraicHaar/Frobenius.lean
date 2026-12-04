module

public import PaperLib.RepresentationTheory.SmoothAdmissible.AlgebraicHaar.Basic
public import TauCeti.RepresentationTheory.Character.Twist

/-!
# Degree-0 Frobenius Reciprocity for Closed Subgroups

This module proves degree-0 Frobenius reciprocity for compact smooth induction from a closed
subgroup of a nonarchimedean group equipped with a compact open subgroup of invertible pro-order.

Given a closed subgroup `K ≤ H`, a smooth character `η : H →* Rˣ`, an `A`-module `W`, and a smooth
`K`-representation `τ` on `V`, scaling evaluation on elementary sections `F_{v, U}` by
`vol_K(K ∩ U) / vol_H(U)` defines the canonical `A`-linear Frobenius reciprocity isomorphism
`Representation.compactSmoothIndClosedFrobeniusEquivMod` (and, when `H` is algebraically
unimodular, `Representation.compactSmoothIndClosedFrobeniusEquiv`), natural in `τ` and `W` and
inverting double-coset summation over `K \ H / U`.

## Main declarations

* `Representation.compactSmoothIndClosedFrobeniusEquivMod`,
  `Representation.compactSmoothIndClosedFrobeniusEquivMod_apply`,
  `Representation.compactSmoothIndClosedFrobeniusEquivMod_symm_apply_section`: general degree-0
  closed-subgroup Frobenius reciprocity
  `Hom_H(c-Ind_K^H τ, W ⊗ δ_H η) ≃ₗ[A] Hom_K(τ, W ⊗ δ_K η|_K)`.
* `Representation.compactSmoothIndClosedFrobeniusEquiv`,
  `Representation.compactSmoothIndClosedFrobeniusEquiv_apply`,
  `Representation.compactSmoothIndClosedFrobeniusEquiv_symm_apply_section`: unimodular degree-0
  closed-subgroup Frobenius reciprocity
  `Hom_H(c-Ind_K^H τ, W ⊗ η) ≃ₗ[A] Hom_K(τ, W ⊗ δ_K η|_K)`.
-/

public section

open scoped Pointwise Topology

namespace Representation

open OpenSubgroup

/-! ### Degree-0 Frobenius reciprocity for closed subgroups -/

section ClosedFrobeniusHelpers

variable {R A H V W : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]

private theorem unit_inv_mul_val (u : Rˣ) : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private theorem unit_mul_inv_val (u : Rˣ) : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private theorem conj_ker_eta {η : H →* Rˣ} {U : OpenSubgroup H} (hUη : ∀ u ∈ U, η u = 1)
    (h : H) {u : H}
    (hu : u ∈ U.comap (MulAut.conj h : H →* H) (IsTopologicalGroup.continuous_conj h)) :
    η u = 1 := by
  have h1 := hUη (h * u * h⁻¹) ((mem_comap_conj U h u).mp hu)
  rw [map_mul, map_mul, map_inv, mul_comm (η h), mul_assoc, mul_inv_cancel, mul_one] at h1
  exact h1

omit [NonarchimedeanGroup H] in
private theorem index_sup_mul_inter (K : Subgroup H) {U V₀ : OpenSubgroup H}
    (hVnorm : (V₀.toSubgroup.subgroupOf U.toSubgroup).Normal) :
    (K.subgroupOf U.toSubgroup ⊔ V₀.toSubgroup.subgroupOf U.toSubgroup).index *
        ((V₀.comap K.subtype continuous_subtype_val).toSubgroup.subgroupOf
          (U.comap K.subtype continuous_subtype_val).toSubgroup).index =
      (V₀.toSubgroup.subgroupOf U.toSubgroup).index := by
  let KU := K.subgroupOf U.toSubgroup
  let VU := V₀.toSubgroup.subgroupOf U.toSubgroup
  have h1 : VU.relIndex (KU ⊔ VU) * (KU ⊔ VU).index = VU.index :=
    Subgroup.relIndex_mul_index le_sup_right
  have h2 : VU.relIndex (KU ⊔ VU) = VU.relIndex KU := Subgroup.relIndex_sup_right KU VU
  let e : KU ≃* (U.comap K.subtype continuous_subtype_val).toSubgroup :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩, invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hmap : (VU.subgroupOf KU).map (e : KU →* _) =
      (V₀.comap K.subtype continuous_subtype_val).toSubgroup.subgroupOf
        (U.comap K.subtype continuous_subtype_val).toSubgroup := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have h3 : VU.relIndex KU =
      ((V₀.comap K.subtype continuous_subtype_val).toSubgroup.subgroupOf
        (U.comap K.subtype continuous_subtype_val).toSubgroup).index := by
    rw [Subgroup.relIndex, ← hmap, Subgroup.index_map_equiv]
  rw [← h3, ← h2, mul_comm]; exact h1

private abbrev conjInvOpen (U : OpenSubgroup H) (h : H) : OpenSubgroup H :=
  U.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹)

private abbrev resClosedOpen (K : Subgroup H) (U : OpenSubgroup H) : OpenSubgroup K :=
  U.comap K.subtype continuous_subtype_val

private noncomputable def volUnit (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) : Rˣ :=
  (algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ U hU).unit

private theorem volUnit_val (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) :
    (volUnit U₀ hU₀ U hU : R) = algHaarVol U₀ hU₀ U hU.isCompact :=
  (algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ U hU).unit_spec

private theorem volRatio_cross (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {U V₀ : OpenSubgroup H}
    (hU : U.IsProOrderInvertible R) (hVU : V₀ ≤ U)
    (hVnorm : (V₀.toSubgroup.subgroupOf U.toSubgroup).Normal) :
    ((K.subgroupOf U.toSubgroup ⊔ V₀.toSubgroup.subgroupOf U.toSubgroup).index : R) *
        (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K U)
          (hU.comap_closed hK) : R) *
        (volUnit U₀ hU₀ V₀ (hU.mono hVU) : R) =
      (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K V₀)
        ((hU.mono hVU).comap_closed hK) : R) * (volUnit U₀ hU₀ U hU : R) := by
  have hH_mul := algHaarVol_eq_index_mul U₀ hU₀ hU.isCompact (hU.mono hVU).isCompact hVU
  have hK_mul := algHaarVol_eq_index_mul (resClosedOpen K U₀) (hU₀.comap_closed hK)
    (hU.comap_closed hK).isCompact ((hU.mono hVU).comap_closed hK).isCompact (fun _ hx ↦ hVU hx)
  rw [volUnit_val, volUnit_val, volUnit_val, volUnit_val, hK_mul, hH_mul,
    ← index_sup_mul_inter K hVnorm, Nat.cast_mul]; ring

private theorem volRatio_refinement (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {U V₀ : OpenSubgroup H}
    (hU : U.IsProOrderInvertible R) (hVU : V₀ ≤ U)
    (hVnorm : (V₀.toSubgroup.subgroupOf U.toSubgroup).Normal) :
    ((K.subgroupOf U.toSubgroup ⊔ V₀.toSubgroup.subgroupOf U.toSubgroup).index : R) *
        ((volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K U)
          (hU.comap_closed hK) : R) * ((volUnit U₀ hU₀ U hU)⁻¹ : Rˣ)) =
      (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K V₀)
        ((hU.mono hVU).comap_closed hK) : R) * ((volUnit U₀ hU₀ V₀ (hU.mono hVU))⁻¹ : Rˣ) := by
  refine (Units.isUnit (volUnit U₀ hU₀ U hU)).mul_right_cancel
    ((Units.isUnit (volUnit U₀ hU₀ V₀ (hU.mono hVU))).mul_right_cancel ?_)
  linear_combination volRatio_cross U₀ hU₀ hK hU hVU hVnorm +
    ((K.subgroupOf U.toSubgroup ⊔ V₀.toSubgroup.subgroupOf U.toSubgroup).index : R) *
      (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) _ (hU.comap_closed hK) : R) *
      (volUnit U₀ hU₀ V₀ (hU.mono hVU) : R) * unit_inv_mul_val (volUnit U₀ hU₀ U hU) -
    (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) _ ((hU.mono hVU).comap_closed hK) : R) *
      (volUnit U₀ hU₀ U hU : R) * unit_inv_mul_val (volUnit U₀ hU₀ V₀ (hU.mono hVU))

private theorem volRatio_refinement_inv (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {U V₀ : OpenSubgroup H}
    (hU : U.IsProOrderInvertible R) (hVU : V₀ ≤ U)
    (hVnorm : (V₀.toSubgroup.subgroupOf U.toSubgroup).Normal) :
    ((K.subgroupOf U.toSubgroup ⊔ V₀.toSubgroup.subgroupOf U.toSubgroup).index : R) *
        ((volUnit U₀ hU₀ V₀ (hU.mono hVU) : R) *
          ((volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K V₀)
            ((hU.mono hVU).comap_closed hK))⁻¹ : Rˣ)) =
      (volUnit U₀ hU₀ U hU : R) *
        ((volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K U)
          (hU.comap_closed hK))⁻¹ : Rˣ) := by
  refine (Units.isUnit (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) _
    (hU.comap_closed hK))).mul_right_cancel ((Units.isUnit (volUnit (resClosedOpen K U₀)
      (hU₀.comap_closed hK) _ ((hU.mono hVU).comap_closed hK))).mul_right_cancel ?_)
  linear_combination volRatio_cross U₀ hU₀ hK hU hVU hVnorm +
    ((K.subgroupOf U.toSubgroup ⊔ V₀.toSubgroup.subgroupOf U.toSubgroup).index : R) *
      (volUnit U₀ hU₀ V₀ (hU.mono hVU) : R) *
      (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) _ (hU.comap_closed hK) : R) *
      unit_inv_mul_val (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) _
        ((hU.mono hVU).comap_closed hK)) -
    (volUnit U₀ hU₀ U hU : R) *
      (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) _ ((hU.mono hVU).comap_closed hK) : R) *
      unit_inv_mul_val (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) _ (hU.comap_closed hK))

private theorem exists_normalCore_open (U V₀ : OpenSubgroup H) (hU : IsCompact (U : Set H)) :
    ∃ N : OpenSubgroup H, N ≤ V₀ ∧ (N.toSubgroup.subgroupOf U.toSubgroup).Normal := by
  set M : Subgroup U.toSubgroup := (V₀.toSubgroup.subgroupOf U.toSubgroup).normalCore
  have hMopen : IsOpen (M : Set U.toSubgroup) :=
    Representation.isOpen_normalCore_of_isOpen_subgroup hU _
      (V₀.isOpen.preimage continuous_subtype_val)
  let N : OpenSubgroup H := ⟨M.map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ hMopen⟩
  have hNM : N.toSubgroup.subgroupOf U.toSubgroup = M := by
    ext y; exact ⟨fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  refine ⟨N, fun x ⟨y, hy, hyx⟩ ↦ ?_, hNM ▸ Subgroup.normalCore_normal _⟩
  have hyV : (y : H) ∈ V₀ := Subgroup.normalCore_le (V₀.toSubgroup.subgroupOf U.toSubgroup) hy
  exact hyx ▸ hyV

omit [Algebra R A] in
private theorem exists_good_openSubgroup_of_smooth (U₀ : OpenSubgroup H) {K : Subgroup H}
    {η : H →* Rˣ} {τ : Representation A K V} (hτ : τ.IsSmooth) (hη : IsOpen (η.ker : Set H))
    (v : V) :
    ∃ U : OpenSubgroup H, U ≤ U₀ ∧ (∀ u ∈ U, η u = 1) ∧ ∀ k : K, (k : H) ∈ U → τ k v = v := by
  obtain ⟨WK, hWK⟩ := isSmooth_iff.mp hτ v
  obtain ⟨Ω, hΩ_open, hΩ_eq⟩ := isOpen_induced_iff.mp WK.isOpen
  obtain ⟨U', hU'Ω⟩ := NonarchimedeanGroup.is_nonarchimedean Ω
    (hΩ_open.mem_nhds (show (1 : K) ∈ Subtype.val ⁻¹' Ω from hΩ_eq.symm ▸ WK.one_mem))
  refine ⟨U₀ ⊓ ⟨η.ker, hη⟩ ⊓ U', inf_le_left.trans inf_le_left, fun _ hu ↦ hu.1.2, fun k hk ↦ ?_⟩
  exact hWK k ((SetLike.mem_coe (p := WK)).mp (hΩ_eq ▸ hU'Ω hk.2))

omit [Algebra R A] [NonarchimedeanGroup H] in
private theorem exists_good_openSubgroup_of_mem (U₀ : OpenSubgroup H) {K : Subgroup H}
    {η : H →* Rˣ} {τ : Representation A K V} (hη : IsOpen (η.ker : Set H))
    (F : compactSmoothIndSubmodule K τ) :
    ∃ U : OpenSubgroup H, U ≤ U₀ ∧ (∀ u ∈ U, η u = 1) ∧
      ∀ u ∈ U, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g := by
  obtain ⟨⟨_, V', hRV'⟩, _⟩ := mem_compactSmoothIndSubmodule_iff.mp F.2
  exact ⟨U₀ ⊓ ⟨η.ker, hη⟩ ⊓ V', inf_le_left.trans inf_le_left, fun _ hu ↦ hu.1.2,
    fun u hu g ↦ hRV' u hu.2 g⟩

private noncomputable def frobFwdAt (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} {τ : Representation A K V}
    (Λ : IntertwiningMap (compactSmoothInd K τ)
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp (algModularChar U₀ hU₀ * η))
        (trivial A H W)))
    (v : V) (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R)
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) : W :=
  algebraMap R A
    ((volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K U)
        (hU.comap_closed hK) : R) * ((volUnit U₀ hU₀ U hU)⁻¹ : Rˣ)) •
    Λ (compactSmoothIndSection K τ v U hU.isCompact hv)

private theorem frobFwdAt_eq_of_normal (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} {τ : Representation A K V}
    (Λ : IntertwiningMap (compactSmoothInd K τ)
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp (algModularChar U₀ hU₀ * η))
        (trivial A H W)))
    (v : V) {U V₀ : OpenSubgroup H} (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (hVU : V₀ ≤ U) (hVnorm : (V₀.toSubgroup.subgroupOf U.toSubgroup).Normal)
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    frobFwdAt U₀ hU₀ hK Λ v V₀ (hU.mono hVU) (fun k hk ↦ hv k (hVU hk)) =
      frobFwdAt U₀ hU₀ hK Λ v U hU hv := by
  let L := K.subgroupOf U.toSubgroup ⊔ V₀.toSubgroup.subgroupOf U.toSubgroup
  have : Finite (Quotient (QuotientGroup.rightRel L)) := finite_rightRel_sup K hU.isCompact
  have hcard : Nat.card (Quotient (QuotientGroup.rightRel L)) = L.index :=
    Subgroup.index_eq_card L ▸ Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel L)
  have hΛsec : Λ (compactSmoothIndSection K τ v U hU.isCompact hv) =
      ∑ᶠ q : Quotient (QuotientGroup.rightRel L),
        Λ (compactSmoothInd K τ ((Quotient.out q : U.toSubgroup) : H)⁻¹
          (compactSmoothIndSection K τ v V₀ (hU.mono hVU).isCompact (fun k hk ↦ hv k (hVU hk)))) :=
    (congrArg Λ (compactSmoothIndSection_refinement K τ v hU.isCompact hVU hVnorm hv
      (s := Quotient.out) Quotient.out_eq)).trans
      (Λ.toLinearMap.toAddMonoidHom.map_finsum (Set.toFinite _))
  dsimp only [frobFwdAt]; rw [hΛsec]
  have hterm : ∀ q : Quotient (QuotientGroup.rightRel L),
      Λ (compactSmoothInd K τ ((Quotient.out q : U.toSubgroup) : H)⁻¹
          (compactSmoothIndSection K τ v V₀ (hU.mono hVU).isCompact (fun k hk ↦ hv k (hVU hk)))) =
        Λ (compactSmoothIndSection K τ v V₀ (hU.mono hVU).isCompact
          (fun k hk ↦ hv k (hVU hk))) := fun q ↦ by
    rw [IntertwiningMap.isIntertwining _ _ Λ]
    simp only [charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply, trivial_apply,
      algModularChar_apply_of_mem U₀ hU₀ hU (U.inv_mem (Quotient.out q).2),
      hUη _ (U.inv_mem (Quotient.out q).2), mul_one, map_one, Units.val_one, one_smul]
  simp_rw [hterm]
  let finL : Fintype (Quotient (QuotientGroup.rightRel L)) := Fintype.ofFinite _
  rw [@finsum_eq_sum_of_fintype _ _ _ finL, Finset.sum_const, @Finset.card_univ _ finL,
    ← @Nat.card_eq_fintype_card _ finL, hcard, ← Nat.cast_smul_eq_nsmul A, smul_smul,
    ← map_natCast (algebraMap R A), ← map_mul, mul_comm _ ((L.index : ℕ) : R),
    volRatio_refinement U₀ hU₀ hK hU hVU hVnorm]

private theorem normalCore_chain {P : OpenSubgroup H → Prop} {α : Type*}
    (f : ∀ U : OpenSubgroup H, P U → α)
    (hmono : ∀ {U V : OpenSubgroup H}, P U → V ≤ U → P V)
    (hcomp : ∀ {U : OpenSubgroup H}, P U → IsCompact (U : Set H))
    (hnorm : ∀ {U V : OpenSubgroup H} (hU : P U) (hVU : V ≤ U),
      (V.toSubgroup.subgroupOf U.toSubgroup).Normal → f V (hmono hU hVU) = f U hU)
    {U₁ U₂ : OpenSubgroup H} (hU₁ : P U₁) (hU₂ : P U₂) :
    f U₁ hU₁ = f U₂ hU₂ := by
  set M := U₁ ⊓ U₂
  have hM : P M := hmono hU₁ inf_le_left
  obtain ⟨N₁, hN₁M, hN₁U₁⟩ := exists_normalCore_open U₁ M (hcomp hU₁)
  obtain ⟨N₂, hN₂M, hN₂U₂⟩ := exists_normalCore_open U₂ M (hcomp hU₂)
  have hN₁M' : (N₁.toSubgroup.subgroupOf M.toSubgroup).Normal :=
    ⟨fun ⟨n, hnM⟩ hnN ⟨g, hgM⟩ ↦ hN₁U₁.conj_mem ⟨n, hnM.1⟩ hnN ⟨g, hgM.1⟩⟩
  have hN₂M' : (N₂.toSubgroup.subgroupOf M.toSubgroup).Normal :=
    ⟨fun ⟨n, hnM⟩ hnN ⟨g, hgM⟩ ↦ hN₂U₂.conj_mem ⟨n, hnM.2⟩ hnN ⟨g, hgM.2⟩⟩
  calc f U₁ hU₁ = f N₁ (hmono hU₁ (hN₁M.trans inf_le_left)) :=
        (hnorm hU₁ (hN₁M.trans inf_le_left) hN₁U₁).symm
    _ = f M hM := hnorm hM hN₁M hN₁M'
    _ = f N₂ (hmono hM hN₂M) := (hnorm hM hN₂M hN₂M').symm
    _ = f U₂ hU₂ := hnorm hU₂ (hN₂M.trans inf_le_right) hN₂U₂

private theorem frobFwdAt_eq (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} {τ : Representation A K V}
    (Λ : IntertwiningMap (compactSmoothInd K τ)
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp (algModularChar U₀ hU₀ * η))
        (trivial A H W)))
    (v : V) {U₁ U₂ : OpenSubgroup H} (hU₁ : U₁.IsProOrderInvertible R)
    (hU₂ : U₂.IsProOrderInvertible R) (hU₁η : ∀ u ∈ U₁, η u = 1) (hU₂η : ∀ u ∈ U₂, η u = 1)
    (hv₁ : ∀ k : K, (k : H) ∈ U₁ → τ k v = v) (hv₂ : ∀ k : K, (k : H) ∈ U₂ → τ k v = v) :
    frobFwdAt U₀ hU₀ hK Λ v U₁ hU₁ hv₁ = frobFwdAt U₀ hU₀ hK Λ v U₂ hU₂ hv₂ :=
  normalCore_chain
    (P := fun U ↦ U.IsProOrderInvertible R ∧ (∀ u ∈ U, η u = 1) ∧ ∀ k : K, (k : H) ∈ U → τ k v = v)
    (fun U h ↦ frobFwdAt U₀ hU₀ hK Λ v U h.1 h.2.2)
    (fun h hVU ↦ ⟨h.1.mono hVU, fun u hu ↦ h.2.1 u (hVU hu), fun k hk ↦ h.2.2 k (hVU hk)⟩)
    (fun h ↦ h.1.isCompact)
    (fun h hVU hN ↦ frobFwdAt_eq_of_normal U₀ hU₀ hK Λ v h.1 h.2.1 hVU hN h.2.2)
    ⟨hU₁, hU₁η, hv₁⟩ ⟨hU₂, hU₂η, hv₂⟩

private noncomputable def frobBwdSummand (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} {τ : Representation A K V}
    (ℓ : IntertwiningMap τ
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (resClosedOpen K U₀) (hU₀.comap_closed hK) * η.comp K.subtype))
        (trivial A K W)))
    (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (F : compactSmoothIndSubmodule K τ)
    (hRU : ∀ u ∈ U, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g) :
    Quotient (doubleCosetSetoid K U) → W :=
  let U₀K := resClosedOpen K U₀
  let hU₀K := hU₀.comap_closed hK
  Quotient.lift
    (fun h : H ↦
      algebraMap R A
        ((((η h)⁻¹ : Rˣ) : R) * (volUnit U₀ hU₀ U hU : R) *
          ((volUnit U₀K hU₀K (resClosedOpen K (conjInvOpen U h))
            ((hU.conj h⁻¹).comap_closed hK))⁻¹ : Rˣ)) • ℓ ((F : H → V) h))
    (fun h₁ h₂ h12 ↦ by
      rcases (doubleCosetSetoid_rel_iff K U h₁ h₂).mp h12 with ⟨k, hkK, u, huU, hrel⟩
      subst hrel; let k' : K := ⟨k, hkK⟩
      have hη_eq : η (k * h₁ * u) = η k * η h₁ := by rw [map_mul, map_mul, hUη u huU, mul_one]
      have hℓ_eq : ℓ ((F : H → V) (k * h₁ * u)) =
          algebraMap R A ((algModularChar U₀K hU₀K k' : R) * (η k : R)) • ℓ ((F : H → V) h₁) := by
        rw [hRU u huU, show k * h₁ = (k' : H) * h₁ from rfl,
          compactSmoothIndSubmodule_apply_mul_left F k' h₁, IntertwiningMap.isIntertwining _ _ ℓ]
        simp only [charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply,
          Subgroup.coe_subtype, Units.coe_map, Units.val_mul, trivial_apply]; rfl
      set Uh₁ := resClosedOpen K (conjInvOpen U h₁)
      set Uh₂ := resClosedOpen K (conjInvOpen U (k * h₁ * u))
      have hUh₂_eq : Uh₂ = conjInvOpen Uh₁ k' := by
        ext x
        rw [show (x ∈ Uh₂ ↔ (k * h₁ * u)⁻¹ * (x : H) * (k * h₁ * u) ∈ U) from
            mem_comap_conj_inv U _ _,
          show (x ∈ conjInvOpen Uh₁ k' ↔ h₁⁻¹ * (k⁻¹ * (x : H) * k) * h₁ ∈ U) from
            (mem_comap_conj_inv Uh₁ k' x).trans (mem_comap_conj_inv U h₁ _),
          show (k * h₁ * u)⁻¹ * (x : H) * (k * h₁ * u) =
            u⁻¹ * (h₁⁻¹ * (k⁻¹ * (x : H) * k) * h₁) * u by group]
        exact ⟨fun hx ↦ by simpa [mul_assoc] using U.mul_mem (U.mul_mem huU hx) (U.inv_mem huU),
          fun hx ↦ U.mul_mem (U.mul_mem (U.inv_mem huU) hx) huU⟩
      have hvolK : (volUnit U₀K hU₀K Uh₂ ((hU.conj _).comap_closed hK) : R) =
          (algModularChar U₀K hU₀K k' : R) *
            (volUnit U₀K hU₀K Uh₁ ((hU.conj h₁⁻¹).comap_closed hK) : R) := by
        rw [volUnit_val, volUnit_val]
        simpa only [hUh₂_eq] using algHaarVol_conj_inv U₀K hU₀K k' Uh₁
          ((hU.conj h₁⁻¹).comap_closed hK).isCompact
          (((hU.conj h₁⁻¹).comap_closed hK).conj k'⁻¹).isCompact
      have hvolK_inv : (volUnit U₀K hU₀K Uh₂ ((hU.conj _).comap_closed hK))⁻¹ =
          (algModularChar U₀K hU₀K k')⁻¹ *
            (volUnit U₀K hU₀K Uh₁ ((hU.conj h₁⁻¹).comap_closed hK))⁻¹ :=
        mul_inv_rev (volUnit U₀K hU₀K Uh₁ ((hU.conj h₁⁻¹).comap_closed hK))
          (algModularChar U₀K hU₀K k') ▸
          inv_inj.mpr (Units.ext (by rw [Units.val_mul, mul_comm]; exact hvolK))
      rw [hℓ_eq, hη_eq, mul_inv_rev, Units.val_mul, smul_smul, ← map_mul]
      congr 2; rw [hvolK_inv, Units.val_mul]
      linear_combination -(((η h₁)⁻¹ : Rˣ) : R) * (volUnit U₀ hU₀ U hU : R) *
        (((volUnit U₀K hU₀K Uh₁ ((hU.conj h₁⁻¹).comap_closed hK))⁻¹ : Rˣ) : R) *
        unit_inv_mul_val (algModularChar U₀K hU₀K k') -
        (((η h₁)⁻¹ : Rˣ) : R) * (volUnit U₀ hU₀ U hU : R) *
          (((volUnit U₀K hU₀K Uh₁ ((hU.conj h₁⁻¹).comap_closed hK))⁻¹ : Rˣ) : R) *
          (((algModularChar U₀K hU₀K k')⁻¹ : Rˣ) : R) * (algModularChar U₀K hU₀K k' : R) *
          unit_inv_mul_val (η k))

private theorem hasFiniteSupport_frobBwdSummand (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ}
    {τ : Representation A K V}
    (ℓ : IntertwiningMap τ
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (resClosedOpen K U₀) (hU₀.comap_closed hK) * η.comp K.subtype))
        (trivial A K W)))
    (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (F : compactSmoothIndSubmodule K τ)
    (hRU : ∀ u ∈ U, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g) :
    Function.HasFiniteSupport (frobBwdSummand U₀ hU₀ hK ℓ U hU hUη F hRU) := by
  refine (finite_image_doubleCoset_support K U F).subset fun q hq ↦ ?_
  induction q using Quotient.inductionOn with
  | h g =>
    exact ⟨g, fun hzero ↦ hq (by change _ • ℓ ((F : H → V) g) = 0; rw [hzero, map_zero, smul_zero]),
      rfl⟩

private noncomputable def frobBwdAt (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} {τ : Representation A K V}
    (ℓ : IntertwiningMap τ
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (resClosedOpen K U₀) (hU₀.comap_closed hK) * η.comp K.subtype))
        (trivial A K W)))
    (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (F : compactSmoothIndSubmodule K τ)
    (hRU : ∀ u ∈ U, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g) : W :=
  ∑ᶠ q, frobBwdSummand U₀ hU₀ hK ℓ U hU hUη F hRU q

private theorem frobBwdAt_rightTranslate (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} {τ : Representation A K V}
    (ℓ : IntertwiningMap τ
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (resClosedOpen K U₀) (hU₀.comap_closed hK) * η.comp K.subtype))
        (trivial A K W)))
    (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (F : compactSmoothIndSubmodule K τ)
    (hRU : ∀ u ∈ U, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g) (x : H) :
    frobBwdAt U₀ hU₀ hK ℓ (conjInvOpen U x) (hU.conj x⁻¹)
        (fun _ hu ↦ conj_ker_eta hUη x⁻¹ hu) (compactSmoothInd K τ x F)
        (fun u hu g ↦ by
          simp only [coe_compactSmoothInd_apply]
          rw [show g * u * x = (g * x) * (x⁻¹ * u * x) by group,
            hRU _ ((mem_comap_conj_inv U x u).mp hu)]) =
      algebraMap R A ((algModularChar U₀ hU₀ x : R) * (η x : R)) •
        frobBwdAt U₀ hU₀ hK ℓ U hU hUη F hRU := by
  set Ux := conjInvOpen U x
  let e : Quotient (doubleCosetSetoid K Ux) ≃ Quotient (doubleCosetSetoid K U) :=
    { toFun := Quotient.map' (· * x) fun g₁ g₂ h12 ↦ by
        rcases (doubleCosetSetoid_rel_iff K Ux g₁ g₂).mp h12 with ⟨k, hk, u, hu, hrel⟩
        exact (doubleCosetSetoid_rel_iff K U _ _).mpr
          ⟨k, hk, x⁻¹ * u * x, (mem_comap_conj_inv U x u).mp hu, by rw [hrel]; group⟩
      invFun := Quotient.map' (· * x⁻¹) fun g₁ g₂ h12 ↦ by
        rcases (doubleCosetSetoid_rel_iff K U g₁ g₂).mp h12 with ⟨k, hk, u, hu, hrel⟩
        exact (doubleCosetSetoid_rel_iff K Ux _ _).mpr ⟨k, hk, x * u * x⁻¹,
          (mem_comap_conj_inv U x _).mpr (by convert hu using 1; group), by rw [hrel]; group⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun g ↦ congrArg _ (mul_inv_cancel_right g x)
      right_inv := fun q ↦ Quotient.inductionOn q fun g ↦ congrArg _ (inv_mul_cancel_right g x) }
  dsimp only [frobBwdAt]
  rw [← finsum_comp_equiv e.symm,
    smul_finsum' _ (hasFiniteSupport_frobBwdSummand U₀ hU₀ hK ℓ U hU hUη F hRU)]
  refine finsum_congr fun q ↦ ?_
  induction q using Quotient.inductionOn with
  | h g =>
    have he : e.symm ⟦g⟧ = ⟦g * x⁻¹⟧ := rfl
    rw [he]
    change algebraMap R A _ • ℓ ((F : H → V) (g * x⁻¹ * x)) =
      algebraMap R A _ • (algebraMap R A _ • ℓ ((F : H → V) g))
    rw [inv_mul_cancel_right, smul_smul, ← map_mul]; congr 2
    have hUx_conj : conjInvOpen Ux (g * x⁻¹) = conjInvOpen U g := by
      dsimp only [conjInvOpen, Ux]; rw [comap_conj_comp, mul_inv_rev, inv_inv, inv_mul_cancel_left]
    have hvolUx : (volUnit U₀ hU₀ Ux (hU.conj x⁻¹) : R) =
        (algModularChar U₀ hU₀ x : R) * (volUnit U₀ hU₀ U hU : R) := by
      rw [volUnit_val, volUnit_val]
      exact algHaarVol_conj_inv U₀ hU₀ x U hU.isCompact (hU.conj x⁻¹).isCompact
    have hinv_eq : (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK)
        (resClosedOpen K (conjInvOpen Ux (g * x⁻¹))) (((hU.conj x⁻¹).conj _).comap_closed hK))⁻¹ =
      (volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK)
        (resClosedOpen K (conjInvOpen U g)) ((hU.conj g⁻¹).comap_closed hK))⁻¹ := by
      apply inv_inj.mpr; apply Units.ext; rw [volUnit_val, volUnit_val]; simp only [hUx_conj]
    rw [hvolUx, hinv_eq, map_mul, map_inv, mul_inv_rev, inv_inv, Units.val_mul]; ring

private theorem frobBwdAt_section (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} {τ : Representation A K V}
    (ℓ : IntertwiningMap τ
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK) *
          η.comp K.subtype)) (trivial A K W)))
    (v : V) (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    frobBwdAt U₀ hU₀ hK ℓ U hU hUη (compactSmoothIndSection K τ v U hU.isCompact hv)
        (fun _ hu g ↦ compactSmoothIndSection_rightInv K τ v U hU.isCompact hv hu g) =
      algebraMap R A
        ((volUnit U₀ hU₀ U hU : R) *
          ((volUnit (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK)
            (U.comap K.subtype continuous_subtype_val) (hU.comap_closed hK))⁻¹ : Rˣ)) • ℓ v := by
  dsimp only [frobBwdAt]
  rw [finsum_eq_single _ (Quotient.mk (doubleCosetSetoid K U) 1)]
  · change algebraMap R A _ • ℓ ((compactSmoothIndSection K τ v U hU.isCompact hv : H → V) 1) = _
    rw [coe_compactSmoothIndSection_apply_one, map_one, inv_one, Units.val_one, one_mul]
    congr 2; congr 1
    have hEq : U.comap (MulAut.conj (1 : H)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj _) =
        U := by rw [inv_one, comap_conj_one]
    exact congrArg Units.val (inv_inj.mpr (Units.ext (by
      rw [volUnit_val, volUnit_val]; simp only [hEq])))
  · intro q hq1
    induction q using Quotient.inductionOn with
    | h g =>
      have hg : g ∉ (K : Set H) * (U : Set H) := fun hm ↦ hq1 (by
        rcases Set.mem_mul.mp hm with ⟨k, hkK, u, huU, heq⟩
        exact Quotient.sound ((doubleCosetSetoid_rel_iff K U g 1).mpr
          ⟨k⁻¹, K.inv_mem hkK, u⁻¹, U.inv_mem huU, by rw [← heq]; group⟩))
      change _ • ℓ ((compactSmoothIndSection K τ v U hU.isCompact hv : H → V) g) = 0
      rw [coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hg, map_zero, smul_zero]

private theorem frobBwdAt_eq_of_normal (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} {τ : Representation A K V}
    (ℓ : IntertwiningMap τ
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK) *
          η.comp K.subtype)) (trivial A K W)))
    {U V₀ : OpenSubgroup H} (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (hVU : V₀ ≤ U) (hVnorm : (V₀.toSubgroup.subgroupOf U.toSubgroup).Normal)
    (F : compactSmoothIndSubmodule K τ)
    (hRU : ∀ u ∈ U, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g) :
    frobBwdAt U₀ hU₀ hK ℓ V₀ (hU.mono hVU) (fun u hu ↦ hUη u (hVU hu)) F
        (fun u hu g ↦ hRU u (hVU hu) g) =
      frobBwdAt U₀ hU₀ hK ℓ U hU hUη F hRU := by
  classical
  let π : Quotient (doubleCosetSetoid K V₀) → Quotient (doubleCosetSetoid K U) :=
    Quotient.map' id fun g₁ g₂ h12 ↦ by
      rcases (doubleCosetSetoid_rel_iff K V₀ g₁ g₂).mp h12 with ⟨k, hk, v, hv, h⟩
      exact (doubleCosetSetoid_rel_iff K U g₁ g₂).mpr ⟨k, hk, v, hVU hv, h⟩
  set sU := (finite_image_doubleCoset_support K U F).toFinset
  set sV := (finite_image_doubleCoset_support K V₀ F).toFinset
  have hmaps : ∀ q' ∈ sV, π q' ∈ sU := fun q' hq' ↦ by
    rcases (Set.Finite.mem_toFinset _).mp hq' with ⟨g, hg, rfl⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨g, hg, rfl⟩
  have hsuppV : Function.support (frobBwdSummand U₀ hU₀ hK ℓ V₀ (hU.mono hVU)
      (fun u hu ↦ hUη u (hVU hu)) F (fun u hu g ↦ hRU u (hVU hu) g)) ⊆ sV := fun q' hq' ↦ by
    induction q' using Quotient.inductionOn with
    | h g =>
      exact (Set.Finite.mem_toFinset _).mpr ⟨g, fun hz ↦ hq' (by
        change _ • ℓ ((F : H → V) g) = 0; rw [hz, map_zero, smul_zero]), rfl⟩
  have hsuppU : Function.support (frobBwdSummand U₀ hU₀ hK ℓ U hU hUη F hRU) ⊆ sU := fun q hq ↦ by
    induction q using Quotient.inductionOn with
    | h g =>
      exact (Set.Finite.mem_toFinset _).mpr ⟨g, fun hz ↦ hq (by
        change _ • ℓ ((F : H → V) g) = 0; rw [hz, map_zero, smul_zero]), rfl⟩
  dsimp only [frobBwdAt]
  rw [finsum_eq_sum_of_support_subset _ hsuppV, finsum_eq_sum_of_support_subset _ hsuppU,
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  induction q using Quotient.inductionOn with
  | h g =>
    by_cases hFg : (F : H → V) g = 0
    · rw [show frobBwdSummand U₀ hU₀ hK ℓ U hU hUη F hRU ⟦g⟧ = 0 by
        change _ • ℓ ((F : H → V) g) = 0; rw [hFg, map_zero, smul_zero]]
      refine Finset.sum_eq_zero fun q' hq' ↦ ?_
      induction q' using Quotient.inductionOn with
      | h g' =>
        rcases (doubleCosetSetoid_rel_iff K U g' g).mp (Quotient.exact (Finset.mem_filter.mp hq').2)
          with ⟨k, hkK, u, huU, hrel⟩
        have hFg' : (F : H → V) g' = 0 := by
          have hg' : g' = ((⟨k⁻¹, K.inv_mem hkK⟩ : K) : H) * g * u⁻¹ := by
            have := congrArg (fun z ↦ k⁻¹ * z * u⁻¹) hrel.symm; simpa [mul_assoc] using this
          rw [hg', hRU _ (U.inv_mem huU), compactSmoothIndSubmodule_apply_mul_left, hFg, map_zero]
        change _ • ℓ ((F : H → V) g') = 0; rw [hFg', map_zero, smul_zero]
    · set Ug := U.comap (MulAut.conj g⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj g⁻¹)
      set Vg := V₀.comap (MulAut.conj g⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj g⁻¹)
      have hVgUg : Vg ≤ Ug := fun _ hx ↦ hVU hx
      have hVgNorm : (Vg.toSubgroup.subgroupOf Ug.toSubgroup).Normal :=
        ⟨fun ⟨n, hnU⟩ hnV ⟨a, haU⟩ ↦ by
          have h1 := hVnorm.conj_mem ⟨g⁻¹ * n * g, (mem_comap_conj_inv U g n).mp hnU⟩
            ((mem_comap_conj_inv V₀ g n).mp hnV) ⟨g⁻¹ * a * g, (mem_comap_conj_inv U g a).mp haU⟩
          rw [Subgroup.mem_subgroupOf, OpenSubgroup.mem_toSubgroup]
          exact (mem_comap_conj_inv V₀ g (a * n * a⁻¹)).mpr (by
            have hconj : g⁻¹ * (a * n * a⁻¹) * g =
                (g⁻¹ * a * g) * (g⁻¹ * n * g) * (g⁻¹ * a * g)⁻¹ := by group
            rw [hconj]; exact h1)⟩
      let Lg := K.subgroupOf Ug.toSubgroup ⊔ Vg.toSubgroup.subgroupOf Ug.toSubgroup
      have : Finite (Quotient (QuotientGroup.rightRel Lg)) :=
        finite_rightRel_sup K (hU.conj g⁻¹).isCompact
      let finLg : Fintype (Quotient (QuotientGroup.rightRel Lg)) := Fintype.ofFinite _
      let ι : Quotient (QuotientGroup.rightRel Lg) → Quotient (doubleCosetSetoid K V₀) :=
        Quotient.lift (fun u' : Ug.toSubgroup ↦ ⟦(u' : H) * g⟧) fun u₁ u₂ hrel ↦ by
          have hm : u₁ * u₂⁻¹ ∈ (K.subgroupOf Ug.toSubgroup : Set Ug.toSubgroup) *
              (Vg.toSubgroup.subgroupOf Ug.toSubgroup : Set Ug.toSubgroup) := by
            rw [← Subgroup.mul_normal (K.subgroupOf Ug.toSubgroup)
              (Vg.toSubgroup.subgroupOf Ug.toSubgroup)]
            exact QuotientGroup.rightRel_apply.mp ((QuotientGroup.rightRel Lg).symm hrel)
          rcases Set.mem_mul.mp hm with ⟨k', hk', v', hv', hkv⟩
          have hv'_inv : (v' : H)⁻¹ ∈ Vg := Vg.inv_mem hv'
          have hu₂v : (u₂ : H)⁻¹ * (v' : H)⁻¹ * (u₂ : H) ∈ Vg := by
            have h1 := Subgroup.mem_subgroupOf.mp
              (hVgNorm.conj_mem ⟨(v' : H)⁻¹, hVgUg hv'_inv⟩ hv'_inv u₂⁻¹)
            simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv,
              OpenSubgroup.mem_toSubgroup] using h1
          refine Quotient.sound ((doubleCosetSetoid_rel_iff K V₀ _ _).mpr
            ⟨(k' : H)⁻¹, K.inv_mem hk', g⁻¹ * ((u₂ : H)⁻¹ * (v' : H)⁻¹ * (u₂ : H)) * g,
              (mem_comap_conj_inv V₀ g _).mp hu₂v, ?_⟩)
          have := congrArg (fun z ↦ (k' : H)⁻¹ * z * (v' : H)⁻¹ * (u₂ : H) * g)
            (congrArg Subtype.val hkv)
          simpa [mul_assoc] using this
      have hι_inj : Function.Injective ι := fun q₁ q₂ heq ↦ by
        induction q₁, q₂ using Quotient.inductionOn₂ with
        | h u₁ u₂ =>
          rcases (doubleCosetSetoid_rel_iff K V₀ _ _).mp (Quotient.exact heq) with
            ⟨k, hkK, v, hvV, hrel⟩
          have hvg : g * v⁻¹ * g⁻¹ ∈ Vg := (mem_comap_conj_inv V₀ g _).mpr (by
            have h1 : g⁻¹ * (g * v⁻¹ * g⁻¹) * g = v⁻¹ := by group
            rw [h1]; exact V₀.inv_mem hvV)
          have hvg' : (u₁ : H) * (g * v⁻¹ * g⁻¹) * (u₁ : H)⁻¹ ∈ Vg :=
            Subgroup.mem_subgroupOf.mp (hVgNorm.conj_mem ⟨_, hVgUg hvg⟩ hvg u₁)
          have hprod : (u₁ : H) * (u₂ : H)⁻¹ =
              ((u₁ : H) * (g * v⁻¹ * g⁻¹) * (u₁ : H)⁻¹) * k⁻¹ := by
            calc (u₁ : H) * (u₂ : H)⁻¹
                = (u₁ : H) * (k * ((u₁ : H) * g) * v * g⁻¹)⁻¹ := by
                    rw [show k * ((u₁ : H) * g) * v = (u₂ : H) * g from hrel.symm]; group
              _ = ((u₁ : H) * (g * v⁻¹ * g⁻¹) * (u₁ : H)⁻¹) * k⁻¹ := by group
          have hkUg : k⁻¹ ∈ Ug := by
            have h1 : k⁻¹ = ((u₁ : H) * (g * v⁻¹ * g⁻¹) * (u₁ : H)⁻¹)⁻¹ *
                ((u₁ : H) * (u₂ : H)⁻¹) := by rw [hprod]; group
            rw [h1]; exact Ug.mul_mem (Ug.inv_mem (hVgUg hvg')) (Ug.mul_mem u₁.2 (Ug.inv_mem u₂.2))
          refine Quotient.sound ((QuotientGroup.rightRel Lg).symm
            (QuotientGroup.rightRel_apply.mpr ?_))
          rw [show u₁ * u₂⁻¹ = ⟨_, hVgUg hvg'⟩ * ⟨k⁻¹, hkUg⟩ from Subtype.ext hprod]
          exact Lg.mul_mem (Subgroup.mem_sup_right hvg') (Subgroup.mem_sup_left (K.inv_mem hkK))
      have hι_mem : ∀ r, ι r ∈ sV.filter (fun q' ↦ π q' = ⟦g⟧) := fun r ↦ by
        induction r using Quotient.inductionOn with
        | h u' =>
          have huU : g⁻¹ * (u' : H) * g ∈ U := (mem_comap_conj_inv U g u'.1).mp u'.2
          have hu'g : (u' : H) * g = g * (g⁻¹ * (u' : H) * g) := by group
          refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨(u' : H) * g,
            Function.mem_support.mpr (by rw [hu'g, hRU _ huU]; exact hFg), rfl⟩,
            Quotient.sound ((doubleCosetSetoid_rel_iff K U ((u' : H) * g) g).mpr
              ⟨1, K.one_mem, g⁻¹ * (u' : H)⁻¹ * g,
                (show g⁻¹ * (u' : H)⁻¹ * g = (g⁻¹ * (u' : H) * g)⁻¹ by group) ▸ U.inv_mem huU,
                by group⟩)⟩
      have hι_surj : ∀ q' ∈ sV.filter (fun q' ↦ π q' = ⟦g⟧), ∃ r, ι r = q' := fun q' hq' ↦ by
        induction q' using Quotient.inductionOn with
        | h g' =>
          rcases (doubleCosetSetoid_rel_iff K U g' g).mp
            (Quotient.exact (Finset.mem_filter.mp hq').2) with ⟨k, hkK, u, huU, hrel⟩
          have hu' : g * u⁻¹ * g⁻¹ ∈ Ug := (mem_comap_conj_inv U g _).mpr (by
            have h1 : g⁻¹ * (g * u⁻¹ * g⁻¹) * g = u⁻¹ := by group
            rw [h1]; exact U.inv_mem huU)
          refine ⟨Quotient.mk _ ⟨g * u⁻¹ * g⁻¹, hu'⟩, Quotient.sound
            ((doubleCosetSetoid_rel_iff K V₀ _ _).mpr ⟨k⁻¹, K.inv_mem hkK, 1, V₀.one_mem, ?_⟩)⟩
          have := congrArg (fun z ↦ k⁻¹ * z * u⁻¹) hrel.symm; simpa [mul_assoc] using this
      have hfilt : sV.filter (fun q' ↦ π q' = ⟦g⟧) = (@Finset.univ _ finLg).image ι := by
        ext q'; simp only [Finset.mem_image, @Finset.mem_univ _ finLg, true_and]
        exact ⟨hι_surj q', fun ⟨r, hr⟩ ↦ hr ▸ hι_mem r⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ hι_inj h)]
      have hterm : ∀ r : Quotient (QuotientGroup.rightRel Lg),
          frobBwdSummand U₀ hU₀ hK ℓ V₀ (hU.mono hVU) (fun u hu ↦ hUη u (hVU hu)) F
            (fun u hu x ↦ hRU u (hVU hu) x) (ι r) =
          algebraMap R A ((((η g)⁻¹ : Rˣ) : R) * (volUnit U₀ hU₀ V₀ (hU.mono hVU) : R) *
            ((volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K Vg)
              (((hU.mono hVU).conj g⁻¹).comap_closed hK))⁻¹ : Rˣ)) • ℓ ((F : H → V) g) := fun r ↦ by
        induction r using Quotient.inductionOn with
        | h u' =>
          have huU : g⁻¹ * (u' : H) * g ∈ U := (mem_comap_conj_inv U g u'.1).mp u'.2
          have hu'g : (u' : H) * g = g * (g⁻¹ * (u' : H) * g) := by group
          have hηu' : η ((u' : H) * g) = η g := by rw [hu'g, map_mul, hUη _ huU, mul_one]
          change algebraMap R A
              ((((η ((u' : H) * g))⁻¹ : Rˣ) : R) * (volUnit U₀ hU₀ V₀ (hU.mono hVU) : R) *
                ((volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK)
                  (resClosedOpen K (conjInvOpen V₀ ((u' : H) * g)))
                  (((hU.mono hVU).conj ((u' : H) * g)⁻¹).comap_closed hK))⁻¹ : Rˣ)) •
              ℓ ((F : H → V) ((u' : H) * g)) = _
          rw [hηu']
          conv_lhs => rw [show ((F : H → V) ((u' : H) * g)) = (F : H → V) g by
            rw [hu'g, hRU _ huU]]
          congr 2; congr 1
          have hconjV : conjInvOpen V₀ ((u' : H) * g) = Vg := by
            ext x; rw [mem_comap_conj_inv, mem_comap_conj_inv,
              show ((u' : H) * g)⁻¹ * x * ((u' : H) * g) =
                (g⁻¹ * (u' : H) * g)⁻¹ * (g⁻¹ * x * g) * (g⁻¹ * (u' : H) * g) by group]
            exact ⟨fun hx ↦ by
                simpa [mul_assoc] using Subgroup.mem_subgroupOf.mp
                  (hVnorm.conj_mem ⟨_, hVU hx⟩ hx ⟨_, huU⟩),
              fun hx ↦ by
                simpa [mul_assoc] using Subgroup.mem_subgroupOf.mp
                  (hVnorm.conj_mem ⟨_, hVU hx⟩ hx ⟨_, U.inv_mem huU⟩)⟩
          exact congrArg Units.val (inv_inj.mpr (Units.ext (by
            rw [volUnit_val, volUnit_val, algHaarVol_def, algHaarVol_def]; rw [hconjV])))
      simp_rw [hterm]
      rw [Finset.sum_const, @Finset.card_univ _ finLg, ← @Nat.card_eq_fintype_card _ finLg,
        Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel Lg),
        ← Subgroup.index_eq_card, ← Nat.cast_smul_eq_nsmul A, smul_smul,
        ← map_natCast (algebraMap R A), ← map_mul]
      change _ = algebraMap R A _ • ℓ ((F : H → V) g)
      congr 2
      have hvr := volRatio_refinement_inv U₀ hU₀ hK (hU.conj g⁻¹) hVgUg hVgNorm
      have hvolUg : (volUnit U₀ hU₀ Ug (hU.conj g⁻¹) : R) =
          (algModularChar U₀ hU₀ g : R) * (volUnit U₀ hU₀ U hU : R) := by
        rw [volUnit_val, volUnit_val]
        exact algHaarVol_conj_inv U₀ hU₀ g U hU.isCompact (hU.conj g⁻¹).isCompact
      have hvolVg : (volUnit U₀ hU₀ Vg ((hU.mono hVU).conj g⁻¹) : R) =
          (algModularChar U₀ hU₀ g : R) * (volUnit U₀ hU₀ V₀ (hU.mono hVU) : R) := by
        rw [volUnit_val, volUnit_val]
        exact algHaarVol_conj_inv U₀ hU₀ g V₀ (hU.mono hVU).isCompact
          ((hU.mono hVU).conj g⁻¹).isCompact
      refine (Units.isUnit (algModularChar U₀ hU₀ g)).mul_left_cancel ?_
      calc (algModularChar U₀ hU₀ g : R) * (((Lg.index : ℕ) : R) *
            ((((η g)⁻¹ : Rˣ) : R) * (volUnit U₀ hU₀ V₀ (hU.mono hVU) : R) *
              ((volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K Vg)
                (((hU.mono hVU).conj g⁻¹).comap_closed hK))⁻¹ : Rˣ)))
          = (((η g)⁻¹ : Rˣ) : R) * (((Lg.index : ℕ) : R) *
              ((volUnit U₀ hU₀ Vg ((hU.mono hVU).conj g⁻¹) : R) *
                ((volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K Vg)
                  (((hU.mono hVU).conj g⁻¹).comap_closed hK))⁻¹ : Rˣ))) := by rw [hvolVg]; ring
        _ = (algModularChar U₀ hU₀ g : R) * ((((η g)⁻¹ : Rˣ) : R) * (volUnit U₀ hU₀ U hU : R) *
              ((volUnit (resClosedOpen K U₀) (hU₀.comap_closed hK) (resClosedOpen K Ug)
                ((hU.conj g⁻¹).comap_closed hK))⁻¹ : Rˣ)) := by rw [hvr, hvolUg]; ring

private theorem frobBwdAt_eq (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} {τ : Representation A K V}
    (ℓ : IntertwiningMap τ
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (resClosedOpen K U₀) (hU₀.comap_closed hK) * η.comp K.subtype))
        (trivial A K W)))
    {U₁ U₂ : OpenSubgroup H} (hU₁ : U₁.IsProOrderInvertible R) (hU₂ : U₂.IsProOrderInvertible R)
    (hU₁η : ∀ u ∈ U₁, η u = 1) (hU₂η : ∀ u ∈ U₂, η u = 1) (F : compactSmoothIndSubmodule K τ)
    (hRU₁ : ∀ u ∈ U₁, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g)
    (hRU₂ : ∀ u ∈ U₂, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g) :
    frobBwdAt U₀ hU₀ hK ℓ U₁ hU₁ hU₁η F hRU₁ = frobBwdAt U₀ hU₀ hK ℓ U₂ hU₂ hU₂η F hRU₂ :=
  normalCore_chain
    (P := fun U ↦ U.IsProOrderInvertible R ∧ (∀ u ∈ U, η u = 1) ∧
      ∀ u ∈ U, ∀ g : H, (F : H → V) (g * u) = (F : H → V) g)
    (fun U h ↦ frobBwdAt U₀ hU₀ hK ℓ U h.1 h.2.1 F h.2.2)
    (fun h hVU ↦ ⟨h.1.mono hVU, fun u hu ↦ h.2.1 u (hVU hu), fun u hu g ↦ h.2.2 u (hVU hu) g⟩)
    (fun h ↦ h.1.isCompact)
    (fun h hVU hN ↦ frobBwdAt_eq_of_normal U₀ hU₀ hK ℓ h.1 h.2.1 hVU hN F h.2.2)
    ⟨hU₁, hU₁η, hRU₁⟩ ⟨hU₂, hU₂η, hRU₂⟩

end ClosedFrobeniusHelpers

section ClosedFrobeniusMain

variable {R A H V : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  [AddCommGroup V] [Module A V]

/-- General degree-0 Frobenius reciprocity for compact smooth induction from a closed subgroup
`K ≤ H` (without assuming `H` unimodular):
`Hom_H(c-Ind_K^H τ, W ⊗ δ_H η) ≃ₗ[A] Hom_K(τ, W ⊗ δ_K η|_K)`. -/
noncomputable def compactSmoothIndClosedFrobeniusEquivMod (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) {K : Subgroup H} (hK : IsClosed (K : Set H))
    {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H)) (W : Type*) [AddCommGroup W] [Module A W]
    {τ : Representation A K V} (hτ : τ.IsSmooth) :
    IntertwiningMap (compactSmoothInd K τ)
        (charTwist ((Units.map (algebraMap R A : R →* A)).comp (algModularChar U₀ hU₀ * η))
          (trivial A H W)) ≃ₗ[A]
      IntertwiningMap τ
        (charTwist ((Units.map (algebraMap R A : R →* A)).comp
          (algModularChar (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK) *
            η.comp K.subtype)) (trivial A K W)) :=
  let U₀K := resClosedOpen K U₀
  let hU₀K := hU₀.comap_closed hK
  let fwd : IntertwiningMap (compactSmoothInd K τ) _ → IntertwiningMap τ _ := fun Λ ↦
    { toLinearMap :=
        { toFun := fun v ↦
            let ex := exists_good_openSubgroup_of_smooth U₀ hτ hη v
            frobFwdAt U₀ hU₀ hK Λ v ex.choose (hU₀.mono ex.choose_spec.1) ex.choose_spec.2.2
          map_add' := fun v₁ v₂ ↦ by
            set ex₁ := exists_good_openSubgroup_of_smooth U₀ hτ hη v₁
            set ex₂ := exists_good_openSubgroup_of_smooth U₀ hτ hη v₂
            set ex₁₂ := exists_good_openSubgroup_of_smooth U₀ hτ hη (v₁ + v₂)
            set U : OpenSubgroup H := ex₁.choose ⊓ ex₂.choose
            have hU : U.IsProOrderInvertible R := hU₀.mono (inf_le_left.trans ex₁.choose_spec.1)
            have hUη : ∀ u ∈ U, η u = 1 := fun u hu ↦ ex₁.choose_spec.2.1 u hu.1
            have hv₁ : ∀ k : K, (k : H) ∈ U → τ k v₁ = v₁ := fun k hk ↦ ex₁.choose_spec.2.2 k hk.1
            have hv₂ : ∀ k : K, (k : H) ∈ U → τ k v₂ = v₂ := fun k hk ↦ ex₂.choose_spec.2.2 k hk.2
            have hv₁₂ : ∀ k : K, (k : H) ∈ U → τ k (v₁ + v₂) = v₁ + v₂ := fun k hk ↦ by
              rw [map_add, hv₁ k hk, hv₂ k hk]
            change frobFwdAt U₀ hU₀ hK Λ (v₁ + v₂) ex₁₂.choose _ ex₁₂.choose_spec.2.2 =
              frobFwdAt U₀ hU₀ hK Λ v₁ ex₁.choose _ ex₁.choose_spec.2.2 +
              frobFwdAt U₀ hU₀ hK Λ v₂ ex₂.choose _ ex₂.choose_spec.2.2
            rw [frobFwdAt_eq U₀ hU₀ hK Λ (v₁ + v₂) _ hU ex₁₂.choose_spec.2.1 hUη _ hv₁₂,
              frobFwdAt_eq U₀ hU₀ hK Λ v₁ _ hU ex₁.choose_spec.2.1 hUη _ hv₁,
              frobFwdAt_eq U₀ hU₀ hK Λ v₂ _ hU ex₂.choose_spec.2.1 hUη _ hv₂]
            dsimp only [frobFwdAt]
            rw [compactSmoothIndSection_add K τ U hU.isCompact hv₁ hv₂, map_add, smul_add]
          map_smul' := fun a v ↦ by
            set ex := exists_good_openSubgroup_of_smooth U₀ hτ hη v
            set exa := exists_good_openSubgroup_of_smooth U₀ hτ hη (a • v)
            have hU : ex.choose.IsProOrderInvertible R := hU₀.mono ex.choose_spec.1
            have hva : ∀ k : K, (k : H) ∈ ex.choose → τ k (a • v) = a • v := fun k hk ↦ by
              rw [map_smul, ex.choose_spec.2.2 k hk]
            change frobFwdAt U₀ hU₀ hK Λ (a • v) exa.choose _ exa.choose_spec.2.2 =
              a • frobFwdAt U₀ hU₀ hK Λ v ex.choose _ ex.choose_spec.2.2
            rw [frobFwdAt_eq U₀ hU₀ hK Λ (a • v) _ hU exa.choose_spec.2.1 ex.choose_spec.2.1 _ hva]
            dsimp only [frobFwdAt]
            rw [compactSmoothIndSection_smul K τ a ex.choose hU.isCompact ex.choose_spec.2.2,
              map_smul, smul_comm] }
      isIntertwining' := fun k₀ ↦ LinearMap.ext fun v ↦ by
        set ex := exists_good_openSubgroup_of_smooth U₀ hτ hη (τ k₀ v)
        set exv := exists_good_openSubgroup_of_smooth U₀ hτ hη v
        set U : OpenSubgroup H := ex.choose
        have hU : U.IsProOrderInvertible R := hU₀.mono ex.choose_spec.1
        set U' := U.comap (MulAut.conj (k₀ : H) : H →* H) (IsTopologicalGroup.continuous_conj _)
        have hU' : U'.IsProOrderInvertible R := hU.conj (k₀ : H)
        have hv' : ∀ k : K, (k : H) ∈ U' → τ k v = v := fun k hk ↦ by
          have h2 : τ k₀ (τ k v) = τ k₀ v := by
            simpa [map_mul] using ex.choose_spec.2.2 (k₀ * k * k₀⁻¹) ((mem_comap_conj U _ _).mp hk)
          simpa [← mul_apply_eq_comp, ← map_mul] using congrArg (τ k₀⁻¹) h2
        simp only [LinearMap.comp_apply, charTwist_apply_apply, MonoidHom.comp_apply,
          MonoidHom.mul_apply, Subgroup.coe_subtype, Units.coe_map, Units.val_mul, trivial_apply]
        change frobFwdAt U₀ hU₀ hK Λ (τ k₀ v) U hU ex.choose_spec.2.2 =
          algebraMap R A ((algModularChar U₀K hU₀K k₀ : R) * (η (k₀ : H) : R)) •
            frobFwdAt U₀ hU₀ hK Λ v exv.choose _ exv.choose_spec.2.2
        rw [frobFwdAt_eq U₀ hU₀ hK Λ v _ hU' exv.choose_spec.2.1
          (fun _ hu ↦ conj_ker_eta ex.choose_spec.2.1 (k₀ : H) hu) _ hv']
        dsimp only [frobFwdAt]
        rw [compactSmoothIndSection_map_k K τ k₀ v U hU.isCompact ex.choose_spec.2.2,
          IntertwiningMap.isIntertwining _ _ Λ]
        simp only [charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply, trivial_apply]
        change _ • algebraMap R A ((algModularChar U₀ hU₀ (k₀ : H) : R) * (η (k₀ : H) : R)) • _ = _
        rw [smul_smul, smul_smul, ← map_mul, ← map_mul]
        congr 2
        have hH := algModularChar_mul_algHaarVol_conj U₀ hU₀ (k₀ : H) U hU.isCompact hU'.isCompact
        have hU'K_eq : resClosedOpen K U' =
            (resClosedOpen K U).comap (MulAut.conj k₀ : K →* K)
              (IsTopologicalGroup.continuous_conj k₀) := by
          ext x; exact (mem_comap_conj U (k₀ : H) x.1).trans
            (mem_comap_conj (resClosedOpen K U) k₀ x).symm
        have hK_mod : (algModularChar U₀K hU₀K k₀ : R) *
            (volUnit U₀K hU₀K _ (hU'.comap_closed hK) : R) =
            (volUnit U₀K hU₀K _ (hU.comap_closed hK) : R) := by
          rw [volUnit_val, volUnit_val]
          simpa only [hU'K_eq] using algModularChar_mul_algHaarVol_conj U₀K hU₀K k₀
            (resClosedOpen K U) (hU.comap_closed hK).isCompact
            ((hU.comap_closed hK).conj k₀).isCompact
        refine (Units.isUnit (volUnit U₀ hU₀ U hU)).mul_right_cancel
          ((Units.isUnit (volUnit U₀ hU₀ U' hU')).mul_right_cancel ?_)
        rw [← volUnit_val U₀ hU₀ U hU, ← volUnit_val U₀ hU₀ U' hU'] at hH
        calc ((volUnit U₀K hU₀K _ (hU.comap_closed hK) : R) * ((volUnit U₀ hU₀ U hU)⁻¹ : Rˣ)) *
              ((algModularChar U₀ hU₀ (k₀ : H) : R) * (η (k₀ : H) : R)) *
              (volUnit U₀ hU₀ U hU : R) * (volUnit U₀ hU₀ U' hU' : R)
            = (volUnit U₀K hU₀K _ (hU.comap_closed hK) : R) *
                ((algModularChar U₀ hU₀ (k₀ : H) : R) * (volUnit U₀ hU₀ U' hU' : R)) *
                (η (k₀ : H) : R) := by
                  linear_combination (volUnit U₀K hU₀K _ (hU.comap_closed hK) : R) *
                    ((algModularChar U₀ hU₀ (k₀ : H) : R) * (η (k₀ : H) : R)) *
                    (volUnit U₀ hU₀ U' hU' : R) * unit_inv_mul_val (volUnit U₀ hU₀ U hU)
          _ = ((algModularChar U₀K hU₀K k₀ : R) * (η (k₀ : H) : R)) *
                ((volUnit U₀K hU₀K _ (hU'.comap_closed hK) : R) *
                  ((volUnit U₀ hU₀ U' hU')⁻¹ : Rˣ)) *
                (volUnit U₀ hU₀ U hU : R) * (volUnit U₀ hU₀ U' hU' : R) := by
                  rw [hH, ← hK_mod]
                  linear_combination -(algModularChar U₀K hU₀K k₀ : R) * (η (k₀ : H) : R) *
                    (volUnit U₀K hU₀K _ (hU'.comap_closed hK) : R) * (volUnit U₀ hU₀ U hU : R) *
                    unit_inv_mul_val (volUnit U₀ hU₀ U' hU') }
  let bwd : IntertwiningMap τ _ → IntertwiningMap (compactSmoothInd K τ) _ := fun ℓ ↦
    { toLinearMap :=
        { toFun := fun F ↦
            let ex := exists_good_openSubgroup_of_mem U₀ hη F
            frobBwdAt U₀ hU₀ hK ℓ ex.choose (hU₀.mono ex.choose_spec.1) ex.choose_spec.2.1 F
              ex.choose_spec.2.2
          map_add' := fun F₁ F₂ ↦ by
            set ex₁ := exists_good_openSubgroup_of_mem U₀ hη F₁
            set ex₂ := exists_good_openSubgroup_of_mem U₀ hη F₂
            set ex₁₂ := exists_good_openSubgroup_of_mem U₀ hη (F₁ + F₂)
            set U : OpenSubgroup H := ex₁.choose ⊓ ex₂.choose
            have hU : U.IsProOrderInvertible R := hU₀.mono (inf_le_left.trans ex₁.choose_spec.1)
            have hUη : ∀ u ∈ U, η u = 1 := fun u hu ↦ ex₁.choose_spec.2.1 u hu.1
            have hR₁ : ∀ u ∈ U, ∀ g, (F₁ : H → V) (g * u) = (F₁ : H → V) g :=
              fun u hu g ↦ ex₁.choose_spec.2.2 u hu.1 g
            have hR₂ : ∀ u ∈ U, ∀ g, (F₂ : H → V) (g * u) = (F₂ : H → V) g :=
              fun u hu g ↦ ex₂.choose_spec.2.2 u hu.2 g
            have hR₁₂ : ∀ u ∈ U, ∀ g, ((F₁ + F₂ : compactSmoothIndSubmodule K τ) : H → V) (g * u) =
                ((F₁ + F₂ : compactSmoothIndSubmodule K τ) : H → V) g := fun u hu g ↦ by
              change (F₁ : H → V) (g * u) + (F₂ : H → V) (g * u) = (F₁ : H → V) g + (F₂ : H → V) g
              rw [hR₁ u hu g, hR₂ u hu g]
            change frobBwdAt U₀ hU₀ hK ℓ ex₁₂.choose _ ex₁₂.choose_spec.2.1 (F₁ + F₂) _ =
              frobBwdAt U₀ hU₀ hK ℓ ex₁.choose _ ex₁.choose_spec.2.1 F₁ _ +
              frobBwdAt U₀ hU₀ hK ℓ ex₂.choose _ ex₂.choose_spec.2.1 F₂ _
            rw [frobBwdAt_eq U₀ hU₀ hK ℓ _ hU ex₁₂.choose_spec.2.1 hUη (F₁ + F₂) _ hR₁₂,
              frobBwdAt_eq U₀ hU₀ hK ℓ _ hU ex₁.choose_spec.2.1 hUη F₁ _ hR₁,
              frobBwdAt_eq U₀ hU₀ hK ℓ _ hU ex₂.choose_spec.2.1 hUη F₂ _ hR₂]
            dsimp only [frobBwdAt]
            have hpt : ∀ q, frobBwdSummand U₀ hU₀ hK ℓ U hU hUη (F₁ + F₂) hR₁₂ q =
                frobBwdSummand U₀ hU₀ hK ℓ U hU hUη F₁ hR₁ q +
                frobBwdSummand U₀ hU₀ hK ℓ U hU hUη F₂ hR₂ q := fun q ↦
              Quotient.inductionOn q fun g ↦ by
                change _ • ℓ ((F₁ : H → V) g + (F₂ : H → V) g) = _ • ℓ ((F₁ : H → V) g) +
                  _ • ℓ ((F₂ : H → V) g)
                rw [map_add, smul_add]
            simp_rw [hpt]
            exact finsum_add_distrib (hasFiniteSupport_frobBwdSummand U₀ hU₀ hK ℓ U hU hUη F₁ hR₁)
              (hasFiniteSupport_frobBwdSummand U₀ hU₀ hK ℓ U hU hUη F₂ hR₂)
          map_smul' := fun a F ↦ by
            set ex := exists_good_openSubgroup_of_mem U₀ hη F
            set exa := exists_good_openSubgroup_of_mem U₀ hη (a • F)
            have hU : ex.choose.IsProOrderInvertible R := hU₀.mono ex.choose_spec.1
            have hRa : ∀ u ∈ ex.choose, ∀ g,
                ((a • F : compactSmoothIndSubmodule K τ) : H → V) (g * u) =
                ((a • F : compactSmoothIndSubmodule K τ) : H → V) g := fun u hu g ↦ by
              change a • (F : H → V) (g * u) = a • (F : H → V) g; rw [ex.choose_spec.2.2 u hu g]
            change frobBwdAt U₀ hU₀ hK ℓ exa.choose _ exa.choose_spec.2.1 (a • F) _ =
              a • frobBwdAt U₀ hU₀ hK ℓ ex.choose _ ex.choose_spec.2.1 F _
            rw [frobBwdAt_eq U₀ hU₀ hK ℓ _ hU exa.choose_spec.2.1 ex.choose_spec.2.1 (a • F) _ hRa]
            dsimp only [frobBwdAt]
            have hpt : ∀ q,
                frobBwdSummand U₀ hU₀ hK ℓ ex.choose hU ex.choose_spec.2.1 (a • F) hRa q =
                  a • frobBwdSummand U₀ hU₀ hK ℓ ex.choose hU ex.choose_spec.2.1 F
                    ex.choose_spec.2.2 q := fun q ↦
              Quotient.inductionOn q fun g ↦ by
                change _ • ℓ (a • (F : H → V) g) = a • (_ • ℓ ((F : H → V) g))
                rw [map_smul, smul_comm]
            simp_rw [hpt]
            exact (smul_finsum' a (hasFiniteSupport_frobBwdSummand U₀ hU₀ hK ℓ _ _ _ F _)).symm }
      isIntertwining' := fun x ↦ LinearMap.ext fun F ↦ by
        set ex := exists_good_openSubgroup_of_mem U₀ hη F
        set exx := exists_good_openSubgroup_of_mem U₀ hη (compactSmoothInd K τ x F)
        have hU : ex.choose.IsProOrderInvertible R := hU₀.mono ex.choose_spec.1
        simp only [LinearMap.comp_apply, charTwist_apply_apply, MonoidHom.comp_apply,
          MonoidHom.mul_apply, trivial_apply]
        change frobBwdAt U₀ hU₀ hK ℓ exx.choose _ exx.choose_spec.2.1 (compactSmoothInd K τ x F) _ =
          algebraMap R A ((algModularChar U₀ hU₀ x : R) * (η x : R)) •
            frobBwdAt U₀ hU₀ hK ℓ ex.choose hU ex.choose_spec.2.1 F ex.choose_spec.2.2
        rw [← frobBwdAt_rightTranslate U₀ hU₀ hK ℓ ex.choose hU ex.choose_spec.2.1 F
          ex.choose_spec.2.2 x]
        exact frobBwdAt_eq U₀ hU₀ hK ℓ (hU₀.mono exx.choose_spec.1) (hU.conj x⁻¹)
          exx.choose_spec.2.1 _ _ exx.choose_spec.2.2 _ }
  { toFun := fwd
    map_add' := fun _ _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ smul_add _ _ _)
    map_smul' := fun _ _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ smul_comm _ _ _)
    invFun := bwd
    left_inv := fun Λ ↦ IntertwiningMap.ext (LinearMap.ext fun F ↦ by
      set ex := exists_good_openSubgroup_of_mem U₀ hη F
      set U : OpenSubgroup H := ex.choose
      have hU : U.IsProOrderInvertible R := hU₀.mono ex.choose_spec.1
      have hUη := ex.choose_spec.2.1
      have hRU := ex.choose_spec.2.2
      change frobBwdAt U₀ hU₀ hK (fwd Λ) U hU hUη F hRU = Λ F
      have hfix : ∀ (q : Quotient (doubleCosetSetoid K U)) (k : K),
          (k : H) ∈ conjInvOpen U (Quotient.out q) →
          τ k ((F : H → V) (Quotient.out q)) = (F : H → V) (Quotient.out q) := fun q k hk ↦ by
        rw [← compactSmoothIndSubmodule_apply_mul_left F k (Quotient.out q),
          show (k : H) * Quotient.out q = Quotient.out q * ((Quotient.out q)⁻¹ * (k : H) *
            Quotient.out q) by group, hRU _ ((mem_comap_conj_inv U _ _).mp hk)]
      have hdecomp := compactSmoothInd_eq_finsum_doubleCoset K U hU.isCompact F hRU
        (s := Quotient.out) Quotient.out_eq
      have hfin := hasFiniteSupport_doubleCoset_section K U hU.isCompact F Quotient.out_eq hfix
      have hΛsum : Λ F = ∑ᶠ q : Quotient (doubleCosetSetoid K U),
          Λ (compactSmoothInd K τ (Quotient.out q)⁻¹
            (compactSmoothIndSection K τ ((F : H → V) (Quotient.out q))
              (conjInvOpen U (Quotient.out q))
              (isCompact_comap_conj hU.isCompact (Quotient.out q)⁻¹) (hfix q))) :=
        (congrArg Λ hdecomp).trans (Λ.toLinearMap.toAddMonoidHom.map_finsum hfin)
      rw [hΛsum]; dsimp only [frobBwdAt]
      refine finsum_congr fun q ↦ ?_
      set hq := Quotient.out q
      set Uq := conjInvOpen U hq
      conv_lhs => rw [← Quotient.out_eq q]
      dsimp only [frobBwdSummand, Quotient.lift_mk]
      have hex_hq := exists_good_openSubgroup_of_smooth U₀ hτ hη ((F : H → V) hq)
      have hfwd_eq : fwd Λ ((F : H → V) hq) =
          frobFwdAt U₀ hU₀ hK Λ ((F : H → V) hq) Uq (hU.conj hq⁻¹) (hfix q) :=
        frobFwdAt_eq U₀ hU₀ hK Λ ((F : H → V) hq) (hU₀.mono hex_hq.choose_spec.1) (hU.conj hq⁻¹)
          hex_hq.choose_spec.2.1 (fun _ hu ↦ conj_ker_eta hUη hq⁻¹ hu) hex_hq.choose_spec.2.2
          (hfix q)
      have hfwd_val : frobFwdAt U₀ hU₀ hK Λ ((F : H → V) hq) Uq (hU.conj hq⁻¹) (hfix q) =
          algebraMap R A ((volUnit U₀K hU₀K (resClosedOpen K Uq)
              ((hU.conj hq⁻¹).comap_closed hK) : R) * ((volUnit U₀ hU₀ Uq (hU.conj hq⁻¹))⁻¹ : Rˣ)) •
            Λ (compactSmoothIndSection K τ ((F : H → V) hq) Uq
              (isCompact_comap_conj hU.isCompact hq⁻¹) (hfix q)) := rfl
      rw [hfwd_eq, hfwd_val, IntertwiningMap.isIntertwining _ _ Λ]
      have hrhs : charTwist ((Units.map (algebraMap R A : R →* A)).comp (algModularChar U₀ hU₀ * η))
          (trivial A H W) hq⁻¹
          (Λ (compactSmoothIndSection K τ ((F : H → V) hq) Uq
            (isCompact_comap_conj hU.isCompact hq⁻¹) (hfix q))) =
        algebraMap R A ((((algModularChar U₀ hU₀ hq)⁻¹ : Rˣ) : R) * (((η hq)⁻¹ : Rˣ) : R)) •
          Λ (compactSmoothIndSection K τ ((F : H → V) hq) Uq
            (isCompact_comap_conj hU.isCompact hq⁻¹) (hfix q)) := by
        rw [charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply, map_inv, map_inv,
          trivial_apply]; rfl
      rw [hrhs, smul_smul, ← map_mul]
      refine congrArg (fun a : A ↦ a • Λ (compactSmoothIndSection K τ ((F : H → V) hq) Uq
        (isCompact_comap_conj hU.isCompact hq⁻¹) (hfix q))) (congrArg (algebraMap R A) ?_)
      have hvolUq : (volUnit U₀ hU₀ Uq (hU.conj hq⁻¹) : R) =
          (algModularChar U₀ hU₀ hq : R) * (volUnit U₀ hU₀ U hU : R) :=
        (volUnit_val U₀ hU₀ Uq _).trans ((algHaarVol_conj_inv U₀ hU₀ hq U hU.isCompact
          (hU.conj hq⁻¹).isCompact).trans (congrArg _ (volUnit_val U₀ hU₀ U hU).symm))
      refine (Units.isUnit (algModularChar U₀ hU₀ hq)).mul_right_cancel ?_
      calc ((((η hq)⁻¹ : Rˣ) : R) * (volUnit U₀ hU₀ U hU : R) *
            ((volUnit U₀K hU₀K _ ((hU.conj hq⁻¹).comap_closed hK))⁻¹ : Rˣ)) *
            ((volUnit U₀K hU₀K _ ((hU.conj hq⁻¹).comap_closed hK) : R) *
              ((volUnit U₀ hU₀ Uq (hU.conj hq⁻¹))⁻¹ : Rˣ)) * (algModularChar U₀ hU₀ hq : R)
          = (((η hq)⁻¹ : Rˣ) : R) * ((volUnit U₀ hU₀ Uq (hU.conj hq⁻¹))⁻¹ : Rˣ) *
              ((algModularChar U₀ hU₀ hq : R) * (volUnit U₀ hU₀ U hU : R)) := by
                linear_combination (((η hq)⁻¹ : Rˣ) : R) * (volUnit U₀ hU₀ U hU : R) *
                  ((volUnit U₀ hU₀ Uq (hU.conj hq⁻¹))⁻¹ : Rˣ) * (algModularChar U₀ hU₀ hq : R) *
                  unit_inv_mul_val (volUnit U₀K hU₀K _ ((hU.conj hq⁻¹).comap_closed hK))
        _ = (((η hq)⁻¹ : Rˣ) : R) := by rw [← hvolUq, mul_assoc, unit_inv_mul_val, mul_one]
        _ = (((algModularChar U₀ hU₀ hq)⁻¹ : Rˣ) * (((η hq)⁻¹ : Rˣ) : R)) *
              (algModularChar U₀ hU₀ hq : R) := by
                linear_combination
                  -(((η hq)⁻¹ : Rˣ) : R) * unit_inv_mul_val (algModularChar U₀ hU₀ hq))
    right_inv := fun ℓ ↦ IntertwiningMap.ext (LinearMap.ext fun v ↦ by
      set ex := exists_good_openSubgroup_of_smooth U₀ hτ hη v
      set U : OpenSubgroup H := ex.choose
      have hU : U.IsProOrderInvertible R := hU₀.mono ex.choose_spec.1
      change frobFwdAt U₀ hU₀ hK (bwd ℓ) v U hU ex.choose_spec.2.2 = ℓ v; dsimp only [frobFwdAt]
      set Fsec := compactSmoothIndSection K τ v U hU.isCompact ex.choose_spec.2.2
      set exF := exists_good_openSubgroup_of_mem U₀ hη Fsec
      have hRU : ∀ u ∈ U, ∀ g, (Fsec : H → V) (g * u) = _ :=
        fun _ hu g ↦ compactSmoothIndSection_rightInv K τ v U hU.isCompact _ hu g
      have hbwd : bwd ℓ Fsec = frobBwdAt U₀ hU₀ hK ℓ U hU ex.choose_spec.2.1 Fsec hRU :=
        frobBwdAt_eq U₀ hU₀ hK ℓ (hU₀.mono exF.choose_spec.1) hU exF.choose_spec.2.1
          ex.choose_spec.2.1 Fsec exF.choose_spec.2.2 hRU
      rw [hbwd, frobBwdAt_section U₀ hU₀ hK ℓ v U hU ex.choose_spec.2.1 ex.choose_spec.2.2,
        smul_smul, ← map_mul]
      have h1 : ((volUnit U₀K hU₀K (resClosedOpen K U) (hU.comap_closed hK) : R) *
          ((volUnit U₀ hU₀ U hU)⁻¹ : Rˣ)) * ((volUnit U₀ hU₀ U hU : R) *
          ((volUnit U₀K hU₀K (resClosedOpen K U) (hU.comap_closed hK))⁻¹ : Rˣ)) = 1 := by
        linear_combination ((volUnit U₀ hU₀ U hU)⁻¹ : Rˣ) * (volUnit U₀ hU₀ U hU : R) *
          unit_mul_inv_val (volUnit U₀K hU₀K _ (hU.comap_closed hK)) +
          unit_inv_mul_val (volUnit U₀ hU₀ U hU)
      rw [h1, map_one, one_smul]) }

/-- Evaluation of `compactSmoothIndClosedFrobeniusEquivMod` on `v : V` using any good `U`. -/
theorem compactSmoothIndClosedFrobeniusEquivMod_apply (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) {K : Subgroup H} (hK : IsClosed (K : Set H))
    {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H)) (W : Type*) [AddCommGroup W] [Module A W]
    {τ : Representation A K V} (hτ : τ.IsSmooth)
    (Λ : IntertwiningMap (compactSmoothInd K τ)
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp (algModularChar U₀ hU₀ * η))
        (trivial A H W)))
    (v : V) (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W hτ Λ v =
      algebraMap R A
        ((algHaarVol (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK)
            (U.comap K.subtype continuous_subtype_val) (hU.comap_closed hK).isCompact) *
          (((algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ U hU).unit⁻¹ : Rˣ) : R)) •
        Λ (compactSmoothIndSection K τ v U hU.isCompact hv) := by
  let ex := exists_good_openSubgroup_of_smooth U₀ hτ hη v
  change frobFwdAt U₀ hU₀ hK Λ v ex.choose (hU₀.mono ex.choose_spec.1) ex.choose_spec.2.2 = _
  rw [frobFwdAt_eq U₀ hU₀ hK Λ v (hU₀.mono ex.choose_spec.1) hU ex.choose_spec.2.1 hUη
    ex.choose_spec.2.2 hv]; dsimp only [frobFwdAt]; rw [volUnit_val]; rfl

/-- Evaluation of `(compactSmoothIndClosedFrobeniusEquivMod ...).symm` on `F_{v, U}`. -/
theorem compactSmoothIndClosedFrobeniusEquivMod_symm_apply_section (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) {K : Subgroup H} (hK : IsClosed (K : Set H))
    {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H)) (W : Type*) [AddCommGroup W] [Module A W]
    {τ : Representation A K V} (hτ : τ.IsSmooth)
    (ℓ : IntertwiningMap τ (charTwist ((Units.map (algebraMap R A : R →* A)).comp
      (algModularChar (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK) *
        η.comp K.subtype)) (trivial A K W)))
    (v : V) (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    (compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W hτ).symm ℓ
        (compactSmoothIndSection K τ v U hU.isCompact hv) =
      algebraMap R A ((algHaarVol U₀ hU₀ U hU.isCompact) *
        (((algHaarVol_isUnit_of_isProOrderInvertible
          (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK)
          (U.comap K.subtype continuous_subtype_val) (hU.comap_closed hK)).unit⁻¹ : Rˣ) : R)) •
        ℓ v := by
  let F := compactSmoothIndSection K τ v U hU.isCompact hv
  let ex := exists_good_openSubgroup_of_mem U₀ hη F
  have hRU : ∀ u ∈ U, ∀ g, (F : H → V) (g * u) = (F : H → V) g :=
    fun _ hu g ↦ compactSmoothIndSection_rightInv K τ v U hU.isCompact hv hu g
  change frobBwdAt U₀ hU₀ hK ℓ ex.choose (hU₀.mono ex.choose_spec.1) ex.choose_spec.2.1 F _ = _
  rw [frobBwdAt_eq U₀ hU₀ hK ℓ (hU₀.mono ex.choose_spec.1) hU ex.choose_spec.2.1 hUη F
    ex.choose_spec.2.2 hRU, frobBwdAt_section U₀ hU₀ hK ℓ v U hU hUη hv, volUnit_val]; rfl

private def intertwiningMapCongrRight {k G M N : Type*} [CommRing k] [Group G]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {ρ : Representation k G M} {σ₁ σ₂ : Representation k G N} (h : σ₁ = σ₂) :
    IntertwiningMap ρ σ₁ ≃ₗ[k] IntertwiningMap ρ σ₂ where
  toFun f := ⟨f.toLinearMap, fun g ↦ h ▸ f.isIntertwining' g⟩
  invFun f := ⟨f.toLinearMap, fun g ↦ h.symm ▸ f.isIntertwining' g⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Degree-0 Frobenius reciprocity for compact smooth induction from a closed subgroup `K ≤ H` of
an algebraically unimodular group `H`:
`Hom_H(c-Ind_K^H τ, W ⊗ η) ≃ₗ[A] Hom_K(τ, W ⊗ δ_K η|_K)`. -/
noncomputable def compactSmoothIndClosedFrobeniusEquiv (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) (hunim : IsAlgUnimodular U₀ hU₀)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
    (W : Type*) [AddCommGroup W] [Module A W] {τ : Representation A K V} (hτ : τ.IsSmooth) :
    IntertwiningMap (compactSmoothInd K τ)
        (charTwist ((Units.map (algebraMap R A : R →* A)).comp η) (trivial A H W)) ≃ₗ[A]
      IntertwiningMap τ (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK) *
          η.comp K.subtype)) (trivial A K W)) :=
  (intertwiningMapCongrRight (by
      have h1 : algModularChar U₀ hU₀ * η = η := MonoidHom.ext fun x ↦ by
        rw [MonoidHom.mul_apply, (isAlgUnimodular_iff U₀ hU₀).mp hunim, MonoidHom.one_apply,
          one_mul]
      rw [h1])).trans (compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W hτ)

/-- Evaluation of `compactSmoothIndClosedFrobeniusEquiv` on `v : V` using any good `U`. -/
theorem compactSmoothIndClosedFrobeniusEquiv_apply (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) (hunim : IsAlgUnimodular U₀ hU₀)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
    (W : Type*) [AddCommGroup W] [Module A W] {τ : Representation A K V} (hτ : τ.IsSmooth)
    (Λ : IntertwiningMap (compactSmoothInd K τ)
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp η) (trivial A H W)))
    (v : V) (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    compactSmoothIndClosedFrobeniusEquiv U₀ hU₀ hunim hK hη W hτ Λ v =
      algebraMap R A
        ((algHaarVol (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK)
            (U.comap K.subtype continuous_subtype_val) (hU.comap_closed hK).isCompact) *
          (((algHaarVol_isUnit_of_isProOrderInvertible U₀ hU₀ U hU).unit⁻¹ : Rˣ) : R)) •
        Λ (compactSmoothIndSection K τ v U hU.isCompact hv) :=
  compactSmoothIndClosedFrobeniusEquivMod_apply U₀ hU₀ hK hη W hτ _ v U hU hUη hv

/-- Evaluation of `(compactSmoothIndClosedFrobeniusEquiv ...).symm` on `F_{v, U}`. -/
theorem compactSmoothIndClosedFrobeniusEquiv_symm_apply_section (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) (hunim : IsAlgUnimodular U₀ hU₀)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
    (W : Type*) [AddCommGroup W] [Module A W] {τ : Representation A K V} (hτ : τ.IsSmooth)
    (ℓ : IntertwiningMap τ (charTwist ((Units.map (algebraMap R A : R →* A)).comp
      (algModularChar (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK) *
        η.comp K.subtype)) (trivial A K W)))
    (v : V) (U : OpenSubgroup H) (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (hv : ∀ k : K, (k : H) ∈ U → τ k v = v) :
    (compactSmoothIndClosedFrobeniusEquiv U₀ hU₀ hunim hK hη W hτ).symm ℓ
        (compactSmoothIndSection K τ v U hU.isCompact hv) =
      algebraMap R A ((algHaarVol U₀ hU₀ U hU.isCompact) *
        (((algHaarVol_isUnit_of_isProOrderInvertible
          (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK)
          (U.comap K.subtype continuous_subtype_val) (hU.comap_closed hK)).unit⁻¹ : Rˣ) : R)) •
        ℓ v :=
  compactSmoothIndClosedFrobeniusEquivMod_symm_apply_section U₀ hU₀ hK hη W hτ ℓ v U hU hUη hv

end ClosedFrobeniusMain

end Representation
