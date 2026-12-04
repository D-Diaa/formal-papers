module

public import PaperLib.GroupTheory.FixedSubgroup.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.Algebra.Group.Subgroup.Conjugates

import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.GroupTheory.Subgroup.NormalizedJoin

/-!
# Strong Fusion Control, Toral Normalizer Factorizations, and Extended-Weyl Descent

This module develops three pure-group-theoretic local-structure mechanisms for conjugacy
classification and normalizer/centralizer quotients:

1. **Strong fusion control (`Subgroup.StronglyControlsFusion`)**: `H ≤ G` strongly controls
   fusion if every conjugation between subsets of `H` by `g ∈ G` agrees pointwise on the source
   subset with conjugation by some `h ∈ H`. This equates `G`- and `H`-conjugacy inside `H`, gives a
   bijection between `H`-conjugacy classes of subgroups of `H` and `G`-conjugacy classes meeting
   `H`, splits `N_G(A) = C_G(A) ⊔ (N_G(A) ⊓ H)`, and pairs with `(N ⊓ H) ⧸ (K ⊓ H) ≃* N ⧸ K`.
2. **Toral normalizer factorization and Weyl quotients**: for commutative `T ≤ G`, `A ≤ T`, and
   `T ≤ C₀ ≤ C_G(A)` with `N_G(A) ≤ N_G(C₀)` acting transitively on `G`-conjugates of `T` in `C₀`,
   transporters between `B ≤ T` and `A` sending `T` into `C₀` factor into `C₀` and `N_G(T)`, giving
   `N_G(T)`-conjugacy, `N_G(A) = (N_G(A) ⊓ N_G(T)) ⊔ C₀`, and Weyl-group isomorphisms
   `N_G(A) ⧸ C_G(A) ≃* N_W(A) ⧸ C_W(A)`, `N_G(A) ⧸ C₀ ≃* N_W(A) ⧸ W(C₀)`, and
   `C_G(A) ⧸ C₀ ≃* C_W(A) ⧸ W(C₀)` in `W = N_G(T) ⧸ T`.
3. **Extended-Weyl fixed-subgroup quotients**: for `F : G →* G`, `A ≤ T ⊓ fixedSubgroup F`,
   `F`-invariant `C₀`, and `V ≤ N_G(T) ⊓ fixedSubgroup F` with `N_G(T) = T ⊔ V`, `F`-fixed
   normalizers and centralizers surject onto `N_G(A) ⧸ C₀` and `C_G(A) ⧸ C₀`, inducing `F`-fixed
   quotient isomorphisms and forcing `QuotientGroup.descendEnd` on `N_G(A) ⧸ C₀` to be `id`.

## Main declarations

- `Subgroup.StronglyControlsFusion`, `Subgroup.StronglyControlsFusion.exists_conj_eq_of_map_le`,
  `Subgroup.StronglyControlsFusion.exists_mem_conj_eq_iff`,
  `Subgroup.StronglyControlsFusion.exists_conj_subgroupOf_eq_iff`,
  `Subgroup.subgroupsConjEquivSubconjugateClasses`,
  `Subgroup.normalizer_eq_centralizer_sup_of_stronglyControlsFusion`,
  `QuotientGroup.infQuotientMulEquivOfCosetRep`.
- `Subgroup.exists_mem_normalizer_mul_mem_of_map_conj_eq`,
  `Subgroup.exists_mul_mem_normalizer_of_map_conj_inv_eq`,
  `Subgroup.exists_mul_mem_normalizer_of_mem_normalizer`,
  `Subgroup.exists_mem_normalizer_map_conj_eq_of_toral`,
  `Subgroup.normalizer_eq_inf_normalizer_sup_of_toral`, `Subgroup.weylSubgroup`,
  `Subgroup.weylNormalizer`, `Subgroup.weylCentralizer`,
  `QuotientGroup.toralQuotientEquivWeylSubgroup`,
  `QuotientGroup.normalizerQuotientCentralizerEquivWeyl`,
  `QuotientGroup.normalizerQuotientBaseEquivWeyl`,
  `QuotientGroup.centralizerQuotientBaseEquivWeyl`.
- `Subgroup.surjective_quotientMk_normalizer_inf_fixedSubgroup`,
  `QuotientGroup.normalizerInfFixedSubgroupQuotientMulEquiv`,
  `Subgroup.surjective_quotientMk_centralizer_inf_fixedSubgroup`,
  `QuotientGroup.centralizerInfFixedSubgroupQuotientMulEquiv`,
  `QuotientGroup.descendEnd_normalizer_eq_id`.
- `Subgroup.stronglyControlsFusion_top`, `Subgroup.stronglyControlsFusion_center`,
  `Subgroup.stronglyControlsFusion_inl_range`,
  `Subgroup.stronglyControlsFusion_inl_perm_fin_three_witness`,
  `Subgroup.not_stronglyControlsFusion_alternatingGroup_fin_three`,
  `Subgroup.permFinThree_toral_extendedWeyl_witness`.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Strong Fusion Control and Coset-Meeting Quotients -/

namespace Subgroup

section StrongFusionControl

variable {G : Type*} [Group G]

/-- A subgroup `H ≤ G` strongly controls fusion in `G` if whenever right conjugation by `g : G`
carries `U ⊆ H` onto `V ⊆ H`, some `h ∈ H` induces the same pointwise conjugation map on `U`. -/
def StronglyControlsFusion (H : Subgroup G) : Prop :=
  ∀ (U V : Set G), U ⊆ H → V ⊆ H → ∀ g : G,
    (fun u ↦ g⁻¹ * u * g) '' U = V → ∃ h ∈ H, ∀ u ∈ U, g⁻¹ * u * g = h⁻¹ * u * h

/-- Explicit unfolding equation for `Subgroup.StronglyControlsFusion`. -/
theorem stronglyControlsFusion_def (H : Subgroup G) :
    H.StronglyControlsFusion =
      (∀ (U V : Set G), U ⊆ H → V ⊆ H → ∀ g : G,
        (fun u ↦ g⁻¹ * u * g) '' U = V → ∃ h ∈ H, ∀ u ∈ U, g⁻¹ * u * g = h⁻¹ * u * h) := rfl

/-- Logical equivalence characterization of `Subgroup.StronglyControlsFusion`. -/
@[simp, grind =]
theorem stronglyControlsFusion_iff {H : Subgroup G} :
    H.StronglyControlsFusion ↔
      ∀ (U V : Set G), U ⊆ H → V ⊆ H → ∀ g : G,
        (fun u ↦ g⁻¹ * u * g) '' U = V → ∃ h ∈ H, ∀ u ∈ U, g⁻¹ * u * g = h⁻¹ * u * h := Iff.rfl

/-- Left-conjugation characterization of `Subgroup.StronglyControlsFusion` (`u ↦ g * u * g⁻¹`). -/
theorem stronglyControlsFusion_iff_left_conj {H : Subgroup G} :
    H.StronglyControlsFusion ↔
      ∀ (U V : Set G), U ⊆ H → V ⊆ H → ∀ g : G,
        (fun u ↦ g * u * g⁻¹) '' U = V → ∃ h ∈ H, ∀ u ∈ U, g * u * g⁻¹ = h * u * h⁻¹ := by
  rw [stronglyControlsFusion_iff]
  refine ⟨fun hH U V hU hV g himg ↦ ?_, fun hH U V hU hV g himg ↦ ?_⟩
  · obtain ⟨h, hh, heq⟩ := hH U V hU hV g⁻¹ (by simpa only [inv_inv] using himg)
    exact ⟨h⁻¹, H.inv_mem hh, fun u hu ↦ by simpa only [inv_inv] using heq u hu⟩
  · obtain ⟨h, hh, heq⟩ := hH U V hU hV g⁻¹ (by simpa only [inv_inv] using himg)
    exact ⟨h⁻¹, H.inv_mem hh, fun u hu ↦ by simpa only [inv_inv] using heq u hu⟩

/-- If `H` strongly controls fusion in `G`, `A ≤ H`, and `g A g⁻¹ ≤ H`, then some `h ∈ H` acts on
`A` by left conjugation identically to `g`. -/
theorem StronglyControlsFusion.exists_conj_eq_of_map_le {H A : Subgroup G}
    (hH : H.StronglyControlsFusion) (hA : A ≤ H) {g : G}
    (hg : A.map (MulAut.conj g).toMonoidHom ≤ H) :
    ∃ h ∈ H, ∀ a ∈ A, g * a * g⁻¹ = h * a * h⁻¹ :=
  (stronglyControlsFusion_iff_left_conj.mp hH) (A : Set G)
    ((fun u ↦ g * u * g⁻¹) '' (A : Set G)) hA
    (by rintro _ ⟨a, ha, rfl⟩; exact hg ⟨a, ha, rfl⟩) g rfl

/-- Under strong fusion control for `H`, two subgroups `A, B ≤ H` are `G`-conjugate iff they are
`H`-conjugate via an ambient element `h ∈ H`. -/
theorem StronglyControlsFusion.exists_mem_conj_eq_iff {H A B : Subgroup G}
    (hH : H.StronglyControlsFusion) (hA : A ≤ H) (hB : B ≤ H) :
    (∃ g : G, A.map (MulAut.conj g).toMonoidHom = B) ↔
      ∃ h ∈ H, A.map (MulAut.conj h).toMonoidHom = B := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨h, _, hh⟩ ↦ ⟨h, hh⟩⟩
  obtain ⟨h, hhH, heq⟩ := hH.exists_conj_eq_of_map_le hA (hg.le.trans hB)
  refine ⟨h, hhH, ?_⟩
  rw [← hg]; ext x; simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, (heq a ha).trans hx⟩,
    fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, (heq a ha).symm.trans hx⟩⟩

private lemma map_subtype_conj_eq_map_conj (H : Subgroup G) (K : Subgroup ↥H) (h : ↥H) :
    (K.map (MulAut.conj h).toMonoidHom).map H.subtype =
      (K.map H.subtype).map (MulAut.conj (h : G)).toMonoidHom := by
  ext x; simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨(k : G), ⟨k, hk, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨h * k * h⁻¹, ⟨k, hk, rfl⟩, rfl⟩

/-- Under strong fusion control for `H`, two subgroups `A, B ≤ H` are `G`-conjugate iff their
pullbacks `A.subgroupOf H` and `B.subgroupOf H` are conjugate in `↥H`. -/
theorem StronglyControlsFusion.exists_conj_subgroupOf_eq_iff {H A B : Subgroup G}
    (hH : H.StronglyControlsFusion) (hA : A ≤ H) (hB : B ≤ H) :
    (∃ g : G, A.map (MulAut.conj g).toMonoidHom = B) ↔
      ∃ h : ↥H, (A.subgroupOf H).map (MulAut.conj h).toMonoidHom = B.subgroupOf H := by
  rw [hH.exists_mem_conj_eq_iff hA hB]
  refine ⟨fun ⟨h, hhH, heq⟩ ↦ ⟨⟨h, hhH⟩, map_injective H.subtype_injective ?_⟩,
    fun ⟨h, heq⟩ ↦ ⟨(h : G), h.2, ?_⟩⟩
  · rw [map_subtype_conj_eq_map_conj, subgroupOf_map_subtype, subgroupOf_map_subtype,
      inf_of_le_left hA, inf_of_le_left hB, heq]
  · have hmap := congrArg (map H.subtype) heq
    rwa [map_subtype_conj_eq_map_conj, subgroupOf_map_subtype, subgroupOf_map_subtype,
      inf_of_le_left hA, inf_of_le_left hB] at hmap

/-- Pushing a `ConjAct ↥H`-conjugacy class `[K]` of subgroups of `H` to `[K.map H.subtype]` in
the set of `ConjAct G`-conjugacy classes admitting a representative contained in `H`. -/
def subgroupsConjToSubconjugate (H : Subgroup G) :
    MulAction.orbitRel.Quotient (ConjAct ↥H) (Subgroup ↥H) →
      {ω : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G) // ∃ A ∈ ω.orbit, A ≤ H} :=
  Quotient.lift
    (fun K : Subgroup ↥H ↦
      ⟨(Quotient.mk'' (K.map H.subtype) : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)),
        K.map H.subtype, by rw [MulAction.orbitRel.Quotient.mem_orbit], map_subtype_le K⟩)
    fun K₁ K₂ hrel ↦ by
      apply Subtype.ext; apply Quotient.sound
      obtain ⟨h, rfl⟩ := (TauCeti.mem_orbit_conjAct_iff (G := ↥H)).mp hrel
      change (K₂.map (MulAut.conj h).toMonoidHom).map H.subtype ∈
        MulAction.orbit (ConjAct G) (K₂.map H.subtype)
      rw [map_subtype_conj_eq_map_conj, TauCeti.mem_orbit_conjAct_iff]
      exact ⟨(h : G), rfl⟩

/-- Canonical bijection between `H`-conjugacy classes of subgroups of `↥H` and `G`-conjugacy
classes of subgroups of `G` admitting a representative in `H` under strong fusion control. -/
noncomputable def subgroupsConjEquivSubconjugateClasses {H : Subgroup G}
    (hH : H.StronglyControlsFusion) :
    MulAction.orbitRel.Quotient (ConjAct ↥H) (Subgroup ↥H) ≃
      {ω : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G) // ∃ A ∈ ω.orbit, A ≤ H} :=
  Equiv.ofBijective (subgroupsConjToSubconjugate H) ⟨by
    intro q₁ q₂ heq
    induction q₁ using Quotient.inductionOn' with | h K₁ =>
    induction q₂ using Quotient.inductionOn' with | h K₂ =>
    have horb : K₁.map H.subtype ∈ MulAction.orbit (ConjAct G) (K₂.map H.subtype) :=
      Quotient.exact (congrArg Subtype.val heq)
    obtain ⟨h, hh⟩ := (hH.exists_conj_subgroupOf_eq_iff (map_subtype_le K₂)
      (map_subtype_le K₁)).mp ((TauCeti.mem_orbit_conjAct_iff (G := G)).mp horb)
    rw [← comap_subtype, ← comap_subtype, comap_map_eq_self_of_injective H.subtype_injective,
      comap_map_eq_self_of_injective H.subtype_injective] at hh
    exact Quotient.sound ((TauCeti.mem_orbit_conjAct_iff (G := ↥H)).mpr ⟨h, hh⟩),
    fun ⟨ω, A, hAω, hAH⟩ ↦ ⟨Quotient.mk'' (A.subgroupOf H), Subtype.ext <| by
      change (Quotient.mk'' ((A.subgroupOf H).map H.subtype) :
        MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) = ω
      rw [subgroupOf_map_subtype, inf_of_le_left hAH]
      exact MulAction.orbitRel.Quotient.mem_orbit.mp hAω⟩⟩

/-- Evaluating `Subgroup.subgroupsConjEquivSubconjugateClasses` on `[K]` gives
`[K.map H.subtype]`. -/
@[simp, grind =]
theorem coe_subgroupsConjEquivSubconjugateClasses_mk {H : Subgroup G}
    (hH : H.StronglyControlsFusion) (K : Subgroup ↥H) :
    ((subgroupsConjEquivSubconjugateClasses hH (Quotient.mk'' K) :
        {ω : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G) //
          ∃ A ∈ ω.orbit, A ≤ H}) :
      MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) =
        Quotient.mk'' (K.map H.subtype) := rfl

/-- Evaluating `(Subgroup.subgroupsConjEquivSubconjugateClasses hH).symm` on `[A]` for `A ≤ H`
recovers `[A.subgroupOf H]`. -/
@[simp]
theorem subgroupsConjEquivSubconjugateClasses_symm_mk {H A : Subgroup G}
    (hH : H.StronglyControlsFusion) (hA : A ≤ H)
    (hmem : ∃ B ∈ MulAction.orbitRel.Quotient.orbit
        (Quotient.mk'' A : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)), B ≤ H :=
      ⟨A, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl, hA⟩) :
    (subgroupsConjEquivSubconjugateClasses hH).symm ⟨Quotient.mk'' A, hmem⟩ =
      Quotient.mk'' (A.subgroupOf H) := by
  apply (subgroupsConjEquivSubconjugateClasses hH).injective; apply Subtype.ext
  rw [Equiv.apply_symm_apply, coe_subgroupsConjEquivSubconjugateClasses_mk,
    subgroupOf_map_subtype, inf_of_le_left hA]

/-- If `H` strongly controls fusion in `G` and `A ≤ H`, then
`N_G(A) = C_G(A) ⊔ (N_G(A) ⊓ H)`. -/
theorem normalizer_eq_centralizer_sup_of_stronglyControlsFusion {H A : Subgroup G}
    (hH : H.StronglyControlsFusion) (hA : A ≤ H) :
    normalizer (A : Set G) = centralizer (A : Set G) ⊔ (normalizer (A : Set G) ⊓ H) := by
  refine le_antisymm (fun g hg ↦ ?_)
    (sup_le (centralizer_le_normalizer (A : Set G)) inf_le_left)
  have hmap : A.map (MulAut.conj g).toMonoidHom = A := mem_normalizer_iff_map_conj_eq.mp hg
  obtain ⟨h, hhH, heq⟩ := hH.exists_conj_eq_of_map_le hA (hmap.le.trans hA)
  have hhN : h ∈ normalizer (A : Set G) := by
    rw [mem_normalizer_iff_map_conj_eq]; refine Eq.trans ?_ hmap
    ext x; simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, (heq a ha).trans hx⟩,
      fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, (heq a ha).symm.trans hx⟩⟩
  have hghC : g * h⁻¹ ∈ centralizer (A : Set G) := mem_centralizer_iff.mpr fun a ha ↦ by
    have hconj : g * (h⁻¹ * a * h) * g⁻¹ = a :=
      (heq _ ((mem_normalizer_iff''.mp hhN a).mp ha)).trans (by group)
    calc a * (g * h⁻¹) = (g * (h⁻¹ * a * h) * g⁻¹) * (g * h⁻¹) := by rw [hconj]
      _ = (g * h⁻¹) * a := by group
  exact (show g = (g * h⁻¹) * h by group) ▸ mul_mem_sup hghC ⟨hhN, hhH⟩

end StrongFusionControl

end Subgroup

namespace QuotientGroup

section CosetMeeting

variable {G : Type*} [Group G]

/-- Coset-meeting isomorphism: if `K.subgroupOf N` is normal in `N` and `H ≤ G` meets every left
coset of `K` in `N` (`∀ n ∈ N, ∃ h ∈ N ⊓ H, n⁻¹ * h ∈ K`), then inclusion induces
`↥(N ⊓ H) ⧸ (K ⊓ H).subgroupOf (N ⊓ H) ≃* ↥N ⧸ K.subgroupOf N`. -/
noncomputable def infQuotientMulEquivOfCosetRep (N K H : Subgroup G)
    [hKnorm : (K.subgroupOf N).Normal] (hmeet : ∀ n ∈ N, ∃ h ∈ N ⊓ H, n⁻¹ * h ∈ K) :
    let _ := Subgroup.inf_subgroupOf_inf_normal_of_left H (hN := hKnorm)
    ↥(N ⊓ H) ⧸ (K ⊓ H).subgroupOf (N ⊓ H) ≃* ↥N ⧸ K.subgroupOf N := by
  have := Subgroup.inf_subgroupOf_inf_normal_of_left H (hN := hKnorm)
  let φ : ↥(N ⊓ H) →* ↥N ⧸ K.subgroupOf N :=
    (mk' (K.subgroupOf N)).comp (Subgroup.inclusion inf_le_left)
  have hsurj : Function.Surjective φ := fun q ↦ by
    induction q using QuotientGroup.induction_on with | H n =>
    obtain ⟨h, hhNH, hmem⟩ := hmeet n.1 n.2
    refine ⟨⟨h, hhNH⟩, ?_⟩
    change mk (Subgroup.inclusion inf_le_left ⟨h, hhNH⟩) = mk n
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      Subgroup.coe_inclusion]
    simpa only [mul_inv_rev, inv_inv] using K.inv_mem hmem
  have hker : (K ⊓ H).subgroupOf (N ⊓ H) = φ.ker := by
    ext x
    simp only [φ, Subgroup.mem_subgroupOf, Subgroup.mem_inf, MonoidHom.mem_ker,
      MonoidHom.comp_apply, mk'_apply, QuotientGroup.eq_one_iff, Subgroup.coe_inclusion]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.2.2⟩⟩
  exact (quotientMulEquivOfEq hker).trans (quotientKerEquivOfSurjective φ hsurj)

/-- `QuotientGroup.infQuotientMulEquivOfCosetRep` sends `mk x` to
`mk (Subgroup.inclusion inf_le_left x)`. -/
theorem infQuotientMulEquivOfCosetRep_mk (N K H : Subgroup G) [hKnorm : (K.subgroupOf N).Normal]
    (hmeet : ∀ n ∈ N, ∃ h ∈ N ⊓ H, n⁻¹ * h ∈ K) (x : ↥(N ⊓ H)) :
    let _ := Subgroup.inf_subgroupOf_inf_normal_of_left H (hN := hKnorm)
    infQuotientMulEquivOfCosetRep N K H hmeet (mk x) =
      mk (Subgroup.inclusion (inf_le_left : N ⊓ H ≤ N) x) := rfl

/-- Inverse characterization for `QuotientGroup.infQuotientMulEquivOfCosetRep`: if `h ∈ N ⊓ H`
satisfies `(n : G)⁻¹ * h ∈ K`, then `.symm (mk n) = mk ⟨h, hh⟩`. -/
theorem infQuotientMulEquivOfCosetRep_symm_apply_eq (N K H : Subgroup G)
    [hKnorm : (K.subgroupOf N).Normal] (hmeet : ∀ n ∈ N, ∃ h ∈ N ⊓ H, n⁻¹ * h ∈ K)
    (n : ↥N) {h : G} (hh : h ∈ N ⊓ H) (hcos : (n : G)⁻¹ * h ∈ K) :
    let _ := Subgroup.inf_subgroupOf_inf_normal_of_left H (hN := hKnorm)
    (infQuotientMulEquivOfCosetRep N K H hmeet).symm (mk n) = mk ⟨h, hh⟩ := by
  have := Subgroup.inf_subgroupOf_inf_normal_of_left H (hN := hKnorm)
  apply (infQuotientMulEquivOfCosetRep N K H hmeet).injective
  rw [MulEquiv.apply_symm_apply, infQuotientMulEquivOfCosetRep_mk, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
  exact hcos

end CosetMeeting

end QuotientGroup

/-! ### 2. Toral Normalizer Factorization and Weyl Quotient Decomposition -/

namespace Subgroup

section ToralDecomposition

variable {G : Type*} [Group G]

private lemma map_conj_mul (K : Subgroup G) (x y : G) :
    K.map (MulAut.conj (x * y) : G →* G) =
      (K.map (MulAut.conj y : G →* G)).map (MulAut.conj x : G →* G) := by
  rw [map_map]; congr 1; ext z
  change (x * y) * z * (x * y)⁻¹ = x * (y * z * y⁻¹) * x⁻¹
  group

/-- Left-conjugation toral transporter factorization (`g = c * v`): if `C₀ ≤ C_G(A)` acts
transitively by conjugation on `G`-conjugates of `T` inside `C₀`, and `g B g⁻¹ = A` with
`g T g⁻¹ ≤ C₀`, then `g = c * v` with `v ∈ N_G(T)`, `c ∈ C₀`, and `v B v⁻¹ = A`. -/
theorem exists_mem_normalizer_mul_mem_of_map_conj_eq {T A B C₀ : Subgroup G}
    (hC₀A : C₀ ≤ centralizer (A : Set G))
    (hconj : ∀ g : G, T.map (MulAut.conj g).toMonoidHom ≤ C₀ →
      ∃ c ∈ C₀, (T.map (MulAut.conj g).toMonoidHom).map (MulAut.conj c).toMonoidHom = T)
    {g : G} (hgB : B.map (MulAut.conj g).toMonoidHom = A)
    (hgT : T.map (MulAut.conj g).toMonoidHom ≤ C₀) :
    ∃ v ∈ normalizer (T : Set G), ∃ c ∈ C₀, g = c * v ∧
      B.map (MulAut.conj v).toMonoidHom = A := by
  obtain ⟨c, hcC₀, hcT⟩ := hconj g hgT
  have hcg : c * g ∈ normalizer (T : Set G) :=
    mem_normalizer_iff_map_conj_eq.mpr ((map_conj_mul T c g).trans hcT)
  have hcA : A.map (MulAut.conj c).toMonoidHom = A :=
    mem_normalizer_iff_map_conj_eq.mp (centralizer_le_normalizer (A : Set G) (hC₀A hcC₀))
  exact ⟨c * g, hcg, c⁻¹, C₀.inv_mem hcC₀, by group,
    (map_conj_mul B c g).trans ((congrArg (map (MulAut.conj c).toMonoidHom) hgB).trans hcA)⟩

/-- Right-conjugation toral transporter factorization (`g = v * c`): if `C₀ ≤ C_G(A)` acts
transitively by conjugation on `G`-conjugates of `T` inside `C₀`, and `g⁻¹ B g = A` with
`g⁻¹ T g ≤ C₀`, then `g = v * c` with `v ∈ N_G(T)`, `c ∈ C₀`, and `v⁻¹ B v = A`. -/
theorem exists_mul_mem_normalizer_of_map_conj_inv_eq {T A B C₀ : Subgroup G}
    (hC₀A : C₀ ≤ centralizer (A : Set G))
    (hconj : ∀ g : G, T.map (MulAut.conj g).toMonoidHom ≤ C₀ →
      ∃ c ∈ C₀, (T.map (MulAut.conj g).toMonoidHom).map (MulAut.conj c).toMonoidHom = T)
    {g : G} (hgB : B.map (MulAut.conj g⁻¹).toMonoidHom = A)
    (hgT : T.map (MulAut.conj g⁻¹).toMonoidHom ≤ C₀) :
    ∃ v ∈ normalizer (T : Set G), ∃ c ∈ C₀, g = v * c ∧
      B.map (MulAut.conj v⁻¹).toMonoidHom = A := by
  obtain ⟨v, hvT, c, hcC₀, hgcv, hvB⟩ :=
    exists_mem_normalizer_mul_mem_of_map_conj_eq hC₀A hconj hgB hgT
  refine ⟨v⁻¹, (normalizer (T : Set G)).inv_mem hvT, c⁻¹, C₀.inv_mem hcC₀, ?_,
    by simpa only [inv_inv] using hvB⟩
  calc g = (g⁻¹)⁻¹ := (inv_inv g).symm
    _ = (c * v)⁻¹ := by rw [hgcv]
    _ = v⁻¹ * c⁻¹ := mul_inv_rev c v

/-- When `g ∈ N_G(A)` and `N_G(A) ≤ N_G(C₀)`, the right-handed factorization `g = v * c` also
holds under `g T g⁻¹ ≤ C₀`, with `v ∈ N_G(A) ⊓ N_G(T)` and `c ∈ C₀`. -/
theorem exists_mul_mem_normalizer_of_mem_normalizer {T A C₀ : Subgroup G}
    (hC₀A : C₀ ≤ centralizer (A : Set G))
    (hnormC₀ : normalizer (A : Set G) ≤ normalizer (C₀ : Set G))
    (hconj : ∀ g : G, T.map (MulAut.conj g).toMonoidHom ≤ C₀ →
      ∃ c ∈ C₀, (T.map (MulAut.conj g).toMonoidHom).map (MulAut.conj c).toMonoidHom = T)
    {g : G} (hgA : g ∈ normalizer (A : Set G))
    (hgT : T.map (MulAut.conj g).toMonoidHom ≤ C₀) :
    ∃ v ∈ normalizer (A : Set G) ⊓ normalizer (T : Set G), ∃ c ∈ C₀, g = v * c := by
  obtain ⟨v, hvT, c, hcC₀, hgcv, hvA⟩ :=
    exists_mem_normalizer_mul_mem_of_map_conj_eq hC₀A hconj
      (mem_normalizer_iff_map_conj_eq.mp hgA) hgT
  have hvN : v ∈ normalizer (A : Set G) := mem_normalizer_iff_map_conj_eq.mpr hvA
  exact ⟨v, ⟨hvN, hvT⟩, v⁻¹ * c * v, (mem_normalizer_iff''.mp (hnormC₀ hvN) c).mp hcC₀,
    by rw [hgcv]; group⟩

/-- If `C₀ ≤ C_G(A)` acts transitively on `G`-conjugates of `T` inside `C₀`, and `g B g⁻¹ = A`
with `g T g⁻¹ ≤ C₀`, then `B` and `A` are conjugate by an element of `N_G(T)`. -/
theorem exists_mem_normalizer_map_conj_eq_of_toral {T A B C₀ : Subgroup G}
    (hC₀A : C₀ ≤ centralizer (A : Set G))
    (hconj : ∀ g : G, T.map (MulAut.conj g).toMonoidHom ≤ C₀ →
      ∃ c ∈ C₀, (T.map (MulAut.conj g).toMonoidHom).map (MulAut.conj c).toMonoidHom = T)
    {g : G} (hgB : B.map (MulAut.conj g).toMonoidHom = A)
    (hgT : T.map (MulAut.conj g).toMonoidHom ≤ C₀) :
    ∃ v ∈ normalizer (T : Set G), B.map (MulAut.conj v).toMonoidHom = A := by
  obtain ⟨v, hvT, _, _, _, hvB⟩ :=
    exists_mem_normalizer_mul_mem_of_map_conj_eq hC₀A hconj hgB hgT
  exact ⟨v, hvT, hvB⟩

/-- Toral normalizer join identity: if `C₀ ≤ C_G(A)` acts transitively on `G`-conjugates of `T`
inside `C₀` and every `g ∈ N_G(A)` maps `T` into `C₀`, then
`N_G(A) = (N_G(A) ⊓ N_G(T)) ⊔ C₀`. -/
theorem normalizer_eq_inf_normalizer_sup_of_toral {T A C₀ : Subgroup G}
    (hC₀A : C₀ ≤ centralizer (A : Set G))
    (hconj : ∀ g : G, T.map (MulAut.conj g).toMonoidHom ≤ C₀ →
      ∃ c ∈ C₀, (T.map (MulAut.conj g).toMonoidHom).map (MulAut.conj c).toMonoidHom = T)
    (hmapT : ∀ g ∈ normalizer (A : Set G), T.map (MulAut.conj g).toMonoidHom ≤ C₀) :
    normalizer (A : Set G) = (normalizer (A : Set G) ⊓ normalizer (T : Set G)) ⊔ C₀ := by
  refine le_antisymm (fun g hg ↦ ?_)
    (sup_le inf_le_left (hC₀A.trans (centralizer_le_normalizer (A : Set G))))
  obtain ⟨v, hvT, c, hcC₀, rfl, hvA⟩ :=
    exists_mem_normalizer_mul_mem_of_map_conj_eq hC₀A hconj
      (mem_normalizer_iff_map_conj_eq.mp hg) (hmapT g hg)
  exact mul_mem (mem_sup_right hcC₀)
    (mem_sup_left ⟨mem_normalizer_iff_map_conj_eq.mpr hvA, hvT⟩)

/-- Relative Weyl subgroup `W(K) = (K ⊓ N_G(T)) / T` inside `W = T.normalizerQuotient`. -/
def weylSubgroup (T K : Subgroup G) : Subgroup T.normalizerQuotient :=
  (K.subgroupOf (normalizer (T : Set G))).map T.normalizerQuotientMk

/-- Explicit unfolding equation for `Subgroup.weylSubgroup`. -/
theorem weylSubgroup_def (T K : Subgroup G) :
    weylSubgroup T K = (K.subgroupOf (normalizer (T : Set G))).map T.normalizerQuotientMk := rfl

/-- When `T ≤ K`, an element `n : N_G(T)` projects into `weylSubgroup T K` iff `(n : G) ∈ K`. -/
@[simp, grind =]
theorem mk_mem_weylSubgroup_iff (T K : Subgroup G) (hTK : T ≤ K) (n : normalizer (T : Set G)) :
    (n : T.normalizerQuotient) ∈ weylSubgroup T K ↔ (n : G) ∈ K := by
  rw [weylSubgroup_def, mem_map]
  refine ⟨fun ⟨m, hm, heq⟩ ↦ ?_, fun hn ↦ ⟨n, mem_subgroupOf.mpr hn, rfl⟩⟩
  have hdiv : (n : G) / (m : G) ∈ T :=
    (T.normalizerQuotientMk_eq_iff_div_mem n m).mp heq.symm
  exact (div_mul_cancel (n : G) (m : G)) ▸ K.mul_mem (hTK hdiv) (mem_subgroupOf.mp hm)

/-- Image `N_W(A)` in the Weyl group `W = T.normalizerQuotient` of `N_G(A) ⊓ N_G(T)`. -/
abbrev weylNormalizer (T A : Subgroup G) : Subgroup T.normalizerQuotient :=
  weylSubgroup T (normalizer (A : Set G))

/-- Explicit unfolding equation for `Subgroup.weylNormalizer`. -/
theorem weylNormalizer_def (T A : Subgroup G) :
    weylNormalizer T A =
      ((normalizer (A : Set G)).subgroupOf (normalizer (T : Set G))).map
        T.normalizerQuotientMk := rfl

/-- Image `C_W(A)` in the Weyl group `W = T.normalizerQuotient` of `C_G(A) ⊓ N_G(T)`. -/
abbrev weylCentralizer (T A : Subgroup G) : Subgroup T.normalizerQuotient :=
  weylSubgroup T (centralizer (A : Set G))

/-- Explicit unfolding equation for `Subgroup.weylCentralizer`. -/
theorem weylCentralizer_def (T A : Subgroup G) :
    weylCentralizer T A =
      ((centralizer (A : Set G)).subgroupOf (normalizer (T : Set G))).map
        T.normalizerQuotientMk := rfl

/-- If `L ≤ K` and `K ≤ N_G(L)` in `G`, then `weylSubgroup T L` is normal inside
`weylSubgroup T K`. -/
theorem normal_weylSubgroup_subgroupOf_of_le_normalizer {T K L : Subgroup G}
    (hLK : L ≤ K) (hnorm : K ≤ normalizer (L : Set G)) :
    ((weylSubgroup T L).subgroupOf (weylSubgroup T K)).Normal := by
  have hle : weylSubgroup T L ≤ weylSubgroup T K := map_mono (subgroupOf_mono _ hLK)
  rw [normal_subgroupOf_iff hle]
  rintro _ _ ⟨nL, hnL, rfl⟩ ⟨nK, hnK, rfl⟩
  exact ⟨nK * nL * nK⁻¹, mem_subgroupOf.mpr ((mem_normalizer_iff.mp
    (hnorm (mem_subgroupOf.mp hnK)) (nL : G)).mp (mem_subgroupOf.mp hnL)),
    by rw [map_mul, map_mul, map_inv]⟩

/-- `weylCentralizer T A` is normal inside `weylNormalizer T A`. -/
instance normal_weylCentralizer_subgroupOf (T A : Subgroup G) :
    ((weylCentralizer T A).subgroupOf (weylNormalizer T A)).Normal :=
  normal_weylSubgroup_subgroupOf_of_le_normalizer (centralizer_le_normalizer (A : Set G))
    ((normal_subgroupOf_iff_le_normalizer
      (centralizer_le_normalizer (A : Set G))).mp inferInstance)

end ToralDecomposition

end Subgroup

namespace QuotientGroup

section ToralWeylIsomorphisms

variable {G : Type*} [Group G]

/-- General toral quotient-to-Weyl isomorphism combining Noether's second isomorphism theorem on
`K = (K ⊓ N_G(T)) ⊔ L` with projection along `N_G(T) →* T.normalizerQuotient`: for `T ≤ L ≤ K`
with `K ≤ N_G(L)` and `K = (K ⊓ N_G(T)) ⊔ L`,
`↥K ⧸ L.subgroupOf K ≃* ↥W(K) ⧸ W(L).subgroupOf W(K)`. -/
noncomputable def toralQuotientEquivWeylSubgroup {T K L : Subgroup G}
    (hTL : T ≤ L) (hLK : L ≤ K) (hnorm : K ≤ Subgroup.normalizer (L : Set G))
    (hjoin : K = (K ⊓ Subgroup.normalizer (T : Set G)) ⊔ L) :
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
    let _ := Subgroup.normal_weylSubgroup_subgroupOf_of_le_normalizer (T := T) hLK hnorm
    ↥K ⧸ L.subgroupOf K ≃*
      ↥(Subgroup.weylSubgroup T K) ⧸
        (Subgroup.weylSubgroup T L).subgroupOf (Subgroup.weylSubgroup T K) := by
  have hLnorm := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  have hLNnorm := Subgroup.inf_subgroupOf_inf_normal_of_left
    (Subgroup.normalizer (T : Set G)) (hN := hLnorm)
  have hWnorm := Subgroup.normal_weylSubgroup_subgroupOf_of_le_normalizer (T := T) hLK hnorm
  have hmeet : ∀ k ∈ K, ∃ v ∈ K ⊓ Subgroup.normalizer (T : Set G), k⁻¹ * v ∈ L :=
    fun k hk ↦ by
      have hle : K ⊓ Subgroup.normalizer (T : Set G) ≤ Subgroup.normalizer (L : Set G) :=
        inf_le_left.trans hnorm
      have hmul := Subgroup.coe_mul_of_left_le_normalizer_right _ L hle
      have hk_sup : k ∈ (((K ⊓ Subgroup.normalizer (T : Set G)) ⊔ L : Subgroup G) : Set G) :=
        hjoin ▸ hk
      rcases Set.mem_mul.mp (hmul ▸ hk_sup) with ⟨v, hv, l, hl, rfl⟩
      exact ⟨v, hv, (show (v * l)⁻¹ * v = l⁻¹ by group) ▸ L.inv_mem hl⟩
  let e₁ := infQuotientMulEquivOfCosetRep K L (Subgroup.normalizer (T : Set G)) hmeet
  let toNT : ↥(K ⊓ Subgroup.normalizer (T : Set G)) →* Subgroup.normalizer (T : Set G) :=
    Subgroup.inclusion inf_le_right
  let ψ : ↥(K ⊓ Subgroup.normalizer (T : Set G)) →* ↥(Subgroup.weylSubgroup T K) ⧸
      (Subgroup.weylSubgroup T L).subgroupOf (Subgroup.weylSubgroup T K) :=
    (mk' ((Subgroup.weylSubgroup T L).subgroupOf (Subgroup.weylSubgroup T K))).comp
      ((T.normalizerQuotientMk.comp toNT).codRestrict
        (Subgroup.weylSubgroup T K) fun x ↦ ⟨toNT x, x.2.1, rfl⟩)
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w =>
    rcases w with ⟨_, ⟨n, hn, rfl⟩⟩
    exact ⟨⟨n.1, Subgroup.mem_subgroupOf.mp hn, n.2⟩, rfl⟩
  have hψ_ker : (L ⊓ Subgroup.normalizer (T : Set G)).subgroupOf
      (K ⊓ Subgroup.normalizer (T : Set G)) = ψ.ker := by
    ext x
    have hψx : ψ x = mk ⟨QuotientGroup.mk (toNT x), ⟨toNT x, x.2.1, rfl⟩⟩ := rfl
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, hψx,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    change (x : G) ∈ L ⊓ Subgroup.normalizer (T : Set G) ↔
      (toNT x : T.normalizerQuotient) ∈ Subgroup.weylSubgroup T L
    rw [Subgroup.mem_inf, Subgroup.mk_mem_weylSubgroup_iff T L hTL (toNT x)]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.2.2⟩⟩
  exact e₁.symm.trans
    ((quotientMulEquivOfEq hψ_ker).trans (quotientKerEquivOfSurjective ψ hψ_surj))

/-- Evaluating `QuotientGroup.toralQuotientEquivWeylSubgroup` on `mk ⟨v, hvK⟩`
(`v ∈ K ⊓ N_G(T)`) produces the coset of `QuotientGroup.mk ⟨v, hvT⟩`. -/
@[simp]
theorem toralQuotientEquivWeylSubgroup_mk {T K L : Subgroup G}
    (hTL : T ≤ L) (hLK : L ≤ K) (hnorm : K ≤ Subgroup.normalizer (L : Set G))
    (hjoin : K = (K ⊓ Subgroup.normalizer (T : Set G)) ⊔ L)
    {v : G} (hvK : v ∈ K) (hvT : v ∈ Subgroup.normalizer (T : Set G)) :
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
    let _ := Subgroup.normal_weylSubgroup_subgroupOf_of_le_normalizer (T := T) hLK hnorm
    toralQuotientEquivWeylSubgroup hTL hLK hnorm hjoin (mk ⟨v, hvK⟩) =
      mk ⟨QuotientGroup.mk (⟨v, hvT⟩ : Subgroup.normalizer (T : Set G)),
        ⟨⟨v, hvT⟩, hvK, rfl⟩⟩ := by
  have hLnorm := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  have hLNnorm := Subgroup.inf_subgroupOf_inf_normal_of_left
    (Subgroup.normalizer (T : Set G)) (hN := hLnorm)
  have hWnorm := Subgroup.normal_weylSubgroup_subgroupOf_of_le_normalizer (T := T) hLK hnorm
  dsimp [toralQuotientEquivWeylSubgroup]
  have hcos : (⟨v, hvK⟩ : ↥K).1⁻¹ * v ∈ L := by rw [inv_mul_cancel]; exact L.one_mem
  rw [infQuotientMulEquivOfCosetRep_symm_apply_eq K L (Subgroup.normalizer (T : Set G)) _
    ⟨v, hvK⟩ ⟨hvK, hvT⟩ hcos]; rfl

/-- Evaluating `(QuotientGroup.toralQuotientEquivWeylSubgroup ...).symm` on the coset of
`QuotientGroup.mk ⟨v, hvT⟩` (`v ∈ K ⊓ N_G(T)`) gives `mk ⟨v, hvK⟩`. -/
theorem toralQuotientEquivWeylSubgroup_symm_mk {T K L : Subgroup G}
    (hTL : T ≤ L) (hLK : L ≤ K) (hnorm : K ≤ Subgroup.normalizer (L : Set G))
    (hjoin : K = (K ⊓ Subgroup.normalizer (T : Set G)) ⊔ L)
    {v : G} (hvK : v ∈ K) (hvT : v ∈ Subgroup.normalizer (T : Set G)) :
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
    let _ := Subgroup.normal_weylSubgroup_subgroupOf_of_le_normalizer (T := T) hLK hnorm
    (toralQuotientEquivWeylSubgroup hTL hLK hnorm hjoin).symm
      (mk ⟨QuotientGroup.mk (⟨v, hvT⟩ : Subgroup.normalizer (T : Set G)),
        ⟨⟨v, hvT⟩, hvK, rfl⟩⟩) = mk ⟨v, hvK⟩ := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  have := Subgroup.normal_weylSubgroup_subgroupOf_of_le_normalizer (T := T) hLK hnorm
  exact ((MulEquiv.eq_symm_apply _).mpr
    (toralQuotientEquivWeylSubgroup_mk hTL hLK hnorm hjoin hvK hvT)).symm

/-- First toral Weyl quotient isomorphism (`N_G(A) ⧸ C_G(A) ≃* N_W(A) ⧸ C_W(A)`). -/
noncomputable def normalizerQuotientCentralizerEquivWeyl {T A C₀ : Subgroup G}
    [IsMulCommutative ↥T] (hAT : A ≤ T) (hC₀A : C₀ ≤ Subgroup.centralizer (A : Set G))
    (hjoin : Subgroup.normalizer (A : Set G) =
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀) :
    ↥(Subgroup.normalizer (A : Set G)) ⧸
      (Subgroup.centralizer (A : Set G)).subgroupOf (Subgroup.normalizer (A : Set G)) ≃*
    ↥(Subgroup.weylNormalizer T A) ⧸
      (Subgroup.weylCentralizer T A).subgroupOf (Subgroup.weylNormalizer T A) := by
  have hTC : T ≤ Subgroup.centralizer (A : Set G) := fun t ht ↦
    Subgroup.mem_centralizer_iff.mpr fun a ha ↦
      congrArg Subtype.val (mul_comm' (⟨a, hAT ha⟩ : ↥T) ⟨t, ht⟩)
  have hjoinC : Subgroup.normalizer (A : Set G) =
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔
        Subgroup.centralizer (A : Set G) :=
    le_antisymm (hjoin.le.trans (sup_le_sup_left hC₀A _))
      (sup_le inf_le_left (Subgroup.centralizer_le_normalizer (A : Set G)))
  exact toralQuotientEquivWeylSubgroup hTC (Subgroup.centralizer_le_normalizer (A : Set G))
    ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (Subgroup.centralizer_le_normalizer (A : Set G))).mp inferInstance) hjoinC

/-- Second toral Weyl quotient isomorphism (`N_G(A) ⧸ C₀ ≃* N_W(A) ⧸ W(C₀)`). -/
noncomputable def normalizerQuotientBaseEquivWeyl {T A C₀ : Subgroup G}
    (hTC₀ : T ≤ C₀) (hC₀N : C₀ ≤ Subgroup.normalizer (A : Set G))
    (hnormC₀ : Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (C₀ : Set G))
    (hjoin : Subgroup.normalizer (A : Set G) =
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀) :
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer hnormC₀
    let _ := Subgroup.normal_weylSubgroup_subgroupOf_of_le_normalizer (T := T) hC₀N hnormC₀
    ↥(Subgroup.normalizer (A : Set G)) ⧸ C₀.subgroupOf (Subgroup.normalizer (A : Set G)) ≃*
      ↥(Subgroup.weylNormalizer T A) ⧸
        (Subgroup.weylSubgroup T C₀).subgroupOf (Subgroup.weylNormalizer T A) :=
  toralQuotientEquivWeylSubgroup hTC₀ hC₀N hnormC₀ hjoin

/-- Third toral Weyl quotient isomorphism (`C_G(A) ⧸ C₀ ≃* C_W(A) ⧸ W(C₀)`). -/
noncomputable def centralizerQuotientBaseEquivWeyl {T A C₀ : Subgroup G}
    (hTC₀ : T ≤ C₀) (hC₀A : C₀ ≤ Subgroup.centralizer (A : Set G))
    (hnormC₀ : Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (C₀ : Set G))
    (hjoin : Subgroup.normalizer (A : Set G) =
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀) :
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer
      ((Subgroup.centralizer_le_normalizer (A : Set G)).trans hnormC₀)
    let _ := Subgroup.normal_weylSubgroup_subgroupOf_of_le_normalizer (T := T) hC₀A
      ((Subgroup.centralizer_le_normalizer (A : Set G)).trans hnormC₀)
    ↥(Subgroup.centralizer (A : Set G)) ⧸ C₀.subgroupOf (Subgroup.centralizer (A : Set G)) ≃*
      ↥(Subgroup.weylCentralizer T A) ⧸
        (Subgroup.weylSubgroup T C₀).subgroupOf (Subgroup.weylCentralizer T A) := by
  have hjoinC : Subgroup.centralizer (A : Set G) =
      (Subgroup.centralizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀ := by
    refine le_antisymm (fun g hg ↦ ?_) (sup_le inf_le_left hC₀A)
    have hle : Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G) ≤
        Subgroup.normalizer (C₀ : Set G) := inf_le_left.trans hnormC₀
    have hmul := Subgroup.coe_mul_of_left_le_normalizer_right _ C₀ hle
    have hg_sup : g ∈ (((Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀ :
        Subgroup G) : Set G) := hjoin ▸ Subgroup.centralizer_le_normalizer (A : Set G) hg
    rcases Set.mem_mul.mp (hmul ▸ hg_sup) with ⟨v, hv, c, hc, rfl⟩
    exact Subgroup.mul_mem_sup ⟨(show v = (v * c) * c⁻¹ by group) ▸
      (Subgroup.centralizer (A : Set G)).mul_mem hg
        ((Subgroup.centralizer (A : Set G)).inv_mem (hC₀A hc)), hv.2⟩ hc
  exact toralQuotientEquivWeylSubgroup hTC₀ hC₀A
    ((Subgroup.centralizer_le_normalizer (A : Set G)).trans hnormC₀) hjoinC

end ToralWeylIsomorphisms

end QuotientGroup

/-! ### 3. Extended-Weyl Surjection and Trivial Quotient Action -/

namespace Subgroup

open TauCeti

section ExtendedWeyl

variable {G : Type*} [Group G]

/-- Pointwise fixing `A ≤ fixedSubgroup F` forces `n⁻¹ * F n ∈ C_G(A)` for `n ∈ N_G(A)`. -/
theorem inv_mul_apply_mem_centralizer_of_le_fixedSubgroup {F : G →* G} {A : Subgroup G}
    (hAF : A ≤ fixedSubgroup F) {n : G} (hn : n ∈ normalizer (A : Set G)) :
    n⁻¹ * F n ∈ centralizer (A : Set G) := by
  rw [mem_centralizer_iff]; intro a ha
  have haF : F a = a := mem_fixedSubgroup.mp (hAF ha)
  have hFna : F (n * a * n⁻¹) = n * a * n⁻¹ :=
    mem_fixedSubgroup.mp (hAF ((mem_normalizer_iff.mp hn a).mp ha))
  rw [map_mul, map_mul, map_inv, haF] at hFna
  calc a * (n⁻¹ * F n) = n⁻¹ * (n * a * n⁻¹) * F n := by group
    _ = n⁻¹ * (F n * a * (F n)⁻¹) * F n := by rw [← hFna]
    _ = (n⁻¹ * F n) * a := by group

/-- Pointwise fixing `A ≤ fixedSubgroup F` makes `N_G(A)` `F`-invariant. -/
theorem apply_mem_normalizer_of_le_fixedSubgroup {F : G →* G} {A : Subgroup G}
    (hAF : A ≤ fixedSubgroup F) {n : G} (hn : n ∈ normalizer (A : Set G)) :
    F n ∈ normalizer (A : Set G) :=
  (show F n = n * (n⁻¹ * F n) by group) ▸ (normalizer (A : Set G)).mul_mem hn
    (centralizer_le_normalizer (A : Set G)
      (inv_mul_apply_mem_centralizer_of_le_fixedSubgroup hAF hn))

/-- Pointwise fixing `A ≤ fixedSubgroup F` makes `C_G(A)` `F`-invariant. -/
theorem apply_mem_centralizer_of_le_fixedSubgroup {F : G →* G} {A : Subgroup G}
    (hAF : A ≤ fixedSubgroup F) {c : G} (hc : c ∈ centralizer (A : Set G)) :
    F c ∈ centralizer (A : Set G) :=
  (show F c = c * (c⁻¹ * F c) by group) ▸ (centralizer (A : Set G)).mul_mem hc
    (inv_mul_apply_mem_centralizer_of_le_fixedSubgroup hAF
      (centralizer_le_normalizer (A : Set G) hc))

/-- Extended-Weyl coset decomposition for `N_G(A)`: every `g ∈ N_G(A)` factors as `g = v * c`
with `v ∈ N_G(A) ⊓ fixedSubgroup F` and `c ∈ C₀`. -/
theorem exists_mem_normalizer_inf_fixedSubgroup_mul_mem {F : G →* G} {T A C₀ V : Subgroup G}
    [IsMulCommutative ↥T] (hAT : A ≤ T) (hTC₀ : T ≤ C₀)
    (hnormC₀ : normalizer (A : Set G) ≤ normalizer (C₀ : Set G))
    (hjoinA : normalizer (A : Set G) = (normalizer (A : Set G) ⊓ normalizer (T : Set G)) ⊔ C₀)
    (hVF : V ≤ normalizer (T : Set G) ⊓ fixedSubgroup F) (hjoinT : normalizer (T : Set G) = T ⊔ V)
    {g : G} (hg : g ∈ normalizer (A : Set G)) :
    ∃ v ∈ normalizer (A : Set G) ⊓ fixedSubgroup F, ∃ c ∈ C₀, g = v * c := by
  have hTN : T ≤ normalizer (A : Set G) := le_trans
    (fun t ht ↦ mem_centralizer_iff.mpr fun a ha ↦
      congrArg Subtype.val (mul_comm' (⟨a, hAT ha⟩ : ↥T) ⟨t, ht⟩))
    (centralizer_le_normalizer (A : Set G))
  have hle : normalizer (A : Set G) ⊓ normalizer (T : Set G) ≤ normalizer (C₀ : Set G) :=
    inf_le_left.trans hnormC₀
  have hmulA := coe_mul_of_left_le_normalizer_right _ C₀ hle
  have hg_sup : g ∈
      (((normalizer (A : Set G) ⊓ normalizer (T : Set G)) ⊔ C₀ : Subgroup G) : Set G) :=
    hjoinA ▸ hg
  rcases Set.mem_mul.mp (hmulA ▸ hg_sup) with ⟨u, ⟨huA, huT⟩, c₀, hc₀, rfl⟩
  have hmulT := coe_mul_of_right_le_normalizer_left T V (hVF.trans inf_le_left)
  have hu_sup : u ∈ ((T ⊔ V : Subgroup G) : Set G) := hjoinT ▸ huT
  rcases Set.mem_mul.mp (hmulT ▸ hu_sup) with ⟨t, ht, v, hv, rfl⟩
  have hvA : v ∈ normalizer (A : Set G) := (show v = t⁻¹ * (t * v) by group) ▸
    (normalizer (A : Set G)).mul_mem (hTN (T.inv_mem ht)) huA
  exact ⟨v, ⟨hvA, (hVF hv).2⟩, v⁻¹ * t * v * c₀,
    C₀.mul_mem ((mem_normalizer_iff''.mp (hnormC₀ hvA) t).mp (hTC₀ ht)) hc₀, by group⟩

/-- Extended-Weyl surjection for normalizers:
`↥(N_G(A) ⊓ fixedSubgroup F) →* ↥N_G(A) ⧸ C₀` is surjective. -/
theorem surjective_quotientMk_normalizer_inf_fixedSubgroup {F : G →* G} {T A C₀ V : Subgroup G}
    [IsMulCommutative ↥T] (hAT : A ≤ T) (hTC₀ : T ≤ C₀)
    (hnormC₀ : normalizer (A : Set G) ≤ normalizer (C₀ : Set G))
    (hjoinA : normalizer (A : Set G) = (normalizer (A : Set G) ⊓ normalizer (T : Set G)) ⊔ C₀)
    (hVF : V ≤ normalizer (T : Set G) ⊓ fixedSubgroup F) (hjoinT : normalizer (T : Set G) = T ⊔ V) :
    let _ := normal_subgroupOf_of_le_normalizer hnormC₀
    Function.Surjective ((QuotientGroup.mk' (C₀.subgroupOf (normalizer (A : Set G)))).comp
      (inclusion (inf_le_left : normalizer (A : Set G) ⊓ fixedSubgroup F ≤
        normalizer (A : Set G)))) := fun q ↦ by
  have := normal_subgroupOf_of_le_normalizer hnormC₀
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨v, hvAF, c, hcC₀, hgvc⟩ :=
    exists_mem_normalizer_inf_fixedSubgroup_mul_mem hAT hTC₀ hnormC₀ hjoinA hVF hjoinT g.2
  refine ⟨⟨v, hvAF⟩, (QuotientGroup.eq.mpr <| mem_subgroupOf.mpr ?_)⟩
  change v⁻¹ * (g : G) ∈ C₀; rw [hgvc]; simpa only [mul_assoc, inv_mul_cancel_left] using hcC₀

/-- Extended-Weyl surjection for centralizers:
`↥(C_G(A) ⊓ fixedSubgroup F) →* ↥C_G(A) ⧸ C₀` is surjective. -/
theorem surjective_quotientMk_centralizer_inf_fixedSubgroup {F : G →* G} {T A C₀ V : Subgroup G}
    [IsMulCommutative ↥T] (hAT : A ≤ T) (hTC₀ : T ≤ C₀) (hC₀A : C₀ ≤ centralizer (A : Set G))
    (hnormC₀ : normalizer (A : Set G) ≤ normalizer (C₀ : Set G))
    (hjoinA : normalizer (A : Set G) = (normalizer (A : Set G) ⊓ normalizer (T : Set G)) ⊔ C₀)
    (hVF : V ≤ normalizer (T : Set G) ⊓ fixedSubgroup F) (hjoinT : normalizer (T : Set G) = T ⊔ V) :
    let _ := normal_subgroupOf_of_le_normalizer
      ((centralizer_le_normalizer (A : Set G)).trans hnormC₀)
    Function.Surjective ((QuotientGroup.mk' (C₀.subgroupOf (centralizer (A : Set G)))).comp
      (inclusion (inf_le_left : centralizer (A : Set G) ⊓ fixedSubgroup F ≤
        centralizer (A : Set G)))) := fun q ↦ by
  have := normal_subgroupOf_of_le_normalizer
    ((centralizer_le_normalizer (A : Set G)).trans hnormC₀)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨v, ⟨_, hvF⟩, c, hcC₀, hgvc⟩ :=
    exists_mem_normalizer_inf_fixedSubgroup_mul_mem hAT hTC₀ hnormC₀ hjoinA hVF hjoinT
      (centralizer_le_normalizer (A : Set G) g.2)
  have hvC : v ∈ centralizer (A : Set G) := (show v = (g : G) * c⁻¹ by rw [hgvc]; group) ▸
    (centralizer (A : Set G)).mul_mem g.2 ((centralizer (A : Set G)).inv_mem (hC₀A hcC₀))
  refine ⟨⟨v, hvC, hvF⟩, (QuotientGroup.eq.mpr <| mem_subgroupOf.mpr ?_)⟩
  change v⁻¹ * (g : G) ∈ C₀; rw [hgvc]; simpa only [mul_assoc, inv_mul_cancel_left] using hcC₀

end ExtendedWeyl

end Subgroup

namespace QuotientGroup

open TauCeti

section ExtendedWeylEquiv

variable {G : Type*} [Group G]

/-- Canonical isomorphism `(N_G(A) ⊓ fixedSubgroup F) ⧸ (C₀ ⊓ fixedSubgroup F) ≃* N_G(A) ⧸ C₀`
under `N_G(T) = T ⊔ V` with `V ≤ N_G(T) ⊓ fixedSubgroup F`. -/
noncomputable def normalizerInfFixedSubgroupQuotientMulEquiv {F : G →* G} {T A C₀ V : Subgroup G}
    [IsMulCommutative ↥T] (hAT : A ≤ T) (hTC₀ : T ≤ C₀)
    (hnormC₀ : Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (C₀ : Set G))
    (hjoinA : Subgroup.normalizer (A : Set G) =
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀)
    (hVF : V ≤ Subgroup.normalizer (T : Set G) ⊓ fixedSubgroup F)
    (hjoinT : Subgroup.normalizer (T : Set G) = T ⊔ V) :
    let hKnorm := Subgroup.normal_subgroupOf_of_le_normalizer hnormC₀
    let _ := Subgroup.inf_subgroupOf_inf_normal_of_left (fixedSubgroup F) (hN := hKnorm)
    ↥(Subgroup.normalizer (A : Set G) ⊓ fixedSubgroup F) ⧸
      (C₀ ⊓ fixedSubgroup F).subgroupOf (Subgroup.normalizer (A : Set G) ⊓ fixedSubgroup F) ≃*
    ↥(Subgroup.normalizer (A : Set G)) ⧸ C₀.subgroupOf (Subgroup.normalizer (A : Set G)) := by
  have hKnorm := Subgroup.normal_subgroupOf_of_le_normalizer hnormC₀
  refine infQuotientMulEquivOfCosetRep (Subgroup.normalizer (A : Set G)) C₀ (fixedSubgroup F)
    fun n hn ↦ ?_
  obtain ⟨v, hvAF, c, hcC₀, hnvc⟩ :=
    Subgroup.exists_mem_normalizer_inf_fixedSubgroup_mul_mem hAT hTC₀ hnormC₀ hjoinA hVF hjoinT hn
  exact ⟨v, hvAF, (show n⁻¹ * v = c⁻¹ by rw [hnvc]; group) ▸ C₀.inv_mem hcC₀⟩

/-- `QuotientGroup.normalizerInfFixedSubgroupQuotientMulEquiv` maps `mk x` to
`mk (Subgroup.inclusion inf_le_left x)`. -/
theorem normalizerInfFixedSubgroupQuotientMulEquiv_mk {F : G →* G} {T A C₀ V : Subgroup G}
    [IsMulCommutative ↥T] (hAT : A ≤ T) (hTC₀ : T ≤ C₀)
    (hnormC₀ : Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (C₀ : Set G))
    (hjoinA : Subgroup.normalizer (A : Set G) =
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀)
    (hVF : V ≤ Subgroup.normalizer (T : Set G) ⊓ fixedSubgroup F)
    (hjoinT : Subgroup.normalizer (T : Set G) = T ⊔ V)
    (x : ↥(Subgroup.normalizer (A : Set G) ⊓ fixedSubgroup F)) :
    let hKnorm := Subgroup.normal_subgroupOf_of_le_normalizer hnormC₀
    let _ := Subgroup.inf_subgroupOf_inf_normal_of_left (fixedSubgroup F) (hN := hKnorm)
    normalizerInfFixedSubgroupQuotientMulEquiv hAT hTC₀ hnormC₀ hjoinA hVF hjoinT (mk x) =
      mk (Subgroup.inclusion inf_le_left x) := rfl

/-- Canonical isomorphism `(C_G(A) ⊓ fixedSubgroup F) ⧸ (C₀ ⊓ fixedSubgroup F) ≃* C_G(A) ⧸ C₀`
under `N_G(T) = T ⊔ V` with `V ≤ N_G(T) ⊓ fixedSubgroup F`. -/
noncomputable def centralizerInfFixedSubgroupQuotientMulEquiv {F : G →* G} {T A C₀ V : Subgroup G}
    [IsMulCommutative ↥T] (hAT : A ≤ T) (hTC₀ : T ≤ C₀)
    (hC₀A : C₀ ≤ Subgroup.centralizer (A : Set G))
    (hnormC₀ : Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (C₀ : Set G))
    (hjoinA : Subgroup.normalizer (A : Set G) =
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀)
    (hVF : V ≤ Subgroup.normalizer (T : Set G) ⊓ fixedSubgroup F)
    (hjoinT : Subgroup.normalizer (T : Set G) = T ⊔ V) :
    let hKnorm := Subgroup.normal_subgroupOf_of_le_normalizer
      ((Subgroup.centralizer_le_normalizer (A : Set G)).trans hnormC₀)
    let _ := Subgroup.inf_subgroupOf_inf_normal_of_left (fixedSubgroup F) (hN := hKnorm)
    ↥(Subgroup.centralizer (A : Set G) ⊓ fixedSubgroup F) ⧸
      (C₀ ⊓ fixedSubgroup F).subgroupOf (Subgroup.centralizer (A : Set G) ⊓ fixedSubgroup F) ≃*
    ↥(Subgroup.centralizer (A : Set G)) ⧸ C₀.subgroupOf (Subgroup.centralizer (A : Set G)) := by
  have hKnorm := Subgroup.normal_subgroupOf_of_le_normalizer
    ((Subgroup.centralizer_le_normalizer (A : Set G)).trans hnormC₀)
  refine infQuotientMulEquivOfCosetRep _ C₀ (fixedSubgroup F) fun n hn ↦ ?_
  obtain ⟨v, ⟨_, hvF⟩, c, hcC₀, hnvc⟩ :=
    Subgroup.exists_mem_normalizer_inf_fixedSubgroup_mul_mem hAT hTC₀ hnormC₀ hjoinA hVF hjoinT
      (Subgroup.centralizer_le_normalizer (A : Set G) hn)
  refine ⟨v, ⟨(show v = n * c⁻¹ by rw [hnvc]; group) ▸ (Subgroup.centralizer (A : Set G)).mul_mem hn
    ((Subgroup.centralizer (A : Set G)).inv_mem (hC₀A hcC₀)), hvF⟩,
    (show n⁻¹ * v = c⁻¹ by rw [hnvc]; group) ▸ C₀.inv_mem hcC₀⟩

/-- `QuotientGroup.centralizerInfFixedSubgroupQuotientMulEquiv` maps `mk x` to
`mk (Subgroup.inclusion inf_le_left x)`. -/
theorem centralizerInfFixedSubgroupQuotientMulEquiv_mk {F : G →* G} {T A C₀ V : Subgroup G}
    [IsMulCommutative ↥T] (hAT : A ≤ T) (hTC₀ : T ≤ C₀)
    (hC₀A : C₀ ≤ Subgroup.centralizer (A : Set G))
    (hnormC₀ : Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (C₀ : Set G))
    (hjoinA : Subgroup.normalizer (A : Set G) =
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀)
    (hVF : V ≤ Subgroup.normalizer (T : Set G) ⊓ fixedSubgroup F)
    (hjoinT : Subgroup.normalizer (T : Set G) = T ⊔ V)
    (x : ↥(Subgroup.centralizer (A : Set G) ⊓ fixedSubgroup F)) :
    let hKnorm := Subgroup.normal_subgroupOf_of_le_normalizer
      ((Subgroup.centralizer_le_normalizer (A : Set G)).trans hnormC₀)
    let _ := Subgroup.inf_subgroupOf_inf_normal_of_left (fixedSubgroup F) (hN := hKnorm)
    centralizerInfFixedSubgroupQuotientMulEquiv hAT hTC₀ hC₀A hnormC₀ hjoinA hVF hjoinT (mk x) =
      mk (Subgroup.inclusion inf_le_left x) := rfl

/-- Under `A ≤ T ⊓ fixedSubgroup F`, `C₀`-invariance under `F`, and `V ≤ N_G(T) ⊓ fixedSubgroup F`
with `N_G(T) = T ⊔ V`, `QuotientGroup.descendEnd` on `N_G(A) ⧸ C₀` is `MonoidHom.id _`. -/
theorem descendEnd_normalizer_eq_id {F : G →* G} {T A C₀ V : Subgroup G} [IsMulCommutative ↥T]
    (hATF : A ≤ T ⊓ fixedSubgroup F) (hTC₀ : T ≤ C₀)
    (hnormC₀ : Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (C₀ : Set G))
    (hFC₀ : ∀ x ∈ C₀, F x ∈ C₀)
    (hjoinA : Subgroup.normalizer (A : Set G) =
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (T : Set G)) ⊔ C₀)
    (hVF : V ≤ Subgroup.normalizer (T : Set G) ⊓ fixedSubgroup F)
    (hjoinT : Subgroup.normalizer (T : Set G) = T ⊔ V)
    (hFN : ∀ x ∈ Subgroup.normalizer (A : Set G), F x ∈ Subgroup.normalizer (A : Set G) :=
      fun _ hx ↦ Subgroup.apply_mem_normalizer_of_le_fixedSubgroup (hATF.trans inf_le_right) hx)
    (hFC₀_sub : ∀ x ∈ C₀.subgroupOf (Subgroup.normalizer (A : Set G)),
        (Subgroup.normalizer (A : Set G)).restrictEnd F hFN x ∈
          C₀.subgroupOf (Subgroup.normalizer (A : Set G)) := fun x hx ↦
      Subgroup.mem_subgroupOf.mpr <| by
        rw [Subgroup.coe_restrictEnd_apply]; exact hFC₀ x.1 (Subgroup.mem_subgroupOf.mp hx)) :
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer hnormC₀
    descendEnd (C₀.subgroupOf (Subgroup.normalizer (A : Set G)))
      ((Subgroup.normalizer (A : Set G)).restrictEnd F hFN) hFC₀_sub =
      MonoidHom.id (↥(Subgroup.normalizer (A : Set G)) ⧸
        C₀.subgroupOf (Subgroup.normalizer (A : Set G))) := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hnormC₀
  refine MonoidHom.ext fun q ↦ ?_
  obtain ⟨v, rfl⟩ := Subgroup.surjective_quotientMk_normalizer_inf_fixedSubgroup
    (hATF.trans inf_le_left) hTC₀ hnormC₀ hjoinA hVF hjoinT q
  change descendEnd _ _ _ (mk (Subgroup.inclusion inf_le_left v)) =
    mk (Subgroup.inclusion inf_le_left v)
  rw [descendEnd_mk]; congr 1; apply Subtype.ext
  rw [Subgroup.coe_restrictEnd_apply, Subgroup.coe_inclusion]; exact mem_fixedSubgroup.mp v.2.2

end ExtendedWeylEquiv

end QuotientGroup

/-! ### 4. Concrete `[Nontrivial]` Sharpness and Non-Vacuity Witnesses -/

namespace Subgroup

section ConcreteWitnesses

/-- `⊤ : Subgroup G` strongly controls fusion in every group `G`. -/
theorem stronglyControlsFusion_top (G : Type*) [Group G] :
    (⊤ : Subgroup G).StronglyControlsFusion :=
  fun _ _ _ _ g _ ↦ ⟨g, mem_top g, fun _ _ ↦ rfl⟩

/-- `Subgroup.center G` strongly controls fusion in every group `G`. -/
theorem stronglyControlsFusion_center (G : Type*) [Group G] :
    (center G).StronglyControlsFusion := fun U _ hU _ g _ ↦
  ⟨1, one_mem _, fun u hu ↦ by
    have hcomm : g * u = u * g := mem_center_iff.mp (hU hu) g
    calc g⁻¹ * u * g = g⁻¹ * (u * g) := by rw [mul_assoc]
      _ = g⁻¹ * (g * u) := by rw [hcomm]
      _ = 1⁻¹ * u * 1 := by group⟩

/-- In `G₁ × G₂`, `(MonoidHom.inl G₁ G₂).range` strongly controls fusion. -/
theorem stronglyControlsFusion_inl_range (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    (MonoidHom.inl G₁ G₂).range.StronglyControlsFusion := fun U _ hU _ g _ ↦
  ⟨(g.1, 1), ⟨g.1, rfl⟩, fun u hu ↦ by
    obtain ⟨u₁, rfl⟩ := hU hu; ext; · rfl
    · change g.2⁻¹ * 1 * g.2 = 1⁻¹ * 1 * 1; group⟩

/-- Proper nontrivial positive witness: in `Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)`, the
first factor `S₃ × 1` satisfies `⊥ < H < ⊤` and strongly controls fusion. -/
theorem stronglyControlsFusion_inl_perm_fin_three_witness :
    let H := (MonoidHom.inl (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))).range
    ⊥ < H ∧ H < ⊤ ∧ H.StronglyControlsFusion := by
  refine ⟨bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_, lt_top_iff_ne_top.mpr fun htop ↦ ?_,
    stronglyControlsFusion_inl_range _ _⟩
  · have hmem : ((Equiv.swap (0 : Fin 3) 1, (1 : Multiplicative (ZMod 2))) ∈
        (MonoidHom.inl (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))).range) := ⟨_, rfl⟩
    rw [hbot, mem_bot, Prod.ext_iff] at hmem
    have h0 := Equiv.ext_iff.mp hmem.1 0; revert h0; decide
  · have hmem : (((1 : Equiv.Perm (Fin 3)), Multiplicative.ofAdd (1 : ZMod 2)) ∈
        (MonoidHom.inl (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))).range) := htop ▸ mem_top _
    rcases hmem with ⟨_, heq⟩
    have h2 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := congrArg Prod.snd heq
    revert h2; decide

/-- Negative `[Nontrivial]` witness: `alternatingGroup (Fin 3)` does not strongly control fusion
in `Equiv.Perm (Fin 3)` (`(0 1)` conjugates `finRotate 3` to `(finRotate 3)⁻¹`). -/
theorem not_stronglyControlsFusion_alternatingGroup_fin_three :
    ¬ (alternatingGroup (Fin 3)).StronglyControlsFusion := fun hscf ↦ by
  let u : Equiv.Perm (Fin 3) := finRotate 3
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have himg : (fun x ↦ g⁻¹ * x * g) '' ({u} : Set (Equiv.Perm (Fin 3))) = {u⁻¹} := by
    rw [Set.image_singleton]; congr 1; decide
  obtain ⟨h, hhA, heq⟩ := hscf {u} {u⁻¹}
    (Set.singleton_subset_iff.mpr (Equiv.Perm.mem_alternatingGroup.mpr (by decide)))
    (Set.singleton_subset_iff.mpr (Equiv.Perm.mem_alternatingGroup.mpr (by decide))) g himg
  have hfalse : ∀ σ : Equiv.Perm (Fin 3),
      σ ∈ alternatingGroup (Fin 3) → g⁻¹ * u * g ≠ σ⁻¹ * u * σ := by
    intro σ hσ; rw [Equiv.Perm.mem_alternatingGroup] at hσ; revert hσ σ; decide
  exact hfalse h hhA (heq u (Set.mem_singleton u))

/-- Active `[Nontrivial]` witness in `Equiv.Perm (Fin 3)` exercising toral normalizer
factorization and extended-Weyl descent with `T = C₀ = alternatingGroup (Fin 3)`, `A = ⊥`,
`F = MonoidHom.id _`, `V = zpowers (swap 0 1)`, and nontrivial quotient `N_G(A) ⧸ C₀`. -/
theorem permFinThree_toral_extendedWeyl_witness :
    let T := alternatingGroup (Fin 3)
    let A : Subgroup (Equiv.Perm (Fin 3)) := ⊥
    let F := MonoidHom.id (Equiv.Perm (Fin 3))
    let V := zpowers (Equiv.swap (0 : Fin 3) 1)
    IsMulCommutative ↥T ∧ A ≤ T ⊓ TauCeti.fixedSubgroup F ∧
    normalizer (A : Set (Equiv.Perm (Fin 3))) =
      (normalizer (A : Set (Equiv.Perm (Fin 3))) ⊓ normalizer (T : Set (Equiv.Perm (Fin 3)))) ⊔ T ∧
    V ≤ normalizer (T : Set (Equiv.Perm (Fin 3))) ⊓ TauCeti.fixedSubgroup F ∧
    normalizer (T : Set (Equiv.Perm (Fin 3))) = T ⊔ V ∧
    Nontrivial (↥(normalizer (A : Set (Equiv.Perm (Fin 3)))) ⧸
      T.subgroupOf (normalizer (A : Set (Equiv.Perm (Fin 3))))) := by
  have hcomm_fn : ∀ x y : Equiv.Perm (Fin 3),
      Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 → x * y = y * x := by decide
  have hNT := normalizer_eq_top (H := alternatingGroup (Fin 3))
  have hNA := normalizer_eq_top (H := (⊥ : Subgroup (Equiv.Perm (Fin 3))))
  refine ⟨⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| hcomm_fn x y
      (Equiv.Perm.mem_alternatingGroup.mp hx) (Equiv.Perm.mem_alternatingGroup.mp hy)⟩⟩,
    bot_le, by rw [hNA, hNT, top_inf_eq, top_sup_eq],
    by rw [hNT, TauCeti.fixedSubgroup_id, top_inf_eq]; exact le_top, ?_, ?_⟩
  · rw [hNT]; symm; rw [eq_top_iff]; intro σ _
    have hcases : ∀ τ : Equiv.Perm (Fin 3),
        Equiv.Perm.sign τ = 1 ∨ Equiv.Perm.sign (τ * Equiv.swap 0 1) = 1 := by decide
    rcases hcases σ with hT | hTV
    · exact mem_sup_left (Equiv.Perm.mem_alternatingGroup.mpr hT)
    · have hσ : ∀ τ : Equiv.Perm (Fin 3), τ = (τ * Equiv.swap 0 1) * Equiv.swap 0 1 := by decide
      exact hσ σ ▸ mul_mem (mem_sup_left (Equiv.Perm.mem_alternatingGroup.mpr hTV))
        (mem_sup_right (mem_zpowers _))
  · refine ⟨⟨1, QuotientGroup.mk ⟨Equiv.swap 0 1, hNA.symm ▸ mem_top _⟩, fun heq ↦ ?_⟩⟩
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp (mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp
        heq.symm))
    revert hsign; decide

end ConcreteWitnesses

end Subgroup
