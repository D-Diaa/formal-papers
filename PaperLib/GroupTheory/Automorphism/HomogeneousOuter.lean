/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.RepresentationTheory.Langlands.DualGroup

import Mathlib.GroupTheory.Perm.Fin

/-!
# Homogeneous Automorphisms of Coset Spaces and Crossed Nonabelian $H^1$ Exactness

For a subgroup $H \le G$, the group of $G$-equivariant automorphisms of the right coset space
$H \backslash G$ is canonically opposite-isomorphic (and via inversion isomorphic) to the
normalizer quotient $\mathcal{A}_H(G) \coloneqq N_G(H) / H$ (`PaperLib.Subgroup.homogeneousAut`).
Conjugation in $N_G(H)$ induces a canonical homomorphism into outer automorphisms
$\mathcal{A}_H(G) \to \mathrm{Out}(H)$ (`PaperLib.Subgroup.homogeneousOutHom`) whose kernel is
canonically isomorphic to $Z_G(H) / (H \cap Z_G(H))$
(`PaperLib.Subgroup.centralizerQuotientEquivHomogeneousInnerAutKer`).

Complementing this structural sequence, we formalize pointed nonabelian crossed $1$-cohomology sets
`PaperLib.SemidirectProduct.CrossedH1` and establish the six-term exactness properties for any
$\Gamma$-stable normal subgroup $K \trianglelefteq E$: the coboundary map
$(E / K)^\Gamma \to H^1(\Gamma, K)$ characterizes the kernel of $H^1(\Gamma, K) \to H^1(\Gamma, E)$,
and the image of $H^1(\Gamma, K) \to H^1(\Gamma, E)$ equals the kernel of
$H^1(\Gamma, E) \to H^1(\Gamma, E / K)$. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Subgroup.homogeneousAut`, `PaperLib.Subgroup.homogeneousAutMk`,
  `PaperLib.Subgroup.homogeneousOutHom`, `PaperLib.Subgroup.homogeneousInnerAutKer`,
  `PaperLib.Subgroup.homogeneousOutRange`: normalizer quotient $N_G(H) / H$ and its canonical outer
  automorphism representation into `MulAut.OutAut H`.
* `PaperLib.Subgroup.centralizerToHomogeneousInnerAutKer`,
  `PaperLib.Subgroup.centralizerQuotientEquivHomogeneousInnerAutKer`: canonical group isomorphism
  $Z_G(H) / (H \cap Z_G(H)) \simeq^\ast \ker(N_G(H)/H \to \mathrm{Out}(H))$.
* `PaperLib.Subgroup.homogeneousAutCongr`: functorial isomorphism of homogeneous automorphism groups
  under subgroup-preserving group equivalences.
* `PaperLib.Subgroup.threeCycleFinThree`, `PaperLib.Subgroup.rotThreePermSubgroup`: alternating
  $3$-cycle subgroup $A_3 \le S_3$ witnessing nontrivial outer automorphism range.
* `PaperLib.Subgroup.restrictAutAction`, `PaperLib.Subgroup.quotientAutAction`: restricted and
  quotient group-automorphism actions on a $\Gamma$-stable normal subgroup $K \trianglelefteq E$.
* `PaperLib.SemidirectProduct.CrossedH1`, `PaperLib.SemidirectProduct.CrossedH1.mk`,
  `PaperLib.SemidirectProduct.CrossedH1.map`,
  `PaperLib.SemidirectProduct.CrossedH1.connectingToSubgroup`: pointed nonabelian $1$-cohomology
  set $H^1(\Gamma, H)$, functorial pushforward, and connecting coboundary map.

## Main results

* `PaperLib.Subgroup.mem_homogeneousInnerAutKer_mk_iff`: centralizer characterization of the
  inner homogeneous kernel.
* `PaperLib.Subgroup.homogeneousOutHom_homogeneousAutCongr`: compatibility of
  `PaperLib.Subgroup.homogeneousAutCongr` with `MulAut.OutAut.congr`.
* `PaperLib.Subgroup.nontrivial_homogeneousOutRange_rotThreePermSubgroup`: nontriviality of the
  outer automorphism range for $A_3 \le S_3$.
* `PaperLib.SemidirectProduct.CrossedH1.mk_eq_one_iff`: triviality criterion in
  `PaperLib.SemidirectProduct.CrossedH1`.
* `PaperLib.SemidirectProduct.CrossedH1.connectingToSubgroup_mk`: representative formula for the
  connecting coboundary map.
* `PaperLib.SemidirectProduct.CrossedH1.map_subtype_eq_one_iff_exists_fixedQuotient`: exactness of
  $(E / K)^\Gamma \to H^1(\Gamma, K) \to H^1(\Gamma, E)$.
* `PaperLib.SemidirectProduct.CrossedH1.map_quotientMk_eq_one_iff_mem_range`: exactness of
  $H^1(\Gamma, K) \to H^1(\Gamma, E) \to H^1(\Gamma, E / K)$.
* `PaperLib.SemidirectProduct.CrossedH1.map_surjective_of_retraction`: surjectivity on $H^1$ under
  an equivariant group retraction.

## References

* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer-Verlag, 1996,
  doi:10.1007/978-1-4419-8594-1.
* J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Springer-Verlag, 1995,
  doi:10.1007/978-1-4612-4176-8.
* K. S. Brown, *Cohomology of Groups*, Springer-Verlag, 1982,
  doi:10.1007/978-1-4684-9327-6.
* S. Lang, *Algebra*, 3rd ed., Springer-Verlag, 2002,
  doi:10.1007/978-1-4613-0041-0.

## Tags

normalizer, outer automorphism, coset space, crossed cocycle, nonabelian group cohomology
-/

public section

namespace PaperLib.Subgroup

open _root_.Subgroup

section HomogeneousAut

variable {G : Type*} [Group G] (H : _root_.Subgroup G)

/-- The **homogeneous automorphism group** `N_G(H) ⧸ H` associated with the coset space `H \ G`. -/
abbrev homogeneousAut : Type _ :=
  normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G))

/-- Canonical quotient homomorphism `N_G(H) →* H.homogeneousAut`. -/
def homogeneousAutMk : normalizer (H : Set G) →* homogeneousAut H :=
  QuotientGroup.mk' (H.subgroupOf (normalizer (H : Set G)))

@[simp]
theorem homogeneousAutMk_apply (n : normalizer (H : Set G)) :
    homogeneousAutMk H n = QuotientGroup.mk n :=
  (rfl)

/-- Surjectivity of `PaperLib.Subgroup.homogeneousAutMk`. -/
theorem homogeneousAutMk_surjective : Function.Surjective (homogeneousAutMk H) :=
  QuotientGroup.mk'_surjective _

/-- The kernel of `PaperLib.Subgroup.homogeneousAutMk` is `H` viewed inside `N_G(H)`. -/
@[simp]
theorem ker_homogeneousAutMk :
    (homogeneousAutMk H).ker = H.subgroupOf (normalizer (H : Set G)) :=
  QuotientGroup.ker_mk' _

/-- Elements of `H` inside `N_G(H)` act on `H` by inner automorphisms `MulAut.conj`. -/
theorem normalizerMonoidHom_of_mem (h : H) :
    H.normalizerMonoidHom ⟨h.1, H.le_normalizer h.2⟩ = MulAut.conj h := by
  ext x
  rfl

/-- `H` inside `N_G(H)` maps trivially under `MulAut.outAutMk H ∘ H.normalizerMonoidHom`. -/
theorem subgroupOf_le_ker_outAutMk_comp_normalizerMonoidHom :
    H.subgroupOf (normalizer (H : Set G)) ≤
      ((MulAut.outAutMk H).comp H.normalizerMonoidHom).ker := by
  intro n hn
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
    normalizerMonoidHom_of_mem H ⟨n.1, hn⟩, MulAut.outAutMk_conj]

/-- **Canonical outer representation** `N_G(H) ⧸ H →* MulAut.OutAut H` induced by conjugation in
`N_G(H)`. -/
def homogeneousOutHom : homogeneousAut H →* MulAut.OutAut H :=
  QuotientGroup.lift (H.subgroupOf (normalizer (H : Set G)))
    ((MulAut.outAutMk H).comp H.normalizerMonoidHom)
    (subgroupOf_le_ker_outAutMk_comp_normalizerMonoidHom H)

@[simp, grind =]
theorem homogeneousOutHom_mk (n : normalizer (H : Set G)) :
    homogeneousOutHom H (QuotientGroup.mk n) = MulAut.outAutMk H (H.normalizerMonoidHom n) :=
  (rfl)

/-- The kernel subgroup `ker(N_G(H) ⧸ H →* OutAut H)` of homogeneous automorphisms acting by inner
automorphisms on `H`. -/
abbrev homogeneousInnerAutKer : _root_.Subgroup (homogeneousAut H) :=
  (homogeneousOutHom H).ker

/-- The image subgroup `im(N_G(H) ⧸ H →* OutAut H)` of outer automorphisms of `H` realized by
normalizer conjugation in `G`. -/
abbrev homogeneousOutRange : _root_.Subgroup (MulAut.OutAut H) :=
  (homogeneousOutHom H).range

/-- A coset `[n] ∈ N_G(H) ⧸ H` acts on `H` by an inner automorphism if and only if `n` differs on
the left by an element of `H` from an element of `centralizer H`. -/
theorem mem_homogeneousInnerAutKer_mk_iff (n : normalizer (H : Set G)) :
    (QuotientGroup.mk n : homogeneousAut H) ∈ homogeneousInnerAutKer H ↔
      ∃ h ∈ H, h⁻¹ * (n : G) ∈ centralizer (H : Set G) := by
  rw [homogeneousInnerAutKer, MonoidHom.mem_ker, homogeneousOutHom_mk, MulAut.outAutMk_apply,
    QuotientGroup.eq_one_iff, MulAut.mem_innerAut_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    refine ⟨h.1, h.2, mem_centralizer_iff.mpr fun x hx ↦ ?_⟩
    have hx' : h.1 * x * h.1⁻¹ = n.1 * x * n.1⁻¹ :=
      congrArg Subtype.val (MulEquiv.congr_fun hh ⟨x, hx⟩)
    calc
      x * (h.1⁻¹ * n.1) = h.1⁻¹ * (h.1 * x * h.1⁻¹) * n.1 := by group
      _ = h.1⁻¹ * (n.1 * x * n.1⁻¹) * n.1 := by rw [hx']
      _ = (h.1⁻¹ * n.1) * x := by group
  · rintro ⟨h, hhH, hcent⟩
    refine ⟨⟨h, hhH⟩, MulEquiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
    have hc : x * (h⁻¹ * n.1) = (h⁻¹ * n.1) * x := mem_centralizer_iff.mp hcent x hx
    change h * x * h⁻¹ = n.1 * x * n.1⁻¹
    calc
      h * x * h⁻¹ = h * (x * (h⁻¹ * n.1)) * n.1⁻¹ := by group
      _ = h * ((h⁻¹ * n.1) * x) * n.1⁻¹ := by rw [hc]
      _ = n.1 * x * n.1⁻¹ := by group

/-- Canonical homomorphism `Z_G(H) →* ker(N_G(H) ⧸ H →* OutAut H)` induced by the inclusion
`Z_G(H) ≤ N_G(H)`. -/
def centralizerToHomogeneousInnerAutKer :
    centralizer (H : Set G) →* homogeneousInnerAutKer H where
  toFun c :=
    ⟨QuotientGroup.mk ⟨c.1, centralizer_le_normalizer (H : Set G) c.2⟩,
      (mem_homogeneousInnerAutKer_mk_iff H _).mpr ⟨1, H.one_mem, by simp [c.2]⟩⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp]
theorem coe_centralizerToHomogeneousInnerAutKer (c : centralizer (H : Set G)) :
    (centralizerToHomogeneousInnerAutKer H c : homogeneousAut H) =
      QuotientGroup.mk ⟨c.1, centralizer_le_normalizer (H : Set G) c.2⟩ :=
  (rfl)

/-- Every element of `PaperLib.Subgroup.homogeneousInnerAutKer H` is represented by an element of
`Z_G(H)`. -/
theorem centralizerToHomogeneousInnerAutKer_surjective :
    Function.Surjective (centralizerToHomogeneousInnerAutKer H) := by
  rintro ⟨x, hx⟩
  rcases QuotientGroup.mk_surjective x with ⟨n, rfl⟩
  obtain ⟨h, hhH, hc⟩ := (mem_homogeneousInnerAutKer_mk_iff H n).mp hx
  refine ⟨⟨h⁻¹ * n.1, hc⟩, Subtype.ext ?_⟩
  rw [coe_centralizerToHomogeneousInnerAutKer, QuotientGroup.eq]
  change (h⁻¹ * n.1)⁻¹ * n.1 ∈ H
  have heq : (h⁻¹ * n.1)⁻¹ * n.1 = n.1⁻¹ * h * (n.1⁻¹)⁻¹ := by group
  rw [heq]
  exact (mem_normalizer_iff.mp ((normalizer (H : Set G)).inv_mem n.2) h).mp hhH

/-- The kernel of `Z_G(H) →* PaperLib.Subgroup.homogeneousInnerAutKer H` is `H ∩ Z_G(H)`
(`H.subgroupOf Z_G(H)`). -/
@[simp]
theorem ker_centralizerToHomogeneousInnerAutKer :
    (centralizerToHomogeneousInnerAutKer H).ker = H.subgroupOf (centralizer (H : Set G)) := by
  ext c
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_centralizerToHomogeneousInnerAutKer,
    OneMemClass.coe_one, QuotientGroup.eq_one_iff, mem_subgroupOf, mem_subgroupOf]

/-- `H ∩ Z_G(H)` is normal in `Z_G(H)`. -/
scoped instance instNormalSubgroupOfCentralizer :
    (H.subgroupOf (centralizer (H : Set G))).Normal :=
  normal_subgroupOf_of_le_normalizer (centralizer_le_normalizer (H : Set G))

/-- **Centralizer quotient description of the inner homogeneous kernel**:
`Z_G(H) ⧸ (H ∩ Z_G(H)) ≃* ker(N_G(H) ⧸ H →* OutAut H)`. -/
noncomputable def centralizerQuotientEquivHomogeneousInnerAutKer :
    (centralizer (H : Set G) ⧸ H.subgroupOf (centralizer (H : Set G))) ≃*
      homogeneousInnerAutKer H :=
  (QuotientGroup.quotientMulEquivOfEq (ker_centralizerToHomogeneousInnerAutKer H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (centralizerToHomogeneousInnerAutKer H)
      (centralizerToHomogeneousInnerAutKer_surjective H))

@[simp]
theorem coe_centralizerQuotientEquivHomogeneousInnerAutKer_mk (c : centralizer (H : Set G)) :
    (centralizerQuotientEquivHomogeneousInnerAutKer H (QuotientGroup.mk c) : homogeneousAut H) =
      QuotientGroup.mk ⟨c.1, centralizer_le_normalizer (H : Set G) c.2⟩ :=
  (rfl)

end HomogeneousAut

section Functoriality

/-- Any group isomorphism `e : G₁ ≃* G₂` mapping `H₁` onto `H₂` maps `normalizer H₁` onto
`normalizer H₂`. -/
theorem map_normalizer_eq_of_map_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : _root_.Subgroup G₁} {H₂ : _root_.Subgroup G₂}
    (e : G₁ ≃* G₂) (he : H₁.map e.toMonoidHom = H₂) :
    (normalizer (H₁ : Set G₁)).map e.toMonoidHom = normalizer (H₂ : Set G₂) := by
  have hmem (u : G₁) : e u ∈ H₂ ↔ u ∈ H₁ := by
    rw [← he, mem_map]
    exact ⟨fun ⟨v, hv, hve⟩ ↦ e.injective hve ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  ext y
  rw [mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_normalizer_iff]
    intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    change e w ∈ H₂ ↔ e x * e w * (e x)⁻¹ ∈ H₂
    rw [← map_inv, ← map_mul, ← map_mul, hmem, hmem]
    exact mem_normalizer_iff.mp hx w
  · rw [mem_normalizer_iff]
    intro w
    rw [← hmem, ← hmem, map_mul, map_mul, map_inv, e.apply_symm_apply]
    exact mem_normalizer_iff.mp hy (e w)

/-- Group isomorphism `homogeneousAut H₁ ≃* homogeneousAut H₂` induced by `e : G₁ ≃* G₂` carrying
`H₁` onto `H₂`. -/
def homogeneousAutCongr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : _root_.Subgroup G₁} {H₂ : _root_.Subgroup G₂}
    (e : G₁ ≃* G₂) (he : H₁.map e.toMonoidHom = H₂) :
    homogeneousAut H₁ ≃* homogeneousAut H₂ :=
  let eN : normalizer (H₁ : Set G₁) ≃* normalizer (H₂ : Set G₂) :=
    (e.subgroupMap (normalizer (H₁ : Set G₁))).trans
      (MulEquiv.subgroupCongr (map_normalizer_eq_of_map_eq e he))
  QuotientGroup.congr (H₁.subgroupOf (normalizer (H₁ : Set G₁)))
    (H₂.subgroupOf (normalizer (H₂ : Set G₂))) eN <| by
      ext y
      rw [mem_map, mem_subgroupOf]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        change e x.1 ∈ H₂
        rw [← he]
        exact ⟨x.1, hx, rfl⟩
      · obtain ⟨u, hu, hue⟩ : y.1 ∈ H₁.map e.toMonoidHom := he.symm ▸ hy
        have huN : u ∈ normalizer (H₁ : Set G₁) := by
          have hyN : y.1 ∈ (normalizer (H₁ : Set G₁)).map e.toMonoidHom :=
            (map_normalizer_eq_of_map_eq e he).symm ▸ y.2
          obtain ⟨v, hv, hve⟩ := hyN
          exact e.injective (hue.trans hve.symm) ▸ hv
        exact ⟨⟨u, huN⟩, hu, Subtype.ext hue⟩

@[simp]
theorem homogeneousAutCongr_mk {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : _root_.Subgroup G₁} {H₂ : _root_.Subgroup G₂}
    (e : G₁ ≃* G₂) (he : H₁.map e.toMonoidHom = H₂)
    (n : normalizer (H₁ : Set G₁)) :
    homogeneousAutCongr e he (QuotientGroup.mk n) =
      QuotientGroup.mk ⟨e n.1, by
        rw [← map_normalizer_eq_of_map_eq e he]
        exact ⟨n.1, n.2, rfl⟩⟩ :=
  (rfl)

/-- `PaperLib.Subgroup.homogeneousAutCongr` intertwines `homogeneousOutHom` with
`MulAut.OutAut.congr`. -/
theorem homogeneousOutHom_homogeneousAutCongr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : _root_.Subgroup G₁} {H₂ : _root_.Subgroup G₂}
    (e : G₁ ≃* G₂) (he : H₁.map e.toMonoidHom = H₂)
    (x : homogeneousAut H₁) :
    homogeneousOutHom H₂ (homogeneousAutCongr e he x) =
      MulAut.OutAut.congr
        ((e.subgroupMap H₁).trans (MulEquiv.subgroupCongr he))
        (homogeneousOutHom H₁ x) := by
  rcases QuotientGroup.mk_surjective x with ⟨n, rfl⟩
  rw [homogeneousAutCongr_mk, homogeneousOutHom_mk, homogeneousOutHom_mk, MulAut.outAutMk_apply,
    MulAut.outAutMk_apply, MulAut.OutAut.congr_mk]
  congr 1
  ext ⟨h₂, hh₂⟩
  obtain ⟨h₁, hh₁, rfl⟩ : h₂ ∈ H₁.map e.toMonoidHom := he.symm ▸ hh₂
  let eH := (e.subgroupMap H₁).trans (MulEquiv.subgroupCongr he)
  have hsymm : eH.symm ⟨e h₁, hh₂⟩ = ⟨h₁, hh₁⟩ := by
    apply eH.injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  change e n.1 * e h₁ * (e n.1)⁻¹ =
    (eH (H₁.normalizerMonoidHom n (eH.symm ⟨e h₁, hh₂⟩))).1
  rw [hsymm]
  change e n.1 * e h₁ * (e n.1)⁻¹ = e (n.1 * h₁ * n.1⁻¹)
  simp [map_mul, map_inv]

end Functoriality

section PermFinThreeWitness

/-- The `3`-cycle `(0 1) * (1 2)` in `Equiv.Perm (Fin 3)`. -/
def threeCycleFinThree : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

/-- The cyclic `3`-subgroup `Z_{S_3}((0 1 2)) = ⟨(0 1 2)⟩ ≤ Equiv.Perm (Fin 3)`. -/
def rotThreePermSubgroup : _root_.Subgroup (Equiv.Perm (Fin 3)) :=
  centralizer {threeCycleFinThree}

/-- Transposition `Equiv.swap 0 1` normalizes `PaperLib.Subgroup.rotThreePermSubgroup`. -/
theorem swap_zero_one_mem_normalizer_rotThreePermSubgroup :
    Equiv.swap (0 : Fin 3) 1 ∈ normalizer (rotThreePermSubgroup : Set (Equiv.Perm (Fin 3))) := by
  rw [mem_normalizer_iff]
  have hall : ∀ h : Equiv.Perm (Fin 3),
      (threeCycleFinThree * h = h * threeCycleFinThree) ↔
        (threeCycleFinThree * (Equiv.swap 0 1 * h * (Equiv.swap 0 1)⁻¹) =
          (Equiv.swap 0 1 * h * (Equiv.swap 0 1)⁻¹) * threeCycleFinThree) := by decide
  intro h
  simp only [rotThreePermSubgroup, mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact hall h

/-- Conjugation by `Equiv.swap 0 1` induces a nontrivial outer automorphism of
`rotThreePermSubgroup`, proving `Nontrivial (homogeneousOutRange rotThreePermSubgroup)`. -/
theorem nontrivial_homogeneousOutRange_rotThreePermSubgroup :
    Nontrivial (homogeneousOutRange rotThreePermSubgroup) := by
  let τ : normalizer (rotThreePermSubgroup : Set (Equiv.Perm (Fin 3))) :=
    ⟨Equiv.swap 0 1, swap_zero_one_mem_normalizer_rotThreePermSubgroup⟩
  refine ⟨⟨1, ⟨homogeneousOutHom rotThreePermSubgroup (QuotientGroup.mk τ), ⟨_, rfl⟩⟩, ?_⟩⟩
  intro heq
  have h1 : homogeneousOutHom rotThreePermSubgroup (QuotientGroup.mk τ) = 1 :=
    (congrArg Subtype.val heq).symm
  rw [homogeneousOutHom_mk, MulAut.outAutMk_apply, QuotientGroup.eq_one_iff,
    MulAut.mem_innerAut_iff] at h1
  obtain ⟨⟨h, hh⟩, hconj⟩ := h1
  have hc_mem : threeCycleFinThree ∈ rotThreePermSubgroup :=
    mem_centralizer_iff.mpr fun _ hx ↦ hx ▸ rfl
  have hcomm : h * threeCycleFinThree * h⁻¹ = threeCycleFinThree := by
    have hc : threeCycleFinThree * h = h * threeCycleFinThree :=
      mem_centralizer_iff.mp hh threeCycleFinThree rfl
    calc
      h * threeCycleFinThree * h⁻¹ = (threeCycleFinThree * h) * h⁻¹ := by rw [hc]
      _ = threeCycleFinThree := by group
  have heval := congrArg Subtype.val (MulEquiv.congr_fun hconj ⟨threeCycleFinThree, hc_mem⟩)
  change h * threeCycleFinThree * h⁻¹ =
    Equiv.swap 0 1 * threeCycleFinThree * (Equiv.swap 0 1)⁻¹ at heval
  rw [hcomm] at heval
  have hne : threeCycleFinThree ≠
      Equiv.swap (0 : Fin 3) 1 * threeCycleFinThree * (Equiv.swap (0 : Fin 3) 1)⁻¹ := by
    decide
  exact hne heval

end PermFinThreeWitness

/-! ### Equivariant Subgroup and Quotient Actions -/

section EquivariantSubgroupActions

variable {Γ E : Type*} [Group Γ] [Group E] (φ : Γ →* MulAut E) (K : _root_.Subgroup E)

/-- Induced `Γ`-action `Γ →* MulAut K` on a `Γ`-stable subgroup `K ≤ E`. -/
def restrictAutAction (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K) : Γ →* MulAut K where
  toFun γ := ((φ γ).subgroupMap K).trans (MulEquiv.subgroupCongr (hK γ))
  map_one' := by
    ext x
    change (φ 1) x.1 = x.1
    rw [map_one, MulAut.one_apply]
  map_mul' γ₁ γ₂ := by
    ext x
    change (φ (γ₁ * γ₂)) x.1 = (φ γ₁) ((φ γ₂) x.1)
    rw [map_mul, MulAut.mul_apply]

@[simp, grind =]
theorem coe_restrictAutAction_apply (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K)
    (γ : Γ) (k : K) : (restrictAutAction φ K hK γ k : E) = φ γ k.1 :=
  (rfl)

/-- Induced `Γ`-action `Γ →* MulAut (E ⧸ K)` on the quotient by a `Γ`-stable normal subgroup
`K ◁ E`. -/
def quotientAutAction [K.Normal] (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K) :
    Γ →* MulAut (E ⧸ K) where
  toFun γ := QuotientGroup.congr K K (φ γ) (hK γ)
  map_one' := by
    ext x
    rcases QuotientGroup.mk_surjective x with ⟨e, rfl⟩
    change QuotientGroup.mk ((φ 1) e) = QuotientGroup.mk e
    rw [map_one, MulAut.one_apply]
  map_mul' γ₁ γ₂ := by
    ext x
    rcases QuotientGroup.mk_surjective x with ⟨e, rfl⟩
    change QuotientGroup.mk ((φ (γ₁ * γ₂)) e) = QuotientGroup.mk ((φ γ₁) ((φ γ₂) e))
    rw [map_mul, MulAut.mul_apply]

@[simp, grind =]
theorem quotientAutAction_mk [K.Normal] (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K)
    (γ : Γ) (e : E) :
    quotientAutAction φ K hK γ (QuotientGroup.mk e) = QuotientGroup.mk (φ γ e) :=
  (rfl)

end EquivariantSubgroupActions

end PaperLib.Subgroup

/-! ### Pointed Nonabelian Crossed $H^1$ and Short Exact Fiber Sequences -/

namespace PaperLib.SemidirectProduct

open _root_.SemidirectProduct (IsCrossedCocycle AreCrossedCohomologous
  isCrossedCocycle_const_one areCrossedCohomologous_iff isCrossedCocycle_iff)

section CrossedH1

variable {Γ H : Type*} [Group Γ] [Group H]

/-- Equivalence relation of crossed cohomology on crossed `1`-cocycles `Γ → H` with respect to
`φ : Γ →* MulAut H`. -/
def crossedCocycleSetoid (φ : Γ →* MulAut H) :
    Setoid {c : Γ → H // IsCrossedCocycle φ (MonoidHom.id Γ) c} where
  r c₁ c₂ := AreCrossedCohomologous φ (MonoidHom.id Γ) c₁.1 c₂.1
  iseqv :=
    ⟨fun c ↦ AreCrossedCohomologous.refl φ (MonoidHom.id Γ) c.1,
      fun h ↦ h.symm,
      fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- **Pointed nonabelian crossed $1$-cohomology set** $H^1(\Gamma, H)$ for an action
`φ : Γ →* MulAut H`. -/
def CrossedH1 (φ : Γ →* MulAut H) : Type _ :=
  Quotient (crossedCocycleSetoid φ)

namespace CrossedH1

/-- Cohomology class `[c] ∈ CrossedH1 φ` of a crossed `1`-cocycle `c : Γ → H`. -/
def mk {φ : Γ →* MulAut H} (c : Γ → H) (hc : IsCrossedCocycle φ (MonoidHom.id Γ) c) :
    CrossedH1 φ :=
  Quotient.mk (crossedCocycleSetoid φ) ⟨c, hc⟩

/-- Surjectivity of `PaperLib.SemidirectProduct.CrossedH1.mk`. -/
theorem exists_rep {φ : Γ →* MulAut H} (x : CrossedH1 φ) :
    ∃ (c : Γ → H) (hc : IsCrossedCocycle φ (MonoidHom.id Γ) c), x = mk c hc := by
  rcases Quotient.exists_rep x with ⟨⟨c, hc⟩, rfl⟩
  exact ⟨c, hc, rfl⟩

/-- Trivial basepoint class `1 ∈ CrossedH1 φ` represented by `γ ↦ 1`. -/
instance instOne (φ : Γ →* MulAut H) : One (CrossedH1 φ) where
  one := mk (fun _ ↦ 1) (isCrossedCocycle_const_one φ (MonoidHom.id Γ))

instance instInhabited (φ : Γ →* MulAut H) : Inhabited (CrossedH1 φ) := ⟨1⟩

/-- Definitional basepoint formula `1 = mk (fun _ ↦ 1) _`. -/
theorem one_def (φ : Γ →* MulAut H) :
    (1 : CrossedH1 φ) = mk (fun _ ↦ 1) (isCrossedCocycle_const_one φ (MonoidHom.id Γ)) :=
  (rfl)

/-- Equality of cohomology classes in `CrossedH1 φ` unfolds to `AreCrossedCohomologous`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {φ : Γ →* MulAut H} {c₁ c₂ : Γ → H}
    (hc₁ : IsCrossedCocycle φ (MonoidHom.id Γ) c₁)
    (hc₂ : IsCrossedCocycle φ (MonoidHom.id Γ) c₂) :
    mk c₁ hc₁ = mk c₂ hc₂ ↔ AreCrossedCohomologous φ (MonoidHom.id Γ) c₁ c₂ :=
  Quotient.eq

/-- A class `mk c hc` equals the basepoint `1 ∈ CrossedH1 φ` iff `c γ = h * (φ γ h)⁻¹` for some
`h : H`. -/
theorem mk_eq_one_iff {φ : Γ →* MulAut H} {c : Γ → H}
    (hc : IsCrossedCocycle φ (MonoidHom.id Γ) c) :
    mk c hc = 1 ↔ ∃ h : H, ∀ γ : Γ, c γ = h * (φ γ h)⁻¹ := by
  rw [eq_comm, one_def, mk_eq_mk_iff, areCrossedCohomologous_iff]
  exact exists_congr fun h ↦ forall_congr' fun γ ↦ by
    rw [MonoidHom.id_apply, mul_one]

/-- Pushing a crossed `1`-cocycle forward along a `Γ`-equivariant group homomorphism `f`. -/
lemma isCrossedCocycle_comp {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    {φ₁ : Γ →* MulAut H₁} {φ₂ : Γ →* MulAut H₂}
    (f : H₁ →* H₂) (hf : ∀ (γ : Γ) (x : H₁), f (φ₁ γ x) = φ₂ γ (f x))
    {c : Γ → H₁} (hc : IsCrossedCocycle φ₁ (MonoidHom.id Γ) c) :
    IsCrossedCocycle φ₂ (MonoidHom.id Γ) (f ∘ c) :=
  isCrossedCocycle_iff.mpr fun γ₁ γ₂ ↦ by
    simp only [Function.comp_apply, hc.map_mul γ₁ γ₂, map_mul, MonoidHom.id_apply, hf]

/-- Functorial pushforward `CrossedH1 φ₁ → CrossedH1 φ₂` along a `Γ`-equivariant group homomorphism
`f : H₁ →* H₂`. -/
def map {H₁ H₂ : Type*} [Group H₁] [Group H₂] {φ₁ : Γ →* MulAut H₁} {φ₂ : Γ →* MulAut H₂}
    (f : H₁ →* H₂) (hf : ∀ (γ : Γ) (x : H₁), f (φ₁ γ x) = φ₂ γ (f x)) :
    CrossedH1 φ₁ → CrossedH1 φ₂ :=
  Quotient.lift
    (fun c ↦ mk (f ∘ c.1) (isCrossedCocycle_comp f hf c.2))
    (fun c₁ c₂ hcoh ↦ (mk_eq_mk_iff _ _).mpr <| by
      obtain ⟨h, hh⟩ := areCrossedCohomologous_iff.mp hcoh
      exact areCrossedCohomologous_iff.mpr ⟨f h, fun γ ↦ by
        simp only [Function.comp_apply, hh γ, map_mul, map_inv, MonoidHom.id_apply, hf]⟩)

@[simp]
theorem map_mk {H₁ H₂ : Type*} [Group H₁] [Group H₂] {φ₁ : Γ →* MulAut H₁} {φ₂ : Γ →* MulAut H₂}
    (f : H₁ →* H₂) (hf : ∀ (γ : Γ) (x : H₁), f (φ₁ γ x) = φ₂ γ (f x))
    (c : Γ → H₁) (hc : IsCrossedCocycle φ₁ (MonoidHom.id Γ) c) :
    map f hf (mk c hc) = mk (f ∘ c) (isCrossedCocycle_comp f hf hc) :=
  (rfl)

@[simp]
theorem map_one {H₁ H₂ : Type*} [Group H₁] [Group H₂] {φ₁ : Γ →* MulAut H₁}
    {φ₂ : Γ →* MulAut H₂} (f : H₁ →* H₂)
    (hf : ∀ (γ : Γ) (x : H₁), f (φ₁ γ x) = φ₂ γ (f x)) :
    map f hf 1 = 1 := by
  rw [one_def, map_mk, mk_eq_one_iff]
  exact ⟨1, fun _ ↦ by simp⟩

/-- Functoriality of `CrossedH1.map` on the identity homomorphism. -/
@[simp]
theorem map_id (φ : Γ →* MulAut H) (x : CrossedH1 φ) :
    map (MonoidHom.id H) (fun _ _ ↦ rfl) x = x := by
  obtain ⟨c, hc, rfl⟩ := exists_rep x
  rfl

/-- Functoriality of `CrossedH1.map` under composition of `Γ`-equivariant homomorphisms. -/
theorem map_comp {H₁ H₂ H₃ : Type*} [Group H₁] [Group H₂] [Group H₃]
    {φ₁ : Γ →* MulAut H₁} {φ₂ : Γ →* MulAut H₂} {φ₃ : Γ →* MulAut H₃}
    (f : H₁ →* H₂) (hf : ∀ (γ : Γ) (x : H₁), f (φ₁ γ x) = φ₂ γ (f x))
    (g : H₂ →* H₃) (hg : ∀ (γ : Γ) (y : H₂), g (φ₂ γ y) = φ₃ γ (g y))
    (x : CrossedH1 φ₁) :
    map g hg (map f hf x) =
      map (g.comp f) (fun γ x ↦ by simp only [MonoidHom.comp_apply, hf, hg]) x := by
  obtain ⟨c, hc, rfl⟩ := exists_rep x
  rfl

/-- If `f : E →* Q` admits a `Γ`-equivariant group section `s : Q →* E` (`f.comp s = id`), then
`CrossedH1.map f` is surjective. -/
theorem map_surjective_of_retraction {E Q : Type*} [Group E] [Group Q]
    {φE : Γ →* MulAut E} {φQ : Γ →* MulAut Q}
    (f : E →* Q) (hf : ∀ (γ : Γ) (x : E), f (φE γ x) = φQ γ (f x))
    (s : Q →* E) (hs : ∀ (γ : Γ) (q : Q), s (φQ γ q) = φE γ (s q))
    (hsec : f.comp s = MonoidHom.id Q) :
    Function.Surjective (map f hf) := by
  intro y
  obtain ⟨c, hc, rfl⟩ := exists_rep y
  refine ⟨map s hs (mk c hc), ?_⟩
  rw [map_mk, map_mk, mk_eq_mk_iff, areCrossedCohomologous_iff]
  refine ⟨1, fun γ ↦ ?_⟩
  simp only [Function.comp_apply, MonoidHom.id_apply, one_mul]
  rw [_root_.map_one (φQ γ), inv_one, mul_one]
  exact (DFunLike.congr_fun hsec (c γ)).symm

section ShortExactSequence

variable {E : Type*} [Group E] (φ : Γ →* MulAut E) (K : _root_.Subgroup E)

/-- Equivariance of the subgroup inclusion `K.subtype : K →* E` with respect to
`PaperLib.Subgroup.restrictAutAction`. -/
lemma subtype_restrictAutAction_eq (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K)
    (γ : Γ) (x : K) :
    K.subtype (PaperLib.Subgroup.restrictAutAction φ K hK γ x) = φ γ (K.subtype x) :=
  PaperLib.Subgroup.coe_restrictAutAction_apply φ K hK γ x

variable [K.Normal]

/-- Equivariance of the quotient projection `QuotientGroup.mk' K : E →* E ⧸ K` with respect to
`PaperLib.Subgroup.quotientAutAction`. -/
lemma mk'_quotientAutAction_eq (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K)
    (γ : Γ) (e : E) :
    QuotientGroup.mk' K (φ γ e) =
      PaperLib.Subgroup.quotientAutAction φ K hK γ (QuotientGroup.mk' K e) :=
  (PaperLib.Subgroup.quotientAutAction_mk φ K hK γ e).symm

/-- If the coset `(e : E ⧸ K)` is fixed by `Γ`, then `γ ↦ e⁻¹ * φ γ e` takes values in `K` and
defines a crossed `1`-cocycle for `PaperLib.Subgroup.restrictAutAction φ K hK`. -/
def connectingCocycleOfQuotientFixed (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K)
    (e : E)
    (he : ∀ γ : Γ,
      PaperLib.Subgroup.quotientAutAction φ K hK γ (QuotientGroup.mk e) = QuotientGroup.mk e) :
    Γ → K :=
  fun γ ↦ ⟨e⁻¹ * φ γ e, by
    have hq := (he γ).symm
    rw [PaperLib.Subgroup.quotientAutAction_mk, QuotientGroup.eq] at hq
    exact hq⟩

@[simp]
theorem coe_connectingCocycleOfQuotientFixed (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K)
    (e : E)
    (he : ∀ γ : Γ,
      PaperLib.Subgroup.quotientAutAction φ K hK γ (QuotientGroup.mk e) = QuotientGroup.mk e)
    (γ : Γ) : (connectingCocycleOfQuotientFixed φ K hK e he γ : E) = e⁻¹ * φ γ e :=
  (rfl)

/-- The map `connectingCocycleOfQuotientFixed` satisfies the crossed `1`-cocycle equation for
`PaperLib.Subgroup.restrictAutAction φ K hK`. -/
theorem isCrossedCocycle_connectingCocycleOfQuotientFixed
    (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K) (e : E)
    (he : ∀ γ : Γ,
      PaperLib.Subgroup.quotientAutAction φ K hK γ (QuotientGroup.mk e) = QuotientGroup.mk e) :
    IsCrossedCocycle (PaperLib.Subgroup.restrictAutAction φ K hK) (MonoidHom.id Γ)
      (connectingCocycleOfQuotientFixed φ K hK e he) :=
  isCrossedCocycle_iff.mpr fun γ₁ γ₂ ↦ Subtype.ext <| by
    simp only [coe_connectingCocycleOfQuotientFixed, _root_.Subgroup.coe_mul, MonoidHom.id_apply,
      PaperLib.Subgroup.coe_restrictAutAction_apply, map_mul φ, _root_.MulAut.mul_apply,
      map_mul, map_inv]
    group

/-- **Nonabelian connecting coboundary map** `(E ⧸ K)^Γ → H^1(Γ, K)` sending a `Γ`-fixed quotient
element `q` (represented by `e : E`) to `[γ ↦ e⁻¹ * φ γ e]`. -/
noncomputable def connectingToSubgroup (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K) :
    {q : E ⧸ K // ∀ γ : Γ, PaperLib.Subgroup.quotientAutAction φ K hK γ q = q} →
      CrossedH1 (PaperLib.Subgroup.restrictAutAction φ K hK) :=
  fun q ↦
    let e : E := Quotient.out q.1
    have he : QuotientGroup.mk e = q.1 := Quotient.out_eq q.1
    mk (connectingCocycleOfQuotientFixed φ K hK e fun γ ↦ by rw [he]; exact q.2 γ)
      (isCrossedCocycle_connectingCocycleOfQuotientFixed φ K hK e _)

/-- Evaluating `connectingToSubgroup` at any representative `e : E` of a `Γ`-fixed coset
`QuotientGroup.mk e`. -/
theorem connectingToSubgroup_mk (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K) (e : E)
    (he : ∀ γ : Γ,
      PaperLib.Subgroup.quotientAutAction φ K hK γ (QuotientGroup.mk e) = QuotientGroup.mk e) :
    connectingToSubgroup φ K hK ⟨QuotientGroup.mk e, he⟩ =
      mk (connectingCocycleOfQuotientFixed φ K hK e he)
        (isCrossedCocycle_connectingCocycleOfQuotientFixed φ K hK e he) := by
  dsimp only [connectingToSubgroup]
  rw [mk_eq_mk_iff, areCrossedCohomologous_iff]
  have he₀ : QuotientGroup.mk (Quotient.out (QuotientGroup.mk e : E ⧸ K)) = QuotientGroup.mk e :=
    Quotient.out_eq _
  have hk_mem : (Quotient.out (QuotientGroup.mk e : E ⧸ K))⁻¹ * e ∈ K :=
    QuotientGroup.eq.mp he₀
  refine ⟨⟨((Quotient.out (QuotientGroup.mk e : E ⧸ K))⁻¹ * e)⁻¹, K.inv_mem hk_mem⟩,
    fun γ ↦ Subtype.ext ?_⟩
  simp only [_root_.Subgroup.coe_mul, _root_.Subgroup.coe_inv,
    coe_connectingCocycleOfQuotientFixed, MonoidHom.id_apply,
    PaperLib.Subgroup.coe_restrictAutAction_apply, map_mul, map_inv]
  group

/-- **Exactness at `H^1(Γ, K)`**: a class `y ∈ H^1(Γ, K)` maps to `1 ∈ H^1(Γ, E)` if and only if
`y` lies in the range of the connecting map `(E ⧸ K)^Γ → H^1(Γ, K)`. -/
theorem map_subtype_eq_one_iff_exists_fixedQuotient
    (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K)
    (y : CrossedH1 (PaperLib.Subgroup.restrictAutAction φ K hK)) :
    map (φ₂ := φ) K.subtype (subtype_restrictAutAction_eq φ K hK) y = 1 ↔
      ∃ q : {q : E ⧸ K // ∀ γ : Γ, PaperLib.Subgroup.quotientAutAction φ K hK γ q = q},
        connectingToSubgroup φ K hK q = y := by
  obtain ⟨c, hc, rfl⟩ := exists_rep y
  rw [map_mk, mk_eq_one_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    have hfix : ∀ γ : Γ,
        PaperLib.Subgroup.quotientAutAction φ K hK γ (QuotientGroup.mk e⁻¹) =
          QuotientGroup.mk e⁻¹ := fun γ ↦ by
      rw [PaperLib.Subgroup.quotientAutAction_mk, QuotientGroup.eq]
      have hcγ : (c γ : E) = e * (φ γ e)⁻¹ := he γ
      have hcalc : (φ γ e⁻¹)⁻¹ * e⁻¹ = (c γ : E)⁻¹ := by
        rw [map_inv, inv_inv, hcγ]
        group
      rw [hcalc]
      exact K.inv_mem (c γ).2
    refine ⟨⟨QuotientGroup.mk e⁻¹, hfix⟩, ?_⟩
    rw [connectingToSubgroup_mk, mk_eq_mk_iff, areCrossedCohomologous_iff]
    refine ⟨1, fun γ ↦ Subtype.ext ?_⟩
    have hcγ : (c γ : E) = e * (φ γ e)⁻¹ := he γ
    simp only [coe_connectingCocycleOfQuotientFixed, MonoidHom.id_apply, _root_.map_one, one_mul,
      inv_one, mul_one, map_inv, inv_inv, hcγ]
  · rintro ⟨⟨q₀, hq₀⟩, hq⟩
    rcases QuotientGroup.mk_surjective q₀ with ⟨e, rfl⟩
    rw [connectingToSubgroup_mk, mk_eq_mk_iff, areCrossedCohomologous_iff] at hq
    obtain ⟨k, hk⟩ := hq
    refine ⟨k.1 * e⁻¹, fun γ ↦ ?_⟩
    have hkγ := congrArg Subtype.val (hk γ)
    simp only [_root_.Subgroup.coe_mul, _root_.Subgroup.coe_inv,
      coe_connectingCocycleOfQuotientFixed, MonoidHom.id_apply,
      PaperLib.Subgroup.coe_restrictAutAction_apply] at hkγ
    change (c γ : E) = k.1 * e⁻¹ * (φ γ (k.1 * e⁻¹))⁻¹
    rw [hkγ, map_mul, map_inv, mul_inv_rev, inv_inv]
    group

/-- **Exactness at `H^1(Γ, E)`**: for a `Γ`-stable normal subgroup `K ◁ E`, a cohomology class
`x ∈ H^1(Γ, E)` maps to `1 ∈ H^1(Γ, E ⧸ K)` if and only if `x` lies in the image of
`H^1(Γ, K) → H^1(Γ, E)`. -/
theorem map_quotientMk_eq_one_iff_mem_range
    (hK : ∀ γ : Γ, K.map (φ γ).toMonoidHom = K) (x : CrossedH1 φ) :
    map (φ₂ := PaperLib.Subgroup.quotientAutAction φ K hK) (QuotientGroup.mk' K)
        (mk'_quotientAutAction_eq φ K hK) x = 1 ↔
      x ∈ Set.range (map (φ₂ := φ) K.subtype (subtype_restrictAutAction_eq φ K hK)) := by
  obtain ⟨c, hc, rfl⟩ := exists_rep x
  rw [map_mk, mk_eq_one_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    rcases QuotientGroup.mk_surjective q with ⟨e, rfl⟩
    let c' : Γ → E := fun γ ↦ e⁻¹ * c γ * φ γ e
    have hcoh : AreCrossedCohomologous φ (MonoidHom.id Γ) c c' :=
      areCrossedCohomologous_iff.mpr ⟨e⁻¹, fun γ ↦ by simp [c', mul_assoc]⟩
    have hc' : IsCrossedCocycle φ (MonoidHom.id Γ) c' :=
      hcoh.isCrossedCocycle_iff.mp hc
    have hmem : ∀ γ : Γ, c' γ ∈ K := fun γ ↦ by
      have hqγ := hq γ
      simp only [Function.comp_apply, QuotientGroup.mk'_apply,
        PaperLib.Subgroup.quotientAutAction_mk] at hqγ
      have h1 : QuotientGroup.mk (c' γ) = (1 : E ⧸ K) := by
        change QuotientGroup.mk (e⁻¹ * c γ * φ γ e) = 1
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hqγ]
        group
      exact (QuotientGroup.eq_one_iff _).mp h1
    let cK : Γ → K := fun γ ↦ ⟨c' γ, hmem γ⟩
    have hcK : IsCrossedCocycle (PaperLib.Subgroup.restrictAutAction φ K hK) (MonoidHom.id Γ) cK :=
      isCrossedCocycle_iff.mpr fun γ₁ γ₂ ↦ Subtype.ext <| by
        simpa [cK, PaperLib.Subgroup.coe_restrictAutAction_apply] using hc'.map_mul γ₁ γ₂
    refine ⟨mk cK hcK, ?_⟩
    rw [map_mk, mk_eq_mk_iff]
    exact hcoh.symm
  · rintro ⟨y, hy⟩
    obtain ⟨cK, hcK, rfl⟩ := exists_rep y
    rw [map_mk, mk_eq_mk_iff] at hy
    obtain ⟨e, he⟩ := areCrossedCohomologous_iff.mp hy
    refine ⟨QuotientGroup.mk e, fun γ ↦ ?_⟩
    simp only [Function.comp_apply, QuotientGroup.mk'_apply,
      PaperLib.Subgroup.quotientAutAction_mk]
    rw [he γ]
    change QuotientGroup.mk (e * (cK γ).1 * (φ γ e)⁻¹) =
      QuotientGroup.mk e * (QuotientGroup.mk (φ γ e))⁻¹
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      (QuotientGroup.eq_one_iff _).mpr (cK γ).2, mul_one]

end ShortExactSequence

end CrossedH1

end CrossedH1

end PaperLib.SemidirectProduct
