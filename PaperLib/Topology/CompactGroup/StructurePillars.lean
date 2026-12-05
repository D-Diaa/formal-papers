module

public import PaperLib.Topology.Algebra.SemidirectProduct
public import PaperLib.Topology.CompactGroup.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.GroupTheory.Subgroup.Simple

import PaperLib.Topology.CompactGroup.PeterWeyl.LeeSupplement
import PaperLib.Topology.CompactGroup.PeterWeyl.LeviMalcev
import PaperLib.Topology.CompactGroup.PeterWeyl.SimpleLieProduct
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Global Structure Pillars for Connected and General Compact Groups

This module formalizes the global structure theory of connected and general compact Hausdorff
topological groups (Hofmann and Morris, *The Structure of Compact Groups*, Chapter 9; Lee, 1968):

1. **Characteristic central-commutator intersections and central-quotient splittings**
   (`Subgroup.isTopCharacteristic_commutator`, `TopologicalGroup.centralIntersectionQuotientEquiv`).
2. **Closed normal subproduct rigidity of simple topological group products**
   (`Subgroup.piSubproduct`, `TopologicalGroup.eq_subproduct_of_isClosed_normal_pi`).
3. **Levi--Mal'cev, semisimple center-quotient, and Lee supplement pillars**:
   `TopologicalGroup.connected_compact_levi_malcev`,
   `TopologicalGroup.semisimple_connected_compact_quotient_center`,
   `TopologicalGroup.compact_group_lee_supplement`, and their product and Birkhoff semidirect
   quotient decompositions (`leviMalcevQuotientEquiv`, `leeSemidirectEquiv`).
4. **Abelian and profinite witnesses and sharpness of Hausdorffness** (`Circle`, `CantorGroup`,
   `IndiscretePerm3`).
-/

public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology commutatorElement

universe u

/-! ### 1. Characteristic Intersections and Central-Intersection Quotient Splittings -/

namespace Subgroup

section CharacteristicIntersection

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The algebraic commutator subgroup $[G, G]$ is topologically characteristic in $G$. -/
theorem isTopCharacteristic_commutator :
    TauCeti.IsTopCharacteristic G (_root_.commutator G) :=
  (inferInstance : (_root_.commutator G).Characteristic).isTopCharacteristic

/-- In any topological group $G$, the intersection $Z_0(G) \cap [G, G]$ of the connected center and
the commutator subgroup is topologically characteristic in $G$. -/
theorem isTopCharacteristic_centerConnectedComponent_inf_commutator [IsTopologicalGroup G] :
    TauCeti.IsTopCharacteristic G (centerConnectedComponent G ⊓ _root_.commutator G) :=
  (isTopCharacteristic_centerConnectedComponent G).inf (isTopCharacteristic_commutator G)

/-- The intersection $Z_0(G) \cap [G, G]$ is contained in `Subgroup.center G`. -/
theorem centerConnectedComponent_inf_commutator_le_center [IsTopologicalGroup G] :
    centerConnectedComponent G ⊓ _root_.commutator G ≤ center G :=
  inf_le_left.trans (centerConnectedComponent_le_center G)

variable {G} in
/-- If $H$ is a normal subgroup of a topological group $G$, then the embedded central-commutator
intersection $(Z_0(H) \cap [H, H]).\mathrm{map}\,H.\mathrm{subtype}$ is normal in the ambient
group $G$. -/
theorem normal_map_centerConnectedComponent_inf_commutator [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal] :
    ((centerConnectedComponent H ⊓ _root_.commutator H).map H.subtype).Normal :=
  (isTopCharacteristic_centerConnectedComponent_inf_commutator H).map_subtype_normal

end CharacteristicIntersection

/-- If $N$ is a normal subgroup of $G$ and $N \vee H = \top$, then every element of $G$ factors as
$n h$ with $n \in N$ and $h \in H$. -/
theorem exists_mul_eq_of_normal_of_sup_eq_top {G : Type*} [Group G] {N H : Subgroup G}
    [hN : N.Normal] (hNH : N ⊔ H = ⊤) (g : G) :
    ∃ n ∈ N, ∃ h ∈ H, n * h = g := by
  let M : Subgroup G :=
    { carrier := {x : G | ∃ n ∈ N, ∃ h ∈ H, n * h = x}
      one_mem' := ⟨1, N.one_mem, 1, H.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro a b ⟨n₁, hn₁, h₁, hh₁, rfl⟩ ⟨n₂, hn₂, h₂, hh₂, rfl⟩
        exact ⟨n₁ * (h₁ * n₂ * h₁⁻¹), N.mul_mem hn₁ (hN.conj_mem n₂ hn₂ h₁),
          h₁ * h₂, H.mul_mem hh₁ hh₂, by group⟩
      inv_mem' := by
        rintro a ⟨n, hn, h, hh, rfl⟩
        exact ⟨h⁻¹ * n⁻¹ * (h⁻¹)⁻¹, hN.conj_mem n⁻¹ (N.inv_mem hn) h⁻¹,
          h⁻¹, H.inv_mem hh, by group⟩ }
  have htop : (⊤ : Subgroup G) ≤ M :=
    hNH ▸ sup_le (fun n hn ↦ ⟨n, hn, 1, H.one_mem, mul_one n⟩)
      (fun h hh ↦ ⟨1, N.one_mem, h, hh, one_mul h⟩)
  exact htop (mem_top g)

/-- If $N$ is a normal subgroup of $G$ and $N \vee H = \top$, then the setwise product
$(N : \mathrm{Set}\,G) * (H : \mathrm{Set}\,G)$ equals `Set.univ`. -/
theorem coe_mul_coe_eq_univ_of_normal_of_sup_eq_top {G : Type*} [Group G] {N H : Subgroup G}
    [N.Normal] (hNH : N ⊔ H = ⊤) :
    (N : Set G) * (H : Set G) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun g ↦
    let ⟨n, hn, h, hh, heq⟩ := exists_mul_eq_of_normal_of_sup_eq_top hNH g
    ⟨n, hn, h, hh, heq⟩

end Subgroup

namespace TopologicalGroup

private theorem totallyDisconnectedSpace_of_continuous_injective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TotallyDisconnectedSpace Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) : TotallyDisconnectedSpace X :=
  ⟨fun s _ hs _ hx _ hy ↦ hinj <|
    TotallyDisconnectedSpace.isTotallyDisconnected_univ (f '' s) (Set.subset_univ _)
      (hs.image f hf.continuousOn) ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩⟩

private noncomputable def continuousMulEquivOfBijectiveCompactToT2 {A B : Type*} [Group A]
    [Group B] [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [T2Space B]
    (f : A →ₜ* B) (hf : Function.Bijective f) : A ≃ₜ* B :=
  let e : A ≃* B := MulEquiv.ofBijective f.toMonoidHom hf
  let h : A ≃ₜ B := f.continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
  { e with continuous_toFun := f.continuous, continuous_invFun := h.symm.continuous }

private noncomputable def quotientSubgroupLiftHom {G : Type*} [Group G] [TopologicalSpace G]
    (H N : Subgroup G) [N.Normal] : (H ⧸ N.subgroupOf H) →ₜ* (G ⧸ N) :=
  ⟨QuotientGroup.lift (N.subgroupOf H) ((QuotientGroup.mk' N).comp H.subtype) fun x hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact hx,
   (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp continuous_subtype_val)⟩

private theorem quotientSubgroupLiftHom_mk {G : Type*} [Group G] [TopologicalSpace G]
    (H N : Subgroup G) [N.Normal] (x : H) :
    quotientSubgroupLiftHom H N (QuotientGroup.mk x) = (QuotientGroup.mk (x : G) : G ⧸ N) :=
  (rfl)

section CentralIntersectionQuotient

/-- General central-intersection quotient isomorphism under standard Lean axioms: if $G$ is a
compact Hausdorff topological group and $Z, K \trianglelefteq G$ are closed normal subgroups with
$Z \le Z(G)$ and $Z \vee K = \top$, then setting $\Delta = Z \cap K$, the multiplication map
$(z \Delta, k \Delta) \mapsto (z k) \Delta$ is a topological group isomorphism
`((Z ⧸ Δ.comap Z.subtype) × (K ⧸ Δ.comap K.subtype)) ≃ₜ* (G ⧸ Δ)`. -/
noncomputable def centralIntersectionQuotientEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Z K : Subgroup G) [Z.Normal] [K.Normal]
    (hZ_closed : IsClosed (Z : Set G)) (hK_closed : IsClosed (K : Set G))
    (hZ_center : Z ≤ Subgroup.center G) (hZK_sup : Z ⊔ K = ⊤) :
    ((Z ⧸ (Z ⊓ K).subgroupOf Z) × (K ⧸ (Z ⊓ K).subgroupOf K)) ≃ₜ* (G ⧸ (Z ⊓ K)) := by
  let Δ : Subgroup G := Z ⊓ K
  have hΔ_closed : IsClosed (Δ : Set G) := hZ_closed.inter hK_closed
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_closed.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  let fZ := quotientSubgroupLiftHom Z Δ
  let fK := quotientSubgroupLiftHom K Δ
  let μ_hom : (Z ⧸ Δ.comap Z.subtype) × (K ⧸ Δ.comap K.subtype) →* G ⧸ Δ :=
    { toFun := fun p ↦ fZ p.1 * fK p.2
      map_one' := by change fZ 1 * fK 1 = 1; rw [map_one, map_one, mul_one]
      map_mul' := by
        rintro ⟨qz₁, qk₁⟩ ⟨qz₂, qk₂⟩
        obtain ⟨z₁, rfl⟩ := QuotientGroup.mk_surjective qz₁
        obtain ⟨k₁, rfl⟩ := QuotientGroup.mk_surjective qk₁
        obtain ⟨z₂, rfl⟩ := QuotientGroup.mk_surjective qz₂
        obtain ⟨k₂, rfl⟩ := QuotientGroup.mk_surjective qk₂
        have hcomm : (k₁ : G) * (z₂ : G) = (z₂ : G) * (k₁ : G) :=
          Subgroup.mem_center_iff.mp (hZ_center z₂.2) (k₁ : G)
        change (QuotientGroup.mk' Δ (z₁ * z₂ : Z)) * (QuotientGroup.mk' Δ (k₁ * k₂ : K)) =
          (QuotientGroup.mk' Δ (z₁ : G) * QuotientGroup.mk' Δ (k₁ : G)) *
            (QuotientGroup.mk' Δ (z₂ : G) * QuotientGroup.mk' Δ (k₂ : G))
        simp only [Subgroup.coe_mul, ← map_mul]
        congr 1
        calc
          (z₁ : G) * (z₂ : G) * ((k₁ : G) * (k₂ : G))
              = (z₁ : G) * ((z₂ : G) * (k₁ : G)) * (k₂ : G) := by group
          _ = (z₁ : G) * ((k₁ : G) * (z₂ : G)) * (k₂ : G) := by rw [hcomm]
          _ = (z₁ : G) * (k₁ : G) * ((z₂ : G) * (k₂ : G)) := by group }
  let μ : ((Z ⧸ Δ.comap Z.subtype) × (K ⧸ Δ.comap K.subtype)) →ₜ* (G ⧸ Δ) :=
    ⟨μ_hom, (fZ.continuous.comp continuous_fst).mul (fK.continuous.comp continuous_snd)⟩
  refine continuousMulEquivOfBijectiveCompactToT2 μ ⟨?_, ?_⟩
  · change Function.Injective μ_hom
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨qz, qk⟩ hker
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective qz
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective qk
    have hmem : (z : G) * (k : G) ∈ Δ := (QuotientGroup.eq_one_iff _).mp
      ((map_mul (QuotientGroup.mk' Δ) (z : G) (k : G)).trans (MonoidHom.mem_ker.mp hker))
    have hzK : (z : G) ∈ K :=
      (by group : (z : G) = ((z : G) * (k : G)) * (k : G)⁻¹) ▸ K.mul_mem hmem.2 (K.inv_mem k.2)
    have hkZ : (k : G) ∈ Z :=
      (by group : (k : G) = (z : G)⁻¹ * ((z : G) * (k : G))) ▸ Z.mul_mem (Z.inv_mem z.2) hmem.1
    exact Prod.ext ((QuotientGroup.eq_one_iff z).mpr ⟨z.2, hzK⟩)
      ((QuotientGroup.eq_one_iff k).mpr ⟨hkZ, k.2⟩)
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, hz, k, hk, rfl⟩ := Subgroup.exists_mul_eq_of_normal_of_sup_eq_top hZK_sup g
    exact ⟨(QuotientGroup.mk ⟨z, hz⟩, QuotientGroup.mk ⟨k, hk⟩),
      (map_mul (QuotientGroup.mk' Δ) z k).symm⟩

@[simp, grind =]
theorem centralIntersectionQuotientEquiv_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Z K : Subgroup G) [Z.Normal] [K.Normal]
    (hZ_closed : IsClosed (Z : Set G)) (hK_closed : IsClosed (K : Set G))
    (hZ_center : Z ≤ Subgroup.center G) (hZK_sup : Z ⊔ K = ⊤) (z : Z) (k : K) :
    centralIntersectionQuotientEquiv Z K hZ_closed hK_closed hZ_center hZK_sup
      ((QuotientGroup.mk z : Z ⧸ (Z ⊓ K).subgroupOf Z),
        (QuotientGroup.mk k : K ⧸ (Z ⊓ K).subgroupOf K)) =
      (QuotientGroup.mk ((z : G) * (k : G)) : G ⧸ (Z ⊓ K)) :=
  (map_mul (QuotientGroup.mk' (Z ⊓ K)) (z : G) (k : G)).symm

/-- Internal subgroup product isomorphism inside $G / \Delta$: under the hypotheses of
`centralIntersectionQuotientEquiv`, the images $A = \pi(Z)$ and $S = \pi(K)$ in $G / \Delta$
satisfy $(a, s) \mapsto a s$ as a topological group isomorphism `A × S ≃ₜ* (G ⧸ Δ)`. -/
noncomputable def centralIntersectionInternalEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Z K : Subgroup G) [Z.Normal] [K.Normal]
    (hZ_closed : IsClosed (Z : Set G)) (hK_closed : IsClosed (K : Set G))
    (hZ_center : Z ≤ Subgroup.center G) (hZK_sup : Z ⊔ K = ⊤) :
    (↥(Z.map (QuotientGroup.mk' (Z ⊓ K))) × ↥(K.map (QuotientGroup.mk' (Z ⊓ K)))) ≃ₜ*
      (G ⧸ (Z ⊓ K)) := by
  let Δ : Subgroup G := Z ⊓ K
  have hΔ_closed : IsClosed (Δ : Set G) := hZ_closed.inter hK_closed
  let π : G →* G ⧸ Δ := QuotientGroup.mk' Δ
  have hA_closed : IsClosed ((Z.map π : Subgroup (G ⧸ Δ)) : Set (G ⧸ Δ)) := by
    change IsClosed (π '' (Z : Set G))
    exact (hZ_closed.isCompact.image QuotientGroup.continuous_mk).isClosed
  have hS_closed : IsClosed ((K.map π : Subgroup (G ⧸ Δ)) : Set (G ⧸ Δ)) := by
    change IsClosed (π '' (K : Set G))
    exact (hK_closed.isCompact.image QuotientGroup.continuous_mk).isClosed
  have : CompactSpace ↥(Z.map π) := isCompact_iff_compactSpace.mp hA_closed.isCompact
  have : CompactSpace ↥(K.map π) := isCompact_iff_compactSpace.mp hS_closed.isCompact
  have hA_center : Z.map π ≤ Subgroup.center (G ⧸ Δ) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (g * z) = QuotientGroup.mk (z * g)
    rw [Subgroup.mem_center_iff.mp (hZ_center hz) g]
  let μ_hom : ↥(Z.map π) × ↥(K.map π) →* G ⧸ Δ :=
    { toFun := fun p ↦ (p.1 : G ⧸ Δ) * (p.2 : G ⧸ Δ)
      map_one' := mul_one 1
      map_mul' := fun p q ↦ by
        have hcomm : (p.2 : G ⧸ Δ) * (q.1 : G ⧸ Δ) = (q.1 : G ⧸ Δ) * (p.2 : G ⧸ Δ) :=
          Subgroup.mem_center_iff.mp (hA_center q.1.2) (p.2 : G ⧸ Δ)
        calc
          ((p.1 : G ⧸ Δ) * (q.1 : G ⧸ Δ)) * ((p.2 : G ⧸ Δ) * (q.2 : G ⧸ Δ))
              = (p.1 : G ⧸ Δ) * ((q.1 : G ⧸ Δ) * (p.2 : G ⧸ Δ)) * (q.2 : G ⧸ Δ) := by group
          _ = (p.1 : G ⧸ Δ) * ((p.2 : G ⧸ Δ) * (q.1 : G ⧸ Δ)) * (q.2 : G ⧸ Δ) := by rw [hcomm]
          _ = ((p.1 : G ⧸ Δ) * (p.2 : G ⧸ Δ)) * ((q.1 : G ⧸ Δ) * (q.2 : G ⧸ Δ)) := by group }
  let μ : (↥(Z.map π) × ↥(K.map π)) →ₜ* (G ⧸ Δ) :=
    ⟨μ_hom, (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)⟩
  refine continuousMulEquivOfBijectiveCompactToT2 μ ⟨?_, ?_⟩
  · change Function.Injective μ_hom
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨⟨_, ⟨z, hz, rfl⟩⟩, ⟨_, ⟨k, hk, rfl⟩⟩⟩ hker
    have hmem : z * k ∈ Δ := (QuotientGroup.eq_one_iff (z * k)).mp
      ((map_mul π z k).trans (MonoidHom.mem_ker.mp hker))
    have hzK : z ∈ K :=
      (by group : z = (z * k) * k⁻¹) ▸ K.mul_mem hmem.2 (K.inv_mem hk)
    have hkZ : k ∈ Z :=
      (by group : k = z⁻¹ * (z * k)) ▸ Z.mul_mem (Z.inv_mem hz) hmem.1
    exact Prod.ext (Subtype.ext ((QuotientGroup.eq_one_iff z).mpr ⟨hz, hzK⟩))
      (Subtype.ext ((QuotientGroup.eq_one_iff k).mpr ⟨hkZ, hk⟩))
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, hz, k, hk, rfl⟩ := Subgroup.exists_mul_eq_of_normal_of_sup_eq_top hZK_sup g
    exact ⟨(⟨π z, Subgroup.mem_map_of_mem π hz⟩, ⟨π k, Subgroup.mem_map_of_mem π hk⟩),
      (map_mul π z k).symm⟩

@[simp, grind =]
theorem centralIntersectionInternalEquiv_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Z K : Subgroup G) [Z.Normal] [K.Normal]
    (hZ_closed : IsClosed (Z : Set G)) (hK_closed : IsClosed (K : Set G))
    (hZ_center : Z ≤ Subgroup.center G) (hZK_sup : Z ⊔ K = ⊤)
    (a : ↥(Z.map (QuotientGroup.mk' (Z ⊓ K)))) (s : ↥(K.map (QuotientGroup.mk' (Z ⊓ K)))) :
    centralIntersectionInternalEquiv Z K hZ_closed hK_closed hZ_center hZK_sup (a, s) =
      (a : G ⧸ (Z ⊓ K)) * (s : G ⧸ (Z ⊓ K)) :=
  (rfl)

end CentralIntersectionQuotient

end TopologicalGroup

/-! ### 2. Subproducts and Closed Normal Subgroups of Simple Group Products -/

namespace Subgroup

section PiSubproduct

variable {I : Type*} (S : I → Type*) [∀ i, Group (S i)]

/-- Coordinate subproduct subgroup $\{x \in \prod_{i \in I} S_i : \forall i \notin J,\, x_i = 1\}$
supported on a subset $J \subseteq I$. -/
def piSubproduct (J : Set I) : Subgroup (∀ i, S i) where
  carrier := {x | ∀ i, i ∉ J → x i = 1}
  mul_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  one_mem' _ _ := rfl
  inv_mem' ha i hi := by simp [ha i hi]

/-- Definitional carrier of `Subgroup.piSubproduct`. -/
lemma piSubproduct_def (J : Set I) :
    (piSubproduct S J : Set (∀ i, S i)) = {x | ∀ i, i ∉ J → x i = 1} :=
  (rfl)

@[simp, grind =]
theorem mem_piSubproduct_iff {J : Set I} {x : ∀ i, S i} :
    x ∈ piSubproduct S J ↔ ∀ i, i ∉ J → x i = 1 :=
  Iff.rfl

@[simp]
theorem coe_piSubproduct (J : Set I) :
    (piSubproduct S J : Set (∀ i, S i)) = {x | ∀ i, i ∉ J → x i = 1} :=
  (rfl)

/-- Every coordinate subproduct `Subgroup.piSubproduct S J` is normal in `∀ i, S i`. -/
instance instNormalPiSubproduct (J : Set I) : (piSubproduct S J).Normal where
  conj_mem x hx g i hi := by simp [hx i hi]

/-- In a product of $T_1$ topological groups, every `Subgroup.piSubproduct S J` is closed. -/
instance isClosed_piSubproduct [∀ i, TopologicalSpace (S i)] [∀ i, T1Space (S i)] (J : Set I) :
    IsClosed (piSubproduct S J : Set (∀ i, S i)) := by
  have heq : (piSubproduct S J : Set (∀ i, S i)) =
      ⋂ (i : I) (_ : i ∉ J), (fun x : ∀ j, S j ↦ x i) ⁻¹' ({1} : Set (S i)) := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_apply i)

/-- Canonical topological group isomorphism `↥(piSubproduct S J) ≃ₜ* ∀ j : J, S j`. -/
noncomputable def piSubproductContinuousMulEquiv [∀ i, TopologicalSpace (S i)] (J : Set I) :
    ↥(piSubproduct S J) ≃ₜ* ∀ j : J, S j := by
  classical
  refine
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun y ↦ ⟨fun i ↦ if hi : i ∈ J then y ⟨i, hi⟩ else 1, fun i hi ↦ by simp [hi]⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by by_cases hi : i ∈ J <;> simp [hi, x.2 i]
      right_inv := fun y ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi]
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun j ↦ (continuous_apply j.1).comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun i ↦ by
          by_cases hi : i ∈ J
          · simpa [hi] using continuous_apply (⟨i, hi⟩ : J)
          · simpa [hi] using continuous_const) _ }

@[simp, grind =]
theorem piSubproductContinuousMulEquiv_apply [∀ i, TopologicalSpace (S i)] (J : Set I)
    (x : ↥(piSubproduct S J)) (j : J) :
    piSubproductContinuousMulEquiv S J x j = x.1 j.1 :=
  (rfl)

/-- Every `Subgroup.piSubproduct S J` of connected topological groups is connected. -/
instance instConnectedSpacePiSubproduct [∀ i, TopologicalSpace (S i)] [∀ i, ConnectedSpace (S i)]
    (J : Set I) : ConnectedSpace ↥(piSubproduct S J) :=
  (piSubproductContinuousMulEquiv S J).symm.surjective.connectedSpace
    (piSubproductContinuousMulEquiv S J).symm.continuous

/-- Canonical topological group isomorphism identifying the quotient
`(∀ i, S i) ⧸ piSubproduct S J` of compact Hausdorff topological groups with `∀ j : ↥Jᶜ, S j`. -/
noncomputable def quotientPiSubproductContinuousMulEquiv [∀ i, TopologicalSpace (S i)]
    [∀ i, CompactSpace (S i)] [∀ i, T2Space (S i)] (J : Set I) :
    ((∀ i, S i) ⧸ piSubproduct S J) ≃ₜ* ∀ j : ↥Jᶜ, S j := by
  let proj : (∀ i, S i) →* ∀ j : ↥Jᶜ, S j :=
    { toFun := fun x j ↦ x j.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let f_hom : ((∀ i, S i) ⧸ piSubproduct S J) →* ∀ j : ↥Jᶜ, S j :=
    QuotientGroup.lift (piSubproduct S J) proj fun x hx ↦ funext fun ⟨i, hi⟩ ↦ hx i hi
  have hf_cont : Continuous f_hom :=
    (QuotientGroup.isQuotientMap_mk (piSubproduct S J)).continuous_iff.mpr
      (continuous_pi fun j ↦ continuous_apply j.1)
  refine TopologicalGroup.continuousMulEquivOfBijectiveCompactToT2 ⟨f_hom, hf_cont⟩ ⟨?_, ?_⟩
  · change Function.Injective f_hom
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hker
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff x).mpr fun i hi ↦ congrFun (MonoidHom.mem_ker.mp hker) ⟨i, hi⟩
  · intro y
    classical
    refine ⟨QuotientGroup.mk (fun i ↦ if hi : i ∈ J then 1 else y ⟨i, hi⟩), ?_⟩
    ext ⟨i, hi⟩
    change (if h : i ∈ J then 1 else y ⟨i, h⟩) = y ⟨i, hi⟩
    split_ifs with h
    · exact (hi h).elim
    · rfl

@[simp, grind =]
theorem quotientPiSubproductContinuousMulEquiv_mk [∀ i, TopologicalSpace (S i)]
    [∀ i, CompactSpace (S i)] [∀ i, T2Space (S i)] (J : Set I)
    (x : ∀ i, S i) (j : ↥Jᶜ) :
    quotientPiSubproductContinuousMulEquiv S J (QuotientGroup.mk x) j = x j.1 :=
  (rfl)

end PiSubproduct

/-- Every connected $T_1$ group that is simple as an abstract group is non-abelian and therefore
has trivial center `Subgroup.center S = ⊥`. -/
theorem center_eq_bot_of_connected_isSimpleGroup (S : Type*) [Group S] [TopologicalSpace S]
    [T1Space S] [ConnectedSpace S] [IsSimpleGroup S] :
    center S = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center S) with hbot | htop
  · exact hbot
  exfalso
  let _ : CommGroup S :=
    { ‹Group S› with mul_comm := fun x y ↦ mem_center_iff.mp (htop ▸ mem_top y) x }
  obtain ⟨a, ha⟩ := exists_ne (1 : S)
  have hzp_ne : zpowers a ≠ ⊥ := fun h ↦ ha (mem_bot.mp (h ▸ mem_zpowers a))
  have hzp_top : zpowers a = ⊤ := (eq_bot_or_eq_top (zpowers a)).resolve_left hzp_ne
  have hex_pos : ∃ m : ℕ, 0 < m ∧ a ^ m = 1 := by
    rcases eq_bot_or_eq_top (zpowers (a ^ 2)) with h2bot | h2top
    · exact ⟨2, by omega, mem_bot.mp (h2bot ▸ mem_zpowers (a ^ 2))⟩
    · obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (h2top ▸ mem_top a)
      have hpow : a ^ (2 * k - 1 : ℤ) = 1 := by
        rw [zpow_sub, zpow_one, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
          zpow_natCast, hk, mul_inv_cancel]
      let m : ℕ := (2 * k - 1).natAbs
      refine ⟨m, Int.natAbs_pos.mpr (by omega), ?_⟩
      rw [← zpow_natCast]
      rcases Int.natAbs_eq (2 * k - 1) with heq | heq
      · rw [show (m : ℤ) = 2 * k - 1 from heq.symm, hpow]
      · rw [show (m : ℤ) = -(2 * k - 1) by omega, zpow_neg, hpow, inv_one]
  obtain ⟨m, hm_pos, ham⟩ := hex_pos
  have hnat : ∀ k : ℕ, ∃ r : Fin m, a ^ r.1 = a ^ k := by
    intro k
    induction k with
    | zero => exact ⟨⟨0, hm_pos⟩, rfl⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      by_cases hlt : r.1 + 1 < m
      · exact ⟨⟨r.1 + 1, hlt⟩, by rw [pow_succ, hr, ← pow_succ]⟩
      · have hrm : r.1 + 1 = m := by omega
        exact ⟨⟨0, hm_pos⟩, by rw [pow_zero, ← ham, ← hrm, pow_succ, hr, ← pow_succ]⟩
  have hinv : ∀ r : Fin m, ∃ s : Fin m, a ^ s.1 = (a ^ r.1)⁻¹ := fun r ↦ by
    by_cases hr0 : r.1 = 0
    · exact ⟨⟨0, hm_pos⟩, by simp [hr0]⟩
    · refine ⟨⟨m - r.1, by omega⟩, (inv_eq_of_mul_eq_one_right ?_).symm⟩
      rw [← pow_add, show r.1 + (m - r.1) = m by omega, ham]
  have hsurj : Function.Surjective (fun r : Fin m ↦ a ^ r.1) := by
    intro x
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp (hzp_top ▸ mem_top x)
    cases n with
    | ofNat k =>
      obtain ⟨r, hr⟩ := hnat k
      exact ⟨r, hr.trans (zpow_natCast a k).symm⟩
    | negSucc k =>
      obtain ⟨r, hr⟩ := hnat (k + 1)
      obtain ⟨s, hs⟩ := hinv r
      exact ⟨s, hs.trans (by rw [hr, zpow_negSucc])⟩
  have : Finite S := Finite.of_surjective _ hsurj
  have : DiscreteTopology S := Finite.instDiscreteTopology
  rcases isClopen_iff.mp ⟨isClosed_discrete ({1} : Set S), isOpen_discrete ({1} : Set S)⟩ with
    hempty | huniv
  · exact Set.notMem_empty (1 : S) (hempty ▸ Set.mem_singleton 1)
  · exact ha (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ a))

end Subgroup

namespace TopologicalGroup

section SimpleProductNormalSubgroups

private theorem list_prod_mulSingle_apply {I : Type*} [DecidableEq I] {S : I → Type*}
    [∀ i, Group (S i)] (x : ∀ i, S i) :
    ∀ {l : List I}, l.Nodup → ∀ j : I,
      ((l.map fun i ↦ Pi.mulSingle i (x i)).prod) j = if j ∈ l then x j else 1
  | [], _, j => by simp
  | a :: tl, hl, j => by
    obtain ⟨ha_notMem, htl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, list_prod_mulSingle_apply x htl j]
    by_cases hja : j = a
    · subst hja; simp [ha_notMem]
    · simp [hja]

/-- **Closed normal subgroup rigidity for products of center-free simple topological groups**:
if $(S_i)_{i \in I}$ is any family of simple groups with trivial centers $Z(S_i) = \bot$ equipped
with topologies, then every closed normal subgroup $N \trianglelefteq \prod_{i \in I} S_i$ is equal
to `Subgroup.piSubproduct S J` for a unique subset $J \subseteq I$. -/
theorem eq_subproduct_of_isClosed_normal_pi {I : Type*} (S : I → Type*) [∀ i, Group (S i)]
    [∀ i, TopologicalSpace (S i)] [∀ i, IsSimpleGroup (S i)]
    (hZ : ∀ i, Subgroup.center (S i) = ⊥) (N : Subgroup (∀ i, S i)) [hN_norm : N.Normal]
    (hN_closed : IsClosed (N : Set (∀ i, S i))) :
    ∃! J : Set I, N = Subgroup.piSubproduct S J := by
  classical
  let J : Set I := {i : I | ∃ x ∈ N, x i ≠ 1}
  have hsingle_mem : ∀ i ∈ J, ∀ s : S i, Pi.mulSingle i s ∈ N := by
    rintro i ⟨x₀, hx₀N, hx₀i⟩ s
    have hnot_center : x₀ i ∉ Subgroup.center (S i) := fun hc ↦
      hx₀i (Subgroup.mem_bot.mp (hZ i ▸ hc))
    have hex_nc : ∃ t : S i, t * x₀ i ≠ x₀ i * t := by
      by_contra! hall; exact hnot_center (Subgroup.mem_center_iff.mpr hall)
    obtain ⟨t, ht⟩ := hex_nc
    let c : S i := ⁅x₀ i, t⁆
    have hc_ne : c ≠ 1 := fun hc1 ↦ ht (commutatorElement_eq_one_iff_mul_comm.mp hc1).symm
    let g : ∀ j, S j := Pi.mulSingle i t
    have hz_mem : x₀ * (g * x₀⁻¹ * g⁻¹) ∈ N :=
      N.mul_mem hx₀N (hN_norm.conj_mem x₀⁻¹ (N.inv_mem hx₀N) g)
    have hz_eq : x₀ * (g * x₀⁻¹ * g⁻¹) = Pi.mulSingle i c := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [g, c, commutatorElement_def, mul_assoc]
      · simp [g, hji]
    have hc_mem : Pi.mulSingle i c ∈ N := hz_eq ▸ hz_mem
    let K : Subgroup (S i) :=
      { carrier := {y : S i | Pi.mulSingle i y ∈ N}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change Pi.mulSingle i (a * b) ∈ N
          rw [Pi.mulSingle_mul]; exact N.mul_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change Pi.mulSingle i a⁻¹ ∈ N
          rw [Pi.mulSingle_inv]; exact N.inv_mem ha }
    have hK_norm : K.Normal :=
      { conj_mem := fun k hk u ↦ by
          change Pi.mulSingle i (u * k * u⁻¹) ∈ N
          rw [Pi.mulSingle_mul, Pi.mulSingle_mul, Pi.mulSingle_inv]
          exact hN_norm.conj_mem _ hk (Pi.mulSingle i u) }
    have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ by
      have hcK : c ∈ K := hc_mem
      exact hc_ne (Subgroup.mem_bot.mp (hbot ▸ hcK))
    have hK_top : K = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_left hK_ne_bot
    have hsK : s ∈ K := hK_top ▸ Subgroup.mem_top s
    exact hsK
  have hN_eq : N = Subgroup.piSubproduct S J := by
    refine le_antisymm (fun x hx i hi ↦ by_contra fun hne ↦ hi ⟨x, hx, hne⟩) fun x hx ↦ ?_
    rw [← SetLike.mem_coe, ← hN_closed.closure_eq, mem_closure_iff_nhds]
    intro W hW
    rw [nhds_pi, Filter.mem_pi'] at hW
    obtain ⟨F, V, hV, hFV⟩ := hW
    let l : List I := (F.filter (· ∈ J)).toList
    have hl_nodup : l.Nodup := Finset.nodup_toList _
    have hyN : (l.map fun i ↦ Pi.mulSingle i (x i)).prod ∈ N := by
      refine N.list_prod_mem fun z hz ↦ ?_
      obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hz
      exact hsingle_mem i (Finset.mem_filter.mp (Finset.mem_toList.mp hi_mem)).2 (x i)
    refine ⟨(l.map fun i ↦ Pi.mulSingle i (x i)).prod, hFV fun i hiF ↦ ?_, hyN⟩
    rw [list_prod_mulSingle_apply x hl_nodup i]
    by_cases hiJ : i ∈ J
    · have hil : i ∈ l := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiF, hiJ⟩)
      simp only [hil, ↓reduceIte]
      exact mem_of_mem_nhds (hV i)
    · have hil : i ∉ l := fun h ↦ hiJ (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
      simp only [hil, ↓reduceIte, ← hx i hiJ]
      exact mem_of_mem_nhds (hV i)
  refine ⟨J, hN_eq, fun J' hJ' ↦ Set.ext fun i ↦ ⟨fun hiJ' ↦ ?_, fun hiJ ↦ ?_⟩⟩
  · obtain ⟨s, hs⟩ := exists_ne (1 : S i)
    have hmem : Pi.mulSingle i s ∈ Subgroup.piSubproduct S J' := fun j hj ↦
      Pi.mulSingle_eq_of_ne (by rintro rfl; exact hj hiJ') s
    have hmemJ : Pi.mulSingle i s ∈ Subgroup.piSubproduct S J := hN_eq ▸ hJ' ▸ hmem
    by_contra hiJ
    exact hs (by simpa using hmemJ i hiJ)
  · obtain ⟨s, hs⟩ := exists_ne (1 : S i)
    have hmem : Pi.mulSingle i s ∈ Subgroup.piSubproduct S J := fun j hj ↦
      Pi.mulSingle_eq_of_ne (by rintro rfl; exact hj hiJ) s
    have hmemJ' : Pi.mulSingle i s ∈ Subgroup.piSubproduct S J' := hJ' ▸ hN_eq ▸ hmem
    by_contra hiJ'
    exact hs (by simpa using hmemJ' i hiJ')

/-- **Closed normal subproduct theorem for connected $T_1$ simple topological group products**
(including products of center-free simple compact connected real Lie groups): every closed normal
subgroup $N \trianglelefteq \prod_{i \in I} S_i$ has carrier
`{x | ∀ i, i ∉ J → x i = 1}` (`Subgroup.piSubproduct S J`) for a unique subset $J \subseteq I$. -/
theorem eq_subproduct_of_isClosed_isConnected_normal_pi {I : Type*} (S : I → Type*)
    [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)] [∀ i, T1Space (S i)]
    [∀ i, ConnectedSpace (S i)] [∀ i, IsSimpleGroup (S i)]
    (N : Subgroup (∀ i, S i)) [N.Normal] (hN_closed : IsClosed (N : Set (∀ i, S i))) :
    ∃! J : Set I, (N : Set (∀ i, S i)) = {x | ∀ i, i ∉ J → x i = 1} := by
  have hZ : ∀ i, Subgroup.center (S i) = ⊥ := fun i ↦
    Subgroup.center_eq_bot_of_connected_isSimpleGroup (S i)
  obtain ⟨J, hJ, huniq⟩ := eq_subproduct_of_isClosed_normal_pi S hZ N hN_closed
  exact ⟨J, congrArg SetLike.coe hJ, fun J' hJ' ↦ huniq J' (SetLike.coe_injective hJ')⟩

end SimpleProductNormalSubgroups

/-! ### 3. Pillar 1: Levi--Mal'cev Structure Theorem and Central-Quotient Splitting -/

section LeviMalcevPillar

/-- **Levi--Mal'cev structure theorem for connected compact groups**
(Hofmann and Morris, *The Structure of Compact Groups*): for every compact Hausdorff connected
topological group $G$, the algebraic commutator subgroup $[G, G]$ is closed in $G$ and is a
semisimple connected compact group, $Z_0(G) \vee [G, G] = \top$, and the central intersection
$\Delta = Z_0(G) \cap [G, G]$ is totally disconnected. -/
theorem connected_compact_levi_malcev (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    IsClosed (commutator G : Set G) ∧
      IsSemisimpleConnectedCompact (commutator G) ∧
      Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤ ∧
      TotallyDisconnectedSpace ↥(Subgroup.centerConnectedComponent G ⊓ commutator G) :=
  connected_compact_levi_malcev_proof G

/-- Gotô--Hofmann--Morris closedness of the commutator subgroup $[G, G]$ of a compact Hausdorff
connected topological group $G$. -/
theorem isClosed_commutator_of_connected_compact (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    IsClosed (commutator G : Set G) :=
  (connected_compact_levi_malcev G).1

/-- The commutator subgroup $[G, G]$ of a compact Hausdorff connected topological group $G$ is a
semisimple connected compact group. -/
theorem isSemisimpleConnectedCompact_commutator (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    IsSemisimpleConnectedCompact (commutator G) :=
  (connected_compact_levi_malcev G).2.1

/-- Levi--Mal'cev generation $Z_0(G) \vee [G, G] = \top$ for a compact Hausdorff connected
topological group $G$. -/
theorem centerConnectedComponent_sup_commutator (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤ :=
  (connected_compact_levi_malcev G).2.2.1

/-- Setwise product factorization $G = Z_0(G) \cdot [G, G]$ for a compact Hausdorff connected
topological group $G$. -/
theorem centerConnectedComponent_mul_commutator_eq_univ (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    (Subgroup.centerConnectedComponent G : Set G) * (commutator G : Set G) = Set.univ :=
  Subgroup.coe_mul_coe_eq_univ_of_normal_of_sup_eq_top (centerConnectedComponent_sup_commutator G)

/-- Total disconnectedness of $\Delta = Z_0(G) \cap [G, G]$ in a compact Hausdorff connected
topological group $G$. -/
theorem totallyDisconnectedSpace_centerConnectedComponent_inf_commutator (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    TotallyDisconnectedSpace ↥(Subgroup.centerConnectedComponent G ⊓ commutator G) :=
  (connected_compact_levi_malcev G).2.2.2

/-- Closedness of $\Delta = Z_0(G) \cap [G, G]$ in a compact Hausdorff connected topological
group $G$. -/
theorem isClosed_centerConnectedComponent_inf_commutator (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    IsClosed ((Subgroup.centerConnectedComponent G ⊓ commutator G : Subgroup G) : Set G) :=
  (Subgroup.isClosed_centerConnectedComponent G).inter
    (isClosed_commutator_of_connected_compact G)

/-- Explicit Levi--Mal'cev central-quotient topological group isomorphism
`((Z₀(G) ⧸ Δ_Z) × ([G, G] ⧸ Δ_G')) ≃ₜ* (G ⧸ Δ)` for a compact Hausdorff connected topological
group $G$, where $\Delta = Z_0(G) \cap [G, G]$. -/
noncomputable def leviMalcevQuotientEquiv (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    ((Subgroup.centerConnectedComponent G ⧸
        (Subgroup.centerConnectedComponent G ⊓ commutator G).comap
          (Subgroup.centerConnectedComponent G).subtype) ×
      (commutator G ⧸
        (Subgroup.centerConnectedComponent G ⊓ commutator G).comap (commutator G).subtype)) ≃ₜ*
      (G ⧸ (Subgroup.centerConnectedComponent G ⊓ commutator G)) :=
  centralIntersectionQuotientEquiv (Subgroup.centerConnectedComponent G) (commutator G)
    (Subgroup.isClosed_centerConnectedComponent G) (isClosed_commutator_of_connected_compact G)
    (Subgroup.centerConnectedComponent_le_center G) (centerConnectedComponent_sup_commutator G)

/-- Coset evaluation formula for `TopologicalGroup.leviMalcevQuotientEquiv`. -/
theorem leviMalcevQuotientEquiv_mk (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G]
    (z : Subgroup.centerConnectedComponent G) (c : commutator G) :
    leviMalcevQuotientEquiv G (QuotientGroup.mk z, QuotientGroup.mk c) =
      QuotientGroup.mk ((z : G) * (c : G)) :=
  centralIntersectionQuotientEquiv_mk (Subgroup.centerConnectedComponent G) (commutator G)
    (Subgroup.isClosed_centerConnectedComponent G) (isClosed_commutator_of_connected_compact G)
    (Subgroup.centerConnectedComponent_le_center G) (centerConnectedComponent_sup_commutator G) z c

/-- **Central-intersection quotient splitting of connected compact groups**: for a compact
Hausdorff connected topological group $G$ with $\Delta = Z_0(G) \cap [G, G]$, $Z_0(G) / \Delta$ is
a compact Hausdorff connected commutative topological group, $[G, G] / \Delta$ is a semisimple
connected compact group, and their Cartesian product is topologically isomorphic to $G / \Delta$
(both externally via `leviMalcevQuotientEquiv` and internally via the images of $Z_0(G)$ and
$[G, G]$ in $G / \Delta$). -/
theorem connected_compact_quotient_delta_mulEquiv (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    let Δ : Subgroup G := Subgroup.centerConnectedComponent G ⊓ commutator G
    let A :=
      Subgroup.centerConnectedComponent G ⧸ Δ.comap (Subgroup.centerConnectedComponent G).subtype
    let S := commutator G ⧸ Δ.comap (commutator G).subtype
    CompactSpace A ∧ T2Space A ∧ ConnectedSpace A ∧ IsMulCommutative A ∧
      IsSemisimpleConnectedCompact S ∧
      Nonempty ((A × S) ≃ₜ* (G ⧸ Δ)) ∧
      Nonempty ((↥((Subgroup.centerConnectedComponent G).map (QuotientGroup.mk' Δ)) ×
        ↥((commutator G).map (QuotientGroup.mk' Δ))) ≃ₜ* (G ⧸ Δ)) := by
  let Z₀ : Subgroup G := Subgroup.centerConnectedComponent G
  let Δ : Subgroup G := Z₀ ⊓ commutator G
  have hΔ_closed : IsClosed (Δ : Set G) := isClosed_centerConnectedComponent_inf_commutator G
  have hΔZ_closed : IsClosed ((Δ.comap Z₀.subtype : Subgroup Z₀) : Set Z₀) :=
    hΔ_closed.preimage continuous_subtype_val
  have hΔS_closed : IsClosed ((Δ.comap (commutator G).subtype :
      Subgroup (commutator G)) : Set (commutator G)) :=
    hΔ_closed.preimage continuous_subtype_val
  have : CompactSpace Z₀ :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_centerConnectedComponent G).isCompact
  have hA_conn : ConnectedSpace (Z₀ ⧸ Δ.comap Z₀.subtype) :=
    (QuotientGroup.mk'_surjective _).connectedSpace QuotientGroup.continuous_mk
  have hA_comm : IsMulCommutative (Z₀ ⧸ Δ.comap Z₀.subtype) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
      (by rw [commutator_eq_bot]; exact bot_le)
  have hS_semi : IsSemisimpleConnectedCompact (commutator G ⧸ Δ.comap (commutator G).subtype) :=
    (isSemisimpleConnectedCompact_commutator G).quotient (Δ.comap (commutator G).subtype)
  exact ⟨inferInstance, inferInstance, hA_conn, hA_comm, hS_semi,
    ⟨leviMalcevQuotientEquiv G⟩,
    ⟨centralIntersectionInternalEquiv Z₀ (commutator G)
      (Subgroup.isClosed_centerConnectedComponent G) (isClosed_commutator_of_connected_compact G)
      (Subgroup.centerConnectedComponent_le_center G) (centerConnectedComponent_sup_commutator G)⟩⟩

end LeviMalcevPillar

/-! ### 4. Pillar 2: Central Quotient of a Semisimple Connected Compact Group -/

section SemisimplePillar

/-- **Central quotient decomposition of a semisimple connected compact group**
(Hofmann and Morris, *The Structure of Compact Groups*): for every semisimple connected compact
group $G$, the center $Z(G)$ is totally disconnected and $G / Z(G)$ is topologically isomorphic to
a product $\prod_{i \in I} S_i$ of compact, connected, center-free, abstractly simple
finite-dimensional smooth real Lie groups. -/
theorem semisimple_connected_compact_quotient_center (G : Type u) [Group G]
    [TopologicalSpace G] (hG : IsSemisimpleConnectedCompact G) :
    TotallyDisconnectedSpace (Subgroup.center G) ∧
      ∃ (I : Type u) (S : I → Type u) (_ : ∀ i, Group (S i)) (_ : ∀ i, TopologicalSpace (S i))
        (_ : ∀ i, IsTopologicalGroup (S i)) (_ : ∀ i, CompactSpace (S i))
        (_ : ∀ i, ConnectedSpace (S i)) (_ : ∀ i, IsSimpleGroup (S i)),
        (∀ i, IsFiniteDimRealLieGroup (S i)) ∧
        (∀ i, Subgroup.center (S i) = ⊥) ∧
        Nonempty ((G ⧸ Subgroup.center G) ≃ₜ* ∀ i, S i) :=
  semisimple_connected_compact_quotient_center_proof G hG

/-- Every semisimple connected compact group has trivial connected center $Z_0(G) = \bot$. -/
theorem IsSemisimpleConnectedCompact.centerConnectedComponent_eq_bot {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsSemisimpleConnectedCompact G) :
    Subgroup.centerConnectedComponent G = ⊥ := by
  have := hG.compactSpace; have := hG.t2Space; have := hG.connectedSpace
  have htd : TotallyDisconnectedSpace ↥(Subgroup.centerConnectedComponent G ⊓ commutator G) :=
    totallyDisconnectedSpace_centerConnectedComponent_inf_commutator G
  have heq : Subgroup.centerConnectedComponent G ⊓ commutator G =
      Subgroup.centerConnectedComponent G := by rw [hG.commutator_eq_top, inf_top_eq]
  let e := Homeomorph.setCongr (congrArg SetLike.coe heq.symm)
  have : TotallyDisconnectedSpace ↥(Subgroup.centerConnectedComponent G) :=
    totallyDisconnectedSpace_of_continuous_injective e.continuous e.injective
  have : Subsingleton ↥(Subgroup.centerConnectedComponent G) :=
    subsingleton_of_preconnected_totallyDisconnected
  exact eq_bot_iff.mpr fun z hz ↦
    Subgroup.mem_bot.mpr
      (congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : Subgroup.centerConnectedComponent G) 1))

/-- The center $Z(G)$ of a semisimple connected compact group is totally disconnected. -/
theorem IsSemisimpleConnectedCompact.totallyDisconnectedSpace_center {G : Type u} [Group G]
    [TopologicalSpace G] (hG : IsSemisimpleConnectedCompact G) :
    TotallyDisconnectedSpace (Subgroup.center G) :=
  (semisimple_connected_compact_quotient_center G hG).1

/-- Projection of the center-free simple compact Lie product decomposition of $G / Z(G)$ for a
semisimple connected compact group $G$. -/
theorem IsSemisimpleConnectedCompact.exists_quotient_center_pi_simple_lie {G : Type u} [Group G]
    [TopologicalSpace G] (hG : IsSemisimpleConnectedCompact G) :
    ∃ (I : Type u) (S : I → Type u) (_ : ∀ i, Group (S i)) (_ : ∀ i, TopologicalSpace (S i))
      (_ : ∀ i, IsTopologicalGroup (S i)) (_ : ∀ i, CompactSpace (S i))
      (_ : ∀ i, ConnectedSpace (S i)) (_ : ∀ i, IsSimpleGroup (S i)),
      (∀ i, IsFiniteDimRealLieGroup (S i)) ∧
      (∀ i, Subgroup.center (S i) = ⊥) ∧
      Nonempty ((G ⧸ Subgroup.center G) ≃ₜ* ∀ i, S i) :=
  (semisimple_connected_compact_quotient_center G hG).2

end SemisimplePillar

/-! ### 5. Pillar 3: Lee's Supplement Theorem and Semidirect Quotient Decomposition -/

section LeeSupplementPillar

/-- **Lee's total disconnected supplement theorem** (Lee, 1968, *Math. Z.*; Hofmann and Morris,
*The Structure of Compact Groups*): every compact Hausdorff topological group $G$ admits a closed
totally disconnected subgroup $E \le G$ supplementing the identity component $G^\circ$
($G^\circ \vee E = \top$) such that $G^\circ \cap E$ is normal in $G$ and central in $G^\circ$. -/
theorem compact_group_lee_supplement (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    ∃ E : Subgroup G,
      IsClosed (E : Set G) ∧
      TotallyDisconnectedSpace E ∧
      Subgroup.connectedComponentOfOne G ⊔ E = ⊤ ∧
      (Subgroup.connectedComponentOfOne G ⊓ E).Normal ∧
      ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
        ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d :=
  compact_group_lee_supplement_proof G

section LeeSupplementConstruction

/-- Topological group isomorphism `(E ⧸ (G^\circ \cap E)) ≃ₜ* (G ⧸ G^\circ)` induced by the
inclusion `E ↪ G` of a closed supplement `E` of `G^\circ`. -/
noncomputable def leeComponentQuotientEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G) (hE_closed : IsClosed (E : Set G))
    (hGE : Subgroup.connectedComponentOfOne G ⊔ E = ⊤)
    [(Subgroup.connectedComponentOfOne G ⊓ E).Normal] :
    (E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E) ≃ₜ*
      (G ⧸ Subgroup.connectedComponentOfOne G) := by
  let G₀ : Subgroup G := Subgroup.connectedComponentOfOne G
  let DE : Subgroup E := (G₀ ⊓ E).subgroupOf E
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE_closed.isCompact
  let f_hom : E ⧸ DE →* G ⧸ G₀ :=
    QuotientGroup.lift DE ((QuotientGroup.mk' G₀).comp E.subtype) fun e he ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact he.1
  have hf_cont : Continuous f_hom :=
    (QuotientGroup.isQuotientMap_mk DE).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  refine continuousMulEquivOfBijectiveCompactToT2 ⟨f_hom, hf_cont⟩ ⟨?_, ?_⟩
  · change Function.Injective f_hom
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hker
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff e).mpr
      ⟨(QuotientGroup.eq_one_iff (e : G)).mp (MonoidHom.mem_ker.mp hker), e.2⟩
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨c, hc, e, he, rfl⟩ := Subgroup.exists_mul_eq_of_normal_of_sup_eq_top hGE g
    refine ⟨QuotientGroup.mk ⟨e, he⟩, ?_⟩
    change (QuotientGroup.mk e : G ⧸ G₀) = QuotientGroup.mk (c * e)
    rw [QuotientGroup.eq]
    exact (by group : e⁻¹ * (c * e) = e⁻¹ * c * (e⁻¹)⁻¹) ▸ Subgroup.Normal.conj_mem c hc e⁻¹

@[simp, grind =]
theorem leeComponentQuotientEquiv_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G) (hE_closed : IsClosed (E : Set G))
    (hGE : Subgroup.connectedComponentOfOne G ⊔ E = ⊤)
    [(Subgroup.connectedComponentOfOne G ⊓ E).Normal] (e : E) :
    leeComponentQuotientEquiv E hE_closed hGE
      (QuotientGroup.mk e : E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E) =
      (QuotientGroup.mk (e : G) : G ⧸ Subgroup.connectedComponentOfOne G) :=
  (rfl)

/-- Continuous group homomorphism `Q →ₜ* BirkhoffAut (G^\circ ⧸ D_0)` induced by conjugation of a
supplement `E` on `G^\circ` when $D = G^\circ \cap E$ is normal in $G$ and central in $G^\circ$. -/
noncomputable def leeQuotientBirkhoffHom {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G)
    [hD_norm : (Subgroup.connectedComponentOfOne G ⊓ E).Normal]
    (hD_comm : ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
      ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d) :
    (E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E) →ₜ*
      BirkhoffAut
        (Subgroup.connectedComponentOfOne G ⧸
          (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf
            (Subgroup.connectedComponentOfOne G)) := by
  let G₀ : Subgroup G := Subgroup.connectedComponentOfOne G
  let D : Subgroup G := G₀ ⊓ E
  let D₀ : Subgroup G₀ := D.subgroupOf G₀
  let DE : Subgroup E := D.subgroupOf E
  have : CompactSpace G₀ :=
    isCompact_iff_compactSpace.mp Subgroup.isClosed_connectedComponentOfOne.isCompact
  let conjE : E →* BirkhoffAut G₀ := (BirkhoffAut.conjNormal G₀).comp E.subtype
  have hconjE_cont : Continuous conjE :=
    (BirkhoffAut.continuous_conjNormal G₀).comp continuous_subtype_val
  have hinvD₀ : ∀ e : E, ∀ n ∈ D₀, conjE e n ∈ D₀ := fun e n hn ↦ by
    change (BirkhoffAut.conjNormal G₀ (e : G) n : G) ∈ D
    rw [BirkhoffAut.conjNormal_apply]
    exact hD_norm.conj_mem n.1 hn (e : G)
  let αE : E →* BirkhoffAut (G₀ ⧸ D₀) := BirkhoffAut.quotientHom conjE D₀ hinvD₀
  have hαE_cont : Continuous αE := BirkhoffAut.continuous_quotientHom hconjE_cont D₀ hinvD₀
  have hker : DE ≤ αE.ker := by
    intro d hd
    rw [MonoidHom.mem_ker]
    refine BirkhoffAut.ext fun q ↦ ?_
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    rw [BirkhoffAut.one_apply]
    change BirkhoffAut.quotientHom conjE D₀ hinvD₀ d (QuotientGroup.mk c) = QuotientGroup.mk c
    rw [BirkhoffAut.quotientHom_apply_mk]
    congr 1
    refine Subtype.ext ?_
    change (BirkhoffAut.conjNormal G₀ (d : G) c : G) = (c : G)
    rw [BirkhoffAut.conjNormal_apply, hD_comm d.1 hd c.1 c.2, mul_inv_cancel_right]
  exact ⟨QuotientGroup.lift DE αE hker,
    (QuotientGroup.isQuotientMap_mk DE).continuous_iff.mpr hαE_cont⟩

@[simp, grind =]
theorem leeQuotientBirkhoffHom_apply_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G)
    [(Subgroup.connectedComponentOfOne G ⊓ E).Normal]
    (hD_comm : ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
      ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d)
    (e : E) (c : Subgroup.connectedComponentOfOne G) :
    leeQuotientBirkhoffHom E hD_comm
      (QuotientGroup.mk e : E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E)
      (QuotientGroup.mk c) =
      QuotientGroup.mk
        (⟨(e : G) * (c : G) * (e : G)⁻¹,
          Subgroup.Normal.conj_mem c.1 c.2 (e : G)⟩ : Subgroup.connectedComponentOfOne G) := by
  change BirkhoffAut.quotientHom ((BirkhoffAut.conjNormal (Subgroup.connectedComponentOfOne G)).comp
    E.subtype) _ _ e (QuotientGroup.mk c) = _
  rw [BirkhoffAut.quotientHom_apply_mk]
  exact congrArg QuotientGroup.mk (Subtype.ext (BirkhoffAut.conjNormal_apply _ (e : G) c))

/-- Abstract twisting homomorphism `Q →* MulAut (G^\circ ⧸ D_0)` underlying
`leeQuotientBirkhoffHom`. -/
noncomputable def leeQuotientAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G)
    [(Subgroup.connectedComponentOfOne G ⊓ E).Normal]
    (hD_comm : ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
      ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d) :
    (E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E) →*
      MulAut
        (Subgroup.connectedComponentOfOne G ⧸
          (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf
            (Subgroup.connectedComponentOfOne G)) :=
  BirkhoffAut.toMulAut.comp (leeQuotientBirkhoffHom E hD_comm).toMonoidHom

@[simp, grind =]
theorem leeQuotientAction_apply_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G)
    [(Subgroup.connectedComponentOfOne G ⊓ E).Normal]
    (hD_comm : ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
      ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d)
    (e : E) (c : Subgroup.connectedComponentOfOne G) :
    leeQuotientAction E hD_comm
      (QuotientGroup.mk e : E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E)
      (QuotientGroup.mk c) =
      QuotientGroup.mk
        (⟨(e : G) * (c : G) * (e : G)⁻¹,
          Subgroup.Normal.conj_mem c.1 c.2 (e : G)⟩ : Subgroup.connectedComponentOfOne G) := by
  change BirkhoffAut.toMulAut (leeQuotientBirkhoffHom E hD_comm
    (QuotientGroup.mk e : E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E))
    (QuotientGroup.mk c) = _
  rw [BirkhoffAut.coe_toMulAut, leeQuotientBirkhoffHom_apply_mk]

/-- Joint continuity (`SemidirectProduct.ContinuousAction`) of `leeQuotientAction`, deduced from
continuity into `BirkhoffAut` on the compact Hausdorff quotient `G^\circ ⧸ D_0`. -/
theorem continuousAction_leeQuotientAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G)
    (hE_closed : IsClosed (E : Set G)) [(Subgroup.connectedComponentOfOne G ⊓ E).Normal]
    (hD_comm : ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
      ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d) :
    SemidirectProduct.ContinuousAction (leeQuotientAction E hD_comm) := by
  let G₀ : Subgroup G := Subgroup.connectedComponentOfOne G
  let D : Subgroup G := G₀ ⊓ E
  let D₀ : Subgroup G₀ := D.subgroupOf G₀
  have hD₀_closed : IsClosed (D₀ : Set G₀) :=
    (Subgroup.isClosed_connectedComponentOfOne.inter hE_closed).preimage continuous_subtype_val
  have : CompactSpace G₀ :=
    isCompact_iff_compactSpace.mp Subgroup.isClosed_connectedComponentOfOne.isCompact
  have : CompactSpace (G₀ ⧸ D₀) := Quotient.compactSpace
  have : T2Space (G₀ ⧸ D₀) := inferInstance
  have heval :=
    BirkhoffAut.continuous_iff_continuous_eval.mp (leeQuotientBirkhoffHom E hD_comm).continuous
  exact ⟨heval.congr fun p ↦ (congrFun (BirkhoffAut.coe_toMulAut _) p.2).symm⟩

/-- Explicit topological group isomorphism
`(G ⧸ (G^\circ \cap E)) ≃ₜ* ((G^\circ ⧸ D_0) ⋊[leeQuotientAction ...] (E ⧸ D_E))` for any closed
supplement `E` of `G^\circ` with $G^\circ \cap E$ normal in $G$ and central in $G^\circ$. -/
noncomputable def leeSemidirectEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G)
    (hE_closed : IsClosed (E : Set G)) (hGE : Subgroup.connectedComponentOfOne G ⊔ E = ⊤)
    [(Subgroup.connectedComponentOfOne G ⊓ E).Normal]
    (hD_comm : ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
      ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d) :
    (G ⧸ (Subgroup.connectedComponentOfOne G ⊓ E)) ≃ₜ*
      ((Subgroup.connectedComponentOfOne G ⧸
          (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf
            (Subgroup.connectedComponentOfOne G)) ⋊[leeQuotientAction E hD_comm]
        (E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E)) := by
  let G₀ : Subgroup G := Subgroup.connectedComponentOfOne G
  let D : Subgroup G := G₀ ⊓ E
  let D₀ : Subgroup G₀ := D.subgroupOf G₀
  let DE : Subgroup E := D.subgroupOf E
  have hD_closed : IsClosed (D : Set G) :=
    Subgroup.isClosed_connectedComponentOfOne.inter hE_closed
  have : CompactSpace G₀ :=
    isCompact_iff_compactSpace.mp Subgroup.isClosed_connectedComponentOfOne.isCompact
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE_closed.isCompact
  have : CompactSpace (G₀ ⧸ D₀) := Quotient.compactSpace
  have : CompactSpace (E ⧸ DE) := Quotient.compactSpace
  let fn := quotientSubgroupLiftHom G₀ D
  let fg := quotientSubgroupLiftHom E D
  have hcov : ∀ (q : E ⧸ DE) (x : G₀ ⧸ D₀),
      fn (leeQuotientAction E hD_comm q x) = fg q * fn x * (fg q)⁻¹ := by
    intro q x
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    have hact : leeQuotientAction E hD_comm (QuotientGroup.mk e) (QuotientGroup.mk c) =
        QuotientGroup.mk
          (⟨(e : G) * (c : G) * (e : G)⁻¹,
            Subgroup.Normal.conj_mem c.1 c.2 (e : G)⟩ : G₀) :=
      leeQuotientAction_apply_mk E hD_comm e c
    rw [hact]
    change QuotientGroup.mk' D ((e : G) * (c : G) * (e : G)⁻¹) =
      QuotientGroup.mk' D (e : G) * QuotientGroup.mk' D (c : G) * (QuotientGroup.mk' D (e : G))⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
  let Ψ : ((G₀ ⧸ D₀) ⋊[leeQuotientAction E hD_comm] (E ⧸ DE)) →ₜ* (G ⧸ D) :=
    SemidirectProduct.liftContinuousMonoidHom fn fg hcov
  refine (continuousMulEquivOfBijectiveCompactToT2 Ψ ⟨?_, ?_⟩).symm
  · change Function.Injective Ψ.toMonoidHom
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x, q⟩ hker
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    have hker' : Ψ ⟨QuotientGroup.mk c, QuotientGroup.mk e⟩ = 1 := MonoidHom.mem_ker.mp hker
    rw [SemidirectProduct.liftContinuousMonoidHom_apply] at hker'
    have h1 : QuotientGroup.mk' D ((c : G) * (e : G)) = 1 := by
      rw [map_mul]; exact hker'
    have hceD : (c : G) * (e : G) ∈ D := (QuotientGroup.eq_one_iff ((c : G) * (e : G))).mp h1
    have heG₀ : (e : G) ∈ G₀ :=
      (by group : (e : G) = (c : G)⁻¹ * ((c : G) * (e : G))) ▸ G₀.mul_mem (G₀.inv_mem c.2) hceD.1
    have heDE : e ∈ DE := ⟨heG₀, e.2⟩
    have hcD : (c : G) ∈ D :=
      (by group : (c : G) = ((c : G) * (e : G)) * (e : G)⁻¹) ▸ D.mul_mem hceD (D.inv_mem heDE)
    ext
    · exact (QuotientGroup.eq_one_iff c).mpr hcD
    · exact (QuotientGroup.eq_one_iff e).mpr heDE
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨c, hc, e, he, rfl⟩ := Subgroup.exists_mul_eq_of_normal_of_sup_eq_top hGE g
    refine ⟨⟨QuotientGroup.mk ⟨c, hc⟩, QuotientGroup.mk ⟨e, he⟩⟩, ?_⟩
    rw [SemidirectProduct.liftContinuousMonoidHom_apply]
    exact (map_mul (QuotientGroup.mk' D) c e).symm

@[grind =]
theorem leeSemidirectEquiv_symm_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G)
    (hE_closed : IsClosed (E : Set G)) (hGE : Subgroup.connectedComponentOfOne G ⊔ E = ⊤)
    [(Subgroup.connectedComponentOfOne G ⊓ E).Normal]
    (hD_comm : ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
      ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d)
    (c : Subgroup.connectedComponentOfOne G) (e : E) :
    (leeSemidirectEquiv E hE_closed hGE hD_comm).symm
      ⟨(QuotientGroup.mk c :
          Subgroup.connectedComponentOfOne G ⧸
            (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf
              (Subgroup.connectedComponentOfOne G)),
        (QuotientGroup.mk e : E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E)⟩ =
      (QuotientGroup.mk ((c : G) * (e : G)) : G ⧸ (Subgroup.connectedComponentOfOne G ⊓ E)) := by
  change SemidirectProduct.liftContinuousMonoidHom _ _ _ ⟨QuotientGroup.mk c, QuotientGroup.mk e⟩ =
    _
  rw [SemidirectProduct.liftContinuousMonoidHom_apply]
  exact (map_mul (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G ⊓ E)) (c : G) (e : G)).symm

@[simp, grind =]
theorem leeSemidirectEquiv_mk_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G)
    (hE_closed : IsClosed (E : Set G)) (hGE : Subgroup.connectedComponentOfOne G ⊔ E = ⊤)
    [(Subgroup.connectedComponentOfOne G ⊓ E).Normal]
    (hD_comm : ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
      ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d)
    (c : Subgroup.connectedComponentOfOne G) (e : E) :
    leeSemidirectEquiv E hE_closed hGE hD_comm
      ((QuotientGroup.mk (c : G) : G ⧸ (Subgroup.connectedComponentOfOne G ⊓ E)) *
        QuotientGroup.mk (e : G)) =
      ⟨QuotientGroup.mk c, QuotientGroup.mk e⟩ := by
  have hsymm := leeSemidirectEquiv_symm_mk E hE_closed hGE hD_comm c e
  rw [← QuotientGroup.mk_mul, ← hsymm]
  exact (leeSemidirectEquiv E hE_closed hGE hD_comm).apply_symm_apply _

/-- `leeSemidirectEquiv` maps the image of $G^\circ$ in $G / D$ onto the normal factor
`SemidirectProduct.inl.range`. -/
theorem map_connectedComponentOfOne_leeSemidirectEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (E : Subgroup G)
    (hE_closed : IsClosed (E : Set G)) (hGE : Subgroup.connectedComponentOfOne G ⊔ E = ⊤)
    [(Subgroup.connectedComponentOfOne G ⊓ E).Normal]
    (hD_comm : ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
      ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d) :
    ((Subgroup.connectedComponentOfOne G).map
      (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G ⊓ E))).map
        (leeSemidirectEquiv E hE_closed hGE hD_comm).toMulEquiv.toMonoidHom =
      (SemidirectProduct.inl :
        (Subgroup.connectedComponentOfOne G ⧸
          (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf
            (Subgroup.connectedComponentOfOne G)) →*
          ((Subgroup.connectedComponentOfOne G ⧸
            (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf
              (Subgroup.connectedComponentOfOne G)) ⋊[leeQuotientAction E hD_comm]
            (E ⧸ (Subgroup.connectedComponentOfOne G ⊓ E).subgroupOf E))).range := by
  ext p
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨QuotientGroup.mk ⟨g, hg⟩, ?_⟩
    have h1 := leeSemidirectEquiv_mk_mul E hE_closed hGE hD_comm ⟨g, hg⟩ 1
    simp only [OneMemClass.coe_one, QuotientGroup.mk_one, mul_one] at h1
    exact h1.symm
  · rintro ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨QuotientGroup.mk (c : G), ⟨c.1, c.2, rfl⟩, ?_⟩
    have h1 := leeSemidirectEquiv_mk_mul E hE_closed hGE hD_comm c 1
    simp only [OneMemClass.coe_one, QuotientGroup.mk_one, mul_one] at h1
    exact h1

end LeeSupplementConstruction

/-- Setwise supplement form of Lee's theorem: every compact Hausdorff topological group $G$ admits
a closed totally disconnected subgroup $E \le G$ with $(G^\circ : \mathrm{Set}\,G) * E =
\mathrm{Set.univ}$ and $G^\circ \cap E$ normal in $G$ and central in $G^\circ$. -/
theorem compact_group_lee_supplement_mul_eq_univ (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    ∃ E : Subgroup G,
      IsClosed (E : Set G) ∧
      TotallyDisconnectedSpace E ∧
      (Subgroup.connectedComponentOfOne G : Set G) * (E : Set G) = Set.univ ∧
      (Subgroup.connectedComponentOfOne G ⊓ E).Normal ∧
      ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
        ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d := by
  obtain ⟨E, hE_cl, hE_td, hGE, hD_norm, hD_comm⟩ := compact_group_lee_supplement G
  exact ⟨E, hE_cl, hE_td, Subgroup.coe_mul_coe_eq_univ_of_normal_of_sup_eq_top hGE,
    hD_norm, hD_comm⟩

/-- **Topological semidirect decomposition modulo a central profinite subgroup**
(Hofmann and Morris, *The Structure of Compact Groups*): for every compact Hausdorff topological
group $G$, there exist a closed totally disconnected subgroup $D \le G^\circ$ that is normal in
$G$ and central in $G^\circ$, a profinite group $Q$ topologically isomorphic to $G / G^\circ$, a
continuous homomorphism $\varphi_{\mathrm{B}} : Q \to \mathrm{Aut}_{\mathrm{B}}(G^\circ / D)$ whose
associated action $\varphi : Q \to \mathrm{Aut}(G^\circ / D)$ is jointly continuous, and a
topological group isomorphism $\Phi : G / D \simeq_t^* (G^\circ / D) \rtimes_\varphi Q$ carrying
the image of $G^\circ$ onto the normal factor $(G^\circ / D) \times \{1_Q\}$. -/
theorem compact_lee_semidirect_decomposition (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    ∃ (D : Subgroup G) (_ : D.Normal),
      D ≤ Subgroup.connectedComponentOfOne G ∧
      IsClosed (D : Set G) ∧
      TotallyDisconnectedSpace D ∧
      (∀ d ∈ D, ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d) ∧
      ∃ (Q : Type u) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q)
        (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q),
        Nonempty (Q ≃ₜ* (G ⧸ Subgroup.connectedComponentOfOne G)) ∧
        ∃ (φB : Q →ₜ*
            BirkhoffAut
              (Subgroup.connectedComponentOfOne G ⧸
                D.comap (Subgroup.connectedComponentOfOne G).subtype)),
          let φ := BirkhoffAut.toMulAut.comp φB.toMonoidHom
          SemidirectProduct.ContinuousAction φ ∧
          ∃ Φ : (G ⧸ D) ≃ₜ*
              ((Subgroup.connectedComponentOfOne G ⧸
                  D.comap (Subgroup.connectedComponentOfOne G).subtype) ⋊[φ] Q),
            ((Subgroup.connectedComponentOfOne G).map (QuotientGroup.mk' D)).map
              Φ.toMulEquiv.toMonoidHom = (SemidirectProduct.inl).range := by
  obtain ⟨E, hE_cl, hE_td, hGE, hD_norm, hD_comm⟩ := compact_group_lee_supplement G
  let G₀ : Subgroup G := Subgroup.connectedComponentOfOne G
  let D : Subgroup G := G₀ ⊓ E
  have hD_cl : IsClosed (D : Set G) := Subgroup.isClosed_connectedComponentOfOne.inter hE_cl
  have hD_td : TotallyDisconnectedSpace D :=
    totallyDisconnectedSpace_of_continuous_injective
      (f := fun x : D ↦ (⟨x.1, x.2.2⟩ : E))
      (Continuous.subtype_mk continuous_subtype_val _)
      (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : E → G) h))
  let DE : Subgroup E := D.comap E.subtype
  have hDE_cl : IsClosed (DE : Set E) := hD_cl.preimage continuous_subtype_val
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE_cl.isCompact
  let Q := E ⧸ DE
  let eQ : Q ≃ₜ* (G ⧸ G₀) := leeComponentQuotientEquiv E hE_cl hGE
  have hQ_td : TotallyDisconnectedSpace Q :=
    totallyDisconnectedSpace_of_continuous_injective eQ.continuous eQ.injective
  refine ⟨D, hD_norm, inf_le_left, hD_cl, hD_td, hD_comm, Q, inferInstance, inferInstance,
    inferInstance, Quotient.compactSpace, inferInstance, hQ_td, ⟨eQ⟩,
    leeQuotientBirkhoffHom E hD_comm,
    continuousAction_leeQuotientAction E hE_cl hD_comm,
    leeSemidirectEquiv E hE_cl hGE hD_comm,
    map_connectedComponentOfOne_leeSemidirectEquiv E hE_cl hGE hD_comm⟩

/-- Ergonomic semidirect quotient interface for compact Hausdorff groups: there exist a closed
totally disconnected subgroup $D \le G^\circ$ normal in $G$, a compact Hausdorff connected
topological group $C$ isomorphic to $G^\circ / D$, a profinite group $Q$, a jointly continuous
twisting action $\varphi : Q \to \mathrm{Aut}(C)$, and a topological group isomorphism
`(G ⧸ D) ≃ₜ* (C ⋊[φ] Q)`. -/
theorem compact_quotient_normal_central_semidirect_equiv (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    ∃ (D : Subgroup G) (_ : D.Normal),
      D ≤ Subgroup.connectedComponentOfOne G ∧
      IsClosed (D : Set G) ∧
      TotallyDisconnectedSpace D ∧
      ∃ (C Q : Type u) (_ : Group C) (_ : TopologicalSpace C) (_ : IsTopologicalGroup C)
        (_ : CompactSpace C) (_ : T2Space C) (_ : ConnectedSpace C)
        (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q)
        (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q)
        (φ : Q →* MulAut C) (_ : SemidirectProduct.ContinuousAction φ),
        Nonempty
          (C ≃ₜ*
            (Subgroup.connectedComponentOfOne G ⧸
              D.comap (Subgroup.connectedComponentOfOne G).subtype)) ∧
        Nonempty (Q ≃ₜ* (G ⧸ Subgroup.connectedComponentOfOne G)) ∧
        Nonempty ((G ⧸ D) ≃ₜ* (C ⋊[φ] Q)) := by
  obtain ⟨D, hD_norm, hD_le, hD_cl, hD_td, _, Q, _, _, _, _, _, _, ⟨eQ⟩, φB, hφ_act, Φ, _⟩ :=
    compact_lee_semidirect_decomposition G
  let G₀ : Subgroup G := Subgroup.connectedComponentOfOne G
  let D₀ : Subgroup G₀ := D.comap G₀.subtype
  have hD₀_cl : IsClosed (D₀ : Set G₀) := hD_cl.preimage continuous_subtype_val
  have : CompactSpace G₀ :=
    isCompact_iff_compactSpace.mp Subgroup.isClosed_connectedComponentOfOne.isCompact
  have : ConnectedSpace G₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hC_conn : ConnectedSpace (G₀ ⧸ D₀) :=
    (QuotientGroup.mk'_surjective D₀).connectedSpace QuotientGroup.continuous_mk
  exact ⟨D, hD_norm, hD_le, hD_cl, hD_td, G₀ ⧸ D₀, Q, inferInstance, inferInstance,
    inferInstance, Quotient.compactSpace, inferInstance, hC_conn, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    BirkhoffAut.toMulAut.comp φB.toMonoidHom, hφ_act, ⟨ContinuousMulEquiv.refl _⟩, ⟨eQ⟩, ⟨Φ⟩⟩

end LeeSupplementPillar

/-! ### 6. Unconditional Witnesses and Sharpness of Hausdorffness in Standard Axioms -/

section StandardAxiomWitnessesAndSharpness

/-- Unconditional proof of the Levi--Mal'cev structure theorem under standard Lean axioms for
every compact Hausdorff connected group with commutative multiplication (`[IsMulCommutative G]`). -/
theorem levi_malcev_of_isMulCommutative (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] [IsMulCommutative G] :
    IsClosed (commutator G : Set G) ∧
      IsSemisimpleConnectedCompact (commutator G) ∧
      Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤ ∧
      TotallyDisconnectedSpace ↥(Subgroup.centerConnectedComponent G ⊓ commutator G) := by
  have hcomm : commutator G = ⊥ := commutator_eq_bot G
  have hZ₀ : Subgroup.centerConnectedComponent G = ⊤ :=
    (Subgroup.centerConnectedComponent_eq_connectedComponentOfOne G).trans
      Subgroup.connectedComponentOfOne_eq_top
  have hcl : IsClosed (commutator G : Set G) := by
    rw [hcomm, Subgroup.coe_bot]; exact isClosed_singleton
  have : Subsingleton (commutator G) :=
    ⟨fun a b ↦ Subtype.ext <|
      (Subgroup.mem_bot.mp (hcomm ▸ a.2)).trans (Subgroup.mem_bot.mp (hcomm ▸ b.2)).symm⟩
  have hconn : ConnectedSpace (commutator G) :=
    @ConnectedSpace.mk _ _ ⟨Set.Subsingleton.isPreconnected Set.subsingleton_univ⟩ inferInstance
  have hsemi : IsSemisimpleConnectedCompact (commutator G) :=
    (isSemisimpleConnectedCompact_iff (commutator G)).mpr
      ⟨inferInstance, Finite.compactSpace, inferInstance, hconn, Subsingleton.elim _ _⟩
  have hsup : Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤ := by rw [hZ₀, top_sup_eq]
  have : Subsingleton ↥(Subgroup.centerConnectedComponent G ⊓ commutator G) :=
    ⟨fun a b ↦ Subtype.ext <|
      (Subgroup.mem_bot.mp (hcomm ▸ a.2.2)).trans (Subgroup.mem_bot.mp (hcomm ▸ b.2.2)).symm⟩
  exact ⟨hcl, hsemi, hsup, inferInstance⟩

/-- Unconditional Levi--Mal'cev conclusion for any compact Hausdorff connected `CommGroup`. -/
theorem levi_malcev_of_commGroup (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    IsClosed (commutator G : Set G) ∧
      IsSemisimpleConnectedCompact (commutator G) ∧
      Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤ ∧
      TotallyDisconnectedSpace ↥(Subgroup.centerConnectedComponent G ⊓ commutator G) :=
  levi_malcev_of_isMulCommutative G

/-- Concrete positive witness under standard Lean axioms: `Circle` satisfies all conclusions of
`connected_compact_levi_malcev` unconditionally. -/
theorem levi_malcev_circle :
    IsClosed (commutator Circle : Set Circle) ∧
      IsSemisimpleConnectedCompact (commutator Circle) ∧
      Subgroup.centerConnectedComponent Circle ⊔ commutator Circle = ⊤ ∧
      TotallyDisconnectedSpace
        ↥(Subgroup.centerConnectedComponent Circle ⊓ commutator Circle) := by
  have hsurj : Function.Surjective Circle.exp := fun z ↦
    ⟨Complex.arg z, Subtype.ext (by simp)⟩
  have : ConnectedSpace Circle := hsurj.connectedSpace Circle.exp.continuous
  exact levi_malcev_of_commGroup Circle

/-- Unconditional proof of Lee's supplement theorem under standard Lean axioms for every
profinite (compact Hausdorff totally disconnected) topological group $G$, witnessed by $E = \top$.
-/
theorem lee_supplement_of_totallyDisconnectedSpace (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G] :
    ∃ E : Subgroup G,
      IsClosed (E : Set G) ∧
      TotallyDisconnectedSpace E ∧
      Subgroup.connectedComponentOfOne G ⊔ E = ⊤ ∧
      (Subgroup.connectedComponentOfOne G ⊓ E).Normal ∧
      ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
        ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d := by
  have hG₀ : Subgroup.connectedComponentOfOne G = ⊥ := by
    refine eq_bot_iff.mpr fun g hg ↦ ?_
    have hsing : connectedComponent (1 : G) = {1} :=
      totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance 1
    exact Subgroup.mem_bot.mpr (Set.mem_singleton_iff.mp (hsing ▸ hg))
  have htd_top : TotallyDisconnectedSpace ↥(⊤ : Subgroup G) :=
    totallyDisconnectedSpace_of_continuous_injective continuous_subtype_val Subtype.val_injective
  have hcl_top : IsClosed ((⊤ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_top]; exact isClosed_univ
  refine ⟨⊤, hcl_top, htd_top, sup_top_eq _, ?_, ?_⟩
  · rw [hG₀, bot_inf_eq]; exact inferInstance
  · intro d hd g _
    rw [hG₀, bot_inf_eq] at hd
    rw [Subgroup.mem_bot.mp hd, one_mul, mul_one]

/-- Concrete non-discrete positive witness under standard Lean axioms: `CantorGroup` satisfies
all conclusions of `compact_group_lee_supplement` unconditionally. -/
theorem lee_supplement_cantorGroup :
    ∃ E : Subgroup CantorGroup,
      IsClosed (E : Set CantorGroup) ∧
      TotallyDisconnectedSpace E ∧
      Subgroup.connectedComponentOfOne CantorGroup ⊔ E = ⊤ ∧
      (Subgroup.connectedComponentOfOne CantorGroup ⊓ E).Normal ∧
      ∀ d ∈ Subgroup.connectedComponentOfOne CantorGroup ⊓ E,
        ∀ g ∈ Subgroup.connectedComponentOfOne CantorGroup, d * g = g * d :=
  lee_supplement_of_totallyDisconnectedSpace CantorGroup

/-- The symmetric group $\mathrm{Sym}_3$ on `Fin 3` equipped with the indiscrete topology
$\tau_{\mathrm{ind}} = \{\varnothing, \mathrm{Sym}_3\}$, serving as a compact connected
non-Hausdorff topological group whose commutator subgroup $\mathrm{Alt}_3$ is not closed. -/
structure IndiscretePerm3 where
  /-- Package a permutation of `Fin 3` into `IndiscretePerm3`. -/
  ofPerm ::
  /-- Underlying permutation in `Equiv.Perm (Fin 3)`. -/
  toPerm : Equiv.Perm (Fin 3)

@[ext] theorem IndiscretePerm3.ext {a b : IndiscretePerm3} (h : a.toPerm = b.toPerm) : a = b := by
  cases a; cases b; congr

/-- `Group` instance on `IndiscretePerm3` transported from `Equiv.Perm (Fin 3)`. -/
instance instGroupIndiscretePerm3 : Group IndiscretePerm3 where
  one := ⟨1⟩
  mul a b := ⟨a.toPerm * b.toPerm⟩
  inv a := ⟨a.toPerm⁻¹⟩
  mul_assoc a b c := IndiscretePerm3.ext (mul_assoc a.toPerm b.toPerm c.toPerm)
  one_mul a := IndiscretePerm3.ext (one_mul a.toPerm)
  mul_one a := IndiscretePerm3.ext (mul_one a.toPerm)
  inv_mul_cancel a := IndiscretePerm3.ext (inv_mul_cancel a.toPerm)

/-- Default element `1` for `Inhabited IndiscretePerm3`. -/
instance instInhabitedIndiscretePerm3 : Inhabited IndiscretePerm3 := ⟨1⟩

@[simp, grind =] theorem IndiscretePerm3.toPerm_one : (1 : IndiscretePerm3).toPerm = 1 := (rfl)

@[simp, grind =] theorem IndiscretePerm3.toPerm_mul (a b : IndiscretePerm3) :
    (a * b).toPerm = a.toPerm * b.toPerm := (rfl)

@[simp, grind =] theorem IndiscretePerm3.toPerm_inv (a : IndiscretePerm3) :
    a⁻¹.toPerm = a.toPerm⁻¹ := (rfl)

/-- Group isomorphism `IndiscretePerm3 ≃* Equiv.Perm (Fin 3)`. -/
def indiscretePerm3MulEquiv : IndiscretePerm3 ≃* Equiv.Perm (Fin 3) :=
  { toFun := IndiscretePerm3.toPerm, invFun := IndiscretePerm3.ofPerm,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem indiscretePerm3MulEquiv_apply (a : IndiscretePerm3) :
    indiscretePerm3MulEquiv a = a.toPerm := (rfl)

@[simp, grind =] theorem indiscretePerm3MulEquiv_symm_apply (σ : Equiv.Perm (Fin 3)) :
    indiscretePerm3MulEquiv.symm σ = ⟨σ⟩ := (rfl)

/-- Finiteness witness for `IndiscretePerm3`. -/
instance instFiniteIndiscretePerm3 : Finite IndiscretePerm3 :=
  Finite.of_equiv (Equiv.Perm (Fin 3)) indiscretePerm3MulEquiv.symm.toEquiv

/-- Nontriviality witness for `IndiscretePerm3`. -/
instance instNontrivialIndiscretePerm3 : Nontrivial IndiscretePerm3 :=
  ⟨⟨1, ⟨Equiv.swap 0 1⟩, fun h ↦ by
    have h0 := congrArg (fun x : IndiscretePerm3 ↦ x.toPerm 0) h; revert h0; decide⟩⟩

/-- Indiscrete topology (`⊤`) on `IndiscretePerm3`. -/
instance instTopologicalSpaceIndiscretePerm3 : TopologicalSpace IndiscretePerm3 := ⊤

/-- `IndiscreteTopology` witness for `IndiscretePerm3`. -/
instance instIndiscreteTopologyIndiscretePerm3 : IndiscreteTopology IndiscretePerm3 := ⟨rfl⟩

/-- Topological group witness for `IndiscretePerm3`. -/
instance instIsTopologicalGroupIndiscretePerm3 : IsTopologicalGroup IndiscretePerm3 :=
  { continuous_mul := continuous_top, continuous_inv := continuous_top }

/-- Compactness witness for `IndiscretePerm3`. -/
instance instCompactSpaceIndiscretePerm3 : CompactSpace IndiscretePerm3 := Finite.compactSpace

/-- Connectedness witness for `IndiscretePerm3` under the indiscrete topology. -/
instance instConnectedSpaceIndiscretePerm3 : ConnectedSpace IndiscretePerm3 := by
  have hpre : PreconnectedSpace IndiscretePerm3 :=
    ⟨fun u v hu _ _ ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦ by
      rcases (TopologicalSpace.isOpen_top_iff u).mp hu with rfl | rfl
      · exact hxu.elim
      · exact ⟨y, Set.mem_univ y, Set.mem_univ y, hyv⟩⟩
  exact @ConnectedSpace.mk _ _ hpre inferInstance

/-- `IndiscretePerm3` is not Hausdorff (`¬ T2Space IndiscretePerm3`). -/
theorem not_t2Space_indiscretePerm3 : ¬ T2Space IndiscretePerm3 := by
  intro ht2
  have hne : (1 : IndiscretePerm3) ≠ ⟨Equiv.swap 0 1⟩ := fun h ↦ by
    have h0 := congrArg (fun x : IndiscretePerm3 ↦ x.toPerm 0) h; revert h0; decide
  obtain ⟨u, v, hu, _, h1u, h2v, huv⟩ := t2_separation hne
  rcases (TopologicalSpace.isOpen_top_iff u).mp hu with rfl | rfl
  · exact h1u
  · exact Set.disjoint_iff.mp huv ⟨Set.mem_univ _, h2v⟩

/-- The transposition `(0 1)` does not belong to `commutator IndiscretePerm3`, so
`commutator IndiscretePerm3 ≠ ⊤`. -/
theorem swap_notMem_commutator_indiscretePerm3 :
    (⟨Equiv.swap 0 1⟩ : IndiscretePerm3) ∉ commutator IndiscretePerm3 := by
  let sgn : IndiscretePerm3 →* ℤˣ := Equiv.Perm.sign.comp indiscretePerm3MulEquiv.toMonoidHom
  have hle : commutator IndiscretePerm3 ≤ sgn.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
      (Commute.all (sgn a) (sgn b)).commutator_eq]
  intro hmem
  have hcontra : (-1 : ℤˣ) = 1 :=
    (Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)).symm.trans
      (MonoidHom.mem_ker.mp (hle hmem))
  revert hcontra; decide

/-- The commutator subgroup of `IndiscretePerm3` is a proper nontrivial subgroup (`≠ ⊥` and `≠ ⊤`).
-/
theorem commutator_indiscretePerm3_ne_bot_and_ne_top :
    commutator IndiscretePerm3 ≠ ⊥ ∧ commutator IndiscretePerm3 ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_,
    fun htop ↦ swap_notMem_commutator_indiscretePerm3 (htop ▸ Subgroup.mem_top _)⟩
  have hmem : ⁅(⟨Equiv.swap 0 1⟩ : IndiscretePerm3), ⟨Equiv.swap 1 2⟩⁆ ∈
      commutator IndiscretePerm3 :=
    (commutator_def (G := IndiscretePerm3)).symm ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hval : (⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆ : Equiv.Perm (Fin 3)) 0 = 0 :=
    congrArg (fun x : IndiscretePerm3 ↦ x.toPerm 0) (Subgroup.mem_bot.mp (hbot ▸ hmem))
  revert hval; decide

/-- **Sharpness of `[T2Space G]` in `connected_compact_levi_malcev`**: `IndiscretePerm3` is a
compact connected topological group whose algebraic commutator subgroup is **not** closed. -/
theorem not_isClosed_commutator_indiscretePerm3 :
    ¬ IsClosed (commutator IndiscretePerm3 : Set IndiscretePerm3) := by
  intro hcl
  rcases (TopologicalSpace.isOpen_top_iff (commutator IndiscretePerm3 : Set IndiscretePerm3)ᶜ).mp
    hcl.isOpen_compl with hempty | huniv
  · exact swap_notMem_commutator_indiscretePerm3
      (SetLike.mem_coe.mp (compl_empty_iff.mp hempty ▸ Set.mem_univ _))
  · exact Set.notMem_empty (1 : IndiscretePerm3)
      (compl_univ_iff.mp huniv ▸ (commutator IndiscretePerm3).one_mem)

/-- In `IndiscretePerm3`, the closure of the commutator subgroup is `Set.univ`, strictly larger
than `commutator IndiscretePerm3`. -/
theorem closure_commutator_indiscretePerm3_eq_univ :
    closure (commutator IndiscretePerm3 : Set IndiscretePerm3) = Set.univ := by
  rcases (TopologicalSpace.isOpen_top_iff
    (closure (commutator IndiscretePerm3 : Set IndiscretePerm3))ᶜ).mp
      isClosed_closure.isOpen_compl with hempty | huniv
  · exact compl_empty_iff.mp hempty
  · exact (Set.notMem_empty (1 : IndiscretePerm3)
      (compl_univ_iff.mp huniv ▸ subset_closure (commutator IndiscretePerm3).one_mem)).elim

end StandardAxiomWitnessesAndSharpness

end TopologicalGroup
