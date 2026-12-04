/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Presentation.FuchsianGroup
public import PaperLib.GroupTheory.SemidirectProduct.AffineSemidirect
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Fuchsian Elliptic Order Preservation, Topological Density, and $\mathrm{SE}(2)$ Witnesses

This module develops modular elliptic-order preservation, cyclic $\mathbb{Z}/m_j\mathbb{Z}$
branch homomorphisms, and topological $G$-density and finite-index $H$-density for representations
$\rho : \Gamma(\sigma) \to G$ of cocompact Fuchsian groups
`PaperLib.FuchsianSignature.CocompactGroup` into topological groups. For preconnected topological
groups $G$, finite-index pushforwards of dense homomorphisms remain dense
(`PaperLib.MonoidHom.dense_map_of_finiteIndex_of_dense_range`), so $H$-density and $G$-density
coincide (`PaperLib.FuchsianSignature.isHDense_iff_isGDense_of_preconnectedSpace`). We equip
`AffineSemidirectGroup H V` with the product topology and topological group structure, and
construct separating witnesses on $\mathrm{SE}(2) = S^1 \ltimes \mathbb{C}$,
$\mathrm{SE}(2) \times \{\pm 1\}$, and $S^1$ for $(3; [2, 2])$ and $(2; [2])$. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FuchsianSignature.PreservesEllipticOrders`,
  `PaperLib.FuchsianSignature.branchZModHom`: elliptic order preservation and cyclic
  $\mathbb{Z}/m_j\mathbb{Z}$ branch homomorphisms for $\rho : \Gamma(\sigma) \to G$.
* `PaperLib.FuchsianSignature.IsGDense`, `PaperLib.FuchsianSignature.IsHDense`: topological
  $G$-density and finite-index $H$-density predicates for Fuchsian representations.
* `PaperLib.AffineSemidirectGroup.equivProd`, `PaperLib.AffineSemidirectGroup.instTopologicalSpace`,
  `PaperLib.AffineSemidirectGroup.homeomorphProd`,
  `PaperLib.AffineSemidirectGroup.instIsTopologicalGroup`,
  `PaperLib.AffineSemidirectGroup.leviHom`, `PaperLib.AffineSemidirectGroup.fstHom`: product
  homeomorphism, topological group structure, and canonical Levi section and retraction on
  $H \ltimes V$.
* `PaperLib.FuchsianSignature.disconnectedSe2Vector`,
  `PaperLib.FuchsianSignature.disconnectedSe2Hom`, `PaperLib.FuchsianSignature.se2Hom`,
  `PaperLib.FuchsianSignature.se2PureRotHom`, `PaperLib.FuchsianSignature.circleSqRotHom`:
  explicit $(3; [2, 2])$ homomorphisms into $\mathrm{SE}(2) \times \{\pm 1\}$, $\mathrm{SE}(2)$,
  and $S^1$.

## Main results

* `PaperLib.FuchsianSignature.injective_branchZModHom_iff`,
  `PaperLib.FuchsianSignature.preservesEllipticOrders_iff_injective_branchZModHom`,
  `PaperLib.FuchsianSignature.PreservesEllipticOrders.comp_of_disjoint_ker`,
  `PaperLib.FuchsianSignature.not_preservesEllipticOrders_of_commGroup_of_length_eq_one`:
  injectivity criteria, kernel-disjoint pushforward permanence, and single-branch commutative
  obstruction for elliptic order preservation.
* `PaperLib.MonoidHom.dense_map_of_finiteIndex_of_dense_range`,
  `PaperLib.FuchsianSignature.IsHDense.isGDense`,
  `PaperLib.FuchsianSignature.IsGDense.comp_of_surjective`,
  `PaperLib.FuchsianSignature.IsHDense.comp_of_surjective`,
  `PaperLib.FuchsianSignature.isHDense_iff_isGDense_of_preconnectedSpace`: finite-index density in
  preconnected topological groups, continuous surjective pushforward, and preconnected equivalence
  of
  $H$-density and $G$-density.
* `PaperLib.AffineSemidirectGroup.continuous_mk`, `PaperLib.AffineSemidirectGroup.continuous_levi`,
  `PaperLib.AffineSemidirectGroup.continuous_rad`,
  `PaperLib.AffineSemidirectGroup.exists_mul_ne_mul_circle_complex`: continuity criteria on
  $H \ltimes V$ and non-commutativity of $\mathrm{SE}(2) = S^1 \ltimes \mathbb{C}$.
* `PaperLib.FuchsianSignature.isGDense_disconnectedSe2Hom`,
  `PaperLib.FuchsianSignature.not_isHDense_disconnectedSe2Hom`,
  `PaperLib.FuchsianSignature.isGDense_se2Hom`, `PaperLib.FuchsianSignature.isHDense_se2Hom`,
  `PaperLib.FuchsianSignature.preservesEllipticOrders_se2PureRotHom`,
  `PaperLib.FuchsianSignature.not_isGDense_se2PureRotHom`,
  `PaperLib.FuchsianSignature.dense_range_circleSqRotHom`,
  `PaperLib.FuchsianSignature.not_preservesEllipticOrders_circleSqRotHom`,
  `PaperLib.FuchsianSignature.not_preservesEllipticOrders_two_two_of_commGroup`: separation of
  `IsHDense`, `IsGDense`, `PreservesEllipticOrders`, and dense range on $(3; [2, 2])$, together
  with the commutative obstruction on $(2; [2])$.

## References

* [N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*][bourbaki1966] (1966), Hermann,
  Paris; Addison-Wesley, Ch. III (Topological Groups, §§1–2), MR205210.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (1977), Springer-Verlag, Berlin, Ch.
  II–III (Presentations and Fuchsian surface groups), ISBN 3-540-07642-5.
* A. F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics **91**,
  Springer-Verlag, New York, 1983, Chapters 7 and 10.
* S. Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago Press,
  1992, §§1.1–1.2 and §4.3.

## Tags

Fuchsian group, elliptic order, topological density, finite-index subgroup, affine semidirect
product,
Euclidean motion group
-/

public section

namespace PaperLib

section EllipticOrderPreservation

namespace FuchsianSignature

section GroupAPI

variable (σ : FuchsianSignature) {G : Type*} [Group G] (ρ : σ.CocompactGroup →* G)

/-- Predicate stating that a homomorphism $\rho : \Gamma(\sigma) \to G$ preserves all elliptic
branch orders: every branch period $m \in \sigma.\mathrm{branchPeriods}$ is strictly positive and
the pushed-forward canonical generator vector $\rho_*(\bar{v}_\sigma)$ preserves branch orders. -/
def PreservesEllipticOrders : Prop :=
  (∀ m ∈ σ.branchPeriods, 0 < m) ∧ (σ.canonicalVector.map ρ).PreservesBranchOrders

/-- Definitional unfolding of `PaperLib.FuchsianSignature.PreservesEllipticOrders`. -/
lemma preservesEllipticOrders_def :
    PreservesEllipticOrders σ ρ =
      ((∀ m ∈ σ.branchPeriods, 0 < m) ∧
        (σ.canonicalVector.map ρ).PreservesBranchOrders) := by rfl

/-- Indexwise characterization of `PaperLib.FuchsianSignature.PreservesEllipticOrders`: for every
branch index $j$, the period $m_j$ is positive and $\mathrm{ord}(\rho(c_j)) = m_j$. -/
@[grind =]
theorem preservesEllipticOrders_iff :
    PreservesEllipticOrders σ ρ ↔
      ∀ j : Fin σ.branchPeriods.length, 0 < σ.branchPeriods.get j ∧
        orderOf (ρ (σ.canonicalVector.c j)) = σ.branchPeriods.get j := by
  rw [preservesEllipticOrders_def, FuchsianGeneratingVector.preservesBranchOrders_iff]
  refine ⟨fun ⟨hpos, hord⟩ j ↦ ⟨hpos _ (List.get_mem _ j), ?_⟩,
    fun h ↦ ⟨fun m hm ↦ ?_, fun j ↦ ?_⟩⟩
  · simpa only [FuchsianGeneratingVector.map_c] using hord j
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm; exact (h j).1
  · simpa only [FuchsianGeneratingVector.map_c] using (h j).2

/-- For an ordered Fuchsian signature $\sigma$ (where every branch period satisfies $m_j \ge 2$),
`PreservesEllipticOrders` is equivalent to `PreservesBranchOrders` on $\rho_*(\bar{v}_\sigma)$. -/
theorem preservesEllipticOrders_iff_preservesBranchOrders [σ.IsOrdered] :
    PreservesEllipticOrders σ ρ ↔ (σ.canonicalVector.map ρ).PreservesBranchOrders := by
  rw [preservesEllipticOrders_def, and_iff_right]
  exact fun m hm ↦ lt_of_lt_of_le (by decide : 0 < 2) (IsOrdered.two_le_mem m hm)

/-- For every homomorphism $\rho : \Gamma(\sigma) \to G$ and branch index $j$, the multiplicative
order $\mathrm{ord}(\rho(c_j))$ divides $m_j$. -/
theorem orderOf_map_canonicalVector_c_dvd (j : Fin σ.branchPeriods.length) :
    orderOf (ρ (σ.canonicalVector.c j)) ∣ σ.branchPeriods.get j := by
  have hpow :=
    ((FuchsianGeneratingVector.satisfiesRel_iff _).mp σ.satisfiesRel_canonicalVector).1 j
  rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, hpow, map_one]

/-- For every homomorphism $\rho : \Gamma(\sigma) \to G$ and branch index $j$ with $m_j > 0$, the
image $\rho(c_j)$ has finite multiplicative order in $G$. -/
theorem isOfFinOrder_map_canonicalVector_c (j : Fin σ.branchPeriods.length)
    (hj : 0 < σ.branchPeriods.get j) : IsOfFinOrder (ρ (σ.canonicalVector.c j)) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨σ.branchPeriods.get j, hj,
    orderOf_dvd_iff_pow_eq_one.mp (orderOf_map_canonicalVector_c_dvd σ ρ j)⟩

/-- Canonical additive homomorphism $\mathbb{Z}/m_j\mathbb{Z} \to+ \mathrm{Additive}\,G$ associated
to the $j$-th elliptic branch generator, sending $(r : \mathbb{Z})$ to $\rho(c_j)^r$. -/
def branchZModHom (j : Fin σ.branchPeriods.length) :
    ZMod σ.branchPeriods[j.val] →+ Additive G :=
  ZMod.lift σ.branchPeriods[j.val]
    ⟨zmultiplesHom (Additive G) (Additive.ofMul (ρ (σ.canonicalVector.c j))), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, ← map_pow, σ.canonicalVector_c_pow j,
        map_one, ofMul_one]⟩

/-- Definitional unfolding of `PaperLib.FuchsianSignature.branchZModHom`. -/
lemma branchZModHom_def (j : Fin σ.branchPeriods.length) :
    branchZModHom σ ρ j = ZMod.lift σ.branchPeriods[j.val]
      ⟨zmultiplesHom (Additive G) (Additive.ofMul (ρ (σ.canonicalVector.c j))), by
        rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, ← map_pow, σ.canonicalVector_c_pow j,
          map_one, ofMul_one]⟩ := by rfl

/-- Evaluation of `PaperLib.FuchsianSignature.branchZModHom` on an integer cast in
$\mathbb{Z}/m_j\mathbb{Z}$. -/
@[grind =]
theorem branchZModHom_intCast (j : Fin σ.branchPeriods.length) (r : ℤ) :
    branchZModHom σ ρ j (r : ZMod σ.branchPeriods[j.val]) =
      Additive.ofMul (ρ (σ.canonicalVector.c j) ^ r) := by
  rw [branchZModHom_def, ZMod.lift_coe, zmultiplesHom_apply, ← ofMul_zpow]

/-- Multiplicative evaluation of `PaperLib.FuchsianSignature.branchZModHom` on an integer cast in
$\mathbb{Z}/m_j\mathbb{Z}$. -/
@[simp, grind =]
theorem toMul_branchZModHom_intCast (j : Fin σ.branchPeriods.length) (r : ℤ) :
    Additive.toMul (branchZModHom σ ρ j (r : ZMod σ.branchPeriods[j.val])) =
      ρ (σ.canonicalVector.c j) ^ r := by
  rw [branchZModHom_intCast, toMul_ofMul]

/-- For $m_j > 0$, the cyclic homomorphism `PaperLib.FuchsianSignature.branchZModHom` at branch
index $j$ is injective if and only if $\rho(c_j)$ has finite multiplicative order equal to
$m_j$. -/
theorem injective_branchZModHom_iff (j : Fin σ.branchPeriods.length)
    (hj : 0 < σ.branchPeriods.get j) :
    Function.Injective (branchZModHom σ ρ j) ↔
      IsOfFinOrder (ρ (σ.canonicalVector.c j)) ∧
        orderOf (ρ (σ.canonicalVector.c j)) = σ.branchPeriods.get j := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h ↦ ⟨isOfFinOrder_map_canonicalVector_c σ ρ j hj, ?_⟩, ?_⟩
  · have h1 : (orderOf (ρ (σ.canonicalVector.c j)) : ℤ) ∣ (σ.branchPeriods.get j : ℤ) :=
      Int.natCast_dvd_natCast.mpr (orderOf_map_canonicalVector_c_dvd σ ρ j)
    have h2 : (σ.branchPeriods[j.val] : ℤ) ∣ (orderOf (ρ (σ.canonicalVector.c j)) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine h _ (Additive.toMul.injective ?_)
      rw [toMul_branchZModHom_intCast, toMul_zero, zpow_natCast, pow_orderOf_eq_one]
    exact Int.natCast_inj.mp
      (Int.dvd_antisymm (Int.natCast_nonneg _) (Int.natCast_nonneg _) h1 h2)
  · rintro ⟨_, hord⟩ x hx
    obtain ⟨r, rfl⟩ := ZMod.intCast_surjective x
    have hr : ρ (σ.canonicalVector.c j) ^ r = 1 := by
      rw [← toMul_branchZModHom_intCast, hx, toMul_zero]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← List.get_eq_getElem, ← hord]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hr

/-- When every branch period $m \in \sigma.\mathrm{branchPeriods}$ is positive, $\rho$ preserves
elliptic orders if and only if `PaperLib.FuchsianSignature.branchZModHom` is injective at every
branch index $j$. -/
theorem preservesEllipticOrders_iff_injective_branchZModHom
    (hpos : ∀ m ∈ σ.branchPeriods, 0 < m) :
    PreservesEllipticOrders σ ρ ↔
      ∀ j : Fin σ.branchPeriods.length, Function.Injective (branchZModHom σ ρ j) := by
  rw [preservesEllipticOrders_iff]
  refine ⟨fun hρ j ↦ (injective_branchZModHom_iff σ ρ j (hρ j).1).mpr
    ⟨isOfFinOrder_map_canonicalVector_c σ ρ j (hρ j).1, (hρ j).2⟩, fun hinj j ↦ ?_⟩
  have hj : 0 < σ.branchPeriods.get j := hpos _ (List.get_mem _ j)
  exact ⟨hj, ((injective_branchZModHom_iff σ ρ j hj).mp (hinj j)).2⟩

end GroupAPI

/-- Composing an elliptic-order-preserving homomorphism $\rho : \Gamma(\sigma) \to G$ with a group
homomorphism $\varphi : G \to G'$ whose kernel is disjoint from every elliptic cyclic subgroup
$\langle \rho(c_j) \rangle$ preserves elliptic orders. -/
theorem PreservesEllipticOrders.comp_of_disjoint_ker {σ : FuchsianSignature}
    {G G' : Type*} [Group G] [Group G'] {ρ : σ.CocompactGroup →* G}
    (hρ : PreservesEllipticOrders σ ρ) (φ : G →* G')
    (hdj : ∀ j : Fin σ.branchPeriods.length,
      Disjoint (Subgroup.zpowers (ρ (σ.canonicalVector.c j))) φ.ker) :
    PreservesEllipticOrders σ (φ.comp ρ) := by
  rw [preservesEllipticOrders_iff] at hρ ⊢
  refine fun j ↦ ⟨(hρ j).1, ?_⟩
  rw [MonoidHom.comp_apply, ← (hρ j).2]
  refine orderOf_eq_orderOf_iff.mpr fun n ↦
    ⟨fun hn ↦ (hdj j).le_bot (Subgroup.mem_inf.mpr
      ⟨⟨n, zpow_natCast _ n⟩, MonoidHom.mem_ker.mpr ((map_pow φ _ n).trans hn)⟩),
      fun hn ↦ by rw [← map_pow, hn, map_one]⟩

/-- Single-branch commutative obstruction: for any ordered Fuchsian signature $\sigma$ with
$r = 1$ branch point, no homomorphism $\rho : \Gamma(\sigma) \to A$ into a commutative group $A$
preserves elliptic orders. -/
theorem not_preservesEllipticOrders_of_commGroup_of_length_eq_one {σ : FuchsianSignature}
    [hσ : σ.IsOrdered] {A : Type*} [CommGroup A] (ρ : σ.CocompactGroup →* A)
    (hlen : σ.branchPeriods.length = 1) : ¬ PreservesEllipticOrders σ ρ := fun hρ ↦ by
  rw [preservesEllipticOrders_def] at hρ
  let j : Fin σ.branchPeriods.length := ⟨0, by omega⟩
  have hdvd := (σ.canonicalVector.map ρ).branchPeriods_get_dvd_lcm_erase_of_commGroup
    (σ.satisfiesRel_canonicalVector.map ρ) hρ.2 j
  have herase : (Finset.univ.erase j : Finset (Fin σ.branchPeriods.length)) = ∅ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
    ext; omega
  rw [herase, Finset.lcm_empty] at hdvd
  have hge2 := hσ.two_le_mem (σ.branchPeriods.get j) (List.get_mem _ _)
  have hle1 := Nat.le_of_dvd zero_lt_one hdvd
  omega

end FuchsianSignature

end EllipticOrderPreservation

section TopologicalDensity

open scoped Pointwise

namespace MonoidHom

/-- In a preconnected topological group $G$, if a group homomorphism $\rho : \Gamma \to G$ has
dense range in $G$, then $\rho(H)$ is dense in $G$ for every finite-index subgroup
$H \le \Gamma$. -/
theorem dense_map_of_finiteIndex_of_dense_range {Γ G : Type*} [Group Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PreconnectedSpace G] (ρ : Γ →* G)
    (hd : Dense (ρ.range : Set G)) (H : Subgroup Γ) [H.FiniteIndex] :
    Dense ((H.map ρ : Subgroup G) : Set G) := by
  let K : Subgroup G := (H.map ρ).topologicalClosure
  have hK_closed : IsClosed (K : Set G) := Subgroup.isClosed_topologicalClosure (H.map ρ)
  -- Step 1: Cover G by finitely many left translates of K along coset representatives of Γ ⧸ H.
  have hcov : (Set.univ : Set G) ⊆ ⋃ q : Γ ⧸ H, (ρ (Quotient.out q)) • (K : Set G) := by
    have hcl : IsClosed (⋃ q : Γ ⧸ H, (ρ (Quotient.out q)) • (K : Set G)) :=
      isClosed_iUnion_of_finite fun q ↦
        (Homeomorph.mulLeft (ρ (Quotient.out q))).isClosed_image.mpr hK_closed
    rw [← hd.closure_eq]; refine closure_minimal ?_ hcl; rintro _ ⟨γ, rfl⟩
    refine Set.mem_iUnion.mpr ⟨QuotientGroup.mk γ, ?_⟩
    have hmem : (Quotient.out (QuotientGroup.mk γ : Γ ⧸ H))⁻¹ * γ ∈ H :=
      QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk γ))
    exact ⟨ρ ((Quotient.out (QuotientGroup.mk γ : Γ ⧸ H))⁻¹ * γ),
      Subgroup.le_topologicalClosure (H.map ρ) ⟨_, hmem, rfl⟩, by simp [← map_mul]⟩
  -- Step 2: Deduce that K has finite index, hence is open and clopen in preconnected G.
  have hsurj :
      Function.Surjective (fun q : Γ ⧸ H ↦ (QuotientGroup.mk (ρ (Quotient.out q)) : G ⧸ K)) := by
    intro c; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨q, k, hk, rfl⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ g))
    exact ⟨q, QuotientGroup.eq.mpr (by simpa using K.inv_mem hk)⟩
  have : Finite (G ⧸ K) := Finite.of_surjective _ hsurj
  have : K.FiniteIndex := ⟨Finite.card_pos.ne'⟩
  have hK_open : IsOpen (K : Set G) := Subgroup.isOpen_of_isClosed_of_finiteIndex K hK_closed
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe]
  exact IsClopen.eq_univ ⟨hK_closed, hK_open⟩ ⟨1, K.one_mem⟩

end MonoidHom

namespace FuchsianSignature

section Defs

variable (σ : FuchsianSignature) {G : Type*} [Group G] [TopologicalSpace G]
  (ρ : σ.CocompactGroup →* G)

/-- Predicate stating that a representation $\rho : \Gamma(\sigma) \to G$ into a topological group
is $G$-dense: $\rho(\Gamma(\sigma))$ is dense in $G$ and $\rho$ preserves all elliptic orders. -/
def IsGDense : Prop := Dense (ρ.range : Set G) ∧ PreservesEllipticOrders σ ρ

/-- Definitional unfolding of `PaperLib.FuchsianSignature.IsGDense`. -/
lemma isGDense_def :
    IsGDense σ ρ = (Dense (ρ.range : Set G) ∧ PreservesEllipticOrders σ ρ) := by rfl

/-- Characterization of `PaperLib.FuchsianSignature.IsGDense`: $\rho$ has dense range in $G$ and
preserves all elliptic branch orders. -/
@[grind =]
theorem isGDense_iff : IsGDense σ ρ ↔ Dense (ρ.range : Set G) ∧ PreservesEllipticOrders σ ρ :=
  Iff.rfl

/-- Predicate stating that a representation $\rho : \Gamma(\sigma) \to G$ into a topological group
is $H$-dense: $\rho(H)$ is dense in $G$ for every finite-index subgroup $H \le \Gamma(\sigma)$, and
$\rho$ preserves all elliptic orders. -/
def IsHDense : Prop :=
  (∀ H : Subgroup σ.CocompactGroup, H.FiniteIndex → Dense ((H.map ρ : Subgroup G) : Set G)) ∧
    PreservesEllipticOrders σ ρ

/-- Definitional unfolding of `PaperLib.FuchsianSignature.IsHDense`. -/
lemma isHDense_def :
    IsHDense σ ρ =
      ((∀ H : Subgroup σ.CocompactGroup,
          H.FiniteIndex → Dense ((H.map ρ : Subgroup G) : Set G)) ∧
        PreservesEllipticOrders σ ρ) := by rfl

/-- Characterization of `PaperLib.FuchsianSignature.IsHDense`: every finite-index subgroup $H$ maps
densely into $G$ and $\rho$ preserves all elliptic branch orders. -/
@[grind =]
theorem isHDense_iff :
    IsHDense σ ρ ↔
      (∀ H : Subgroup σ.CocompactGroup, H.FiniteIndex → Dense ((H.map ρ : Subgroup G) : Set G)) ∧
        PreservesEllipticOrders σ ρ := Iff.rfl

end Defs

section Lemmas

variable {σ : FuchsianSignature} {G : Type*} [Group G] [TopologicalSpace G]

/-- Dense-range projection from `PaperLib.FuchsianSignature.IsGDense`. -/
theorem IsGDense.dense_range {ρ : σ.CocompactGroup →* G} (hρ : IsGDense σ ρ) :
    Dense (ρ.range : Set G) := hρ.1

/-- Elliptic-order-preservation projection from `PaperLib.FuchsianSignature.IsGDense`. -/
theorem IsGDense.preservesEllipticOrders {ρ : σ.CocompactGroup →* G} (hρ : IsGDense σ ρ) :
    PreservesEllipticOrders σ ρ := hρ.2

/-- Finite-index image density projection from `PaperLib.FuchsianSignature.IsHDense`. -/
theorem IsHDense.dense_map {ρ : σ.CocompactGroup →* G} (hρ : IsHDense σ ρ)
    (H : Subgroup σ.CocompactGroup) [H.FiniteIndex] : Dense ((H.map ρ : Subgroup G) : Set G) :=
  hρ.1 H inferInstance

/-- Elliptic-order-preservation projection from `PaperLib.FuchsianSignature.IsHDense`. -/
theorem IsHDense.preservesEllipticOrders {ρ : σ.CocompactGroup →* G} (hρ : IsHDense σ ρ) :
    PreservesEllipticOrders σ ρ := hρ.2

/-- Every $H$-dense representation $\rho : \Gamma(\sigma) \to G$ is $G$-dense. -/
theorem IsHDense.isGDense {ρ : σ.CocompactGroup →* G} (hρ : IsHDense σ ρ) : IsGDense σ ρ := by
  have htop := hρ.dense_map ⊤
  rw [Subgroup.map_top] at htop
  exact ⟨htop, hρ.preservesEllipticOrders⟩

/-- Pushforward of `PaperLib.FuchsianSignature.IsGDense` along a continuous surjective group
homomorphism whose kernel avoids every elliptic cyclic subgroup $\langle \rho(c_j) \rangle$. -/
theorem IsGDense.comp_of_surjective {G' : Type*} [Group G'] [TopologicalSpace G']
    {ρ : σ.CocompactGroup →* G} (hρ : IsGDense σ ρ) (φ : G →* G') (hcont : Continuous φ)
    (hsurj : Function.Surjective φ)
    (hdj : ∀ j : Fin σ.branchPeriods.length,
      Disjoint (Subgroup.zpowers (ρ (σ.canonicalVector.c j))) φ.ker) :
    IsGDense σ (φ.comp ρ) := by
  refine ⟨?_, hρ.preservesEllipticOrders.comp_of_disjoint_ker φ hdj⟩
  have hr : ((φ.comp ρ).range : Set G') = φ '' (ρ.range : Set G) := by
    ext y; simp only [SetLike.mem_coe, MonoidHom.mem_range, MonoidHom.comp_apply, Set.mem_image]
    exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨ρ γ, ⟨γ, rfl⟩, hγ⟩, fun ⟨_, ⟨γ, rfl⟩, hγ⟩ ↦ ⟨γ, hγ⟩⟩
  rw [hr]; exact hsurj.denseRange.dense_image hcont hρ.dense_range

/-- Pushforward of `PaperLib.FuchsianSignature.IsHDense` along a continuous surjective group
homomorphism whose kernel avoids every elliptic cyclic subgroup $\langle \rho(c_j) \rangle$. -/
theorem IsHDense.comp_of_surjective {G' : Type*} [Group G'] [TopologicalSpace G']
    {ρ : σ.CocompactGroup →* G} (hρ : IsHDense σ ρ) (φ : G →* G') (hcont : Continuous φ)
    (hsurj : Function.Surjective φ)
    (hdj : ∀ j : Fin σ.branchPeriods.length,
      Disjoint (Subgroup.zpowers (ρ (σ.canonicalVector.c j))) φ.ker) :
    IsHDense σ (φ.comp ρ) := by
  refine ⟨fun H _ ↦ ?_, hρ.preservesEllipticOrders.comp_of_disjoint_ker φ hdj⟩
  have hm : ((H.map (φ.comp ρ) : Subgroup G') : Set G') =
      φ '' ((H.map ρ : Subgroup G) : Set G) := by rw [← Subgroup.map_map]; rfl
  rw [hm]; exact hsurj.denseRange.dense_image hcont (hρ.dense_map H)

end Lemmas

/-- When the target topological group $G$ is preconnected, $H$-density of
$\rho : \Gamma(\sigma) \to G$ is equivalent to $G$-density. -/
theorem isHDense_iff_isGDense_of_preconnectedSpace (σ : FuchsianSignature) {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PreconnectedSpace G]
    (ρ : σ.CocompactGroup →* G) : IsHDense σ ρ ↔ IsGDense σ ρ :=
  ⟨IsHDense.isGDense, fun hρ ↦
    ⟨fun H _ ↦ PaperLib.MonoidHom.dense_map_of_finiteIndex_of_dense_range ρ hρ.dense_range H,
      hρ.preservesEllipticOrders⟩⟩

end FuchsianSignature

end TopologicalDensity

section AffineSemidirectTopology

open _root_.AffineSemidirectGroup

namespace AffineSemidirectGroup

/-- Canonical coordinate bijection between `AffineSemidirectGroup H V` and $H \times V$. -/
@[expose, simps]
def equivProd (H V : Type*) : AffineSemidirectGroup H V ≃ H × V where
  toFun x := (x.levi, x.rad)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

/-- Definitional unfolding of `PaperLib.AffineSemidirectGroup.equivProd`. -/
lemma equivProd_def (H V : Type*) :
    equivProd H V =
      { toFun := fun x ↦ (x.levi, x.rad)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun x ↦ (by cases x; rfl)
        right_inv := fun p ↦ (by cases p; rfl) } := by rfl

section Topology

variable {H V : Type*} [TopologicalSpace H] [TopologicalSpace V]

/-- Product topology on `AffineSemidirectGroup H V` induced along `equivProd` from $H \times V$. -/
instance instTopologicalSpace : TopologicalSpace (AffineSemidirectGroup H V) :=
  TopologicalSpace.induced (equivProd H V) instTopologicalSpaceProd

variable (H V) in
/-- Canonical coordinate homeomorphism between `AffineSemidirectGroup H V` and $H \times V$. -/
def homeomorphProd : AffineSemidirectGroup H V ≃ₜ H × V :=
  (equivProd H V).toHomeomorphOfIsInducing ⟨rfl⟩

variable (H V) in
/-- Definitional unfolding of `PaperLib.AffineSemidirectGroup.homeomorphProd`. -/
lemma homeomorphProd_def :
    homeomorphProd H V = (equivProd H V).toHomeomorphOfIsInducing ⟨rfl⟩ := by rfl

/-- Forward coordinate evaluation of `PaperLib.AffineSemidirectGroup.homeomorphProd`. -/
@[simp, grind =] lemma homeomorphProd_apply (x : AffineSemidirectGroup H V) :
    homeomorphProd H V x = (x.levi, x.rad) := by rfl

/-- Inverse coordinate evaluation of `PaperLib.AffineSemidirectGroup.homeomorphProd`. -/
@[simp, grind =] lemma homeomorphProd_symm_apply (p : H × V) :
    (homeomorphProd H V).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Continuity into `AffineSemidirectGroup H V` from continuous Levi and radical coordinate
maps. -/
@[fun_prop]
theorem continuous_mk {α : Type*} [TopologicalSpace α] {f : α → H} {g : α → V}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : AffineSemidirectGroup H V)) :=
  (homeomorphProd H V).isInducing.continuous_iff.mpr (hf.prodMk hg)

/-- Continuity of the Levi projection `AffineSemidirectGroup.levi`. -/
@[fun_prop]
theorem continuous_levi :
    Continuous (_root_.AffineSemidirectGroup.levi : AffineSemidirectGroup H V → H) :=
  continuous_fst.comp (homeomorphProd H V).continuous

/-- Continuity of the unipotent radical projection `AffineSemidirectGroup.rad`. -/
@[fun_prop]
theorem continuous_rad :
    Continuous (_root_.AffineSemidirectGroup.rad : AffineSemidirectGroup H V → V) :=
  continuous_snd.comp (homeomorphProd H V).continuous

/-- Topological group structure on `AffineSemidirectGroup H V` when $H$ is a topological group
acting continuously by distributive automorphisms on a topological additive group $V$. -/
instance instIsTopologicalGroup [Group H] [AddCommGroup V] [DistribMulAction H V]
    [IsTopologicalGroup H] [IsTopologicalAddGroup V] [ContinuousSMul H V] :
    IsTopologicalGroup (AffineSemidirectGroup H V) where
  continuous_mul := continuous_mk
    ((continuous_levi.comp continuous_fst).mul (continuous_levi.comp continuous_snd))
    ((continuous_rad.comp continuous_fst).add
      ((continuous_levi.comp continuous_fst).smul (continuous_rad.comp continuous_snd)))
  continuous_inv := continuous_mk continuous_levi.inv (continuous_levi.inv.smul continuous_rad).neg

/-- Hausdorff separation on `AffineSemidirectGroup H V` when $H$ and $V$ are $T_2$ spaces. -/
instance instT2Space [T2Space H] [T2Space V] : T2Space (AffineSemidirectGroup H V) :=
  T2Space.of_injective_continuous (homeomorphProd H V).injective (homeomorphProd H V).continuous

/-- Preconnectedness of `AffineSemidirectGroup H V` when $H$ and $V$ are preconnected spaces. -/
instance instPreconnectedSpace [PreconnectedSpace H] [PreconnectedSpace V] :
    PreconnectedSpace (AffineSemidirectGroup H V) :=
  ⟨by
    simpa only [Set.image_univ, (homeomorphProd H V).symm.surjective.range_eq] using
      isPreconnected_univ.image (homeomorphProd H V).symm
        (homeomorphProd H V).symm.continuous.continuousOn⟩

/-- Connectedness of `AffineSemidirectGroup H V` when $H$ and $V$ are connected spaces. -/
instance instConnectedSpace [ConnectedSpace H] [ConnectedSpace V] :
    ConnectedSpace (AffineSemidirectGroup H V) :=
  (homeomorphProd H V).connectedSpace_iff.mpr inferInstance

end Topology

section Homomorphisms

variable {H V : Type*} [Group H] [AddCommGroup V] [DistribMulAction H V]

variable (H V) in
/-- Canonical Levi section homomorphism $H \to* H \ltimes V$ sending $h \mapsto (h, 0)$. -/
def leviHom : H →* AffineSemidirectGroup H V where
  toFun h := ⟨h, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

variable (H V) in
/-- Definitional unfolding of `PaperLib.AffineSemidirectGroup.leviHom`. -/
lemma leviHom_def :
    leviHom H V =
      { toFun := fun h ↦ ⟨h, 0⟩, map_one' := rfl,
        map_mul' := fun _ _ ↦ by ext <;> simp } := by rfl

/-- Evaluation of `PaperLib.AffineSemidirectGroup.leviHom` at $h \in H$. -/
@[simp, grind =] lemma leviHom_apply (h : H) : leviHom H V h = ⟨h, 0⟩ := by rfl

/-- Continuity of `PaperLib.AffineSemidirectGroup.leviHom`. -/
@[fun_prop]
theorem continuous_leviHom [TopologicalSpace H] [TopologicalSpace V] : Continuous (leviHom H V) :=
  continuous_mk continuous_id continuous_const

variable (H V) in
/-- Canonical Levi retraction homomorphism $H \ltimes V \to* H$ sending
$x \mapsto x.\mathrm{levi}$. -/
def fstHom : AffineSemidirectGroup H V →* H where
  toFun x := x.levi
  map_one' := rfl
  map_mul' _ _ := rfl

variable (H V) in
/-- Definitional unfolding of `PaperLib.AffineSemidirectGroup.fstHom`. -/
lemma fstHom_def :
    fstHom H V = { toFun := fun x ↦ x.levi, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } := by rfl

/-- Evaluation of `PaperLib.AffineSemidirectGroup.fstHom` at $x \in H \ltimes V$. -/
@[simp, grind =] lemma fstHom_apply (x : AffineSemidirectGroup H V) :
    fstHom H V x = x.levi := by rfl

variable (H V) in
/-- Splitting identity `fstHom H V ∘ leviHom H V = id` on `AffineSemidirectGroup H V`. -/
@[simp, grind =]
theorem fstHom_comp_leviHom : (fstHom H V).comp (leviHom H V) = MonoidHom.id H := by rfl

/-- Continuity of `PaperLib.AffineSemidirectGroup.fstHom`. -/
@[fun_prop]
theorem continuous_fstHom [TopologicalSpace H] [TopologicalSpace V] : Continuous (fstHom H V) :=
  continuous_levi

end Homomorphisms

/-- The planar Euclidean motion group $\mathrm{SE}(2) = S^1 \ltimes \mathbb{C}$ is non-abelian. -/
theorem exists_mul_ne_mul_circle_complex :
    ∃ a b : AffineSemidirectGroup Circle ℂ, a * b ≠ b * a :=
  ⟨⟨-1, 0⟩, ⟨1, 1⟩, fun h ↦ by
    have hrad : ((-1 : ℂ) * 1 : ℂ) = 1 := by
      simpa [Circle.smul_def] using congrArg _root_.AffineSemidirectGroup.rad h
    norm_num at hrad⟩

end AffineSemidirectGroup

end AffineSemidirectTopology

section EuclideanMotionWitnesses

open scoped commutatorElement

namespace FuchsianSignature

private lemma orderOf_neg_one_se2 : orderOf (⟨-1, 0⟩ : AffineSemidirectGroup Circle ℂ) = 2 :=
  orderOf_eq_prime (by rw [sq]; ext <;> simp) fun h ↦ by
    have hval : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
      congrArg (fun x : AffineSemidirectGroup Circle ℂ ↦ (x.levi : ℂ)) h
    norm_num at hval

/-- The signature $(3; [2, 2])$ is an ordered cocompact Fuchsian signature. -/
instance instIsOrderedThreeTwoTwo : (⟨3, [2, 2]⟩ : FuchsianSignature).IsOrdered :=
  ⟨by decide, by decide⟩

/-- The orbifold Euler characteristic of $(3; [2, 2])$ equals $-5$. -/
@[simp, grind =]
theorem orbifoldEulerChar_three_two_two :
    (⟨3, [2, 2]⟩ : FuchsianSignature).orbifoldEulerChar = -5 := by
  rw [orbifoldEulerChar_def, eulerMeasure_def]; norm_num [ramificationDefect_two]

/-- The signature $(3; [2, 2])$ is hyperbolic ($\chi_{\mathrm{orb}}(3; [2, 2]) = -5 < 0$). -/
theorem isHyperbolic_three_two_two : (⟨3, [2, 2]⟩ : FuchsianSignature).IsHyperbolic := by
  rw [isHyperbolic_iff_orbifoldEulerChar_lt_zero, orbifoldEulerChar_three_two_two]; norm_num

/-- Explicit Fuchsian generator vector for $(3; [2, 2])$ in
$\mathrm{SE}(2) \times \langle -1 \rangle_{S^1}$ combining an irrational rotation, a sign flip in
the second factor, $\mathbb{Z}[\sqrt{2}]$ translations along $1$ and $i$, and order-$2$ half-turns
on the two elliptic branch generators. -/
noncomputable def disconnectedSe2Vector :
    FuchsianGeneratingVector
      (AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle)) ⟨3, [2, 2]⟩ where
  a := ![(⟨AddCircle.toCircle (↑(Real.sqrt 2) : UnitAddCircle), 0⟩, 1),
    (⟨1, 1⟩, 1), (⟨1, Complex.I⟩, 1)]
  b := ![(1, ⟨-1, Subgroup.mem_zpowers (-1 : Circle)⟩),
    (⟨1, (Real.sqrt 2 : ℂ)⟩, 1), (⟨1, (Real.sqrt 2 : ℂ) * Complex.I⟩, 1)]
  c _ := (⟨-1, 0⟩, 1)

/-- Definitional unfolding of `PaperLib.FuchsianSignature.disconnectedSe2Vector`. -/
lemma disconnectedSe2Vector_def :
    disconnectedSe2Vector =
      { a := ![(⟨AddCircle.toCircle (↑(Real.sqrt 2) : UnitAddCircle), 0⟩, 1),
          (⟨1, 1⟩, 1), (⟨1, Complex.I⟩, 1)]
        b := ![(1, ⟨-1, Subgroup.mem_zpowers (-1 : Circle)⟩),
          (⟨1, (Real.sqrt 2 : ℂ)⟩, 1), (⟨1, (Real.sqrt 2 : ℂ) * Complex.I⟩, 1)]
        c := fun _ ↦ (⟨-1, 0⟩, 1) } := by rfl

/-- `PaperLib.FuchsianSignature.disconnectedSe2Vector` satisfies the cocompact Fuchsian relations
for $(3; [2, 2])$. -/
theorem satisfiesRel_disconnectedSe2Vector : disconnectedSe2Vector.SatisfiesRel := by
  rw [FuchsianGeneratingVector.satisfiesRel_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;>
    · change ((⟨-1, 0⟩, 1) : AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle)) ^ 2 =
        1
      rw [sq, Prod.ext_iff]; exact ⟨by ext <;> simp, by simp⟩
  · rw [FuchsianGeneratingVector.longProd_def, FuchsianGeneratingVector.hyperbolicProd_def,
      FuchsianGeneratingVector.branchProd_def]
    have hhyp :
        (List.ofFn (fun i : Fin 3 ↦ ⁅disconnectedSe2Vector.a i, disconnectedSe2Vector.b i⁆)).prod =
          1 := List.prod_eq_one fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      apply commutatorElement_eq_one_iff_mul_comm.mpr
      fin_cases i <;>
      · rw [disconnectedSe2Vector_def]; exact Prod.ext (by ext <;> simp [add_comm]) (by ext; simp)
    have hbr : (List.ofFn disconnectedSe2Vector.c).prod = 1 := by
      rw [disconnectedSe2Vector_def]
      change (((⟨-1, 0⟩, 1) : AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle)) *
        ((⟨-1, 0⟩, 1) * 1)) = 1
      rw [mul_one, ← sq, sq, Prod.ext_iff]; exact ⟨by ext <;> simp, by simp⟩
    exact (congrArg₂ (· * ·) hhyp hbr).trans (mul_one 1)

/-- Fuchsian homomorphism $\Gamma(3; [2, 2]) \to* \mathrm{SE}(2) \times \langle -1 \rangle_{S^1}$
constructed via `PaperLib.FuchsianSignature.CocompactGroup.lift`. -/
noncomputable def disconnectedSe2Hom :
    (⟨3, [2, 2]⟩ : FuchsianSignature).CocompactGroup →*
      AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle) :=
  CocompactGroup.lift disconnectedSe2Vector satisfiesRel_disconnectedSe2Vector

/-- Definitional unfolding of `PaperLib.FuchsianSignature.disconnectedSe2Hom`. -/
lemma disconnectedSe2Hom_def :
    disconnectedSe2Hom =
      CocompactGroup.lift disconnectedSe2Vector satisfiesRel_disconnectedSe2Vector := by rfl

/-- Evaluation of `PaperLib.FuchsianSignature.disconnectedSe2Hom` on the hyperbolic generator
$a_i$. -/
@[simp, grind =]
lemma disconnectedSe2Hom_canonicalVector_a (i : Fin (⟨3, [2, 2]⟩ : FuchsianSignature).orbitGenus) :
    disconnectedSe2Hom ((⟨3, [2, 2]⟩ : FuchsianSignature).canonicalVector.a i) =
      disconnectedSe2Vector.a i := CocompactGroup.lift_canonicalVector_a ..

/-- Evaluation of `PaperLib.FuchsianSignature.disconnectedSe2Hom` on the hyperbolic generator
$b_i$. -/
@[simp, grind =]
lemma disconnectedSe2Hom_canonicalVector_b (i : Fin (⟨3, [2, 2]⟩ : FuchsianSignature).orbitGenus) :
    disconnectedSe2Hom ((⟨3, [2, 2]⟩ : FuchsianSignature).canonicalVector.b i) =
      disconnectedSe2Vector.b i := CocompactGroup.lift_canonicalVector_b ..

/-- Evaluation of `PaperLib.FuchsianSignature.disconnectedSe2Hom` on the elliptic branch generator
$c_j$. -/
@[simp, grind =]
lemma disconnectedSe2Hom_canonicalVector_c
    (j : Fin (⟨3, [2, 2]⟩ : FuchsianSignature).branchPeriods.length) :
    disconnectedSe2Hom ((⟨3, [2, 2]⟩ : FuchsianSignature).canonicalVector.c j) = (⟨-1, 0⟩, 1) := by
  rw [disconnectedSe2Hom_def, CocompactGroup.lift_canonicalVector_c, disconnectedSe2Vector_def]

private lemma denseRange_toCircle_zsmul_nat_mul_sqrt_two (m : ℕ) (hm : m ≠ 0) :
    DenseRange
      (fun n : ℤ ↦ AddCircle.toCircle (n • (↑((m : ℝ) * Real.sqrt 2) : UnitAddCircle))) := by
  have hd : DenseRange (· • (↑((m : ℝ) * Real.sqrt 2) : UnitAddCircle) : ℤ → UnitAddCircle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two.natCast_mul hm)
  have hsurj : Function.Surjective (@AddCircle.toCircle 1) := fun u ↦
    ⟨(AddCircle.homeomorphCircle one_ne_zero).symm u, by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]⟩
  exact hsurj.denseRange.comp hd AddCircle.continuous_toCircle

private lemma mem_topologicalClosure_disconnectedSe2_trans (w : ℂ)
    (h₁ : (⟨1, w⟩, 1) ∈ disconnectedSe2Hom.range.topologicalClosure)
    (h₂ : (⟨1, (Real.sqrt 2 : ℂ) * w⟩, 1) ∈ disconnectedSe2Hom.range.topologicalClosure) (t : ℝ) :
    (⟨1, (t : ℂ) * w⟩, 1) ∈ disconnectedSe2Hom.range.topologicalClosure := by
  let K := disconnectedSe2Hom.range.topologicalClosure
  let φ : ℝ → AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle) :=
    fun s ↦ (⟨1, (s : ℂ) * w⟩, 1)
  have hcont : Continuous φ := Continuous.prodMk
    (PaperLib.AffineSemidirectGroup.continuous_mk continuous_const
      (Complex.continuous_ofReal.mul continuous_const))
    continuous_const
  let φHom : ℝ →+ Additive (AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle)) :=
    { toFun := fun s ↦ Additive.ofMul (φ s)
      map_zero' := by rw [← ofMul_one]; congr 1; ext <;> simp [φ]
      map_add' := fun a b ↦ by
        rw [← ofMul_mul]; congr 1; ext <;> simp [φ, Complex.ofReal_add, add_mul] }
  have hd : Dense (AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  have hsub : (Set.univ : Set ℝ) ⊆ φ ⁻¹' (K : Set _) := by
    rw [← hd.closure_eq]
    refine closure_minimal ((AddSubgroup.closure_le (K := K.toAddSubgroup.comap φHom)).mpr ?_)
      ((Subgroup.isClosed_topologicalClosure _).preimage hcont)
    rintro x (rfl | rfl); exacts [h₂, by simpa [φHom, φ] using h₁]
  exact hsub (Set.mem_univ t)

/-- `PaperLib.FuchsianSignature.disconnectedSe2Hom` into
$\mathrm{SE}(2) \times \langle -1 \rangle_{S^1}$ is $G$-dense. -/
theorem isGDense_disconnectedSe2Hom :
    IsGDense (⟨3, [2, 2]⟩ : FuchsianSignature) disconnectedSe2Hom := by
  let σ₀ : FuchsianSignature := ⟨3, [2, 2]⟩
  rw [isGDense_iff, preservesEllipticOrders_iff]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, Set.eq_univ_iff_forall]
    let K := disconnectedSe2Hom.range.topologicalClosure
    -- Step 1: Show all pure rotations ((u, 0), 1) lie in the closure K.
    have ha0 : (⟨AddCircle.toCircle (↑(Real.sqrt 2) : UnitAddCircle), 0⟩, 1) ∈ K :=
      Subgroup.le_topologicalClosure _ ⟨σ₀.canonicalVector.a 0,
        (disconnectedSe2Hom_canonicalVector_a 0).trans (by simp [disconnectedSe2Vector_def])⟩
    have hrot (u : Circle) : (⟨u, 0⟩, 1) ∈ K := by
      let ψ : Circle →* AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle) :=
        (MonoidHom.inl _ _).comp (PaperLib.AffineSemidirectGroup.leviHom Circle ℂ)
      have hψ : Continuous ψ :=
        Continuous.prodMk PaperLib.AffineSemidirectGroup.continuous_leviHom continuous_const
      have hdr := denseRange_toCircle_zsmul_nat_mul_sqrt_two 1 one_ne_zero
      simp only [Nat.cast_one, one_mul] at hdr
      refine (hdr.closure_eq ▸ closure_minimal ?_
        ((Subgroup.isClosed_topologicalClosure _).preimage hψ)) (Set.mem_univ u)
      rintro _ ⟨n, rfl⟩; dsimp only
      rw [Set.mem_preimage, SetLike.mem_coe, AddCircle.toCircle_zsmul, map_zpow]
      exact K.zpow_mem ha0 n
    -- Step 2: Show horizontal and vertical translations ((1, t), 1) and ((1, t * I), 1) lie in K.
    have hre := mem_topologicalClosure_disconnectedSe2_trans 1
      (Subgroup.le_topologicalClosure _ ⟨σ₀.canonicalVector.a 1,
        (disconnectedSe2Hom_canonicalVector_a 1).trans (by simp [disconnectedSe2Vector_def])⟩)
      (Subgroup.le_topologicalClosure _ ⟨σ₀.canonicalVector.b 1,
        (disconnectedSe2Hom_canonicalVector_b 1).trans (by simp [disconnectedSe2Vector_def])⟩)
    have him := mem_topologicalClosure_disconnectedSe2_trans Complex.I
      (Subgroup.le_topologicalClosure _ ⟨σ₀.canonicalVector.a 2,
        (disconnectedSe2Hom_canonicalVector_a 2).trans (by simp [disconnectedSe2Vector_def])⟩)
      (Subgroup.le_topologicalClosure _ ⟨σ₀.canonicalVector.b 2,
        (disconnectedSe2Hom_canonicalVector_b 2).trans (by simp [disconnectedSe2Vector_def])⟩)
    -- Step 3: Decompose arbitrary elements of SE(2) × ⟨-1⟩ into translations, rotation, and sign.
    rintro ⟨⟨u, w⟩, ε, n, rfl⟩
    have hb0 : ((1 : AffineSemidirectGroup Circle ℂ),
        ⟨-1, Subgroup.mem_zpowers (-1 : Circle)⟩) ∈ K :=
      Subgroup.le_topologicalClosure _ ⟨σ₀.canonicalVector.b 0,
        (disconnectedSe2Hom_canonicalVector_b 0).trans (by simp [disconnectedSe2Vector_def])⟩
    have hp : ((1 : AffineSemidirectGroup Circle ℂ), (⟨-1, Subgroup.mem_zpowers (-1 : Circle)⟩ :
        Subgroup.zpowers (-1 : Circle))) ^ n = (1, ⟨(-1 : Circle) ^ n, n, rfl⟩) :=
      Prod.ext (one_zpow n) (by ext; simp)
    have hprod : (((⟨1, (w.re : ℂ) * 1⟩, 1) : AffineSemidirectGroup Circle ℂ ×
        Subgroup.zpowers (-1 : Circle)) * (⟨1, (w.im : ℂ) * Complex.I⟩, 1)) * (⟨u, 0⟩, 1) *
        (1, ⟨(-1 : Circle) ^ n, n, rfl⟩) = (⟨u, w⟩, ⟨(-1 : Circle) ^ n, n, rfl⟩) := by
      ext <;> simp [Complex.re_add_im]
    exact hprod ▸ K.mul_mem (K.mul_mem (K.mul_mem (hre w.re) (him w.im)) (hrot u))
      (hp ▸ K.zpow_mem hb0 n)
  -- Step 4: Verify that both elliptic branch images have order 2.
  · rw [disconnectedSe2Hom_canonicalVector_c, Prod.orderOf, orderOf_neg_one_se2, orderOf_one,
      Nat.lcm_one_right]
    fin_cases j <;> decide

/-- `PaperLib.FuchsianSignature.disconnectedSe2Hom` into the disconnected group
$\mathrm{SE}(2) \times \langle -1 \rangle_{S^1}$ is not $H$-dense. -/
theorem not_isHDense_disconnectedSe2Hom :
    ¬ IsHDense (⟨3, [2, 2]⟩ : FuchsianSignature) disconnectedSe2Hom := fun hd ↦ by
  let π₂ := (MonoidHom.snd (AffineSemidirectGroup Circle ℂ)
    (Subgroup.zpowers (-1 : Circle))).comp disconnectedSe2Hom
  have : Finite (Subgroup.zpowers (-1 : Circle)) := by
    refine ((Set.finite_singleton (1 : Circle)).insert (-1)).subset fun x hx ↦ ?_
    obtain ⟨n, rfl⟩ := hx; dsimp only
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · right; rw [zpow_mul]; norm_num
    · left; rw [zpow_add, zpow_mul]; norm_num
  have hsub : ((π₂.ker.map disconnectedSe2Hom : Subgroup _) : Set _) ⊆
      {p : AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle) | p.2 = 1} := by
    rintro _ ⟨γ, hγ, rfl⟩; exact MonoidHom.mem_ker.mp hγ
  have huniv : (Set.univ : Set _) ⊆
      {p : AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle) | p.2 = 1} := by
    have : π₂.ker.FiniteIndex := Subgroup.finiteIndex_ker π₂
    rw [← (hd.dense_map π₂.ker).closure_eq]
    exact closure_minimal hsub (isClosed_eq continuous_snd continuous_const)
  have hmem := huniv (Set.mem_univ (1, ⟨-1, Subgroup.mem_zpowers (-1 : Circle)⟩))
  have hc : (-1 : ℂ) = 1 := congrArg (fun x : Subgroup.zpowers (-1 : Circle) ↦ (x.1 : ℂ)) hmem
  norm_num at hc

/-- Fuchsian homomorphism $\Gamma(3; [2, 2]) \to* \mathrm{SE}(2) = S^1 \ltimes \mathbb{C}$ obtained
by projecting `PaperLib.FuchsianSignature.disconnectedSe2Hom` onto its first factor. -/
noncomputable def se2Hom :
    (⟨3, [2, 2]⟩ : FuchsianSignature).CocompactGroup →* AffineSemidirectGroup Circle ℂ :=
  (MonoidHom.fst _ _).comp disconnectedSe2Hom

/-- Definitional unfolding of `PaperLib.FuchsianSignature.se2Hom`. -/
lemma se2Hom_def : se2Hom = (MonoidHom.fst _ _).comp disconnectedSe2Hom := by rfl

/-- Coordinate formula for `PaperLib.FuchsianSignature.se2Hom`. -/
@[simp, grind =] lemma se2Hom_apply (γ : (⟨3, [2, 2]⟩ : FuchsianSignature).CocompactGroup) :
    se2Hom γ = (disconnectedSe2Hom γ).1 := by rfl

/-- `PaperLib.FuchsianSignature.se2Hom` into $\mathrm{SE}(2)$ is $G$-dense. -/
theorem isGDense_se2Hom : IsGDense (⟨3, [2, 2]⟩ : FuchsianSignature) se2Hom :=
  isGDense_disconnectedSe2Hom.comp_of_surjective (MonoidHom.fst _ _) continuous_fst
    Prod.fst_surjective fun j ↦ Subgroup.disjoint_def.mpr fun {p} hp₁ hp₂ ↦ by
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hp₁
      rw [disconnectedSe2Hom_canonicalVector_c] at hp₂ ⊢
      exact Prod.ext (MonoidHom.mem_ker.mp hp₂) (by simp)

/-- `PaperLib.FuchsianSignature.se2Hom` preserves all elliptic branch orders. -/
theorem preservesEllipticOrders_se2Hom :
    PreservesEllipticOrders (⟨3, [2, 2]⟩ : FuchsianSignature) se2Hom :=
  isGDense_se2Hom.preservesEllipticOrders

/-- `PaperLib.FuchsianSignature.se2Hom` into connected $\mathrm{SE}(2) = S^1 \ltimes \mathbb{C}$ is
$H$-dense. -/
theorem isHDense_se2Hom : IsHDense (⟨3, [2, 2]⟩ : FuchsianSignature) se2Hom :=
  (isHDense_iff_isGDense_of_preconnectedSpace ⟨3, [2, 2]⟩ se2Hom).mpr isGDense_se2Hom

namespace CocompactGroup

/-- The presented cocompact Fuchsian group $\Gamma(3; [2, 2])$ is nontrivial. -/
instance instNontrivialThreeTwoTwo :
    Nontrivial (⟨3, [2, 2]⟩ : FuchsianSignature).CocompactGroup := by
  refine ⟨1, (⟨3, [2, 2]⟩ : FuchsianSignature).canonicalVector.c 0, fun h ↦ ?_⟩
  have hval : ((1 : Circle) : ℂ) = (-1 : ℂ) := by
    simpa [se2Hom_apply] using congrArg (fun γ ↦ ((se2Hom γ).levi : ℂ)) h
  norm_num at hval

end CocompactGroup

/-- Pure-rotation homomorphism $\Gamma(3; [2, 2]) \to* \mathrm{SE}(2)$ retracting `se2Hom` onto
the Levi subgroup $S^1 \times \{0\} \le \mathrm{SE}(2)$. -/
noncomputable def se2PureRotHom :
    (⟨3, [2, 2]⟩ : FuchsianSignature).CocompactGroup →* AffineSemidirectGroup Circle ℂ :=
  (PaperLib.AffineSemidirectGroup.leviHom Circle ℂ).comp
    ((PaperLib.AffineSemidirectGroup.fstHom Circle ℂ).comp se2Hom)

/-- Definitional unfolding of `PaperLib.FuchsianSignature.se2PureRotHom`. -/
lemma se2PureRotHom_def :
    se2PureRotHom = (PaperLib.AffineSemidirectGroup.leviHom Circle ℂ).comp
      ((PaperLib.AffineSemidirectGroup.fstHom Circle ℂ).comp se2Hom) := by rfl

/-- Coordinate formula for `PaperLib.FuchsianSignature.se2PureRotHom`. -/
@[simp, grind =]
lemma se2PureRotHom_apply (γ : (⟨3, [2, 2]⟩ : FuchsianSignature).CocompactGroup) :
    se2PureRotHom γ = ⟨(se2Hom γ).levi, 0⟩ := by rfl

/-- `PaperLib.FuchsianSignature.se2PureRotHom` preserves all elliptic branch orders on
$(3; [2, 2])$. -/
theorem preservesEllipticOrders_se2PureRotHom :
    PreservesEllipticOrders (⟨3, [2, 2]⟩ : FuchsianSignature) se2PureRotHom := by
  rw [preservesEllipticOrders_iff]; intro j
  have hc : se2PureRotHom ((⟨3, [2, 2]⟩ : FuchsianSignature).canonicalVector.c j) = ⟨-1, 0⟩ := by
    simp
  rw [hc, orderOf_neg_one_se2]; fin_cases j <;> decide

/-- `PaperLib.FuchsianSignature.se2PureRotHom` is not $G$-dense in $\mathrm{SE}(2)$. -/
theorem not_isGDense_se2PureRotHom :
    ¬ IsGDense (⟨3, [2, 2]⟩ : FuchsianSignature) se2PureRotHom := fun hd ↦ by
  have hcl : IsClosed {p : AffineSemidirectGroup Circle ℂ | p.rad = 0} :=
    isClosed_eq PaperLib.AffineSemidirectGroup.continuous_rad continuous_const
  have huniv : (Set.univ : Set (AffineSemidirectGroup Circle ℂ)) ⊆ {p | p.rad = 0} := by
    rw [← hd.dense_range.closure_eq]; refine closure_minimal ?_ hcl; rintro _ ⟨γ, rfl⟩; exact rfl
  exact one_ne_zero (huniv (Set.mem_univ ⟨1, 1⟩))

/-- Squared-rotation homomorphism $\Gamma(3; [2, 2]) \to* S^1$ killing the order-$2$ elliptic
branch generators while retaining dense image in $S^1$. -/
noncomputable def circleSqRotHom :
    (⟨3, [2, 2]⟩ : FuchsianSignature).CocompactGroup →* Circle :=
  (powMonoidHom 2).comp ((PaperLib.AffineSemidirectGroup.fstHom Circle ℂ).comp se2Hom)

/-- Definitional unfolding of `PaperLib.FuchsianSignature.circleSqRotHom`. -/
lemma circleSqRotHom_def :
    circleSqRotHom =
      (powMonoidHom 2).comp ((PaperLib.AffineSemidirectGroup.fstHom Circle ℂ).comp se2Hom) := by
  rfl

/-- Evaluation of `PaperLib.FuchsianSignature.circleSqRotHom`. -/
@[simp, grind =]
lemma circleSqRotHom_apply (γ : (⟨3, [2, 2]⟩ : FuchsianSignature).CocompactGroup) :
    circleSqRotHom γ = (se2Hom γ).levi ^ 2 := by rfl

/-- `PaperLib.FuchsianSignature.circleSqRotHom` has dense range in $S^1$. -/
theorem dense_range_circleSqRotHom : Dense (circleSqRotHom.range : Set Circle) := by
  refine (denseRange_toCircle_zsmul_nat_mul_sqrt_two 2 two_ne_zero).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨((⟨3, [2, 2]⟩ : FuchsianSignature).canonicalVector.a 0) ^ n, ?_⟩
  have ha : circleSqRotHom ((⟨3, [2, 2]⟩ : FuchsianSignature).canonicalVector.a 0) =
      AddCircle.toCircle (↑(((2 : ℕ) : ℝ) * Real.sqrt 2) : UnitAddCircle) := by
    simp [disconnectedSe2Vector_def, sq, ← AddCircle.toCircle_add, two_mul,
      QuotientAddGroup.mk_add]
  dsimp only; rw [map_zpow, ha, AddCircle.toCircle_zsmul]

/-- `PaperLib.FuchsianSignature.circleSqRotHom` does not preserve elliptic branch orders on
$(3; [2, 2])$. -/
theorem not_preservesEllipticOrders_circleSqRotHom :
    ¬ PreservesEllipticOrders (⟨3, [2, 2]⟩ : FuchsianSignature) circleSqRotHom := fun hρ ↦ by
  rw [preservesEllipticOrders_iff] at hρ
  have hc : circleSqRotHom ((⟨3, [2, 2]⟩ : FuchsianSignature).canonicalVector.c 0) = 1 := by simp
  have hord := (hρ 0).2; rw [hc, orderOf_one] at hord; exact absurd hord (by decide)

/-- The signature $(2; [2])$ is an ordered cocompact Fuchsian signature. -/
instance instIsOrderedTwoTwo : (⟨2, [2]⟩ : FuchsianSignature).IsOrdered := ⟨by decide, by decide⟩

/-- The orbifold Euler characteristic of $(2; [2])$ equals $-5/2$. -/
@[simp, grind =]
theorem orbifoldEulerChar_two_two :
    (⟨2, [2]⟩ : FuchsianSignature).orbifoldEulerChar = -5 / 2 := by
  rw [orbifoldEulerChar_def, eulerMeasure_def]; norm_num [ramificationDefect_two]

/-- The signature $(2; [2])$ is hyperbolic ($\chi_{\mathrm{orb}}(2; [2]) = -5/2 < 0$). -/
theorem isHyperbolic_two_two : (⟨2, [2]⟩ : FuchsianSignature).IsHyperbolic := by
  rw [isHyperbolic_iff_orbifoldEulerChar_lt_zero, orbifoldEulerChar_two_two]; norm_num

/-- For every commutative group $A$, no homomorphism $\rho : \Gamma(2; [2]) \to A$ preserves
elliptic branch orders. -/
theorem not_preservesEllipticOrders_two_two_of_commGroup {A : Type*} [CommGroup A]
    (ρ : (⟨2, [2]⟩ : FuchsianSignature).CocompactGroup →* A) :
    ¬ PreservesEllipticOrders (⟨2, [2]⟩ : FuchsianSignature) ρ :=
  not_preservesEllipticOrders_of_commGroup_of_length_eq_one ρ rfl

/-- Existence of an ordered hyperbolic Fuchsian signature and an elliptic-order-preserving
homomorphism into a nontrivial group. -/
theorem exists_preservesEllipticOrders :
    ∃ (σ : FuchsianSignature) (_ : σ.IsOrdered) (_ : σ.IsHyperbolic) (G : Type) (_ : Group G)
      (_ : Nontrivial G) (ρ : σ.CocompactGroup →* G), PreservesEllipticOrders σ ρ :=
  ⟨⟨3, [2, 2]⟩, inferInstance, isHyperbolic_three_two_two, AffineSemidirectGroup Circle ℂ,
    inferInstance, inferInstance, se2Hom, preservesEllipticOrders_se2Hom⟩

/-- Separation of dense range from elliptic order preservation: existence of an ordered hyperbolic
Fuchsian representation into a nontrivial topological group with dense range that fails
`PreservesEllipticOrders`. -/
theorem exists_not_preservesEllipticOrders :
    ∃ (σ : FuchsianSignature) (_ : σ.IsOrdered) (_ : σ.IsHyperbolic) (G : Type) (_ : Group G)
      (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : Nontrivial G)
      (ρ : σ.CocompactGroup →* G), Dense (ρ.range : Set G) ∧ ¬ PreservesEllipticOrders σ ρ :=
  ⟨⟨3, [2, 2]⟩, inferInstance, isHyperbolic_three_two_two, Circle, inferInstance, inferInstance,
    inferInstance, ⟨⟨-1, 1, Circle.neg_ne_self 1⟩⟩,
    circleSqRotHom, dense_range_circleSqRotHom, not_preservesEllipticOrders_circleSqRotHom⟩

/-- Existence of an ordered hyperbolic $G$-dense Fuchsian representation into a nontrivial
topological group. -/
theorem exists_isGDense :
    ∃ (σ : FuchsianSignature) (_ : σ.IsOrdered) (_ : σ.IsHyperbolic) (G : Type) (_ : Group G)
      (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : Nontrivial G)
      (ρ : σ.CocompactGroup →* G), IsGDense σ ρ :=
  ⟨⟨3, [2, 2]⟩, inferInstance, isHyperbolic_three_two_two, AffineSemidirectGroup Circle ℂ,
    inferInstance, inferInstance, inferInstance, inferInstance, se2Hom, isGDense_se2Hom⟩

/-- Separation of elliptic order preservation from $G$-density: existence of an ordered
hyperbolic elliptic-order-preserving Fuchsian representation into a nontrivial topological group
that is not $G$-dense. -/
theorem exists_not_isGDense :
    ∃ (σ : FuchsianSignature) (_ : σ.IsOrdered) (_ : σ.IsHyperbolic) (G : Type) (_ : Group G)
      (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : Nontrivial G)
      (ρ : σ.CocompactGroup →* G), PreservesEllipticOrders σ ρ ∧ ¬ IsGDense σ ρ :=
  ⟨⟨3, [2, 2]⟩, inferInstance, isHyperbolic_three_two_two, AffineSemidirectGroup Circle ℂ,
    inferInstance, inferInstance, inferInstance, inferInstance, se2PureRotHom,
    preservesEllipticOrders_se2PureRotHom, not_isGDense_se2PureRotHom⟩

/-- Existence of an ordered hyperbolic $H$-dense Fuchsian representation into a nontrivial
topological group. -/
theorem exists_isHDense :
    ∃ (σ : FuchsianSignature) (_ : σ.IsOrdered) (_ : σ.IsHyperbolic) (G : Type) (_ : Group G)
      (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : Nontrivial G)
      (ρ : σ.CocompactGroup →* G), IsHDense σ ρ :=
  ⟨⟨3, [2, 2]⟩, inferInstance, isHyperbolic_three_two_two, AffineSemidirectGroup Circle ℂ,
    inferInstance, inferInstance, inferInstance, inferInstance, se2Hom, isHDense_se2Hom⟩

/-- Separation of $G$-density from $H$-density: existence of an ordered hyperbolic $G$-dense
Fuchsian representation into a nontrivial disconnected topological group that fails `IsHDense`. -/
theorem exists_not_isHDense :
    ∃ (σ : FuchsianSignature) (_ : σ.IsOrdered) (_ : σ.IsHyperbolic) (G : Type) (_ : Group G)
      (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : Nontrivial G)
      (ρ : σ.CocompactGroup →* G), IsGDense σ ρ ∧ ¬ IsHDense σ ρ :=
  ⟨⟨3, [2, 2]⟩, inferInstance, isHyperbolic_three_two_two,
    AffineSemidirectGroup Circle ℂ × Subgroup.zpowers (-1 : Circle), inferInstance, inferInstance,
    inferInstance, inferInstance, disconnectedSe2Hom, isGDense_disconnectedSe2Hom,
    not_isHDense_disconnectedSe2Hom⟩

end FuchsianSignature

end EuclideanMotionWitnesses

end PaperLib
