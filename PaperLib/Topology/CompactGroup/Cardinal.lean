module

public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.UniformSpace.Real

import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
import PaperLib.Topology.Cardinal.CompactSneider
import PaperLib.Topology.Cardinal.Pondiczery
import PaperLib.Topology.Cardinal.ProductWeightCellularity
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# Cardinal Invariants of Compact, Abelian, and Profinite Topological Groups

This module develops the cardinal-invariant theory of regular spaces, Cartesian products,
topological group quotients and extensions, compact Hausdorff abelian groups, and profinite groups
under standard Lean axioms:

1. **Continuous-surjection, open-quotient, and regular-space cardinal bounds**:
   monotonicity of `TopologicalSpace.topologicalDensity` under continuous surjections and of
   `TopologicalSpace.topologicalWeight` under continuous open surjections, `ULift` universe
   invariance, exact weight of discrete spaces, submultiplicativity of topological density along
   arbitrary subgroup coset quotients $G \to G / N$ and continuous open surjective group
   homomorphisms (together with preimage subgroup restrictions), and the regular-space inequality
   $w(X) \le 2^{d(X)}$.
2. **Generalized Hewitt–Marczewski–Pondiczery theorem**:
   for every infinite cardinal $\kappa \ge \aleph_0$ and every family $(X_i)_{i \in I}$ of
   topological spaces with $\#I \le 2^\kappa$ and $d(X_i) \le \kappa$, the product space satisfies
   $d(\prod_{i \in I} X_i) \le \kappa$ (both in a single universe and across distinct universes).
3. **Topological weight of compact Hausdorff abelian groups via Pontryagin duality**:
   $w(G) = \#\widehat{G}$ for every compact Hausdorff abelian group $G$ (both finite and infinite).
4. **Additivity of topological weight in compact group extensions**:
   $w(G) \le \max(\aleph_0, \max(w(N), w(G / N)))$ for any closed subgroup $N$ of a compact
   Hausdorff group $G$, with equality $w(G) = \max(w(N), w(G / N))$ whenever $G$ is infinite.
5. **Ivanovskii–Kuz'minov finite-product homeomorphism and density bound for profinite groups**:
   every profinite group $G$ is homeomorphic to a product $\prod_{i \in I} K_i$ of nonempty finite
   discrete spaces over an index type with $\#I \le w(G)$, whence $w(G) \le 2^\kappa$ implies
   $d(G) \le \kappa$ for every $\kappa \ge \aleph_0$.

## Main declarations

- `TopologicalSpace.lift_topologicalDensity_le_of_continuous_surjective`,
  `TopologicalSpace.topologicalDensity_le_of_continuous_surjective`,
  `TopologicalSpace.lift_topologicalWeight_le_of_continuous_isOpenMap_surjective`,
  `TopologicalSpace.topologicalWeight_le_of_continuous_isOpenMap_surjective`,
  `TopologicalSpace.topologicalDensity_uLift`, `TopologicalSpace.topologicalWeight_uLift`,
  `TopologicalSpace.topologicalDensity_le_mk`,
  `TopologicalSpace.topologicalWeight_eq_mk_of_discreteTopology`,
  `TopologicalSpace.topologicalWeight_le_two_pow_topologicalDensity`
- `TopologicalGroup.topologicalWeight_quotient_le`,
  `TopologicalGroup.topologicalDensity_le_mul_quotient`,
  `TopologicalGroup.topologicalDensity_le_of_quotient`,
  `TopologicalGroup.topologicalDensity_le_ker_mul_of_isOpenMap_surjective`,
  `TopologicalGroup.topologicalDensity_comap_le_ker_mul_of_isOpenMap_surjective`,
  `TopologicalGroup.topologicalDensity_comap_le_of_isOpenMap_surjective`
- `TopologicalSpace.topologicalDensity_pi_le_of_card_le_two_pow`,
  `TopologicalSpace.topologicalDensity_pi_le_of_lift_card_le_two_pow`
- `PontryaginDual.mk_pontryaginDual_of_finite`,
  `PontryaginDual.topologicalWeight_eq_mk_pontryaginDual`,
  `PontryaginDual.topologicalWeight_circle`
- `TopologicalGroup.topologicalWeight_le_max_of_isClosed`,
  `TopologicalGroup.topologicalWeight_eq_max_of_isClosed`
- `TopologicalGroup.exists_homeomorph_pi_finite_of_profinite`,
  `TopologicalGroup.topologicalDensity_le_of_profinite`
- `TopologicalSpace.topologicalDensity_real_fun_bool`,
  `TopologicalSpace.aleph0_lt_topologicalDensity_set_real_fun_bool`
-/

public section

open Cardinal Set Topology

/-! ### 1. Surjection, Open-Quotient, Discrete, and Regular-Space Cardinal Bounds -/

namespace TopologicalSpace

section SurjectionAndRegular

universe u v

/-- Universe-polymorphic monotonicity of `TopologicalSpace.topologicalDensity` under continuous
surjections: if $f : X \to Y$ is a continuous surjection, then
$\mathrm{lift}(d(Y)) \le \mathrm{lift}(d(X))$. -/
theorem lift_topologicalDensity_le_of_continuous_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) :
    Cardinal.lift.{u} (topologicalDensity Y) ≤ Cardinal.lift.{v} (topologicalDensity X) := by
  obtain ⟨D, hD, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
  have himg : Dense (f '' D) := hsurj.denseRange.dense_image hf hD
  have hle : topologicalDensity Y ≤ #(f '' D) := topologicalDensity_le_card_of_dense himg
  let g : ↥D → ↥(f '' D) := fun d ↦ ⟨f d.1, d.1, d.2, rfl⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨r, hr⟩ := hg_surj.hasRightInverse
  calc
    Cardinal.lift.{u} (topologicalDensity Y) ≤ Cardinal.lift.{u} #(f '' D) :=
      Cardinal.lift_le.mpr hle
    _ ≤ Cardinal.lift.{v} #D := Cardinal.lift_mk_le'.mpr ⟨⟨r, hr.injective⟩⟩
    _ = Cardinal.lift.{v} (topologicalDensity X) := by rw [hDcard]

/-- Monotonicity of `TopologicalSpace.topologicalDensity` under continuous surjections between
topological spaces in the same universe: $d(Y) \le d(X)$. -/
theorem topologicalDensity_le_of_continuous_surjective {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) :
    topologicalDensity Y ≤ topologicalDensity X := by
  simpa using lift_topologicalDensity_le_of_continuous_surjective hf hsurj

/-- Direct image under any continuous open surjection $f : X \to Y$ maps a topological basis of $X$
to a topological basis of $Y$. -/
lemma isTopologicalBasis_image_of_continuous_isOpenMap_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {B : Set (Set X)}
    (hf : Continuous f) (hopen : IsOpenMap f) (hsurj : Function.Surjective f)
    (hB : IsTopologicalBasis B) :
    IsTopologicalBasis ((Set.image f) '' B) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, hUB, rfl⟩
    exact hopen U (hB.isOpen hUB)
  · intro y V hyV hVopen
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨U, hUB, hxU, hUsub⟩ := hB.exists_subset_of_mem_open hyV (hVopen.preimage hf)
    exact ⟨f '' U, mem_image_of_mem _ hUB, mem_image_of_mem f hxU, image_subset_iff.mpr hUsub⟩

/-- Universe-polymorphic monotonicity of `TopologicalSpace.topologicalWeight` under continuous open
surjections: if $f : X \to Y$ is continuous, open, and surjective, then
$\mathrm{lift}(w(Y)) \le \mathrm{lift}(w(X))$. -/
theorem lift_topologicalWeight_le_of_continuous_isOpenMap_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hopen : IsOpenMap f) (hsurj : Function.Surjective f) :
    Cardinal.lift.{u} (topologicalWeight Y) ≤ Cardinal.lift.{v} (topologicalWeight X) := by
  obtain ⟨B, hB, hBcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  have himg : IsTopologicalBasis ((Set.image f) '' B) :=
    isTopologicalBasis_image_of_continuous_isOpenMap_surjective hf hopen hsurj hB
  have hle : topologicalWeight Y ≤ #((Set.image f) '' B) :=
    topologicalWeight_le_card_of_isTopologicalBasis himg
  let g : ↥B → ↥((Set.image f) '' B) := fun U ↦ ⟨f '' U.1, U.1, U.2, rfl⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨_, U, hU, rfl⟩
    exact ⟨⟨U, hU⟩, rfl⟩
  obtain ⟨r, hr⟩ := hg_surj.hasRightInverse
  calc
    Cardinal.lift.{u} (topologicalWeight Y) ≤ Cardinal.lift.{u} #((Set.image f) '' B) :=
      Cardinal.lift_le.mpr hle
    _ ≤ Cardinal.lift.{v} #B := Cardinal.lift_mk_le'.mpr ⟨⟨r, hr.injective⟩⟩
    _ = Cardinal.lift.{v} (topologicalWeight X) := by rw [hBcard]

/-- Monotonicity of `TopologicalSpace.topologicalWeight` under continuous open surjections between
topological spaces in the same universe: $w(Y) \le w(X)$. -/
theorem topologicalWeight_le_of_continuous_isOpenMap_surjective {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hopen : IsOpenMap f) (hsurj : Function.Surjective f) :
    topologicalWeight Y ≤ topologicalWeight X := by
  simpa using lift_topologicalWeight_le_of_continuous_isOpenMap_surjective hf hopen hsurj

/-- Universe-lifting invariance of `TopologicalSpace.topologicalDensity` on `ULift`. -/
@[simp]
theorem topologicalDensity_uLift (X : Type u) [TopologicalSpace X] :
    topologicalDensity (ULift.{v} X) = Cardinal.lift.{v} (topologicalDensity X) := by
  have h1 := lift_topologicalDensity_le_of_continuous_surjective
    (Homeomorph.ulift.{v, u} (X := X)).continuous (Homeomorph.ulift.{v, u} (X := X)).surjective
  have h2 := lift_topologicalDensity_le_of_continuous_surjective
    (Homeomorph.ulift.{v, u} (X := X)).symm.continuous
    (Homeomorph.ulift.{v, u} (X := X)).symm.surjective
  rw [Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, max u v}] at h1
  rw [Cardinal.lift_id'.{u, max u v}, Cardinal.lift_umax.{u, v}] at h2
  exact le_antisymm h2 h1

/-- Universe-lifting invariance of `TopologicalSpace.topologicalWeight` on `ULift`. -/
@[simp]
theorem topologicalWeight_uLift (X : Type u) [TopologicalSpace X] :
    topologicalWeight (ULift.{v} X) = Cardinal.lift.{v} (topologicalWeight X) := by
  have h1 := lift_topologicalWeight_le_of_continuous_isOpenMap_surjective
    (Homeomorph.ulift.{v, u} (X := X)).continuous (Homeomorph.ulift.{v, u} (X := X)).isOpenMap
    (Homeomorph.ulift.{v, u} (X := X)).surjective
  have h2 := lift_topologicalWeight_le_of_continuous_isOpenMap_surjective
    (Homeomorph.ulift.{v, u} (X := X)).symm.continuous
    (Homeomorph.ulift.{v, u} (X := X)).symm.isOpenMap
    (Homeomorph.ulift.{v, u} (X := X)).symm.surjective
  rw [Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, max u v}] at h1
  rw [Cardinal.lift_id'.{u, max u v}, Cardinal.lift_umax.{u, v}] at h2
  exact le_antisymm h2 h1

/-- For every topological space $X$, the topological density is bounded above by the cardinality
of $X$: $d(X) \le \#X$. -/
theorem topologicalDensity_le_mk (X : Type u) [TopologicalSpace X] :
    topologicalDensity X ≤ #X :=
  (topologicalDensity_le_card_of_dense dense_univ).trans (by simp)

/-- Every discrete topological space $X$ has topological weight equal to its cardinality:
$w(X) = \#X$. -/
theorem topologicalWeight_eq_mk_of_discreteTopology (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] :
    topologicalWeight X = #X := by
  refine le_antisymm ?_ ?_
  · have hB : IsTopologicalBasis (Set.range fun x : X ↦ ({x} : Set X)) := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact isOpen_discrete _
      · intro x U hxU _
        exact ⟨{x}, ⟨x, rfl⟩, rfl, singleton_subset_iff.mpr hxU⟩
    exact (topologicalWeight_le_card_of_isTopologicalBasis hB).trans mk_range_le
  · obtain ⟨B, hB, hBcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
    rw [← hBcard]
    have hmem : ∀ x : X, ({x} : Set X) ∈ B := fun x ↦ by
      obtain ⟨U, hUB, hxU, hUsub⟩ :=
        hB.exists_subset_of_mem_open (mem_singleton x) (isOpen_discrete {x})
      have hUeq : U = {x} := Subset.antisymm hUsub (singleton_subset_iff.mpr hxU)
      exact hUeq ▸ hUB
    exact Cardinal.mk_le_of_injective (f := fun x : X ↦ (⟨{x}, hmem x⟩ : ↥B)) fun x y hxy ↦
      singleton_injective (congrArg Subtype.val hxy)

/-- In every regular topological space $X$, the topological weight is bounded by $2^{d(X)}$:
$w(X) \le 2^{d(X)}$. -/
theorem topologicalWeight_le_two_pow_topologicalDensity (X : Type u) [TopologicalSpace X]
    [RegularSpace X] :
    topologicalWeight X ≤ 2 ^ topologicalDensity X := by
  obtain ⟨S, hS_dense, hS_card⟩ := exists_dense_card_eq_topologicalDensity X
  let RO : Set (Set X) := {R : Set X | IsOpen R ∧ interior (closure R) = R}
  have hRO_basis : IsTopologicalBasis RO := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hR ↦ hR.1) ?_
    intro x O hxO hOopen
    obtain ⟨W, ⟨hxW, hWopen⟩, hclW⟩ := (hasBasis_opens_closure x).mem_iff.mp (hOopen.mem_nhds hxO)
    let R : Set X := interior (closure W)
    have hR_mem : R ∈ RO := by
      refine ⟨isOpen_interior, Subset.antisymm ?_ (interior_maximal subset_closure isOpen_interior)⟩
      have hcl_sub : closure R ⊆ closure W :=
        (closure_mono interior_subset).trans closure_closure.le
      exact interior_mono hcl_sub
    exact ⟨R, hR_mem, interior_maximal subset_closure hWopen hxW, interior_subset.trans hclW⟩
  have hcl_inter : ∀ {O : Set X}, IsOpen O → closure (O ∩ S) = closure O := fun {O} hO ↦ by
    refine Subset.antisymm (closure_mono inter_subset_left) fun z hz ↦ mem_closure_iff.mpr ?_
    intro V hV hzV
    have hVO_ne : (V ∩ O).Nonempty := mem_closure_iff.mp hz V hV hzV
    obtain ⟨y, ⟨hyV, hyO⟩, hyS⟩ := hS_dense.inter_open_nonempty (V ∩ O) (hV.inter hO) hVO_ne
    exact ⟨y, hyV, hyO, hyS⟩
  let φ : ↥RO → Set ↥S := fun R ↦ (Subtype.val : ↥S → X) ⁻¹' R.1
  have hφ_inj : Function.Injective φ := by
    intro R₁ R₂ hφeq
    apply Subtype.ext
    have himg : R₁.1 ∩ S = R₂.1 ∩ S := by
      have h := congrArg (Set.image (Subtype.val : ↥S → X)) hφeq
      simpa only [φ, Subtype.image_preimage_coe, inter_comm] using h
    calc
      R₁.1 = interior (closure R₁.1) := R₁.2.2.symm
      _ = interior (closure (R₁.1 ∩ S)) := by rw [hcl_inter R₁.2.1]
      _ = interior (closure (R₂.1 ∩ S)) := by rw [himg]
      _ = interior (closure R₂.1) := by rw [hcl_inter R₂.2.1]
      _ = R₂.1 := R₂.2.2
  calc
    topologicalWeight X ≤ #RO := topologicalWeight_le_card_of_isTopologicalBasis hRO_basis
    _ ≤ #(Set ↥S) := Cardinal.mk_le_of_injective hφ_inj
    _ = 2 ^ #S := Cardinal.mk_set
    _ = 2 ^ topologicalDensity X := by rw [hS_card]

end SurjectionAndRegular

end TopologicalSpace

namespace TopologicalGroup

section OpenQuotient

open TopologicalSpace

universe u

/-- For any topological group $G$ and any subgroup $N \le G$, the left coset space $G / N$ satisfies
$w(G / N) \le w(G)$. -/
theorem topologicalWeight_quotient_le (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) :
    topologicalWeight (G ⧸ N) ≤ topologicalWeight G :=
  topologicalWeight_le_of_continuous_isOpenMap_surjective
    QuotientGroup.continuous_mk (QuotientGroup.isOpenMap_coe (N := N)) QuotientGroup.mk_surjective

/-- Submultiplicativity of topological density along subgroup quotients: for any topological group
$G$ and any subgroup $N \le G$, $d(G) \le d(N) \cdot d(G / N)$. -/
theorem topologicalDensity_le_mul_quotient (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) :
    topologicalDensity G ≤ topologicalDensity N * topologicalDensity (G ⧸ N) := by
  obtain ⟨DN, hDN_dense, hDN_card⟩ := exists_dense_card_eq_topologicalDensity N
  obtain ⟨DQ, hDQ_dense, hDQ_card⟩ := exists_dense_card_eq_topologicalDensity (G ⧸ N)
  choose g hg using fun y : ↥DQ ↦ QuotientGroup.mk_surjective y.1
  let φ : ↥DN × ↥DQ → G := fun p ↦ g p.2 * (p.1.1 : G)
  have hdense : Dense (Set.range φ) := by
    rw [dense_iff_inter_open]
    intro U hU ⟨x, hxU⟩
    let π : G → G ⧸ N := QuotientGroup.mk
    have hπU_open : IsOpen (π '' U) := QuotientGroup.isOpenMap_coe (N := N) U hU
    have hπU_ne : (π '' U).Nonempty := ⟨π x, x, hxU, rfl⟩
    obtain ⟨y₀, ⟨u, huU, hπu⟩, hy₀DQ⟩ := hDQ_dense.inter_open_nonempty (π '' U) hπU_open hπU_ne
    let y : ↥DQ := ⟨y₀, hy₀DQ⟩
    have hmemN : (g y)⁻¹ * u ∈ N := QuotientGroup.eq.mp ((hg y).trans hπu.symm)
    let V : Set N := (fun n : N ↦ g y * (n : G)) ⁻¹' U
    have hVopen : IsOpen V := hU.preimage (continuous_const.mul continuous_subtype_val)
    have hVne : V.Nonempty := ⟨⟨(g y)⁻¹ * u, hmemN⟩, by simpa [V] using huU⟩
    obtain ⟨n₀, hn₀V, hn₀DN⟩ := hDN_dense.inter_open_nonempty V hVopen hVne
    exact ⟨φ (⟨n₀, hn₀DN⟩, y), hn₀V, mem_range_self _⟩
  calc
    topologicalDensity G ≤ #(Set.range φ) := topologicalDensity_le_card_of_dense hdense
    _ ≤ #(↥DN × ↥DQ) := mk_range_le
    _ = #DN * #DQ := by simp only [Cardinal.mk_prod, Cardinal.lift_id]
    _ = topologicalDensity N * topologicalDensity (G ⧸ N) := by rw [hDN_card, hDQ_card]

/-- If $N \le G$ is a subgroup of a topological group $G$ and $\kappa \ge \aleph_0$ satisfies
$d(N) \le \kappa$ and $d(G / N) \le \kappa$, then $d(G) \le \kappa$. -/
theorem topologicalDensity_le_of_quotient {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hN : topologicalDensity N ≤ κ) (hQ : topologicalDensity (G ⧸ N) ≤ κ) :
    topologicalDensity G ≤ κ :=
  (topologicalDensity_le_mul_quotient G N).trans
    ((mul_le_mul' hN hQ).trans_eq (Cardinal.mul_eq_self hκ))

/-- If $\pi : G \to H$ is a continuous, open, surjective group homomorphism from a topological
group $G$ onto a group $H$ equipped with a topology, then
$d(G) \le d(\ker \pi) \cdot d(H)$. -/
theorem topologicalDensity_le_ker_mul_of_isOpenMap_surjective {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    {π : G →* H} (hcont : Continuous π) (hopen : IsOpenMap π) (hsurj : Function.Surjective π) :
    topologicalDensity G ≤ topologicalDensity π.ker * topologicalDensity H := by
  let e : G ⧸ π.ker ≃* H := QuotientGroup.quotientKerEquivOfSurjective π hsurj
  have he_cont : Continuous e := by
    refine (QuotientGroup.isQuotientMap_mk π.ker).continuous_iff.mpr ?_
    have hcomp : (e : G ⧸ π.ker → H) ∘ (QuotientGroup.mk : G → G ⧸ π.ker) = π := by
      ext g; rfl
    rw [hcomp]
    exact hcont
  have he_symm_cont : Continuous e.symm := by
    have hq : IsOpenQuotientMap π := ⟨hsurj, hcont, hopen⟩
    refine hq.isQuotientMap.continuous_iff.mpr ?_
    have hcomp : (e.symm : H → G ⧸ π.ker) ∘ π = (QuotientGroup.mk : G → G ⧸ π.ker) := by
      ext g
      exact e.symm_apply_apply (QuotientGroup.mk g)
    rw [hcomp]
    exact QuotientGroup.continuous_mk
  let eₜ : (G ⧸ π.ker) ≃ₜ H :=
    { toEquiv := e.toEquiv
      continuous_toFun := he_cont
      continuous_invFun := he_symm_cont }
  rw [← eₜ.topologicalDensity_eq]
  exact topologicalDensity_le_mul_quotient G π.ker

/-- If $\pi : G \to H$ is a continuous, open, surjective group homomorphism from a topological
group $G$ onto a group $H$ equipped with a topology, then for every subgroup $D \le H$, its
preimage subgroup $\pi^{-1}(D) \le G$ satisfies
$d(\pi^{-1}(D)) \le d(\ker \pi) \cdot d(D)$. -/
theorem topologicalDensity_comap_le_ker_mul_of_isOpenMap_surjective {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    {π : G →* H} (hcont : Continuous π) (hopen : IsOpenMap π) (hsurj : Function.Surjective π)
    (D : Subgroup H) :
    topologicalDensity (D.comap π) ≤ topologicalDensity π.ker * topologicalDensity D := by
  let πD : D.comap π →* D :=
    { toFun := (D : Set H).restrictPreimage π
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
  have hπD_cont : Continuous πD := hcont.restrictPreimage
  have hπD_open : IsOpenMap πD := IsOpenMap.restrictPreimage hopen (D : Set H)
  have hπD_surj : Function.Surjective πD := hsurj.restrictPreimage (D : Set H)
  let eKer : πD.ker ≃ₜ π.ker :=
    { toFun := fun x ↦
        ⟨x.1.1, MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp x.2))⟩
      invFun := fun y ↦
        ⟨⟨y.1, by simp [Subgroup.mem_comap, MonoidHom.mem_ker.mp y.2, D.one_mem]⟩,
          MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp y.2))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_induced_rng.mpr (by fun_prop)
      continuous_invFun :=
        continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val) }
  rw [← eKer.topologicalDensity_eq]
  exact topologicalDensity_le_ker_mul_of_isOpenMap_surjective hπD_cont hπD_open hπD_surj

/-- Infinite-cardinal specialization of
`TopologicalGroup.topologicalDensity_comap_le_ker_mul_of_isOpenMap_surjective`: if
$\pi : G \to H$ is continuous, open, and surjective, $\kappa \ge \aleph_0$,
$d(\ker \pi) \le \kappa$, and $d(D) \le \kappa$, then $d(\pi^{-1}(D)) \le \kappa$. -/
theorem topologicalDensity_comap_le_of_isOpenMap_surjective {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    {π : G →* H} (hcont : Continuous π) (hopen : IsOpenMap π) (hsurj : Function.Surjective π)
    {D : Subgroup H} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hker : topologicalDensity π.ker ≤ κ)
    (hD : topologicalDensity D ≤ κ) :
    topologicalDensity (D.comap π) ≤ κ :=
  (topologicalDensity_comap_le_ker_mul_of_isOpenMap_surjective hcont hopen hsurj D).trans
    ((mul_le_mul' hker hD).trans_eq (Cardinal.mul_eq_self hκ))

end OpenQuotient

end TopologicalGroup

/-! ### 2. Generalized Hewitt–Marczewski–Pondiczery Theorem -/

namespace TopologicalSpace

section GeneralizedPondiczery

universe u v

private lemma mk_fin_fun_le_of_aleph0_le {A : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hA : #A = κ) : ∀ m : ℕ, #(Fin m → A) ≤ κ
  | 0 => by
    have : Unique (Fin 0 → A) := inferInstance
    simpa [Cardinal.mk_eq_one] using one_le_aleph0.trans hκ
  | m + 1 => by
    let e : (Fin (m + 1) → A) ≃ A × (Fin m → A) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun f ↦ by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨a, g⟩ ↦ by ext <;> simp }
    calc
      #(Fin (m + 1) → A) = #(A × (Fin m → A)) := Cardinal.mk_congr e
      _ = #A * #(Fin m → A) := by simp only [Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ κ * κ := mul_le_mul' hA.le (mk_fin_fun_le_of_aleph0_le hκ hA m)
      _ = κ := Cardinal.mul_eq_self hκ

/-- **Generalized Hewitt–Marczewski–Pondiczery Theorem**: for every infinite cardinal
$\kappa \ge \aleph_0$, every index type $I$ with $\#I \le 2^\kappa$, and every family
$(X_i)_{i \in I}$ of topological spaces satisfying $d(X_i) \le \kappa$ for all $i \in I$, the
product space satisfies $d(\prod_{i \in I} X_i) \le \kappa$. -/
theorem topologicalDensity_pi_le_of_card_le_two_pow {I : Type u} {X : I → Type u}
    [∀ i, TopologicalSpace (X i)] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : #I ≤ 2 ^ κ)
    (hd : ∀ i, topologicalDensity (X i) ≤ κ) :
    topologicalDensity (∀ i, X i) ≤ κ := by
  classical
  rcases isEmpty_or_nonempty (∀ i, X i) with hempty | ⟨⟨x₀⟩⟩
  · rw [topologicalDensity_of_isEmpty (∀ i, X i)]
    exact OrderBot.bot_le _
  · let A : Type u := κ.out
    have hA_card : #A = κ := Cardinal.mk_out κ
    have hA_ne : Nonempty A :=
      Cardinal.mk_ne_zero_iff.mp (hA_card.symm ▸ (aleph0_pos.trans_le hκ).ne')
    have hbool_card : #(A → Bool) = 2 ^ κ := by
      simp [hA_card]
    obtain ⟨ι⟩ : Nonempty (I ↪ (A → Bool)) := by
      rw [← Cardinal.le_def]
      exact hI.trans_eq hbool_card.symm
    choose D hD_dense hD_card using fun i : I ↦ exists_dense_card_eq_topologicalDensity (X i)
    have hD_ne : ∀ i : I, Nonempty ↥(D i) := fun i ↦ by
      have : Nonempty (X i) := ⟨x₀ i⟩
      exact (hD_dense i).nonempty.to_subtype
    have hD_emb : ∀ i : I, Nonempty (↥(D i) ↪ A) := fun i ↦ by
      rw [← Cardinal.le_def]
      exact (hD_card i).trans_le ((hd i).trans_eq hA_card.symm)
    let embD : ∀ i : I, ↥(D i) ↪ A := fun i ↦ (hD_emb i).some
    have hφ : ∀ i : I, ∃ φ : A → X i, D i ⊆ Set.range φ := fun i ↦ by
      obtain ⟨r, hr⟩ := (embD i).injective.hasLeftInverse
      refine ⟨fun a ↦ (r a).1, fun x hx ↦ ⟨embD i ⟨x, hx⟩, ?_⟩⟩
      exact congrArg Subtype.val (hr ⟨x, hx⟩)
    choose φ hφ_sub using hφ
    let Param : Type u := Σ F : Finset A, (↥F → Bool) → A
    let Ψ : Param → (∀ i, X i) := fun ⟨F, s⟩ i ↦ φ i (s fun a : ↥F ↦ ι i a.1)
    have hΨ_dense : Dense (Set.range Ψ) := by
      rw [dense_iff_inter_open]
      intro W hW ⟨z₀, hz₀W⟩
      obtain ⟨J, U, hU, hJsub⟩ := isOpen_pi_iff.mp hW z₀ hz₀W
      have hex_a : ∀ i : I, ∃ a : A, i ∈ J → φ i a ∈ U i := fun i ↦ by
        by_cases hi : i ∈ J
        · obtain ⟨y, hyU, hyD⟩ :=
            (hD_dense i).inter_open_nonempty (U i) (hU i hi).1 ⟨z₀ i, (hU i hi).2⟩
          obtain ⟨a, ha⟩ := hφ_sub i hyD
          exact ⟨a, fun _ ↦ ha.symm ▸ hyU⟩
        · exact ⟨hA_ne.some, fun h ↦ (hi h).elim⟩
      choose γ hγ using hex_a
      let Pairs : Finset (I × I) := (J ×ˢ J).filter fun p ↦ p.1 ≠ p.2
      have hsep : ∀ p : ↥Pairs, ∃ a : A, ι p.1.1 a ≠ ι p.1.2 a := fun p ↦ by
        have hne : p.1.1 ≠ p.1.2 := (Finset.mem_filter.mp p.2).2
        exact Function.ne_iff.mp (ι.injective.ne hne)
      choose aSep haSep using hsep
      let F : Finset A := Pairs.attach.image aSep
      have hinjJ : ∀ i ∈ J, ∀ j ∈ J,
          (fun a : ↥F ↦ ι i a.1) = (fun a : ↥F ↦ ι j a.1) → i = j := by
        intro i hi j hj heq
        by_contra hij
        let p : ↥Pairs := ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩⟩
        have haF : aSep p ∈ F := Finset.mem_image_of_mem aSep (Finset.mem_attach _ p)
        exact haSep p (congrFun heq (⟨aSep p, haF⟩ : ↥F))
      let s : (↥F → Bool) → A := fun b ↦
        if h : ∃ i ∈ J, (fun a : ↥F ↦ ι i a.1) = b then γ h.choose else hA_ne.some
      let p₀ : Param := ⟨F, s⟩
      refine ⟨Ψ p₀, hJsub fun i hiJ ↦ ?_, mem_range_self p₀⟩
      have hiJ' : i ∈ J := Finset.mem_coe.mp hiJ
      have hex : ∃ j ∈ J, (fun a : ↥F ↦ ι j a.1) = fun a : ↥F ↦ ι i a.1 := ⟨i, hiJ', rfl⟩
      have hs_eq : s (fun a : ↥F ↦ ι i a.1) = γ i := by
        dsimp only [s]
        split_ifs
        have hchoose := hex.choose_spec
        rw [hinjJ hex.choose hchoose.1 i hiJ' hchoose.2]
      change φ i (s fun a : ↥F ↦ ι i a.1) ∈ U i
      rw [hs_eq]
      exact hγ i hiJ'
    have hFinset_card : #(Finset A) ≤ κ := by
      have hinj_list : Function.Injective (Finset.toList : Finset A → List A) := fun s₁ s₂ h ↦
        Finset.ext fun a ↦ by rw [← Finset.mem_toList, h, Finset.mem_toList]
      calc
        #(Finset A) ≤ #(List A) := Cardinal.mk_le_of_injective hinj_list
        _ ≤ max ℵ₀ #A := Cardinal.mk_list_le_max A
        _ = κ := by rw [hA_card, max_eq_right hκ]
    have hParam_card : #Param ≤ κ := by
      rw [Cardinal.mk_sigma]
      calc
        Cardinal.sum (fun F : Finset A ↦ #((↥F → Bool) → A))
          ≤ Cardinal.sum (fun _ : Finset A ↦ κ) := by
            refine Cardinal.sum_le_sum _ _ fun F ↦ ?_
            let m : ℕ := Fintype.card (↥F → Bool)
            let eF : (↥F → Bool) ≃ Fin m := Fintype.equivFin (↥F → Bool)
            have heqv : ((↥F → Bool) → A) ≃ (Fin m → A) := Equiv.arrowCongr eF (Equiv.refl A)
            exact (Cardinal.mk_congr heqv).trans_le (mk_fin_fun_le_of_aleph0_le hκ hA_card m)
        _ = #(Finset A) * κ := Cardinal.sum_const' _ _
        _ ≤ κ * κ := mul_le_mul' hFinset_card le_rfl
        _ = κ := Cardinal.mul_eq_self hκ
    exact (topologicalDensity_le_card_of_dense hΨ_dense).trans (mk_range_le.trans hParam_card)

/-- Universe-polymorphic **Generalized Hewitt–Marczewski–Pondiczery Theorem** for an index type
`I : Type v` and factor spaces `X : I → Type u`. -/
theorem topologicalDensity_pi_le_of_lift_card_le_two_pow {I : Type v} {X : I → Type u}
    [∀ i, TopologicalSpace (X i)] {κ : Cardinal.{max v u}} (hκ : ℵ₀ ≤ κ)
    (hI : Cardinal.lift.{u} #I ≤ 2 ^ κ)
    (hd : ∀ i, Cardinal.lift.{v} (topologicalDensity (X i)) ≤ κ) :
    topologicalDensity (∀ i, X i) ≤ κ := by
  let e : (∀ i : I, X i) ≃ₜ ∀ j : ULift.{u} I, ULift.{v} (X j.down) :=
    { toFun := fun f j ↦ ULift.up (f j.down)
      invFun := fun g i ↦ (g (ULift.up i)).down
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun j ↦
        (Homeomorph.ulift.{v, u} (X := X j.down)).symm.continuous.comp (continuous_apply j.down)
      continuous_invFun := continuous_pi fun i ↦
        (Homeomorph.ulift.{v, u} (X := X i)).continuous.comp (continuous_apply (ULift.up i)) }
  rw [e.topologicalDensity_eq]
  refine topologicalDensity_pi_le_of_card_le_two_pow hκ ?_ fun j ↦ ?_
  · simpa [Cardinal.mk_uLift] using hI
  · simpa [topologicalDensity_uLift] using hd j.down

end GeneralizedPondiczery

end TopologicalSpace

/-! ### 3. Topological Weight of Compact Abelian Groups via Pontryagin Duality -/

namespace PontryaginDual

section DualWeight

open TopologicalSpace

universe u

/-- For every finite Hausdorff commutative topological group $G$, the Pontryagin dual has
cardinality $\#\widehat{G} = \#G$. -/
theorem mk_pontryaginDual_of_finite (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Finite G] :
    #(PontryaginDual G) = #G := by
  classical
  have : CompactSpace G := Finite.compactSpace
  have : DiscreteTopology G := inferInstance
  have := Fintype.ofFinite G
  have horth : ∀ ψ χ : PontryaginDual G,
      (∑ g : G, (starRingEnd ℂ) (ψ g : ℂ) * (χ g : ℂ)) =
        if ψ = χ then (Fintype.card G : ℂ) else 0 := by
    intro ψ χ
    split_ifs with h
    · subst h
      have hterm : ∀ g : G, (starRingEnd ℂ) (ψ g : ℂ) * (ψ g : ℂ) = 1 := fun g ↦ by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      simp_rw [hterm]
      simp
    · have hex : ∃ h₀ : G, ψ h₀ ≠ χ h₀ := by
        by_contra hall
        push Not at hall
        exact h (PontryaginDual.ext hall)
      obtain ⟨h₀, hh₀⟩ := hex
      set Ssum : ℂ := ∑ g : G, (starRingEnd ℂ) (ψ g : ℂ) * (χ g : ℂ)
      have hshift : Ssum = ((starRingEnd ℂ) (ψ h₀ : ℂ) * (χ h₀ : ℂ)) * Ssum := by
        have heqv : Ssum = ∑ g : G, (starRingEnd ℂ) (ψ (h₀ * g) : ℂ) * (χ (h₀ * g) : ℂ) :=
          (Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun _ ↦ rfl).symm
        calc
          Ssum = ∑ g : G, (starRingEnd ℂ) (ψ (h₀ * g) : ℂ) * (χ (h₀ * g) : ℂ) := heqv
          _ = ∑ g : G, ((starRingEnd ℂ) (ψ h₀ : ℂ) * (χ h₀ : ℂ)) *
                ((starRingEnd ℂ) (ψ g : ℂ) * (χ g : ℂ)) := by
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              rw [MulHomClass.map_mul ψ, MulHomClass.map_mul χ, Circle.coe_mul, Circle.coe_mul,
                _root_.map_mul]
              ring
          _ = ((starRingEnd ℂ) (ψ h₀ : ℂ) * (χ h₀ : ℂ)) * Ssum := by rw [← Finset.mul_sum]
      have hcoef_ne : (starRingEnd ℂ) (ψ h₀ : ℂ) * (χ h₀ : ℂ) ≠ 1 := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
        intro hc
        exact hh₀ (inv_mul_eq_one.mp (Circle.ext hc))
      have hzero : ((starRingEnd ℂ) (ψ h₀ : ℂ) * (χ h₀ : ℂ) - 1) * Ssum = 0 := by
        linear_combination -hshift
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcoef_ne)
  have hli : LinearIndependent ℂ (toContinuousMap (G := G)) := by
    refine linearIndependent_iff'.mpr fun s c hsum ψ hψs ↦ ?_
    have heval : ∀ g : G, ∑ χ ∈ s, c χ * (χ g : ℂ) = 0 := fun g ↦ by
      have h0 := congrArg (fun f : C(G, ℂ) ↦ f g) hsum
      simpa [ContinuousMap.coe_sum] using h0
    have hpair : ∑ g : G, (starRingEnd ℂ) (ψ g : ℂ) * (∑ χ ∈ s, c χ * (χ g : ℂ)) = 0 := by
      simp [heval]
    have hswap : (∑ g : G, (starRingEnd ℂ) (ψ g : ℂ) * (∑ χ ∈ s, c χ * (χ g : ℂ))) =
        ∑ χ ∈ s, c χ * (∑ g : G, (starRingEnd ℂ) (ψ g : ℂ) * (χ g : ℂ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    rw [hswap] at hpair
    simp_rw [horth ψ] at hpair
    rw [Finset.sum_eq_single ψ (fun χ _ hχψ ↦ by simp [Ne.symm hχψ])
      (fun hnot ↦ (hnot hψs).elim)] at hpair
    simp only [ ↓reduceIte] at hpair
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_eq_zero.mp hpair).resolve_right hcard_ne
  let eC : C(G, ℂ) ≃ₗ[ℂ] (G → ℂ) :=
    { toFun := DFunLike.coe
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨f, continuous_of_discreteTopology⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : FiniteDimensional ℂ (G → ℂ) := Module.Finite.pi
  have : FiniteDimensional ℂ C(G, ℂ) := FiniteDimensional.of_injective eC.toLinearMap eC.injective
  let S : Submodule ℂ C(G, ℂ) := Submodule.span ℂ (Set.range (toContinuousMap (G := G)))
  have hS_closed : IsClosed (S : Set C(G, ℂ)) := S.isClosed_of_finiteDimensional
  have hS_univ : (S : Set C(G, ℂ)) = Set.univ := by
    rw [← hS_closed.closure_eq, dense_span_toContinuousMap.closure_eq]
  have hS_top : S = ⊤ := SetLike.coe_injective hS_univ
  let bDual : Module.Basis (PontryaginDual G) ℂ (G → ℂ) := (Module.Basis.mk hli hS_top.ge).map eC
  let bG : Module.Basis G ℂ (G → ℂ) := Pi.basisFun ℂ G
  have hcard_eq : Fintype.card (PontryaginDual G) = Fintype.card G := by
    rw [← Module.finrank_eq_card_basis bDual, ← Module.finrank_eq_card_basis bG]
  simp only [Cardinal.mk_fintype, hcard_eq]

/-- **Weight of compact Hausdorff abelian groups via Pontryagin duality** (Hewitt–Ross, 24.15):
for every compact Hausdorff abelian topological group $G$, $w(G) = \#\widehat{G}$. -/
theorem topologicalWeight_eq_mk_pontryaginDual (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    topologicalWeight G = #(PontryaginDual G) := by
  by_cases hfin : Finite G
  · have : DiscreteTopology G := inferInstance
    rw [topologicalWeight_eq_mk_of_discreteTopology G, mk_pontryaginDual_of_finite G]
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    have hinf_dual : Infinite (PontryaginDual G) := by
      by_contra hnotinf
      have : Finite (PontryaginDual G) := not_infinite_iff_finite.mp hnotinf
      have : CompactSpace (PontryaginDual G) := Finite.compactSpace
      have : Finite (PontryaginDual (PontryaginDual G)) := inferInstance
      exact hfin (Finite.of_equiv _ (compactEvalEquiv G).toEquiv.symm)
    have haleph_dual : ℵ₀ ≤ #(PontryaginDual G) := Cardinal.aleph0_le_mk (PontryaginDual G)
    have haleph_w : ℵ₀ ≤ topologicalWeight G :=
      aleph0_le_piWeight.trans (piWeight_le_topologicalWeight G)
    refine le_antisymm ?_ ?_
    · let evReal : G → (PontryaginDual G × Bool → ℝ) := fun g p ↦
        if p.2 then (p.1 g : ℂ).re else (p.1 g : ℂ).im
      have hev_cont : Continuous evReal := by
        refine continuous_pi fun ⟨χ, b⟩ ↦ ?_
        cases b
        · exact Complex.continuous_im.comp (continuous_subtype_val.comp χ.continuous)
        · exact Complex.continuous_re.comp (continuous_subtype_val.comp χ.continuous)
      have hev_inj : Function.Injective evReal := by
        intro x y hxy
        by_contra hne
        obtain ⟨χ, hχ⟩ := exists_apply_ne hne
        have hre : (χ x : ℂ).re = (χ y : ℂ).re := congrFun hxy (χ, true)
        have him : (χ x : ℂ).im = (χ y : ℂ).im := congrFun hxy (χ, false)
        exact hχ (Subtype.ext (Complex.ext hre him))
      have hev_emb : IsEmbedding evReal := hev_cont.isClosedEmbedding hev_inj |>.isEmbedding
      have hprod_card : #(PontryaginDual G × Bool) = #(PontryaginDual G) := by
        rw [Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_uzero, Cardinal.lift_ofNat]
        refine le_antisymm ?_ ?_
        · calc
            #(PontryaginDual G) * 2 ≤ #(PontryaginDual G) * ℵ₀ :=
              mul_le_mul' le_rfl (by simp : (2 : Cardinal.{u}) ≤ ℵ₀)
            _ = #(PontryaginDual G) :=
              Cardinal.mul_eq_left haleph_dual haleph_dual aleph0_pos.ne'
        · simpa using mul_le_mul' (le_rfl : #(PontryaginDual G) ≤ #(PontryaginDual G))
            (one_le_two : (1 : Cardinal.{u}) ≤ 2)
      calc
        topologicalWeight G ≤ topologicalWeight (PontryaginDual G × Bool → ℝ) :=
          topologicalWeight_le_of_isEmbedding hev_emb
        _ ≤ max ℵ₀ #(PontryaginDual G × Bool) :=
          topologicalWeight_pi_real_le_max_aleph0 (PontryaginDual G × Bool)
        _ = #(PontryaginDual G) := by rw [hprod_card, max_eq_right haleph_dual]
    · classical
      let U₀ : Set Circle := Circle.centeredArc (Real.pi / 2)
      have hU₀_open : IsOpen U₀ := Circle.isOpen_centeredArc (Real.pi / 2)
      have h1U₀ : (1 : Circle) ∈ U₀ := by
        rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
        simp [Real.pi_pos]
      have hdiv_open : IsOpen ((fun p : Circle × Circle ↦ p.1 * p.2⁻¹) ⁻¹' U₀) :=
        hU₀_open.preimage (continuous_fst.mul continuous_snd.inv)
      have h11_mem : ((1 : Circle), (1 : Circle)) ∈
          (fun p : Circle × Circle ↦ p.1 * p.2⁻¹) ⁻¹' U₀ := by
        simpa using h1U₀
      obtain ⟨V₁, V₂, hV₁o, hV₂o, h1V₁, h1V₂, hVsub⟩ :=
        isOpen_prod_iff.mp hdiv_open 1 1 h11_mem
      let V : Set Circle := V₁ ∩ V₂
      have hVo : IsOpen V := hV₁o.inter hV₂o
      have h1V : (1 : Circle) ∈ V := ⟨h1V₁, h1V₂⟩
      let W : Circle → Set Circle := fun c ↦ (fun w : Circle ↦ c⁻¹ * w) ⁻¹' V
      have hWo : ∀ c : Circle, IsOpen (W c) := fun c ↦
        hVo.preimage (continuous_const.mul continuous_id)
      have hcW : ∀ c : Circle, c ∈ W c := fun c ↦ by simp [W, h1V]
      have hW_ratio : ∀ c w₁ w₂ : Circle, w₁ ∈ W c → w₂ ∈ W c → w₁ * w₂⁻¹ ∈ U₀ := by
        intro c w₁ w₂ hw₁ hw₂
        have hmem : (c⁻¹ * w₁) * (c⁻¹ * w₂)⁻¹ ∈ U₀ :=
          @hVsub (c⁻¹ * w₁, c⁻¹ * w₂) ⟨hw₁.1, hw₂.2⟩
        have heq : (c⁻¹ * w₁) * (c⁻¹ * w₂)⁻¹ = w₁ * w₂⁻¹ := by
          rw [mul_inv_rev, inv_inv, mul_comm w₂⁻¹ c, mul_comm c⁻¹ w₁, mul_assoc,
            inv_mul_cancel_left]
        rwa [heq] at hmem
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
        (fun z _ ↦ mem_iUnion.mpr ⟨z, hcW z⟩)
      let M : Type u := ULift.{u} ↥t
      have hM_cov : ∀ z : Circle, ∃ m : M, z ∈ W m.down.1 := fun z ↦ by
        obtain ⟨c, hct, hzc⟩ := mem_iUnion₂.mp (ht (mem_univ z))
        exact ⟨ULift.up ⟨c, hct⟩, hzc⟩
      obtain ⟨ℬ, hℬ_basis, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight G
      have hex_BM : ∀ (χ : PontryaginDual G) (x : G),
          ∃ p : ↥ℬ × M, x ∈ p.1.1 ∧ p.1.1 ⊆ χ ⁻¹' W p.2.down.1 := fun χ x ↦ by
        obtain ⟨m, hm⟩ := hM_cov (χ x)
        obtain ⟨B, hBℬ, hxB, hBsub⟩ :=
          hℬ_basis.exists_subset_of_mem_open hm ((hWo m.down.1).preimage χ.continuous)
        exact ⟨(⟨B, hBℬ⟩, m), hxB, hBsub⟩
      choose pBM hxBM hsubBM using hex_BM
      have hfin_cov : ∀ χ : PontryaginDual G,
          ∃ s : Finset G, ∀ g : G, ∃ x ∈ s, g ∈ (pBM χ x).1.1 := fun χ ↦ by
        obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : G ↦ (pBM χ x).1.1)
          (fun x ↦ hℬ_basis.isOpen (pBM χ x).1.2)
          (fun x _ ↦ mem_iUnion.mpr ⟨x, hxBM χ x⟩)
        refine ⟨s, fun g ↦ ?_⟩
        obtain ⟨x, hxs, hgx⟩ := mem_iUnion₂.mp (hs (mem_univ g))
        exact ⟨x, hxs, hgx⟩
      choose sCov hsCov using hfin_cov
      let Λ : PontryaginDual G → List (↥ℬ × M) := fun χ ↦ (sCov χ).toList.map (pBM χ)
      have hΛ_inj : Function.Injective Λ := by
        intro χ₁ χ₂ hΛeq
        refine PontryaginDual.ext fun g ↦ ?_
        have hratio_all : ∀ x : G, χ₁ x * (χ₂ x)⁻¹ ∈ U₀ := fun x ↦ by
          obtain ⟨x₁, hx₁s, hxp⟩ := hsCov χ₁ x
          have hmem₁ : pBM χ₁ x₁ ∈ Λ χ₁ :=
            List.mem_map_of_mem (Finset.mem_toList.mpr hx₁s)
          have hmem₂ : pBM χ₁ x₁ ∈ Λ χ₂ := hΛeq ▸ hmem₁
          obtain ⟨x₂, -, hp_eq⟩ := List.mem_map.mp hmem₂
          have h₁ : χ₁ x ∈ W (pBM χ₁ x₁).2.down.1 := hsubBM χ₁ x₁ hxp
          have h₂ : χ₂ x ∈ W (pBM χ₁ x₁).2.down.1 := by
            rw [← hp_eq]
            exact hsubBM χ₂ x₂ (by rwa [hp_eq])
          exact hW_ratio (pBM χ₁ x₁).2.down.1 (χ₁ x) (χ₂ x) h₁ h₂
        have heq1 : (χ₁ * χ₂⁻¹) g = 1 := by
          refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
          rw [← map_pow, mul_apply, inv_apply]
          exact hratio_all (g ^ n)
        exact mul_inv_eq_one.mp heq1
      have hM_fin : Finite M := inferInstance
      have hℬ_inf : ℵ₀ ≤ #↥ℬ := hℬ_card.symm ▸ haleph_w
      have hBM_le : #(↥ℬ × M) ≤ #↥ℬ := by
        simp only [Cardinal.mk_prod, Cardinal.lift_id]
        calc
          #↥ℬ * #M ≤ #↥ℬ * ℵ₀ := mul_le_mul' le_rfl (Cardinal.lt_aleph0_of_finite M).le
          _ = #↥ℬ := Cardinal.mul_eq_left hℬ_inf hℬ_inf aleph0_pos.ne'
      calc
        #(PontryaginDual G) ≤ #(List (↥ℬ × M)) := Cardinal.mk_le_of_injective hΛ_inj
        _ ≤ max ℵ₀ #(↥ℬ × M) := Cardinal.mk_list_le_max (↥ℬ × M)
        _ ≤ #↥ℬ := max_le hℬ_inf hBM_le
        _ = topologicalWeight G := hℬ_card

end DualWeight

end PontryaginDual

/-! ### 4. Additivity of Topological Weight in Compact Group Extensions -/

namespace TopologicalGroup

section WeightExtension

open TopologicalSpace

universe u

/-- For any compact Hausdorff topological group $G$ and any closed subgroup $N \le G$,
$w(G) \le \max(\aleph_0, \max(w(N), w(G / N)))$. -/
theorem topologicalWeight_le_max_of_isClosed (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {N : Subgroup G}
    (hN : IsClosed (N : Set G)) :
    topologicalWeight G ≤ max ℵ₀ (max (topologicalWeight N) (topologicalWeight (G ⧸ N))) := by
  let τ : Cardinal.{u} := max ℵ₀ (max (topologicalWeight N) (topologicalWeight (G ⧸ N)))
  have hτ_aleph0 : ℵ₀ ≤ τ := le_max_left _ _
  have hτ_N : topologicalWeight N ≤ τ := (le_max_left _ _).trans (le_max_right _ _)
  have hτ_Q : topologicalWeight (G ⧸ N) ≤ τ := (le_max_right _ _).trans (le_max_right _ _)
  have : IsClosed (N : Set G) := hN
  have : T2Space (G ⧸ N) := inferInstance
  have : T3Space (G ⧸ N) := inferInstance
  obtain ⟨𝒰₁, h𝒰₁_open, h𝒰₁_inter, h𝒰₁_card⟩ := exists_diagonal_family_card_eq (G ⧸ N)
  have h𝒰₁_le : #𝒰₁ ≤ τ := by
    rw [h𝒰₁_card]
    exact (diagonalDegree_le_max_aleph0_topologicalWeight (G ⧸ N)).trans (max_le hτ_aleph0 hτ_Q)
  let π : G → G ⧸ N := QuotientGroup.mk
  let 𝒢₁ : Set (Set (G × G)) := (Set.preimage (Prod.map π π)) '' 𝒰₁
  have h𝒢₁_open : ∀ W ∈ 𝒢₁, IsOpen W := by
    rintro _ ⟨U, hU, rfl⟩
    exact (h𝒰₁_open U hU).preimage (QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk)
  have h𝒢₁_card : #𝒢₁ ≤ τ := mk_image_le.trans h𝒰₁_le
  obtain ⟨ℬ₀, hℬ₀_basis, hℬ₀_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight N
  let ℬN : Set (Set N) := {B : Set N | B ∈ ℬ₀ ∧ (1 : N) ∈ B}
  have hex_openG : ∀ B : ↥ℬN, ∃ V : Set G, IsOpen V ∧ (Subtype.val : N → G) ⁻¹' V = B.1 :=
    fun B ↦ isOpen_induced_iff.mp (hℬ₀_basis.isOpen B.2.1)
  choose VG hVG_open hVG_pre using hex_openG
  let OB : ↥ℬN → Set (G × G) := fun B ↦ (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' VG B
  let 𝒢₂ : Set (Set (G × G)) := Set.range OB
  have h𝒢₂_open : ∀ W ∈ 𝒢₂, IsOpen W := by
    rintro _ ⟨B, rfl⟩
    exact (hVG_open B).preimage (continuous_fst.inv.mul continuous_snd)
  have h𝒢₂_card : #𝒢₂ ≤ τ := by
    calc
      #𝒢₂ ≤ #↥ℬN := mk_range_le
      _ ≤ #↥ℬ₀ := Cardinal.mk_le_mk_of_subset fun _ hB ↦ hB.1
      _ = topologicalWeight N := hℬ₀_card
      _ ≤ τ := hτ_N
  let 𝒢 : Set (Set (G × G)) := 𝒢₁ ∪ 𝒢₂
  have h𝒢_open : ∀ W ∈ 𝒢, IsOpen W := by
    rintro W (hW | hW)
    · exact h𝒢₁_open W hW
    · exact h𝒢₂_open W hW
  have h𝒢_inter : ⋂₀ 𝒢 = Set.diagonal G := by
    refine Subset.antisymm (fun ⟨x, y⟩ hxy ↦ ?_) (subset_sInter ?_)
    · have hπeq : π x = π y := by
        have hmem𝒰 : (π x, π y) ∈ ⋂₀ 𝒰₁ := by
          refine mem_sInter.mpr fun U hU ↦ ?_
          exact mem_sInter.mp hxy (Prod.map π π ⁻¹' U) (Or.inl (mem_image_of_mem _ hU))
        rwa [h𝒰₁_inter, mem_diagonal_iff] at hmem𝒰
      have hmemN : x⁻¹ * y ∈ N := QuotientGroup.eq.mp hπeq
      let n : N := ⟨x⁻¹ * y, hmemN⟩
      have hn1 : n = 1 := by
        by_contra hne
        have hopen_compl : IsOpen ({n}ᶜ : Set N) := isClosed_singleton.isOpen_compl
        have h1_compl : (1 : N) ∈ ({n}ᶜ : Set N) := Ne.symm hne
        obtain ⟨B, hB₀, h1B, hBsub⟩ := hℬ₀_basis.exists_subset_of_mem_open h1_compl hopen_compl
        let b : ↥ℬN := ⟨B, hB₀, h1B⟩
        have hxyOB : (x, y) ∈ OB b := mem_sInter.mp hxy (OB b) (Or.inr (mem_range_self b))
        have hnB : n ∈ B := by change n ∈ b.1; rw [← hVG_pre b]; exact hxyOB
        exact hBsub hnB rfl
      exact inv_mul_eq_one.mp (congrArg Subtype.val hn1)
    · rintro W (⟨U, hU, rfl⟩ | ⟨B, rfl⟩) ⟨x, y⟩ (rfl : x = y)
      · exact mem_sInter.mp (h𝒰₁_inter.symm ▸ mem_diagonal (π x)) U hU
      · change x⁻¹ * x ∈ VG B
        rw [inv_mul_cancel]
        change ((1 : N) : G) ∈ VG B
        rw [← mem_preimage, hVG_pre B]
        exact B.2.2
  have h𝒢_card : #𝒢 ≤ τ :=
    (Cardinal.mk_union_le 𝒢₁ 𝒢₂).trans ((add_le_add h𝒢₁_card h𝒢₂_card).trans_eq
      (Cardinal.add_eq_self hτ_aleph0))
  have hdiag : diagonalDegree G ≤ τ :=
    (diagonalDegree_le_of_sInter_eq_diagonal h𝒢_open h𝒢_inter).trans h𝒢_card
  exact (topologicalWeight_le_max_aleph0_diagonalDegree G).trans (max_le hτ_aleph0 hdiag)

/-- **Additivity of topological weight in infinite compact group extensions**: for any infinite
compact Hausdorff topological group $G$ and any closed subgroup $N \le G$,
$w(G) = \max(w(N), w(G / N))$. -/
theorem topologicalWeight_eq_max_of_isClosed (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Infinite G] {N : Subgroup G}
    (hN : IsClosed (N : Set G)) :
    topologicalWeight G = max (topologicalWeight N) (topologicalWeight (G ⧸ N)) := by
  have hN_le : topologicalWeight N ≤ topologicalWeight G :=
    topologicalWeight_le_of_isEmbedding IsEmbedding.subtypeVal
  have hQ_le : topologicalWeight (G ⧸ N) ≤ topologicalWeight G :=
    topologicalWeight_quotient_le G N
  refine le_antisymm ?_ (max_le hN_le hQ_le)
  have haleph : ℵ₀ ≤ max (topologicalWeight N) (topologicalWeight (G ⧸ N)) := by
    by_contra! hlt
    have hN_lt : topologicalWeight N < ℵ₀ := (le_max_left _ _).trans_lt hlt
    have hQ_lt : topologicalWeight (G ⧸ N) < ℵ₀ := (le_max_right _ _).trans_lt hlt
    have : IsClosed (N : Set G) := hN
    have : T1Space (G ⧸ N) := inferInstance
    have hN_fin : Finite N := by
      by_contra hN_inf; have : Infinite N := not_finite_iff_infinite.mp hN_inf
      exact not_le_of_gt hN_lt (aleph0_le_piWeight.trans (piWeight_le_topologicalWeight N))
    have hQ_fin : Finite (G ⧸ N) := by
      by_contra hQ_inf; have : Infinite (G ⧸ N) := not_finite_iff_infinite.mp hQ_inf
      exact not_le_of_gt hQ_lt (aleph0_le_piWeight.trans (piWeight_le_topologicalWeight (G ⧸ N)))
    have : Finite G := Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm
    exact not_finite G
  exact (topologicalWeight_le_max_of_isClosed G hN).trans_eq (max_eq_right haleph)

end WeightExtension

/-! ### 5. Ivanovskii–Kuz'minov Product Homeomorphism and Density Bound for Profinite Groups -/

section IvanovskiiProfinite

open TopologicalSpace

universe u

/-- **Ivanovskii–Kuz'minov finite-product homeomorphism for profinite groups** (Ivanovskii 1958;
Kuz'minov 1959): every profinite group $G$ (a compact Hausdorff totally disconnected topological
group) is homeomorphic as a topological space to a Cartesian product $\prod_{i \in I} K_i$ of
nonempty finite discrete spaces over an index type $I$ satisfying $\#I \le w(G)$. -/
theorem exists_homeomorph_pi_finite_of_profinite (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, TopologicalSpace (K i))
      (_ : ∀ i, DiscreteTopology (K i)) (_ : ∀ i, Finite (K i)) (_ : ∀ i, Nonempty (K i)),
      #I ≤ topologicalWeight G ∧ Nonempty (G ≃ₜ ∀ i, K i) := by
  classical
  obtain ⟨ℬ, hℬ_basis, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight G
  let ℬ' : Set (Set G) :=
    {B : Set G | B ∈ ℬ ∧ (1 : G) ∈ B ∧ ∃ U : OpenNormalSubgroup G, (U : Set G) ⊆ B}
  choose pickU hpickU using fun B : ↥ℬ' ↦ B.2.2.2
  let I₀ : Type u := ↥(Set.range pickU)
  let I : Type u := (#I₀).out
  let eI : I ≃ I₀ := Cardinal.outMkEquiv
  let uOf : I → OpenNormalSubgroup G := fun i ↦ (eI i).1
  have hI_card : #I ≤ topologicalWeight G := by
    calc
      #I = #I₀ := Cardinal.mk_out #I₀
      _ ≤ #↥ℬ' := mk_range_le
      _ ≤ #↥ℬ := Cardinal.mk_le_mk_of_subset fun _ hB ↦ hB.1
      _ = topologicalWeight G := hℬ_card
  have hiInf_bot : (⨅ i : I, (uOf i).toSubgroup) = ⊥ := by
    refine eq_bot_iff.mpr fun g hg ↦ ?_
    by_contra hne
    have hopen : IsOpen ({g}ᶜ : Set G) := isClosed_singleton.isOpen_compl
    have h1 : (1 : G) ∈ ({g}ᶜ : Set G) := Ne.symm hne
    obtain ⟨B, hBℬ, h1B, hBsub⟩ := hℬ_basis.exists_subset_of_mem_open h1 hopen
    obtain ⟨U₀, hU₀⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hℬ_basis.isOpen hBℬ) h1B
    let b : ↥ℬ' := ⟨B, hBℬ, h1B, U₀, hU₀⟩
    let i : I := eI.symm ⟨pickU b, mem_range_self b⟩
    have hgU : g ∈ (uOf i : Set G) := Subgroup.mem_iInf.mp hg i
    have huEq : uOf i = pickU b := congrArg Subtype.val (eI.apply_symm_apply _)
    rw [huEq] at hgU
    exact hBsub (hpickU b hgU) rfl
  let rel : I → I → Prop := WellOrderingRel
  have hwf : WellFounded rel := WellOrderingRel.isWellOrder.wf
  let M : I → Subgroup G := fun i ↦ ⨅ (j : I) (_ : rel j i), (uOf j).toSubgroup
  have hM_closed : ∀ i : I, IsClosed (M i : Set G) := fun i ↦ by
    have heq : (M i : Set G) = ⋂ (j : I) (_ : rel j i), ((uOf j).toSubgroup : Set G) := by
      simp [M, Subgroup.coe_iInf]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ (uOf j).toOpenSubgroup.isClosed
  choose t ht_cont ht_sec _ using fun i : I ↦ TauCeti.exists_continuous_section (M i) (hM_closed i)
  have hNorm : ∀ i : I, (uOf i).toSubgroup.Normal := fun i ↦ (uOf i).isNormal'
  have hDiscQ : ∀ i : I, DiscreteTopology (G ⧸ (uOf i).toSubgroup) := fun i ↦
    QuotientGroup.discreteTopology (uOf i).isOpen'
  have hFinQ : ∀ i : I, Finite (G ⧸ (uOf i).toSubgroup) := fun i ↦
    @finite_of_compact_of_discrete _ _ inferInstance (hDiscQ i)
  let πQ : ∀ i : I, G →* G ⧸ (uOf i).toSubgroup := fun i ↦
    @QuotientGroup.mk' G _ (uOf i).toSubgroup (hNorm i)
  let K : I → Type u := fun i ↦ ↥((M i).map (πQ i))
  have hDiscK : ∀ i : I, DiscreteTopology (K i) := fun i ↦
    @instDiscreteTopologySubtype _ _ _ (hDiscQ i)
  have hK_fin : ∀ i : I, Finite (K i) := fun i ↦ @Subtype.finite _ (hFinQ i) _
  have hK_ne : ∀ i : I, Nonempty (K i) := fun i ↦ ⟨⟨1, ((M i).map (πQ i)).one_mem⟩⟩
  have hm_mem : ∀ (i : I) (g : G), (t i (QuotientGroup.mk g : G ⧸ M i))⁻¹ * g ∈ M i := fun i g ↦
    QuotientGroup.eq.mp (ht_sec i (QuotientGroup.mk g))
  let Φ : G → ∀ i : I, K i := fun g i ↦
    ⟨πQ i ((t i (QuotientGroup.mk g : G ⧸ M i))⁻¹ * g),
      Subgroup.mem_map_of_mem (πQ i) (hm_mem i g)⟩
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    exact QuotientGroup.continuous_mk.comp
      (((ht_cont i).comp QuotientGroup.continuous_mk).inv.mul continuous_id)
  have hΦ_eq_of_mem_M : ∀ {g₁ g₂ : G} {i₀ : I}, g₁⁻¹ * g₂ ∈ M i₀ →
      ∀ j : I, rel j i₀ → Φ g₁ j = Φ g₂ j := by
    intro g₁ g₂ i₀ hmem j hj
    have hmem_j : g₁⁻¹ * g₂ ∈ M j := by
      refine Subgroup.mem_iInf.mpr fun k ↦ Subgroup.mem_iInf.mpr fun hkj ↦ ?_
      exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hmem k) (_root_.trans hkj hj)
    have hmk_eq : (QuotientGroup.mk g₁ : G ⧸ M j) = QuotientGroup.mk g₂ :=
      QuotientGroup.eq.mpr hmem_j
    have hmem_k : g₁⁻¹ * g₂ ∈ (uOf j).toSubgroup :=
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hmem j) hj
    apply Subtype.ext
    dsimp only [Φ, πQ]
    rw [hmk_eq]
    set r : G := t j (QuotientGroup.mk g₂ : G ⧸ M j)
    refine QuotientGroup.eq.mpr ?_
    have hgrp : (r⁻¹ * g₁)⁻¹ * (r⁻¹ * g₂) = g₁⁻¹ * g₂ := by group
    rwa [hgrp]
  have hΦ_inj : Function.Injective Φ := by
    intro g₁ g₂ hΦeq
    by_contra hne
    have hnot_bot : g₁⁻¹ * g₂ ∉ (⊥ : Subgroup G) := by
      rw [Subgroup.mem_bot]
      exact fun h1 ↦ hne (inv_mul_eq_one.mp h1)
    rw [← hiInf_bot] at hnot_bot
    let Sbad : Set I := {i : I | g₁⁻¹ * g₂ ∉ (uOf i).toSubgroup}
    have hSbad_ne : Sbad.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      refine hnot_bot (Subgroup.mem_iInf.mpr fun i ↦ ?_)
      by_contra hi
      exact absurd (show i ∈ Sbad from hi) (hempty ▸ notMem_empty i)
    let i₀ : I := hwf.min Sbad hSbad_ne
    have hi₀_bad : g₁⁻¹ * g₂ ∉ (uOf i₀).toSubgroup := hwf.min_mem Sbad hSbad_ne
    have hmem_Mi₀ : g₁⁻¹ * g₂ ∈ M i₀ := by
      refine Subgroup.mem_iInf.mpr fun j ↦ Subgroup.mem_iInf.mpr fun hji₀ ↦ ?_
      by_contra hj_not
      exact hwf.not_lt_min Sbad hj_not hji₀
    have hmk_eq : (QuotientGroup.mk g₁ : G ⧸ M i₀) = QuotientGroup.mk g₂ :=
      QuotientGroup.eq.mpr hmem_Mi₀
    have hcoord : (Φ g₁ i₀).1 = (Φ g₂ i₀).1 := congrArg Subtype.val (congrFun hΦeq i₀)
    dsimp only [Φ, πQ] at hcoord
    rw [hmk_eq] at hcoord
    set r : G := t i₀ (QuotientGroup.mk g₂ : G ⧸ M i₀)
    have hmem_i₀ : (r⁻¹ * g₁)⁻¹ * (r⁻¹ * g₂) ∈ (uOf i₀).toSubgroup := QuotientGroup.eq.mp hcoord
    have hgrp : (r⁻¹ * g₁)⁻¹ * (r⁻¹ * g₂) = g₁⁻¹ * g₂ := by group
    exact hi₀_bad (hgrp ▸ hmem_i₀)
  have hT1K : ∀ i : I, T1Space (K i) := fun i ↦
    (@DiscreteTopology.toT2Space (K i) _ (hDiscK i)).t1Space
  have hT2Pi : T2Space (∀ i : I, K i) :=
    @Pi.t2Space I K _ fun i ↦ @DiscreteTopology.toT2Space (K i) _ (hDiscK i)
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    let C : Set I → Set G := fun J ↦ {g : G | ∀ j ∈ J, Φ g j = y j}
    have hC_closed : ∀ J : Set I, IsClosed (C J) := fun J ↦ by
      have heq : C J = ⋂ (j : I) (_ : j ∈ J), (fun g : G ↦ Φ g j) ⁻¹' {y j} := by
        ext g
        simp [C]
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        (@isClosed_singleton (K j) _ (hT1K j) (y j)).preimage ((continuous_apply j).comp hΦ_cont)
    let IsLow : Set I → Prop := fun J ↦ ∀ ⦃j k : I⦄, rel k j → j ∈ J → k ∈ J
    let Pset : Set (Set I) := {J : Set I | IsLow J ∧ (C J).Nonempty}
    have hchain_ub : ∀ c ⊆ Pset, IsChain (· ⊆ ·) c → ∃ ub ∈ Pset, ∀ J ∈ c, J ⊆ ub := by
      intro c hcs hc
      rcases c.eq_empty_or_nonempty with rfl | hne
      · exact ⟨∅, ⟨fun _ _ _ h ↦ h, ⟨1, by simp [C]⟩⟩, by simp⟩
      · refine ⟨⋃₀ c, ⟨fun j k hkj ⟨J, hJc, hjJ⟩ ↦ ⟨J, hJc, (hcs hJc).1 hkj hjJ⟩, ?_⟩,
          fun J hJ ↦ subset_sUnion_of_mem hJ⟩
        have hF_closed : ∀ t ∈ C '' c, IsClosed t := by
          rintro _ ⟨J, -, rfl⟩
          exact hC_closed J
        have : Nonempty ↥(C '' c) := (hne.image C).to_subtype
        have hdir : DirectedOn (· ⊇ ·) (C '' c) := by
          rintro _ ⟨J₁, hJ₁, rfl⟩ _ ⟨J₂, hJ₂, rfl⟩
          rcases hc.total hJ₁ hJ₂ with h12 | h21
          · exact ⟨C J₂, mem_image_of_mem C hJ₂, fun _ hg j hj ↦ hg j (h12 hj), Subset.rfl⟩
          · exact ⟨C J₁, mem_image_of_mem C hJ₁, Subset.rfl, fun _ hg j hj ↦ hg j (h21 hj)⟩
        have hF_ne : ∀ t ∈ C '' c, t.Nonempty := by
          rintro _ ⟨J, hJ, rfl⟩
          exact (hcs hJ).2
        obtain ⟨g, hg⟩ := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
          hdir hF_ne (fun t ht ↦ (hF_closed t ht).isCompact) hF_closed
        refine ⟨g, fun j hj ↦ ?_⟩
        obtain ⟨J, hJc, hjJ⟩ := mem_sUnion.mp hj
        exact hg (C J) (mem_image_of_mem C hJc) j hjJ
    obtain ⟨J₀, hJ₀_mem, hJ₀_max⟩ := zorn_subset Pset hchain_ub
    rcases hJ₀_mem with ⟨hJ₀_low, ⟨g₀, hg₀⟩⟩
    have hJ₀_univ : J₀ = Set.univ := by
      by_contra hne_univ
      have hcompl_ne : (J₀ᶜ : Set I).Nonempty := nonempty_compl.mpr hne_univ
      let i₀ : I := hwf.min J₀ᶜ hcompl_ne
      have hi₀_not : i₀ ∉ J₀ := hwf.min_mem J₀ᶜ hcompl_ne
      have hlt_imp_mem : ∀ j : I, rel j i₀ → j ∈ J₀ := fun j hj ↦ by
        by_contra hj_not
        exact hwf.not_lt_min J₀ᶜ hj_not hj
      have hmem_imp_lt : ∀ j ∈ J₀, rel j i₀ := fun j hj ↦ by
        rcases trichotomous_of rel j i₀ with hji | rfl | hij
        · exact hji
        · exact (hi₀_not hj).elim
        · exact (hi₀_not (hJ₀_low hij hj)).elim
      let J' : Set I := insert i₀ J₀
      have hJ'_low : IsLow J' := by
        rintro j k hkj (rfl | hj)
        · exact Or.inr (hlt_imp_mem k hkj)
        · exact Or.inr (hJ₀_low hkj hj)
      let r : G := t i₀ (QuotientGroup.mk g₀ : G ⧸ M i₀)
      have hg₀_r : g₀⁻¹ * r ∈ M i₀ := by
        have hr_g₀ : r⁻¹ * g₀ ∈ M i₀ := hm_mem i₀ g₀
        simpa using (M i₀).inv_mem hr_g₀
      obtain ⟨m, hmM, hmπ⟩ := Subgroup.mem_map.mp (y i₀).2
      let g₁ : G := r * m
      have hg₀_g₁ : g₀⁻¹ * g₁ ∈ M i₀ := by
        have hgrp : g₀⁻¹ * g₁ = (g₀⁻¹ * r) * m := by simp [g₁, mul_assoc]
        rw [hgrp]
        exact (M i₀).mul_mem hg₀_r hmM
      have hmk_g₁ : (QuotientGroup.mk g₁ : G ⧸ M i₀) = QuotientGroup.mk g₀ :=
        (QuotientGroup.eq.mpr hg₀_g₁).symm
      have hg₁_mem : g₁ ∈ C J' := by
        rintro j (rfl | hj)
        · apply Subtype.ext
          dsimp only [Φ]
          rw [hmk_g₁]
          have hgrp : r⁻¹ * g₁ = m := by simp [g₁]
          rw [hgrp, hmπ]
        · rw [← hΦ_eq_of_mem_M hg₀_g₁ j (hmem_imp_lt j hj)]
          exact hg₀ j hj
      have hsub : J' ⊆ J₀ := hJ₀_max ⟨hJ'_low, ⟨g₁, hg₁_mem⟩⟩ (subset_insert i₀ J₀)
      exact hi₀_not (hsub (mem_insert i₀ J₀))
    rw [hJ₀_univ] at hg₀
    exact ⟨g₀, funext fun i ↦ hg₀ i (mem_univ i)⟩
  refine ⟨I, K, inferInstance, hDiscK, hK_fin, hK_ne, hI_card,
    ⟨@Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ hT2Pi
      (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩) hΦ_cont⟩⟩

/-- **Topological density bound for profinite groups**: for every profinite group $G$ and every
infinite cardinal $\kappa \ge \aleph_0$ satisfying $w(G) \le 2^\kappa$, one has $d(G) \le \kappa$.
-/
theorem topologicalDensity_le_of_profinite {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hw : topologicalWeight G ≤ 2 ^ κ) :
    topologicalDensity G ≤ κ := by
  obtain ⟨I, K, _, _, hK_fin, _, hI_le, ⟨e⟩⟩ := exists_homeomorph_pi_finite_of_profinite G
  rw [e.topologicalDensity_eq]
  refine topologicalDensity_pi_le_of_card_le_two_pow hκ (hI_le.trans hw) fun i ↦ ?_
  exact (topologicalDensity_le_mk (K i)).trans ((Cardinal.lt_aleph0_of_finite (K i)).le.trans hκ)

end IvanovskiiProfinite

end TopologicalGroup

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open TopologicalSpace

/-- Exact topological weight witness on the circle group $\mathbb{T}$:
$w(\mathrm{Circle}) = \aleph_0$. -/
theorem PontryaginDual.topologicalWeight_circle :
    topologicalWeight Circle = ℵ₀ := by
  rw [PontryaginDual.topologicalWeight_eq_mk_pontryaginDual Circle,
    ← Cardinal.mk_congr PontryaginDual.zpowEquiv.toEquiv,
    Cardinal.mk_congr Multiplicative.toAdd, Cardinal.mk_int]

/-- Positive witness for the generalized Hewitt–Marczewski–Pondiczery theorem: the uncountable
product space $\mathbb{R} \to \mathrm{Bool}$ has topological density $\aleph_0$. -/
theorem TopologicalSpace.topologicalDensity_real_fun_bool :
    topologicalDensity (ℝ → Bool) = ℵ₀ := by
  refine le_antisymm ?_ aleph0_le_topologicalDensity
  refine topologicalDensity_pi_le_of_lift_card_le_two_pow le_rfl ?_ fun _ ↦ ?_
  · simp [Cardinal.mk_real, Cardinal.two_power_aleph0]
  · simpa using (topologicalDensity_le_mk Bool).trans (by simp)

/-- Sharpness witness for the $2^\kappa$ threshold in
`TopologicalSpace.topologicalDensity_pi_le_of_card_le_two_pow`: on $\mathcal{P}(\mathbb{R}) \to
\mathrm{Bool}$, one has $\aleph_0 < d(\mathcal{P}(\mathbb{R}) \to \mathrm{Bool})$. -/
theorem TopologicalSpace.aleph0_lt_topologicalDensity_set_real_fun_bool :
    ℵ₀ < topologicalDensity (Set ℝ → Bool) := by
  by_contra! hle
  obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity (Set ℝ → Bool)
  have hD_cnt : D.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hD_card.trans_le hle)
  exact not_separableSpace_set_real_fun_bool ⟨⟨D, hD_cnt, hD_dense⟩⟩

end Witnesses
