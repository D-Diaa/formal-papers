module

public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import PaperLib.Topology.Compactness.CountableNetwork

import PaperLib.Topology.Algebra.Group.OmegaBounded

/-!
# Arhangel'skiĭ's Condensation Theorem and Graev's Continuous Group Norms

A topological space `(X, τ)` *condenses* onto `(X, τ')` when `τ` is finer than `τ'` (`τ ≤ τ'` in
Mathlib's lattice order on `TopologicalSpace X`, meaning every `τ'`-open set is `τ`-open). By a
foundational theorem of A. V. Arhangel'skiĭ (1979), every `T0Space` (equivalently Hausdorff)
topological group `(G, τ)` of countable network weight `nw(G) ≤ ℵ₀`—and in particular every
countable `T0Space` topological group—admits a coarser Hausdorff group topology `τ'` that is
second-countable and metrizable. Combined with M. I. Graev's 1950 norm metrization theorem for
first-countable Hausdorff topological groups, `(G, τ)` admits a `τ`-continuous `GroupNorm` whose
associated left-invariant metric induces a coarser second-countable Hausdorff group topology.

## Main declarations

- `TopologicalSpace.networkWeight_le_aleph0_of_countable`,
  `TopologicalSpace.separableSpace_of_networkWeight_le_aleph0`,
  `TopologicalSpace.secondCountableTopology_of_pseudoMetrizableSpace_of_networkWeight_le_aleph0`,
  `TopologicalSpace.secondCountableTopology_of_metrizableSpace_of_networkWeight_le_aleph0`,
  `TopologicalSpace.card_le_continuum_of_t0Space_secondCountableTopology`: countable network weight
  of countable spaces, separability, metrizable second-countability, and the `2 ^ ℵ₀` cardinality
  bound for `T0Space` second-countable spaces.
- `TopologicalSpace.exists_seq_isOpen_iInter_eq_singleton_of_networkWeight_le_aleph0`,
  `TopologicalSpace.isGδ_singleton_of_networkWeight_le_aleph0`: countable open neighborhood
  intersections to `{x}` and `G_δ` singletons in Hausdorff spaces of countable network weight.
- `IsClosed.mono_topologicalSpace`, `IsDiscrete.mono_topologicalSpace`,
  `IsClosed.and_isDiscrete_mono_topologicalSpace`: finer-topology permanence of closed and discrete
  subsets under `τ₁ ≤ τ₂`.
- `GroupNorm.norm_toNormedGroup`, `GroupNorm.dist_toNormedGroup`,
  `GroupNorm.dist_toNormedGroup_mul_left`, `GroupNorm.isLeftInvariantDist_toNormedGroup`,
  `GroupNorm.dist_toNormedGroup_inv_one`, `GroupNorm.hasBasis_nhds_one_toNormedGroup`,
  `GroupNorm.dist_toNormedCommGroup_inv`, `GroupNorm.hasBasis_nhds_one_toNormedCommGroup`,
  `GroupNorm.ofLeftInvariantMetricSpace` (and additive `AddGroupNorm` counterparts): explicit
  norm, distance, translation-invariance, inversion-symmetry, and neighborhood-basis APIs for
  `GroupNorm.toNormedGroup` and `GroupNorm.toNormedCommGroup`.
- `TopologicalGroup.exists_groupNorm_eq_leftUniformSpace`,
  `TopologicalGroup.exists_groupNorm_eq_topologicalSpace`,
  `TopologicalGroup.exists_normedCommGroup_eq_topologicalSpace`,
  `TopologicalAddGroup.exists_normedAddCommGroup_eq_topologicalSpace`: Graev's group-norm
  metrization theorem for first-countable `T0Space` topological groups.
- `TopologicalGroup.exists_coarser_secondCountable_groupTopology_of_networkWeight_le_aleph0`,
  `TopologicalGroup.isSubmetrizableSpace_of_networkWeight_le_aleph0`,
  `TopologicalGroup.exists_coarser_secondCountable_groupTopology_of_countable`,
  `TopologicalGroup.exists_continuous_groupNorm_secondCountable`,
  `TopologicalGroup.exists_continuous_groupNorm_secondCountable_of_countable`,
  `TopologicalAddGroup.exists_coarser_normedAddCommGroup_of_countable` (and additive counterparts):
  Arhangel'skiĭ's condensation theorem and continuous coarser group norms.
- `TopologicalAddGroup.strict_coarser_secondCountable_rat`,
  `TopologicalAddGroup.exists_coarser_normedAddCommGroup_rat`,
  `TopologicalAddGroup.not_exists_coarser_t0Space_indiscrete_zmod_two`,
  `TopologicalAddGroup.not_exists_coarser_t0Space_secondCountable_set_real_zmod_two`: concrete
  positive witness on `ℚ` and hypothesis-sharpness counterexamples on indiscrete `ZMod 2` and
  discrete `Set ℝ → ZMod 2`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped Cardinal Pointwise Uniformity

universe u

/-! ### 1. Countable network weight, $G_\delta$ singletons, and metrizable second-countability -/

namespace TopologicalSpace

section CountableNetworkGeneral

/-- Every countable topological space `X` has network weight at most `ℵ₀`. -/
theorem networkWeight_le_aleph0_of_countable (X : Type u) [TopologicalSpace X] [Countable X] :
    networkWeight X ≤ Cardinal.aleph0 :=
  (networkWeight_le_mk X).trans Cardinal.mk_le_aleph0

/-- Every topological space `X` of countable network weight (`nw(X) ≤ ℵ₀`) is separable. -/
theorem separableSpace_of_networkWeight_le_aleph0 {X : Type u} [TopologicalSpace X]
    (hnw : networkWeight X ≤ Cardinal.aleph0) : SeparableSpace X := by
  obtain ⟨𝒩, h𝒩cnt, h𝒩⟩ := networkWeight_le_aleph0_iff.mp hnw
  let 𝒩' : Set (Set X) := {N ∈ 𝒩 | N.Nonempty}
  have _ : Countable 𝒩' := (h𝒩cnt.mono (sep_subset _ _)).to_subtype
  refine ⟨⟨range (fun N : 𝒩' ↦ N.2.2.some), countable_range _,
    dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_⟩⟩
  obtain ⟨N, hN, hxN, hNU⟩ := h𝒩.exists_mem_subset hUo hxU
  let N' : 𝒩' := ⟨N, hN, x, hxN⟩
  exact ⟨N'.2.2.some, hNU N'.2.2.some_mem, ⟨N', rfl⟩⟩

/-- Every pseudometrizable topological space `X` of countable network weight (`nw(X) ≤ ℵ₀`) is
second-countable. -/
theorem secondCountableTopology_of_pseudoMetrizableSpace_of_networkWeight_le_aleph0 {X : Type u}
    [TopologicalSpace X] [PseudoMetrizableSpace X] (hnw : networkWeight X ≤ Cardinal.aleph0) :
    SecondCountableTopology X := by
  have _ : SeparableSpace X := separableSpace_of_networkWeight_le_aleph0 hnw
  let _ : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have _ : (𝓤 X).IsCountablyGenerated := pseudoMetrizableSpaceUniformity_countably_generated X
  exact UniformSpace.secondCountable_of_separable X

/-- Every metrizable topological space `X` of countable network weight (`nw(X) ≤ ℵ₀`) is
second-countable. -/
theorem secondCountableTopology_of_metrizableSpace_of_networkWeight_le_aleph0 {X : Type u}
    [TopologicalSpace X] [MetrizableSpace X] (hnw : networkWeight X ≤ Cardinal.aleph0) :
    SecondCountableTopology X :=
  secondCountableTopology_of_pseudoMetrizableSpace_of_networkWeight_le_aleph0 hnw

/-- Every second-countable `T0Space` topological space `X` has cardinality at most `2 ^ ℵ₀`
(`Cardinal.continuum`). -/
theorem card_le_continuum_of_t0Space_secondCountableTopology (X : Type u) [TopologicalSpace X]
    [T0Space X] [SecondCountableTopology X] : #X ≤ Cardinal.continuum := by
  obtain ⟨ℬ, hℬcnt, -, hℬ⟩ := exists_countable_basis X
  let φ : X → Set ℬ := fun x ↦ {B : ℬ | x ∈ B.1}
  have hφ : Injective φ := fun x y hxy ↦ by
    have hinsep : Inseparable x y := by
      change 𝓝 x = 𝓝 y
      have hmem : ∀ s : Set X, s ∈ ℬ ∧ x ∈ s ↔ s ∈ ℬ ∧ y ∈ s := fun s ↦
        ⟨fun ⟨hs, hxs⟩ ↦ ⟨hs, by
            have h1 : (⟨s, hs⟩ : ℬ) ∈ φ x := hxs
            rwa [hxy] at h1⟩,
         fun ⟨hs, hys⟩ ↦ ⟨hs, by
            have h1 : (⟨s, hs⟩ : ℬ) ∈ φ y := hys
            rwa [← hxy] at h1⟩⟩
      exact (hℬ.nhds_hasBasis (a := x)).eq_of_same_basis
        (by simpa only [hmem] using hℬ.nhds_hasBasis (a := y))
    exact hinsep.eq
  calc
    #X ≤ #(Set ℬ) := Cardinal.mk_le_of_injective hφ
    _ = 2 ^ #ℬ := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0 :=
      Cardinal.power_le_power_left two_ne_zero (Cardinal.mk_le_aleph0_iff.mpr hℬcnt)
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

/-- In a Hausdorff (`T2Space`) topological space `X` of countable network weight (`nw(X) ≤ ℵ₀`),
every point `x : X` is the intersection `⋂ n, U n = {x}` of a sequence `U : ℕ → Set X` of open
neighborhoods of `x`. -/
theorem exists_seq_isOpen_iInter_eq_singleton_of_networkWeight_le_aleph0 {X : Type u}
    [TopologicalSpace X] [T2Space X] (hnw : networkWeight X ≤ Cardinal.aleph0) (x : X) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ x ∈ U n) ∧ (⋂ n, U n) = {x} := by
  obtain ⟨𝒩, h𝒩cnt, h𝒩⟩ := networkWeight_le_aleph0_iff.mp hnw
  let ℱ : Set (Set X) := (fun N : Set X ↦ (closure N)ᶜ) '' {N ∈ 𝒩 | x ∉ closure N}
  let 𝒢 : Set (Set X) := insert univ ℱ
  have h𝒢cnt : 𝒢.Countable := ((h𝒩cnt.mono (sep_subset _ _)).image _).insert univ
  have h𝒢open : ∀ W ∈ 𝒢, IsOpen W ∧ x ∈ W := by
    rintro W (rfl | ⟨N, ⟨-, hxN⟩, rfl⟩)
    · exact ⟨isOpen_univ, mem_univ x⟩
    · exact ⟨isClosed_closure.isOpen_compl, hxN⟩
  obtain ⟨U, hU_eq⟩ := h𝒢cnt.exists_eq_range ⟨univ, mem_insert univ ℱ⟩
  refine ⟨U, fun n ↦ h𝒢open (U n) (hU_eq ▸ mem_range_self n),
    Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr <| mem_iInter.mpr fun n ↦
      (h𝒢open (U n) (hU_eq ▸ mem_range_self n)).2)⟩
  by_contra hyx
  have hne : y ≠ x := hyx
  obtain ⟨Vy, Vx, hVyo, hVxo, hyVy, hxVx, hdisj⟩ := t2_separation hne
  obtain ⟨N, hN, hyN, hNVy⟩ := h𝒩.exists_mem_subset hVyo hyVy
  have hcl_sub : closure N ⊆ Vxᶜ :=
    (hVxo.isClosed_compl.closure_subset_iff).mpr (hNVy.trans hdisj.subset_compl_right)
  have hx_not_cl : x ∉ closure N := fun hxcl ↦ hcl_sub hxcl hxVx
  have hmem𝒢 : (closure N)ᶜ ∈ range U :=
    hU_eq ▸ mem_insert_of_mem univ ⟨N, ⟨hN, hx_not_cl⟩, rfl⟩
  rcases hmem𝒢 with ⟨n₀, hn₀⟩
  exact (hn₀ ▸ mem_iInter.mp hy n₀) (subset_closure hyN)

/-- Every singleton `{x}` in a Hausdorff (`T2Space`) topological space of countable network weight
(`nw(X) ≤ ℵ₀`) is a `G_δ` set (`IsGδ {x}`). -/
theorem isGδ_singleton_of_networkWeight_le_aleph0 {X : Type u} [TopologicalSpace X] [T2Space X]
    (hnw : networkWeight X ≤ Cardinal.aleph0) (x : X) : IsGδ ({x} : Set X) := by
  obtain ⟨U, hU, hInter⟩ := exists_seq_isOpen_iInter_eq_singleton_of_networkWeight_le_aleph0 hnw x
  exact hInter ▸ IsGδ.iInter_of_isOpen fun n ↦ (hU n).1

end CountableNetworkGeneral

end TopologicalSpace

/-! ### 2. Finer-topology permanence of closed and discrete subsets -/

section FinerTopologyPermanence

/-- If `τ₁ ≤ τ₂` on `X` (`τ₁` is finer than `τ₂`, so every `τ₂`-open set is `τ₁`-open), then every
`τ₂`-closed subset of `X` is `τ₁`-closed. -/
theorem IsClosed.mono_topologicalSpace {X : Type*} {τ₁ τ₂ : TopologicalSpace X} (hle : τ₁ ≤ τ₂)
    {s : Set X} (hs : @IsClosed X τ₂ s) : @IsClosed X τ₁ s :=
  hs.mono hle

/-- If `τ₁ ≤ τ₂` on `X` (`τ₁` is finer than `τ₂`, so every `τ₂`-open set is `τ₁`-open), then every
subset `s ⊆ X` discrete in `(X, τ₂)` remains discrete in `(X, τ₁)`. -/
theorem IsDiscrete.mono_topologicalSpace {X : Type*} {τ₁ τ₂ : TopologicalSpace X} (hle : τ₁ ≤ τ₂)
    {s : Set X} (hs : @IsDiscrete X τ₂ s) : @IsDiscrete X τ₁ s := by
  rw [@isDiscrete_iff_forall_mem_exists_isOpen X τ₁ s]
  intro y hys
  obtain ⟨u, huo, hus⟩ := (@isDiscrete_iff_forall_mem_exists_isOpen X τ₂ s).mp hs y hys
  exact ⟨u, huo.mono hle, hus⟩

/-- Closed discrete subsets are preserved under refining the ambient topology (`τ₁ ≤ τ₂`). -/
theorem IsClosed.and_isDiscrete_mono_topologicalSpace {X : Type*} {τ₁ τ₂ : TopologicalSpace X}
    (hle : τ₁ ≤ τ₂) {s : Set X} (hsc : @IsClosed X τ₂ s) (hsd : @IsDiscrete X τ₂ s) :
    @IsClosed X τ₁ s ∧ @IsDiscrete X τ₁ s :=
  ⟨hsc.mono_topologicalSpace hle, hsd.mono_topologicalSpace hle⟩

end FinerTopologyPermanence

/-! ### 3. Group norms (`GroupNorm` / `AddGroupNorm`) and Graev's norm metrization -/

section GroupNormAPI

section GeneralGroup

variable {G : Type*} [Group G] (p : GroupNorm G)

/-- Explicit norm evaluation on `GroupNorm.toNormedGroup`. -/
@[to_additive /-- Explicit norm evaluation on `AddGroupNorm.toNormedAddGroup`. -/]
theorem GroupNorm.norm_toNormedGroup (g : G) :
    @Norm.norm G p.toNormedGroup.toNorm g = p g := rfl

/-- Explicit distance evaluation `dist g h = p (g⁻¹ * h)` on `GroupNorm.toNormedGroup`. -/
@[to_additive
  /-- Explicit distance evaluation `dist g h = p (-g + h)` on `AddGroupNorm.toNormedAddGroup`. -/]
theorem GroupNorm.dist_toNormedGroup (g h : G) :
    @dist G p.toNormedGroup.toDist g h = p (g⁻¹ * h) := rfl

/-- Distance to `1` on the right in `GroupNorm.toNormedGroup`. -/
@[to_additive (attr := simp)]
theorem GroupNorm.dist_toNormedGroup_one_right (g : G) :
    @dist G p.toNormedGroup.toDist g 1 = p g := by
  let _ : NormedGroup G := p.toNormedGroup
  exact dist_one_right g

/-- Distance from `1` on the left in `GroupNorm.toNormedGroup`. -/
@[to_additive (attr := simp)]
theorem GroupNorm.dist_toNormedGroup_one_left (g : G) :
    @dist G p.toNormedGroup.toDist 1 g = p g := by
  let _ : NormedGroup G := p.toNormedGroup
  exact dist_one_left g

/-- Left-translation invariance `dist (x * g) (x * h) = dist g h` on `GroupNorm.toNormedGroup`. -/
@[to_additive
  /-- Left-translation invariance `dist (x + g) (x + h) = dist g h` on
  `AddGroupNorm.toNormedAddGroup`. -/]
theorem GroupNorm.dist_toNormedGroup_mul_left (x g h : G) :
    @dist G p.toNormedGroup.toDist (x * g) (x * h) = @dist G p.toNormedGroup.toDist g h := by
  change p ((x * g)⁻¹ * (x * h)) = p (g⁻¹ * h)
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The distance induced by `p : GroupNorm G` is left-invariant (`IsLeftInvariantDist`). -/
@[to_additive
  /-- The distance induced by `p : AddGroupNorm G` is left-invariant (`IsLeftInvariantDist`). -/]
theorem GroupNorm.isLeftInvariantDist_toNormedGroup :
    TopologicalGroup.IsLeftInvariantDist (@dist G p.toNormedGroup.toDist) :=
  fun g h x ↦ p.dist_toNormedGroup_mul_left x g h

/-- Inversion symmetry at the identity `dist g⁻¹ 1 = dist g 1` on `GroupNorm.toNormedGroup`. -/
@[to_additive
  /-- Negation symmetry at zero `dist (-g) 0 = dist g 0` on `AddGroupNorm.toNormedAddGroup`. -/]
theorem GroupNorm.dist_toNormedGroup_inv_one (g : G) :
    @dist G p.toNormedGroup.toDist g⁻¹ 1 = @dist G p.toNormedGroup.toDist g 1 := by
  rw [p.dist_toNormedGroup_one_right, p.dist_toNormedGroup_one_right, map_inv_eq_map]

/-- In the topology of `p.toNormedGroup`, the open `p`-balls `{x : G | p x < ε}` (`ε > 0`) form a
neighborhood basis at `1`. -/
@[to_additive
  /-- In the topology of `p.toNormedAddGroup`, the open `p`-balls `{x : G | p x < ε}` (`ε > 0`)
  form a neighborhood basis at `0`. -/]
theorem GroupNorm.hasBasis_nhds_one_toNormedGroup :
    (@nhds G p.toNormedGroup.toUniformSpace.toTopologicalSpace 1).HasBasis
      (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {x : G | p x < ε}) := by
  let _ : NormedGroup G := p.toNormedGroup
  exact NormedGroup.nhds_one_basis_norm_lt

end GeneralGroup

section CommGroup

variable {G : Type*} [CommGroup G] (p : GroupNorm G)

/-- Explicit norm evaluation on `GroupNorm.toNormedCommGroup`. -/
@[to_additive /-- Explicit norm evaluation on `AddGroupNorm.toNormedAddCommGroup`. -/]
theorem GroupNorm.norm_toNormedCommGroup (g : G) :
    @Norm.norm G p.toNormedCommGroup.toNorm g = p g := rfl

/-- Explicit distance evaluation `dist g h = p (g⁻¹ * h)` on `GroupNorm.toNormedCommGroup`. -/
@[to_additive /-- Explicit distance evaluation `dist g h = p (-g + h)` on
  `AddGroupNorm.toNormedAddCommGroup`. -/]
theorem GroupNorm.dist_toNormedCommGroup (g h : G) :
    @dist G p.toNormedCommGroup.toDist g h = p (g⁻¹ * h) := rfl

/-- Left-translation invariance `dist (x * g) (x * h) = dist g h` on
`GroupNorm.toNormedCommGroup`. -/
@[to_additive
  /-- Left-translation invariance `dist (x + g) (x + h) = dist g h` on
  `AddGroupNorm.toNormedAddCommGroup`. -/]
theorem GroupNorm.dist_toNormedCommGroup_mul_left (x g h : G) :
    @dist G p.toNormedCommGroup.toDist (x * g) (x * h) =
      @dist G p.toNormedCommGroup.toDist g h :=
  p.dist_toNormedGroup_mul_left x g h

/-- Right-translation invariance `dist (g * x) (h * x) = dist g h` on
`GroupNorm.toNormedCommGroup`. -/
@[to_additive
  /-- Right-translation invariance `dist (g + x) (h + x) = dist g h` on
  `AddGroupNorm.toNormedAddCommGroup`. -/]
theorem GroupNorm.dist_toNormedCommGroup_mul_right (g h x : G) :
    @dist G p.toNormedCommGroup.toDist (g * x) (h * x) =
      @dist G p.toNormedCommGroup.toDist g h := by
  rw [mul_comm g x, mul_comm h x]
  exact p.dist_toNormedCommGroup_mul_left x g h

/-- Full two-point inversion symmetry `dist g⁻¹ h⁻¹ = dist g h` on `GroupNorm.toNormedCommGroup`. -/
@[to_additive
  /-- Full two-point negation symmetry `dist (-g) (-h) = dist g h` on
  `AddGroupNorm.toNormedAddCommGroup`. -/]
theorem GroupNorm.dist_toNormedCommGroup_inv (g h : G) :
    @dist G p.toNormedCommGroup.toDist g⁻¹ h⁻¹ = @dist G p.toNormedCommGroup.toDist g h := by
  let _ : NormedCommGroup G := p.toNormedCommGroup
  exact dist_inv_inv g h

/-- In the topology of `p.toNormedCommGroup`, the open `p`-balls `{x : G | p x < ε}` (`ε > 0`) form
a neighborhood basis at `1`. -/
@[to_additive
  /-- In the topology of `p.toNormedAddCommGroup`, the open `p`-balls `{x : G | p x < ε}` (`ε > 0`)
  form a neighborhood basis at `0`. -/]
theorem GroupNorm.hasBasis_nhds_one_toNormedCommGroup :
    (@nhds G p.toNormedCommGroup.toUniformSpace.toTopologicalSpace 1).HasBasis
      (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {x : G | p x < ε}) :=
  p.hasBasis_nhds_one_toNormedGroup

end CommGroup

section GraevConstruction

/-- Construct a `GroupNorm G` from any left-invariant `MetricSpace G` via `g ↦ dist 1 g`. -/
@[to_additive
  /-- Construct an `AddGroupNorm G` from any left-invariant `MetricSpace G` via `g ↦ dist 0 g`. -/]
def GroupNorm.ofLeftInvariantMetricSpace {G : Type*} [Group G] (m : MetricSpace G)
    (hm : TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist)) : GroupNorm G where
  toFun g := @dist G m.toDist 1 g
  map_one' := @dist_self G m.toPseudoMetricSpace 1
  mul_le' x y := by
    let _ : MetricSpace G := m
    calc
      dist 1 (x * y) ≤ dist 1 x + dist x (x * y) := dist_triangle 1 x (x * y)
      _ = dist 1 x + dist 1 y := by rw [← hm 1 y x, mul_one]
  inv' x := by
    let _ : MetricSpace G := m
    calc
      dist 1 x⁻¹ = dist (x * 1) (x * x⁻¹) := (hm 1 x⁻¹ x).symm
      _ = dist x 1 := by rw [mul_one, mul_inv_cancel]
      _ = dist 1 x := dist_comm x 1
  eq_one_of_map_eq_zero' x hx := by
    let _ : MetricSpace G := m
    exact (dist_eq_zero.mp hx).symm

@[to_additive (attr := simp, grind =)]
theorem GroupNorm.ofLeftInvariantMetricSpace_apply {G : Type*} [Group G] (m : MetricSpace G)
    (hm : TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist)) (g : G) :
    GroupNorm.ofLeftInvariantMetricSpace m hm g = @dist G m.toDist 1 g := rfl

end GraevConstruction

end GroupNormAPI

namespace TopologicalGroup

section GraevTheorem

/-- For any left-invariant `MetricSpace` `m` on `G`, the `NormedGroup` induced by
`GroupNorm.ofLeftInvariantMetricSpace m hm` has the exact same `UniformSpace` as `m`. -/
@[to_additive TopologicalAddGroup.ofLeftInvariantMetricSpace_toUniformSpace_eq]
theorem ofLeftInvariantMetricSpace_toUniformSpace_eq {G : Type*} [Group G] (m : MetricSpace G)
    (hm : IsLeftInvariantDist (@dist G m.toDist)) :
    (GroupNorm.ofLeftInvariantMetricSpace m hm).toNormedGroup.toUniformSpace =
      m.toUniformSpace := by
  let p := GroupNorm.ofLeftInvariantMetricSpace m hm
  have hdist : ∀ q : G × G, @dist G p.toNormedGroup.toDist q.1 q.2 = @dist G m.toDist q.1 q.2 :=
    fun ⟨x, y⟩ ↦ by
      change @dist G m.toDist 1 (x⁻¹ * y) = @dist G m.toDist x y
      calc
        @dist G m.toDist 1 (x⁻¹ * y) = @dist G m.toDist (x * 1) (x * (x⁻¹ * y)) :=
          (hm 1 (x⁻¹ * y) x).symm
        _ = @dist G m.toDist x y := by rw [mul_one, mul_inv_cancel_left]
  apply UniformSpace.ext
  exact (@Metric.uniformity_basis_dist G p.toNormedGroup.toPseudoMetricSpace).eq_of_same_basis
    (by simpa only [← hdist] using @Metric.uniformity_basis_dist G m.toPseudoMetricSpace)

/-- **Graev's norm metrization theorem (uniform version, 1950)**: every first-countable `T0Space`
(equivalently Hausdorff) topological group `G` admits a `GroupNorm G` whose induced `NormedGroup`
uniformity equals `IsTopologicalGroup.leftUniformSpace G`. -/
@[to_additive TopologicalAddGroup.exists_addGroupNorm_eq_leftUniformSpace
  /-- **Graev's norm metrization theorem (additive uniform version, 1950)**: every first-countable
  `T0Space` topological additive group `G` admits an `AddGroupNorm G` whose induced
  `NormedAddGroup` uniformity equals `IsTopologicalAddGroup.leftUniformSpace G`. -/]
theorem exists_groupNorm_eq_leftUniformSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [FirstCountableTopology G] [T0Space G] :
    ∃ p : GroupNorm G,
      p.toNormedGroup.toUniformSpace = IsTopologicalGroup.leftUniformSpace G := by
  obtain ⟨m, hm_unif, hm_inv⟩ := exists_leftInvariant_metricSpace (G := G)
  exact ⟨GroupNorm.ofLeftInvariantMetricSpace m hm_inv,
    (ofLeftInvariantMetricSpace_toUniformSpace_eq m hm_inv).trans hm_unif⟩

/-- **Graev's norm metrization theorem (topological version, 1950)**: every first-countable
`T0Space` (equivalently Hausdorff) topological group `(G, τ)` admits a `GroupNorm G` whose induced
metric topology equals `τ`. -/
@[to_additive TopologicalAddGroup.exists_addGroupNorm_eq_topologicalSpace
  /-- **Graev's norm metrization theorem (additive topological version, 1950)**: every
  first-countable `T0Space` topological additive group `(G, τ)` admits an `AddGroupNorm G` whose
  induced metric topology equals `τ`. -/]
theorem exists_groupNorm_eq_topologicalSpace {G : Type*} [Group G] [τ : TopologicalSpace G]
    [IsTopologicalGroup G] [FirstCountableTopology G] [T0Space G] :
    ∃ p : GroupNorm G, p.toNormedGroup.toUniformSpace.toTopologicalSpace = τ := by
  obtain ⟨p, hp⟩ := exists_groupNorm_eq_leftUniformSpace (G := G)
  exact ⟨p, congrArg (@UniformSpace.toTopologicalSpace G) hp⟩

/-- Every first-countable `T0Space` commutative topological group `(G, τ)` admits a
`NormedCommGroup G` structure extending its `CommGroup G` structure whose induced topology equals
`τ`. -/
@[to_additive TopologicalAddGroup.exists_normedAddCommGroup_eq_topologicalSpace
  /-- Every first-countable `T0Space` commutative topological additive group `(G, τ)` admits a
  `NormedAddCommGroup G` structure extending its `AddCommGroup G` structure whose induced topology
  equals `τ`. -/]
theorem exists_normedCommGroup_eq_topologicalSpace {G : Type*} [inst : CommGroup G]
    [τ : TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G] [T0Space G] :
    ∃ nG : NormedCommGroup G,
      nG.toCommGroup = inst ∧ nG.toUniformSpace.toTopologicalSpace = τ := by
  obtain ⟨p, hp⟩ := exists_groupNorm_eq_topologicalSpace (G := G)
  exact ⟨p.toNormedCommGroup, rfl, hp⟩

end GraevTheorem

end TopologicalGroup

/-! ### 4. Arhangel'skiĭ's condensation theorem (1979) and continuous group norms -/

section ArhangelskiiCondensation

/-- **Arhangel'skiĭ's Condensation Theorem (1979)**: every `T0Space` (equivalently Hausdorff)
topological group `(G, τ)` of countable network weight (`nw(G) ≤ ℵ₀`) admits a coarser group
topology `τ'` (`τ ≤ τ'`, so every `τ'`-open set is `τ`-open) such that `(G, τ')` is a Hausdorff,
second-countable, metrizable topological group. -/
theorem TopologicalGroup.exists_coarser_secondCountable_groupTopology_of_networkWeight_le_aleph0
    {G : Type u} [Group G] [τ : TopologicalSpace G] [IsTopologicalGroup G] [T0Space G]
    (hnw : TopologicalSpace.networkWeight G ≤ Cardinal.aleph0) :
    ∃ τ' : TopologicalSpace G,
      τ ≤ τ' ∧ @IsTopologicalGroup G τ' _ ∧ @T2Space G τ' ∧
        @SecondCountableTopology G τ' ∧
        @TopologicalSpace.MetrizableSpace G τ' := by
  have _ : LindelofSpace G :=
    TopologicalSpace.lindelofSpace_iff_lindelofDegree_le_aleph0.mpr
      ((TopologicalSpace.lindelofDegree_le_networkWeight G).trans hnw)
  have hG_omega : TopologicalGroup.IsOmegaBounded G :=
    TopologicalGroup.IsOmegaBounded.of_lindelofSpace
  obtain ⟨U, hU, hU_inter⟩ :=
    TopologicalSpace.exists_seq_isOpen_iInter_eq_singleton_of_networkWeight_le_aleph0 hnw (1 : G)
  choose Q hGrpQ tQ hTopGrpQ hT2Q hMetrQ hSepQ q V hq_cont _ _ h1V hpre using fun n : ℕ ↦
    TopologicalGroup.exists_continuous_hom_metrizable_separable_of_isOmegaBounded
      hG_omega (hU n).1 (hU n).2
  let _ : ∀ n, Group (Q n) := hGrpQ
  let _ : ∀ n, TopologicalSpace (Q n) := tQ
  have _ : ∀ n, IsTopologicalGroup (Q n) := hTopGrpQ
  have _ : ∀ n, T2Space (Q n) := hT2Q
  have _ : ∀ n, TopologicalSpace.MetrizableSpace (Q n) := hMetrQ
  have _ : ∀ n, TopologicalSpace.SeparableSpace (Q n) := hSepQ
  have _ : ∀ n, SecondCountableTopology (Q n) := fun n ↦ by
    let _ : UniformSpace (Q n) := TopologicalSpace.pseudoMetrizableSpaceUniformity (Q n)
    have _ : (𝓤 (Q n)).IsCountablyGenerated :=
      TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (Q n)
    exact UniformSpace.secondCountable_of_separable (Q n)
  let Φ : G →* ∀ n : ℕ, Q n := MonoidHom.pi q
  have hΦ_cont : Continuous Φ := continuous_pi hq_cont
  have hΦ_inj : Injective Φ := fun x y hxy ↦ by
    have hmem : x⁻¹ * y ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ by
      have hqn_xy : q n x = q n y := congrFun hxy n
      have hqn : q n (x⁻¹ * y) = 1 := by
        rw [map_mul, map_inv, hqn_xy, inv_mul_cancel]
      exact hpre n (by simpa only [mem_preimage, hqn] using h1V n)
    rw [hU_inter, mem_singleton_iff] at hmem
    exact inv_mul_eq_one.mp hmem
  let τ' : TopologicalSpace G := TopologicalSpace.induced Φ Pi.topologicalSpace
  have hΦ_ind : @IsInducing G (∀ n : ℕ, Q n) τ' Pi.topologicalSpace Φ := ⟨rfl⟩
  have hΦ_emb : @IsEmbedding G (∀ n : ℕ, Q n) τ' Pi.topologicalSpace Φ := ⟨hΦ_ind, hΦ_inj⟩
  have hgrp' : @IsTopologicalGroup G τ' _ := by
    let _ : TopologicalSpace G := τ'
    exact isTopologicalGroup_induced Φ
  have ht2' : @T2Space G τ' := hΦ_emb.t2Space
  have hsc' : @SecondCountableTopology G τ' := hΦ_emb.secondCountableTopology
  have hmet' : @TopologicalSpace.MetrizableSpace G τ' := by
    let _ : TopologicalSpace G := τ'
    have _ : IsTopologicalGroup G := hgrp'
    have _ : T2Space G := ht2'
    have _ : SecondCountableTopology G := hsc'
    exact TopologicalGroup.metrizableSpace_of_firstCountableTopology
  exact ⟨τ', continuous_iff_le_induced.mp hΦ_cont, hgrp', ht2', hsc', hmet'⟩

namespace TopologicalAddGroup

/-- Additive **Arhangel'skiĭ Condensation Theorem (1979)**: every `T0Space` topological additive
group `(G, τ)` of countable network weight (`nw(G) ≤ ℵ₀`) admits a coarser additive group topology
`τ'` (`τ ≤ τ'`) such that `(G, τ')` is Hausdorff, second-countable, and metrizable. -/
theorem exists_coarser_secondCountable_addGroupTopology_of_networkWeight_le_aleph0
    {G : Type u} [AddGroup G] [τ : TopologicalSpace G] [IsTopologicalAddGroup G] [T0Space G]
    (hnw : TopologicalSpace.networkWeight G ≤ Cardinal.aleph0) :
    ∃ τ' : TopologicalSpace G,
      τ ≤ τ' ∧ @IsTopologicalAddGroup G τ' _ ∧ @T2Space G τ' ∧
        @SecondCountableTopology G τ' ∧
        @TopologicalSpace.MetrizableSpace G τ' := by
  have _ : T0Space (Multiplicative G) := ‹T0Space G›
  obtain ⟨τ', hle, hgrp, ht2, hsc, hmet⟩ :=
    TopologicalGroup.exists_coarser_secondCountable_groupTopology_of_networkWeight_le_aleph0
      (G := Multiplicative G) hnw
  have haddgrp : @IsTopologicalAddGroup G τ' _ :=
    @IsTopologicalAddGroup.mk G τ' _
      (@ContinuousAdd.mk G τ' _ hgrp.toContinuousMul.continuous_mul)
      (@ContinuousNeg.mk G τ' _ hgrp.toContinuousInv.continuous_inv)
  exact ⟨τ', hle, haddgrp, ht2, hsc, hmet⟩

end TopologicalAddGroup

attribute [to_additive existing
  TopologicalAddGroup.exists_coarser_secondCountable_addGroupTopology_of_networkWeight_le_aleph0]
  TopologicalGroup.exists_coarser_secondCountable_groupTopology_of_networkWeight_le_aleph0

namespace TopologicalGroup

/-- Every `T0Space` topological group of countable network weight (`nw(G) ≤ ℵ₀`) is
submetrizable (`TopologicalSpace.IsSubmetrizableSpace`). -/
@[to_additive TopologicalAddGroup.isSubmetrizableSpace_of_networkWeight_le_aleph0
  /-- Every `T0Space` topological additive group of countable network weight (`nw(G) ≤ ℵ₀`) is
  submetrizable (`TopologicalSpace.IsSubmetrizableSpace`). -/]
theorem isSubmetrizableSpace_of_networkWeight_le_aleph0 {G : Type u} [Group G]
    [τ : TopologicalSpace G] [IsTopologicalGroup G] [T0Space G]
    (hnw : TopologicalSpace.networkWeight G ≤ Cardinal.aleph0) :
    TopologicalSpace.IsSubmetrizableSpace G := by
  obtain ⟨τ', hle, -, -, -, hmet⟩ :=
    exists_coarser_secondCountable_groupTopology_of_networkWeight_le_aleph0 hnw
  exact (@TopologicalSpace.isSubmetrizableSpace_iff_exists_coarser_metrizable G τ).mpr
    ⟨τ', hle, hmet⟩

/-- Every countable `T0Space` topological group `(G, τ)` admits a coarser group topology `τ'`
(`τ ≤ τ'`) such that `(G, τ')` is Hausdorff, second-countable, and metrizable. -/
@[to_additive TopologicalAddGroup.exists_coarser_secondCountable_addGroupTopology_of_countable
  /-- Every countable `T0Space` topological additive group `(G, τ)` admits a coarser additive group
  topology `τ'` (`τ ≤ τ'`) such that `(G, τ')` is Hausdorff, second-countable, and metrizable. -/]
theorem exists_coarser_secondCountable_groupTopology_of_countable {G : Type u} [Group G]
    [τ : TopologicalSpace G] [IsTopologicalGroup G] [T0Space G] [Countable G] :
    ∃ τ' : TopologicalSpace G,
      τ ≤ τ' ∧ @IsTopologicalGroup G τ' _ ∧ @T2Space G τ' ∧
        @SecondCountableTopology G τ' ∧
        @TopologicalSpace.MetrizableSpace G τ' :=
  exists_coarser_secondCountable_groupTopology_of_networkWeight_le_aleph0
    (TopologicalSpace.networkWeight_le_aleph0_of_countable G)

/-- Combining Arhangel'skiĭ's condensation theorem with Graev's norm metrization: every `T0Space`
topological group `(G, τ)` of countable network weight (`nw(G) ≤ ℵ₀`) admits a `τ`-continuous
`GroupNorm G` whose induced metric topology is a coarser second-countable topology on `G`. -/
@[to_additive TopologicalAddGroup.exists_continuous_addGroupNorm_secondCountable
  /-- Combining Arhangel'skiĭ's condensation theorem with Graev's norm metrization: every `T0Space`
  topological additive group `(G, τ)` of countable network weight (`nw(G) ≤ ℵ₀`) admits a
  `τ`-continuous `AddGroupNorm G` whose induced metric topology is a coarser second-countable
  topology on `G`. -/]
theorem exists_continuous_groupNorm_secondCountable {G : Type u} [Group G]
    [τ : TopologicalSpace G] [IsTopologicalGroup G] [T0Space G]
    (hnw : TopologicalSpace.networkWeight G ≤ Cardinal.aleph0) :
    ∃ p : GroupNorm G,
      @Continuous G ℝ τ _ p ∧
        τ ≤ p.toNormedGroup.toUniformSpace.toTopologicalSpace ∧
        @SecondCountableTopology G p.toNormedGroup.toUniformSpace.toTopologicalSpace := by
  obtain ⟨τ', hle, hgrp, ht2, hsc, -⟩ :=
    exists_coarser_secondCountable_groupTopology_of_networkWeight_le_aleph0 hnw
  obtain ⟨p, hp_top⟩ :
      ∃ p : GroupNorm G, p.toNormedGroup.toUniformSpace.toTopologicalSpace = τ' := by
    let _ : TopologicalSpace G := τ'
    have _ : IsTopologicalGroup G := hgrp
    have _ : T2Space G := ht2
    have _ : SecondCountableTopology G := hsc
    exact exists_groupNorm_eq_topologicalSpace (G := G)
  have hcont_p : @Continuous G ℝ p.toNormedGroup.toUniformSpace.toTopologicalSpace _ p := by
    let _ : NormedGroup G := p.toNormedGroup
    exact uniformContinuous_norm'.continuous
  have hle_p : τ ≤ p.toNormedGroup.toUniformSpace.toTopologicalSpace := hp_top.symm ▸ hle
  have hcont_τ : @Continuous G ℝ τ _ p :=
    (@continuous_def G ℝ τ _ p).mpr fun U hUo ↦
      ((@continuous_def G ℝ _ _ p).mp hcont_p U hUo).mono hle_p
  refine ⟨p, hcont_τ, hle_p, ?_⟩
  rwa [hp_top]

/-- Every countable `T0Space` topological group `(G, τ)` admits a `τ`-continuous `GroupNorm G`
whose induced metric topology is a coarser second-countable topology on `G`. -/
@[to_additive TopologicalAddGroup.exists_continuous_addGroupNorm_secondCountable_of_countable
  /-- Every countable `T0Space` topological additive group `(G, τ)` admits a `τ`-continuous
  `AddGroupNorm G` whose induced metric topology is a coarser second-countable topology on `G`. -/]
theorem exists_continuous_groupNorm_secondCountable_of_countable {G : Type u} [Group G]
    [τ : TopologicalSpace G] [IsTopologicalGroup G] [T0Space G] [Countable G] :
    ∃ p : GroupNorm G,
      @Continuous G ℝ τ _ p ∧
        τ ≤ p.toNormedGroup.toUniformSpace.toTopologicalSpace ∧
        @SecondCountableTopology G p.toNormedGroup.toUniformSpace.toTopologicalSpace :=
  exists_continuous_groupNorm_secondCountable
    (TopologicalSpace.networkWeight_le_aleph0_of_countable G)

end TopologicalGroup

/-- Every countable `T0Space` commutative topological additive group `(G, τ)` admits a
`NormedAddCommGroup G` structure extending its given `AddCommGroup G` structure whose norm is
`τ`-continuous and whose induced topology is second-countable and coarser than `τ`. -/
theorem TopologicalAddGroup.exists_coarser_normedAddCommGroup_of_countable {G : Type u}
    [inst : AddCommGroup G] [τ : TopologicalSpace G] [IsTopologicalAddGroup G] [T0Space G]
    [Countable G] :
    ∃ nG : NormedAddCommGroup G,
      nG.toAddCommGroup = inst ∧
        τ ≤ nG.toUniformSpace.toTopologicalSpace ∧
        @Continuous G ℝ τ _ (@Norm.norm G nG.toNorm) ∧
        @SecondCountableTopology G nG.toUniformSpace.toTopologicalSpace := by
  obtain ⟨p, hcont, hle, hsc⟩ :=
    TopologicalAddGroup.exists_continuous_addGroupNorm_secondCountable_of_countable (G := G)
  exact ⟨p.toNormedAddCommGroup, rfl, hle, hcont, hsc⟩

end ArhangelskiiCondensation

/-! ### 5. Domain-authentic positive and sharpness witnesses -/

namespace TopologicalAddGroup

section Witnesses

private lemma isTopologicalAddGroup_bot (A : Type*) [AddGroup A] :
    @IsTopologicalAddGroup A ⊥ _ := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  exact { continuous_add := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology }

private lemma isTopologicalAddGroup_top (A : Type*) [AddGroup A] :
    @IsTopologicalAddGroup A ⊤ _ := by
  let _ : TopologicalSpace A := ⊤
  exact { continuous_add := continuous_top, continuous_neg := continuous_top }

private lemma t0Space_bot (X : Type*) : @T0Space X ⊥ := by
  let _ : TopologicalSpace X := ⊥
  have _ : DiscreteTopology X := ⟨rfl⟩
  exact inferInstance

/-- Positive strict-condensation witness on `ℚ`: the discrete topology `⊥` on `ℚ` strictly refines
the Euclidean order topology `τ_Euc` (`⊥ < τ_Euc`), which is a Hausdorff, second-countable,
metrizable additive group topology on the countable nontrivial group `ℚ`. -/
theorem strict_coarser_secondCountable_rat :
    Nontrivial ℚ ∧ Countable ℚ ∧
      ∃ τ' : TopologicalSpace ℚ,
        (⊥ : TopologicalSpace ℚ) < τ' ∧
        @IsTopologicalAddGroup ℚ τ' _ ∧
        @T2Space ℚ τ' ∧
        @SecondCountableTopology ℚ τ' ∧
        @TopologicalSpace.MetrizableSpace ℚ τ' := by
  refine ⟨inferInstance, inferInstance, inferInstance, lt_of_le_of_ne bot_le fun hbot ↦ ?_,
    inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hopen0 : @IsOpen ℚ ⊥ {0} := trivial
  rw [hbot] at hopen0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen0 0 rfl
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let q : ℚ := 1 / ((n : ℚ) + 1)
  have hq_ne : q ≠ 0 := one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  have hq_mem : q ∈ Metric.ball (0 : ℚ) ε := by
    simp only [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, q, Rat.cast_div,
      Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
    rwa [abs_of_pos (one_div_pos.mpr (by positivity))]
  exact hq_ne (mem_singleton_iff.mp (hball hq_mem))

/-- Positive witness for `TopologicalAddGroup.exists_coarser_normedAddCommGroup_of_countable` on
the nontrivial countable group `ℚ` equipped with the discrete topology `⊥`. -/
theorem exists_coarser_normedAddCommGroup_rat :
    Nontrivial ℚ ∧
      ∃ nG : NormedAddCommGroup ℚ,
        nG.toAddCommGroup = (inferInstance : AddCommGroup ℚ) ∧
          (⊥ : TopologicalSpace ℚ) ≤ nG.toUniformSpace.toTopologicalSpace ∧
          @Continuous ℚ ℝ ⊥ _ (@Norm.norm ℚ nG.toNorm) ∧
          @SecondCountableTopology ℚ nG.toUniformSpace.toTopologicalSpace :=
  ⟨inferInstance,
    @exists_coarser_normedAddCommGroup_of_countable ℚ _ ⊥
      (isTopologicalAddGroup_bot ℚ) (t0Space_bot ℚ) inferInstance⟩

/-- Sharpness of `[T0Space G]`: `ZMod 2` equipped with the indiscrete topology `⊤` is a nontrivial
countable topological additive group (`networkWeight ≤ ℵ₀`), yet admits no coarser `T0Space`
topology whatsoever. -/
theorem not_exists_coarser_t0Space_indiscrete_zmod_two :
    Nontrivial (ZMod 2) ∧ Countable (ZMod 2) ∧
      @IsTopologicalAddGroup (ZMod 2) ⊤ _ ∧
      @TopologicalSpace.networkWeight (ZMod 2) ⊤ ≤ Cardinal.aleph0 ∧
      ∀ τ' : TopologicalSpace (ZMod 2),
        (⊤ : TopologicalSpace (ZMod 2)) ≤ τ' → ¬ @T0Space (ZMod 2) τ' := by
  have hnw : @TopologicalSpace.networkWeight (ZMod 2) ⊤ ≤ Cardinal.aleph0 :=
    @TopologicalSpace.networkWeight_le_aleph0_of_countable (ZMod 2) ⊤ inferInstance
  refine ⟨inferInstance, inferInstance, isTopologicalAddGroup_top (ZMod 2), hnw,
    fun τ' hle ht0 ↦ ?_⟩
  obtain rfl : τ' = ⊤ := top_le_iff.mp hle
  have hinsep : @Inseparable (ZMod 2) ⊤ 0 1 := by
    change @nhds (ZMod 2) ⊤ 0 = @nhds (ZMod 2) ⊤ 1
    rw [@nhds_top (ZMod 2) 0, @nhds_top (ZMod 2) 1]
  exact zero_ne_one (@Inseparable.eq (ZMod 2) ⊤ ht0 0 1 hinsep)

/-- Sharpness of `networkWeight G ≤ ℵ₀`: the Boolean power group `Set ℝ → ZMod 2` equipped with the
discrete topology `⊥` is a nontrivial abelian `T0Space` topological group, yet admits no coarser
`T0Space` second-countable topology because `#ℝ < #(Set ℝ) ≤ #(Set ℝ → ZMod 2)`. -/
theorem not_exists_coarser_t0Space_secondCountable_set_real_zmod_two :
    Nontrivial (Set ℝ → ZMod 2) ∧
      @IsTopologicalAddGroup (Set ℝ → ZMod 2) ⊥ _ ∧
      @T0Space (Set ℝ → ZMod 2) ⊥ ∧
      ∀ τ' : TopologicalSpace (Set ℝ → ZMod 2),
        (⊥ : TopologicalSpace (Set ℝ → ZMod 2)) ≤ τ' →
          ¬ (@T0Space (Set ℝ → ZMod 2) τ' ∧
            @SecondCountableTopology (Set ℝ → ZMod 2) τ') := by
  refine ⟨inferInstance, isTopologicalAddGroup_bot (Set ℝ → ZMod 2),
    t0Space_bot (Set ℝ → ZMod 2), fun τ' _ ⟨ht0, hsc⟩ ↦ ?_⟩
  classical
  have hcard_le : #(Set ℝ → ZMod 2) ≤ #ℝ := by
    rw [Cardinal.mk_real]
    exact @TopologicalSpace.card_le_continuum_of_t0Space_secondCountableTopology
      (Set ℝ → ZMod 2) τ' ht0 hsc
  let ψ : Set ℝ → (Set ℝ → ZMod 2) := fun S T ↦ if T = S then 1 else 0
  have hψ_inj : Injective ψ := fun S₁ S₂ h ↦ by
    have hval := congrFun h S₁
    simp only [ψ, ↓reduceIte] at hval
    by_contra hne
    rw [ite_eq_right_iff.mpr fun hEq ↦ (hne hEq).elim] at hval
    exact one_ne_zero hval
  have hcantor : #ℝ < #(Set ℝ) := by
    rw [Cardinal.mk_set]
    exact Cardinal.cantor #ℝ
  exact not_lt_of_ge ((Cardinal.mk_le_of_injective hψ_inj).trans hcard_le) hcantor

end Witnesses

end TopologicalAddGroup
