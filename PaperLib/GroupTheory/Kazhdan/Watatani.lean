module

public import PaperLib.GroupTheory.BassSerre.Axis
public import PaperLib.GroupTheory.BassSerre.SegmentSplitting
public import TauCeti.GroupTheory.HaagerupProperty.Basic
public import TauCeti.GroupTheory.PropertyT.KazhdanPair

import TauCeti.GroupTheory.PropertyT.Int
import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite

/-!
# Kazhdan's Property `(T)` and Watatani's Fixed-Point Theorem on Trees

This module develops group-level Kazhdan's property `(T)` for discrete groups via TauCeti's
canonical `(⊤ : Subgroup G).RelativePropertyT`, GNS coercivity for normalized positive-definite
functions, the Akemann–Walter finiteness theorem for groups with both property `(T)` and the
Haagerup property, Schoenberg's positive-definite exponential-distance kernels on Serre trees via
rooted geodesic geometric-edge cocycles, Serre's bounded-orbit fixed-point criterion on trees,
Watatani's theorem that Kazhdan's property `(T)` implies Serre's tree fixed-point property `(FA)`,
and Bass–Serre splitting obstructions.

## Main declarations

* `PaperLib.Subgroup.relativePropertyT_top_iff_forall_isUnitary`,
  `PaperLib.Subgroup.relativePropertyT_top_iff_exists_isKazhdanPair`,
  `PaperLib.Subgroup.RelativePropertyT.top_of_surjective`,
  `PaperLib.MulEquiv.relativePropertyT_top_iff`: unitary-representation and same-universe
  Kazhdan-pair characterizations of `(⊤ : Subgroup G).RelativePropertyT`, plus quotient permanence
  and isomorphism invariance.
* `PaperLib.Subgroup.IsKazhdanPair.exists_finsupp_lt_sum_norm_mul_of_posSemidef`,
  `PaperLib.Subgroup.RelativePropertyT.finite_of_hasHaagerupProperty`,
  `PaperLib.Subgroup.RelativePropertyT.finite_of_hasHaagerupProperty_of_countable`,
  `PaperLib.Group.finite_iff_relativePropertyT_top_and_hasHaagerupProperty`: GNS uniform lower bound
  under a Kazhdan pair and the Akemann–Walter finiteness theorem.
* `PaperLib.SerreGraph.IsAcyclic.nodup_map_toGeomEdge_darts`,
  `PaperLib.SerreGraph.Path.geomEdges`, `PaperLib.SerreGraph.IsTree.geodesicGeomEdges`,
  `PaperLib.SerreGraph.IsTree.symmDiff_geodesicGeomEdges_src_tgt`,
  `PaperLib.SerreGraph.IsTree.symmDiff_geodesicGeomEdges_eq_geomEdges`,
  `PaperLib.SerreGraph.IsTree.card_symmDiff_geodesicGeomEdges`,
  `PaperLib.SerreGraph.IsTree.posSemidef_pow_dist`,
  `PaperLib.GTree.posSemidef_pow_dist_inv_mul_smul`: rooted geodesic geometric-edge cocycle,
  symmetric-difference distance identity, and Schoenberg positive-definite kernels on Serre trees.
* `PaperLib.SerreGraph.IsTree.exists_fixed_vertex_of_bdd_orbit`,
  `PaperLib.GTree.isEllipticSubgroup_top_of_bdd_orbit`,
  `PaperLib.GTree.isEllipticSubgroup_top_iff_bdd_orbit`: bounded-orbit fixed-point criterion on
  Serre trees.
* `PaperLib.Subgroup.RelativePropertyT.isEllipticSubgroup_top_gtree`,
  `PaperLib.Subgroup.RelativePropertyT.exists_fixed_vertex_gtree`,
  `PaperLib.Subgroup.RelativePropertyT.isEllipticSubgroup_top_gtree_of_countable`,
  `PaperLib.Subgroup.RelativePropertyT.exists_fixed_vertex_gtree_of_countable`: Watatani's
  fixed-point theorem on Serre trees for arbitrary discrete groups and across arbitrary
  Hilbert-space universes for countable discrete groups.
* `PaperLib.Monoid.PushoutI.not_relativePropertyT_top_of_ne_top`,
  `PaperLib.Monoid.PushoutI.not_relativePropertyT_top_of_ne_top_of_countable`,
  `PaperLib.HNNExtension.not_relativePropertyT_top`, `PaperLib.FreeGroup.not_relativePropertyT_top`,
  `PaperLib.FreeGroup.relativePropertyT_top_of_isEmpty`,
  `PaperLib.FreeGroup.relativePropertyT_top_iff_isEmpty`,
  `PaperLib.Group.not_relativePropertyT_top_pushout_zmod_two_three`: Bass–Serre splitting
  obstructions and torsion-generated amalgam separation witness.
-/

public section

namespace PaperLib

open Filter Topology
open scoped ComplexOrder InnerProductSpace Pointwise symmDiff

/-! ### Group-level Kazhdan's property `(T)` and basic permanence -/

section Permanence

universe u v w

/-- Unitary-representation characterization of group-level Kazhdan's property `(T)` via
`(⊤ : Subgroup G).RelativePropertyT`: every unitary representation on a complex Hilbert space in
universe `u` with almost invariant vectors has a nonzero `G`-invariant vector. -/
theorem Subgroup.relativePropertyT_top_iff_forall_isUnitary (G : Type v) [Group G] :
    (⊤ : Subgroup G).RelativePropertyT.{u} ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : ContRepresentation ℂ G H), ρ.IsUnitary → ρ.HasAlmostInvariantVectors →
          ∃ v : H, v ≠ 0 ∧ v ∈ ρ.invariants := by
  rw [Subgroup.relativePropertyT_def]
  refine forall_congr' fun H ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun ρ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun hv g ↦ hv ⟨g, Subgroup.mem_top g⟩, fun hv g ↦ hv g.1⟩

/-- Same-universe Kazhdan-pair characterization of `(⊤ : Subgroup G).RelativePropertyT.{v}` for
`G : Type v`. -/
theorem Subgroup.relativePropertyT_top_iff_exists_isKazhdanPair (G : Type v) [Group G] :
    (⊤ : Subgroup G).RelativePropertyT.{v} ↔
      ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧ (⊤ : Subgroup G).IsKazhdanPair.{v} F δ :=
  Subgroup.relativePropertyT_iff_exists_isKazhdanPair.{v, v} ⊤

/-- Group-level Kazhdan's property `(T)` passes to images under surjective group homomorphisms. -/
theorem Subgroup.RelativePropertyT.top_of_surjective {G : Type v} {K : Type w} [Group G] [Group K]
    (hT : (⊤ : Subgroup G).RelativePropertyT.{u}) {f : G →* K} (hf : Function.Surjective f) :
    (⊤ : Subgroup K).RelativePropertyT.{u} := by
  simpa only [Subgroup.map_top_of_surjective f hf] using hT.map f

/-- Group-level Kazhdan's property `(T)` is invariant under group isomorphisms across arbitrary
group and Hilbert-space universes. -/
theorem MulEquiv.relativePropertyT_top_iff.{u', v', w'} {G : Type v'} {K : Type w'}
    [Group G] [Group K] (e : G ≃* K) :
    (⊤ : Subgroup G).RelativePropertyT.{u'} ↔ (⊤ : Subgroup K).RelativePropertyT.{u'} :=
  ⟨fun h ↦ Subgroup.RelativePropertyT.top_of_surjective h (f := e.toMonoidHom) e.surjective,
    fun h ↦ Subgroup.RelativePropertyT.top_of_surjective h (f := e.symm.toMonoidHom)
      e.symm.surjective⟩

end Permanence

/-! ### Countable universe transport -/

section CountableTransport
universe u v
private def CountableULiftCopy (G : Type v) [Countable G] : Type u :=
  Set.range (fun g : G ↦ ULift.up.{u} ((exists_injective_nat G).choose g))

private noncomputable def countableULiftEquiv (G : Type v) [Countable G] :
    CountableULiftCopy.{u} G ≃ G :=
  (Equiv.ofInjective _ (ULift.up_injective.comp (exists_injective_nat G).choose_spec)).symm

private noncomputable instance instGroupCountableULiftCopy (G : Type v) [Group G] [Countable G] :
    Group (CountableULiftCopy.{u} G) := (countableULiftEquiv.{u} G).group

private noncomputable def countableULiftMulEquiv (G : Type v) [Group G] [Countable G] :
    G ≃* CountableULiftCopy.{u} G := (countableULiftEquiv.{u} G).mulEquiv.symm
end CountableTransport

/-! ### GNS coercivity under a Kazhdan pair and the Akemann–Walter theorem -/

section GNSCoercivity

universe u v

/-- **GNS uniform lower bound under a Kazhdan pair.** If `(F, δ)` with `0 < δ` is a Kazhdan pair
for `⊤ ≤ G` in the universe of `G`, and `φ : G → ℂ` is a positive-definite function satisfying
`φ 1 = 1` and `2 * (1 - Complex.re (φ g)) < δ ^ 2` for every `g ∈ F`, then there exist `ε > 0` and
a finitely supported function `a : G →₀ ℂ` such that `ε < ∑ k ∈ a.support, ‖a k‖ * ‖φ (k⁻¹ * g)‖`
for every `g : G`. -/
theorem Subgroup.IsKazhdanPair.exists_finsupp_lt_sum_norm_mul_of_posSemidef
    {G : Type v} [Group G] {F : Finset G} {δ : ℝ}
    (hK : (⊤ : Subgroup G).IsKazhdanPair.{v} F δ) (hδ : 0 < δ)
    {φ : G → ℂ} (hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
    (hφ1 : φ 1 = 1) (hF : ∀ g ∈ F, 2 * (1 - Complex.re (φ g)) < δ ^ 2) :
    ∃ (ε : ℝ) (a : G →₀ ℂ), 0 < ε ∧
      ∀ g : G, ε < ∑ k ∈ a.support, ‖a k‖ * ‖φ (k⁻¹ * g)‖ := by
  have hvec_norm (g : G) : ‖hφ.gnsVector g‖ = 1 := by
    have hsq : ‖hφ.gnsVector g‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hφ.inner_gnsVector, inv_mul_cancel, hφ1, RCLike.one_re]
    nlinarith [norm_nonneg (hφ.gnsVector g)]
  let ξ : hφ.gnsSpace := hφ.gnsVector 1
  have hξ_disp : ∀ g ∈ F, ‖hφ.gnsRepresentation g ξ - ξ‖ < δ := fun g hg ↦ by
    have hsq : ‖hφ.gnsRepresentation g ξ - ξ‖ ^ 2 < δ ^ 2 := by
      rw [hφ.gnsRepresentation_gnsVector_one, norm_sub_rev, hφ.norm_gnsVector_sub_sq 1 g,
        inv_one, one_mul, hφ1]
      simpa using hF g hg
    nlinarith [norm_nonneg (hφ.gnsRepresentation g ξ - ξ)]
  rw [Subgroup.isKazhdanPair_def] at hK
  obtain ⟨v, hv_ne, hv_inv⟩ := hK hφ.gnsSpace hφ.gnsRepresentation hφ.isUnitary_gnsRepresentation
    ⟨ξ, hvec_norm 1, hξ_disp⟩
  have hv_fix (g : G) : hφ.gnsRepresentation g v = v := hv_inv ⟨g, Subgroup.mem_top g⟩
  have hconst (h : G) : ⟪v, hφ.gnsVector h⟫_ℂ = ⟪v, ξ⟫_ℂ := by
    rw [← hφ.gnsRepresentation_gnsVector_one h,
      ← hφ.isUnitary_gnsRepresentation.inner_map_map h v ξ, hv_fix h]
  let c : ℂ := ⟪v, ξ⟫_ℂ
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    let W : Submodule ℂ hφ.gnsSpace := Submodule.span ℂ (Set.range hφ.gnsVector)
    have hW0 : ∀ y ∈ W, ⟪v, y⟫_ℂ = 0 := fun y hy ↦
      Submodule.span_induction
        (fun y hy ↦ by obtain ⟨h, rfl⟩ := hy; exact (hconst h).trans hc0)
        (inner_zero_right v)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun z x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hy
    have hclosed : IsClosed {y : hφ.gnsSpace | ⟪v, y⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hd : Dense (W : Set hφ.gnsSpace) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr hφ.gnsVector_dense
    have hv0 : ⟪v, v⟫_ℂ = 0 :=
      (hclosed.closure_subset_iff.mpr (fun y hy ↦ hW0 y hy)) (hd v)
    exact hv_ne (inner_self_eq_zero.mp hv0)
  let ε : ℝ := ‖c‖ / 2
  have hε_pos : 0 < ε := half_pos (norm_pos_iff.mpr hc_ne)
  have hd : Dense (Submodule.span ℂ (Set.range hφ.gnsVector) : Set hφ.gnsSpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hφ.gnsVector_dense
  obtain ⟨w, hw_dist, hw_mem⟩ := Metric.dense_iff.mp hd v ε hε_pos
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw_dist
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw_mem
  refine ⟨ε, a, hε_pos, fun g ↦ ?_⟩
  let wVec : hφ.gnsSpace := a.sum fun k z ↦ z • hφ.gnsVector k
  have hdiff : ‖⟪v - wVec, hφ.gnsVector g⟫_ℂ‖ < ε := by
    calc
      ‖⟪v - wVec, hφ.gnsVector g⟫_ℂ‖ ≤ ‖v - wVec‖ * ‖hφ.gnsVector g‖ :=
        norm_inner_le_norm _ _
      _ = ‖v - wVec‖ := by rw [hvec_norm g, mul_one]
      _ < ε := hw_dist
  have hlower : ε < ‖⟪wVec, hφ.gnsVector g⟫_ℂ‖ := by
    have heq : c = ⟪v - wVec, hφ.gnsVector g⟫_ℂ + ⟪wVec, hφ.gnsVector g⟫_ℂ := by
      rw [← inner_add_left, sub_add_cancel, hconst g]
    have htri : ‖c‖ ≤ ‖⟪v - wVec, hφ.gnsVector g⟫_ℂ‖ + ‖⟪wVec, hφ.gnsVector g⟫_ℂ‖ :=
      heq ▸ norm_add_le _ _
    dsimp only [ε] at hdiff ⊢
    linarith
  have hexpand : ⟪wVec, hφ.gnsVector g⟫_ℂ =
      ∑ k ∈ a.support, starRingEnd ℂ (a k) * φ (k⁻¹ * g) := by
    simp only [wVec, Finsupp.sum, sum_inner, inner_smul_left, hφ.inner_gnsVector]
  calc
    ε < ‖⟪wVec, hφ.gnsVector g⟫_ℂ‖ := hlower
    _ = ‖∑ k ∈ a.support, starRingEnd ℂ (a k) * φ (k⁻¹ * g)‖ := by rw [hexpand]
    _ ≤ ∑ k ∈ a.support, ‖starRingEnd ℂ (a k) * φ (k⁻¹ * g)‖ := norm_sum_le _ _
    _ = ∑ k ∈ a.support, ‖a k‖ * ‖φ (k⁻¹ * g)‖ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, RingHomIsometric.norm_map]

private theorem tendsto_finset_sum_zero {α β : Type*} (s : Finset β) (f : β → α → ℝ)
    {l : Filter α} (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ b ∈ s, f b x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : α ↦ (0 : ℝ)) l (𝓝 0))
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    simpa using (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- **Akemann–Walter finiteness theorem.** Every discrete group satisfying both Kazhdan's property
`(T)` (in the universe of the group) and the Haagerup property is finite. -/
theorem Subgroup.RelativePropertyT.finite_of_hasHaagerupProperty {G : Type v} [Group G]
    (hT : (⊤ : Subgroup G).RelativePropertyT.{v}) (hH : TauCeti.HasHaagerupProperty G) :
    Finite G := by
  obtain ⟨F, δ, hδ, hK⟩ := (Subgroup.relativePropertyT_top_iff_exists_isKazhdanPair G).mp hT
  obtain ⟨φ, hφ, hφ1, hlim, hF_norm⟩ :=
    TauCeti.hasHaagerupProperty_iff.mp hH F (δ ^ 2 / 2) (by positivity)
  have hF_re : ∀ g ∈ F, 2 * (1 - Complex.re (φ g)) < δ ^ 2 := fun g hg ↦ by
    have hre : 1 - Complex.re (φ g) ≤ ‖φ g - 1‖ := by
      have h1 : 1 - Complex.re (φ g) = Complex.re (1 - φ g) := by simp
      rw [h1, norm_sub_rev]
      exact Complex.re_le_norm (1 - φ g)
    linarith [hF_norm g hg]
  obtain ⟨ε, a, hε, hlower⟩ :=
    Subgroup.IsKazhdanPair.exists_finsupp_lt_sum_norm_mul_of_posSemidef hK hδ hφ hφ1 hF_re
  have hsum_lim :
      Tendsto (fun g : G ↦ ∑ k ∈ a.support, ‖a k‖ * ‖φ (k⁻¹ * g)‖) cofinite (𝓝 0) :=
    tendsto_finset_sum_zero a.support (fun k g ↦ ‖a k‖ * ‖φ (k⁻¹ * g)‖) fun k _ ↦ by
      simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul
        ((continuous_norm.tendsto' (0 : ℂ) (0 : ℝ) norm_zero).comp
          (hlim.comp (mul_right_injective k⁻¹).tendsto_cofinite))
  have hev : ∀ᶠ g in cofinite, ∑ k ∈ a.support, ‖a k‖ * ‖φ (k⁻¹ * g)‖ < ε :=
    (tendsto_order.mp hsum_lim).2 ε hε
  have huniv : {g : G | ¬ ∑ k ∈ a.support, ‖a k‖ * ‖φ (k⁻¹ * g)‖ < ε} = Set.univ :=
    Set.eq_univ_of_forall fun g ↦ not_lt.mpr (hlower g).le
  exact Set.finite_univ_iff.mp (huniv ▸ eventually_cofinite.mp hev)

/-- **Akemann–Walter finiteness theorem for countable groups across arbitrary universes.** Every
countable discrete group satisfying Kazhdan's property `(T)` in any Hilbert-space universe `u` and
the Haagerup property is finite. -/
theorem Subgroup.RelativePropertyT.finite_of_hasHaagerupProperty_of_countable {G : Type v} [Group G]
    [Countable G] (hT : (⊤ : Subgroup G).RelativePropertyT.{u})
    (hH : TauCeti.HasHaagerupProperty G) : Finite G := by
  let e := countableULiftMulEquiv.{u} G
  have hT' : (⊤ : Subgroup (CountableULiftCopy.{u} G)).RelativePropertyT.{u} :=
    (MulEquiv.relativePropertyT_top_iff.{u} e).mp hT
  have hH' : TauCeti.HasHaagerupProperty (CountableULiftCopy.{u} G) :=
    hH.of_injective e.symm.toMonoidHom e.symm.injective
  have : Finite (CountableULiftCopy.{u} G) :=
    Subgroup.RelativePropertyT.finite_of_hasHaagerupProperty hT' hH'
  exact Finite.of_equiv (CountableULiftCopy.{u} G) e.symm.toEquiv

/-- A discrete group is finite if and only if it satisfies both Kazhdan's property `(T)` and the
Haagerup property. -/
theorem Group.finite_iff_relativePropertyT_top_and_hasHaagerupProperty {G : Type v} [Group G] :
    Finite G ↔ (⊤ : Subgroup G).RelativePropertyT.{v} ∧ TauCeti.HasHaagerupProperty G :=
  ⟨fun _ ↦ ⟨Subgroup.relativePropertyT_top_of_finite, TauCeti.hasHaagerupProperty_of_finite⟩,
    fun ⟨hT, hH⟩ ↦ Subgroup.RelativePropertyT.finite_of_hasHaagerupProperty hT hH⟩

end GNSCoercivity

/-! ### Rooted geodesic geometric-edge cocycles and Schoenberg kernels on Serre trees -/

namespace SerreGraph

open TauCeti.SerreGraph

section GeomEdges

universe u₁ u₂

variable {Γ : TauCeti.SerreGraph.{u₁, u₂}}

/-- Along any reduced path in an acyclic Serre graph, the traversed geometric edges have no
duplicates. -/
theorem IsAcyclic.nodup_map_toGeomEdge_darts (hA : Γ.IsAcyclic) {a b : Γ.V} {p : Γ.Path a b}
    (hp : Path.IsReduced Γ p) : ((Path.darts Γ p).map Γ.toGeomEdge).Nodup := by
  induction p with
  | nil => simp
  | @cons b c q d ih =>
    have hq : Path.IsReduced Γ q := hp.of_cons Γ
    rw [Path.darts_cons, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih hq, List.nodup_singleton _, fun z hz w hw hzw ↦ ?_⟩
    rw [List.mem_singleton] at hw
    subst hw
    subst hzw
    obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hz
    obtain ⟨q₁, q₂, rfl⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ q hf
    rcases (Γ.toGeomEdge_eq_toGeomEdge_iff.mp hfeq) with hdf | hdrev
    · have hb : b = Γ.src f := d.2.1.symm.trans (congrArg Γ.src hdf)
      have hdecomp : (q₁.cons (Γ.dart f)).comp q₂ = q₁.comp ((Γ.dart f).toPath.comp q₂) := by
        rw [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc]
      have hs : Path.IsReduced Γ ((Γ.dart f).toPath.comp q₂) :=
        (hdecomp ▸ hq).of_comp_right Γ
      subst hb
      have hnil := (Γ.isAcyclic_iff.mp hA) (Γ.src f) ((Γ.dart f).toPath.comp q₂) hs
      have hlen := congrArg Quiver.Path.length hnil
      simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath, Quiver.Path.length_nil] at hlen
      omega
    · have hc : c = Γ.src f := d.2.2.symm.trans ((congrArg Γ.tgt hdrev).trans (Γ.tgt_rev f))
      have hdecomp :
          ((q₁.cons (Γ.dart f)).comp q₂).cons d =
            q₁.comp (((Γ.dart f).toPath.comp q₂).cons d) := by
        have h1 : (q₁.cons (Γ.dart f)).comp q₂ = q₁.comp ((Γ.dart f).toPath.comp q₂) := by
          rw [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc]
        rw [h1, Quiver.Path.comp_cons]
      have hs : Path.IsReduced Γ (((Γ.dart f).toPath.comp q₂).cons d) :=
        (hdecomp ▸ hp).of_comp_right Γ
      subst hc
      have hnil := (Γ.isAcyclic_iff.mp hA) (Γ.src f) (((Γ.dart f).toPath.comp q₂).cons d) hs
      have hlen := congrArg Quiver.Path.length hnil
      simp only [Quiver.Path.length_cons, Quiver.Path.length_nil] at hlen
      omega

section DecidableGeomEdge

variable [DecidableEq Γ.GeomEdge]

variable (Γ) in
/-- The finite set of geometric edges traversed by a Serre path `p`. -/
def Path.geomEdges {a b : Γ.V} (p : Γ.Path a b) : Finset Γ.GeomEdge :=
  ((Path.darts Γ p).map Γ.toGeomEdge).toFinset

/-- Definitional unfolding of `PaperLib.SerreGraph.Path.geomEdges`. -/
theorem Path.geomEdges_def {a b : Γ.V} (p : Γ.Path a b) :
    Path.geomEdges Γ p = ((Path.darts Γ p).map Γ.toGeomEdge).toFinset := (rfl)

@[simp, grind =] theorem Path.geomEdges_nil (a : Γ.V) :
    Path.geomEdges Γ (Quiver.Path.nil : Γ.Path a a) = ∅ := by simp [Path.geomEdges_def]

@[simp, grind =] theorem Path.geomEdges_cons {a b c : Γ.V} (p : Γ.Path a b) (d : b ⟶ c) :
    Path.geomEdges Γ (p.cons d) = insert (Γ.toGeomEdge d.1) (Path.geomEdges Γ p) := by
  ext z
  simp only [Path.geomEdges_def, Path.darts_cons, List.map_append, List.map_singleton,
    List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert, or_comm]

/-- For a reduced path `p` in an acyclic Serre graph, `#(Path.geomEdges Γ p) = p.length`. -/
theorem IsAcyclic.card_geomEdges_eq_length (hA : Γ.IsAcyclic) {a b : Γ.V} {p : Γ.Path a b}
    (hp : Path.IsReduced Γ p) : (Path.geomEdges Γ p).card = p.length := by
  rw [Path.geomEdges_def,
    List.toFinset_card_of_nodup (IsAcyclic.nodup_map_toGeomEdge_darts hA hp),
    List.length_map, Path.length_darts]

/-- The finite set of geometric edges along the unique reduced path `[v₀, x]` in a Serre tree. -/
noncomputable def IsTree.geodesicGeomEdges (hT : Γ.IsTree) (v₀ x : Γ.V) : Finset Γ.GeomEdge :=
  Path.geomEdges Γ (hT.reducedPath v₀ x)

/-- Definitional unfolding of `PaperLib.SerreGraph.IsTree.geodesicGeomEdges`. -/
theorem IsTree.geodesicGeomEdges_def (hT : Γ.IsTree) (v₀ x : Γ.V) :
    IsTree.geodesicGeomEdges hT v₀ x = Path.geomEdges Γ (hT.reducedPath v₀ x) := (rfl)

@[simp, grind =] theorem IsTree.geodesicGeomEdges_self (hT : Γ.IsTree) (v₀ : Γ.V) :
    IsTree.geodesicGeomEdges hT v₀ v₀ = ∅ := by simp [IsTree.geodesicGeomEdges_def]

private theorem finset_symmDiff_insert_self {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) : symmDiff s (insert a s) = {a} := by
  ext z; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  rcases eq_or_ne z a with rfl | hne <;> simp [*]

private theorem finset_symmDiff_singleton {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) : symmDiff s {a} = insert a s := by
  ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  rcases eq_or_ne z a with rfl | hne <;> simp [*]

/-- Crossing a single dart `e` in a Serre tree toggles exactly its geometric edge `Γ.toGeomEdge e`
in the rooted geodesic edge sets from `v₀`. -/
theorem IsTree.symmDiff_geodesicGeomEdges_src_tgt (hT : Γ.IsTree) (v₀ : Γ.V) (e : Γ.E) :
    symmDiff (IsTree.geodesicGeomEdges hT v₀ (Γ.src e))
        (IsTree.geodesicGeomEdges hT v₀ (Γ.tgt e)) =
      {Γ.toGeomEdge e} := by
  let p := hT.reducedPath v₀ (Γ.src e)
  have hp : Path.IsReduced Γ p := hT.reducedPath_isReduced v₀ (Γ.src e)
  by_cases hred : Path.IsReduced Γ (p.cons (Γ.dart e))
  · have htgt : hT.reducedPath v₀ (Γ.tgt e) = p.cons (Γ.dart e) :=
      (hT.eq_reducedPath_of_isReduced hred).symm
    have hnodup := IsAcyclic.nodup_map_toGeomEdge_darts hT.isAcyclic hred
    rw [Path.darts_cons, List.map_append, List.map_singleton, List.nodup_append] at hnodup
    have hnotMem : Γ.toGeomEdge e ∉ IsTree.geodesicGeomEdges hT v₀ (Γ.src e) := fun hmem ↦
      hnodup.2.2 _ (List.mem_toFinset.mp hmem) _ (List.mem_singleton_self _)
        (congrArg Γ.toGeomEdge (Γ.dart_val e).symm)
    have htgt_edges : IsTree.geodesicGeomEdges hT v₀ (Γ.tgt e) =
        insert (Γ.toGeomEdge e) (IsTree.geodesicGeomEdges hT v₀ (Γ.src e)) := by
      rw [IsTree.geodesicGeomEdges_def hT v₀ (Γ.tgt e), htgt, Path.geomEdges_cons, Γ.dart_val,
        ← IsTree.geodesicGeomEdges_def hT v₀ (Γ.src e)]
    rw [htgt_edges]
    exact finset_symmDiff_insert_self hnotMem
  · cases hp_eq : p with
    | nil =>
      rw [hp_eq] at hred
      exact False.elim (hred (Path.isReduced_toPath Γ (Γ.dart e)))
    | @cons c _ q f =>
      rw [hp_eq] at hp hred
      have he_rev : e = Γ.rev f.1 := by
        by_contra hne
        exact hred ((Path.isReduced_cons_cons Γ q f (Γ.dart e)).mpr
          ⟨hp, by rw [Γ.dart_val]; exact hne⟩)
      have hf_rev : f.1 = Γ.rev e := ((congrArg Γ.rev he_rev).trans (Γ.rev_rev f.1)).symm
      have hc : c = Γ.tgt e := f.2.1.symm.trans ((congrArg Γ.src hf_rev).trans (Γ.src_rev e))
      subst hc
      have hq_red : Path.IsReduced Γ q := hp.of_cons Γ
      have hq_eq : hT.reducedPath v₀ (Γ.tgt e) = q := (hT.eq_reducedPath_of_isReduced hq_red).symm
      have hgeom_eq : Γ.toGeomEdge f.1 = Γ.toGeomEdge e :=
        (congrArg Γ.toGeomEdge hf_rev).trans (Γ.toGeomEdge_rev e)
      have hnodup := IsAcyclic.nodup_map_toGeomEdge_darts hT.isAcyclic hp
      rw [Path.darts_cons, List.map_append, List.map_singleton, List.nodup_append] at hnodup
      have hnotMem : Γ.toGeomEdge e ∉ Path.geomEdges Γ q := fun hmem ↦
        hnodup.2.2 _ (List.mem_toFinset.mp hmem) _ (List.mem_singleton_self _) hgeom_eq.symm
      have hsrc : IsTree.geodesicGeomEdges hT v₀ (Γ.src e) =
          insert (Γ.toGeomEdge e) (Path.geomEdges Γ q) := by
        change Path.geomEdges Γ p = insert (Γ.toGeomEdge e) (Path.geomEdges Γ q)
        rw [hp_eq, Path.geomEdges_cons, hgeom_eq]
      have htgt : IsTree.geodesicGeomEdges hT v₀ (Γ.tgt e) = Path.geomEdges Γ q := by
        rw [IsTree.geodesicGeomEdges_def, hq_eq]
      rw [hsrc, htgt, symmDiff_comm]
      exact finset_symmDiff_insert_self hnotMem

private theorem IsTree.symmDiff_geodesicGeomEdges_of_isReduced (hT : Γ.IsTree) (v₀ : Γ.V)
    {x y : Γ.V} {q : Γ.Path x y} (hq : Path.IsReduced Γ q) :
    symmDiff (IsTree.geodesicGeomEdges hT v₀ x) (IsTree.geodesicGeomEdges hT v₀ y) =
      Path.geomEdges Γ q := by
  induction q with
  | nil =>
    rw [Path.geomEdges_nil]
    exact symmDiff_self _
  | @cons b c q' d ih =>
    have hq' : Path.IsReduced Γ q' := hq.of_cons Γ
    have hstep :
        symmDiff (IsTree.geodesicGeomEdges hT v₀ b) (IsTree.geodesicGeomEdges hT v₀ c) =
          {Γ.toGeomEdge d.1} := by
      simpa only [d.2.1, d.2.2] using IsTree.symmDiff_geodesicGeomEdges_src_tgt hT v₀ d.1
    have hnodup := IsAcyclic.nodup_map_toGeomEdge_darts hT.isAcyclic hq
    rw [Path.darts_cons, List.map_append, List.map_singleton, List.nodup_append] at hnodup
    have hnotMem : Γ.toGeomEdge d.1 ∉ Path.geomEdges Γ q' := fun hmem ↦
      hnodup.2.2 _ (List.mem_toFinset.mp hmem) _ (List.mem_singleton_self _) rfl
    have hcancel :
        symmDiff (IsTree.geodesicGeomEdges hT v₀ x) (IsTree.geodesicGeomEdges hT v₀ c) =
          symmDiff (symmDiff (IsTree.geodesicGeomEdges hT v₀ x) (IsTree.geodesicGeomEdges hT v₀ b))
            (symmDiff (IsTree.geodesicGeomEdges hT v₀ b) (IsTree.geodesicGeomEdges hT v₀ c)) := by
      rw [← symmDiff_assoc, symmDiff_symmDiff_cancel_right]
    rw [hcancel, ih hq', hstep, Path.geomEdges_cons]
    exact finset_symmDiff_singleton hnotMem

/-- The symmetric difference of the rooted geodesic edge sets `E(v₀, x)` and `E(v₀, y)` in a Serre
tree equals the geometric edge set of the unique reduced path `[x, y]`. -/
theorem IsTree.symmDiff_geodesicGeomEdges_eq_geomEdges (hT : Γ.IsTree) (v₀ x y : Γ.V) :
    symmDiff (IsTree.geodesicGeomEdges hT v₀ x) (IsTree.geodesicGeomEdges hT v₀ y) =
      Path.geomEdges Γ (hT.reducedPath x y) :=
  IsTree.symmDiff_geodesicGeomEdges_of_isReduced hT v₀ (hT.reducedPath_isReduced x y)

/-- **Symmetric-difference metric formula on Serre trees.** For any root vertex `v₀` and vertices
`x, y` of a Serre tree `Γ`, `#(E(v₀, x) ∆ E(v₀, y)) = Γ.dist x y`. -/
@[simp, grind =]
theorem IsTree.card_symmDiff_geodesicGeomEdges (hT : Γ.IsTree) (v₀ x y : Γ.V) :
    (symmDiff (IsTree.geodesicGeomEdges hT v₀ x) (IsTree.geodesicGeomEdges hT v₀ y)).card =
      Γ.dist x y := by
  rw [IsTree.symmDiff_geodesicGeomEdges_eq_geomEdges hT v₀ x y,
    IsAcyclic.card_geomEdges_eq_length hT.isAcyclic (hT.reducedPath_isReduced x y),
    hT.length_reducedPath_eq_dist]

end DecidableGeomEdge

/-- **Schoenberg–Bożejko–Picardello theorem on Serre trees.** For any Serre tree `Γ`, any `RCLike`
scalar field `𝕜`, and any `r : ℝ` with `|r| ≤ 1`, the exponential-distance kernel
`(x, y) ↦ ((r ^ Γ.dist x y : ℝ) : 𝕜)` on `Γ.V × Γ.V` is positive semidefinite. -/
theorem IsTree.posSemidef_pow_dist (hT : Γ.IsTree) {𝕜 : Type*} [RCLike 𝕜] {r : ℝ}
    (hr : |r| ≤ 1) :
    (Matrix.of fun x y : Γ.V ↦ ((r ^ Γ.dist x y : ℝ) : 𝕜)).PosSemidef := by
  classical
  obtain ⟨v₀⟩ := (Γ.connected_iff.mp hT.connected).1
  have heq :
      (Matrix.of fun x y : Γ.V ↦ ((r ^ Γ.dist x y : ℝ) : 𝕜)) =
        fun x y : Γ.V ↦
          ((∏ _a ∈ symmDiff (IsTree.geodesicGeomEdges hT v₀ x)
              (IsTree.geodesicGeomEdges hT v₀ y), r : ℝ) :
            𝕜) := by
    ext x y
    rw [Matrix.of_apply, Finset.prod_const, IsTree.card_symmDiff_geodesicGeomEdges hT v₀ x y]
  rw [heq]
  exact TauCeti.posSemidef_prod_symmDiff (𝕜 := 𝕜) (IsTree.geodesicGeomEdges hT v₀) (w := fun _ ↦ r)
    (fun _ ↦ hr)

end GeomEdges

/-! ### Bounded orbits on Serre trees imply global fixed vertices -/

section BoundedOrbit

universe u₁ u₂

private theorem exists_hom_of_dist_eq_one' {Γ : TauCeti.SerreGraph.{u₁, u₂}} (hT : Γ.IsTree)
    {a b : Γ.V} (hd : Γ.dist a b = 1) : Nonempty (a ⟶ b) := by
  obtain ⟨q, hq, -⟩ := hT.existsUnique_isReduced a b
  have := (hT.isAcyclic.dist_eq_length hq).symm.trans hd
  obtain ⟨_, e, r, rfl, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp q).mp (by omega)
  exact ⟨Quiver.Path.eq_of_length_zero r (by omega) ▸ e⟩

private theorem dist_step_lt_max' {Γ : TauCeti.SerreGraph.{u₁, u₂}} (hT : Γ.IsTree)
    {z₁ z₂ w : Γ.V} (e : z₁ ⟶ w) (p' : Γ.Path w z₂)
    (hp : Path.IsReduced Γ (e.toPath.comp p')) (hp'_len : 1 ≤ p'.length) (s : Γ.V) :
    Γ.dist w s < max (Γ.dist z₁ s) (Γ.dist z₂ s) := by
  obtain ⟨q, hq, -⟩ := hT.existsUnique_isReduced w s
  have hw_dist : Γ.dist w s = q.length := hT.isAcyclic.dist_eq_length hq
  rcases eq_or_ne q.length 0 with hq0 | hq_pos
  · obtain rfl := Quiver.Path.eq_of_length_zero q hq0
    rw [dist_comm z₂ w, hT.isAcyclic.dist_eq_length (hp.of_comp_right Γ)]; omega
  · obtain ⟨u, f, q₁, rfl, hq_len⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp q).mp hq_pos
    by_cases hfe : f.1 = Γ.rev e.1
    · have hu : u = z₁ := by rw [← f.2.2, hfe, Γ.tgt_rev, e.2.1]
      subst hu; obtain rfl : f = Quiver.reverse e := Subtype.ext (hfe.trans (Γ.reverse_val e).symm)
      have hnot_head : ∀ g ∈ (Path.darts Γ q₁).head?, g ≠ e.1 := fun g hg ↦ by
        have hcond := ((Path.isReduced_comp_iff Γ (Quiver.reverse e).toPath q₁).mp hq).2.2
        simpa [Γ.reverse_val, Γ.rev_rev] using hcond (Quiver.reverse e).1 (by simp) g hg
      have hz₂s_red : Path.IsReduced Γ ((e.toPath.comp p').reverse.comp q₁) := by
        rw [Path.isReduced_comp_iff]
        refine ⟨(Path.isReduced_reverse Γ _).mpr hp, hq.of_comp_right Γ, fun d hd g hg ↦ ?_⟩
        rw [Quiver.Path.reverse_comp, Quiver.Path.reverse_toPath, Path.darts_comp,
          Path.darts_toPath, List.getLast?_append_of_ne_nil _ (by simp)] at hd
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq,
          Γ.reverse_val] at hd
        subst hd; simpa [Γ.rev_rev] using hnot_head g hg
      have hz₂_dist : Γ.dist z₂ s = (p'.length + 1) + q₁.length := by
        rw [hT.isAcyclic.dist_eq_length hz₂s_red, Quiver.Path.length_comp,
          Quiver.Path.length_reverse, Quiver.Path.length_comp, Quiver.Path.length_toPath]; omega
      omega
    · have heq_red : Path.IsReduced Γ (e.toPath.comp (f.toPath.comp q₁)) := by
        rw [Path.isReduced_comp_iff]
        refine ⟨Path.isReduced_toPath Γ e, hq, fun d hd g hg ↦ ?_⟩
        simp only [Path.darts_toPath, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at hd
        subst hd; rw [Path.darts_comp, Path.darts_toPath] at hg
        simp only [List.cons_append, List.nil_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hg
        subst hg; exact hfe
      have := hT.isAcyclic.dist_eq_length heq_red
      rw [Quiver.Path.length_comp, Quiver.Path.length_toPath, hq_len] at this; omega

/-- **Bounded-orbit fixed-point theorem on Serre trees.** If a group `G` acts without edge
inversions on a Serre tree `Γ` and some vertex `v₀ : Γ.V` has bounded orbit
(`∃ M : ℕ, ∀ g : G, Γ.dist v₀ (ρ g • v₀) ≤ M`), then `G` fixes at least one vertex of `Γ`. -/
theorem IsTree.exists_fixed_vertex_of_bdd_orbit {Γ : TauCeti.SerreGraph.{u₁, u₂}} (hT : Γ.IsTree)
    {G : Type*} [Group G] (ρ : G →* Γ.Aut)
    (h_no_inv : ∀ (g : G) (e : Γ.E), ρ g • e ≠ Γ.rev e)
    {v₀ : Γ.V} (hbdd : ∃ M : ℕ, ∀ g : G, Γ.dist v₀ (ρ g • v₀) ≤ M) :
    ∃ v : Γ.V, ∀ g : G, ρ g • v = v := by
  classical
  obtain ⟨M, hM⟩ := hbdd
  let D : Γ.V → Set ℕ := fun z ↦ Set.range fun g : G ↦ Γ.dist z (ρ g • v₀)
  have hD_ne (z : Γ.V) : (D z).Nonempty := Set.range_nonempty _
  have hD_bdd (z : Γ.V) : BddAbove (D z) :=
    ⟨Γ.dist z v₀ + M, by
      rintro _ ⟨g, rfl⟩
      exact (Γ.dist_triangle (hT.nonempty_path z v₀) (hT.nonempty_path v₀ (ρ g • v₀))).trans
        (Nat.add_le_add_left (hM g) _)⟩
  let r : Γ.V → ℕ := fun z ↦ sSup (D z)
  have hD_smul (g : G) (z : Γ.V) : D (ρ g • z) = D z := by
    ext n
    simp only [D, Set.mem_range]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨g⁻¹ * k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨g * k, ?_⟩⟩
    · have hdist : Γ.dist z (ρ (g⁻¹ * k) • v₀) = Γ.dist (ρ g • z) (ρ k • v₀) := by
        simpa [map_mul, mul_smul] using (Aut.dist_smul (ρ g) z (ρ (g⁻¹ * k) • v₀)).symm
      exact hdist.trans hk
    · have hdist : Γ.dist (ρ g • z) (ρ (g * k) • v₀) = Γ.dist z (ρ k • v₀) := by
        simp [map_mul, mul_smul]
      exact hdist.trans hk
  have hr_smul (g : G) (z : Γ.V) : r (ρ g • z) = r z := by simp only [r, hD_smul]
  have hex : ∃ m : ℕ, ∃ z : Γ.V, r z = m := ⟨r v₀, v₀, rfl⟩
  let m := Nat.find hex
  obtain ⟨z₀, hz₀⟩ := Nat.find_spec hex
  have hmin : ∀ z : Γ.V, m ≤ r z := fun z ↦ Nat.find_min' hex ⟨z, rfl⟩
  have hdist_le_one : ∀ {z₁ z₂ : Γ.V}, r z₁ ≤ m → r z₂ ≤ m → Γ.dist z₁ z₂ ≤ 1 :=
    fun {z₁ z₂} hz₁ hz₂ ↦ by
      by_contra hgt
      obtain ⟨p, hp, -⟩ := hT.existsUnique_isReduced z₁ z₂
      have hp_len : 2 ≤ p.length := by have := hT.isAcyclic.dist_eq_length hp; omega
      obtain ⟨w, e, p', rfl, hp'_len⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).mp (by omega)
      obtain ⟨k, hk⟩ := Nat.sSup_mem (hD_ne w) (hD_bdd w)
      let s := ρ k • v₀
      have hks : Γ.dist w s = r w := hk
      have hlt : r w < max (Γ.dist z₁ s) (Γ.dist z₂ s) := by
        rw [← hks]
        exact dist_step_lt_max' hT e p' hp (by omega) s
      have hs₁ : Γ.dist z₁ s ≤ m := (le_csSup (hD_bdd z₁) ⟨k, rfl⟩).trans hz₁
      have hs₂ : Γ.dist z₂ s ≤ m := (le_csSup (hD_bdd z₂) ⟨k, rfl⟩).trans hz₂
      have := hmin w
      omega
  have hdist_eq_one : ∀ {u w : Γ.V}, r u ≤ m → r w ≤ m → u ≠ w → Γ.dist u w = 1 :=
    fun {u w} hu hw hne ↦ by
      have hle := hdist_le_one hu hw
      have hne0 : Γ.dist u w ≠ 0 := by rwa [ne_eq, dist_eq_zero_iff (hT.nonempty_path u w)]
      omega
  by_cases hfix : ∀ g : G, ρ g • z₀ = z₀
  · exact ⟨z₀, hfix⟩
  · push Not at hfix
    obtain ⟨g₀, hg₀⟩ := hfix
    let z₁ := ρ g₀ • z₀
    have hz₁ : r z₁ = m := (hr_smul g₀ z₀).trans hz₀
    obtain ⟨e⟩ := exists_hom_of_dist_eq_one' hT (hdist_eq_one hz₀.le hz₁.le hg₀.symm)
    have htri : ∀ z : Γ.V, r z = m → z = z₀ ∨ z = z₁ := fun z hz ↦ by
      by_contra hne
      push Not at hne
      rcases hne with ⟨hne0, hne1⟩
      obtain ⟨e₁⟩ := exists_hom_of_dist_eq_one' hT (hdist_eq_one hz₁.le hz.le hne1.symm)
      obtain ⟨e₂⟩ := exists_hom_of_dist_eq_one' hT (hdist_eq_one hz.le hz₀.le hne0)
      have he1_ne : e₁.1 ≠ Γ.rev e.1 := fun hrev ↦
        hne0 (by rw [← e₁.2.2, hrev, Γ.tgt_rev, e.2.1])
      have he2_ne : e₂.1 ≠ Γ.rev e₁.1 := fun hrev ↦
        hg₀ ((e₁.2.1.symm.trans (Γ.tgt_rev e₁.1).symm).trans
          ((congrArg Γ.tgt hrev).symm.trans e₂.2.2))
      have hloop_red : Path.IsReduced Γ (((Quiver.Path.nil.cons e).cons e₁).cons e₂) := by
        rw [Path.isReduced_cons_cons, Path.isReduced_cons_cons]
        exact ⟨⟨Path.isReduced_toPath Γ e, he1_ne⟩, he2_ne⟩
      cases hT.eq_nil_of_isReduced Γ _ hloop_red
    rcases htri (ρ g₀ • z₁) ((hr_smul g₀ z₁).trans hz₁) with hswap | hfix1
    · let f_im : z₁ ⟶ z₀ :=
        ⟨ρ g₀ • e.1, by rw [Aut.src_smul, e.2.1], by rw [Aut.tgt_smul, e.2.2, hswap]⟩
      have huniq := hT.isAcyclic.eq_of_isReduced (Path.isReduced_toPath Γ f_im)
        (Path.isReduced_toPath Γ (Quiver.reverse e))
      have hdart_eq : f_im.1 = (Quiver.reverse e).1 := by simpa using congrArg (Path.darts Γ) huniq
      exact False.elim (h_no_inv g₀ e.1 (hdart_eq.trans (Γ.reverse_val e)))
    · exact False.elim (hg₀ ((ρ g₀).equivV.injective hfix1))

end BoundedOrbit

end SerreGraph

/-! ### Schoenberg kernels and bounded-orbit criterion on `G`-trees -/

namespace GTree

open TauCeti.GTree

section TreeKernelsAndOrbits

universe u₁ u₂ v

variable {G : Type v} [Group G] (T : TauCeti.GTree.{u₁, u₂} G)

/-- **Schoenberg positive-definite kernel on a `G`-tree.** For any `G`-tree `T`, base vertex
`v₀ : T.V`, `RCLike` field `𝕜`, and `r : ℝ` with `|r| ≤ 1`, the function
`g ↦ ((r ^ T.dist v₀ (g • v₀) : ℝ) : 𝕜)` is positive definite on `G`. -/
theorem posSemidef_pow_dist_inv_mul_smul (v₀ : T.V) {𝕜 : Type*} [RCLike 𝕜] {r : ℝ}
    (hr : |r| ≤ 1) :
    (Matrix.of fun g h : G ↦ ((r ^ T.dist v₀ ((g⁻¹ * h) • v₀) : ℝ) : 𝕜)).PosSemidef := by
  have heq :
      (Matrix.of fun g h : G ↦ ((r ^ T.dist v₀ ((g⁻¹ * h) • v₀) : ℝ) : 𝕜)) =
        (Matrix.of fun x y : T.V ↦ ((r ^ T.dist x y : ℝ) : 𝕜)).submatrix
          (fun g : G ↦ g • v₀) (fun g : G ↦ g • v₀) := by
    ext g h
    simp only [Matrix.of_apply, Matrix.submatrix_apply]
    have hdist : T.dist v₀ ((g⁻¹ * h) • v₀) = T.dist (g • v₀) (h • v₀) := by
      calc
        T.dist v₀ ((g⁻¹ * h) • v₀) = T.dist (g • v₀) (g • ((g⁻¹ * h) • v₀)) :=
          (T.dist_smul g v₀ _).symm
        _ = T.dist (g • v₀) (h • v₀) := by rw [← mul_smul, mul_inv_cancel_left]
    rw [hdist]
  rw [heq]
  exact (SerreGraph.IsTree.posSemidef_pow_dist T.isTree (𝕜 := 𝕜) hr).submatrix
    (fun g : G ↦ g • v₀)

/-- If some vertex `v₀ : T.V` of a `G`-tree `T` has bounded `G`-orbit, then `G` is elliptic on
`T`. -/
theorem isEllipticSubgroup_top_of_bdd_orbit {v₀ : T.V}
    (hbdd : ∃ M : ℕ, ∀ g : G, T.dist v₀ (g • v₀) ≤ M) :
    T.IsEllipticSubgroup ⊤ := by
  obtain ⟨v, hv⟩ :=
    SerreGraph.IsTree.exists_fixed_vertex_of_bdd_orbit T.isTree T.action T.action_smul_ne_rev hbdd
  exact T.isEllipticSubgroup_iff_forall.mpr ⟨v, fun g _ ↦ hv g⟩

/-- On any `G`-tree `T` and for any base vertex `v₀ : T.V`, `G` fixes a vertex of `T` if and only
if the orbit `G • v₀` is metrically bounded. -/
theorem isEllipticSubgroup_top_iff_bdd_orbit (v₀ : T.V) :
    T.IsEllipticSubgroup ⊤ ↔ ∃ M : ℕ, ∀ g : G, T.dist v₀ (g • v₀) ≤ M := by
  refine ⟨fun h ↦ ?_, isEllipticSubgroup_top_of_bdd_orbit T⟩
  obtain ⟨v, hv⟩ := T.isEllipticSubgroup_iff_forall.mp h
  refine ⟨2 * T.dist v₀ v, fun g ↦ ?_⟩
  calc
    T.dist v₀ (g • v₀) ≤ T.dist v₀ v + T.dist v (g • v₀) :=
      T.dist_triangle (T.nonempty_path v₀ v) (T.nonempty_path v (g • v₀))
    _ = T.dist v₀ v + T.dist (g • v) (g • v₀) := by rw [hv g (Subgroup.mem_top g)]
    _ = 2 * T.dist v₀ v := by rw [T.dist_smul, T.dist_comm v v₀, two_mul]

end TreeKernelsAndOrbits

end GTree

/-! ### Watatani's fixed-point theorem on Serre trees -/

namespace Subgroup.RelativePropertyT

section Watatani

universe u u₁ u₂ v

/-- **Watatani's Theorem (1982) for arbitrary discrete groups.** Every discrete group `G : Type v`
with Kazhdan's property `(T)` in universe `v` fixes a vertex in every Serre `G`-tree
`T : TauCeti.GTree.{u₁, u₂} G`. -/
theorem isEllipticSubgroup_top_gtree {G : Type v} [Group G]
    (hT : (⊤ : Subgroup G).RelativePropertyT.{v}) (T : TauCeti.GTree.{u₁, u₂} G) :
    T.IsEllipticSubgroup ⊤ := by
  classical
  let v₀ : T.V := Classical.arbitrary T.V
  obtain ⟨F, δ, hδ, hK⟩ := (Subgroup.relativePropertyT_top_iff_exists_isKazhdanPair G).mp hT
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hnear : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ g ∈ F, 2 * (1 - r ^ T.dist v₀ (g • v₀)) < δ ^ 2 := by
    refine (eventually_all_finset F).mpr fun g _ ↦ ?_
    have hcont : Continuous fun r : ℝ ↦ 2 * (1 - r ^ T.dist v₀ (g • v₀)) := by fun_prop
    have hlim : Tendsto (fun r : ℝ ↦ 2 * (1 - r ^ T.dist v₀ (g • v₀))) (𝓝[<] 1) (𝓝 0) :=
      (hcont.tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact (tendsto_order.mp hlim).2 (δ ^ 2) hδ2
  obtain ⟨r, hrF, hr0, hr1⟩ := (hnear.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hr_abs : |r| ≤ 1 := by
    rw [abs_of_nonneg hr0.le]
    exact hr1.le
  let φ : G → ℂ := fun g ↦ ((r ^ T.dist v₀ (g • v₀) : ℝ) : ℂ)
  have hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef :=
    GTree.posSemidef_pow_dist_inv_mul_smul T v₀ hr_abs
  have hφ1 : φ 1 = 1 := by simp [φ]
  have hF_re : ∀ g ∈ F, 2 * (1 - Complex.re (φ g)) < δ ^ 2 := fun g hg ↦ by
    have hre : Complex.re (φ g) = r ^ T.dist v₀ (g • v₀) := Complex.ofReal_re _
    rw [hre]
    exact hrF g hg
  obtain ⟨ε, a, hε, hlower⟩ :=
    Subgroup.IsKazhdanPair.exists_finsupp_lt_sum_norm_mul_of_posSemidef hK hδ hφ hφ1 hF_re
  let K : ℕ := a.support.sup fun k ↦ T.dist v₀ (k • v₀)
  let C : ℝ := ∑ k ∈ a.support, ‖a k‖
  have hpow_lim : Tendsto (fun N : ℕ ↦ C * r ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp hpow_lim).2 ε hε).exists
  refine GTree.isEllipticSubgroup_top_of_bdd_orbit T (v₀ := v₀) ⟨K + N₀, fun g ↦ ?_⟩
  by_contra hgt
  have hge : K + N₀ ≤ T.dist v₀ (g • v₀) := by omega
  have hterm_le : ∀ k ∈ a.support,
      ‖a k‖ * ‖φ (k⁻¹ * g)‖ ≤ ‖a k‖ * r ^ N₀ := fun k hk ↦ by
    have hk_le : T.dist v₀ (k • v₀) ≤ K :=
      Finset.le_sup (f := fun k ↦ T.dist v₀ (k • v₀)) hk
    have htri : T.dist v₀ (g • v₀) ≤ T.dist v₀ (k • v₀) + T.dist (k • v₀) (g • v₀) :=
      T.dist_triangle (T.nonempty_path v₀ (k • v₀)) (T.nonempty_path (k • v₀) (g • v₀))
    have hdist_eq : T.dist v₀ ((k⁻¹ * g) • v₀) = T.dist (k • v₀) (g • v₀) := by
      calc
        T.dist v₀ ((k⁻¹ * g) • v₀) = T.dist (k • v₀) (k • ((k⁻¹ * g) • v₀)) :=
          (T.dist_smul k v₀ _).symm
        _ = T.dist (k • v₀) (g • v₀) := by rw [← mul_smul, mul_inv_cancel_left]
    have hN_le : N₀ ≤ T.dist v₀ ((k⁻¹ * g) • v₀) := by omega
    have hφ_norm : ‖φ (k⁻¹ * g)‖ = r ^ T.dist v₀ ((k⁻¹ * g) • v₀) := by
      simp only [φ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0.le _)]
    rw [hφ_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hN_le) (norm_nonneg _)
  have hsum_le : ∑ k ∈ a.support, ‖a k‖ * ‖φ (k⁻¹ * g)‖ ≤ C * r ^ N₀ := by
    calc
      ∑ k ∈ a.support, ‖a k‖ * ‖φ (k⁻¹ * g)‖ ≤ ∑ k ∈ a.support, ‖a k‖ * r ^ N₀ :=
        Finset.sum_le_sum hterm_le
      _ = C * r ^ N₀ := (Finset.sum_mul a.support (fun k ↦ ‖a k‖) (r ^ N₀)).symm
  linarith [hlower g]

/-- Explicit fixed-vertex formulation of Watatani's theorem for
`(⊤ : Subgroup G).RelativePropertyT.{v}`. -/
theorem exists_fixed_vertex_gtree {G : Type v} [Group G]
    (hT : (⊤ : Subgroup G).RelativePropertyT.{v}) (T : TauCeti.GTree.{u₁, u₂} G) :
    ∃ x : T.V, ∀ g : G, g • x = x := by
  obtain ⟨x, hx⟩ := T.isEllipticSubgroup_iff_forall.mp
    (Subgroup.RelativePropertyT.isEllipticSubgroup_top_gtree hT T)
  exact ⟨x, fun g ↦ hx g (Subgroup.mem_top g)⟩

/-- **Watatani's Theorem across arbitrary Hilbert-space universes for countable groups.** Every
countable discrete group `G : Type v` satisfying `(⊤ : Subgroup G).RelativePropertyT.{u}` in an
arbitrary Hilbert-space universe `u` fixes a vertex in every Serre `G`-tree
`T : TauCeti.GTree.{u₁, u₂} G`. -/
theorem isEllipticSubgroup_top_gtree_of_countable {G : Type v} [Group G] [Countable G]
    (hT : (⊤ : Subgroup G).RelativePropertyT.{u}) (T : TauCeti.GTree.{u₁, u₂} G) :
    T.IsEllipticSubgroup ⊤ := by
  let e := countableULiftMulEquiv.{u} G
  have hT' : (⊤ : Subgroup (CountableULiftCopy.{u} G)).RelativePropertyT.{u} :=
    (MulEquiv.relativePropertyT_top_iff.{u} e).mp hT
  let T' : TauCeti.GTree.{u₁, u₂} (CountableULiftCopy.{u} G) := T.comap e.symm.toMonoidHom
  obtain ⟨x, hx⟩ := Subgroup.RelativePropertyT.exists_fixed_vertex_gtree hT' T'
  refine T.isEllipticSubgroup_iff_forall.mpr ⟨T.ofComapV e.symm.toMonoidHom x, fun g _ ↦ ?_⟩
  have hfix := hx (e g)
  rw [T.comap_smul_vertex, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at hfix
  exact hfix

/-- Explicit fixed-vertex formulation of Watatani's theorem for countable discrete groups across
arbitrary Hilbert-space universes. -/
theorem exists_fixed_vertex_gtree_of_countable {G : Type v} [Group G] [Countable G]
    (hT : (⊤ : Subgroup G).RelativePropertyT.{u}) (T : TauCeti.GTree.{u₁, u₂} G) :
    ∃ x : T.V, ∀ g : G, g • x = x := by
  obtain ⟨x, hx⟩ :=
    T.isEllipticSubgroup_iff_forall.mp
      (Subgroup.RelativePropertyT.isEllipticSubgroup_top_gtree_of_countable hT T)
  exact ⟨x, fun g ↦ hx g (Subgroup.mem_top g)⟩

end Watatani

end Subgroup.RelativePropertyT

/-! ### Bass–Serre splitting obstructions and concrete separation witnesses -/

section SplittingObstructions

universe u u₁ u₂ v

/-- No nontrivial amalgamated free product `A ∗_C B` (with `f.range ≠ ⊤` and `g.range ≠ ⊤`) has
Kazhdan's property `(T)` in the universe of `A ∗_C B`. -/
theorem Monoid.PushoutI.not_relativePropertyT_top_of_ne_top
    {A B : Type u₁} {C : Type u₂} [Group A] [Group B] [Group C]
    {f : C →* A} {g : C →* B} {hf : Function.Injective f} {hg : Function.Injective g}
    (hf_ne : f.range ≠ ⊤) (hg_ne : g.range ≠ ⊤) :
    ¬ (⊤ : Subgroup (Monoid.PushoutI
        (TauCeti.GraphOfGroups.segmentMaps f g hf hg))).RelativePropertyT.{max u₁ u₂} :=
  fun hT ↦
    _root_.Monoid.PushoutI.not_isEllipticSubgroup_top_bassSerreGTree_of_ne_top hf_ne hg_ne
      (Subgroup.RelativePropertyT.isEllipticSubgroup_top_gtree hT
        (_root_.Monoid.PushoutI.bassSerreGTree f g hf hg))

private theorem countable_pushoutI_segmentMaps
    {A B : Type u₁} {C : Type u₂} [Group A] [Group B] [Group C] [Countable A] [Countable B]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g) :
    Countable (Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg)) := by
  let φ := TauCeti.GraphOfGroups.segmentMaps f g hf hg
  have : Countable TauCeti.SerreGraph.segment.V := Countable.of_equiv Bool (Equiv.refl Bool)
  have : ∀ b : TauCeti.SerreGraph.segment.V,
      Countable ((TauCeti.GraphOfGroups.segment f g hf hg).vertexGroup b) :=
    Bool.rec (motive := fun b : TauCeti.SerreGraph.segment.V ↦
        Countable ((TauCeti.GraphOfGroups.segment f g hf hg).vertexGroup b))
      ‹Countable A› ‹Countable B›
  let L := Σ b : TauCeti.SerreGraph.segment.V,
    (TauCeti.GraphOfGroups.segment f g hf hg).vertexGroup b
  let evalLetter : L → Monoid.PushoutI φ := fun x ↦ _root_.Monoid.PushoutI.of (φ := φ) x.1 x.2
  let evalWord : List L → Monoid.PushoutI φ := fun l ↦ (l.map evalLetter).prod
  let v₀ : TauCeti.SerreGraph.segment.V := false
  have hsurj : Function.Surjective evalWord := fun x ↦
    _root_.Monoid.PushoutI.induction_on (motive := fun z ↦ ∃ l, evalWord l = z) x
      (fun b m ↦ ⟨[⟨b, m⟩], by simp [evalWord, evalLetter]⟩)
      (fun c ↦ ⟨[⟨v₀, φ v₀ c⟩], by
        simp only [evalWord, evalLetter, List.map_singleton, List.prod_singleton]
        exact _root_.Monoid.PushoutI.of_apply_eq_base φ v₀ c⟩)
      (fun _ _ ⟨lx, hlx⟩ ⟨ly, hly⟩ ↦
        ⟨lx ++ ly, by simp [evalWord, List.map_append, List.prod_append, hlx, hly]⟩)
  exact hsurj.countable

/-- No nontrivial amalgamated free product `A ∗_C B` of countable groups `A` and `B` has Kazhdan's
property `(T)` in any Hilbert-space universe `u`. -/
theorem Monoid.PushoutI.not_relativePropertyT_top_of_ne_top_of_countable
    {A B : Type u₁} {C : Type u₂} [Group A] [Group B] [Group C]
    [Countable A] [Countable B]
    {f : C →* A} {g : C →* B} {hf : Function.Injective f} {hg : Function.Injective g}
    (hf_ne : f.range ≠ ⊤) (hg_ne : g.range ≠ ⊤) :
    ¬ (⊤ : Subgroup
        (Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg))).RelativePropertyT.{u} :=
  fun hT ↦ by
    have : Countable (Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg)) :=
      countable_pushoutI_segmentMaps f g hf hg
    exact _root_.Monoid.PushoutI.not_isEllipticSubgroup_top_bassSerreGTree_of_ne_top hf_ne hg_ne
      (Subgroup.RelativePropertyT.isEllipticSubgroup_top_gtree_of_countable hT
        (_root_.Monoid.PushoutI.bassSerreGTree f g hf hg))

/-- No HNN extension `HNNExtension B H₁ H₂ φ` has Kazhdan's property `(T)` in any Hilbert-space
universe `u`. -/
theorem HNNExtension.not_relativePropertyT_top {B : Type v} [Group B] {H₁ H₂ : Subgroup B}
    (φ : H₁ ≃* H₂) : ¬ (⊤ : Subgroup (HNNExtension B H₁ H₂ φ)).RelativePropertyT.{u} :=
  fun hT ↦ by
    let f : HNNExtension B H₁ H₂ φ →* Multiplicative ℤ :=
      _root_.HNNExtension.lift 1 (Multiplicative.ofAdd (1 : ℤ)) (fun _ ↦ by simp)
    have hf : Function.Surjective f := fun m ↦
      ⟨_root_.HNNExtension.t ^ Multiplicative.toAdd m, by
        simp only [f, map_zpow, _root_.HNNExtension.lift_t, ← ofAdd_zsmul, smul_eq_mul, mul_one,
          ofAdd_toAdd]⟩
    exact _root_.Subgroup.not_relativePropertyT_top_multiplicative_int.{u}
      (Subgroup.RelativePropertyT.top_of_surjective hT hf)

/-- No free group on a nonempty generating type `α` has Kazhdan's property `(T)` in any
Hilbert-space universe `u`. -/
theorem FreeGroup.not_relativePropertyT_top {α : Type v} [Nonempty α] :
    ¬ (⊤ : Subgroup (FreeGroup α)).RelativePropertyT.{u} := fun hT ↦ by
  let a₀ : α := Classical.arbitrary α
  let f : FreeGroup α →* Multiplicative ℤ :=
    _root_.FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hf0 : f (_root_.FreeGroup.of a₀) = Multiplicative.ofAdd (1 : ℤ) := by simp [f]
  have hf : Function.Surjective f := fun m ↦
    ⟨_root_.FreeGroup.of a₀ ^ Multiplicative.toAdd m, by
      simp only [map_zpow, hf0, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  exact _root_.Subgroup.not_relativePropertyT_top_multiplicative_int.{u}
    (Subgroup.RelativePropertyT.top_of_surjective hT hf)

/-- Hypothesis-sharpness counterpart to `PaperLib.FreeGroup.not_relativePropertyT_top`: the free
group on an empty type is finite and therefore satisfies Kazhdan's property `(T)` in every
universe. -/
theorem FreeGroup.relativePropertyT_top_of_isEmpty {α : Type v} [IsEmpty α] :
    (⊤ : Subgroup (FreeGroup α)).RelativePropertyT.{u} := by
  have h1 : ∀ x : FreeGroup α, x = 1 := fun x ↦ by
    induction x using _root_.FreeGroup.induction_on with
    | one => rfl
    | of a => exact isEmptyElim a
    | inv_of a _ => exact isEmptyElim a
    | mul _ _ hx hy => rw [hx, hy, mul_one]
  have : Subsingleton (FreeGroup α) := ⟨fun x y ↦ (h1 x).trans (h1 y).symm⟩
  exact _root_.Subgroup.relativePropertyT_top_of_finite

/-- A free group `FreeGroup α` has Kazhdan's property `(T)` in universe `u` if and only if `α` is
empty. -/
theorem FreeGroup.relativePropertyT_top_iff_isEmpty {α : Type v} :
    (⊤ : Subgroup (FreeGroup α)).RelativePropertyT.{u} ↔ IsEmpty α := by
  rcases isEmpty_or_nonempty α with h | h
  · exact ⟨fun _ ↦ h, fun _ ↦ FreeGroup.relativePropertyT_top_of_isEmpty⟩
  · exact ⟨fun hT ↦ False.elim (FreeGroup.not_relativePropertyT_top hT),
      fun he ↦ False.elim (he.false h.some)⟩

/-- **Torsion-generated amalgam separation witness.** For `A = Multiplicative (ZMod 2)` and
`B = Multiplicative (ZMod 3)`, both `A` and `B` satisfy Kazhdan's property `(T)` in every universe
and every group homomorphism `(A ∗ B) →* Multiplicative ℤ` is trivial, yet `A ∗ B` fails to satisfy
Kazhdan's property `(T)` in every Hilbert-space universe `u`. -/
theorem Group.not_relativePropertyT_top_pushout_zmod_two_three :
    let A := Multiplicative (ZMod 2)
    let B := Multiplicative (ZMod 3)
    let f : PUnit.{1} →* A := 1
    let g : PUnit.{1} →* B := 1
    have hf : Function.Injective f := Function.injective_of_subsingleton _
    have hg : Function.Injective g := Function.injective_of_subsingleton _
    let P := Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg)
    (⊤ : Subgroup A).RelativePropertyT.{u} ∧ (⊤ : Subgroup B).RelativePropertyT.{u} ∧
      (∀ ψ : P →* Multiplicative ℤ, ψ = 1) ∧ ¬ (⊤ : Subgroup P).RelativePropertyT.{u} := by
  intro A B f g hf hg P
  have hf_ne : f.range ≠ ⊤ := fun htop ↦ by
    obtain ⟨⟨⟩, hu⟩ : Multiplicative.ofAdd (1 : ZMod 2) ∈ f.range :=
      htop.symm ▸ Subgroup.mem_top _
    exact one_ne_zero (Multiplicative.toAdd.congr_arg hu.symm : (1 : ZMod 2) = 0)
  have hg_ne : g.range ≠ ⊤ := fun htop ↦ by
    obtain ⟨⟨⟩, hu⟩ : Multiplicative.ofAdd (1 : ZMod 3) ∈ g.range :=
      htop.symm ▸ Subgroup.mem_top _
    exact one_ne_zero (Multiplicative.toAdd.congr_arg hu.symm : (1 : ZMod 3) = 0)
  refine ⟨_root_.Subgroup.relativePropertyT_top_of_finite,
    _root_.Subgroup.relativePropertyT_top_of_finite,
    fun ψ ↦ ?_,
    Monoid.PushoutI.not_relativePropertyT_top_of_ne_top_of_countable hf_ne hg_ne⟩
  have hpow_one {z : Multiplicative ℤ} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1) : z = 1 := by
    have hadd : (n : ℤ) * Multiplicative.toAdd z = 0 := by
      simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hz
    exact Multiplicative.toAdd.injective
      (by simpa using (mul_eq_zero.mp hadd).resolve_left (Nat.cast_ne_zero.mpr hn))
  have hfin_hom {M : Type} [Group M] [Fintype M] (θ : M →* Multiplicative ℤ) (m : M) :
      θ m = 1 :=
    hpow_one (Fintype.card_ne_zero (α := M)) (by rw [← map_pow, pow_card_eq_one, map_one])
  have hfinV : ∀ b : TauCeti.SerreGraph.segment.V,
      Fintype ((TauCeti.GraphOfGroups.segment f g hf hg).vertexGroup b) :=
    Bool.rec (motive := fun b : TauCeti.SerreGraph.segment.V ↦
        Fintype ((TauCeti.GraphOfGroups.segment f g hf hg).vertexGroup b))
      (inferInstance : Fintype A) (inferInstance : Fintype B)
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.one_apply]
  exact _root_.Monoid.PushoutI.induction_on (motive := fun z ↦ ψ z = 1) x
    (fun b m ↦ by
      have : Fintype ((TauCeti.GraphOfGroups.segment f g hf hg).vertexGroup b) := hfinV b
      exact hfin_hom
        (ψ.comp (_root_.Monoid.PushoutI.of (φ := TauCeti.GraphOfGroups.segmentMaps f g hf hg) b))
        m)
    (fun c ↦ by
      have hc : c = 1 := Subsingleton.elim c 1
      rw [hc, map_one, map_one])
    (fun y z hy hz ↦ by rw [map_mul, hy, hz, mul_one])

end SplittingObstructions

end PaperLib

end
