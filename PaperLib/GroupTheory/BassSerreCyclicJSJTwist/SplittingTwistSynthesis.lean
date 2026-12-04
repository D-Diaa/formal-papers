module

public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.CyclicDehnTwist

import Mathlib.Tactic.Group

/-!
# Normal-Word Hyperbolicity and Reconstructed Levitt Dehn Twists

This module develops two Bass–Serre and outer-automorphism synthesis results:

1. **Normal Words vs. Elliptic–Hyperbolic Dynamics** (`PaperLib.GraphOfGroups`): characterizes
   elliptic elements on `𝔸.treeBassSerreGTree T a` as conjugates of vertex-group elements, proves
   that every positive-length cyclically reduced closed alternating path acts hyperbolically on
   `𝔸.treeBassSerreGTree T a`, and combines conjugacy reduction with the elliptic/hyperbolic
   dichotomy.
2. **Reconstructed Bass–Serre Twist Subgroups** (`PaperLib.GTree.Lifting`): transports Levitt's
   `centralizerTwistSubgroup` and `centralizerOuterTwistSubgroup` across Bass–Serre reconstruction
   `L.treeπ₁Equiv : π₁Tree L.quotientGraphOfGroups L.tree.darts ≃* G` into `MulAut G` and
   `MulAut.OutAut G`, proving preservation of the full vertex-stabilizer family of `T` up to
   conjugation, virtual abelianity, and finiteness criteria for finite quotients.
-/

universe u v w x

/-! ### Section 1: Normal Words and Elliptic–Hyperbolic Dynamics on Bass–Serre Trees -/

namespace PaperLib.GraphOfGroups

open TauCeti TauCeti.SerreGraph TauCeti.GraphOfGroups TauCeti.GTree

section NormalWordAxesSynthesis

variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

/-- An element `x : π₁Tree 𝔸 T.darts` acts elliptically on `𝔸.treeBassSerreGTree T a` if and
only if it is conjugate in `π₁Tree 𝔸 T.darts` to a vertex-group element `π₁Tree.of T.darts v g`. -/
public theorem treeBassSerreGTree_isElliptic_iff_isConj_of (T : Γ.SpanningTree) (a : Γ.V)
    (x : π₁Tree 𝔸 T.darts) :
    (𝔸.treeBassSerreGTree T a).IsElliptic x ↔
      ∃ (v : Γ.V) (g : 𝔸.vertexGroup v), IsConj (π₁Tree.of T.darts v g) x := by
  constructor
  · intro hx
    rw [isElliptic_iff] at hx
    obtain ⟨y, hy⟩ := hx
    induction y using 𝔸.bassSerreTree_vertex_induction_on a with | h p =>
    rw [← 𝔸.treeVertexMk_def T a p] at hy
    have hmem : x ∈ MulAction.stabilizer (π₁Tree 𝔸 T.darts) (𝔸.treeVertexMk T a p) := hy
    rw [𝔸.stabilizer_treeVertexMk T a p] at hmem
    rcases hmem with ⟨_, ⟨g, rfl⟩, hgx⟩
    refine ⟨_, g, isConj_iff.mpr ⟨p.toπ₁Tree T.darts, ?_⟩⟩
    simpa [MulAut.conj_apply] using hgx
  · rintro ⟨v, g, hconj⟩
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    rw [isElliptic_iff]
    refine ⟨c • 𝔸.treeBaseVertex T a v, ?_⟩
    have hfix : π₁Tree.of (𝔸 := 𝔸) T.darts v g • 𝔸.treeBaseVertex T a v =
        𝔸.treeBaseVertex T a v :=
      (MulAction.mem_stabilizer_iff).mp (by
        rw [𝔸.stabilizer_treeBaseVertex T a v]
        exact ⟨g, rfl⟩)
    rw [mul_smul, mul_smul, inv_smul_smul, hfix]

/-- Every positive-length cyclically reduced closed alternating path `p` evaluates in
`π₁Tree 𝔸 T.darts` to a hyperbolic element on `𝔸.treeBassSerreGTree T a`. -/
public theorem AlternatingPath.IsCyclicallyReduced.isHyperbolic_treeBassSerreGTree
    (T : Γ.SpanningTree) (a : Γ.V) {b : Γ.V} {p : 𝔸.AlternatingPath b b}
    (hp : p.IsCyclicallyReduced) (hp0 : 0 < p.length) :
    (𝔸.treeBassSerreGTree T a).IsHyperbolic (p.toPath.toπ₁Tree T.darts) := by
  rw [isHyperbolic_iff]
  intro y hy
  have hell : (𝔸.treeBassSerreGTree T a).IsElliptic (p.toPath.toπ₁Tree T.darts) :=
    isElliptic_iff.mpr ⟨y, hy⟩
  obtain ⟨v, g, hconj⟩ := (treeBassSerreGTree_isElliptic_iff_isConj_of 𝔸 T a _).mp hell
  exact hp.not_isConj_of T hp0 v g hconj

/-- **Normal-Word Elliptic–Hyperbolic Dichotomy**: every element `x : π₁Tree 𝔸 T.darts` either acts
elliptically on `𝔸.treeBassSerreGTree T a` (and is conjugate to a vertex-group element) or is
conjugate to a positive-length cyclically reduced closed alternating path and acts hyperbolically
with infinite order. -/
public theorem π₁Tree.isElliptic_or_exists_cyclicallyReduced_isHyperbolic
    (T : Γ.SpanningTree) (a : Γ.V) (x : π₁Tree 𝔸 T.darts) :
    ((𝔸.treeBassSerreGTree T a).IsElliptic x ∧
        ∃ (v : Γ.V) (g : 𝔸.vertexGroup v), IsConj (π₁Tree.of T.darts v g) x) ∨
      ((𝔸.treeBassSerreGTree T a).IsHyperbolic x ∧ ¬ IsOfFinOrder x ∧
        ∃ (b : Γ.V) (q : 𝔸.AlternatingPath b b) (c : π₁Tree 𝔸 T.darts),
          q.IsCyclicallyReduced ∧ 0 < q.length ∧ x = c * q.toPath.toπ₁Tree T.darts * c⁻¹) := by
  obtain ⟨b, q, c, hq, hxc⟩ := π₁Tree.exists_isCyclicallyReduced_conj T x
  rcases Nat.eq_zero_or_pos q.length with h0 | hpos
  · cases q with
    | single g =>
      have hxconj : IsConj (π₁Tree.of (𝔸 := 𝔸) T.darts b g) x :=
        isConj_iff.mpr ⟨c, by
          simpa [AlternatingPath.toPath_single, Path.toπ₁Tree_ofVertex] using hxc.symm⟩
      exact Or.inl ⟨(treeBassSerreGTree_isElliptic_iff_isConj_of 𝔸 T a x).mpr ⟨b, g, hxconj⟩,
        b, g, hxconj⟩
    | cons _ _ _ =>
      simp only [AlternatingPath.length_cons] at h0
      omega
  · have hhyp_q : (𝔸.treeBassSerreGTree T a).IsHyperbolic (q.toPath.toπ₁Tree T.darts) :=
      AlternatingPath.IsCyclicallyReduced.isHyperbolic_treeBassSerreGTree 𝔸 T a hq hpos
    have hhyp_x : (𝔸.treeBassSerreGTree T a).IsHyperbolic x := by
      rw [hxc, isHyperbolic_conj_iff]
      exact hhyp_q
    have hinf_x : ¬ IsOfFinOrder x := by
      intro hfin
      apply hq.not_isOfFinOrder_toπ₁Tree T hpos
      have hq_eq : MulAut.conj c⁻¹ x = q.toPath.toπ₁Tree T.darts := by
        rw [MulAut.conj_apply, hxc]
        group
      rw [← hq_eq]
      exact ((MulAut.conj c⁻¹).toMonoidHom).isOfFinOrder hfin
    exact Or.inr ⟨hhyp_x, hinf_x, b, q, c, hq, hpos, hxc⟩

-- Non-vacuity check: on the loop graph of groups over `Multiplicative ℤ` with trivial edge group,
-- a positive-length cyclically reduced loop acts hyperbolically with infinite order on its
-- universal Bass–Serre tree.
example :
    ∃ (𝔸 : GraphOfGroups.{0, 0, 0, 0} (SerreGraph.rose Unit))
      (T : (SerreGraph.rose Unit).SpanningTree) (a : (SerreGraph.rose Unit).V)
      (p : 𝔸.AlternatingPath a a),
      Function.Injective (π₁Tree.of (𝔸 := 𝔸) T.darts a) ∧
        0 < p.length ∧ p.IsCyclicallyReduced ∧
        (𝔸.treeBassSerreGTree T a).IsHyperbolic (p.toPath.toπ₁Tree T.darts) ∧
        ¬ IsOfFinOrder (p.toPath.toπ₁Tree T.darts) := by
  obtain ⟨𝔸, T, a, p, hinj, hpos, hcyc, -, hinf, -⟩ :=
    π₁Tree.exists_nontrivial_normalWord_witness
  exact ⟨𝔸, T, a, p, hinj, hpos, hcyc,
    AlternatingPath.IsCyclicallyReduced.isHyperbolic_treeBassSerreGTree 𝔸 T a hcyc hpos, hinf⟩

end NormalWordAxesSynthesis

/-! ### Section 2: Reconstructed Bass–Serre Twist Subgroups in `Aut(G)` and `Out(G)` -/

section CentralizerTwistFamily

variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

/-- Every element of `centralizerTwistSubgroup 𝔸 T v₀` preserves the family of vertex-group images
in `π₁Tree 𝔸 T.darts` up to conjugation. -/
public theorem centralizerTwistSubgroup_le_subgroupFamilyStabilizer
    (T : Γ.SpanningTree) (v₀ : Γ.V) :
    centralizerTwistSubgroup 𝔸 T v₀ ≤
      MulAut.subgroupFamilyStabilizer (Set.range fun v : Γ.V ↦ (π₁Tree.of T.darts v).range) := by
  rw [centralizerTwistSubgroup_def]
  refine iSup_le fun g _ ⟨z, hz⟩ ↦ ?_
  rw [← hz, MulAut.mem_subgroupFamilyStabilizer_iff, edgeDehnTwistHom_apply]
  exact edgeDehnTwist_preservesSubgroupFamily 𝔸 T v₀ g z

/-- Every element of `centralizerOuterTwistSubgroup 𝔸 T v₀` lies in
`MulAut.OutAut.subgroupFamilyStabilizer` for the vertex-group images in `π₁Tree 𝔸 T.darts`. -/
public theorem centralizerOuterTwistSubgroup_le_subgroupFamilyStabilizer
    (T : Γ.SpanningTree) (v₀ : Γ.V) :
    centralizerOuterTwistSubgroup 𝔸 T v₀ ≤
      MulAut.OutAut.subgroupFamilyStabilizer
        (Set.range fun v : Γ.V ↦ (π₁Tree.of T.darts v).range) := by
  rw [centralizerOuterTwistSubgroup_def, MulAut.OutAut.subgroupFamilyStabilizer_def]
  exact Subgroup.map_mono (centralizerTwistSubgroup_le_subgroupFamilyStabilizer 𝔸 T v₀)

end CentralizerTwistFamily

end PaperLib.GraphOfGroups

namespace PaperLib.GTree.Lifting

open TauCeti TauCeti.SerreGraph TauCeti.GraphOfGroups TauCeti.GTree

variable {G : Type w} [Group G] {T : GTree.{u, v} G} (L : T.Lifting)

private theorem preservesSubgroupFamily_of_conj_cover {ℬ₀ ℬ₁ : Set (Subgroup G)}
    (hsub : ℬ₀ ⊆ ℬ₁)
    (hcover : ∀ B ∈ ℬ₁, ∃ B₀ ∈ ℬ₀, ∃ g : G,
      B₀.map (MulAut.conj g).toMonoidHom = B)
    {Φ : MulAut G} (hΦ : MulAut.PreservesSubgroupFamily ℬ₀ Φ) :
    MulAut.PreservesSubgroupFamily ℬ₁ Φ := by
  rw [MulAut.preservesSubgroupFamily_iff] at hΦ ⊢
  have hstep : ∀ (Ψ : MulAut G),
      (∀ B ∈ ℬ₀, ∃ B' ∈ ℬ₀, ∃ h : G, (B.map Ψ.toMonoidHom).map (MulAut.conj h).toMonoidHom = B') →
      ∀ B ∈ ℬ₁, ∃ B' ∈ ℬ₁, ∃ h : G,
        (B.map Ψ.toMonoidHom).map (MulAut.conj h).toMonoidHom = B' := by
    intro Ψ hΨ B hB
    obtain ⟨B₀, hB₀, g, rfl⟩ := hcover B hB
    obtain ⟨B₀', hB₀', h, hh⟩ := hΨ B₀ hB₀
    refine ⟨B₀', hsub hB₀', h * (Ψ g)⁻¹, ?_⟩
    ext x
    rw [← hh]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨Ψ b, ⟨b, hb, rfl⟩, ?_⟩
      simp only [map_mul, map_inv]
      group
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨Ψ (g * b * g⁻¹), ⟨g * b * g⁻¹, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
      simp only [map_mul, map_inv]
      group
  exact ⟨hstep Φ hΦ.1, hstep Φ⁻¹ hΦ.2⟩

/-- **Reconstructed Levitt Twist Subgroup** in `MulAut G` induced from
`centralizerTwistSubgroup L.quotientGraphOfGroups L.tree v₀` across `L.treeπ₁Equiv`. -/
public noncomputable def reconstructedTwistSubgroup (v₀ : T.quotient.V) : Subgroup (MulAut G) :=
  (centralizerTwistSubgroup L.quotientGraphOfGroups L.tree v₀).map
    (MulAut.congr L.treeπ₁Equiv).toMonoidHom

/-- Membership characterization for `reconstructedTwistSubgroup`. -/
public theorem mem_reconstructedTwistSubgroup_iff (v₀ : T.quotient.V) (Φ : MulAut G) :
    Φ ∈ reconstructedTwistSubgroup L v₀ ↔
      ∃ Ψ ∈ centralizerTwistSubgroup L.quotientGraphOfGroups L.tree v₀,
        MulAut.congr L.treeπ₁Equiv Ψ = Φ :=
  Iff.rfl

/-- **Reconstructed Levitt Outer Twist Subgroup** in `MulAut.OutAut G` induced from
`centralizerOuterTwistSubgroup L.quotientGraphOfGroups L.tree v₀` across `L.treeπ₁Equiv`. -/
public noncomputable def reconstructedOuterTwistSubgroup (v₀ : T.quotient.V) :
    Subgroup (MulAut.OutAut G) :=
  (centralizerOuterTwistSubgroup L.quotientGraphOfGroups L.tree v₀).map
    (MulAut.OutAut.congrOfMulEquiv L.treeπ₁Equiv).toMonoidHom

/-- Membership characterization for `reconstructedOuterTwistSubgroup`. -/
public theorem mem_reconstructedOuterTwistSubgroup_iff (v₀ : T.quotient.V)
    (x : MulAut.OutAut G) :
    x ∈ reconstructedOuterTwistSubgroup L v₀ ↔
      ∃ y ∈ centralizerOuterTwistSubgroup L.quotientGraphOfGroups L.tree v₀,
        MulAut.OutAut.congrOfMulEquiv L.treeπ₁Equiv y = x :=
  Iff.rfl

private theorem map_treeπ₁Equiv_range_of (b : T.quotient.V) :
    (π₁Tree.of (𝔸 := L.quotientGraphOfGroups) L.tree.darts b).range.map
        L.treeπ₁Equiv.toMonoidHom =
      MulAction.stabilizer G (L.vertex b) := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    rw [L.treeπ₁Equiv_of]
    exact h.2
  · intro hg
    exact ⟨π₁Tree.of L.tree.darts b ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, L.treeπ₁Equiv_of b ⟨g, hg⟩⟩

private theorem stabilizer_range_image_eq :
    Subgroup.map L.treeπ₁Equiv.toMonoidHom ''
        (Set.range fun b : T.quotient.V ↦
          (π₁Tree.of (𝔸 := L.quotientGraphOfGroups) L.tree.darts b).range) =
      (Set.range fun b : T.quotient.V ↦ MulAction.stabilizer G (L.vertex b)) := by
  ext B
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, (map_treeπ₁Equiv_range_of L b).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, map_treeπ₁Equiv_range_of L b⟩

/-- Every automorphism in `reconstructedTwistSubgroup L v₀` preserves the full family of vertex
stabilizers `{MulAction.stabilizer G v | v : T.V}` up to conjugation. -/
public theorem reconstructedTwistSubgroup_le_subgroupFamilyStabilizer (v₀ : T.quotient.V) :
    reconstructedTwistSubgroup L v₀ ≤
      MulAut.subgroupFamilyStabilizer (Set.range fun v : T.V ↦ MulAction.stabilizer G v) := by
  rintro Φ ⟨Ψ, hΨ, rfl⟩
  rw [MulAut.mem_subgroupFamilyStabilizer_iff]
  have hΨ_pres : MulAut.PreservesSubgroupFamily
      (Set.range fun b : T.quotient.V ↦
        (π₁Tree.of (𝔸 := L.quotientGraphOfGroups) L.tree.darts b).range) Ψ :=
    (MulAut.mem_subgroupFamilyStabilizer_iff _ Ψ).mp
      (PaperLib.GraphOfGroups.centralizerTwistSubgroup_le_subgroupFamilyStabilizer
        L.quotientGraphOfGroups L.tree v₀ hΨ)
  have hlift : MulAut.PreservesSubgroupFamily
      (Set.range fun b : T.quotient.V ↦ MulAction.stabilizer G (L.vertex b))
      (MulAut.congr L.treeπ₁Equiv Ψ) := by
    rw [← stabilizer_range_image_eq L]
    exact (MulEquiv.preservesSubgroupFamily_iff L.treeπ₁Equiv _ Ψ).mpr hΨ_pres
  refine preservesSubgroupFamily_of_conj_cover ?_ ?_ hlift
  · rintro _ ⟨b, rfl⟩
    exact ⟨L.vertex b, rfl⟩
  · rintro _ ⟨v, rfl⟩
    let b := T.quotientMap.mapV v
    have hproj : T.quotientMap.mapV v = T.quotientMap.mapV (L.vertex b) :=
      (L.quotientMap_vertex b).symm
    obtain ⟨g, hg⟩ := T.quotientMap_mapV_eq_iff.mp hproj.symm
    refine ⟨MulAction.stabilizer G (L.vertex b), ⟨b, rfl⟩, g, ?_⟩
    change Subgroup.map (MulAut.conj g).toMonoidHom (MulAction.stabilizer G (L.vertex b)) =
      MulAction.stabilizer G v
    rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]

/-- Every outer automorphism in `reconstructedOuterTwistSubgroup L v₀` preserves the full family
of vertex stabilizers `{MulAction.stabilizer G v | v : T.V}` up to conjugation. -/
public theorem reconstructedOuterTwistSubgroup_le_subgroupFamilyStabilizer (v₀ : T.quotient.V) :
    reconstructedOuterTwistSubgroup L v₀ ≤
      MulAut.OutAut.subgroupFamilyStabilizer
        (Set.range fun v : T.V ↦ MulAction.stabilizer G v) := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨Φ, hΦ, rfl⟩ :=
    (mem_centralizerOuterTwistSubgroup_iff L.quotientGraphOfGroups L.tree v₀ y).mp hy
  dsimp only [MulEquiv.coe_toMonoidHom]
  rw [MulAut.OutAut.congrOfMulEquiv_mk, MulAut.OutAut.mk'_mem_subgroupFamilyStabilizer_iff]
  exact (MulAut.mem_subgroupFamilyStabilizer_iff _ _).mp
    (reconstructedTwistSubgroup_le_subgroupFamilyStabilizer L v₀ ⟨Φ, hΦ, rfl⟩)

/-- **Reconstructed Levitt Virtual-Abelian Twist Theorem**: if `T.quotient.GeomEdge` is finite and
every edge-group centralizer in `L.quotientGraphOfGroups` is virtually abelian, then both
`reconstructedTwistSubgroup L v₀ ≤ Aut(G)` and `reconstructedOuterTwistSubgroup L v₀ ≤ Out(G)` are
virtually abelian. -/
public theorem isVirtuallyAbelian_reconstructedTwistSubgroup (v₀ : T.quotient.V)
    [Finite T.quotient.GeomEdge]
    (hva : ∀ g : T.quotient.GeomEdge,
      Group.IsVirtuallyAbelian
        (Subgroup.centralizer
          ((L.quotientGraphOfGroups.α (L.tree.orientDart v₀ g)).range :
            Set (L.quotientGraphOfGroups.vertexGroup
              (T.quotient.src (L.tree.orientDart v₀ g)))))) :
    Group.IsVirtuallyAbelian (reconstructedTwistSubgroup L v₀) ∧
      Group.IsVirtuallyAbelian (reconstructedOuterTwistSubgroup L v₀) := by
  have htw := isVirtuallyAbelian_centralizerTwistSubgroup L.quotientGraphOfGroups L.tree v₀ hva
  let eAut := (MulAut.congr L.treeπ₁Equiv).subgroupMap
    (centralizerTwistSubgroup L.quotientGraphOfGroups L.tree v₀)
  let eOut := (MulAut.OutAut.congrOfMulEquiv L.treeπ₁Equiv).subgroupMap
    (centralizerOuterTwistSubgroup L.quotientGraphOfGroups L.tree v₀)
  exact ⟨(MulEquiv.isVirtuallyAbelian_iff eAut).mp htw.1,
    (MulEquiv.isVirtuallyAbelian_iff eOut).mp htw.2⟩

/-- If `T.quotient.GeomEdge` is finite and every edge-group centralizer in
`L.quotientGraphOfGroups` is finite, then both `reconstructedTwistSubgroup L v₀` and
`reconstructedOuterTwistSubgroup L v₀` are finite. -/
public theorem finite_reconstructedTwistSubgroup (v₀ : T.quotient.V) [Finite T.quotient.GeomEdge]
    (hfin : ∀ g : T.quotient.GeomEdge,
      Finite
        (Subgroup.centralizer
          ((L.quotientGraphOfGroups.α (L.tree.orientDart v₀ g)).range :
            Set (L.quotientGraphOfGroups.vertexGroup
              (T.quotient.src (L.tree.orientDart v₀ g)))))) :
    Finite (reconstructedTwistSubgroup L v₀) ∧
      Finite (reconstructedOuterTwistSubgroup L v₀) := by
  have htw := finite_centralizerTwistSubgroup L.quotientGraphOfGroups L.tree v₀ hfin
  let eAut := (MulAut.congr L.treeπ₁Equiv).subgroupMap
    (centralizerTwistSubgroup L.quotientGraphOfGroups L.tree v₀)
  let eOut := (MulAut.OutAut.congrOfMulEquiv L.treeπ₁Equiv).subgroupMap
    (centralizerOuterTwistSubgroup L.quotientGraphOfGroups L.tree v₀)
  exact ⟨@Finite.of_equiv _ _ htw.1 eAut.toEquiv, @Finite.of_equiv _ _ htw.2 eOut.toEquiv⟩

end PaperLib.GTree.Lifting
