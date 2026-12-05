/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HarmonicCover.Defs
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.FrameMatroid.Defs

import all PaperLib.Combinatorics.Graph.CycleMatroid
import TauCeti.Combinatorics.Graph.Isomorphism

/-!
# Degree-One Harmonic Isomorphisms and Contraction of Harmonic Covers

Degree-one harmonic morphism isomorphisms and edge contraction of Serre graphs, harmonic
morphisms, and harmonic $G$-covers (`TauCeti.SerreGraph`):

1. **Degree-one harmonic morphisms (`section DegOneIso`)**:
   `PaperLib.HarmonicCover.Hom.IsHarmonic.toIsoOfGlobalDegOne`,
   `PaperLib.HarmonicCover.Hom.IsHarmonic.deg_eq_one_of_globalDegOne`,
   `PaperLib.HarmonicCover.Hom.IsHarmonic.isFreeHarmonic_of_globalDegOne`,
   and `PaperLib.HarmonicCover.IsHarmonicCover.toIsoOfCardOne`.
2. **Edge contraction (`section ContractEdges`)**:
   `PaperLib.HarmonicCover.contractEdges`, `PaperLib.HarmonicCover.contractEdgesProj`,
   `PaperLib.HarmonicCover.contractEdgesEdgeEquiv`,
   `PaperLib.HarmonicCover.contractEdgesToGraphIso`,
   `PaperLib.HarmonicCover.instFiniteContractEdgesV`,
   `PaperLib.HarmonicCover.instFiniteContractEdgesE`,
   `PaperLib.HarmonicCover.Connected.contractEdges`,
   `PaperLib.HarmonicCover.contractEdges_singleton_loop_genus`,
   and `PaperLib.HarmonicCover.contractEdges_singleton_nonloop_genus`.
3. **Harmonic morphism contraction (`section HomContract`)**:
   `PaperLib.HarmonicCover.Hom.contract`, `PaperLib.HarmonicCover.Hom.contractDeg`,
   `PaperLib.HarmonicCover.Hom.IsHarmonic.contractDeg_eq_sum_fiber`,
   `PaperLib.HarmonicCover.Hom.IsHarmonic.exists_mem_fiber_of_reachable_restrict`,
   `PaperLib.HarmonicCover.Hom.IsHarmonic.contractDeg_eq_card_edge_fiber`,
   `PaperLib.HarmonicCover.Hom.IsHarmonic.contract`, and
   `PaperLib.HarmonicCover.Hom.IsHarmonic.contract_globalDeg`.
4. **Harmonic $G$-cover contraction (`section CoverContract`)**:
   `PaperLib.HarmonicCover.contractCoverAction`,
   `PaperLib.HarmonicCover.IsHarmonicCover.contract`,
   `PaperLib.HarmonicCover.mem_vertexStabilizer_contractCoverAction_iff`, and
   `PaperLib.HarmonicCover.vertexStabilizer_le_vertexStabilizer_contractCoverAction`.
5. **Lollipop graph witness (`section Witnesses`)**:
   `PaperLib.HarmonicCover.lollipopTwo`, `PaperLib.HarmonicCover.lollipopTwo_connected`,
   `PaperLib.HarmonicCover.lollipopGain`, and
   `PaperLib.HarmonicCover.isGainAssignment_lollipopGain`.

## Main definitions

* `PaperLib.HarmonicCover.Hom.IsHarmonic.toIsoOfGlobalDegOne`,
  `PaperLib.HarmonicCover.IsHarmonicCover.toIsoOfCardOne`.
* `PaperLib.HarmonicCover.contractEdges`, `PaperLib.HarmonicCover.contractEdgesProj`,
  `PaperLib.HarmonicCover.contractEdgesEdgeEquiv`,
  `PaperLib.HarmonicCover.contractEdgesToGraphIso`.
* `PaperLib.HarmonicCover.Hom.contract`, `PaperLib.HarmonicCover.Hom.contractDeg`,
  `PaperLib.HarmonicCover.contractCoverAction`.
* `PaperLib.HarmonicCover.lollipopTwo`, `PaperLib.HarmonicCover.lollipopGain`.

## Main results

* `PaperLib.HarmonicCover.Hom.IsHarmonic.deg_eq_one_of_globalDegOne`,
  `PaperLib.HarmonicCover.Hom.IsHarmonic.isFreeHarmonic_of_globalDegOne`.
* `PaperLib.HarmonicCover.Connected.contractEdges`,
  `PaperLib.HarmonicCover.contractEdges_singleton_loop_genus`,
  `PaperLib.HarmonicCover.contractEdges_singleton_nonloop_genus`.
* `PaperLib.HarmonicCover.Hom.IsHarmonic.contractDeg_eq_sum_fiber`,
  `PaperLib.HarmonicCover.Hom.IsHarmonic.exists_mem_fiber_of_reachable_restrict`,
  `PaperLib.HarmonicCover.Hom.IsHarmonic.contractDeg_eq_card_edge_fiber`,
  `PaperLib.HarmonicCover.Hom.IsHarmonic.contract`,
  `PaperLib.HarmonicCover.Hom.IsHarmonic.contract_globalDeg`.
* `PaperLib.HarmonicCover.IsHarmonicCover.contract`,
  `PaperLib.HarmonicCover.mem_vertexStabilizer_contractCoverAction_iff`,
  `PaperLib.HarmonicCover.vertexStabilizer_le_vertexStabilizer_contractCoverAction`.

## References

* M. Baker and S. Norine, *Harmonic morphisms and hyperelliptic graphs*,
  Int. Math. Res. Not. IMRN (2009), 2914--2955.
* M. Baker and S. Norine, *Riemann-Roch and Abel-Jacobi theory on a finite graph*,
  Adv. Math. 215 (2007), 766--788.
* H. Urakawa, *A discrete analogue of the harmonic morphism and green kernel comparison theorems*,
  Glasgow Math. J. 42 (2000), 319--334.
* J.-P. Serre, *Trees*, Springer, 1980.
-/

public section

universe u v w x y

namespace PaperLib.HarmonicCover

open TauCeti TauCeti.SerreGraph
open Set
open scoped Graph

/-! ### Degree-one harmonic morphisms and covers of order 1 -/

section DegOneIso

variable {Γ' : SerreGraph.{u, v}} {Γ : SerreGraph.{w, x}}

/-- Every vertex has local degree `1` when all vertex-fiber degree sums equal `1`. -/
theorem Hom.IsHarmonic.deg_eq_one_of_globalDegOne [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg)
    (hdeg : ∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v') = 1) (v' : Γ'.V) :
    deg v' = 1 := by
  have hfin : {w' : Γ'.V | f.mapV w' = f.mapV v'}.Finite := Set.toFinite _
  have hle : deg v' ≤ ∑ᶠ w' ∈ {w' : Γ'.V | f.mapV w' = f.mapV v'}, deg w' := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.mpr rfl)
  rw [hdeg (f.mapV v')] at hle; have hpos := hf.pos_deg v'; omega

/-- A harmonic morphism whose vertex-fiber degree sums are identically `1` is bijective on
vertices. -/
theorem Hom.IsHarmonic.bijective_mapV_of_globalDegOne [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg)
    (hdeg : ∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v') = 1) :
    Function.Bijective f.mapV := by
  classical
  refine ⟨fun v₁' v₂' heq ↦ by_contra fun hne ↦ ?_, fun v ↦ by_contra fun hne ↦ ?_⟩
  · have hfin : {w' : Γ'.V | f.mapV w' = f.mapV v₂'}.Finite := Set.toFinite _
    have hsub : ({v₁', v₂'} : Finset Γ'.V) ⊆ hfin.toFinset := fun z hz ↦
      hfin.mem_toFinset.mpr ((Finset.mem_insert.mp hz).elim (· ▸ heq)
        fun hz2 ↦ (Finset.mem_singleton.mp hz2) ▸ rfl)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := deg) hsub fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair hne, hf.deg_eq_one_of_globalDegOne hdeg v₁',
      hf.deg_eq_one_of_globalDegOne hdeg v₂', ← finsum_mem_eq_finite_toFinset_sum _ hfin,
      hdeg (f.mapV v₂')] at hle; omega
  · have hempty : {v' : Γ'.V | f.mapV v' = v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun v' h ↦ hne ⟨v', h⟩
    have hsum := hdeg v; rw [hempty, finsum_mem_empty] at hsum; omega

/-- A harmonic morphism whose vertex-fiber degree sums are identically `1` is injective on
darts. -/
theorem Hom.IsHarmonic.injective_mapE_of_globalDegOne [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg)
    (hdeg : ∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v') = 1) :
    Function.Injective f.mapE := by
  intro e₁' e₂' he
  have hsrc : Γ'.src e₁' = Γ'.src e₂' :=
    (hf.bijective_mapV_of_globalDegOne hdeg).1 (by rw [← f.map_src e₁', ← f.map_src e₂', he])
  have hcard : Nat.card {h' : Γ'.E // Γ'.src h' = Γ'.src e₁' ∧ f.mapE h' = f.mapE e₁'} = 1 := by
    rw [hf.local_balancing (Γ'.src e₁') (f.mapE e₁') (f.map_src e₁')]
    exact hf.deg_eq_one_of_globalDegOne hdeg (Γ'.src e₁')
  have hsub : Subsingleton {h' : Γ'.E // Γ'.src h' = Γ'.src e₁' ∧ f.mapE h' = f.mapE e₁'} :=
    Finite.card_le_one_iff_subsingleton.mp hcard.le
  exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨e₁', rfl, rfl⟩ ⟨e₂', hsrc.symm, he.symm⟩)

/-- A harmonic morphism `f : Γ'.Hom Γ` into a connected graph `Γ` whose vertex-fiber degree sums
are identically `1` induces `Γ'.Iso Γ` (even when `Γ.E` is empty). -/
@[expose] noncomputable def Hom.IsHarmonic.toIsoOfGlobalDegOne [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (hΓ : Γ.Connected)
    (hdeg : ∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v') = 1) : Γ'.Iso Γ :=
  let _ : Nonempty Γ'.V := by
    obtain ⟨⟨v₀⟩, _⟩ := (Γ.connected_iff).mp hΓ
    obtain ⟨v₀', _⟩ := (hf.bijective_mapV_of_globalDegOne hdeg).2 v₀; exact ⟨v₀'⟩
  { equivV := Equiv.ofBijective f.mapV (hf.bijective_mapV_of_globalDegOne hdeg)
    equivE := Equiv.ofBijective f.mapE
      ⟨hf.injective_mapE_of_globalDegOne hdeg, hf.surjective_mapE hΓ⟩
    map_src := f.map_src
    map_rev := f.map_rev }

@[simp, grind =] theorem Hom.IsHarmonic.toIsoOfGlobalDegOne_equivV [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (hΓ : Γ.Connected)
    (hdeg : ∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v') = 1) (v' : Γ'.V) :
    (hf.toIsoOfGlobalDegOne hΓ hdeg).equivV v' = f.mapV v' := rfl

@[simp, grind =] theorem Hom.IsHarmonic.toIsoOfGlobalDegOne_equivE [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (hΓ : Γ.Connected)
    (hdeg : ∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v') = 1) (e' : Γ'.E) :
    (hf.toIsoOfGlobalDegOne hΓ hdeg).equivE e' = f.mapE e' := rfl

@[simp, grind =] theorem Hom.IsHarmonic.toIsoOfGlobalDegOne_toHom [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (hΓ : Γ.Connected)
    (hdeg : ∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v') = 1) :
    (hf.toIsoOfGlobalDegOne hΓ hdeg).toHom = f := by
  apply TauCeti.SerreGraph.Hom.ext <;> ext <;> simp

/-- A harmonic morphism whose vertex-fiber degree sums are identically `1` is free harmonic. -/
theorem Hom.IsHarmonic.isFreeHarmonic_of_globalDegOne [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg)
    (hdeg : ∀ v : Γ.V, (∑ᶠ v' ∈ {v' : Γ'.V | f.mapV v' = v}, deg v') = 1) :
    Hom.IsFreeHarmonic f := by
  rw [Hom.isFreeHarmonic_iff]
  have hfun : deg = fun _ ↦ 1 := funext (hf.deg_eq_one_of_globalDegOne hdeg); exact hfun ▸ hf

/-- Any harmonic $G$-cover with `Nat.card G = 1` induces a Serre-graph isomorphism `Γ'.Iso Γ`. -/
@[expose] noncomputable def IsHarmonicCover.toIsoOfCardOne {G : Type y} [Group G]
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (hG : Nat.card G = 1) : Γ'.Iso Γ where
  equivV := Equiv.ofBijective p.mapV
    (hcov.harmonic.bijective_mapV_of_globalDegOne fun v ↦ (hcov.globalDeg v).trans hG)
  equivE := Equiv.ofBijective p.mapE
    ⟨hcov.harmonic.injective_mapE_of_globalDegOne fun v ↦ (hcov.globalDeg v).trans hG,
      hcov.surjective_mapE⟩
  map_src := p.map_src
  map_rev := p.map_rev

@[simp, grind =] theorem IsHarmonicCover.toIsoOfCardOne_equivV {G : Type y} [Group G]
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (hG : Nat.card G = 1) (v' : Γ'.V) :
    (hcov.toIsoOfCardOne hG).equivV v' = p.mapV v' := rfl

@[simp, grind =] theorem IsHarmonicCover.toIsoOfCardOne_equivE {G : Type y} [Group G]
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (hG : Nat.card G = 1) (e' : Γ'.E) :
    (hcov.toIsoOfCardOne hG).equivE e' = p.mapE e' := rfl

@[simp, grind =] theorem IsHarmonicCover.toIsoOfCardOne_toHom {G : Type y} [Group G]
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (hG : Nat.card G = 1) :
    (hcov.toIsoOfCardOne hG).toHom = p := by
  apply TauCeti.SerreGraph.Hom.ext <;> ext <;> simp

/-- Every vertex has local degree `1` in a harmonic $G$-cover with `Nat.card G = 1`. -/
theorem IsHarmonicCover.deg_eq_one_of_card_one {G : Type y} [Group G]
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (hG : Nat.card G = 1) (v' : Γ'.V) : deg v' = 1 :=
  hcov.harmonic.deg_eq_one_of_globalDegOne (fun v ↦ (hcov.globalDeg v).trans hG) v'

/-- Every harmonic $G$-cover with `Nat.card G = 1` is free harmonic. -/
theorem IsHarmonicCover.isFreeHarmonic_of_card_one {G : Type y} [Group G]
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (hG : Nat.card G = 1) : Hom.IsFreeHarmonic p :=
  hcov.harmonic.isFreeHarmonic_of_globalDegOne (fun v ↦ (hcov.globalDeg v).trans hG)

end DegOneIso

/-! ### Edge contraction of Serre graphs -/

section ContractEdges

variable (Γ : SerreGraph.{u, v}) (F : Set Γ.Edge)

/-- The Serre graph obtained from `Γ` by contracting `F : Set Γ.Edge`. -/
@[expose, instance_reducible] def contractEdges : SerreGraph.{u, v} where
  V := Quotient (Γ.toGraph.contractSetoid F)
  E := {e : Γ.E // Γ.edge e ∉ F}
  src e := Γ.toGraph.contractProj F (Γ.src e.1)
  rev e := ⟨Γ.rev e.1, by rw [Γ.edge_rev]; exact e.2⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.1)
  rev_ne e h := Γ.rev_ne e.1 (congrArg Subtype.val h)

/-- The vertex type of `contractEdges Γ F`. -/
theorem contractEdges_V : (contractEdges Γ F).V = Quotient (Γ.toGraph.contractSetoid F) := rfl

/-- The dart type of `contractEdges Γ F`. -/
theorem contractEdges_E : (contractEdges Γ F).E = {e : Γ.E // Γ.edge e ∉ F} := rfl

/-- The canonical vertex quotient projection `Γ.V → (contractEdges Γ F).V`. -/
@[expose] def contractEdgesProj : Γ.V → (contractEdges Γ F).V := Γ.toGraph.contractProj F

/-- Definitional unfolding of `PaperLib.HarmonicCover.contractEdgesProj`. -/
theorem contractEdgesProj_def : contractEdgesProj Γ F = Γ.toGraph.contractProj F := rfl

/-- `contractEdgesProj Γ F` is surjective onto `(contractEdges Γ F).V`. -/
theorem contractEdgesProj_surjective : Function.Surjective (contractEdgesProj Γ F) :=
  Quotient.mk_surjective

@[simp, grind =] theorem contractEdgesProj_eq_iff (u v : Γ.V) :
    contractEdgesProj Γ F u = contractEdgesProj Γ F v ↔ (Γ.toGraph.restrict F).Reachable u v :=
  Γ.toGraph.contractProj_eq_iff_reachable_restrict (by simp)

/-- Two vertices of `Γ` identify in `contractEdges Γ F` iff a path joins them in
`Γ.restrictEdges F`. -/
theorem contractEdgesProj_eq_iff_nonempty_path (u v : Γ.V) :
    contractEdgesProj Γ F u = contractEdgesProj Γ F v ↔
      Nonempty ((Γ.restrictEdges F).Path u v) :=
  (contractEdgesProj_eq_iff Γ F u v).trans (Γ.toGraph_restrict_reachable_iff F u v)

@[simp, grind =] theorem contractEdges_src (e : (contractEdges Γ F).E) :
    (contractEdges Γ F).src e = contractEdgesProj Γ F (Γ.src e.1) := rfl

@[simp, grind =] theorem contractEdges_rev (e : (contractEdges Γ F).E) :
    (contractEdges Γ F).rev e = ⟨Γ.rev e.1, by rw [Γ.edge_rev]; exact e.2⟩ := rfl

@[simp, grind =] theorem contractEdges_tgt (e : (contractEdges Γ F).E) :
    (contractEdges Γ F).tgt e = contractEdgesProj Γ F (Γ.tgt e.1) := rfl

/-- Underlying dart value of `(contractEdges Γ F).rev e`. -/
theorem contractEdges_rev_val (e : (contractEdges Γ F).E) :
    ((contractEdges Γ F).rev e).1 = Γ.rev e.1 := rfl

variable {Γ F} in
/-- Contracting a dart in `F` identifies its endpoints under `contractEdgesProj`. -/
theorem contractEdgesProj_src_eq_tgt_of_mem {e : Γ.E} (he : Γ.edge e ∈ F) :
    contractEdgesProj Γ F (Γ.src e) = contractEdgesProj Γ F (Γ.tgt e) :=
  (contractEdgesProj_eq_iff Γ F (Γ.src e) (Γ.tgt e)).mpr
    (Graph.IsLink.reachable (e := Γ.edge e) ⟨he, Γ.toGraph_isLink_edge_src_tgt e⟩)

/-- Underlying dart identity from undirected edge equality in `contractEdges Γ F`. -/
theorem contractEdges_edge_eq_of_mk_eq {d₁ d₂ : (contractEdges Γ F).E}
    (h : (contractEdges Γ F).edge d₁ = (contractEdges Γ F).edge d₂) :
    Γ.edge d₁.1 = Γ.edge d₂.1 := by
  rcases ((contractEdges Γ F).edge_eq_iff d₁ d₂).mp h with h1 | h2
  · exact congrArg (fun x ↦ Γ.edge x.1) h1
  · rw [h2, contractEdges_rev_val, Γ.edge_rev]

/-- Canonical bijection between undirected edges of `contractEdges Γ F` and
`{e : Γ.Edge // e ∉ F}`. -/
@[expose] noncomputable def contractEdgesEdgeEquiv :
    (contractEdges Γ F).Edge ≃ {e : Γ.Edge // e ∉ F} := by
  classical
  refine
    { toFun := fun q ↦
        let d := Classical.choose ((contractEdges Γ F).edge_surjective q); ⟨Γ.edge d.1, d.2⟩
      invFun := fun e ↦
        let d := Classical.choose (Γ.edge_surjective e.1)
        (contractEdges Γ F).edge ⟨d, (Classical.choose_spec (Γ.edge_surjective e.1)).symm ▸ e.2⟩
      left_inv := fun q ↦ ?_
      right_inv := fun e ↦ ?_ }
  · obtain ⟨d, rfl⟩ := (contractEdges Γ F).edge_surjective q
    let d₁ := Classical.choose ((contractEdges Γ F).edge_surjective ((contractEdges Γ F).edge d))
    have hed : Γ.edge d₁.1 = Γ.edge d.1 := contractEdges_edge_eq_of_mk_eq Γ F
      (Classical.choose_spec ((contractEdges Γ F).edge_surjective ((contractEdges Γ F).edge d)))
    let d₂ := Classical.choose (Γ.edge_surjective (Γ.edge d₁.1))
    have hd₂ := Classical.choose_spec (Γ.edge_surjective (Γ.edge d₁.1))
    change (contractEdges Γ F).edge ⟨d₂, _⟩ = (contractEdges Γ F).edge d
    rw [(contractEdges Γ F).edge_eq_iff]
    rcases (Γ.edge_eq_iff d₂ d.1).mp (hd₂.trans hed) with h | h <;>
      [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  · apply Subtype.ext
    let d := Classical.choose (Γ.edge_surjective e.1)
    have hd := Classical.choose_spec (Γ.edge_surjective e.1)
    let d' := Classical.choose ((contractEdges Γ F).edge_surjective
      ((contractEdges Γ F).edge ⟨d, hd.symm ▸ e.2⟩))
    have hd' := Classical.choose_spec ((contractEdges Γ F).edge_surjective
      ((contractEdges Γ F).edge ⟨d, hd.symm ▸ e.2⟩))
    exact (contractEdges_edge_eq_of_mk_eq Γ F hd').trans hd

@[simp, grind =] theorem contractEdgesEdgeEquiv_edge (d : (contractEdges Γ F).E) :
    contractEdgesEdgeEquiv Γ F ((contractEdges Γ F).edge d) = ⟨Γ.edge d.1, d.2⟩ :=
  Subtype.ext (contractEdges_edge_eq_of_mk_eq Γ F (Classical.choose_spec
    ((contractEdges Γ F).edge_surjective ((contractEdges Γ F).edge d))))

@[simp, grind =] theorem contractEdgesEdgeEquiv_symm_edge (d : Γ.E) (hd : Γ.edge d ∉ F) :
    (contractEdgesEdgeEquiv Γ F).symm ⟨Γ.edge d, hd⟩ = (contractEdges Γ F).edge ⟨d, hd⟩ :=
  (contractEdgesEdgeEquiv Γ F).injective (by simp)

/-- Canonical multigraph isomorphism `(contractEdges Γ F).toGraph.Iso (Γ.toGraph.contractEdges F)`.
-/
@[expose] noncomputable def contractEdgesToGraphIso :
    (contractEdges Γ F).toGraph.Iso (Γ.toGraph.contractEdges F) where
  vertexEquiv :=
    { toFun := fun u ↦ ⟨u.1, by
        rw [Graph.vertexSet_contractEdges, vertexSet_toGraph]
        obtain ⟨x, hx⟩ := contractEdgesProj_surjective Γ F u.1; exact ⟨x, trivial, hx⟩⟩
      invFun := fun u ↦ ⟨u.1, by rw [vertexSet_toGraph]; trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  edgeEquiv :=
    { toFun := fun q ↦ ⟨(contractEdgesEdgeEquiv Γ F q.1).1, by
        rw [Graph.edgeSet_contractEdges, edgeSet_toGraph, Set.mem_sdiff]
        exact ⟨trivial, (contractEdgesEdgeEquiv Γ F q.1).2⟩⟩
      invFun := fun e ↦ ⟨(contractEdgesEdgeEquiv Γ F).symm
        ⟨e.1, (by simpa [Graph.edgeSet_contractEdges] using e.2)⟩, by rw [edgeSet_toGraph]; trivial⟩
      left_inv := fun q ↦ Subtype.ext ((contractEdgesEdgeEquiv Γ F).left_inv q.1)
      right_inv := fun e ↦ Subtype.ext (by
        have h := congrArg Subtype.val ((contractEdgesEdgeEquiv Γ F).apply_symm_apply
          ⟨e.1, by simpa [Graph.edgeSet_contractEdges] using e.2⟩)
        exact h) }
  map_isLink_iff := fun q u v ↦ by
    obtain ⟨d, hd⟩ := (contractEdges Γ F).edge_surjective q.1
    have hq_coe : (contractEdgesEdgeEquiv Γ F q.1).1 = Γ.edge d.1 := by
      rw [← hd, contractEdgesEdgeEquiv_edge]
    change (Γ.toGraph.contractEdges F).IsLink (contractEdgesEdgeEquiv Γ F q.1).1 u.1 v.1 ↔
      (contractEdges Γ F).toGraph.IsLink q.1 u.1 v.1
    rw [hq_coe, Graph.contractEdges_isLink, toGraph_isLink, ← hd, edgeEnds_edge,
      contractEdges_src, contractEdges_tgt, Sym2.eq_iff]
    simp only [toGraph_isLink, edgeEnds_edge, Sym2.eq_iff, d.2, not_false_eq_true, true_and]
    constructor
    · rintro ⟨x, y, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hxu, hyv⟩
      · exact Or.inl ⟨hxu, hyv⟩
      · exact Or.inr ⟨hyv, hxu⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact ⟨Γ.src d.1, Γ.tgt d.1, Or.inl ⟨rfl, rfl⟩, hu, hv⟩
      · exact ⟨Γ.tgt d.1, Γ.src d.1, Or.inr ⟨rfl, rfl⟩, hv, hu⟩

@[simp, grind =] theorem coe_contractEdgesToGraphIso_vertexEquiv_apply
    (u : (contractEdges Γ F).toGraph.vertexSet) :
    ((contractEdgesToGraphIso Γ F).vertexEquiv u : Quotient (Γ.toGraph.contractSetoid F)) =
      u.1 := rfl

@[simp, grind =] theorem coe_contractEdgesToGraphIso_edgeEquiv_apply
    (q : (contractEdges Γ F).toGraph.edgeSet) :
    ((contractEdgesToGraphIso Γ F).edgeEquiv q : Γ.Edge) =
      (contractEdgesEdgeEquiv Γ F q.1).1 := rfl

/-- Contracting edges of a finite-vertex Serre graph yields a finite-vertex Serre graph. -/
instance instFiniteContractEdgesV [Finite Γ.V] : Finite (contractEdges Γ F).V := Quotient.finite _

/-- Contracting edges of a finite-dart Serre graph yields a finite-dart Serre graph. -/
instance instFiniteContractEdgesE [Finite Γ.E] : Finite (contractEdges Γ F).E := Subtype.finite

variable {Γ} in
private theorem path_contractEdges_of_path {u v : Γ.V} (p : Γ.Path u v) :
    Nonempty ((contractEdges Γ F).Path (contractEdgesProj Γ F u)
      (contractEdgesProj Γ F v)) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons b c _ d ih =>
    obtain ⟨q⟩ := ih
    by_cases hd : Γ.edge d.1 ∈ F
    · exact ⟨q.cast rfl (by simpa [d.2.1, d.2.2] using contractEdgesProj_src_eq_tgt_of_mem hd)⟩
    · exact ⟨q.cons ⟨⟨d.1, hd⟩, by simp [d.2.1], by simp [d.2.2]⟩⟩

variable {Γ} in
/-- Contracting any edge set `F` preserves connectedness of a Serre graph. -/
theorem Connected.contractEdges (hΓ : Γ.Connected) (F : Set Γ.Edge) :
    (contractEdges Γ F).Connected := by
  rw [connected_iff, preconnected_iff]
  obtain ⟨⟨v₀⟩, hpre⟩ := (Γ.connected_iff).mp hΓ
  refine ⟨⟨contractEdgesProj Γ F v₀⟩, fun a b ↦ ?_⟩
  obtain ⟨u, rfl⟩ := contractEdgesProj_surjective Γ F a
  obtain ⟨v, rfl⟩ := contractEdgesProj_surjective Γ F b
  exact path_contractEdges_of_path F ((Γ.preconnected_iff.mp hpre) u v).some

private noncomputable def sumUnitEquivOfNe {α : Type*} (a : α) : ({x : α // x ≠ a} ⊕ Unit) ≃ α := by
  classical
  exact
    { toFun := Sum.elim Subtype.val (fun _ ↦ a)
      invFun := fun x ↦ if h : x = a then Sum.inr () else Sum.inl ⟨x, h⟩
      left_inv := fun s ↦ by
        rcases s with ⟨x, h⟩ | u
        · simp [h]
        · simp [Subsingleton.elim () u]
      right_inv := fun x ↦ by by_cases h : x = a <;> simp [h] }

/-- Contracting a single undirected edge `e` reduces the undirected edge count by `1`. -/
theorem card_contractEdges_singleton_edge [Finite Γ.E] (e : Γ.Edge) :
    Nat.card (contractEdges Γ {e}).Edge + 1 = Nat.card Γ.Edge := by
  have heq : (contractEdges Γ {e}).Edge ≃ {q : Γ.Edge // q ≠ e} :=
    (contractEdgesEdgeEquiv Γ {e}).trans
      (Equiv.subtypeEquivRight fun _ ↦ not_congr mem_singleton_iff)
  rw [Nat.card_congr heq, ← Nat.card_congr (sumUnitEquivOfNe e), Nat.card_sum]; simp

private theorem eqvGen_singleton_loop {e : Γ.Edge} {x₀ : Γ.V} (hle : Γ.toGraph.IsLoopAt e x₀)
    {a b : Γ.V} :
    Relation.EqvGen (fun u v ↦ ∃ f ∈ ({e} : Set Γ.Edge), Γ.toGraph.IsLink f u v) a b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.EqvGen.refl a⟩
  induction h with
  | rel u v huv =>
    obtain ⟨f, rfl, hlink⟩ := huv
    have h1 := (Γ.toGraph_isLink f u v).mp hlink
    have h2 := (Γ.toGraph_isLink f x₀ x₀).mp hle
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem eqvGen_singleton_nonloop {e : Γ.Edge} {u₀ v₀ : Γ.V}
    (hlink : Γ.toGraph.IsLink e u₀ v₀) {a b : Γ.V} :
    Relation.EqvGen (fun u v ↦ ∃ f ∈ ({e} : Set Γ.Edge), Γ.toGraph.IsLink f u v) a b ↔
      a = b ∨ (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀) := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      obtain ⟨f, rfl, hxy'⟩ := hxy
      have h1 := (Γ.toGraph_isLink f x y).mp hxy'
      have h2 := (Γ.toGraph_isLink f u₀ v₀).mp hlink
      rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp_all
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Relation.EqvGen.refl a
    · exact Relation.EqvGen.rel _ _ ⟨e, rfl, hlink⟩
    · exact Relation.EqvGen.rel _ _ ⟨e, rfl, hlink.symm⟩

/-- Contracting a single loop edge preserves the vertex cardinality. -/
theorem card_contractEdges_singleton_V_of_isLoopAt {e : Γ.Edge} {x : Γ.V}
    (hle : Γ.toGraph.IsLoopAt e x) : Nat.card (contractEdges Γ {e}).V = Nat.card Γ.V := by
  symm
  exact Nat.card_congr (Equiv.ofBijective (contractEdgesProj Γ {e})
    ⟨fun a b hab ↦ (eqvGen_singleton_loop Γ hle).mp (Quotient.exact hab),
      contractEdgesProj_surjective Γ {e}⟩)

/-- Contracting a single nonloop edge decreases the vertex cardinality by `1`. -/
theorem card_contractEdges_singleton_V_of_not_isLoopAt [Finite Γ.V] {e : Γ.Edge}
    (hnle : ∀ x : Γ.V, ¬ Γ.toGraph.IsLoopAt e x) :
    Nat.card (contractEdges Γ {e}).V + 1 = Nat.card Γ.V := by
  obtain ⟨u₀, v₀, hlink⟩ := Γ.toGraph.exists_isLink_of_mem_edgeSet (by simp : e ∈ E(Γ.toGraph))
  have huv : u₀ ≠ v₀ := fun h ↦ hnle u₀ (h ▸ hlink)
  have heq : {x : Γ.V // x ≠ v₀} ≃ (contractEdges Γ {e}).V :=
    Equiv.ofBijective (fun x ↦ contractEdgesProj Γ {e} x.1)
      ⟨fun x₁ x₂ hx ↦ Subtype.ext <| by
        rcases (eqvGen_singleton_nonloop Γ hlink).mp (Quotient.exact hx) with
          h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h
        · exact (x₂.2 h2).elim
        · exact (x₁.2 h1).elim,
       fun c ↦ by
        obtain ⟨y, rfl⟩ := contractEdgesProj_surjective Γ {e} c
        by_cases hy : y = v₀
        · subst hy
          exact ⟨⟨u₀, huv⟩, Quotient.sound ((eqvGen_singleton_nonloop Γ hlink).mpr
            (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        · exact ⟨⟨y, hy⟩, rfl⟩⟩
  rw [← Nat.card_congr heq, ← Nat.card_congr (sumUnitEquivOfNe v₀), Nat.card_sum]; simp

variable {Γ} in
/-- Contracting a loop edge in a finite connected Serre graph decreases the genus by `1`. -/
theorem contractEdges_singleton_loop_genus [Finite Γ.V] [Finite Γ.E] (hΓ : Γ.Connected)
    {e : Γ.Edge} {x : Γ.V} (hle : Γ.toGraph.IsLoopAt e x) :
    genus (contractEdges Γ {e}) + 1 = genus Γ := by
  have h1 := genus_add_card_V_eq Γ hΓ
  have h2 := genus_add_card_V_eq (contractEdges Γ {e}) (Connected.contractEdges hΓ {e})
  have hV := card_contractEdges_singleton_V_of_isLoopAt Γ hle
  have hE := card_contractEdges_singleton_edge Γ e; omega

/-- Contracting a nonloop edge in a finite Serre graph leaves the genus unchanged. -/
theorem contractEdges_singleton_nonloop_genus [Finite Γ.V] [Finite Γ.E] {e : Γ.Edge}
    (hnle : ∀ x : Γ.V, ¬ Γ.toGraph.IsLoopAt e x) :
    genus (contractEdges Γ {e}) = genus Γ := by
  have hV := card_contractEdges_singleton_V_of_not_isLoopAt Γ hnle
  have hE := card_contractEdges_singleton_edge Γ e
  have hEpos : 1 ≤ Nat.card Γ.Edge := Nat.card_pos_iff.mpr ⟨⟨e⟩, inferInstance⟩
  have hVpos : 1 ≤ Nat.card (contractEdges Γ {e}).V := by
    obtain ⟨u₀, _, _⟩ := Γ.toGraph.exists_isLink_of_mem_edgeSet (by simp : e ∈ E(Γ.toGraph))
    exact Nat.card_pos_iff.mpr ⟨⟨contractEdgesProj Γ {e} u₀⟩, inferInstance⟩
  rw [genus_def, genus_def]; omega

end ContractEdges

/-! ### Contraction of harmonic morphisms -/

section HomContract

variable {Γ' : SerreGraph.{u, v}} {Γ : SerreGraph.{w, x}}

/-- Contraction `(contractEdges Γ' (Hom.toEdge f ⁻¹' F)).Hom (contractEdges Γ F)` of `f`. -/
noncomputable def Hom.contract (f : Γ'.Hom Γ) (F : Set Γ.Edge) :
    (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).Hom (contractEdges Γ F) where
  mapV := Quotient.lift (fun v' ↦ contractEdgesProj Γ F (f.mapV v')) fun _ _ h ↦ by
    induction h with
    | rel a b hab =>
      obtain ⟨e', he', hlink⟩ := hab
      obtain ⟨d', rfl⟩ := Γ'.edge_surjective e'
      have hfmem : Γ.edge (f.mapE d') ∈ F := by simpa [Hom.toEdge_edge] using he'
      have h1 := (Γ'.toGraph_isLink (Γ'.edge d') a b).mp hlink
      rw [edgeEnds_edge] at h1
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [f.map_src, f.map_tgt] using contractEdgesProj_src_eq_tgt_of_mem hfmem
      · simpa [f.map_src, f.map_tgt] using (contractEdgesProj_src_eq_tgt_of_mem hfmem).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  mapE e' := ⟨f.mapE e'.1, by simpa [Hom.toEdge_edge] using e'.2⟩
  map_src e' := by simp [contractEdges_src]; rfl
  map_rev e' := Subtype.ext (f.map_rev e'.1)

@[simp, grind =] theorem Hom.contract_mapV (f : Γ'.Hom Γ) (F : Set Γ.Edge) (v' : Γ'.V) :
    (Hom.contract f F).mapV (contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) v') =
      contractEdgesProj Γ F (f.mapV v') := by
  dsimp [Hom.contract, contractEdgesProj]; rfl

@[simp, grind =] theorem Hom.contract_mapE_mk (f : Γ'.Hom Γ) (F : Set Γ.Edge) (d' : Γ'.E)
    (hd' : Γ'.edge d' ∉ Hom.toEdge f ⁻¹' F) :
    (Hom.contract f F).mapE ⟨d', hd'⟩ = ⟨f.mapE d', by simpa [Hom.toEdge_edge] using hd'⟩ := by
  dsimp [Hom.contract]

@[simp, grind =] theorem Hom.contract_mapE_val (f : Γ'.Hom Γ) (F : Set Γ.Edge)
    (e' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).E) :
    ((Hom.contract f F).mapE e').1 = f.mapE e'.1 := by
  dsimp [Hom.contract]

@[simp, grind =] theorem Hom.contract_toEdge (f : Γ'.Hom Γ) (F : Set Γ.Edge)
    (e' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).Edge) :
    (contractEdgesEdgeEquiv Γ F (Hom.toEdge (Hom.contract f F) e')).1 =
      Hom.toEdge f (contractEdgesEdgeEquiv Γ' (Hom.toEdge f ⁻¹' F) e').1 := by
  obtain ⟨d', rfl⟩ := (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).edge_surjective e'; simp

/-- Local degree of `Hom.contract f F` at a contracted vertex `c'`: global degree of `f` on the
connected component `c'` of `Γ'[f⁻¹(F)]`. -/
@[expose] noncomputable def Hom.contractDeg (f : Γ'.Hom Γ) (deg : Γ'.V → ℕ) (F : Set Γ.Edge)
    (c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V) : ℕ :=
  let v₀' : Γ'.V := Classical.choose (Quotient.exists_rep c')
  ∑ᶠ w' ∈ {w' : Γ'.V |
    contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧ f.mapV w' = f.mapV v₀'}, deg w'

/-- Definitional unfolding of `PaperLib.HarmonicCover.Hom.contractDeg`. -/
theorem Hom.contractDeg_def (f : Γ'.Hom Γ) (deg : Γ'.V → ℕ) (F : Set Γ.Edge)
    (c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V) :
    Hom.contractDeg f deg F c' =
      ∑ᶠ w' ∈ {w' : Γ'.V | contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧
        f.mapV w' = f.mapV (Classical.choose (Quotient.exists_rep c'))}, deg w' := rfl

private def componentDartFiberSigmaEquiv (f : Γ'.Hom Γ) (F : Set Γ.Edge)
    (c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V) (h : Γ.E) :
    (w' : {w' : Γ'.V //
        contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧ f.mapV w' = Γ.src h}) ×
      {h' : Γ'.E // Γ'.src h' = w'.1 ∧ f.mapE h' = h} ≃
      {h' : Γ'.E //
        contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) (Γ'.src h') = c' ∧ f.mapE h' = h} where
  toFun p := ⟨p.2.1, p.2.2.1.symm ▸ p.1.2.1, p.2.2.2⟩
  invFun h' := ⟨⟨Γ'.src h'.1, h'.2.1, by rw [← f.map_src, h'.2.2]⟩, h'.1, rfl, h'.2.2⟩
  left_inv p := by
    rcases p with ⟨⟨w', _, _⟩, h', hs, _⟩
    have h0 : Γ'.src h' = w' := hs; subst h0; rfl
  right_inv _ := rfl

private theorem sum_fiber_in_comp_eq_card_dart_fiber [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge)
    (c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V) (h : Γ.E) :
    (∑ᶠ w' ∈ {w' : Γ'.V |
        contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧ f.mapV w' = Γ.src h}, deg w') =
      Nat.card {h' : Γ'.E //
        contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) (Γ'.src h') = c' ∧ f.mapE h' = h} := by
  let S := {w' : Γ'.V //
    contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧ f.mapV w' = Γ.src h}
  let _ : Fintype S := Fintype.ofFinite _
  let _ : ∀ w' : S, Fintype {h' : Γ'.E // Γ'.src h' = w'.1 ∧ f.mapE h' = h} :=
    fun _ ↦ Fintype.ofFinite _
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  calc
    ∑ w' : S, deg w'.1 = ∑ w' : S, Nat.card {h' : Γ'.E // Γ'.src h' = w'.1 ∧ f.mapE h' = h} :=
      Finset.sum_congr rfl fun w' _ ↦ (hf.local_balancing w'.1 h w'.2.2.symm).symm
    _ = Nat.card ((w' : S) × {h' : Γ'.E // Γ'.src h' = w'.1 ∧ f.mapE h' = h}) := by
      rw [Nat.card_sigma]
    _ = Nat.card {h' : Γ'.E //
          contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) (Γ'.src h') = c' ∧ f.mapE h' = h} :=
      Nat.card_congr (componentDartFiberSigmaEquiv f F c' h)

private theorem sum_fiber_in_comp_src_eq_tgt [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge)
    (c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V) {h : Γ.E} (hhF : Γ.edge h ∈ F) :
    (∑ᶠ w' ∈ {w' : Γ'.V |
        contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧ f.mapV w' = Γ.src h}, deg w') =
      ∑ᶠ w' ∈ {w' : Γ'.V |
          contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧ f.mapV w' = Γ.tgt h},
        deg w' := by
  rw [sum_fiber_in_comp_eq_card_dart_fiber hf F c' h, ← Γ.src_rev h,
    sum_fiber_in_comp_eq_card_dart_fiber hf F c' (Γ.rev h)]
  refine Nat.card_congr
    { toFun := fun h' ↦ ⟨Γ'.rev h'.1, ?_, by rw [f.map_rev, h'.2.2]⟩
      invFun := fun k' ↦ ⟨Γ'.rev k'.1, ?_, by rw [f.map_rev, k'.2.2, Γ.rev_rev]⟩
      left_inv := fun h' ↦ Subtype.ext (Γ'.rev_rev h'.1)
      right_inv := fun k' ↦ Subtype.ext (Γ'.rev_rev k'.1) }
  · have hmem : Γ'.edge h'.1 ∈ Hom.toEdge f ⁻¹' F := by
      simpa [Hom.toEdge_edge, h'.2.2] using hhF
    rw [Γ'.src_rev, ← contractEdgesProj_src_eq_tgt_of_mem hmem]; exact h'.2.1
  · have hmem : Γ'.edge k'.1 ∈ Hom.toEdge f ⁻¹' F := by
      simpa [Hom.toEdge_edge, k'.2.2, Γ.edge_rev] using hhF
    rw [Γ'.src_rev, ← contractEdgesProj_src_eq_tgt_of_mem hmem]; exact k'.2.1

private theorem sum_fiber_in_comp_eq_of_restrict_path [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge)
    (c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V) {u v : Γ.V}
    (q : (Γ.restrictEdges F).Path u v) :
    (∑ᶠ w' ∈ {w' : Γ'.V |
        contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧ f.mapV w' = u}, deg w') =
      ∑ᶠ w' ∈ {w' : Γ'.V |
          contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧ f.mapV w' = v},
        deg w' := by
  induction q with
  | nil => rfl
  | @cons _ _ _ d ih =>
    refine ih.trans ?_; rcases d with ⟨⟨d, hd⟩, rfl, rfl⟩
    exact sum_fiber_in_comp_src_eq_tgt hf F c' (Γ.mem_edgePreimageDarts_iff.mp hd)

private theorem path_restrict_map_of_restrict_path (f : Γ'.Hom Γ) (F : Set Γ.Edge)
    {u' v' : Γ'.V} (p : (Γ'.restrictEdges (Hom.toEdge f ⁻¹' F)).Path u' v') :
    Nonempty ((Γ.restrictEdges F).Path (f.mapV u') (f.mapV v')) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons _ _ _ d' ih =>
    obtain ⟨q⟩ := ih; rcases d' with ⟨⟨d', hd'⟩, rfl, rfl⟩
    have hmem : f.mapE d' ∈ Γ.edgePreimageDarts F := by
      simpa [Γ'.mem_edgePreimageDarts_iff, Γ.mem_edgePreimageDarts_iff, Hom.toEdge_edge] using hd'
    exact ⟨q.cons ⟨⟨f.mapE d', hmem⟩, f.map_src d', TauCeti.SerreGraph.Hom.map_tgt Γ' f d'⟩⟩

/-- **Component Fiber Invariance**: for any `u' : Γ'.V` representing `c'`,
`Hom.contractDeg f deg F c'` equals the sum of `deg w'` over `{w' ∈ c' | f.mapV w' = f.mapV u'}`.
-/
theorem Hom.IsHarmonic.contractDeg_eq_sum_fiber [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge)
    {c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V} {u' : Γ'.V}
    (hu' : contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) u' = c') :
    Hom.contractDeg f deg F c' =
      ∑ᶠ w' ∈ {w' : Γ'.V | contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧
        f.mapV w' = f.mapV u'}, deg w' := by
  rw [Hom.contractDeg_def]
  let v₀' : Γ'.V := Classical.choose (Quotient.exists_rep c')
  have hv₀' := Classical.choose_spec (Quotient.exists_rep c')
  obtain ⟨p⟩ := (contractEdgesProj_eq_iff_nonempty_path Γ' (Hom.toEdge f ⁻¹' F) v₀' u').mp
    (hv₀'.trans hu'.symm)
  exact sum_fiber_in_comp_eq_of_restrict_path hf F c'
    (path_restrict_map_of_restrict_path f F p).some

/-- Along any path in `Γ.restrictEdges F` starting at `f.mapV u'` for `u' ∈ c'`, the contracted
degree equals the fiber sum over `{w' ∈ c' | f.mapV w' = w}`. -/
theorem Hom.IsHarmonic.contractDeg_eq_sum_fiber_of_reachable [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge)
    {c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V} {u' : Γ'.V}
    (hu' : contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) u' = c') {w : Γ.V}
    (hr : (Γ.toGraph.restrict F).Reachable (f.mapV u') w) :
    Hom.contractDeg f deg F c' =
      ∑ᶠ w' ∈ {w' : Γ'.V | contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧
        f.mapV w' = w}, deg w' := by
  rw [hf.contractDeg_eq_sum_fiber F hu']
  exact sum_fiber_in_comp_eq_of_restrict_path hf F c'
    ((Γ.toGraph_restrict_reachable_iff F (f.mapV u') w).mp hr).some

/-- **Component Path Lifting**: for every vertex `w` reachable from `f.mapV v₀'` in
`Γ.restrictEdges F`, there exists `w'` in the same component `c'` as `v₀'` with `f.mapV w' = w`. -/
theorem Hom.IsHarmonic.exists_mem_fiber_of_reachable_restrict [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge)
    {c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V} {v₀' : Γ'.V}
    (hv₀' : contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) v₀' = c') {w : Γ.V}
    (hr : (Γ.toGraph.restrict F).Reachable (f.mapV v₀') w) :
    ∃ w' : Γ'.V, contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧ f.mapV w' = w := by
  have hfin : {w' : Γ'.V | contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧
      f.mapV w' = f.mapV v₀'}.Finite := Set.toFinite _
  have hpos_deg : 0 < Hom.contractDeg f deg F c' := by
    rw [hf.contractDeg_eq_sum_fiber F hv₀', finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact lt_of_lt_of_le (hf.pos_deg v₀')
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.mpr ⟨hv₀', rfl⟩))
  have hpos_w : 0 < ∑ᶠ w' ∈ {w' : Γ'.V | contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧
      f.mapV w' = w}, deg w' := by rwa [← hf.contractDeg_eq_sum_fiber_of_reachable F hv₀' hr]
  by_contra hne
  have hempty : {w' : Γ'.V | contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧
      f.mapV w' = w} = ∅ := Set.eq_empty_of_forall_notMem fun w' hw' ↦ hne ⟨w', hw'⟩
  rw [hempty, finsum_mem_empty] at hpos_w; exact Nat.lt_irrefl 0 hpos_w

/-- `Hom.contractDeg f deg F c'` equals the number of lifts in `c'` of any dart `h : Γ.E` whose
source is reachable from `f.mapV v₀'` in `Γ.restrictEdges F`. -/
theorem Hom.IsHarmonic.contractDeg_eq_card_dart_fiber [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge)
    {c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V} {v₀' : Γ'.V}
    (hv₀' : contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) v₀' = c') {h : Γ.E}
    (hr : (Γ.toGraph.restrict F).Reachable (f.mapV v₀') (Γ.src h)) :
    Hom.contractDeg f deg F c' = Nat.card {h' : Γ'.E //
      contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) (Γ'.src h') = c' ∧ f.mapE h' = h} :=
  (hf.contractDeg_eq_sum_fiber_of_reachable F hv₀' hr).trans
    (sum_fiber_in_comp_eq_card_dart_fiber hf F c' h)

/-- `Hom.contractDeg f deg F c'` equals the number of preimage edges `e'` in `c'` over any
contracted edge `e ∈ F` incident to a vertex reachable from `f.mapV v₀'` in `Γ.restrictEdges F`. -/
theorem Hom.IsHarmonic.contractDeg_eq_card_edge_fiber [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge)
    {c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V} {v₀' : Γ'.V}
    (hv₀' : contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) v₀' = c') {e : Γ.Edge} (heF : e ∈ F)
    {v : Γ.V} (hv : Γ.toGraph.Inc e v) (hr : (Γ.toGraph.restrict F).Reachable (f.mapV v₀') v) :
    Hom.contractDeg f deg F c' = Nat.card {e' : Γ'.Edge //
      Hom.toEdge f e' = e ∧
        ∀ x' ∈ Γ'.edgeEnds e', contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) x' = c'} := by
  obtain ⟨_, hlink⟩ := hv
  obtain ⟨⟨h, hs, _⟩, hh⟩ := Γ.exists_hom_of_toGraph_isLink hlink
  rw [hf.contractDeg_eq_card_dart_fiber F hv₀' (hs.symm ▸ hr)]
  refine Nat.card_congr (Equiv.ofBijective (fun h' ↦ ⟨Γ'.edge h'.1, by
    refine ⟨by simp [h'.2.2, hh], fun x' hx' ↦ ?_⟩
    have hmem : Γ'.edge h'.1 ∈ Hom.toEdge f ⁻¹' F := by
      simpa [Hom.toEdge_edge, h'.2.2, hh] using heF
    rw [Γ'.edgeEnds_edge] at hx'
    rcases Sym2.mem_iff.mp hx' with rfl | rfl
    · exact h'.2.1
    · rw [← contractEdgesProj_src_eq_tgt_of_mem hmem]; exact h'.2.1⟩)
    ⟨fun h₁' h₂' heq ↦ by
      rcases (Γ'.edge_eq_iff h₁'.1 h₂'.1).mp (Subtype.mk.inj heq) with h1 | h2
      · exact Subtype.ext h1
      · exfalso; have hm := congrArg f.mapE h2; rw [f.map_rev, h₁'.2.2, h₂'.2.2] at hm
        exact Γ.rev_ne h hm.symm,
     fun ⟨e', he', hx'⟩ ↦ by
      obtain ⟨d', rfl⟩ := Γ'.edge_surjective e'
      have hsrc : contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) (Γ'.src d') = c' :=
        hx' (Γ'.src d') (by rw [Γ'.edgeEnds_edge]; simp)
      have htgt : contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) (Γ'.tgt d') = c' :=
        hx' (Γ'.tgt d') (by rw [Γ'.edgeEnds_edge]; simp)
      rw [Hom.toEdge_edge, ← hh, Γ.edge_eq_iff] at he'
      rcases he' with hd | hrev
      · exact ⟨⟨d', hsrc, hd⟩, rfl⟩
      · exact ⟨⟨Γ'.rev d', by rwa [Γ'.src_rev], by rw [f.map_rev, hrev, Γ.rev_rev]⟩,
          Subtype.ext (Γ'.edge_rev d')⟩⟩)

/-- Contracting a harmonic morphism `f : Γ'.Hom Γ` along `F : Set Γ.Edge` yields a harmonic
morphism `Hom.contract f F` with local degree `Hom.contractDeg f deg F`. -/
theorem Hom.IsHarmonic.contract [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge) :
    Hom.IsHarmonic (Hom.contract f F) (Hom.contractDeg f deg F) where
  pos_deg c' := by
    obtain ⟨v₀', hv₀'⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge f ⁻¹' F) c'
    have hfin : {w' : Γ'.V | contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' ∧
        f.mapV w' = f.mapV v₀'}.Finite := Set.toFinite _
    rw [hf.contractDeg_eq_sum_fiber F hv₀', finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact lt_of_lt_of_le (hf.pos_deg v₀')
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.mpr ⟨hv₀', rfl⟩))
  local_balancing c' h hsrc := by
    obtain ⟨v₀', hv₀'⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge f ⁻¹' F) c'
    have hproj : contractEdgesProj Γ F (Γ.src h.1) = contractEdgesProj Γ F (f.mapV v₀') := by
      simpa [← hv₀', contractEdges_src, Hom.contract_mapV] using hsrc
    have hr := (contractEdgesProj_eq_iff Γ F (f.mapV v₀') (Γ.src h.1)).mp hproj.symm
    rw [hf.contractDeg_eq_card_dart_fiber F hv₀' hr]
    refine Nat.card_congr
      { toFun := fun h' ↦ ⟨h'.1.1, h'.2.1, congrArg Subtype.val h'.2.2⟩
        invFun := fun d' ↦ ⟨⟨d'.1, by
          have hed : Γ.edge (f.mapE d'.1) = Γ.edge h.1 := congrArg Γ.edge d'.2.2
          simpa [Hom.toEdge_edge, hed] using h.2⟩, d'.2.1, Subtype.ext d'.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

private noncomputable def contractFiberPartitionEquiv (f : Γ'.Hom Γ) (F : Set Γ.Edge) (v : Γ.V) :
    (c' : {c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V //
      (Hom.contract f F).mapV c' = contractEdgesProj Γ F v}) ×
      {w' : Γ'.V // contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c'.1 ∧ f.mapV w' = v} ≃
      {w' : Γ'.V // f.mapV w' = v} where
  toFun p := ⟨p.2.1, p.2.2.2⟩
  invFun w' :=
    ⟨⟨contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w'.1, by simp [w'.2]⟩, w'.1, rfl, w'.2⟩
  left_inv p := by
    rcases p with ⟨⟨c', _⟩, w', hc', _⟩
    have h0 : contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c' := hc'; subst h0; rfl
  right_inv _ := rfl

/-- The sum of `Hom.contractDeg f deg F` over the fiber of `contractEdgesProj Γ F v` equals the
sum of `deg` over the `f`-fiber of `v`. -/
theorem Hom.IsHarmonic.sum_fiber_contractDeg_eq [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (F : Set Γ.Edge) (v : Γ.V) :
    (∑ᶠ c' ∈ {c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V |
        (Hom.contract f F).mapV c' = contractEdgesProj Γ F v}, Hom.contractDeg f deg F c') =
      ∑ᶠ w' ∈ {w' : Γ'.V | f.mapV w' = v}, deg w' := by
  let S := {c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V //
    (Hom.contract f F).mapV c' = contractEdgesProj Γ F v}
  let _ : Fintype S := Fintype.ofFinite _
  let _ : ∀ c' : S, Fintype {w' : Γ'.V //
      contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c'.1 ∧ f.mapV w' = v} :=
    fun _ ↦ Fintype.ofFinite _
  let _ : Fintype {w' : Γ'.V // f.mapV w' = v} := Fintype.ofFinite _
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  calc
    ∑ c' : S, Hom.contractDeg f deg F c'.1 = ∑ c' : S,
        ∑ w' : {w' : Γ'.V //
            contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c'.1 ∧ f.mapV w' = v},
          deg w'.1 := by
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      obtain ⟨u', hu'⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge f ⁻¹' F) c'.1
      have hproj : contractEdgesProj Γ F (f.mapV u') = contractEdgesProj Γ F v := by
        simpa [← hu'] using c'.2
      rw [hf.contractDeg_eq_sum_fiber_of_reachable F hu'
        ((contractEdgesProj_eq_iff Γ F (f.mapV u') v).mp hproj),
        ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    _ = ∑ p : (c' : S) × {w' : Γ'.V //
          contractEdgesProj Γ' (Hom.toEdge f ⁻¹' F) w' = c'.1 ∧ f.mapV w' = v}, deg p.2.1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ w' : {w' : Γ'.V // f.mapV w' = v}, deg w'.1 :=
      Fintype.sum_equiv (contractFiberPartitionEquiv f F v) _ _ fun _ ↦ rfl

/-- When `Γ` is connected, `Hom.contract f F` has the same global degree as `f`. -/
theorem Hom.IsHarmonic.contract_globalDeg [Finite Γ'.V] [Finite Γ'.E]
    {f : Γ'.Hom Γ} {deg : Γ'.V → ℕ} (hf : Hom.IsHarmonic f deg) (hΓ : Γ.Connected)
    (F : Set Γ.Edge) (c : (contractEdges Γ F).V) (v : Γ.V) :
    (∑ᶠ c' ∈ {c' : (contractEdges Γ' (Hom.toEdge f ⁻¹' F)).V |
        (Hom.contract f F).mapV c' = c}, Hom.contractDeg f deg F c') =
      ∑ᶠ w' ∈ {w' : Γ'.V | f.mapV w' = v}, deg w' := by
  obtain ⟨u, rfl⟩ := contractEdgesProj_surjective Γ F c
  rw [hf.sum_fiber_contractDeg_eq F u, hf.sum_fiber_deg_const hΓ u v]

end HomContract

/-! ### Contraction of harmonic G-covers and stabilizer characterization -/

section CoverContract

variable {Γ' : SerreGraph.{u, v}} {Γ : SerreGraph.{w, x}} {G : Type y} [Group G]

private theorem contractSetoid_smul_compat {p : Γ'.Hom Γ} {F : Set Γ.Edge} (α : G →* Γ'.Aut)
    (heqE : ∀ (g : G) (e' : Γ'.E), p.mapE (α g • e') = p.mapE e') (g : G) {v₁' v₂' : Γ'.V}
    (h : (Γ'.toGraph.contractSetoid (Hom.toEdge p ⁻¹' F)).r v₁' v₂') :
    (Γ'.toGraph.contractSetoid (Hom.toEdge p ⁻¹' F)).r (α g • v₁') (α g • v₂') := by
  induction h with
  | rel a b hab =>
    obtain ⟨e', he', hlink⟩ := hab
    obtain ⟨d', rfl⟩ := Γ'.edge_surjective e'
    have hmem : Γ'.edge (α g • d') ∈ Hom.toEdge p ⁻¹' F := by
      simpa [Hom.toEdge_edge, heqE g d'] using he'
    have h1 := (Γ'.toGraph_isLink (Γ'.edge d') a b).mp hlink
    rw [edgeEnds_edge] at h1
    rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Relation.EqvGen.rel _ _
        ⟨Γ'.edge (α g • d'), hmem, by simp [Aut.src_smul, Aut.tgt_smul]⟩
    · exact Relation.EqvGen.rel _ _ ⟨Γ'.edge (α g • d'), hmem,
        (Γ'.toGraph_isLink _ _ _).mpr
          (by rw [Γ'.edgeEnds_edge, Sym2.eq_swap]; simp [Aut.src_smul, Aut.tgt_smul])⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private noncomputable def contractCoverMapV {p : Γ'.Hom Γ} (α : G →* Γ'.Aut)
    (heqE : ∀ (g : G) (e' : Γ'.E), p.mapE (α g • e') = p.mapE e') (F : Set Γ.Edge) (g : G) :
    (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).V → (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).V :=
  Quotient.lift (fun v' ↦ contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) (α g • v'))
    fun _ _ h ↦ Quotient.sound (contractSetoid_smul_compat α heqE g h)

private theorem contractCoverMapV_mk {p : Γ'.Hom Γ} (α : G →* Γ'.Aut)
    (heqE : ∀ (g : G) (e' : Γ'.E), p.mapE (α g • e') = p.mapE e')
    (F : Set Γ.Edge) (g : G) (v' : Γ'.V) :
    contractCoverMapV α heqE F g (contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v') =
      contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) (α g • v') := by
  dsimp [contractCoverMapV, contractEdgesProj]; rfl

/-- The induced Galois `G`-action on `contractEdges Γ' (Hom.toEdge p ⁻¹' F)` from a harmonic
`G`-cover `hcov : IsHarmonicCover p deg α`. -/
noncomputable def contractCoverAction [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    (p : Γ'.Hom Γ) {deg : Γ'.V → ℕ} (α : G →* Γ'.Aut)
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge) :
    G →* (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).Aut where
  toFun g :=
    { equivV :=
        { toFun := contractCoverMapV α hcov.equivariantE F g
          invFun := contractCoverMapV α hcov.equivariantE F g⁻¹
          left_inv := fun c' ↦ by
            obtain ⟨v', rfl⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge p ⁻¹' F) c'
            rw [contractCoverMapV_mk, contractCoverMapV_mk, ← mul_smul, ← map_mul,
              inv_mul_cancel, map_one, one_smul]
          right_inv := fun c' ↦ by
            obtain ⟨v', rfl⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge p ⁻¹' F) c'
            rw [contractCoverMapV_mk, contractCoverMapV_mk, ← mul_smul, ← map_mul,
              mul_inv_cancel, map_one, one_smul] }
      equivE :=
        { toFun := fun e' ↦ ⟨α g • e'.1, by
            rw [Set.mem_preimage, Hom.toEdge_edge, hcov.equivariantE]
            simpa [Hom.toEdge_edge] using e'.2⟩
          invFun := fun e' ↦ ⟨α g⁻¹ • e'.1, by
            rw [Set.mem_preimage, Hom.toEdge_edge, hcov.equivariantE]
            simpa [Hom.toEdge_edge] using e'.2⟩
          left_inv := fun e' ↦ Subtype.ext (by
            dsimp only; rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul])
          right_inv := fun e' ↦ Subtype.ext (by
            dsimp only; rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]) }
      map_src := fun e' ↦ by
        change contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) (Γ'.src (α g • e'.1)) =
          contractCoverMapV α hcov.equivariantE F g
            (contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) (Γ'.src e'.1))
        rw [contractCoverMapV_mk, Aut.src_smul]
      map_rev := fun e' ↦ Subtype.ext (Aut.rev_smul (α g) e'.1).symm }
  map_one' := by
    apply TauCeti.SerreGraph.Iso.ext
    · intro c'; obtain ⟨v', rfl⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge p ⁻¹' F) c'
      change contractCoverMapV α hcov.equivariantE F 1
          (contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v') =
        contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v'
      rw [contractCoverMapV_mk, map_one, one_smul]
    · intro e'; apply Subtype.ext; change α 1 • e'.1 = e'.1; simp
  map_mul' g₁ g₂ := by
    apply TauCeti.SerreGraph.Iso.ext
    · intro c'; obtain ⟨v', rfl⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge p ⁻¹' F) c'
      change contractCoverMapV α hcov.equivariantE F (g₁ * g₂)
          (contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v') =
        contractCoverMapV α hcov.equivariantE F g₁
          (contractCoverMapV α hcov.equivariantE F g₂
            (contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v'))
      rw [contractCoverMapV_mk, contractCoverMapV_mk, contractCoverMapV_mk, map_mul, mul_smul]
    · intro e'; apply Subtype.ext
      change α (g₁ * g₂) • e'.1 = α g₁ • (α g₂ • e'.1); rw [map_mul, mul_smul]

@[simp, grind =] theorem contractCoverAction_equivV_mk [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    (p : Γ'.Hom Γ) {deg : Γ'.V → ℕ} (α : G →* Γ'.Aut)
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge) (g : G) (v' : Γ'.V) :
    (contractCoverAction p α hcov F g).equivV (contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v') =
      contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) (α g • v') :=
  contractCoverMapV_mk α hcov.equivariantE F g v'

@[simp, grind =] theorem contractCoverAction_equivE_val [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    (p : Γ'.Hom Γ) {deg : Γ'.V → ℕ} (α : G →* Γ'.Aut)
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge) (g : G)
    (e' : (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).E) :
    ((contractCoverAction p α hcov F g).equivE e').1 = α g • e'.1 := by
  dsimp [contractCoverAction]

@[simp, grind =] theorem contractCoverAction_smul_vertex [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    (p : Γ'.Hom Γ) {deg : Γ'.V → ℕ} (α : G →* Γ'.Aut)
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge) (g : G) (v' : Γ'.V) :
    contractCoverAction p α hcov F g • contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v' =
      contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) (α g • v') :=
  contractCoverAction_equivV_mk p α hcov F g v'

@[simp, grind =] theorem contractCoverAction_smul_dart_val [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    (p : Γ'.Hom Γ) {deg : Γ'.V → ℕ} (α : G →* Γ'.Aut)
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge) (g : G)
    (e' : (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).E) :
    (contractCoverAction p α hcov F g • e').1 = α g • e'.1 :=
  contractCoverAction_equivE_val p α hcov F g e'

@[simp, grind =] theorem contractCoverAction_smul_edge [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    (p : Γ'.Hom Γ) {deg : Γ'.V → ℕ} (α : G →* Γ'.Aut)
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge) (g : G)
    (e' : (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).Edge) :
    (contractEdgesEdgeEquiv Γ' (Hom.toEdge p ⁻¹' F)
      (smulEdge (contractCoverAction p α hcov F g) e')).1 =
      smulEdge (α g) (contractEdgesEdgeEquiv Γ' (Hom.toEdge p ⁻¹' F) e').1 := by
  obtain ⟨d', rfl⟩ := (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).edge_surjective e'; simp

/-- Contracting a harmonic $G$-cover `p : Γ'.Hom Γ` along `F : Set Γ.Edge` yields a harmonic
$G$-cover `Hom.contract p F` with local degree `Hom.contractDeg p deg F` and deck action
`contractCoverAction p α hcov F`. -/
theorem IsHarmonicCover.contract [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge) :
    IsHarmonicCover (Hom.contract p F) (Hom.contractDeg p deg F)
      (contractCoverAction p α hcov F) where
  harmonic := hcov.harmonic.contract F
  globalDeg c := by
    obtain ⟨v, rfl⟩ := contractEdgesProj_surjective Γ F c
    rw [hcov.harmonic.sum_fiber_contractDeg_eq F v, hcov.globalDeg v]
  equivariantV g c' := by
    obtain ⟨v', rfl⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge p ⁻¹' F) c'
    simp [hcov.equivariantV]
  equivariantE g e' := Subtype.ext (by simp [hcov.equivariantE g e'.1])
  equivariantDeg g c' := by
    obtain ⟨v₀', rfl⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge p ⁻¹' F) c'
    let F' := Hom.toEdge p ⁻¹' F
    have hg0 : contractEdgesProj Γ' F' (α g • v₀') =
        contractCoverAction p α hcov F g • contractEdgesProj Γ' F' v₀' :=
      (contractCoverAction_smul_vertex p α hcov F g v₀').symm
    rw [hcov.harmonic.contractDeg_eq_sum_fiber F hg0,
      hcov.harmonic.contractDeg_eq_sum_fiber F rfl]
    let _ : Fintype {u' : Γ'.V // contractEdgesProj Γ' F' u' = contractEdgesProj Γ' F' v₀' ∧
        p.mapV u' = p.mapV v₀'} := Fintype.ofFinite _
    let _ : Fintype {w' : Γ'.V // contractEdgesProj Γ' F' w' =
        contractCoverAction p α hcov F g • contractEdgesProj Γ' F' v₀' ∧
        p.mapV w' = p.mapV (α g • v₀')} := Fintype.ofFinite _
    rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    let eBij : {w' : Γ'.V // contractEdgesProj Γ' F' w' =
          contractCoverAction p α hcov F g • contractEdgesProj Γ' F' v₀' ∧
          p.mapV w' = p.mapV (α g • v₀')} ≃
        {u' : Γ'.V // contractEdgesProj Γ' F' u' = contractEdgesProj Γ' F' v₀' ∧
          p.mapV u' = p.mapV v₀'} :=
      { toFun := fun w' ↦ ⟨α g⁻¹ • w'.1, by
          have hw := congrArg (contractCoverAction p α hcov F g⁻¹ • ·) w'.2.1
          rw [contractCoverAction_smul_vertex, ← mul_smul, ← map_mul, inv_mul_cancel,
            map_one, one_smul] at hw
          exact hw, by rw [hcov.equivariantV, w'.2.2, hcov.equivariantV]⟩
        invFun := fun u' ↦ ⟨α g • u'.1, by
          have hu := congrArg (contractCoverAction p α hcov F g • ·) u'.2.1
          rw [contractCoverAction_smul_vertex] at hu; exact hu,
          by rw [hcov.equivariantV, u'.2.2, hcov.equivariantV]⟩
        left_inv := fun w' ↦ Subtype.ext (by
          dsimp only; rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul])
        right_inv := fun u' ↦ Subtype.ext (by
          dsimp only; rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]) }
    exact Fintype.sum_equiv eBij _ _ fun w' ↦ (hcov.equivariantDeg g⁻¹ w'.1).symm
  transitiveV c c₁' c₂' := by
    obtain ⟨v₁', hv₁'⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge p ⁻¹' F) c₁'.1
    obtain ⟨v₂', hv₂'⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge p ⁻¹' F) c₂'.1
    have hproj : contractEdgesProj Γ F (p.mapV v₁') = contractEdgesProj Γ F (p.mapV v₂') := by
      have h1 := c₁'.2; have h2 := c₂'.2
      rw [← hv₁', Hom.contract_mapV] at h1; rw [← hv₂', Hom.contract_mapV] at h2
      exact h1.trans h2.symm
    obtain ⟨w', hw'_proj, hw'_map⟩ := hcov.harmonic.exists_mem_fiber_of_reachable_restrict F hv₁'
      ((contractEdgesProj_eq_iff Γ F (p.mapV v₁') (p.mapV v₂')).mp hproj)
    obtain ⟨g, hg⟩ := hcov.transitiveV (p.mapV v₂') ⟨w', hw'_map⟩ ⟨v₂', rfl⟩
    exact ⟨g, by rw [← hw'_proj, contractCoverAction_smul_vertex, hg, hv₂']⟩
  freeTransitiveE e e₁' e₂' := by
    obtain ⟨d₁', hd₁'⟩ := (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).edge_surjective e₁'.1
    obtain ⟨d₂', hd₂'⟩ := (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).edge_surjective e₂'.1
    have hto : Hom.toEdge p (Γ'.edge d₁'.1) = Hom.toEdge p (Γ'.edge d₂'.1) := by
      have h12' := congrArg (fun q ↦ (contractEdgesEdgeEquiv Γ F q).1) (e₁'.2.trans e₂'.2.symm)
      rw [Hom.contract_toEdge, Hom.contract_toEdge, ← hd₁', ← hd₂',
        contractEdgesEdgeEquiv_edge, contractEdgesEdgeEquiv_edge] at h12'
      exact h12'
    obtain ⟨g, hg, huniq⟩ := hcov.freeTransitiveE (Hom.toEdge p (Γ'.edge d₁'.1))
      ⟨Γ'.edge d₁'.1, rfl⟩ ⟨Γ'.edge d₂'.1, hto.symm⟩
    refine ⟨g, ?_, fun k hk ↦ huniq k ?_⟩
    · apply (contractEdgesEdgeEquiv Γ' (Hom.toEdge p ⁻¹' F)).injective; apply Subtype.ext
      rwa [contractCoverAction_smul_edge, ← hd₁', ← hd₂', contractEdgesEdgeEquiv_edge,
        contractEdgesEdgeEquiv_edge]
    · have hk' := congrArg (fun q ↦ (contractEdgesEdgeEquiv Γ' (Hom.toEdge p ⁻¹' F) q).1) hk
      rwa [contractCoverAction_smul_edge, ← hd₁', ← hd₂', contractEdgesEdgeEquiv_edge,
        contractEdgesEdgeEquiv_edge] at hk'

/-- A group element `g` stabilizes a contracted vertex `c'` iff for a representative `v₀'` of `c'`,
`α g • v₀'` is reachable from `v₀'` in `Γ'.toGraph.restrict (Hom.toEdge p ⁻¹' F)`. -/
theorem mem_vertexStabilizer_contractCoverAction_iff [Finite Γ'.V] [Finite Γ'.E] [Finite G]
    {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge)
    (c' : (contractEdges Γ' (Hom.toEdge p ⁻¹' F)).V) (g : G) :
    g ∈ vertexStabilizer (contractCoverAction p α hcov F) c' ↔
      ∃ v₀' : Γ'.V, contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v₀' = c' ∧
        (Γ'.toGraph.restrict (Hom.toEdge p ⁻¹' F)).Reachable v₀' (α g • v₀') := by
  rw [mem_vertexStabilizer_iff]
  constructor
  · intro hg
    obtain ⟨v₀', rfl⟩ := contractEdgesProj_surjective Γ' (Hom.toEdge p ⁻¹' F) c'
    rw [contractCoverAction_smul_vertex] at hg
    exact ⟨v₀', rfl,
      (contractEdgesProj_eq_iff Γ' (Hom.toEdge p ⁻¹' F) v₀' (α g • v₀')).mp hg.symm⟩
  · rintro ⟨v₀', rfl, hr⟩
    rw [contractCoverAction_smul_vertex]
    exact ((contractEdgesProj_eq_iff Γ' (Hom.toEdge p ⁻¹' F) v₀' (α g • v₀')).mpr hr).symm

/-- Representative form of `mem_vertexStabilizer_contractCoverAction_iff`. -/
@[grind =] theorem mem_vertexStabilizer_contractCoverAction_mk_iff
    [Finite Γ'.V] [Finite Γ'.E] [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge) (v₀' : Γ'.V) (g : G) :
    g ∈ vertexStabilizer (contractCoverAction p α hcov F)
        (contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v₀') ↔
      (Γ'.toGraph.restrict (Hom.toEdge p ⁻¹' F)).Reachable v₀' (α g • v₀') := by
  rw [mem_vertexStabilizer_iff, contractCoverAction_smul_vertex, eq_comm, contractEdgesProj_eq_iff]

/-- Every vertex stabilizer before contraction is contained in the stabilizer of its contracted
component. -/
theorem vertexStabilizer_le_vertexStabilizer_contractCoverAction [Finite Γ'.V] [Finite Γ'.E]
    [Finite G] {p : Γ'.Hom Γ} {deg : Γ'.V → ℕ} {α : G →* Γ'.Aut}
    (hcov : IsHarmonicCover p deg α) (F : Set Γ.Edge) (v₀' : Γ'.V) :
    vertexStabilizer α v₀' ≤
      vertexStabilizer (contractCoverAction p α hcov F)
        (contractEdgesProj Γ' (Hom.toEdge p ⁻¹' F) v₀') := by
  intro g hg; rw [mem_vertexStabilizer_iff] at hg
  rw [mem_vertexStabilizer_contractCoverAction_mk_iff, hg]; exact Graph.Reachable.refl (by simp)

end CoverContract

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- `Multiplicative (ZMod 2)` is finite. -/
local instance instFiniteMultZModTwoContraction : Finite (Multiplicative (ZMod 2)) :=
  Finite.of_equiv (ZMod 2) Multiplicative.ofAdd

/-- Contracting the unique edge of `segment` on the non-free cover `bananaTwoProj` yields a
1-vertex, 0-edge harmonic `Multiplicative (ZMod 2)`-cover with local degree `2`. -/
private theorem witness_contract_bananaTwoProj :
    let F : Set segment.Edge := {segment.edge (true : segment.E)}
    let F' := Hom.toEdge bananaTwoProj ⁻¹' F
    let α' := contractCoverAction bananaTwoProj bananaTwoAction isHarmonicCover_bananaTwo F
    IsHarmonicCover (Hom.contract bananaTwoProj F)
        (Hom.contractDeg bananaTwoProj (fun _ ↦ 2) F) α' ∧
      Nat.card (contractEdges segment F).V = 1 ∧
      Nat.card (contractEdges segment F).Edge = 0 ∧
      Nat.card (contractEdges bananaTwo F').V = 1 ∧
      Nat.card (contractEdges bananaTwo F').Edge = 0 ∧
      ∀ c' : (contractEdges bananaTwo F').V,
        Hom.contractDeg bananaTwoProj (fun _ ↦ 2) F c' = 2 := by
  intro F F' α'
  let _ : Finite segment.V := inferInstanceAs (Finite Bool)
  let _ : Finite segment.E := inferInstanceAs (Finite Bool)
  have hcov := isHarmonicCover_bananaTwo.contract F
  have hsegV : Nat.card (contractEdges segment F).V = 1 := by
    have hnle : ∀ x : segment.V,
        ¬ segment.toGraph.IsLoopAt (segment.edge (true : segment.E)) x := fun x hx ↦ by
      have h1 := (segment.toGraph_isLink (segment.edge (true : segment.E)) x x).mp hx
      rw [segment.edgeEnds_edge (true : segment.E)] at h1
      rcases Sym2.eq_iff.mp h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact Bool.false_ne_true (by simpa [segment_src, segment_tgt] using h1.trans h2.symm)
    have hcard : Nat.card (contractEdges segment F).V + 1 = Nat.card segment.V :=
      card_contractEdges_singleton_V_of_not_isLoopAt segment hnle
    have hV2 : Nat.card segment.V = 2 := by
      change Nat.card Bool = 2; exact Nat.card_eq_fintype_card.trans Fintype.card_bool
    omega
  have hsegE : Nat.card (contractEdges segment F).Edge = 0 := by
    have hcard : Nat.card (contractEdges segment F).Edge + 1 = Nat.card segment.Edge :=
      card_contractEdges_singleton_edge segment (segment.edge (true : segment.E))
    have h2 := card_E_eq_two_mul_card_edge segment
    have hE2 : Nat.card segment.E = 2 := by
      change Nat.card Bool = 2; exact Nat.card_eq_fintype_card.trans Fintype.card_bool
    omega
  have hF'all : ∀ d' : bananaTwo.E, bananaTwo.edge d' ∈ F' := fun d' ↦ by
    change Hom.toEdge bananaTwoProj (bananaTwo.edge d') ∈ ({segment.edge (true : segment.E)} :
      Set segment.Edge)
    rw [Hom.toEdge_edge, bananaTwoProj_mapE, Set.mem_singleton_iff]
    cases d'.1
    · exact segment.edge_rev (true : segment.E)
    · rfl
  have hbanV : Nat.card (contractEdges bananaTwo F').V = 1 := by
    have huniq : Unique (contractEdges bananaTwo F').V :=
      { default := contractEdgesProj bananaTwo F' false
        uniq := fun c' ↦ by
          obtain ⟨v', rfl⟩ := contractEdgesProj_surjective bananaTwo F' c'
          cases v'
          · rfl
          · exact (contractEdgesProj_src_eq_tgt_of_mem (hF'all (false, false))).symm }
    exact Nat.card_unique
  have hbanE : Nat.card (contractEdges bananaTwo F').Edge = 0 := by
    let _ : IsEmpty (contractEdges bananaTwo F').E := ⟨fun d' ↦ d'.2 (hF'all d'.1)⟩
    have h2 := card_E_eq_two_mul_card_edge (contractEdges bananaTwo F')
    rw [Nat.card_of_isEmpty] at h2; omega
  refine ⟨hcov, hsegV, hsegE, hbanV, hbanE, fun c' ↦ ?_⟩
  obtain ⟨v₀', rfl⟩ := contractEdgesProj_surjective bananaTwo F' c'
  rw [isHarmonicCover_bananaTwo.harmonic.contractDeg_eq_sum_fiber F rfl]
  have hsing : {w' : bananaTwo.V | contractEdgesProj bananaTwo F' w' =
      contractEdgesProj bananaTwo F' v₀' ∧ bananaTwoProj.mapV w' = bananaTwoProj.mapV v₀'} =
      {v₀'} := by
    ext w'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, bananaTwoProj_mapV]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ rfl, h⟩⟩
  rw [hsing, finsum_mem_singleton]

/-- A 2-vertex 2-edge lollipop Serre graph: `Sum.inl` bridges `false` and `true`; `Sum.inr` is a
loop at `true`. -/
@[expose] def lollipopTwo : SerreGraph.{0, 0} where
  V := Bool
  E := Bool ⊕ Bool
  src e := Sum.elim id (fun _ ↦ true) e
  rev e := Sum.elim (fun b ↦ Sum.inl (!b)) (fun b ↦ Sum.inr (!b)) e
  rev_rev e := by rcases e with b | b <;> simp
  rev_ne e h := by rcases e with b | b <;> simp at h

/-- `lollipopTwo` has finitely many vertices. -/
instance instFiniteLollipopTwoV : Finite lollipopTwo.V := inferInstanceAs (Finite Bool)

/-- `lollipopTwo` has finitely many darts. -/
instance instFiniteLollipopTwoE : Finite lollipopTwo.E := inferInstanceAs (Finite (Bool ⊕ Bool))

/-- `lollipopTwo` is connected. -/
theorem lollipopTwo_connected : lollipopTwo.Connected := by
  rw [lollipopTwo.connected_iff, lollipopTwo.preconnected_iff]
  refine ⟨⟨false⟩, fun a b ↦ ?_⟩
  cases a <;> cases b <;>
    first | exact ⟨.nil⟩ | exact ⟨(lollipopTwo.dart (Sum.inl false)).toPath⟩ |
      exact ⟨(lollipopTwo.dart (Sum.inl true)).toPath⟩

/-- Gain assignment on `lollipopTwo` trivial on the bridge and `ofAdd 1` on the loop. -/
@[expose] def lollipopGain : lollipopTwo.E → Multiplicative (ZMod 2) :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2))

/-- `lollipopGain` is a valid `Multiplicative (ZMod 2)`-gain assignment on `lollipopTwo`. -/
theorem isGainAssignment_lollipopGain : lollipopTwo.IsGainAssignment lollipopGain := by
  intro e; rcases e with b | b
  · simp [lollipopGain, lollipopTwo]
  · change Multiplicative.ofAdd (1 : ZMod 2) = (Multiplicative.ofAdd (1 : ZMod 2))⁻¹; decide

/-- Contracting the loop edge on the 2-edge free cover of `lollipopTwo` collapses the two preimage
vertices over `true` into one vertex of local degree `2` with full `ZMod 2` stabilizer, while
leaving the surviving nonloop edge and global degree `2` intact. -/
private theorem witness_contract_lollipop_loop :
    let hψ := isGainAssignment_lollipopGain
    let Γ' := lollipopTwo.derivedGraph lollipopGain hψ
    let p := lollipopTwo.derivedProj hψ
    let α := lollipopTwo.derivedDeckHom hψ
    let F : Set lollipopTwo.Edge := {lollipopTwo.edge (Sum.inr false : lollipopTwo.E)}
    let F' := Hom.toEdge p ⁻¹' F
    let α' := contractCoverAction p α (isHarmonicCover_derivedProj lollipopTwo hψ) F
    let c_true : (contractEdges Γ' F').V := contractEdgesProj Γ' F' (1, true)
    IsHarmonicCover (Hom.contract p F) (Hom.contractDeg p (fun _ ↦ 1) F) α' ∧
      (contractEdges lollipopTwo F).Connected ∧
      Nat.card (contractEdges lollipopTwo F).V = 2 ∧
      Nat.card (contractEdges lollipopTwo F).Edge = 1 ∧
      genus (contractEdges lollipopTwo F) = 0 ∧
      Nat.card (contractEdges Γ' F').Edge = 2 ∧
      Hom.contractDeg p (fun _ ↦ 1) F c_true = 2 ∧
      (vertexStabilizer α (1, true) <
        vertexStabilizer α' c_true) ∧
      ∀ c : (contractEdges lollipopTwo F).V,
        (∑ᶠ c' ∈ {c' : (contractEdges Γ' F').V | (Hom.contract p F).mapV c' = c},
          Hom.contractDeg p (fun _ ↦ 1) F c') = 2 := by
  intro hψ Γ' p α F F' α' c_true
  have hcov := isHarmonicCover_derivedProj lollipopTwo hψ
  have hcov_c := hcov.contract F
  have hG2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  have hloop : lollipopTwo.toGraph.IsLoopAt
      (lollipopTwo.edge (Sum.inr false : lollipopTwo.E)) true :=
    (lollipopTwo.toGraph_isLink (lollipopTwo.edge (Sum.inr false : lollipopTwo.E)) true true).mpr
      ((lollipopTwo.edgeEnds_edge (Sum.inr false : lollipopTwo.E)).trans rfl)
  have hbaseConn := Connected.contractEdges lollipopTwo_connected F
  have hbaseV : Nat.card (contractEdges lollipopTwo F).V = 2 := by
    rw [card_contractEdges_singleton_V_of_isLoopAt lollipopTwo hloop]
    change Nat.card Bool = 2; exact Nat.card_eq_fintype_card.trans Fintype.card_bool
  have hbaseE : Nat.card (contractEdges lollipopTwo F).Edge = 1 := by
    have hcard : Nat.card (contractEdges lollipopTwo F).Edge + 1 = Nat.card lollipopTwo.Edge :=
      card_contractEdges_singleton_edge lollipopTwo
        (lollipopTwo.edge (Sum.inr false : lollipopTwo.E))
    have h2 := card_E_eq_two_mul_card_edge lollipopTwo
    have hE4 : Nat.card lollipopTwo.E = 4 := by
      change Nat.card (Bool ⊕ Bool) = 4
      rw [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_bool]
    omega
  have hbaseGenus : genus (contractEdges lollipopTwo F) = 0 := by rw [genus_def, hbaseE, hbaseV]
  have hlink_true : (Γ'.toGraph.restrict F').Reachable (1, true)
      (Multiplicative.ofAdd (1 : ZMod 2), true) := by
    let d : Γ'.E := (1, Sum.inr false)
    have hdF : Γ'.edge d ∈ F' := by
      change Hom.toEdge p (Γ'.edge d) ∈ F; rw [Hom.toEdge_edge, derivedProj_mapE]; rfl
    have htgt : Γ'.tgt d = (Multiplicative.ofAdd (1 : ZMod 2), true) := by
      rw [derivedGraph_tgt]; refine Prod.ext ?_ rfl
      simp only [d, lollipopGain, Sum.elim_inr, one_mul]
    exact htgt ▸ Graph.IsLink.reachable ⟨hdF, Γ'.toGraph_isLink_edge_src_tgt d⟩
  have hdeg_true : Hom.contractDeg p (fun _ ↦ 1) F c_true = 2 := by
    rw [hcov.harmonic.contractDeg_eq_sum_fiber F rfl]
    let u₁ : Γ'.V := (1, true)
    let u₂ : Γ'.V := (Multiplicative.ofAdd (1 : ZMod 2), true)
    have hset : {w' : Γ'.V | contractEdgesProj Γ' F' w' = c_true ∧ p.mapV w' = p.mapV u₁} =
        {u₁, u₂} := by
      ext ⟨g, b⟩
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, hb⟩ ↦ ?_, ?_⟩
      · have hb' : b = true := hb; subst hb'
        rcases eq_or_ne g.toAdd 0 with h0 | h1
        · exact Or.inl (Prod.ext (Multiplicative.toAdd.injective h0) rfl)
        · have hz : g.toAdd = 1 :=
            ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) g.toAdd).resolve_left h1
          exact Or.inr (Prod.ext (Multiplicative.toAdd.injective hz) rfl)
      · rintro (h | h)
        · exact ⟨by rw [h], congrArg Prod.snd h⟩
        · exact ⟨by rw [h]; exact ((contractEdgesProj_eq_iff Γ' F' _ _).mpr hlink_true).symm,
            congrArg Prod.snd h⟩
    change ∑ᶠ w' ∈
        {w' : Γ'.V | contractEdgesProj Γ' F' w' = c_true ∧ p.mapV w' = p.mapV u₁}, 1 = 2
    have hne : u₁ ≠ u₂ := fun h ↦
      (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1) (congrArg Prod.fst h)
    rw [hset, finsum_mem_insert _ hne (Set.finite_singleton _), finsum_mem_singleton]
  have hstab_strict : vertexStabilizer α (1, true) <
      vertexStabilizer α' c_true := by
    refine lt_of_le_of_ne
      (vertexStabilizer_le_vertexStabilizer_contractCoverAction hcov F (1, true)) fun hEq ↦ ?_
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈
        vertexStabilizer α' c_true := by
      rw [mem_vertexStabilizer_contractCoverAction_mk_iff]
      simpa [α, derivedDeckHom_smul_vertex] using hlink_true
    rw [← hEq, mem_vertexStabilizer_iff, derivedDeckHom_smul_vertex] at hmem
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
      (mul_right_cancel ((congrArg Prod.fst hmem).trans (one_mul 1).symm))
  have hcovE : Nat.card (contractEdges Γ' F').Edge = 2 := by
    have heqv : (contractEdges Γ' F').Edge ≃
        {e' : Γ'.Edge // Hom.toEdge p e' = lollipopTwo.edge (Sum.inl false : lollipopTwo.E)} :=
      (contractEdgesEdgeEquiv Γ' F').trans
        (Equiv.subtypeEquivRight fun e' ↦ by
          obtain ⟨⟨g, d⟩, rfl⟩ := Γ'.edge_surjective e'
          change (Hom.toEdge p (Γ'.edge (g, d)) ∉ F ↔
            Hom.toEdge p (Γ'.edge (g, d)) = lollipopTwo.edge (Sum.inl false : lollipopTwo.E))
          rw [Hom.toEdge_edge, derivedProj_mapE, Set.mem_singleton_iff]
          change (¬ lollipopTwo.edge d = lollipopTwo.edge (Sum.inr false : lollipopTwo.E) ↔
            lollipopTwo.edge d = lollipopTwo.edge (Sum.inl false : lollipopTwo.E))
          rw [lollipopTwo.edge_eq_iff d (Sum.inr false : lollipopTwo.E),
            lollipopTwo.edge_eq_iff d (Sum.inl false : lollipopTwo.E)]
          rcases d with b | b <;> cases b <;> simp [lollipopTwo])
    have hsum := hcov.harmonic.sum_fiber_deg_eq_card_edge_fiber lollipopTwo_connected
      false (lollipopTwo.edge (Sum.inl false : lollipopTwo.E))
    rw [hcov.globalDeg false, hG2] at hsum
    exact (Nat.card_congr heqv).trans hsum.symm
  exact ⟨hcov_c, hbaseConn, hbaseV, hbaseE, hbaseGenus, hcovE, hdeg_true, hstab_strict,
    fun c ↦ by rw [hcov_c.globalDeg c, hG2]⟩

end Witnesses

end PaperLib.HarmonicCover
