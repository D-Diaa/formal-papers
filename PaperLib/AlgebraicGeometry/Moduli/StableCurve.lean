module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Perm
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Clutching
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Iso

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import TauCeti.Data.Fin.Rev

/-!
# Deligne–Mumford Boundary Strata, Half-Edge Automorphism Groups, and Brill–Noether Slope Numerics

In the Deligne–Mumford compactification $\overline{\mathcal{M}}_{g, I}$ of stable $I$-pointed
curves of arithmetic genus $g$ in the stable range $2g - 2 + |I| > 0$, boundary strata correspond
to isomorphism classes of stable dual graphs `G : TauCeti.DualGraph ι`, and Knudsen's gluing map is
generically a torsor under the half-edge automorphism group `TauCeti.DualGraph.HalfEdgeAut G`.

## Main declarations

* `TauCeti.DualGraph.instGroupIso`, `TauCeti.DualGraph.instFiniteIso`,
  `TauCeti.DualGraph.HalfEdgeAut`, `TauCeti.DualGraph.toGraphAutHom`, `TauCeti.DualGraph.IsLoop`,
  `TauCeti.DualGraph.loopFinset`: graph and half-edge automorphism groups, forgetful homomorphism,
  and loop edges.
* `TauCeti.DualGraph.stratumDim`, `TauCeti.DualGraph.IsMaximalDegenerate`,
  `TauCeti.DualGraph.IsStable.three_le_three_mul_genus_add_valence_add_numMarkings`,
  `TauCeti.DualGraph.IsStable.stratumDim_add_card_edge_add_three`,
  `TauCeti.DualGraph.IsStable.stratumDim_eq`, `TauCeti.DualGraph.stratumDim_clutch`,
  `TauCeti.DualGraph.stratumDim_selfClutch`, `TauCeti.DualGraph.IsStable.maxDegenerate_tfae`,
  `TauCeti.DualGraph.IsMaximalDegenerate.card_vertex_add_two`: boundary stratum dimension,
  codimension law, clutching additivity, and `List.TFAE` maximal degeneration equivalence.
* `TauCeti.DualGraph.surjective_toGraphAutHom`, `TauCeti.DualGraph.kerToGraphAutMulEquiv`,
  `TauCeti.DualGraph.card_halfEdgeAut`,
  `TauCeti.DualGraph.card_vertex_eq_one_or_two_of_card_edge_eq_one`,
  `TauCeti.DualGraph.card_halfEdgeAut_of_card_edge_eq_one_of_card_vertex_eq_one`,
  `TauCeti.DualGraph.bijective_toGraphAutHom_of_card_edge_eq_one_of_card_vertex_eq_two`,
  `TauCeti.DualGraph.card_halfEdgeAut_eq_two_of_card_edge_eq_one_of_isEmpty_of_genus_eq`,
  `TauCeti.DualGraph.card_halfEdgeAut_eq_one_of_card_edge_eq_one_of_nonempty_or_genus_ne`:
  loop-flip exact sequence and codimension-one (`|E| = 1`) dichotomy.
* `AlgebraicGeometry.brillNoetherSlope`,
  `AlgebraicGeometry.mumford_canonical_add_hodge_sub_boundary`,
  `AlgebraicGeometry.mumford_canonical_eq_smul_add_hodge`,
  `AlgebraicGeometry.mumford_canonical_decomp`,
  `AlgebraicGeometry.pos_thirteen_sub_two_mul_div_iff`,
  `AlgebraicGeometry.brillNoetherSlope_lt_thirteen_div_two_iff`,
  `AlgebraicGeometry.brillNoetherSlope_eq_thirteen_div_two_iff`,
  `AlgebraicGeometry.brillNoetherSlope_gt_thirteen_div_two_iff`,
  `AlgebraicGeometry.two_le_and_brillNoetherSlope_gt_thirteen_div_two_iff`,
  `TauCeti.DualGraph.singleLoopGraph`, `TauCeti.DualGraph.dumbbellGraph`,
  `TauCeti.DualGraph.bridgeGraph`: Mumford canonical decomposition, Harris–Mumford slope threshold,
  and `[Nontrivial]` dual-graph witnesses.
-/

@[expose] public section

namespace TauCeti.DualGraph

open Finset Function

universe u u' u₁ u₂ v w

/-! ### 1. Graph automorphisms, half-edge automorphisms, and loop edges -/

section Automorphisms

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Multiplication on `G.Iso G` by composition `(φ * ψ) v = φ (ψ v)` (`ψ.trans φ`). -/
instance instMulIso : Mul (G.Iso G) where mul φ ψ := ψ.trans φ

/-- Identity dual-graph automorphism `Iso.refl G` on `G.Iso G`. -/
instance instOneIso : One (G.Iso G) where one := Iso.refl G

/-- Inverse dual-graph automorphism `Iso.symm` on `G.Iso G`. -/
instance instInvIso : Inv (G.Iso G) where inv := Iso.symm

/-- Definitional equation for multiplication on `G.Iso G` as composition `ψ.trans φ`. -/
lemma Iso.mul_def {G : DualGraph.{u, v} ι} (φ ψ : G.Iso G) : φ * ψ = ψ.trans φ := rfl

/-- Definitional equation for the identity element of `G.Iso G` as `Iso.refl G`. -/
lemma Iso.one_def (G : DualGraph.{u, v} ι) : (1 : G.Iso G) = Iso.refl G := rfl

/-- Definitional equation for inversion on `G.Iso G` as `Iso.symm`. -/
lemma Iso.inv_def {G : DualGraph.{u, v} ι} (φ : G.Iso G) : φ⁻¹ = φ.symm := rfl

/-- Vertex permutation of a product `φ * ψ` in `G.Iso G`. -/
@[simp, grind =] theorem Iso.mul_vertexEquiv {G : DualGraph.{u, v} ι} (φ ψ : G.Iso G) :
    (φ * ψ).vertexEquiv = φ.vertexEquiv * ψ.vertexEquiv := by ext x; simp [Iso.mul_def]

/-- Edge permutation of a product `φ * ψ` in `G.Iso G`. -/
@[simp, grind =] theorem Iso.mul_edgeEquiv {G : DualGraph.{u, v} ι} (φ ψ : G.Iso G) :
    (φ * ψ).edgeEquiv = φ.edgeEquiv * ψ.edgeEquiv := by ext e; simp [Iso.mul_def]

/-- Vertex permutation of the identity automorphism `1 : G.Iso G`. -/
@[simp, grind =] theorem Iso.one_vertexEquiv (G : DualGraph.{u, v} ι) :
    (1 : G.Iso G).vertexEquiv = 1 := by ext x; simp [Iso.one_def]

/-- Edge permutation of the identity automorphism `1 : G.Iso G`. -/
@[simp, grind =] theorem Iso.one_edgeEquiv (G : DualGraph.{u, v} ι) :
    (1 : G.Iso G).edgeEquiv = 1 := by ext e; simp [Iso.one_def]

/-- Vertex permutation of the inverse automorphism `φ⁻¹` in `G.Iso G`. -/
@[simp, grind =] theorem Iso.inv_vertexEquiv {G : DualGraph.{u, v} ι} (φ : G.Iso G) :
    φ⁻¹.vertexEquiv = φ.vertexEquiv⁻¹ := by ext x; simp [Iso.inv_def]

/-- Edge permutation of the inverse automorphism `φ⁻¹` in `G.Iso G`. -/
@[simp, grind =] theorem Iso.inv_edgeEquiv {G : DualGraph.{u, v} ι} (φ : G.Iso G) :
    φ⁻¹.edgeEquiv = φ.edgeEquiv⁻¹ := by ext e; simp [Iso.inv_def]

/-- Group structure on `G.Iso G` under composition `φ * ψ = ψ.trans φ`. -/
instance instGroupIso : Group (G.Iso G) where
  mul_assoc _ _ _ := by ext <;> simp [mul_assoc]
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  inv_mul_cancel _ := by ext <;> simp

/-- Isomorphisms between dual graphs form a finite type, injected into pairs of vertex and edge
equivalences. -/
instance instFiniteIso {H : DualGraph.{u', v} ι} : Finite (G.Iso H) :=
  Finite.of_injective (fun f : G.Iso H ↦ (f.vertexEquiv, f.edgeEquiv)) fun _ _ h ↦ by
    ext x
    · exact Equiv.congr_fun (Prod.mk.inj h).1 x
    · exact Equiv.congr_fun (Prod.mk.inj h).2 x

/-- Computable `Fintype` structure on `G.Iso H` when `[Fintype ι]`. -/
instance instFintypeIso {H : DualGraph.{u', v} ι} [Fintype ι] :
    Fintype (G.Iso H) :=
  Fintype.ofEquiv {t : (G.Vertex ≃ H.Vertex) × (G.Edge ≃ H.Edge) //
    (∀ e, H.ends (t.2 e) = (G.ends e).map t.1) ∧ (∀ v, H.genus (t.1 v) = G.genus v) ∧
      ∀ a, t.1 (G.marking a) = H.marking a}
    ⟨fun ⟨t, h1, h2, h3⟩ ↦ ⟨t.1, t.2, h1, h2, h3⟩,
     fun f ↦ ⟨(f.vertexEquiv, f.edgeEquiv), f.ends_edgeEquiv, f.genus_vertexEquiv,
       f.vertexEquiv_marking⟩, fun ⟨_, _, _, _⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- A **half-edge automorphism** of a dual graph `G` consists of permutations of `G.Vertex` and
`G.Edge` together with branch permutations `branchPerm e : Equiv.Perm (Fin 2)` intertwining
`G.endpoint`, preserving vertex genera, and fixing every marking vertex. -/
@[ext]
structure HalfEdgeAut (G : DualGraph.{u, v} ι) where
  /-- The permutation of the vertices of `G`. -/
  vertexEquiv : Equiv.Perm G.Vertex
  /-- The permutation of the edges of `G`. -/
  edgeEquiv : Equiv.Perm G.Edge
  /-- The branch permutation on `Fin 2` attached to each edge of `G`. -/
  branchPerm : G.Edge → Equiv.Perm (Fin 2)
  /-- Branch-level compatibility with the endpoint map `G.endpoint`. -/
  endpoint_edgeEquiv (e : G.Edge) (i : Fin 2) :
    G.endpoint (edgeEquiv e) (branchPerm e i) = vertexEquiv (G.endpoint e i)
  /-- Preservation of component genera. -/
  genus_vertexEquiv (v : G.Vertex) : G.genus (vertexEquiv v) = G.genus v
  /-- Preservation of marked components. -/
  vertexEquiv_marking (a : ι) : vertexEquiv (G.marking a) = G.marking a

attribute [simp] HalfEdgeAut.endpoint_edgeEquiv HalfEdgeAut.genus_vertexEquiv
  HalfEdgeAut.vertexEquiv_marking

namespace HalfEdgeAut

variable {G : DualGraph.{u, v} ι}

/-- Composition of half-edge automorphisms, twisting branch permutations along `φ.edgeEquiv`. -/
instance instMul : Mul (HalfEdgeAut G) where
  mul φ' φ := ⟨φ'.vertexEquiv * φ.vertexEquiv, φ'.edgeEquiv * φ.edgeEquiv,
    fun e ↦ φ'.branchPerm (φ.edgeEquiv e) * φ.branchPerm e,
    fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Identity half-edge automorphism of `G`. -/
instance instOne : One (HalfEdgeAut G) where
  one := ⟨1, 1, fun _ ↦ 1, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Inverse of a half-edge automorphism of `G`. -/
instance instInv : Inv (HalfEdgeAut G) where
  inv φ := ⟨φ.vertexEquiv⁻¹, φ.edgeEquiv⁻¹, fun e ↦ (φ.branchPerm (φ.edgeEquiv⁻¹ e))⁻¹,
    fun e i ↦ φ.vertexEquiv.injective <| by
      simpa using (φ.endpoint_edgeEquiv (φ.edgeEquiv⁻¹ e)
        ((φ.branchPerm (φ.edgeEquiv⁻¹ e))⁻¹ i)).symm,
    fun v ↦ by simpa using (φ.genus_vertexEquiv (φ.vertexEquiv⁻¹ v)).symm,
    fun _ ↦ φ.vertexEquiv.injective (by simp)⟩

/-- Definitional equation for multiplication in `HalfEdgeAut G`. -/
lemma mul_def (φ' φ : HalfEdgeAut G) :
    φ' * φ = ⟨φ'.vertexEquiv * φ.vertexEquiv, φ'.edgeEquiv * φ.edgeEquiv,
      fun e ↦ φ'.branchPerm (φ.edgeEquiv e) * φ.branchPerm e, (φ' * φ).endpoint_edgeEquiv,
      (φ' * φ).genus_vertexEquiv, (φ' * φ).vertexEquiv_marking⟩ := rfl

/-- Definitional equation for the identity element of `HalfEdgeAut G`. -/
lemma one_def :
    (1 : HalfEdgeAut G) = ⟨1, 1, fun _ ↦ 1, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Vertex permutation of a product `φ' * φ` in `HalfEdgeAut G`. -/
@[simp, grind =] theorem mul_vertexEquiv (φ' φ : HalfEdgeAut G) :
    (φ' * φ).vertexEquiv = φ'.vertexEquiv * φ.vertexEquiv := rfl

/-- Edge permutation of a product `φ' * φ` in `HalfEdgeAut G`. -/
@[simp, grind =] theorem mul_edgeEquiv (φ' φ : HalfEdgeAut G) :
    (φ' * φ).edgeEquiv = φ'.edgeEquiv * φ.edgeEquiv := rfl

/-- Twisted branch permutation of a product `φ' * φ` in `HalfEdgeAut G` at edge `e`. -/
@[simp, grind =] theorem mul_branchPerm (φ' φ : HalfEdgeAut G) (e : G.Edge) :
    (φ' * φ).branchPerm e = φ'.branchPerm (φ.edgeEquiv e) * φ.branchPerm e := rfl

/-- Vertex permutation of the identity element `1 : HalfEdgeAut G`. -/
@[simp, grind =] theorem one_vertexEquiv : (1 : HalfEdgeAut G).vertexEquiv = 1 := rfl

/-- Edge permutation of the identity element `1 : HalfEdgeAut G`. -/
@[simp, grind =] theorem one_edgeEquiv : (1 : HalfEdgeAut G).edgeEquiv = 1 := rfl

/-- Branch permutation of the identity element `1 : HalfEdgeAut G` at edge `e`. -/
@[simp, grind =] theorem one_branchPerm (e : G.Edge) : (1 : HalfEdgeAut G).branchPerm e = 1 := rfl

/-- Vertex permutation of the inverse `φ⁻¹` in `HalfEdgeAut G`. -/
@[simp, grind =] theorem inv_vertexEquiv (φ : HalfEdgeAut G) :
    φ⁻¹.vertexEquiv = φ.vertexEquiv⁻¹ := rfl

/-- Edge permutation of the inverse `φ⁻¹` in `HalfEdgeAut G`. -/
@[simp, grind =] theorem inv_edgeEquiv (φ : HalfEdgeAut G) :
    φ⁻¹.edgeEquiv = φ.edgeEquiv⁻¹ := rfl

/-- Branch permutation of the inverse `φ⁻¹` in `HalfEdgeAut G` at edge `e`. -/
@[simp, grind =] theorem inv_branchPerm (φ : HalfEdgeAut G) (e : G.Edge) :
    φ⁻¹.branchPerm e = (φ.branchPerm (φ.edgeEquiv⁻¹ e))⁻¹ := rfl

/-- Group structure on `HalfEdgeAut G` under twisted semidirect composition. -/
instance instGroup : Group (HalfEdgeAut G) where
  mul_assoc _ _ _ := by ext <;> simp [mul_assoc]
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  inv_mul_cancel _ := by ext <;> simp

/-- `HalfEdgeAut G` is always a finite group, regardless of whether `ι` is finite. -/
instance instFinite : Finite (HalfEdgeAut G) :=
  Finite.of_injective (fun φ : HalfEdgeAut G ↦ (φ.vertexEquiv, φ.edgeEquiv, φ.branchPerm))
    fun _ _ h ↦ by
      rcases Prod.mk.inj h with ⟨hV, h2⟩
      rcases Prod.mk.inj h2 with ⟨hE, hB⟩
      ext x
      · exact Equiv.congr_fun hV x
      · exact Equiv.congr_fun hE x
      · rename_i i; exact congrArg Fin.val (Equiv.congr_fun (congrFun hB x) i)

/-- Computable `Fintype` instance on `HalfEdgeAut G` when `[Fintype ι]`. -/
instance instFintype [Fintype ι] : Fintype (HalfEdgeAut G) :=
  Fintype.ofEquiv {t : Equiv.Perm G.Vertex × Equiv.Perm G.Edge × (G.Edge → Equiv.Perm (Fin 2)) //
    (∀ e i, G.endpoint (t.2.1 e) (t.2.2 e i) = t.1 (G.endpoint e i)) ∧
      (∀ v, G.genus (t.1 v) = G.genus v) ∧ ∀ a, t.1 (G.marking a) = G.marking a}
    ⟨fun ⟨t, h1, h2, h3⟩ ↦ ⟨t.1, t.2.1, t.2.2, h1, h2, h3⟩,
     fun φ ↦ ⟨(φ.vertexEquiv, φ.edgeEquiv, φ.branchPerm), φ.endpoint_edgeEquiv,
       φ.genus_vertexEquiv, φ.vertexEquiv_marking⟩, fun ⟨_, _, _, _⟩ ↦ rfl, fun _ ↦ rfl⟩

end HalfEdgeAut

/-- Forgetful group homomorphism `HalfEdgeAut G →* G.Iso G` forgetting branch permutations. -/
def toGraphAutHom : HalfEdgeAut G →* G.Iso G where
  toFun φ := ⟨φ.vertexEquiv, φ.edgeEquiv, fun e ↦ by
    rw [ends_def, ends_def, Sym2.map_mk, ← φ.endpoint_edgeEquiv e 0,
      ← φ.endpoint_edgeEquiv e 1, Sym2.eq_iff]
    have hne : φ.branchPerm e 0 ≠ φ.branchPerm e 1 := (φ.branchPerm e).injective.ne (by decide)
    rcases Fin.fin_two_eq_or_eq_rev 0 (φ.branchPerm e 0) with h0 | h0 <;>
      rcases Fin.fin_two_eq_or_eq_rev 0 (φ.branchPerm e 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact .inl ⟨h0.symm ▸ rfl, h1.symm ▸ rfl⟩
    · exact .inr ⟨h1.symm ▸ rfl, h0.symm ▸ rfl⟩
    · exact absurd (h0.trans h1.symm) hne,
    φ.genus_vertexEquiv, φ.vertexEquiv_marking⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

/-- Definitional characterization of `toGraphAutHom G φ` on vertex and edge permutations. -/
lemma toGraphAutHom_def (φ : HalfEdgeAut G) :
    (toGraphAutHom G φ).vertexEquiv = φ.vertexEquiv ∧
      (toGraphAutHom G φ).edgeEquiv = φ.edgeEquiv := ⟨rfl, rfl⟩

/-- `toGraphAutHom G` preserves the underlying vertex permutation. -/
@[simp, grind =] theorem toGraphAutHom_vertexEquiv (φ : HalfEdgeAut G) :
    (toGraphAutHom G φ).vertexEquiv = φ.vertexEquiv := rfl

/-- `toGraphAutHom G` preserves the underlying edge permutation. -/
@[simp, grind =] theorem toGraphAutHom_edgeEquiv (φ : HalfEdgeAut G) :
    (toGraphAutHom G φ).edgeEquiv = φ.edgeEquiv := rfl

/-- An edge `e` of `G` is a **loop** if both branches `0` and `1` attach to the same vertex. -/
def IsLoop (e : G.Edge) : Prop := G.endpoint e 0 = G.endpoint e 1

/-- Definitional equation for `G.IsLoop e`. -/
lemma isLoop_def (e : G.Edge) : G.IsLoop e = (G.endpoint e 0 = G.endpoint e 1) := rfl

/-- Characterization of a loop edge `G.IsLoop e` as equality of its two endpoints. -/
@[simp, grind =] theorem isLoop_iff {G : DualGraph.{u, v} ι} {e : G.Edge} :
    G.IsLoop e ↔ G.endpoint e 0 = G.endpoint e 1 := Iff.rfl

/-- Decidability of `G.IsLoop e` inherited from `DecidableEq G.Vertex`. -/
instance instDecidablePredIsLoop : DecidablePred G.IsLoop :=
  fun e ↦ inferInstanceAs (Decidable (G.endpoint e 0 = G.endpoint e 1))

/-- The finite set $L(\mathbb{G}) \subseteq E(\mathbb{G})$ of loop edges of `G`. -/
def loopFinset : Finset G.Edge := Finset.univ.filter fun e ↦ G.endpoint e 0 = G.endpoint e 1

/-- Definitional equation for `G.loopFinset` as the filtered finset of loop edges. -/
lemma loopFinset_def :
    G.loopFinset = Finset.univ.filter (fun e ↦ G.endpoint e 0 = G.endpoint e 1) := rfl

/-- Membership in `G.loopFinset` is equivalent to `G.IsLoop e`. -/
@[simp, grind =] theorem mem_loopFinset_iff {G : DualGraph.{u, v} ι} {e : G.Edge} :
    e ∈ G.loopFinset ↔ G.IsLoop e := by simp [loopFinset_def]

/-- Dual-graph isomorphisms transport loop edges to loop edges. -/
@[grind =] theorem Iso.isLoop_edgeEquiv_iff {G : DualGraph.{u, v} ι}
    {H : DualGraph.{u', v} ι} (f : G.Iso H) {e : G.Edge} :
    H.IsLoop (f.edgeEquiv e) ↔ G.IsLoop e := by
  rw [isLoop_iff, isLoop_iff]
  rcases Sym2.eq_iff.mp (f.mk_endpoint_edgeEquiv e) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1, f.vertexEquiv.injective.eq_iff]
  · rw [h0, h1, eq_comm, f.vertexEquiv.injective.eq_iff]

/-- Isomorphic dual graphs have equinumerous loop finsets. -/
theorem Iso.card_loopFinset_eq {G : DualGraph.{u, v} ι} {H : DualGraph.{u', v} ι} (f : G.Iso H) :
    G.loopFinset.card = H.loopFinset.card := by
  refine Finset.card_bij (fun e _ ↦ f.edgeEquiv e)
    (fun e he ↦ mem_loopFinset_iff.mpr (f.isLoop_edgeEquiv_iff.mpr (mem_loopFinset_iff.mp he)))
    (fun _ _ _ _ h ↦ f.edgeEquiv.injective h) fun e' he' ↦
    ⟨f.edgeEquiv.symm e', mem_loopFinset_iff.mpr ?_, by simp⟩
  simpa using f.symm.isLoop_edgeEquiv_iff.mpr (mem_loopFinset_iff.mp he')

end Automorphisms

/-! ### 2. Boundary stratum dimension, codimension law, clutching additivity, and maximal strata -/

section StratumDim

variable {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]

/-- The **boundary stratum dimension**
$\dim_{\mathrm{str}}(\mathbb{G}) = \sum_{v \in V(\mathbb{G})} (3g(v) + \mathrm{val}(v) + n(v) - 3)$
of a dual graph `G` with finite marking set `ι`. -/
def stratumDim (G : DualGraph.{u, v} ι) : ℕ :=
  ∑ v : G.Vertex, (3 * G.genus v + G.valence v + G.numMarkings v - 3)

/-- Definitional equation for the boundary stratum dimension `G.stratumDim`. -/
lemma stratumDim_def (G : DualGraph.{u, v} ι) :
    G.stratumDim = ∑ v : G.Vertex, (3 * G.genus v + G.valence v + G.numMarkings v - 3) := rfl

/-- A dual graph `G` is **maximally degenerate** if `G.IsStable` and `G.stratumDim = 0`. -/
def IsMaximalDegenerate (G : DualGraph.{u, v} ι) : Prop := G.IsStable ∧ G.stratumDim = 0

/-- Definitional equation for `G.IsMaximalDegenerate`. -/
lemma isMaximalDegenerate_def (G : DualGraph.{u, v} ι) :
    G.IsMaximalDegenerate = (G.IsStable ∧ G.stratumDim = 0) := rfl

/-- A dual graph `G` is maximally degenerate iff it is stable and has `G.stratumDim = 0`. -/
@[grind =] theorem isMaximalDegenerate_iff {G : DualGraph.{u, v} ι} :
    G.IsMaximalDegenerate ↔ G.IsStable ∧ G.stratumDim = 0 := Iff.rfl

/-- Dual-graph isomorphisms preserve `stratumDim`. -/
theorem Iso.stratumDim_eq {G : DualGraph.{u, v} ι} {H : DualGraph.{u', v} ι} (f : G.Iso H) :
    G.stratumDim = H.stratumDim := by
  rw [stratumDim_def, stratumDim_def, ← f.vertexEquiv.sum_comp]; simp

/-- Dual-graph isomorphisms preserve `IsMaximalDegenerate`. -/
theorem Iso.isMaximalDegenerate_iff {G : DualGraph.{u, v} ι} {H : DualGraph.{u', v} ι}
    (f : G.Iso H) : G.IsMaximalDegenerate ↔ H.IsMaximalDegenerate := by
  rw [DualGraph.isMaximalDegenerate_iff, DualGraph.isMaximalDegenerate_iff,
    f.isStable_iff, f.stratumDim_eq]

/-- Reindexing markings along an equivalence preserves `stratumDim`. -/
@[simp] theorem stratumDim_reindex_equiv (G : DualGraph.{u, v} ι) (e : κ ≃ ι) :
    (G.reindex e).stratumDim = G.stratumDim := by simp [stratumDim_def]

/-- Reindexing markings along an equivalence preserves `IsMaximalDegenerate`. -/
theorem isMaximalDegenerate_reindex_equiv_iff (G : DualGraph.{u, v} ι) (e : κ ≃ ι) :
    (G.reindex e).IsMaximalDegenerate ↔ G.IsMaximalDegenerate := by simp [isMaximalDegenerate_iff]

/-- Every vertex of a stable dual graph satisfies
`3 ≤ 3 * G.genus v + G.valence v + G.numMarkings v`, guarding `G.stratumDim` against clamping. -/
theorem IsStable.three_le_three_mul_genus_add_valence_add_numMarkings
    {G : DualGraph.{u, v} ι} (hG : G.IsStable) (v : G.Vertex) :
    3 ≤ 3 * G.genus v + G.valence v + G.numMarkings v := by
  have hv := G.isStable_iff.mp hG v; rw [logCanonicalDegree_def] at hv; omega

/-- **Subtraction-free boundary codimension law**: for any stable dual graph `G`,
`G.stratumDim + Fintype.card G.Edge + 3 = 3 * G.arithmeticGenus + Fintype.card ι`. -/
theorem IsStable.stratumDim_add_card_edge_add_three
    {G : DualGraph.{u, v} ι} (hG : G.IsStable) :
    G.stratumDim + Fintype.card G.Edge + 3 = 3 * G.arithmeticGenus + Fintype.card ι := by
  have hsub : ∑ v : G.Vertex, (3 * G.genus v + G.valence v + G.numMarkings v - 3) +
      3 * Fintype.card G.Vertex =
      ∑ v : G.Vertex, (3 * G.genus v + G.valence v + G.numMarkings v) := by
    have hcard : 3 * Fintype.card G.Vertex = ∑ _v : G.Vertex, 3 := by simp [mul_comm]
    rw [hcard, ← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    have hv := hG.three_le_three_mul_genus_add_valence_add_numMarkings v; omega
  have hrhs : ∑ v : G.Vertex, (3 * G.genus v + G.valence v + G.numMarkings v) =
      3 * ∑ v : G.Vertex, G.genus v + 2 * Fintype.card G.Edge + Fintype.card ι := by
    simp only [sum_add_distrib, ← mul_sum, G.sum_valence, G.sum_numMarkings]
  have hgen := G.arithmeticGenus_add_card_vertex
  rw [stratumDim_def]; omega

/-- Formula `G.stratumDim = 3 * G.arithmeticGenus + Fintype.card ι - 3 - Fintype.card G.Edge`
for any stable dual graph `G`. -/
theorem IsStable.stratumDim_eq {G : DualGraph.{u, v} ι} (hG : G.IsStable) :
    G.stratumDim = 3 * G.arithmeticGenus + Fintype.card ι - 3 - Fintype.card G.Edge := by
  have h := hG.stratumDim_add_card_edge_add_three; omega

/-- **External clutching additivity of `stratumDim`**: gluing two stable dual graphs `G₁` and `G₂`
along one pair of markings adds their boundary stratum dimensions. -/
theorem stratumDim_clutch {G₁ : DualGraph.{u₁, v} (Option ι)}
    {G₂ : DualGraph.{u₂, w} (Option κ)} (h₁ : G₁.IsStable) (h₂ : G₂.IsStable) :
    (G₁.clutch G₂).stratumDim = G₁.stratumDim + G₂.stratumDim := by
  have hc := ((G₁.isStable_clutch_iff G₂).mpr ⟨h₁, h₂⟩).stratumDim_add_card_edge_add_three
  have hc1 := h₁.stratumDim_add_card_edge_add_three
  have hc2 := h₂.stratumDim_add_card_edge_add_three
  rw [G₁.card_edge_clutch G₂, G₁.arithmeticGenus_clutch G₂, Fintype.card_sum] at hc
  rw [Fintype.card_option] at hc1 hc2; omega

/-- **Self-clutching invariance of `stratumDim`**: gluing two markings on a stable dual graph `H`
into a new node preserves the boundary stratum dimension. -/
theorem stratumDim_selfClutch {H : DualGraph.{u, v} (ι ⊕ Fin 2)} (hH : H.IsStable) :
    H.selfClutch.stratumDim = H.stratumDim := by
  have hc := (H.isStable_selfClutch_iff.mpr hH).stratumDim_add_card_edge_add_three
  have hcH := hH.stratumDim_add_card_edge_add_three
  rw [H.card_edge_selfClutch, H.arithmeticGenus_selfClutch] at hc
  rw [Fintype.card_sum, Fintype.card_fin] at hcH; omega

/-- Every vertex of a maximally degenerate dual graph has genus `0` and
`valence + numMarkings = 3`. -/
theorem IsMaximalDegenerate.genus_eq_zero_and_valence_add_numMarkings_eq_three
    {G : DualGraph.{u, v} ι} (hG : G.IsMaximalDegenerate) (v : G.Vertex) :
    G.genus v = 0 ∧ G.valence v + G.numMarkings v = 3 := by
  have hzero : G.stratumDim = 0 := hG.2
  rw [stratumDim_def, Finset.sum_eq_zero_iff] at hzero
  have hv0 := hzero v (Finset.mem_univ v)
  have hle := hG.1.three_le_three_mul_genus_add_valence_add_numMarkings v
  have hstab := G.isStable_iff.mp hG.1 v
  rw [logCanonicalDegree_def] at hstab; omega

/-- **Characterization of maximally degenerate strata**: for a stable dual graph `G`,
`G.IsMaximalDegenerate`, `∀ v, G.genus v = 0 ∧ G.valence v + G.numMarkings v = 3`, and
`Fintype.card G.Edge + 3 = 3 * G.arithmeticGenus + Fintype.card ι` are equivalent. -/
theorem IsStable.maxDegenerate_tfae {G : DualGraph.{u, v} ι} (hG : G.IsStable) :
    List.TFAE
      [G.IsMaximalDegenerate,
       ∀ v : G.Vertex, G.genus v = 0 ∧ G.valence v + G.numMarkings v = 3,
       Fintype.card G.Edge + 3 = 3 * G.arithmeticGenus + Fintype.card ι] := by
  tfae_have 1 → 2 := fun hmax ↦ hmax.genus_eq_zero_and_valence_add_numMarkings_eq_three
  tfae_have 2 → 1 := fun hv ↦ ⟨hG, by
    rw [stratumDim_def]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    obtain ⟨hg, hval⟩ := hv v; omega⟩
  tfae_have 1 ↔ 3 := by
    have hcodim := hG.stratumDim_add_card_edge_add_three
    rw [isMaximalDegenerate_iff, and_iff_right hG]; omega
  tfae_finish

/-- Vertex-genus-marking count for maximally degenerate stable dual graphs:
`Fintype.card G.Vertex + 2 = 2 * G.arithmeticGenus + Fintype.card ι`. -/
theorem IsMaximalDegenerate.card_vertex_add_two
    {G : DualGraph.{u, v} ι} (hG : G.IsMaximalDegenerate) :
    Fintype.card G.Vertex + 2 = 2 * G.arithmeticGenus + Fintype.card ι := by
  have hv := hG.genus_eq_zero_and_valence_add_numMarkings_eq_three
  have hsum3 : ∑ v : G.Vertex, (G.valence v + G.numMarkings v) = 3 * Fintype.card G.Vertex := by
    trans ∑ _v : G.Vertex, 3
    · exact sum_congr rfl fun v _ ↦ (hv v).2
    · simp [mul_comm]
  rw [sum_add_distrib, G.sum_valence, G.sum_numMarkings] at hsum3
  have hg0 : ∑ v : G.Vertex, G.genus v = 0 := Finset.sum_eq_zero fun v _ ↦ (hv v).1
  have hgen := G.arithmeticGenus_add_card_vertex
  rw [hg0, zero_add] at hgen; omega

end StratumDim

/-! ### 3. Loop-flip exact sequence and order of the half-edge automorphism group -/

section LoopFlipKernel

variable {ι : Type v} (G : DualGraph.{u, v} ι)

private lemma perm_fin_two_eq_one_or_revPerm (τ : Equiv.Perm (Fin 2)) :
    τ = 1 ∨ τ = Fin.revPerm := by revert τ; decide

/-- Membership in `(toGraphAutHom G).ker` means trivial action on both vertices and edges. -/
theorem mem_ker_toGraphAutHom_iff {G : DualGraph.{u, v} ι} {φ : HalfEdgeAut G} :
    φ ∈ (toGraphAutHom G).ker ↔ φ.vertexEquiv = 1 ∧ φ.edgeEquiv = 1 := by
  rw [MonoidHom.mem_ker, Iso.ext_iff]; simp [Equiv.ext_iff]

/-- Any half-edge automorphism in `ker (toGraphAutHom G)` acts trivially on the branches of every
non-loop edge. -/
theorem branchPerm_eq_one_of_mem_ker {G : DualGraph.{u, v} ι} {φ : HalfEdgeAut G}
    (hφ : φ ∈ (toGraphAutHom G).ker) {e : G.Edge} (he : ¬ G.IsLoop e) :
    φ.branchPerm e = 1 := by
  obtain ⟨hV, hE⟩ := mem_ker_toGraphAutHom_iff.mp hφ
  rcases perm_fin_two_eq_one_or_revPerm (φ.branchPerm e) with hτ | hτ
  · exact hτ
  · exfalso
    have h0 := φ.endpoint_edgeEquiv e 0
    rw [hE, hV, hτ] at h0; exact he h0.symm

/-- **Surjectivity of `toGraphAutHom G`**: every graph automorphism `ψ : G.Iso G` lifts to a
half-edge automorphism via `Iso.exists_endpoint_edgeEquiv`. -/
theorem surjective_toGraphAutHom : Function.Surjective (toGraphAutHom G) := by
  intro ψ
  have hex : ∀ e : G.Edge, ∃ τ : Equiv.Perm (Fin 2), ∀ i : Fin 2,
      G.endpoint (ψ.edgeEquiv e) (τ i) = ψ.vertexEquiv (G.endpoint e i) := fun e ↦ by
    obtain ⟨j, hj0, hj1⟩ := ψ.exists_endpoint_edgeEquiv e 0
    fin_cases j
    · refine ⟨1, fun i ↦ ?_⟩; fin_cases i; exacts [hj0, hj1]
    · refine ⟨Fin.revPerm, fun i ↦ ?_⟩; fin_cases i; exacts [hj0, hj1]
  choose τ hτ using hex
  exact ⟨⟨ψ.vertexEquiv, ψ.edgeEquiv, τ, hτ, ψ.genus_vertexEquiv, ψ.vertexEquiv_marking⟩,
    by ext <;> rfl⟩

/-- Loop-flip kernel isomorphism `(toGraphAutHom G).ker ≃* (G.loopFinset → Equiv.Perm (Fin 2))`. -/
def kerToGraphAutMulEquiv :
    (toGraphAutHom G).ker ≃* (G.loopFinset → Equiv.Perm (Fin 2)) where
  toFun φ e := φ.1.branchPerm e.1
  invFun τ := ⟨⟨1, 1, fun e ↦ if he : e ∈ G.loopFinset then τ ⟨e, he⟩ else 1, fun e i ↦ by
    split_ifs with he
    · have hloop := mem_loopFinset_iff.mp he
      fin_cases i <;>
        rcases Fin.fin_two_eq_or_eq_rev 0 (τ ⟨e, he⟩ 0) with h | h <;>
        rcases Fin.fin_two_eq_or_eq_rev 0 (τ ⟨e, he⟩ 1) with h' | h' <;> simp_all
    · rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩, mem_ker_toGraphAutHom_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv φ := by
    ext x
    · exact (Equiv.congr_fun (mem_ker_toGraphAutHom_iff.mp φ.2).1 x).symm
    · exact (Equiv.congr_fun (mem_ker_toGraphAutHom_iff.mp φ.2).2 x).symm
    · rename_i i; dsimp only; split_ifs with hx
      · rfl
      · rw [branchPerm_eq_one_of_mem_ker φ.2 (by simpa using hx)]
  right_inv τ := by ext ⟨e, he⟩ i; simp [he]
  map_mul' φ ψ := by ext ⟨e, he⟩ i; simp [(mem_ker_toGraphAutHom_iff.mp ψ.2).2]

/-- Evaluation of `kerToGraphAutMulEquiv G` at a kernel element `φ` and loop edge `e`. -/
@[simp, grind =] theorem kerToGraphAutMulEquiv_apply
    (φ : (toGraphAutHom G).ker) (e : G.loopFinset) :
    kerToGraphAutMulEquiv G φ e = φ.1.branchPerm e.1 := rfl

/-- Branch permutation of `(kerToGraphAutMulEquiv G).symm τ` at a loop edge `e ∈ G.loopFinset`. -/
@[simp, grind =] theorem kerToGraphAutMulEquiv_symm_branchPerm_of_mem
    (τ : G.loopFinset → Equiv.Perm (Fin 2)) {e : G.Edge} (he : e ∈ G.loopFinset) :
    ((kerToGraphAutMulEquiv G).symm τ).1.branchPerm e = τ ⟨e, he⟩ := dite_eq_left he

/-- Branch permutation of `(kerToGraphAutMulEquiv G).symm τ` is `1` at a non-loop edge. -/
@[simp, grind =] theorem kerToGraphAutMulEquiv_symm_branchPerm_of_notMem
    (τ : G.loopFinset → Equiv.Perm (Fin 2)) {e : G.Edge} (he : e ∉ G.loopFinset) :
    ((kerToGraphAutMulEquiv G).symm τ).1.branchPerm e = 1 := dite_eq_right he

/-- The kernel of `toGraphAutHom G` has cardinality `2 ^ G.loopFinset.card`. -/
theorem card_ker_toGraphAutHom :
    Nat.card (toGraphAutHom G).ker = 2 ^ G.loopFinset.card := by
  rw [Nat.card_congr (kerToGraphAutMulEquiv G).toEquiv, Nat.card_pi]
  have h2 : Nat.card (Equiv.Perm (Fin 2)) = 2 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, h2]

/-- **Order formula for `HalfEdgeAut G`**: for every dual graph `G` (stable or unstable),
`Nat.card (HalfEdgeAut G) = 2 ^ G.loopFinset.card * Nat.card (G.Iso G)`. -/
theorem card_halfEdgeAut :
    Nat.card (HalfEdgeAut G) = 2 ^ G.loopFinset.card * Nat.card (G.Iso G) := by
  have hlag := Subgroup.card_mul_index (toGraphAutHom G).ker
  rw [Subgroup.index_ker, card_ker_toGraphAutHom,
    MonoidHom.range_eq_top.mpr (surjective_toGraphAutHom G),
    Nat.card_congr Subgroup.topEquiv.toEquiv] at hlag
  exact hlag.symm

end LoopFlipKernel

/-! ### 4. Codimension-one (`|E| = 1`) boundary dichotomy and half-edge automorphism orders -/

section CodimensionOne

variable {ι : Type v} {G : DualGraph.{u, v} ι}

/-- **Codimension-one vertex dichotomy**: any connected dual graph `G` with
`Fintype.card G.Edge = 1` has either `1` vertex (a self-loop) or `2` vertices (a bridge). -/
theorem card_vertex_eq_one_or_two_of_card_edge_eq_one (hE : Fintype.card G.Edge = 1) :
    Fintype.card G.Vertex = 1 ∨ Fintype.card G.Vertex = 2 := by
  have hle := G.card_vertex_le_card_edge_add_one
  have hpos : 0 < Fintype.card G.Vertex := Fintype.card_pos
  omega

/-- On a `1`-vertex dual graph, every edge is a self-loop. -/
theorem isLoop_of_card_vertex_eq_one (hV : Fintype.card G.Vertex = 1) (e : G.Edge) :
    G.IsLoop e := (Fintype.card_le_one_iff_subsingleton.mp hV.le).elim _ _

/-- On a `1`-vertex dual graph, `G.loopFinset = Finset.univ`. -/
theorem loopFinset_eq_univ_of_card_vertex_eq_one (hV : Fintype.card G.Vertex = 1) :
    G.loopFinset = Finset.univ := by
  ext e
  exact ⟨fun _ ↦ Finset.mem_univ e,
    fun _ ↦ mem_loopFinset_iff.mpr (isLoop_of_card_vertex_eq_one hV e)⟩

/-- When `Fintype.card G.Edge ≤ 1` and `Fintype.card G.Vertex = 1`, `G.Iso G` has order `1`. -/
theorem card_iso_self_of_card_edge_le_one_of_card_vertex_eq_one
    (hE : Fintype.card G.Edge ≤ 1) (hV : Fintype.card G.Vertex = 1) :
    Nat.card (G.Iso G) = 1 := by
  have hsubV : Subsingleton G.Vertex := Fintype.card_le_one_iff_subsingleton.mp hV.le
  have hsubE : Subsingleton G.Edge := Fintype.card_le_one_iff_subsingleton.mp hE
  have hsubIso : Subsingleton (G.Iso G) := ⟨fun f g ↦ by ext <;> exact Subsingleton.elim _ _⟩
  exact Nat.card_unique

/-- **Irreducible nodal boundary order (`Δ_0` / single-loop case)**: when `Fintype.card G.Edge = 1`
and `Fintype.card G.Vertex = 1`, `Nat.card (HalfEdgeAut G) = 2` generated by the branch swap. -/
theorem card_halfEdgeAut_of_card_edge_eq_one_of_card_vertex_eq_one
    (hE : Fintype.card G.Edge = 1) (hV : Fintype.card G.Vertex = 1) :
    Nat.card (HalfEdgeAut G) = 2 := by
  rw [card_halfEdgeAut, loopFinset_eq_univ_of_card_vertex_eq_one hV, Finset.card_univ, hE,
    card_iso_self_of_card_edge_le_one_of_card_vertex_eq_one hE.le hV]
  norm_num

/-- On a `2`-vertex dual graph with `1` edge, the unique edge cannot be a loop. -/
theorem not_isLoop_of_card_edge_eq_one_of_card_vertex_eq_two
    (hE : Fintype.card G.Edge = 1) (hV : Fintype.card G.Vertex = 2) (e : G.Edge) :
    ¬ G.IsLoop e := by
  intro hloop
  have hsubE : Subsingleton G.Edge := Fintype.card_le_one_iff_subsingleton.mp hE.le
  have hall : ∀ e' : G.Edge,
      G.endpoint e' 0 = G.endpoint e 0 ↔ G.endpoint e' 1 = G.endpoint e 0 := fun e' ↦ by
    rw [Subsingleton.elim e' e]; exact ⟨fun _ ↦ hloop.symm, fun _ ↦ rfl⟩
  have hsingle := G.eq_of_forall_endpoint_zero_eq_iff hall
  have hle : Fintype.card G.Vertex ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ (hsingle x).trans (hsingle y).symm⟩
  omega

/-- On a `2`-vertex dual graph with `1` edge, `G.loopFinset = ∅`. -/
theorem loopFinset_eq_empty_of_card_edge_eq_one_of_card_vertex_eq_two
    (hE : Fintype.card G.Edge = 1) (hV : Fintype.card G.Vertex = 2) :
    G.loopFinset = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
    not_isLoop_of_card_edge_eq_one_of_card_vertex_eq_two hE hV e (mem_loopFinset_iff.mp he)

/-- Whenever `G` is loopless (`G.loopFinset = ∅`), `toGraphAutHom G : HalfEdgeAut G →* G.Iso G` is
bijective. -/
theorem bijective_toGraphAutHom_of_loopFinset_eq_empty (hL : G.loopFinset = ∅) :
    Function.Bijective (toGraphAutHom G) := by
  refine ⟨?_, surjective_toGraphAutHom G⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  ext φ; rw [Subgroup.mem_bot]
  refine ⟨fun hφ ↦ ?_, fun h ↦ h ▸ (toGraphAutHom G).ker.one_mem⟩
  obtain ⟨hV, hE⟩ := mem_ker_toGraphAutHom_iff.mp hφ
  ext x
  · exact Equiv.congr_fun hV x
  · exact Equiv.congr_fun hE x
  · rename_i i
    have hnot : ¬ G.IsLoop x := by rw [← mem_loopFinset_iff, hL]; exact Finset.notMem_empty x
    rw [branchPerm_eq_one_of_mem_ker hφ hnot, HalfEdgeAut.one_branchPerm]

/-- On a `2`-vertex dual graph with `1` edge, `toGraphAutHom G` is bijective. -/
theorem bijective_toGraphAutHom_of_card_edge_eq_one_of_card_vertex_eq_two
    (hE : Fintype.card G.Edge = 1) (hV : Fintype.card G.Vertex = 2) :
    Function.Bijective (toGraphAutHom G) :=
  bijective_toGraphAutHom_of_loopFinset_eq_empty
    (loopFinset_eq_empty_of_card_edge_eq_one_of_card_vertex_eq_two hE hV)

/-- On a `2`-vertex dual graph `eV : Fin 2 ≃ G.Vertex` with `1` edge `e₀`, `G.ends e₀` is the
unordered pair `s(eV 0, eV 1)`. -/
theorem ends_eq_of_card_edge_eq_one_of_equiv_fin_two
    (hE : Fintype.card G.Edge = 1) (eV : Fin 2 ≃ G.Vertex) (e₀ : G.Edge) :
    G.ends e₀ = s(eV 0, eV 1) := by
  have hV : Fintype.card G.Vertex = 2 := by simpa using Fintype.card_congr eV.symm
  have hne : G.endpoint e₀ 0 ≠ G.endpoint e₀ 1 :=
    not_isLoop_of_card_edge_eq_one_of_card_vertex_eq_two hE hV e₀
  obtain ⟨i₀, hi₀⟩ := eV.surjective (G.endpoint e₀ 0)
  obtain ⟨i₁, hi₁⟩ := eV.surjective (G.endpoint e₀ 1)
  have hine : i₀ ≠ i₁ := fun h ↦ hne (by rw [← hi₀, ← hi₁, h])
  rw [ends_def, ← hi₀, ← hi₁]
  fin_cases i₀ <;> fin_cases i₁
  · exact absurd rfl hine
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hine

/-- **Symmetric unmarked bridge order (`Δ_{g/2}`)**: for a `2`-vertex (`eV : Fin 2 ≃ G.Vertex`),
`1`-edge dual graph with `IsEmpty ι` and equal component genera `G.genus (eV 0) = G.genus (eV 1)`,
both `G.Iso G` and `HalfEdgeAut G` have order `2`. -/
theorem card_halfEdgeAut_eq_two_of_card_edge_eq_one_of_isEmpty_of_genus_eq
    (hE : Fintype.card G.Edge = 1) (eV : Fin 2 ≃ G.Vertex)
    [IsEmpty ι] (hg : G.genus (eV 0) = G.genus (eV 1)) :
    Nat.card (HalfEdgeAut G) = 2 := by
  have hV : Fintype.card G.Vertex = 2 := by simpa using Fintype.card_congr eV.symm
  have hsubE : Subsingleton G.Edge := Fintype.card_le_one_iff_subsingleton.mp hE.le
  rw [card_halfEdgeAut, loopFinset_eq_empty_of_card_edge_eq_one_of_card_vertex_eq_two hE hV,
    Finset.card_empty, pow_zero, one_mul]
  let toPerm : G.Iso G ≃ Equiv.Perm (Fin 2) :=
    { toFun := fun φ ↦ eV.trans (φ.vertexEquiv.trans eV.symm)
      invFun := fun τ ↦ ⟨eV.symm.trans (τ.trans eV), 1, fun e₀ ↦ by
        rw [Equiv.Perm.one_apply, ends_eq_of_card_edge_eq_one_of_equiv_fin_two hE eV e₀,
          Sym2.map_mk]
        rcases perm_fin_two_eq_one_or_revPerm τ with rfl | rfl <;> simp [Sym2.eq_swap],
        fun v ↦ by
          obtain ⟨i, rfl⟩ := eV.surjective v
          rcases perm_fin_two_eq_one_or_revPerm τ with rfl | rfl
          · simp
          · fin_cases i <;> [simpa using hg.symm; simpa using hg],
        fun a ↦ isEmptyElim a⟩
      left_inv := fun φ ↦ by
        ext x
        · simp
        · exact Subsingleton.elim _ _
      right_inv := fun τ ↦ by ext i; simp }
  rw [Nat.card_congr toPerm, Nat.card_perm, Nat.card_fin]; rfl

/-- **Asymmetric or marked bridge order**: for a `2`-vertex (`eV : Fin 2 ≃ G.Vertex`), `1`-edge
dual graph with either `Nonempty ι` or `G.genus (eV 0) ≠ G.genus (eV 1)`, `HalfEdgeAut G` has
order `1`. -/
theorem card_halfEdgeAut_eq_one_of_card_edge_eq_one_of_nonempty_or_genus_ne
    (hE : Fintype.card G.Edge = 1) (eV : Fin 2 ≃ G.Vertex)
    (h : Nonempty ι ∨ G.genus (eV 0) ≠ G.genus (eV 1)) :
    Nat.card (HalfEdgeAut G) = 1 := by
  have hV : Fintype.card G.Vertex = 2 := by simpa using Fintype.card_congr eV.symm
  have hsubE : Subsingleton G.Edge := Fintype.card_le_one_iff_subsingleton.mp hE.le
  rw [card_halfEdgeAut, loopFinset_eq_empty_of_card_edge_eq_one_of_card_vertex_eq_two hE hV,
    Finset.card_empty, pow_zero, one_mul]
  have hsubIso : Subsingleton (G.Iso G) := by
    refine ⟨fun φ ψ ↦ ?_⟩
    suffices ∀ χ : G.Iso G, χ = 1 by rw [this φ, this ψ]
    intro χ
    let τ : Equiv.Perm (Fin 2) := eV.trans (χ.vertexEquiv.trans eV.symm)
    have hτ : τ = 1 := by
      rcases perm_fin_two_eq_one_or_revPerm τ with h1 | hrev
      · exact h1
      · exfalso
        rcases h with hne_ι | hgen
        · obtain ⟨a⟩ := hne_ι
          obtain ⟨i, hi⟩ := eV.surjective (G.marking a)
          have hm : τ i = i := by
            have hma := χ.vertexEquiv_marking a
            rw [← hi] at hma
            simpa [τ] using congrArg eV.symm hma
          rw [hrev] at hm
          fin_cases i <;> exact absurd hm (by decide)
        · have hg0 := χ.genus_vertexEquiv (eV 0)
          have hev : χ.vertexEquiv (eV 0) = eV (τ 0) := by simp [τ]
          rw [hev, hrev] at hg0; exact hgen hg0.symm
    ext x
    · obtain ⟨i, rfl⟩ := eV.surjective x
      have hx : χ.vertexEquiv (eV i) = eV (τ i) := by simp [τ]
      rw [hx, hτ, Iso.one_vertexEquiv]; rfl
    · exact Subsingleton.elim _ _
  exact Nat.card_unique

end CodimensionOne

/-! ### 5. Concrete `[Nontrivial]` dual-graph witnesses -/

section Witnesses

/-- Unmarked single-vertex, single-loop dual graph of normalized component genus `g` and arithmetic
genus `g + 1` (modeling $\Delta_0 \subset \overline{\mathcal{M}}_{g+1}$). -/
abbrev singleLoopGraph (g : ℕ) : DualGraph.{0, 0} Empty :=
  { Vertex := Fin 1, Edge := Fin 1, endpoint := fun _ _ ↦ 0, genus := fun _ ↦ g,
    marking := Empty.elim, connected := fun v w ↦ by rw [Subsingleton.elim v w] }

private lemma valence_singleLoopGraph (g : ℕ) (v : Fin 1) :
    (singleLoopGraph g).valence v = 2 := by
  have hsum := (singleLoopGraph g).sum_valence
  change (∑ w : Fin 1, (singleLoopGraph g).valence w) = 2 * Fintype.card (Fin 1) at hsum
  rw [Fin.sum_univ_one, Fintype.card_fin, mul_one] at hsum
  rwa [Subsingleton.elim v 0]

/-- Arithmetic genus `g + 1` of `singleLoopGraph g`. -/
theorem arithmeticGenus_singleLoopGraph (g : ℕ) :
    (singleLoopGraph g).arithmeticGenus = g + 1 := by
  rw [arithmeticGenus_def, firstBetti_def]
  change (∑ _ : Fin 1, g) + (Fintype.card (Fin 1) + 1 - Fintype.card (Fin 1)) = g + 1; simp

/-- `singleLoopGraph g` is stable if and only if `1 ≤ g`. -/
theorem isStable_singleLoopGraph_iff {g : ℕ} :
    (singleLoopGraph g).IsStable ↔ 1 ≤ g := by
  rw [isStable_iff]
  change (∀ v : Fin 1, 0 < (singleLoopGraph g).logCanonicalDegree v) ↔ 1 ≤ g
  rw [Fin.forall_fin_one, logCanonicalDegree_def, valence_singleLoopGraph, numMarkings_of_isEmpty]
  change (0 : ℤ) < 2 * (g : ℤ) - 2 + 2 + 0 ↔ 1 ≤ g; omega

/-- Boundary stratum dimension `3 * g - 1` of `singleLoopGraph g`. -/
theorem stratumDim_singleLoopGraph (g : ℕ) :
    (singleLoopGraph g).stratumDim = 3 * g - 1 := by
  rw [stratumDim_def]
  change (∑ v : Fin 1, (3 * g + (singleLoopGraph g).valence v +
    (singleLoopGraph g).numMarkings v - 3)) = 3 * g - 1
  rw [Fin.sum_univ_one, valence_singleLoopGraph, numMarkings_of_isEmpty]; omega

/-- `[Nontrivial]` instance on `HalfEdgeAut (singleLoopGraph g)` witnessed by the loop branch swap
`Fin.revPerm`. -/
scoped instance instNontrivialHalfEdgeAutSingleLoopGraph (g : ℕ) :
    Nontrivial (HalfEdgeAut (singleLoopGraph g)) := by
  refine ⟨⟨1, ⟨1, 1, fun _ ↦ Fin.revPerm, fun _ _ ↦ rfl, fun _ ↦ rfl, fun a ↦ Empty.elim a⟩, ?_⟩⟩
  intro h
  have hb : (0 : Fin 2) = Fin.revPerm 0 :=
    congrArg (fun φ : HalfEdgeAut (singleLoopGraph g) ↦ φ.branchPerm 0 0) h
  exact absurd hb (by decide)

/-- The genus-`2` unmarked single-loop graph `singleLoopGraph 1` is stable, has `stratumDim = 2`,
has `Nat.card (HalfEdgeAut (singleLoopGraph 1)) = 2`, and is not maximally degenerate. -/
theorem isStable_and_stratumDim_and_card_halfEdgeAut_singleLoopGraph_one :
    (singleLoopGraph 1).IsStable ∧
      (singleLoopGraph 1).stratumDim = 2 ∧
      ¬ (singleLoopGraph 1).IsMaximalDegenerate ∧
      Nat.card (HalfEdgeAut (singleLoopGraph 1)) = 2 := by
  refine ⟨isStable_singleLoopGraph_iff.mpr (by omega), ?_, ?_,
    card_halfEdgeAut_of_card_edge_eq_one_of_card_vertex_eq_one (G := singleLoopGraph 1) rfl rfl⟩
  · rw [stratumDim_singleLoopGraph]
  · rw [isMaximalDegenerate_iff, stratumDim_singleLoopGraph]; omega

/-- The genus-`2` unmarked trivalent **dumbbell dual graph**: two smooth rational vertices `Fin 2`
carrying self-loops `0` and `1` and joined by a central bridge `2` (`Edge = Fin 3`). -/
abbrev dumbbellGraph : DualGraph.{0, 0} Empty where
  Vertex := Fin 2
  Edge := Fin 3
  endpoint | 0, _ => 0 | 1, _ => 1 | 2, i => i
  genus _ := 0
  marking := Empty.elim
  connected v w := by
    fin_cases v <;> fin_cases w
    exacts [.refl, .single ⟨2, .inl ⟨rfl, rfl⟩⟩, .single ⟨2, .inr ⟨rfl, rfl⟩⟩, .refl]

/-- Nontriviality of the vertex carrier `Fin 2` of `dumbbellGraph`. -/
scoped instance instNontrivialVertexDumbbellGraph : Nontrivial dumbbellGraph.Vertex :=
  inferInstanceAs (Nontrivial (Fin 2))

private lemma valence_dumbbellGraph (v : Fin 2) : dumbbellGraph.valence v = 3 := by
  rw [valence_def]; fin_cases v <;> decide

/-- `dumbbellGraph` has arithmetic genus `2`. -/
theorem arithmeticGenus_dumbbellGraph : dumbbellGraph.arithmeticGenus = 2 := by
  rw [arithmeticGenus_def, firstBetti_def]; decide

/-- `dumbbellGraph` is a `[Nontrivial]` maximally degenerate genus-`2` unmarked stable dual
graph. -/
theorem isMaximalDegenerate_dumbbellGraph : dumbbellGraph.IsMaximalDegenerate := by
  refine ⟨dumbbellGraph.isStable_iff.mpr fun v ↦ ?_, ?_⟩
  · rw [logCanonicalDegree_def, valence_dumbbellGraph, numMarkings_of_isEmpty]
    change (0 : ℤ) < 2 * (0 : ℕ) - 2 + 3 + 0; decide
  · rw [stratumDim_def]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [valence_dumbbellGraph, numMarkings_of_isEmpty]; rfl

/-- Two-vertex, single-bridge unmarked dual graph joining components of genera `g₀` and `g₁` along
a separating node (modeling $\Delta_{g_0} \subset \overline{\mathcal{M}}_{g_0 + g_1}$). -/
abbrev bridgeGraph (g₀ g₁ : ℕ) : DualGraph.{0, 0} Empty where
  Vertex := Fin 2
  Edge := Fin 1
  endpoint _ i := i
  genus := ![g₀, g₁]
  marking := Empty.elim
  connected v w := by
    fin_cases v <;> fin_cases w
    exacts [.refl, .single ⟨0, .inl ⟨rfl, rfl⟩⟩, .single ⟨0, .inr ⟨rfl, rfl⟩⟩, .refl]

/-- Nontriviality of the vertex carrier `Fin 2` of `bridgeGraph g₀ g₁`. -/
scoped instance instNontrivialVertexBridgeGraph (g₀ g₁ : ℕ) :
    Nontrivial (bridgeGraph g₀ g₁).Vertex :=
  inferInstanceAs (Nontrivial (Fin 2))

private lemma valence_bridgeGraph (g₀ g₁ : ℕ) (v : Fin 2) :
    (bridgeGraph g₀ g₁).valence v = 1 := by
  rw [valence_eq_sum]
  change (∑ _ : Fin 1, (Finset.univ.filter fun i : Fin 2 ↦ i = v).card) = 1
  fin_cases v <;> decide

/-- Arithmetic genus `g₀ + g₁` of `bridgeGraph g₀ g₁`. -/
theorem arithmeticGenus_bridgeGraph (g₀ g₁ : ℕ) :
    (bridgeGraph g₀ g₁).arithmeticGenus = g₀ + g₁ := by
  rw [arithmeticGenus_def, firstBetti_def]
  change (∑ v : Fin 2, (![g₀, g₁] : Fin 2 → ℕ) v) +
    (Fintype.card (Fin 1) + 1 - Fintype.card (Fin 2)) = g₀ + g₁
  simp [Fin.sum_univ_two]

/-- `bridgeGraph g₀ g₁` is stable if and only if `1 ≤ g₀` and `1 ≤ g₁`. -/
theorem isStable_bridgeGraph_iff {g₀ g₁ : ℕ} :
    (bridgeGraph g₀ g₁).IsStable ↔ 1 ≤ g₀ ∧ 1 ≤ g₁ := by
  rw [isStable_iff]
  change (∀ v : Fin 2, 0 < (bridgeGraph g₀ g₁).logCanonicalDegree v) ↔ 1 ≤ g₀ ∧ 1 ≤ g₁
  rw [Fin.forall_fin_two, logCanonicalDegree_def, logCanonicalDegree_def,
    valence_bridgeGraph, valence_bridgeGraph, numMarkings_of_isEmpty, numMarkings_of_isEmpty]
  change (0 < 2 * (g₀ : ℤ) - 2 + 1 + 0 ∧ 0 < 2 * (g₁ : ℤ) - 2 + 1 + 0) ↔ 1 ≤ g₀ ∧ 1 ≤ g₁
  omega

/-- Separation witness between symmetric and asymmetric codimension-one bridge strata on
`[Nontrivial]` two-vertex stable graphs: `bridgeGraph 1 1` (`g = 2`, $\Delta_1$) is stable with
`Nat.card (HalfEdgeAut (bridgeGraph 1 1)) = 2` and `¬ IsMaximalDegenerate`, whereas
`bridgeGraph 1 2` (`g = 3`, $\Delta_1$) is stable with
`Nat.card (HalfEdgeAut (bridgeGraph 1 2)) = 1`. -/
theorem card_halfEdgeAut_bridgeGraph_symm_vs_asymm :
    (bridgeGraph 1 1).IsStable ∧
      ¬ (bridgeGraph 1 1).IsMaximalDegenerate ∧
      Nat.card (HalfEdgeAut (bridgeGraph 1 1)) = 2 ∧
      (bridgeGraph 1 2).IsStable ∧
      Nat.card (HalfEdgeAut (bridgeGraph 1 2)) = 1 := by
  have hstab11 : (bridgeGraph 1 1).IsStable := isStable_bridgeGraph_iff.mpr ⟨by omega, by omega⟩
  have hstab12 : (bridgeGraph 1 2).IsStable := isStable_bridgeGraph_iff.mpr ⟨by omega, by omega⟩
  refine ⟨hstab11, ?_, ?_, hstab12, ?_⟩
  · rw [isMaximalDegenerate_iff, not_and]; intro _
    rw [hstab11.stratumDim_eq, arithmeticGenus_bridgeGraph]; decide
  · exact card_halfEdgeAut_eq_two_of_card_edge_eq_one_of_isEmpty_of_genus_eq
      (G := bridgeGraph 1 1) rfl (.refl (Fin 2)) rfl
  · exact card_halfEdgeAut_eq_one_of_card_edge_eq_one_of_nonempty_or_genus_ne
      (G := bridgeGraph 1 2) rfl (.refl (Fin 2)) (.inr (by decide))

end Witnesses

end TauCeti.DualGraph

/-! ### 6. Mumford canonical decomposition and Harris–Mumford Brill–Noether slope threshold -/

namespace AlgebraicGeometry

/-- The **Harris–Mumford Brill–Noether divisor slope**
$s_{\mathrm{BN}}(g) = 6 + \frac{12}{g + 1} \in \mathbb{Q}$ (with `g + 1 > 0` for every `g : ℕ`). -/
def brillNoetherSlope (g : ℕ) : ℚ := 6 + 12 / ((g : ℚ) + 1)

/-- Definitional equation for the Brill–Noether divisor slope `brillNoetherSlope g`. -/
lemma brillNoetherSlope_def (g : ℕ) :
    brillNoetherSlope g = 6 + 12 / ((g : ℚ) + 1) := rfl

/-- At the critical genus `g = 23`, `brillNoetherSlope 23 = 13 / 2`. -/
@[simp, grind =] theorem brillNoetherSlope_twenty_three : brillNoetherSlope 23 = 13 / 2 := by
  rw [brillNoetherSlope_def]; norm_num

/-- `brillNoetherSlope` is strictly antitone on `ℕ`. -/
theorem strictAnti_brillNoetherSlope : StrictAnti brillNoetherSlope := fun _ _ hlt ↦ by
  rw [brillNoetherSlope_def, brillNoetherSlope_def, add_lt_add_iff_left]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right hlt 1)

section MumfordSlope

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **Mumford canonical class expression**: in any `ℚ`-module `V`, if `κ₁ = (12 : ℚ) • l - δ`,
then `κ₁ + l - δ = (13 : ℚ) • l - (2 : ℚ) • δ`. -/
theorem mumford_canonical_add_hodge_sub_boundary {κ₁ l δ : V}
    (hκ : κ₁ = (12 : ℚ) • l - δ) :
    κ₁ + l - δ = (13 : ℚ) • l - (2 : ℚ) • δ := by
  rw [hκ]; module

/-- **Canonical slope decomposition**: in any `ℚ`-module `V`, for any divisor class
`D = a • l - b • δ` with `b ≠ 0`,
`(13 : ℚ) • l - (2 : ℚ) • δ = (2 / b) • D + (13 - 2 * a / b) • l`. -/
theorem mumford_canonical_eq_smul_add_hodge {l δ D : V} {a b : ℚ}
    (hD : D = a • l - b • δ) (hb : b ≠ 0) :
    (13 : ℚ) • l - (2 : ℚ) • δ = (2 / b) • D + (13 - 2 * a / b) • l := by
  rw [hD, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ 2 hb, sub_add_eq_add_sub, ← add_smul]
  congr 2; ring

/-- Combined Mumford canonical decomposition along `κ₁ = (12 : ℚ) • l - δ` and `D = a • l - b • δ`
(`b ≠ 0`), expressing `κ₁ + l - δ` as `(2 / b) • D + (13 - 2 * a / b) • l`. -/
theorem mumford_canonical_decomp {κ₁ l δ D : V} {a b : ℚ}
    (hκ : κ₁ = (12 : ℚ) • l - δ) (hD : D = a • l - b • δ) (hb : b ≠ 0) :
    κ₁ + l - δ = (2 / b) • D + (13 - 2 * a / b) • l :=
  (mumford_canonical_add_hodge_sub_boundary hκ).trans
    (mumford_canonical_eq_smul_add_hodge hD hb)

/-- For `0 < b` in `ℚ`, the Hodge remainder coefficient `13 - 2 * a / b` in
`mumford_canonical_eq_smul_add_hodge` is strictly positive if and only if `a / b < 13 / 2`. -/
theorem pos_thirteen_sub_two_mul_div_iff {a b : ℚ} (hb : 0 < b) :
    0 < 13 - 2 * a / b ↔ a / b < 13 / 2 := by
  have hbne : b ≠ 0 := hb.ne'
  constructor
  · intro hpos
    have hmul : 0 < (13 - 2 * a / b) * b := mul_pos hpos hb
    rw [sub_mul, div_mul_cancel₀ _ hbne] at hmul
    rw [div_lt_div_iff₀ hb (by norm_num : (0 : ℚ) < 2)]; linarith
  · intro hlt
    rw [div_lt_div_iff₀ hb (by norm_num : (0 : ℚ) < 2)] at hlt
    have hdiff : 0 < (13 * b - 2 * a) / b := div_pos (by linarith) hb
    rwa [sub_div, mul_div_cancel_right₀ 13 hbne] at hdiff

end MumfordSlope

/-- **Harris–Mumford general-type slope threshold**: `brillNoetherSlope g < 13 / 2 ↔ 24 ≤ g`. -/
theorem brillNoetherSlope_lt_thirteen_div_two_iff {g : ℕ} :
    brillNoetherSlope g < 13 / 2 ↔ 24 ≤ g := by
  rw [brillNoetherSlope_def]
  have h1 : (6 : ℚ) + 12 / ((g : ℚ) + 1) < 13 / 2 ↔ 12 / ((g : ℚ) + 1) < 1 / 2 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 2)]; norm_num
  exact_mod_cast (by omega : 24 < g + 1 ↔ 24 ≤ g)

/-- **Critical genus-`23` slope equality**: `brillNoetherSlope g = 13 / 2 ↔ g = 23`. -/
theorem brillNoetherSlope_eq_thirteen_div_two_iff {g : ℕ} :
    brillNoetherSlope g = 13 / 2 ↔ g = 23 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ brillNoetherSlope_twenty_three⟩
  rw [brillNoetherSlope_def] at h
  have hpos : ((g : ℚ) + 1) ≠ 0 := by positivity
  have h1 : 12 / ((g : ℚ) + 1) = 1 / 2 := by linarith
  have h2 : (24 : ℚ) = (g : ℚ) + 1 := by field_simp at h1; linarith
  exact_mod_cast (by linarith : (g : ℚ) = 23)

/-- Unconditional upper-slope characterization `brillNoetherSlope g > 13 / 2 ↔ g ≤ 22`. -/
theorem brillNoetherSlope_gt_thirteen_div_two_iff {g : ℕ} :
    brillNoetherSlope g > 13 / 2 ↔ g ≤ 22 := by
  rw [gt_iff_lt, brillNoetherSlope_def]
  have h1 : (13 : ℚ) / 2 < 6 + 12 / ((g : ℚ) + 1) ↔ (1 : ℚ) / 2 < 12 / ((g : ℚ) + 1) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) (by positivity)]; norm_num
  exact_mod_cast (by omega : g + 1 < 24 ↔ g ≤ 22)

/-- **Sub-threshold Brill–Noether slope range (`2 ≤ g`)**:
`(2 ≤ g ∧ brillNoetherSlope g > 13 / 2) ↔ 2 ≤ g ∧ g ≤ 22`. -/
theorem two_le_and_brillNoetherSlope_gt_thirteen_div_two_iff {g : ℕ} :
    (2 ≤ g ∧ brillNoetherSlope g > 13 / 2) ↔ 2 ≤ g ∧ g ≤ 22 := by
  rw [brillNoetherSlope_gt_thirteen_div_two_iff]

end AlgebraicGeometry
