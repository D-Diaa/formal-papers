module

public import PaperLib.Combinatorics.EdgeColoring.Criticality
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.AsimowRoth

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# General-Dimension Vertex Splitting and Infinitesimal Rigidity Gluing

Generalizes vertex splitting from two-dimensional edge-chromatic criticality to arbitrary
Euclidean dimension $d \ge 1$, establishes Whiteley's vertex-splitting theorem for infinitesimal
and generic $d$-rigidity, and proves the infinitesimal and generic $d$-rigidity gluing
characterizations for unions of two graphs overlapping on at least $d$ vertices.

## Main declarations

* `SimpleGraph.IsDimVertexSplitAt`, `SimpleGraph.isDimVertexSplitAt_def`,
  `SimpleGraph.isDimVertexSplitAt_iff`, `SimpleGraph.isDimVertexSplitAt_iff_ncard`,
  `SimpleGraph.IsDimVertexSplit`, `SimpleGraph.isDimVertexSplit_def`,
  `SimpleGraph.isDimVertexSplit_iff`, `SimpleGraph.IsDimVertexSplit.of_iso_left`,
  `SimpleGraph.IsDimVertexSplit.of_iso_right`,
  `SimpleGraph.IsDimVertexSplitAt.isDimVertexSplit_vertexSplitGraph`.
* `EuclideanGeometry.isInfinitesimallyRigid_vertexSplitGraph`,
  `SimpleGraph.IsRigidGraph.of_isDimVertexSplit`.
* `EuclideanGeometry.isInfinitesimallyRigid_sup_iff`,
  `SimpleGraph.isRigidGraph_sup_iff`.
* Concrete non-vacuity witnesses on `Fin 3`, `Fin 4`, and `Fin 5`.
-/

open scoped EuclideanGeometry InnerProductSpace Matrix

public section

/-! ### General-dimension vertex splitting predicates -/

namespace SimpleGraph

section DimVertexSplitDefs

variable {V V₁ V₂ W W₁ W₂ : Type*}

/-- `(N₁, N₂)` is a valid `d`-dimensional vertex-splitting partition at `v` in `G` if `1 ≤ d`,
`N₁` and `N₂` cover `G.neighborSet v`, and `|(N₁ ∩ N₂)| ≥ d - 1`. -/
def IsDimVertexSplitAt (G : SimpleGraph V) (d : ℕ) (v : V) (N₁ N₂ : Set V) : Prop :=
  1 ≤ d ∧ N₁ ⊆ G.neighborSet v ∧ N₂ ⊆ G.neighborSet v ∧ N₁ ∪ N₂ = G.neighborSet v ∧
    (d - 1 : ℕ∞) ≤ (N₁ ∩ N₂).encard

/-- Definitional unfolding of `SimpleGraph.IsDimVertexSplitAt`. -/
theorem isDimVertexSplitAt_def (G : SimpleGraph V) (d : ℕ) (v : V) (N₁ N₂ : Set V) :
    G.IsDimVertexSplitAt d v N₁ N₂ =
      (1 ≤ d ∧ N₁ ⊆ G.neighborSet v ∧ N₂ ⊆ G.neighborSet v ∧ N₁ ∪ N₂ = G.neighborSet v ∧
        (d - 1 : ℕ∞) ≤ (N₁ ∩ N₂).encard) := by rfl

/-- Unfolding characterization of `SimpleGraph.IsDimVertexSplitAt`. -/
@[simp, grind =]
theorem isDimVertexSplitAt_iff {G : SimpleGraph V} {d : ℕ} {v : V} {N₁ N₂ : Set V} :
    G.IsDimVertexSplitAt d v N₁ N₂ ↔
      1 ≤ d ∧ N₁ ⊆ G.neighborSet v ∧ N₂ ⊆ G.neighborSet v ∧ N₁ ∪ N₂ = G.neighborSet v ∧
        (d - 1 : ℕ∞) ≤ (N₁ ∩ N₂).encard := by rfl

/-- On a finite vertex type, `IsDimVertexSplitAt` expresses the overlap condition via `Set.ncard`.
-/
theorem isDimVertexSplitAt_iff_ncard [Finite V] {G : SimpleGraph V} {d : ℕ} {v : V}
    {N₁ N₂ : Set V} :
    G.IsDimVertexSplitAt d v N₁ N₂ ↔
      1 ≤ d ∧ N₁ ⊆ G.neighborSet v ∧ N₂ ⊆ G.neighborSet v ∧ N₁ ∪ N₂ = G.neighborSet v ∧
        d - 1 ≤ (N₁ ∩ N₂).ncard := by
  have hcast : ((N₁ ∩ N₂).ncard : ℕ∞) = (N₁ ∩ N₂).encard :=
    ENat.natCast_toNat (Set.toFinite (N₁ ∩ N₂)).encard_lt_top.ne
  rw [isDimVertexSplitAt_iff, ← hcast, ← Nat.cast_one (R := ℕ∞), ← ENat.natCast_sub, Nat.cast_le]

/-- A `d`-dimensional vertex-splitting partition satisfies `1 ≤ d`. -/
theorem IsDimVertexSplitAt.one_le {G : SimpleGraph V} {d : ℕ} {v : V} {N₁ N₂ : Set V}
    (h : G.IsDimVertexSplitAt d v N₁ N₂) : 1 ≤ d := h.1

/-- Elements of `N₁` are adjacent to `v` in `G`. -/
theorem IsDimVertexSplitAt.adj_of_mem_left {G : SimpleGraph V} {d : ℕ} {v w : V}
    {N₁ N₂ : Set V} (h : G.IsDimVertexSplitAt d v N₁ N₂) (hw : w ∈ N₁) : G.Adj v w :=
  h.2.1 hw

/-- Elements of `N₂` are adjacent to `v` in `G`. -/
theorem IsDimVertexSplitAt.adj_of_mem_right {G : SimpleGraph V} {d : ℕ} {v w : V}
    {N₁ N₂ : Set V} (h : G.IsDimVertexSplitAt d v N₁ N₂) (hw : w ∈ N₂) : G.Adj v w :=
  h.2.2.1 hw

/-- The split vertex `v` does not lie in `N₁`. -/
theorem IsDimVertexSplitAt.not_mem_left {G : SimpleGraph V} {d : ℕ} {v : V} {N₁ N₂ : Set V}
    (h : G.IsDimVertexSplitAt d v N₁ N₂) : v ∉ N₁ :=
  fun hv ↦ G.loopless.irrefl v (h.adj_of_mem_left hv)

/-- The split vertex `v` does not lie in `N₂`. -/
theorem IsDimVertexSplitAt.not_mem_right {G : SimpleGraph V} {d : ℕ} {v : V} {N₁ N₂ : Set V}
    (h : G.IsDimVertexSplitAt d v N₁ N₂) : v ∉ N₂ :=
  fun hv ↦ G.loopless.irrefl v (h.adj_of_mem_right hv)

/-- `G'` is obtained from `G` by `d`-dimensional vertex splitting if `G'` is isomorphic to
`G.vertexSplitGraph v N₁ N₂` for some valid partition `G.IsDimVertexSplitAt d v N₁ N₂`. -/
def IsDimVertexSplit (d : ℕ) (G : SimpleGraph V) (G' : SimpleGraph W) : Prop :=
  ∃ v N₁ N₂, G.IsDimVertexSplitAt d v N₁ N₂ ∧ Nonempty (G' ≃g G.vertexSplitGraph v N₁ N₂)

/-- Definitional unfolding of `SimpleGraph.IsDimVertexSplit`. -/
theorem isDimVertexSplit_def (d : ℕ) (G : SimpleGraph V) (G' : SimpleGraph W) :
    G.IsDimVertexSplit d G' =
      (∃ v N₁ N₂, G.IsDimVertexSplitAt d v N₁ N₂ ∧
        Nonempty (G' ≃g G.vertexSplitGraph v N₁ N₂)) := by rfl

/-- Unfolding characterization of `SimpleGraph.IsDimVertexSplit`. -/
@[grind =]
theorem isDimVertexSplit_iff {d : ℕ} {G : SimpleGraph V} {G' : SimpleGraph W} :
    G.IsDimVertexSplit d G' ↔
      ∃ v N₁ N₂, G.IsDimVertexSplitAt d v N₁ N₂ ∧
        Nonempty (G' ≃g G.vertexSplitGraph v N₁ N₂) := by rfl

/-- Every valid `d`-dimensional partition `G.IsDimVertexSplitAt d v N₁ N₂` makes
`G.vertexSplitGraph v N₁ N₂` a `d`-dimensional vertex split of `G`. -/
theorem IsDimVertexSplitAt.isDimVertexSplit_vertexSplitGraph {G : SimpleGraph V} {d : ℕ} {v : V}
    {N₁ N₂ : Set V} (h : G.IsDimVertexSplitAt d v N₁ N₂) :
    G.IsDimVertexSplit d (G.vertexSplitGraph v N₁ N₂) :=
  ⟨v, N₁, N₂, h, ⟨Iso.refl⟩⟩

/-- `SimpleGraph.IsDimVertexSplit` is invariant under isomorphism of the target graph. -/
theorem IsDimVertexSplit.of_iso_right {d : ℕ} {G : SimpleGraph V} {G₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph W₂} (h : G.IsDimVertexSplit d G₁) (e : G₁ ≃g G₂) :
    G.IsDimVertexSplit d G₂ :=
  let ⟨v, N₁, N₂, hsplit, ⟨iso⟩⟩ := h
  ⟨v, N₁, N₂, hsplit, ⟨e.symm.trans iso⟩⟩

/-- `SimpleGraph.IsDimVertexSplit` is invariant under isomorphism of the source graph. -/
theorem IsDimVertexSplit.of_iso_left {d : ℕ} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G' : SimpleGraph W} (h : G₁.IsDimVertexSplit d G') (e : G₁ ≃g G₂) :
    G₂.IsDimVertexSplit d G' := by
  obtain ⟨v, N₁, N₂, ⟨hd, h1, h2, hunion, henc⟩, ⟨iso⟩⟩ := h
  have himg_sub : ∀ {S : Set V₁}, S ⊆ G₁.neighborSet v → e '' S ⊆ G₂.neighborSet (e v) := by
    rintro S hS _ ⟨x, hx, rfl⟩
    exact e.map_rel_iff.mpr (hS hx)
  refine ⟨e v, e '' N₁, e '' N₂, ⟨hd, himg_sub h1, himg_sub h2, ?_, ?_⟩, ⟨iso.trans ?_⟩⟩
  · ext y
    simp only [Set.mem_union, Set.mem_image, mem_neighborSet]
    refine ⟨fun hy ↦ ?_, fun hadj ↦ ?_⟩
    · rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact e.map_rel_iff.mpr (h1 hx)
      · exact e.map_rel_iff.mpr (h2 hx)
    · have hx : e.symm y ∈ N₁ ∪ N₂ := by
        rw [hunion, mem_neighborSet]
        simpa [e.left_inv v] using e.symm.map_rel_iff.mpr hadj
      exact hx.elim (fun hx ↦ Or.inl ⟨e.symm y, hx, e.right_inv y⟩)
        (fun hx ↦ Or.inr ⟨e.symm y, hx, e.right_inv y⟩)
  · rwa [← Set.image_inter e.injective, e.injective.encard_image]
  · refine { toEquiv := Equiv.optionCongr e.toEquiv, map_rel_iff' := fun {x y} ↦ ?_ }
    have hm : ∀ (S : Set V₁) (w : V₁), e w ∈ e '' S ↔ w ∈ S := fun S w ↦
      ⟨fun ⟨z, hz, heq⟩ ↦ e.injective heq ▸ hz, fun hw ↦ ⟨w, hw, rfl⟩⟩
    cases x <;> cases y <;> simp [e.injective.eq_iff, hm, e.map_rel_iff]

/-- A `d`-dimensional vertex split of a finite graph increases the number of vertices by `1`. -/
theorem IsDimVertexSplit.card_eq [Fintype V] [Fintype W] {d : ℕ} {G : SimpleGraph V}
    {G' : SimpleGraph W} (hsplit : G.IsDimVertexSplit d G') :
    Fintype.card W = Fintype.card V + 1 := by
  obtain ⟨_, _, _, _, ⟨iso⟩⟩ := hsplit
  rw [Fintype.card_congr iso.toEquiv, Fintype.card_option]

end DimVertexSplitDefs

end SimpleGraph

/-! ### Whiteley's vertex-splitting theorem in arbitrary dimension -/

namespace EuclideanGeometry

section WhiteleyVertexSplitting

private lemma finrank_trivialFlexSubmodule_eq_choose_of_le {V : Type*} [Nonempty V] {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)}
    (hdim : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction) :
    Module.finrank ℝ (trivialFlexSubmodule p) = (d + 1).choose 2 := by
  have hform := finrank_trivialFlexSubmodule_add_choose p
  have hch0 : (d - Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  omega

private lemma le_finrank_direction_affineSpan_of_affineIndependent {V W : Type*} {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)} (f : W → V) [Fintype W] (hW : 1 ≤ Fintype.card W)
    (haff : AffineIndependent ℝ (p ∘ f)) :
    Fintype.card W - 1 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction := by
  classical
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hW
  have hli : LinearIndependent ℝ (fun w : {x : W // x ≠ w₀} ↦ p (f w.1) - p (f w₀)) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (p ∘ f) w₀).mp haff
  have hle : Submodule.span ℝ (Set.range fun w : {x : W // x ≠ w₀} ↦ p (f w.1) - p (f w₀)) ≤
      (affineSpan ℝ (Set.range p)).direction := by
    rw [direction_affineSpan_range_eq_span_sub p (f w₀)]
    exact Submodule.span_mono fun _ ⟨w, hw⟩ ↦ ⟨f w.1, hw⟩
  have hcard1 : Fintype.card {x : W // x = w₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨w₀, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  have hcard : Fintype.card {x : W // x ≠ w₀} = Fintype.card W - 1 := by
    have h2 := Fintype.card_subtype_compl (fun x : W ↦ x = w₀)
    rwa [hcard1] at h2
  exact hcard ▸ (finrank_span_eq_card hli).symm ▸ Submodule.finrank_mono hle

private lemma evalCoord_injective_general {V : Type*} [Finite V] [DecidableEq V] (d : ℕ) :
    Function.Injective (fun (φ : (V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ) (ak : V × Fin d) ↦
      φ (Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)))) := by
  let _ : Fintype V := Fintype.ofFinite V
  intro φ₁ φ₂ h
  refine LinearMap.ext fun f ↦ ?_
  have hf : f = ∑ ak : V × Fin d,
      f ak.1 ak.2 • Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)) := by
    ext a k
    simp [Fintype.sum_prod_type, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Pi.single_apply, EuclideanSpace.single]
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun ak _ ↦ congrArg (f ak.1 ak.2 • ·) (congr_fun h ak)

private lemma rank_matrix_eq_finrank_range {V I : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (row : I → (V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ) :
    let M : Matrix I (V × Fin d) ℝ :=
      Matrix.of fun e ak ↦ row e (Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)))
    M.rank = Module.finrank ℝ (LinearMap.range (LinearMap.pi row)) := by
  intro M
  let coordEquiv : (V → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (V × Fin d → ℝ) :=
    { toFun := fun f ak ↦ f ak.1 ak.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g a ↦ WithLp.toLp 2 (fun k ↦ g (a, k))
      left_inv := fun f ↦ funext fun a ↦ by ext k; rfl
      right_inv := fun g ↦ funext fun ak ↦ rfl }
  have hcomp : LinearMap.pi row = M.mulVecLin.comp coordEquiv.toLinearMap := by
    refine LinearMap.ext fun f ↦ funext fun e ↦ ?_
    have hf : f = ∑ ak : V × Fin d,
        f ak.1 ak.2 • Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)) := by
      ext a k
      simp [Fintype.sum_prod_type, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Pi.single_apply, EuclideanSpace.single]
    change row e f = ∑ ak : V × Fin d, M e ak * f ak.1 ak.2
    conv_lhs => rw [hf, map_sum]
    simp only [map_smul, smul_eq_mul, M, Matrix.of_apply, mul_comm]
  rw [hcomp, LinearMap.range_comp]
  have hrange : LinearMap.range coordEquiv.toLinearMap = ⊤ := by
    rw [LinearEquiv.toLinearMap_eq_ofClass]
    exact coordEquiv.range
  rw [hrange, Submodule.map_top]; rfl

private lemma finrank_range_asimowRoth_eq_finrank_range_pi {V : Type*} [Finite V] {d : ℕ}
    (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) =
      Module.finrank ℝ (LinearMap.range (LinearMap.pi fun e : G.edgeSet ↦
        undirectedRigidityRow p e.1)) := by
  have _ : Fintype V := Fintype.ofFinite V
  let R₀ := LinearMap.pi fun e : G.edgeSet ↦ undirectedRigidityRow p e.1
  have hker : LinearMap.ker (asimowRothRigidityMap G p) = LinearMap.ker R₀ := by
    ext u
    simp only [LinearMap.mem_ker, funext_iff, asimowRothRigidityMap_apply,
      LinearMap.pi_apply, Pi.zero_apply, Subtype.forall, Prod.forall, Sym2.forall,
      SimpleGraph.mem_edgeSet, undirectedRigidityRow_mk, R₀]
  exact ((asimowRothRigidityMap G p).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans R₀.quotKerEquivRange)).finrank_eq

private lemma poly_eval_rigidityEntry_gen {V : Type*} [DecidableEq V] {d : ℕ}
    (Q : V → Fin d → Polynomial ℝ) (q : V → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hQ : ∀ a k, (Q a k).eval t = q a k) (e : Sym2 V) (ak : V × Fin d) :
    (Sym2.lift ⟨fun a b ↦
      (if ak.1 = a then Q a ak.2 - Q b ak.2 else 0) +
      (if ak.1 = b then Q b ak.2 - Q a ak.2 else 0),
      fun _ _ ↦ add_comm _ _⟩ e).eval t =
      undirectedRigidityRow q e (Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ))) := by
  induction e using Sym2.inductionOn with | _ a b =>
  rw [Sym2.lift_mk, undirectedRigidityRow_mk, PiLp.inner_apply, Finset.sum_eq_single ak.2]
  · simp only [Polynomial.eval_add, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      Pi.single_apply]
    by_cases hxa : a = ak.1 <;> by_cases hxb : b = ak.1 <;>
      simp [hxa, hxb, eq_comm, EuclideanSpace.single, hQ]
  · intro k _ hkx
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Pi.single_apply]
    by_cases hxa : a = ak.1 <;> by_cases hxb : b = ak.1 <;>
      simp [hxa, hxb, EuclideanSpace.single, hkx]
  · exact fun hx ↦ (hx (Finset.mem_univ ak.2)).elim

private lemma inner_single_sub_single_gen {V : Type*} [DecidableEq V] {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) (a b : V) (ak : V × Fin d) :
    let f : V → EuclideanSpace ℝ (Fin d) :=
      Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ))
    ⟪u, f a - f b⟫_ℝ =
      (if ak.1 = a then u ak.2 else 0) - (if ak.1 = b then u ak.2 else 0) := by
  intro f
  dsimp only [f]
  rw [PiLp.inner_apply, Finset.sum_eq_single ak.2]
  · simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Pi.single_apply]
    by_cases hxa : a = ak.1 <;> by_cases hxb : b = ak.1 <;>
      simp [hxa, hxb, eq_comm, EuclideanSpace.single]
  · intro k _ hkx
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Pi.single_apply]
    by_cases hxa : a = ak.1 <;> by_cases hxb : b = ak.1 <;>
      simp [hxa, hxb, EuclideanSpace.single, hkx]
  · exact fun hx ↦ (hx (Finset.mem_univ ak.2)).elim

private lemma exists_nonzero_mem_orth_span {d : ℕ} {X : Type*} [Fintype X]
    (hX : Fintype.card X < d) (v : X → EuclideanSpace ℝ (Fin d)) :
    ∃ u : EuclideanSpace ℝ (Fin d), u ∈ (Submodule.span ℝ (Set.range v))ᗮ ∧ u ≠ 0 := by
  let S := Submodule.span ℝ (Set.range v)
  have hS_le : Module.finrank ℝ S ≤ Fintype.card X := finrank_range_le_card v
  have horth := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at horth
  have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
  have hne : Sᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hpos; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨u, hu_mem, hu_ne⟩

private lemma eq_zero_of_mem_orth_span_eq_zero {d : ℕ} {X : Type*} [Fintype X]
    {v : X → EuclideanSpace ℝ (Fin d)} (hli : LinearIndependent ℝ v)
    (hcard : Fintype.card X + 1 = d) {u : EuclideanSpace ℝ (Fin d)}
    (hu_orth : u ∈ (Submodule.span ℝ (Set.range v))ᗮ) (hu_ne : u ≠ 0)
    {z : EuclideanSpace ℝ (Fin d)} (hz_orth : z ∈ (Submodule.span ℝ (Set.range v))ᗮ)
    (hzu : ⟪u, z⟫_ℝ = 0) : z = 0 := by
  let S := Submodule.span ℝ (Set.range v)
  have hS_dim : Module.finrank ℝ S = Fintype.card X := finrank_span_eq_card hli
  have horth := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, hS_dim] at horth
  have hdim1 : Module.finrank ℝ Sᗮ = 1 := by omega
  have hspan_u : Submodule.span ℝ {u} = Sᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_orth)) ?_
    rw [finrank_span_singleton hu_ne, hdim1]
  have hz_span : z ∈ Submodule.span ℝ {u} := hspan_u ▸ hz_orth
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz_span
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_eq_zero] at hzu
  rcases hzu with hc | hu0
  · simp [hc]
  · exact (hu_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hu0))).elim

private def vertexSplitProj {V : Type*} (v : V) : Option V → V
  | none => v
  | some w => w

private lemma isInfinitesimallyRigid_vertexSplitGraph_aux {V : Type*} [Finite V]
    [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V}
    {p : V → EuclideanSpace ℝ (Fin d)} (hrig : IsInfinitesimallyRigid G p)
    (hsplit : G.IsDimVertexSplitAt d v N₁ N₂) {X : Finset V}
    (hXsub : (X : Set V) ⊆ N₁ ∩ N₂) (hXcard : X.card = d - 1)
    (haff : AffineIndependent ℝ (fun w : (insert v X : Finset V) ↦ p w.1)) :
    ∃ p' : Option V → EuclideanSpace ℝ (Fin d),
      p' none = p v ∧ (∀ w : V, w ≠ v → p' (some w) = p w) ∧
      IsInfinitesimallyRigid (G.vertexSplitGraph v N₁ N₂) p' := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  have hd : 1 ≤ d := hsplit.one_le
  have hvX : v ∉ X := fun hv ↦ hsplit.not_mem_left (hXsub (Finset.mem_coe.mpr hv)).1
  let G' := G.vertexSplitGraph v N₁ N₂
  let E' := EuclideanSpace ℝ (Fin d)
  let p₀' : Option V → E' := p ∘ vertexSplitProj v
  let e_nv : G'.edgeSet := ⟨s(none, some v), by simp [G']⟩
  let vecX : X → E' := fun w ↦ p w.1 - p v
  have hli_X : LinearIndependent ℝ vecX := by
    let v_ins : (insert v X : Finset V) := ⟨v, Finset.mem_insert_self v X⟩
    let haff_vsub := (affineIndependent_iff_linearIndependent_vsub ℝ
      (fun w : (insert v X : Finset V) ↦ p w.1) v_ins).mp haff
    let g : X → {w : (insert v X : Finset V) // w ≠ v_ins} := fun w ↦
      ⟨⟨w.1, Finset.mem_insert_of_mem w.2⟩,
        fun h ↦ by have hwv : w.1 = v := congrArg Subtype.val h; exact hvX (hwv ▸ w.2)⟩
    have hg : Function.Injective g := fun a b h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
    exact haff_vsub.comp g hg
  obtain ⟨u, hu_orth, hu_ne⟩ := exists_nonzero_mem_orth_span
    (by simp [hXcard]; omega : Fintype.card X < d) vecX
  let row_nv : (Option V → E') →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ⟪u, f (some v) - f none⟫_ℝ
      map_add' := fun f₁ f₂ ↦ by
        simp only [Pi.add_apply]
        rw [show f₁ (some v) + f₂ (some v) - (f₁ none + f₂ none) =
            (f₁ (some v) - f₁ none) + (f₂ (some v) - f₂ none) by abel, inner_add_right]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
  let row₀ : G'.edgeSet → ((Option V → E') →ₗ[ℝ] ℝ) := fun e ↦
    if e = e_nv then row_nv else undirectedRigidityRow p₀' e.1
  let R₀ := LinearMap.pi row₀
  let kerEquiv : LinearMap.ker R₀ ≃ₗ[ℝ] trivialFlexSubmodule p :=
    { toFun := fun f ↦ by
        have hf_mem : ∀ e : G'.edgeSet, row₀ e f.1 = 0 := fun e ↦
          congr_fun (LinearMap.mem_ker.mp f.2) e
        have hnv : ⟪u, f.1 (some v) - f.1 none⟫_ℝ = 0 := by
          simpa [row₀, row_nv] using hf_mem e_nv
        have hdiff_orth : f.1 (some v) - f.1 none ∈ (Submodule.span ℝ (Set.range vecX))ᗮ := by
          rw [Submodule.mem_orthogonal']
          intro y hy
          refine Submodule.span_induction (fun _ ⟨w, hw_eq⟩ ↦ ?_) (inner_zero_right _)
            (fun _ _ _ _ ih₁ ih₂ ↦ by rw [inner_add_right, ih₁, ih₂, add_zero])
            (fun r _ _ ih ↦ by rw [real_inner_smul_right, ih, mul_zero]) hy
          rw [← hw_eq, real_inner_comm]
          have hw_ne : w.1 ≠ v := fun h ↦ hvX (h ▸ w.2)
          have hw1 : w.1 ∈ N₁ := (hXsub (Finset.mem_coe.mpr w.2)).1
          have hw2 : w.1 ∈ N₂ := (hXsub (Finset.mem_coe.mpr w.2)).2
          let e₁ : G'.edgeSet := ⟨s(none, some w.1), Or.inr ⟨hw_ne, hw1⟩⟩
          let e₂ : G'.edgeSet := ⟨s(some v, some w.1), Or.inl ⟨rfl, hw_ne, hw2⟩⟩
          have he₁ : e₁ ≠ e_nv := fun h ↦ hw_ne (by simpa [e₁, e_nv] using congrArg Subtype.val h)
          have he₂ : e₂ ≠ e_nv := fun h ↦ by
            have h' := congrArg Subtype.val h
            simp [e₂, e_nv] at h'
          have h1 : ⟪p v - p w.1, f.1 none - f.1 (some w.1)⟫_ℝ = 0 := by
            simpa [row₀, he₁, e₁, p₀', vertexSplitProj] using hf_mem e₁
          have h2 : ⟪p v - p w.1, f.1 (some v) - f.1 (some w.1)⟫_ℝ = 0 := by
            simpa [row₀, he₂, e₂, p₀', vertexSplitProj] using hf_mem e₂
          change ⟪p w.1 - p v, f.1 (some v) - f.1 none⟫_ℝ = 0
          rw [show p w.1 - p v = -(p v - p w.1) by abel,
            show f.1 (some v) - f.1 none =
              (f.1 (some v) - f.1 (some w.1)) - (f.1 none - f.1 (some w.1)) by abel,
            inner_neg_left, inner_sub_right, h2, h1, sub_zero, neg_zero]
        have hsv_eq : f.1 (some v) = f.1 none := sub_eq_zero.mp <|
          eq_zero_of_mem_orth_span_eq_zero hli_X (by simp [hXcard]; omega) hu_orth hu_ne
            hdiff_orth hnv
        refine ⟨f.1 ∘ Option.some, ?_⟩
        rw [← isInfinitesimallyRigid_iff.mp hrig, LinearMap.mem_ker]
        ext ⟨⟨a, b⟩, hab⟩
        rw [asimowRothRigidityMap_apply, Pi.zero_apply]
        change ⟪p a - p b, f.1 (some a) - f.1 (some b)⟫_ℝ = 0
        by_cases hav : a = v
        · subst hav
          have hb_ne : b ≠ a := hab.ne.symm
          have hb_mem : b ∈ N₁ ∪ N₂ := hsplit.2.2.2.1.symm ▸ (hab : b ∈ G.neighborSet a)
          rcases hb_mem with hb1 | hb2
          · let e₁ : G'.edgeSet := ⟨s(none, some b), Or.inr ⟨hb_ne, hb1⟩⟩
            have he₁ : e₁ ≠ e_nv := fun h ↦ hb_ne (by simpa [e₁, e_nv] using congrArg Subtype.val h)
            have h1 := hf_mem e₁
            simp only [row₀, he₁, ↓reduceIte, e₁, undirectedRigidityRow_mk, p₀',
              Function.comp_apply, vertexSplitProj] at h1
            rwa [hsv_eq]
          · let e₂ : G'.edgeSet := ⟨s(some a, some b), Or.inl ⟨rfl, hb_ne, hb2⟩⟩
            have he₂ : e₂ ≠ e_nv := fun h ↦ by
              have h' := congrArg Subtype.val h
              simp [e₂, e_nv] at h'
            have h2 := hf_mem e₂
            simpa [row₀, he₂, e₂, p₀', vertexSplitProj] using h2
        · by_cases hbv : b = v
          · subst hbv
            have ha_ne : a ≠ b := hab.ne
            have ha_mem : a ∈ N₁ ∪ N₂ := hsplit.2.2.2.1.symm ▸ (hab.symm : a ∈ G.neighborSet b)
            rcases ha_mem with ha1 | ha2
            · let e₁ : G'.edgeSet := ⟨s(none, some a), Or.inr ⟨ha_ne, ha1⟩⟩
              have he₁ : e₁ ≠ e_nv := fun h ↦
                ha_ne (by simpa [e₁, e_nv] using congrArg Subtype.val h)
              have h1 := hf_mem e₁
              simp only [row₀, he₁, ↓reduceIte, e₁, undirectedRigidityRow_mk, p₀',
                Function.comp_apply, vertexSplitProj] at h1
              rw [hsv_eq, inner_sub_neg_swap]; exact h1
            · let e₂ : G'.edgeSet := ⟨s(some b, some a), Or.inl ⟨rfl, ha_ne, ha2⟩⟩
              have he₂ : e₂ ≠ e_nv := fun h ↦ by
                have h' := congrArg Subtype.val h
                simp [e₂, e_nv] at h'
              have h2 := hf_mem e₂
              simp only [row₀, he₂, ↓reduceIte, e₂, undirectedRigidityRow_mk, p₀',
                Function.comp_apply, vertexSplitProj] at h2
              rw [inner_sub_neg_swap]; exact h2
          · let e₃ : G'.edgeSet := ⟨s(some a, some b), Or.inr (Or.inr ⟨hav, hbv, hab⟩)⟩
            have he₃ : e₃ ≠ e_nv := fun h ↦ by
              have h' := congrArg Subtype.val h
              simp [e₃, e_nv] at h'
            have h3 := hf_mem e₃
            simpa [row₀, he₃, e₃, p₀', vertexSplitProj] using h3
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl
      invFun := fun g ↦ ⟨g.1 ∘ vertexSplitProj v, by
        rw [LinearMap.mem_ker]
        ext e
        simp only [R₀, LinearMap.pi_apply, Pi.zero_apply]
        by_cases he : e = e_nv
        · subst he; simp [row₀, row_nv, vertexSplitProj]
        · obtain ⟨m, hm, hmg⟩ := mem_trivialFlexSubmodule_iff.mp g.2
          simp only [row₀, he, ↓reduceIte]
          rcases e with ⟨e, _⟩
          induction e using Sym2.inductionOn with | _ x y =>
          rw [undirectedRigidityRow_mk, ← hmg]
          simpa [p₀', Function.comp_apply, real_inner_comm] using
            hm (p (vertexSplitProj v x)) (p (vertexSplitProj v y))⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun x ↦ by
        have hnv : ⟪u, f.1 (some v) - f.1 none⟫_ℝ = 0 := by
          simpa [R₀, row₀, row_nv] using congr_fun (LinearMap.mem_ker.mp f.2) e_nv
        have hdiff_orth : f.1 (some v) - f.1 none ∈ (Submodule.span ℝ (Set.range vecX))ᗮ := by
          rw [Submodule.mem_orthogonal']
          intro y hy
          refine Submodule.span_induction (fun _ ⟨w, hw_eq⟩ ↦ ?_) (inner_zero_right _)
            (fun _ _ _ _ ih₁ ih₂ ↦ by rw [inner_add_right, ih₁, ih₂, add_zero])
            (fun r _ _ ih ↦ by rw [real_inner_smul_right, ih, mul_zero]) hy
          rw [← hw_eq, real_inner_comm]
          have hw_ne : w.1 ≠ v := fun h ↦ hvX (h ▸ w.2)
          have hw1 : w.1 ∈ N₁ := (hXsub (Finset.mem_coe.mpr w.2)).1
          have hw2 : w.1 ∈ N₂ := (hXsub (Finset.mem_coe.mpr w.2)).2
          let e₁ : G'.edgeSet := ⟨s(none, some w.1), Or.inr ⟨hw_ne, hw1⟩⟩
          let e₂ : G'.edgeSet := ⟨s(some v, some w.1), Or.inl ⟨rfl, hw_ne, hw2⟩⟩
          have he₁ : e₁ ≠ e_nv := fun h ↦ hw_ne (by simpa [e₁, e_nv] using congrArg Subtype.val h)
          have he₂ : e₂ ≠ e_nv := fun h ↦ by
            have h' := congrArg Subtype.val h
            simp [e₂, e_nv] at h'
          have h1 : ⟪p v - p w.1, f.1 none - f.1 (some w.1)⟫_ℝ = 0 := by
            simpa [R₀, row₀, he₁, e₁, p₀', vertexSplitProj] using
              congr_fun (LinearMap.mem_ker.mp f.2) e₁
          have h2 : ⟪p v - p w.1, f.1 (some v) - f.1 (some w.1)⟫_ℝ = 0 := by
            simpa [R₀, row₀, he₂, e₂, p₀', vertexSplitProj] using
              congr_fun (LinearMap.mem_ker.mp f.2) e₂
          change ⟪p w.1 - p v, f.1 (some v) - f.1 none⟫_ℝ = 0
          rw [show p w.1 - p v = -(p v - p w.1) by abel,
            show f.1 (some v) - f.1 none =
              (f.1 (some v) - f.1 (some w.1)) - (f.1 none - f.1 (some w.1)) by abel,
            inner_neg_left, inner_sub_right, h2, h1, sub_zero, neg_zero]
        have hsv_eq : f.1 (some v) = f.1 none := sub_eq_zero.mp <|
          eq_zero_of_mem_orth_span_eq_zero hli_X (by simp [hXcard]; omega) hu_orth hu_ne
            hdiff_orth hnv
        cases x with
        | none => simp [vertexSplitProj, hsv_eq]
        | some w => rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have _ : Nonempty V := ⟨v⟩
  have hdir_p : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction := by
    have hle := le_finrank_direction_affineSpan_of_affineIndependent
      (Subtype.val : ↥(insert v X : Finset V) → V)
      (by rw [Fintype.card_coe]; exact Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v X⟩) haff
    rwa [Fintype.card_coe, Finset.card_insert_of_notMem hvX, hXcard,
      show d - 1 + 1 - 1 = d - 1 by omega] at hle
  have htriv_p : Module.finrank ℝ (trivialFlexSubmodule p) = (d + 1).choose 2 :=
    finrank_trivialFlexSubmodule_eq_choose_of_le hdir_p
  have hker_R₀ : Module.finrank ℝ (LinearMap.ker R₀) = (d + 1).choose 2 := by
    rw [kerEquiv.finrank_eq, htriv_p]
  have hrn_R₀ := LinearMap.finrank_range_add_finrank_ker R₀
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_option] at hrn_R₀
  have hE' : Module.finrank ℝ E' = d := finrank_euclideanSpace_fin
  have hV_ge : d ≤ Fintype.card V := by
    have hsub : (insert v X : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hvX, hXcard] at hsub; omega
  have hchoose_le : (d + 1).choose 2 ≤ d * (Fintype.card V + 1) := by
    have h2 : 2 * (d + 1).choose 2 = (d + 1) * d := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (by simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (d + 1)
        |>.two_dvd)
    have hmul : (d + 1) * d ≤ 2 * (d * (Fintype.card V + 1)) := by nlinarith
    omega
  let r : ℕ := d * (Fintype.card V + 1) - (d + 1).choose 2
  rw [hE', mul_comm (Fintype.card V + 1) d] at hrn_R₀
  have hr_eq : Module.finrank ℝ (LinearMap.range R₀) = r := by omega
  let M₀ : Matrix G'.edgeSet (Option V × Fin d) ℝ :=
    Matrix.of fun e ak ↦ row₀ e (Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)))
  have hM₀_rank : M₀.rank = r := by
    rw [← hr_eq]
    exact rank_matrix_eq_finrank_range row₀
  obtain ⟨rows, cols, hdet_ne⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hM₀_rank.ge
  let Q : Option V → Fin d → Polynomial ℝ := fun a k ↦
    Polynomial.C (p₀' a k) + if a = some v then Polynomial.X * Polynomial.C (u k) else 0
  let polyEntry : Sym2 (Option V) → Option V × Fin d → Polynomial ℝ := fun e ak ↦
    Sym2.lift ⟨fun a b ↦
      (if ak.1 = a then Q a ak.2 - Q b ak.2 else 0) +
      (if ak.1 = b then Q b ak.2 - Q a ak.2 else 0),
      fun _ _ ↦ add_comm _ _⟩ e
  let N : Matrix G'.edgeSet (Option V × Fin d) (Polynomial ℝ) := Matrix.of fun e ak ↦
    if e = e_nv then Polynomial.C (M₀ e_nv ak) else polyEntry e.1 ak
  have hQ0 : ∀ a k, (Q a k).eval 0 = p₀' a k := fun a k ↦ by
    by_cases ha : a = some v <;> simp [Q, ha]
  have hN0 : N.map (Polynomial.evalRingHom 0) = M₀ := by
    ext e ak
    simp only [Matrix.map_apply, N, Matrix.of_apply, Polynomial.coe_evalRingHom]
    by_cases he : e = e_nv
    · subst he; simp [M₀]
    · dsimp only [M₀, Matrix.of_apply, row₀]
      rw [ite_eq_right_iff.mpr (fun h ↦ (he h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (he h).elim)]
      simpa [polyEntry] using poly_eval_rigidityEntry_gen Q p₀' 0 hQ0 e.1 ak
  let P : Polynomial ℝ := (N.submatrix rows cols).det
  have hP0 : P.eval 0 ≠ 0 := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      ← Matrix.submatrix_map, hN0]
    exact hdet_ne
  have hXP_ne : Polynomial.X * P ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun hP ↦ by
    rw [hP, Polynomial.eval_zero] at hP0; exact hP0 rfl
  have hex_t : ∃ t : ℝ, (Polynomial.X * P).eval t ≠ 0 := by
    by_contra! hall
    have hsub : (Set.univ : Set ℝ) ⊆ ((Polynomial.X * P).roots.toFinset : Set ℝ) := fun t _ ↦ by
      simp [Polynomial.mem_roots hXP_ne, Polynomial.IsRoot.def, hall t]
    exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)
  obtain ⟨t, ht_prod⟩ := hex_t
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at ht_prod
  obtain ⟨ht0, hPt⟩ := ht_prod
  let p'_t : Option V → E' := fun a ↦ p₀' a + if a = some v then t • u else 0
  have hQt : ∀ a k, (Q a k).eval t = p'_t a k := fun a k ↦ by
    by_cases ha : a = some v
    · dsimp only [p'_t, E']
      simp [Q, ha]; ring
    · simp [Q, p'_t, ha]
  let M_t : Matrix G'.edgeSet (Option V × Fin d) ℝ := Matrix.of fun e ak ↦
    undirectedRigidityRow p'_t e.1 (Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)))
  have hMt_entry : ∀ e ak, M_t e ak = (polyEntry e.1 ak).eval t := fun e ak ↦
    (poly_eval_rigidityEntry_gen Q p'_t t hQt e.1 ak).symm
  have hM_env : ∀ ak, M_t e_nv ak = t * M₀ e_nv ak := fun ak ↦ by
    have hrhs : M₀ e_nv ak =
        (if ak.1 = some v then u ak.2 else 0) - (if ak.1 = none then u ak.2 else 0) := by
      simpa [M₀, row₀, row_nv] using inner_single_sub_single_gen u (some v) none ak
    have hQ_nv : (Q (some v) ak.2).eval t - (Q none ak.2).eval t = t * u ak.2 := by
      simp [Q, p₀', vertexSplitProj]; ring
    have hQ_vn : (Q none ak.2).eval t - (Q (some v) ak.2).eval t = -(t * u ak.2) := by
      linarith
    rw [hMt_entry e_nv ak, hrhs]
    simp only [polyEntry, e_nv, Sym2.lift_mk, Polynomial.eval_add]
    by_cases h1 : ak.1 = none
    · simp [h1, hQ_vn]
    · by_cases h2 : ak.1 = some v
      · simp [h2, hQ_nv]
      · simp [h1, h2]
  have hdet_Mt : (M_t.submatrix rows cols).det ≠ 0 := by
    by_cases hhit : ∃ i₀ : Fin r, rows i₀ = e_nv
    · obtain ⟨i₀, hi₀⟩ := hhit
      have hsub_eq : M_t.submatrix rows cols =
          ((N.map (Polynomial.evalRingHom t)).submatrix rows cols).updateRow i₀
            (t • ((N.map (Polynomial.evalRingHom t)).submatrix rows cols i₀)) := by
        ext i j
        by_cases hi : i = i₀
        · subst hi
          simp only [Matrix.submatrix_apply, hi₀, hM_env, Matrix.updateRow_self,
            Pi.smul_apply, smul_eq_mul, Matrix.map_apply, N, ↓reduceIte, Matrix.of_apply,
            Polynomial.coe_evalRingHom, Polynomial.eval_C]
        · have hne_nv : rows i ≠ e_nv := fun h ↦ hi (rows.injective (h.trans hi₀.symm))
          simp [Matrix.updateRow_ne hi, hMt_entry, N, hne_nv]
      rw [hsub_eq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      have hdet_Nt : ((N.map (Polynomial.evalRingHom t)).submatrix rows cols).det = P.eval t := by
        rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
          ← Matrix.submatrix_map]
      rw [hdet_Nt]
      exact mul_ne_zero ht0 hPt
    · have hsub_eq : M_t.submatrix rows cols =
          (N.map (Polynomial.evalRingHom t)).submatrix rows cols := by
        ext i j
        have hne_nv : rows i ≠ e_nv := fun h ↦ hhit ⟨i, h⟩
        simp [hMt_entry, N, hne_nv]
      rw [hsub_eq]
      have hdet_Nt : ((N.map (Polynomial.evalRingHom t)).submatrix rows cols).det = P.eval t := by
        rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
          ← Matrix.submatrix_map]
      rw [hdet_Nt]
      exact hPt
  have hr_le : r ≤ Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G' p'_t)) := by
    rw [finrank_range_asimowRoth_eq_finrank_range_pi, ← rank_matrix_eq_finrank_range]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rows, cols, hdet_Mt⟩
  let g_ins : ↥(insert v X : Finset V) → Option V :=
    fun w ↦ if w.1 = v then none else some w.1
  have hcomp_aff : p'_t ∘ g_ins = fun w : ↥(insert v X : Finset V) ↦ p w.1 := by
    ext w k
    by_cases hw : w.1 = v
    · simp [g_ins, hw, p'_t, p₀', vertexSplitProj]
    · simp [g_ins, hw, p'_t, p₀', vertexSplitProj]
  have haff_pt : AffineIndependent ℝ (p'_t ∘ g_ins) := hcomp_aff ▸ haff
  have hdir_pt : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range p'_t)).direction := by
    have hle := le_finrank_direction_affineSpan_of_affineIndependent g_ins
      (by rw [Fintype.card_coe]; exact Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v X⟩)
      haff_pt
    rwa [Fintype.card_coe, Finset.card_insert_of_notMem hvX, hXcard,
      show d - 1 + 1 - 1 = d - 1 by omega] at hle
  have htriv_pt : Module.finrank ℝ (trivialFlexSubmodule p'_t) = (d + 1).choose 2 :=
    finrank_trivialFlexSubmodule_eq_choose_of_le hdir_pt
  have hrn_pt := LinearMap.finrank_range_add_finrank_ker (asimowRothRigidityMap G' p'_t)
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_option] at hrn_pt
  rw [finrank_euclideanSpace_fin, mul_comm (Fintype.card V + 1) d] at hrn_pt
  have htriv_le_ker : Module.finrank ℝ (trivialFlexSubmodule p'_t) ≤
      Module.finrank ℝ (LinearMap.ker (asimowRothRigidityMap G' p'_t)) :=
    Submodule.finrank_mono (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G' p'_t)
  have hrig_pt : IsInfinitesimallyRigid G' p'_t := by
    rw [isInfinitesimallyRigid_iff]
    dsimp only [r] at hr_le
    exact (Submodule.eq_of_le_of_finrank_eq
      (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G' p'_t) (by omega)).symm
  refine ⟨p'_t, by simp [p'_t, p₀', vertexSplitProj], fun w hw ↦ ?_, hrig_pt⟩
  simp [p'_t, hw, p₀', vertexSplitProj]

/-- **Whiteley's Vertex-Splitting Theorem (framework form)**: if `(G, p)` is infinitesimally
rigid in `ℝ^d`, `G.IsDimVertexSplitAt d v N₁ N₂`, and `X ⊆ N₁ ∩ N₂` has `d - 1` vertices with
`{p(w) | w ∈ insert v X}` affinely independent, then there exists a realization `p'` of
`G.vertexSplitGraph v N₁ N₂` matching `p` on `none ↦ p v` and `some w ↦ p w` (`w ≠ v`) that is
infinitesimally rigid in `ℝ^d`. -/
theorem isInfinitesimallyRigid_vertexSplitGraph {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hrig : IsInfinitesimallyRigid G p) (hsplit : G.IsDimVertexSplitAt d v N₁ N₂)
    {X : Finset V} (hXsub : (X : Set V) ⊆ N₁ ∩ N₂) (hXcard : X.card = d - 1)
    (haff : AffineIndependent ℝ (fun w : (insert v X : Finset V) ↦ p w.1)) :
    ∃ p' : Option V → EuclideanSpace ℝ (Fin d),
      p' none = p v ∧ (∀ w : V, w ≠ v → p' (some w) = p w) ∧
      IsInfinitesimallyRigid (G.vertexSplitGraph v N₁ N₂) p' := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  exact isInfinitesimallyRigid_vertexSplitGraph_aux hrig hsplit hXsub hXcard haff

end WhiteleyVertexSplitting

end EuclideanGeometry

namespace SimpleGraph

/-- **Whiteley's Vertex-Splitting Theorem (generic graph form)**: `d`-dimensional vertex
splitting preserves generic `d`-rigidity of finite simple graphs. -/
theorem IsRigidGraph.of_isDimVertexSplit {V W : Type*} [Finite V] {d : ℕ}
    {G : SimpleGraph V} {G' : SimpleGraph W} (hG : G.IsRigidGraph d)
    (hsplit : G.IsDimVertexSplit d G') : G'.IsRigidGraph d := by
  classical
  obtain ⟨v, N₁, N₂, hsplitAt, ⟨iso⟩⟩ := hsplit
  have hncard : d - 1 ≤ (N₁ ∩ N₂).ncard :=
    ((isDimVertexSplitAt_iff_ncard).mp hsplitAt).2.2.2.2
  have _ : Fintype ↥(N₁ ∩ N₂) := Fintype.ofFinite _
  have hcard_fin : d - 1 ≤ (N₁ ∩ N₂).toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hcard_fin
  have hXset : (X : Set V) ⊆ N₁ ∩ N₂ := by
    intro x hx; exact (Set.mem_toFinset).mp (hXsub hx)
  obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig V Finite.to_countable d
  have hrig_p : EuclideanGeometry.IsInfinitesimallyRigid G p :=
    isRigidGraph_iff_forall_isGenericConfig.mp hG p hp
  have hvX : v ∉ X := fun hv ↦ hsplitAt.not_mem_left (hXset (Finset.mem_coe.mpr hv)).1
  have hhd := hsplitAt.one_le
  have haff : AffineIndependent ℝ (fun w : (insert v X : Finset V) ↦ p w.1) :=
    hp.inGeneralPosition (insert v X) (by
      rw [Finset.card_insert_of_notMem hvX, hXcard]; omega)
  obtain ⟨p', _, _, hrig'⟩ :=
    EuclideanGeometry.isInfinitesimallyRigid_vertexSplitGraph hrig_p hsplitAt hXset hXcard haff
  exact (iso.isRigidGraph_iff d).mpr ⟨p', hrig'⟩

end SimpleGraph

/-! ### Infinitesimal and generic rigidity gluing -/

namespace EuclideanGeometry

section RigidityGluing

private lemma skewSymmetric_eq_zero_of_vanish_on_codim_le_one {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : IsSkewSymmetricLinearMap A)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hW_dim : d - 1 ≤ Module.finrank ℝ W) (hvan : ∀ w ∈ W, A w = 0) : A = 0 := by
  have hmap_orth : ∀ z ∈ Wᗮ, A z ∈ Wᗮ := fun z hz ↦ by
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hsk := hA z w
    rwa [hvan w hw, inner_zero_right, add_zero] at hsk
  have horth_dim : Module.finrank ℝ Wᗮ ≤ 1 := by
    have horth := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at horth
    omega
  refine LinearMap.ext fun y ↦ ?_
  have hdec : y = W.starProjection y + Wᗮ.starProjection y := by simp
  rw [hdec, map_add, hvan _ (W.starProjection_apply_mem y), zero_add]
  let z := Wᗮ.starProjection y
  change A z = 0
  by_cases hz : z = 0
  · simp [hz]
  · have hz_mem : z ∈ Wᗮ := Wᗮ.starProjection_apply_mem y
    have hspan_eq : Submodule.span ℝ {z} = Wᗮ := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem)) ?_
      have hdim1 : Module.finrank ℝ (Submodule.span ℝ {z}) = 1 := finrank_span_singleton hz
      have hpos : 1 ≤ Module.finrank ℝ Wᗮ := by
        rw [← hdim1]
        exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem))
      omega
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ hmap_orth z hz_mem)
    have h0 := hA.inner_self_eq_zero z
    rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at h0
    rcases h0 with hc0 | hz0
    · rw [← hc, hc0, zero_smul]
    · exact (hz (norm_eq_zero.mp (sq_eq_zero_iff.mp hz0))).elim

private lemma rigidMotion_eq_zero_of_vanish_on_set {V : Type*} {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : IsInfinitesimalRigidMotion v) {S : Set V} (hne : S.Nonempty)
    (hdim : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (p '' S)).direction)
    (hvan : ∀ x ∈ S, v (p x) = 0) : v = 0 := by
  obtain ⟨A, hA, b, hAb⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
  obtain ⟨x₀, hx₀⟩ := hne
  let W := (affineSpan ℝ (p '' S)).direction
  have hW_eq : W = Submodule.span ℝ (Set.range fun x : S ↦ p x.1 - p x₀) := by
    have hrange : Set.range (fun x : S ↦ p x.1) = p '' S := by ext; simp
    dsimp only [W]
    rw [← hrange]
    exact direction_affineSpan_range_eq_span_sub (fun x : S ↦ p x.1) ⟨x₀, hx₀⟩
  have hA_van : ∀ w ∈ W, A w = 0 := by
    intro w hw
    rw [hW_eq] at hw
    refine Submodule.span_induction (fun _ ⟨x, hx⟩ ↦ ?_) (map_zero A)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, ih₁, ih₂, add_zero])
      (fun r _ _ ih ↦ by rw [map_smul, ih, smul_zero]) hw
    have hx0 : A (p x.1) + b = 0 := by rw [← hAb (p x.1)]; exact hvan x.1 x.2
    have hx₀0 : A (p x₀) + b = 0 := by rw [← hAb (p x₀)]; exact hvan x₀ hx₀
    rw [← hx, map_sub]
    calc A (p x.1) - A (p x₀) = (A (p x.1) + b) - (A (p x₀) + b) := by abel
      _ = 0 - 0 := by rw [hx0, hx₀0]
      _ = 0 := sub_zero 0
  have hA0 : A = 0 := skewSymmetric_eq_zero_of_vanish_on_codim_le_one hA hdim hA_van
  have hb0 : b = 0 := by
    have h0 := hAb (p x₀)
    rw [hvan x₀ hx₀, hA0, LinearMap.zero_apply, zero_add] at h0
    exact h0.symm
  ext y
  rw [hAb y, hA0, hb0, LinearMap.zero_apply, zero_add, Pi.zero_apply]

private lemma ker_induce_of_ker_sup_left {V : Type*} {d : ℕ} {G₁ G₂ : SimpleGraph V}
    {S₁ : Set V} {p : V → EuclideanSpace ℝ (Fin d)} {q : V → EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ LinearMap.ker (asimowRothRigidityMap (G₁ ⊔ G₂) p)) :
    (q ∘ Subtype.val) ∈ LinearMap.ker (asimowRothRigidityMap (G₁.induce S₁) (p ∘ Subtype.val)) := by
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hq ⊢
  intro a b hab
  exact hq a.1 b.1 (Or.inl hab)

private lemma ker_induce_of_ker_sup_right {V : Type*} {d : ℕ} {G₁ G₂ : SimpleGraph V}
    {S₂ : Set V} {p : V → EuclideanSpace ℝ (Fin d)} {q : V → EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ LinearMap.ker (asimowRothRigidityMap (G₁ ⊔ G₂) p)) :
    (q ∘ Subtype.val) ∈ LinearMap.ker (asimowRothRigidityMap (G₂.induce S₂) (p ∘ Subtype.val)) := by
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hq ⊢
  intro a b hab
  exact hq a.1 b.1 (Or.inr hab)

/-- **Infinitesimal Rigidity Gluing Theorem**: if `G₁` and `G₂` are supported on `S₁` and `S₂`
with `S₁ ∪ S₂ = Set.univ`, both induced frameworks `(Gᵢ[Sᵢ], p|_{Sᵢ})` are infinitesimally rigid
in `ℝ^d` (`1 ≤ d`) with affine span dimension at least `d - 1`, then `(G₁ ⊔ G₂, p)` is
infinitesimally rigid if and only if `S₁ ∩ S₂` is nonempty and `p(S₁ ∩ S₂)` has affine span
dimension at least `d - 1`. -/
theorem isInfinitesimallyRigid_sup_iff {V : Type*} {d : ℕ} (hd : 1 ≤ d) {S₁ S₂ : Set V}
    (hunion : S₁ ∪ S₂ = Set.univ) {G₁ G₂ : SimpleGraph V}
    (hsupp₁ : ∀ u v, G₁.Adj u v → u ∈ S₁ ∧ v ∈ S₁)
    (hsupp₂ : ∀ u v, G₂.Adj u v → u ∈ S₂ ∧ v ∈ S₂)
    (p : V → EuclideanSpace ℝ (Fin d))
    (hrig₁ : IsInfinitesimallyRigid (G₁.induce S₁) (p ∘ Subtype.val))
    (hrig₂ : IsInfinitesimallyRigid (G₂.induce S₂) (p ∘ Subtype.val))
    (hdim₁ : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (p '' S₁)).direction)
    (hdim₂ : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (p '' S₂)).direction)
    (hne₁ : S₁.Nonempty) (hne₂ : S₂.Nonempty) :
    IsInfinitesimallyRigid (G₁ ⊔ G₂) p ↔
      (S₁ ∩ S₂).Nonempty ∧ d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (p '' (S₁ ∩ S₂))).direction := by
  classical
  constructor
  · intro hrig
    by_cases hinter : (S₁ ∩ S₂).Nonempty
    · refine ⟨hinter, ?_⟩
      by_contra hlt
      have hdim_lt : Module.finrank ℝ (affineSpan ℝ (p '' (S₁ ∩ S₂))).direction + 2 ≤ d := by
        omega
      let U := (affineSpan ℝ (p '' (S₁ ∩ S₂))).direction
      have hU_dim : Module.finrank ℝ U =
          Module.finrank ℝ (affineSpan ℝ (p '' (S₁ ∩ S₂))).direction := rfl
      have horth := U.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at horth
      have horth_ge : 2 ≤ Module.finrank ℝ Uᗮ := by omega
      let b := stdOrthonormalBasis ℝ Uᗮ
      let e0 : Fin (Module.finrank ℝ Uᗮ) := ⟨0, by omega⟩
      let e1 : Fin (Module.finrank ℝ Uᗮ) := ⟨1, by omega⟩
      have he01 : e0 ≠ e1 := by simp [e0, e1, Fin.ext_iff]
      let u : EuclideanSpace ℝ (Fin d) := (b e0).1
      let w : EuclideanSpace ℝ (Fin d) := (b e1).1
      have hu_mem : u ∈ Uᗮ := (b e0).2
      have hw_mem : w ∈ Uᗮ := (b e1).2
      have hu_norm : ⟪u, u⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq]
        dsimp only [u]
        rw [Submodule.norm_coe, b.orthonormal.1 e0, one_pow]
      have hw_norm : ⟪w, w⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq]
        dsimp only [w]
        rw [Submodule.norm_coe, b.orthonormal.1 e1, one_pow]
      have huw_orth : ⟪u, w⟫_ℝ = 0 := by simpa [u, w] using b.orthonormal.inner_eq_zero he01
      have hwu_orth : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huw_orth
      let B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
        { toFun := fun x ↦ ⟪u, x⟫_ℝ • w - ⟪w, x⟫_ℝ • u
          map_add' := fun x y ↦ by
            simp only [inner_add_right, add_smul]; abel
          map_smul' := fun r x ↦ by
            simp only [real_inner_smul_right, RingHom.id_apply]
            rw [smul_sub, smul_smul, smul_smul] }
      have hB_skew : IsSkewSymmetricLinearMap B := fun x y ↦ by
        simp only [B, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_comm x w, real_inner_comm x u, real_inner_comm y u, real_inner_comm y w]
        ring
      obtain ⟨x₀, hx₀⟩ := hinter
      let v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ B x + (-B (p x₀))
      have hv₀_irm : IsInfinitesimalRigidMotion v₀ :=
        isInfinitesimalRigidMotion_of_skewSymmetric_add_const hB_skew _
      have hv₀_inter : ∀ x ∈ S₁ ∩ S₂, v₀ (p x) = 0 := fun x hx ↦ by
        have hpx : p x - p x₀ ∈ U := by
          have hrange : Set.range (fun y : ↑(S₁ ∩ S₂) ↦ p y.1) = p '' (S₁ ∩ S₂) := by ext; simp
          have hU_eq : U = Submodule.span ℝ (Set.range fun y : ↑(S₁ ∩ S₂) ↦ p y.1 - p x₀) := by
            dsimp only [U]; rw [← hrange]
            exact direction_affineSpan_range_eq_span_sub (fun y : ↑(S₁ ∩ S₂) ↦ p y.1) ⟨x₀, hx₀⟩
          rw [hU_eq]
          exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
        have hu0 : ⟪u, p x - p x₀⟫_ℝ = 0 := (Submodule.mem_orthogonal' U _).mp hu_mem _ hpx
        have hw0 : ⟪w, p x - p x₀⟫_ℝ = 0 := (Submodule.mem_orthogonal' U _).mp hw_mem _ hpx
        change B (p x) + (-B (p x₀)) = 0
        rw [← sub_eq_add_neg, ← map_sub]
        simp [B, hu0, hw0]
      let q : V → EuclideanSpace ℝ (Fin d) := fun x ↦ if x ∈ S₁ then 0 else v₀ (p x)
      have hq_ker : q ∈ LinearMap.ker (asimowRothRigidityMap (G₁ ⊔ G₂) p) := by
        rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
        rintro a b (hab₁ | hab₂)
        · obtain ⟨ha, hb⟩ := hsupp₁ a b hab₁
          simp [q, ha, hb]
        · obtain ⟨ha, hb⟩ := hsupp₂ a b hab₂
          have hqa : q a = v₀ (p a) := by
            by_cases ha1 : a ∈ S₁
            · simp [q, ha1, hv₀_inter a ⟨ha1, ha⟩]
            · simp [q, ha1]
          have hqb : q b = v₀ (p b) := by
            by_cases hb1 : b ∈ S₁
            · simp [q, hb1, hv₀_inter b ⟨hb1, hb⟩]
            · simp [q, hb1]
          rw [hqa, hqb, real_inner_comm]
          exact hv₀_irm (p a) (p b)
      have hq_triv : q ∈ trivialFlexSubmodule p := by
        rwa [← isInfinitesimallyRigid_iff.mp hrig]
      obtain ⟨v₁, hv₁_irm, hv₁_eq⟩ := mem_trivialFlexSubmodule_iff.mp hq_triv
      have hv₁_zero : v₁ = 0 := rigidMotion_eq_zero_of_vanish_on_set hv₁_irm hne₁ hdim₁
        fun x hx ↦ by
          have := congr_fun hv₁_eq x
          simp only [q, hx, ↓reduceIte] at this
          exact this
      have hv₀_S₂ : ∀ x ∈ S₂, v₀ (p x) = 0 := fun x hx ↦ by
        by_cases hx1 : x ∈ S₁
        · exact hv₀_inter x ⟨hx1, hx⟩
        · have := congr_fun hv₁_eq x
          simp only [hv₁_zero, q, hx1, ↓reduceIte] at this
          exact this.symm
      obtain ⟨y₀, hy₀⟩ := hne₂
      have hdir_le_ker : (affineSpan ℝ (p '' S₂)).direction ≤ LinearMap.ker B := by
        have hrange : Set.range (fun y : S₂ ↦ p y.1) = p '' S₂ := by ext; simp
        have hdir_eq : (affineSpan ℝ (p '' S₂)).direction =
            Submodule.span ℝ (Set.range fun y : S₂ ↦ p y.1 - p y₀) := by
          rw [← hrange]
          exact direction_affineSpan_range_eq_span_sub (fun y : S₂ ↦ p y.1) ⟨y₀, hy₀⟩
        rw [hdir_eq, Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        change B (p y.1 - p y₀) = 0
        rw [map_sub]
        have hy := hv₀_S₂ y.1 y.2
        have hy₀' := hv₀_S₂ y₀ hy₀
        have hBx₀ : B (p y.1) = B (p x₀) := by
          change B (p y.1) + (-B (p x₀)) = 0 at hy
          exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hy)
        have hBy₀ : B (p y₀) = B (p x₀) := by
          change B (p y₀) + (-B (p x₀)) = 0 at hy₀'
          exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hy₀')
        rw [hBx₀, hBy₀, sub_self]
      have hker_le_orth : LinearMap.ker B ≤ (Submodule.span ℝ ({u, w} : Set _))ᗮ := by
        intro z hz
        rw [LinearMap.mem_ker] at hz
        have hzu : ⟪u, z⟫_ℝ = 0 := by
          have := congrArg (⟪w, ·⟫_ℝ) hz
          simp only [B, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
            hw_norm, mul_one, hwu_orth, mul_zero, sub_zero, inner_zero_right] at this
          exact this
        have hzw : ⟪w, z⟫_ℝ = 0 := by
          have := congrArg (⟪u, ·⟫_ℝ) hz
          simp only [B, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
            huw_orth, mul_zero, hu_norm, mul_one, zero_sub, neg_eq_zero,
            inner_zero_right] at this
          exact this
        rw [Submodule.mem_orthogonal']
        intro s hs
        refine Submodule.span_induction (fun t ht ↦ ?_) (inner_zero_right _)
          (fun t₁ t₂ _ _ ih₁ ih₂ ↦ by rw [inner_add_right, ih₁, ih₂, add_zero])
          (fun r t _ ih ↦ by rw [real_inner_smul_right, ih, mul_zero]) hs
        rcases ht with rfl | rfl
        · rw [real_inner_comm]; exact hzu
        · rw [real_inner_comm]; exact hzw
      have hli_uw : LinearIndependent ℝ ![u, w] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        have ha : a = 0 := by
          have := congrArg (⟪u, ·⟫_ℝ) hab
          simp only [inner_add_right, real_inner_smul_right, hu_norm, huw_orth, mul_one,
            mul_zero, add_zero, inner_zero_right] at this
          exact this
        have hb : b = 0 := by
          have := congrArg (⟪w, ·⟫_ℝ) hab
          simp only [inner_add_right, real_inner_smul_right, hwu_orth, hw_norm, mul_zero,
            mul_one, zero_add, inner_zero_right] at this
          exact this
        exact ⟨ha, hb⟩
      have hspan_uw_dim : Module.finrank ℝ (Submodule.span ℝ ({u, w} : Set _)) = 2 := by
        have hrange : Set.range ![u, w] = ({u, w} : Set _) := by
          ext x; simp; tauto
        rw [← hrange, finrank_span_eq_card hli_uw, Fintype.card_fin]
      have hUW_orth := (Submodule.span ℝ ({u, w} : Set _)).finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin, hspan_uw_dim] at hUW_orth
      have hdim_ker : Module.finrank ℝ (LinearMap.ker B) ≤ d - 2 := by
        exact (Submodule.finrank_mono hker_le_orth).trans_eq (by omega)
      have hdim₂_le := (Submodule.finrank_mono hdir_le_ker).trans hdim_ker
      omega
    · exfalso
      have hemp : S₁ ∩ S₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hinter
      obtain ⟨e₀, he₀⟩ : ∃ e₀ : EuclideanSpace ℝ (Fin d), e₀ ≠ 0 := by
        refine ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun h ↦ ?_⟩
        have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
        simp [EuclideanSpace.single] at this
      let q : V → EuclideanSpace ℝ (Fin d) := fun x ↦ if x ∈ S₁ then 0 else e₀
      have hq_ker : q ∈ LinearMap.ker (asimowRothRigidityMap (G₁ ⊔ G₂) p) := by
        rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
        rintro a b (hab₁ | hab₂)
        · obtain ⟨ha, hb⟩ := hsupp₁ a b hab₁
          simp [q, ha, hb]
        · obtain ⟨ha, hb⟩ := hsupp₂ a b hab₂
          have ha1 : a ∉ S₁ := fun ha1 ↦ by
            have : a ∈ (∅ : Set V) := hemp ▸ ⟨ha1, ha⟩; exact this
          have hb1 : b ∉ S₁ := fun hb1 ↦ by
            have : b ∈ (∅ : Set V) := hemp ▸ ⟨hb1, hb⟩; exact this
          simp [q, ha1, hb1]
      have hq_triv : q ∈ trivialFlexSubmodule p := by
        rwa [← isInfinitesimallyRigid_iff.mp hrig]
      obtain ⟨v₁, hv₁_irm, hv₁_eq⟩ := mem_trivialFlexSubmodule_iff.mp hq_triv
      have hv₁_zero : v₁ = 0 := rigidMotion_eq_zero_of_vanish_on_set hv₁_irm hne₁ hdim₁
        fun x hx ↦ by
          have := congr_fun hv₁_eq x
          simp only [q, hx, ↓reduceIte] at this
          exact this
      obtain ⟨x₂, hx₂⟩ := hne₂
      have hx₂1 : x₂ ∉ S₁ := fun hx₂1 ↦ by
        have : x₂ ∈ (∅ : Set V) := hemp ▸ ⟨hx₂1, hx₂⟩; exact this
      have := congr_fun hv₁_eq x₂
      simp only [hv₁_zero, q, hx₂1, ↓reduceIte] at this
      exact he₀ this.symm
  · rintro ⟨hinter, hdim_inter⟩
    rw [isInfinitesimallyRigid_iff]
    refine le_antisymm ?_ (trivialFlexSubmodule_le_ker_asimowRothRigidityMap (G₁ ⊔ G₂) p)
    intro q hq
    have hq₁ : (q ∘ Subtype.val) ∈ trivialFlexSubmodule (p ∘ Subtype.val : S₁ → _) := by
      rw [← isInfinitesimallyRigid_iff.mp hrig₁]
      exact ker_induce_of_ker_sup_left hq
    have hq₂ : (q ∘ Subtype.val) ∈ trivialFlexSubmodule (p ∘ Subtype.val : S₂ → _) := by
      rw [← isInfinitesimallyRigid_iff.mp hrig₂]
      exact ker_induce_of_ker_sup_right hq
    obtain ⟨v₁, hv₁_irm, hv₁_eq⟩ := mem_trivialFlexSubmodule_iff.mp hq₁
    obtain ⟨v₂, hv₂_irm, hv₂_eq⟩ := mem_trivialFlexSubmodule_iff.mp hq₂
    have hv_irm : IsInfinitesimalRigidMotion (v₁ - v₂) :=
      (infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d))).sub_mem hv₁_irm hv₂_irm
    have hv_zero : v₁ - v₂ = 0 := rigidMotion_eq_zero_of_vanish_on_set hv_irm hinter hdim_inter
      fun x hx ↦ by
        have h1 := congr_fun hv₁_eq ⟨x, hx.1⟩
        have h2 := congr_fun hv₂_eq ⟨x, hx.2⟩
        change v₁ (p x) = q x at h1
        change v₂ (p x) = q x at h2
        change v₁ (p x) - v₂ (p x) = 0
        rw [h1, h2, sub_self]
    have hv_eq : v₁ = v₂ := sub_eq_zero.mp hv_zero
    refine mem_trivialFlexSubmodule_iff.mpr ⟨v₁, hv₁_irm, funext fun x ↦ ?_⟩
    have hx : x ∈ S₁ ∪ S₂ := hunion ▸ Set.mem_univ x
    rcases hx with hx1 | hx2
    · exact congr_fun hv₁_eq ⟨x, hx1⟩
    · rw [hv_eq]
      exact congr_fun hv₂_eq ⟨x, hx2⟩

end RigidityGluing

end EuclideanGeometry

namespace SimpleGraph

section GenericRigidityGluing

private lemma le_finrank_direction_affineSpan_of_generic {V : Type*} [Finite V] {d : ℕ}
    (hd : 1 ≤ d) {p : V → EuclideanSpace ℝ (Fin d)} (hp : EuclideanGeometry.IsGenericConfig p)
    {S : Set V} (hcard : d ≤ S.ncard) :
    d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (p '' S)).direction := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  have hfin : d ≤ S.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hfin
  have haff : AffineIndependent ℝ (fun t : T ↦ p t.1) :=
    hp.inGeneralPosition T (by omega)
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hli : LinearIndependent ℝ (fun t : {x : T // x ≠ ⟨t₀, ht₀⟩} ↦ p t.1.1 - p t₀) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (fun t : T ↦ p t.1) ⟨t₀, ht₀⟩).mp haff
  have ht₀S : t₀ ∈ S := (Set.mem_toFinset).mp (hTsub ht₀)
  have hrange : Set.range (fun x : S ↦ p x.1) = p '' S := by ext; simp
  have hdir_eq : (affineSpan ℝ (p '' S)).direction =
      Submodule.span ℝ (Set.range fun x : S ↦ p x.1 - p t₀) := by
    rw [← hrange]
    exact EuclideanGeometry.direction_affineSpan_range_eq_span_sub (fun x : S ↦ p x.1) ⟨t₀, ht₀S⟩
  have hle : Submodule.span ℝ (Set.range fun t : {x : T // x ≠ ⟨t₀, ht₀⟩} ↦ p t.1.1 - p t₀) ≤
      (affineSpan ℝ (p '' S)).direction := by
    rw [hdir_eq]
    exact Submodule.span_mono fun _ ⟨t, ht⟩ ↦
      ⟨⟨t.1.1, (Set.mem_toFinset).mp (hTsub t.1.2)⟩, ht⟩
  have hcard1 : Fintype.card {x : T // x = ⟨t₀, ht₀⟩} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨⟨t₀, ht₀⟩, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  have hcard_sub : Fintype.card {x : T // x ≠ ⟨t₀, ht₀⟩} = d - 1 := by
    have h2 := Fintype.card_subtype_compl (fun x : T ↦ x = ⟨t₀, ht₀⟩)
    rwa [hcard1, Fintype.card_coe, hTcard] at h2
  exact hcard_sub ▸ (finrank_span_eq_card hli).symm ▸ Submodule.finrank_mono hle

private lemma le_ncard_of_le_finrank_direction_affineSpan {V : Type*} [Finite V] {d : ℕ}
    (hd : 1 ≤ d) {p : V → EuclideanSpace ℝ (Fin d)} {A : Set V} (hne : A.Nonempty)
    (hdim : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (p '' A)).direction) : d ≤ A.ncard := by
  classical
  have _ : Fintype A := Fintype.ofFinite A
  rcases hne with ⟨x₀, hx₀⟩
  have hrange : Set.range (fun x : A ↦ p x.1) = p '' A := by ext; simp
  have hdir_eq : (affineSpan ℝ (p '' A)).direction =
      Submodule.span ℝ (Set.range fun x : {y : A // y.1 ≠ x₀} ↦ p x.1.1 - p x₀) := by
    rw [← hrange, EuclideanGeometry.direction_affineSpan_range_eq_span_sub (fun x : A ↦ p x.1)
      ⟨x₀, hx₀⟩]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨x, rfl⟩
      by_cases hx : x.1 = x₀
      · dsimp only
        rw [hx, sub_self]
        exact SetLike.mem_coe.mpr (Submodule.zero_mem _)
      · exact SetLike.mem_coe.mpr (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    · rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
  have hle_card : Module.finrank ℝ (affineSpan ℝ (p '' A)).direction ≤
      Fintype.card {y : A // y.1 ≠ x₀} := by
    rw [hdir_eq]
    exact finrank_range_le_card _
  have hcard1 : Fintype.card {y : A // y.1 = x₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨⟨x₀, hx₀⟩, rfl⟩, fun y ↦ Subtype.ext (Subtype.ext y.property)⟩
  have hcard_sub : Fintype.card {y : A // y.1 ≠ x₀} = A.ncard - 1 := by
    have h2 := Fintype.card_subtype_compl (fun y : A ↦ y.1 = x₀)
    simp only [ne_eq] at h2 ⊢
    rw [hcard1, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'] at h2
    exact h2
  have hpos : 1 ≤ A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr ⟨x₀, hx₀⟩
  omega

/-- **Generic Rigidity Gluing Theorem**: if `G₁` and `G₂` are supported on `S₁` and `S₂` with
`S₁ ∪ S₂ = Set.univ`, both induced graphs `G₁.induce S₁` and `G₂.induce S₂` are generically
`d`-rigid (`1 ≤ d`) with `d ≤ |S₁|` and `d ≤ |S₂|`, then `G₁ ⊔ G₂` is generically `d`-rigid if
and only if `d ≤ |S₁ ∩ S₂|`. -/
theorem isRigidGraph_sup_iff {V : Type*} [Finite V] {d : ℕ} (hd : 1 ≤ d) {S₁ S₂ : Set V}
    (hunion : S₁ ∪ S₂ = Set.univ) {G₁ G₂ : SimpleGraph V}
    (hsupp₁ : ∀ u v, G₁.Adj u v → u ∈ S₁ ∧ v ∈ S₁)
    (hsupp₂ : ∀ u v, G₂.Adj u v → u ∈ S₂ ∧ v ∈ S₂)
    (hrig₁ : (G₁.induce S₁).IsRigidGraph d) (hrig₂ : (G₂.induce S₂).IsRigidGraph d)
    (hcard₁ : d ≤ S₁.ncard) (hcard₂ : d ≤ S₂.ncard) :
    (G₁ ⊔ G₂).IsRigidGraph d ↔ d ≤ (S₁ ∩ S₂).ncard := by
  obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig V Finite.to_countable d
  have hp₁ : EuclideanGeometry.IsGenericConfig (p ∘ Subtype.val : S₁ → _) :=
    hp.comp_injective Subtype.val_injective
  have hp₂ : EuclideanGeometry.IsGenericConfig (p ∘ Subtype.val : S₂ → _) :=
    hp.comp_injective Subtype.val_injective
  have hinf₁ := isRigidGraph_iff_forall_isGenericConfig.mp hrig₁ (p ∘ Subtype.val) hp₁
  have hinf₂ := isRigidGraph_iff_forall_isGenericConfig.mp hrig₂ (p ∘ Subtype.val) hp₂
  have hne₁ : S₁.Nonempty := (Set.ncard_pos (Set.toFinite S₁)).mp (by omega)
  have hne₂ : S₂.Nonempty := (Set.ncard_pos (Set.toFinite S₂)).mp (by omega)
  have hdim₁ := le_finrank_direction_affineSpan_of_generic hd hp hcard₁
  have hdim₂ := le_finrank_direction_affineSpan_of_generic hd hp hcard₂
  have hglue := EuclideanGeometry.isInfinitesimallyRigid_sup_iff hd hunion hsupp₁ hsupp₂ p
    hinf₁ hinf₂ hdim₁ hdim₂ hne₁ hne₂
  constructor
  · intro hsup
    have hinf_sup := isRigidGraph_iff_forall_isGenericConfig.mp hsup p hp
    obtain ⟨hne_inter, hdim_inter⟩ := hglue.mp hinf_sup
    exact le_ncard_of_le_finrank_direction_affineSpan hd hne_inter hdim_inter
  · intro hcard_inter
    have hne_inter : (S₁ ∩ S₂).Nonempty :=
      (Set.ncard_pos (Set.toFinite (S₁ ∩ S₂))).mp (by omega)
    have hdim_inter := le_finrank_direction_affineSpan_of_generic hd hp hcard_inter
    exact ⟨p, hglue.mpr ⟨hne_inter, hdim_inter⟩⟩

end GenericRigidityGluing

end SimpleGraph

/-! ### Nontrivial non-vacuity witnesses -/

namespace SimpleGraph

section Witnesses

/-- Splitting vertex `0` of `K_3` along `{1}` and `{1, 2}` is a valid `2`-dimensional
vertex-splitting partition yielding a `2`-rigid graph on `Option (Fin 3)` (isomorphic to the
planar diamond `K_4 - e`), whereas `{1}` and `{2}` do not form a valid `2`-dimensional
vertex-splitting partition. -/
theorem exists_isDimVertexSplitAt_and_not_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).IsDimVertexSplitAt 2 0 {1} {1, 2} ∧
      ((⊤ : SimpleGraph (Fin 3)).vertexSplitGraph 0 {1} {1, 2}).IsRigidGraph 2) ∧
    (¬ (⊤ : SimpleGraph (Fin 3)).IsDimVertexSplitAt 2 0 {1} {2} ∧
      ¬ ((⊤ : SimpleGraph (Fin 3)).vertexSplitGraph 0 {1} {2}).IsRigidGraph 2) := by
  have hsplit_pos : (⊤ : SimpleGraph (Fin 3)).IsDimVertexSplitAt 2 0 {1} {1, 2} := by
    rw [isDimVertexSplitAt_iff_ncard]
    refine ⟨by decide, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
    · simp only [Set.mem_singleton_iff] at hx; subst hx; decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> decide
    · ext x; fin_cases x <;> simp
    · have : ({1} ∩ {1, 2} : Set (Fin 3)) = {1} := by ext x; simp
      rw [this, Set.ncard_singleton]
  have hrig_pos :
      ((⊤ : SimpleGraph (Fin 3)).vertexSplitGraph 0 {1} {1, 2}).IsRigidGraph 2 :=
    (isRigidGraph_top (V := Fin 3) 2).of_isDimVertexSplit
      hsplit_pos.isDimVertexSplit_vertexSplitGraph
  have hsplit_neg : ¬ (⊤ : SimpleGraph (Fin 3)).IsDimVertexSplitAt 2 0 {1} {2} := by
    rw [isDimVertexSplitAt_iff_ncard]
    rintro ⟨_, _, _, _, hcard⟩
    have : ({1} ∩ {2} : Set (Fin 3)) = ∅ := by ext x; simp
    rw [this, Set.ncard_empty] at hcard
    omega
  have hrig_neg :
      ¬ ((⊤ : SimpleGraph (Fin 3)).vertexSplitGraph 0 {1} {2}).IsRigidGraph 2 := by
    intro hrig
    rw [isRigidGraph_iff_rigidityRank (by decide)] at hrig
    have hle :=
      ((⊤ : SimpleGraph (Fin 3)).vertexSplitGraph 0 {1} {2}).rigidityRank_le_card_edgeSet 2
    have hedge : Nat.card ((⊤ : SimpleGraph (Fin 3)).vertexSplitGraph 0 {1} {2}).edgeSet = 4 := by
      rw [Nat.card_eq_fintype_card, card_edgeSet]; decide
    have hch : (2 + 1).choose 2 = 3 := by decide
    have hopt : Fintype.card (Option (Fin 3)) = 4 := by decide
    rw [hopt, hch] at hrig
    omega
  exact ⟨⟨hsplit_pos, hrig_pos⟩, ⟨hsplit_neg, hrig_neg⟩⟩

/-- Gluing two triangles along a shared edge on `Fin 4` yields a `2`-rigid graph (the planar
diamond), whereas gluing two triangles along a single shared vertex on `Fin 5` fails `2`-rigidity.
-/
theorem exists_isRigidGraph_sup_and_not :
    (∃ (G₁ G₂ : SimpleGraph (Fin 4)), (G₁ ⊔ G₂).IsRigidGraph 2) ∧
    (∃ (H₁ H₂ : SimpleGraph (Fin 5)), ¬ (H₁ ⊔ H₂).IsRigidGraph 2) := by
  let S₁ : Set (Fin 4) := {0, 1, 2}
  let S₂ : Set (Fin 4) := {1, 2, 3}
  let G₁ : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2)}
  let G₂ : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(1, 2), s(2, 3), s(1, 3)}
  have hunion4 : S₁ ∪ S₂ = Set.univ := by ext x; fin_cases x <;> simp [S₁, S₂]
  have hsupp₁ : ∀ u v, G₁.Adj u v → u ∈ S₁ ∧ v ∈ S₁ := fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [G₁, S₁]
  have hsupp₂ : ∀ u v, G₂.Adj u v → u ∈ S₂ ∧ v ∈ S₂ := fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [G₂, S₂]
  have htop₁ : G₁.induce S₁ = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [G₁]
  have htop₂ : G₂.induce S₂ = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [G₂]
  have hc₁ : 2 ≤ S₁.ncard := by
    have : S₁.ncard = 3 := by
      rw [Set.ncard_eq_toFinset_card']; decide
    omega
  have hc₂ : 2 ≤ S₂.ncard := by
    have : S₂.ncard = 3 := by
      rw [Set.ncard_eq_toFinset_card']; decide
    omega
  have hinter4 : 2 ≤ (S₁ ∩ S₂).ncard := by
    have : (S₁ ∩ S₂).ncard = 2 := by
      rw [Set.ncard_eq_toFinset_card']; decide
    omega
  have hpos : (G₁ ⊔ G₂).IsRigidGraph 2 :=
    (isRigidGraph_sup_iff (by decide) hunion4 hsupp₁ hsupp₂
      (htop₁ ▸ isRigidGraph_top 2) (htop₂ ▸ isRigidGraph_top 2) hc₁ hc₂).mpr hinter4
  let T₁ : Set (Fin 5) := {0, 1, 2}
  let T₂ : Set (Fin 5) := {2, 3, 4}
  let H₁ : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2)}
  let H₂ : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet {s(2, 3), s(3, 4), s(2, 4)}
  have hunion5 : T₁ ∪ T₂ = Set.univ := by ext x; fin_cases x <;> simp [T₁, T₂]
  have hsupp₁' : ∀ u v, H₁.Adj u v → u ∈ T₁ ∧ v ∈ T₁ := fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [H₁, T₁]
  have hsupp₂' : ∀ u v, H₂.Adj u v → u ∈ T₂ ∧ v ∈ T₂ := fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [H₂, T₂]
  have htop₁' : H₁.induce T₁ = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [T₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [H₁]
  have htop₂' : H₂.induce T₂ = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [T₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [H₂]
  have hc₁' : 2 ≤ T₁.ncard := by
    have : T₁.ncard = 3 := by rw [Set.ncard_eq_toFinset_card']; decide
    omega
  have hc₂' : 2 ≤ T₂.ncard := by
    have : T₂.ncard = 3 := by rw [Set.ncard_eq_toFinset_card']; decide
    omega
  have hinter5 : ¬ 2 ≤ (T₁ ∩ T₂).ncard := by
    have : (T₁ ∩ T₂).ncard = 1 := by rw [Set.ncard_eq_toFinset_card']; decide
    omega
  have hneg : ¬ (H₁ ⊔ H₂).IsRigidGraph 2 := by
    rw [isRigidGraph_sup_iff (by decide) hunion5 hsupp₁' hsupp₂'
      (htop₁' ▸ isRigidGraph_top 2) (htop₂' ▸ isRigidGraph_top 2) hc₁' hc₂']
    exact hinter5
  exact ⟨⟨G₁, G₂, hpos⟩, ⟨H₁, H₂, hneg⟩⟩

end Witnesses

end SimpleGraph
