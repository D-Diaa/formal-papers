/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.PositiveGrassmannian
public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelComplexStructures

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Topology and Cartan Type IV Realization of Signature-`(p, q)` Positive Grassmannians

For the canonical real space $\mathbb{R}^{q, p} = (\mathrm{Fin}\ q \to \mathbb{R}) \times
(\mathrm{Fin}\ p \to \mathbb{R})$ equipped with the signature-$(p, q)$ bilinear form
`PseudoEuclidean.indefiniteForm p q` (`p` positive coordinates and `q` negative coordinates), this
module establishes:

1. **Graph representation**: every positive two-plane $W \le \mathbb{R}^{q, p}$ projects
   injectively onto the positive summand $\mathbb{R}^p$ and is the graph $\{(A x, x) : x \in W_+\}$
   of a unique linear operator $A \colon W_+ \to_{\mathbb{R}} \mathbb{R}^q$ strictly contracting
   Euclidean norms ($\sum_i (A x)_i^2 < \sum_j x_j^2$ for $x \neq 0$).
2. **Signature-$(2, 1)$ disc model**: `PseudoEuclidean.signatureTwoOneEquivDisc` identifies
   $\mathrm{Gr}_{++}(\mathbb{R}^{1, 2})$ bijectively with $\{\mathrm{true}, \mathrm{false}\} \times
   \{(a, b) \in \mathbb{R}^2 \mid a^2 + b^2 < 1\}$.
3. **Linear deformation retraction onto $\mathrm{Gr}_{++}(\mathbb{R}^{0, p})$**: scaling the graph
   slope by $1 - t$ for $t \in [0, 1]$ defines a homotopy
   `PseudoEuclidean.signatureGrassmannianRetractHomotopy` retracting
   $\mathrm{Gr}_{++}(\mathbb{R}^{q, p})$ onto the zero-slope slice
   $\mathrm{Gr}_{++}(\mathbb{R}^{0, p})$, and in signature $(2, 0)$ we obtain
   `PseudoEuclidean.signatureTwoZeroEquivBool`
   identifying $\mathrm{Gr}_{++}(\mathbb{R}^{0, 2}) \simeq \mathrm{Bool}$.
4. **Cartan Type IV Lie ball and LeBrun inhomogeneous chart in signature $(2, n)$**:
   `PseudoEuclidean.lebrunCartanEquiv` identifies the positive null-line space
   $\mathcal{Q}_{++}(\mathbb{R}^{n, 2})$ bijectively with two copies
   $\{\mathrm{true}, \mathrm{false}\} \times \mathcal{D}_n$ of the bounded Cartan Type~IV Lie ball
   $\mathcal{D}_n \subset B_{\mathbb{C}^n}(0, 1)$, and
   `PseudoEuclidean.subsingleton_of_compact_holomorphic_immersion_into_cartanBall` proves that
   every nonempty compact complex manifold immersing holomorphically into $\mathbb{C}^n$ has
   zero complex dimension.

## Main declarations

- `PseudoEuclidean.indefiniteForm`, `PseudoEuclidean.indefiniteForm_apply`,
  `PseudoEuclidean.isSymm_indefiniteForm`, `PseudoEuclidean.nondegenerate_indefiniteForm`:
  the signature-$(p, q)$ bilinear form with `p` positive and `q` negative directions.
- `PseudoEuclidean.positiveTwoPlaneOfGraph`,
  `PseudoEuclidean.isPositiveTwoPlane_positiveTwoPlaneOfGraph`,
  `PseudoEuclidean.IsPositiveTwoPlane.injective_snd`,
  `PseudoEuclidean.IsPositiveTwoPlane.existsUnique_graphSlope`:
  characterization of positive two-planes in signature $(p, q)$ as graphs of strict Euclidean
  contractions $A \colon W_+ \to_{\mathbb{R}} \mathbb{R}^q$.
- `PseudoEuclidean.signatureTwoOneEquivDisc`, `PseudoEuclidean.signatureTwoZeroEquivBool`,
  `PseudoEuclidean.zeroSlopeSlice`, `PseudoEuclidean.signatureGrassmannianRetractHomotopy`,
  `PseudoEuclidean.signatureGrassmannianRetractHomotopy_zero`,
  `PseudoEuclidean.signatureGrassmannianRetractHomotopy_one_mem_range`:
  disc model in signature $(2, 1)$, two-point model in signature $(2, 0)$, and linear homotopy
  retraction onto signature $(p, 0)$.
- `PseudoEuclidean.cartanTypeIVBall`, `PseudoEuclidean.cartanTypeIVBall_subset_ball`,
  `PseudoEuclidean.lebrunCartanEquiv`,
  `PseudoEuclidean.subsingleton_of_compact_holomorphic_immersion_into_cartanBall`:
  bounded Cartan Type~IV Lie ball $\mathcal{D}_n \subset B_{\mathbb{C}^n}(0, 1)$, LeBrun's
  inhomogeneous chart bijection $\mathrm{Bool} \times \mathcal{D}_n \simeq
  \mathcal{Q}_{++}(\mathbb{R}^{n, 2})$, and the Stein / bounded-domain compact submanifold
  obstruction.
-/

@[expose] public section

noncomputable section

open Filter Module Set Topology
open scoped ContDiff Manifold

namespace PseudoEuclidean

section IndefiniteForm

/-- Canonical bilinear form of signature `(p, q)` (`p` positive directions in the second factor and
`q` negative directions in the first factor) on `(Fin q → ℝ) × (Fin p → ℝ)`. -/
def indefiniteForm (p q : ℕ) : LinearMap.BilinForm ℝ ((Fin q → ℝ) × (Fin p → ℝ)) :=
  signatureBilin q p ℝ

@[simp, grind =]
theorem indefiniteForm_apply (p q : ℕ) (u v : (Fin q → ℝ) × (Fin p → ℝ)) :
    indefiniteForm p q u v = -(∑ i : Fin q, u.1 i * v.1 i) + ∑ j : Fin p, u.2 j * v.2 j :=
  rfl

theorem isSymm_indefiniteForm (p q : ℕ) : (indefiniteForm p q).IsSymm :=
  isSymm_signatureBilin q p ℝ

theorem nondegenerate_indefiniteForm (p q : ℕ) : (indefiniteForm p q).Nondegenerate :=
  nondegenerate_signatureBilin q p ℝ

end IndefiniteForm

section GraphRepresentation

/-- The graph embedding `x ↦ (A x, x)` of a linear map `A : Wpos →ₗ[ℝ] (Fin q → ℝ)`. -/
def graphEmbedding {p q : ℕ} {Wpos : Submodule ℝ (Fin p → ℝ)}
    (A : Wpos →ₗ[ℝ] (Fin q → ℝ)) : Wpos →ₗ[ℝ] ((Fin q → ℝ) × (Fin p → ℝ)) where
  toFun x := (A x, (x : Fin p → ℝ))
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The graph subspace `{(A x, x) | x ∈ Wpos}` in `(Fin q → ℝ) × (Fin p → ℝ)` of a linear map
`A : Wpos →ₗ[ℝ] (Fin q → ℝ)` defined on a subspace `Wpos ≤ (Fin p → ℝ)`. -/
def positiveTwoPlaneOfGraph {p q : ℕ} {Wpos : Submodule ℝ (Fin p → ℝ)}
    (A : Wpos →ₗ[ℝ] (Fin q → ℝ)) : Submodule ℝ ((Fin q → ℝ) × (Fin p → ℝ)) :=
  LinearMap.range (graphEmbedding A)

@[simp, grind =]
theorem mem_positiveTwoPlaneOfGraph_iff {p q : ℕ} {Wpos : Submodule ℝ (Fin p → ℝ)}
    (A : Wpos →ₗ[ℝ] (Fin q → ℝ)) (v : (Fin q → ℝ) × (Fin p → ℝ)) :
    v ∈ positiveTwoPlaneOfGraph A ↔ ∃ x : Wpos, A x = v.1 ∧ (x : Fin p → ℝ) = v.2 := by
  simp only [positiveTwoPlaneOfGraph, LinearMap.mem_range, graphEmbedding, LinearMap.coe_mk,
    AddHom.coe_mk, Prod.ext_iff]

/-- If `Wpos` has dimension `2` and `A : Wpos →ₗ[ℝ] (Fin q → ℝ)` strictly contracts Euclidean norm
squares on nonzero vectors, then `positiveTwoPlaneOfGraph A` is an `indefiniteForm p q`-positive
two-plane. -/
theorem isPositiveTwoPlane_positiveTwoPlaneOfGraph {p q : ℕ} {Wpos : Submodule ℝ (Fin p → ℝ)}
    (hdim : Module.finrank ℝ Wpos = 2)
    (A : Wpos →ₗ[ℝ] (Fin q → ℝ))
    (hcontract : ∀ x : Wpos, x ≠ 0 →
      ∑ i : Fin q, (A x i) ^ 2 < ∑ j : Fin p, (x : Fin p → ℝ) j ^ 2) :
    IsPositiveTwoPlane (indefiniteForm p q) (positiveTwoPlaneOfGraph A) := by
  have hfinj : Function.Injective (graphEmbedding A) := by
    intro x y hxy
    exact Subtype.ext (congrArg Prod.snd hxy)
  let e : Wpos ≃ₗ[ℝ] positiveTwoPlaneOfGraph A := LinearEquiv.ofInjective (graphEmbedding A) hfinj
  refine ⟨e.finrank_eq.symm.trans hdim, ?_⟩
  rintro _ ⟨x, rfl⟩ hv0
  have hx0 : x ≠ 0 := fun hx ↦ hv0 (by simp [graphEmbedding, hx])
  have hc := hcontract x hx0
  simp only [graphEmbedding, LinearMap.coe_mk, AddHom.coe_mk, indefiniteForm_apply, ← sq]
  linarith

/-- On any `indefiniteForm p q`-positive two-plane `W`, projection onto the positive summand
`Fin p → ℝ` is injective. -/
theorem IsPositiveTwoPlane.injective_snd {p q : ℕ}
    {W : Submodule ℝ ((Fin q → ℝ) × (Fin p → ℝ))}
    (hW : IsPositiveTwoPlane (indefiniteForm p q) W) :
    Function.Injective (fun w : W ↦ w.1.2) := by
  let proj : W →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun w : W ↦ w.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine (injective_iff_map_eq_zero proj).mpr fun w hw ↦ ?_
  by_contra hw0
  have hw_ne : (w : (Fin q → ℝ) × (Fin p → ℝ)) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  have hpos := hW.apply_pos w.2 hw_ne
  change w.1.2 = 0 at hw
  simp only [indefiniteForm_apply, hw, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero] at hpos
  have hnonneg : 0 ≤ ∑ i : Fin q, w.1.1 i * w.1.1 i :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  linarith

/-- Every `indefiniteForm p q`-positive two-plane `W` is the graph of a unique strict Euclidean
contraction `A : Wpos →ₗ[ℝ] (Fin q → ℝ)` over its positive projection `Wpos = W.map Prod.snd`. -/
theorem IsPositiveTwoPlane.existsUnique_graphSlope {p q : ℕ}
    {W : Submodule ℝ ((Fin q → ℝ) × (Fin p → ℝ))}
    (hW : IsPositiveTwoPlane (indefiniteForm p q) W) :
    let Wpos : Submodule ℝ (Fin p → ℝ) := W.map (LinearMap.snd ℝ (Fin q → ℝ) (Fin p → ℝ))
    Module.finrank ℝ Wpos = 2 ∧
      ∃! A : Wpos →ₗ[ℝ] (Fin q → ℝ),
        positiveTwoPlaneOfGraph A = W ∧
          ∀ x : Wpos, x ≠ 0 → ∑ i : Fin q, (A x i) ^ 2 < ∑ j : Fin p, (x : Fin p → ℝ) j ^ 2 := by
  let sndMap : ((Fin q → ℝ) × (Fin p → ℝ)) →ₗ[ℝ] (Fin p → ℝ) :=
    LinearMap.snd ℝ (Fin q → ℝ) (Fin p → ℝ)
  let fstMap : ((Fin q → ℝ) × (Fin p → ℝ)) →ₗ[ℝ] (Fin q → ℝ) :=
    LinearMap.fst ℝ (Fin q → ℝ) (Fin p → ℝ)
  let Wpos : Submodule ℝ (Fin p → ℝ) := W.map sndMap
  let projEquiv : W ≃ₗ[ℝ] Wpos :=
    LinearEquiv.ofBijective
      { toFun := fun w : W ↦ ⟨w.1.2, Submodule.mem_map_of_mem w.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun w₁ w₂ h ↦ hW.injective_snd (congrArg Subtype.val h), by
        rintro ⟨y, w, hwW, rfl⟩
        exact ⟨⟨w, hwW⟩, rfl⟩⟩
  refine ⟨projEquiv.finrank_eq.symm.trans hW.finrank_eq_two, ?_⟩
  let A₀ : Wpos →ₗ[ℝ] (Fin q → ℝ) := fstMap.comp (W.subtype.comp projEquiv.symm.toLinearMap)
  have hA₀_graph : positiveTwoPlaneOfGraph A₀ = W := by
    ext ⟨y, x⟩
    simp only [mem_positiveTwoPlaneOfGraph_iff, A₀, LinearMap.comp_apply, Submodule.coe_subtype,
      fstMap, LinearMap.fst_apply]
    constructor
    · rintro ⟨x', hy, rfl⟩
      have hx_eq : (projEquiv.symm x' : (Fin q → ℝ) × (Fin p → ℝ)).2 = x'.1 :=
        congrArg Subtype.val (projEquiv.apply_symm_apply x')
      have hpair : (projEquiv.symm x' : (Fin q → ℝ) × (Fin p → ℝ)) = (y, x'.1) :=
        Prod.ext hy hx_eq
      rw [← hpair]
      exact (projEquiv.symm x').2
    · intro hwW
      let x' : Wpos := ⟨x, ⟨(y, x), hwW, rfl⟩⟩
      refine ⟨x', ?_, rfl⟩
      have hproj : projEquiv ⟨(y, x), hwW⟩ = x' := rfl
      have hsymm : projEquiv.symm x' = ⟨(y, x), hwW⟩ :=
        projEquiv.symm_apply_eq.mpr hproj.symm
      exact congrArg (fun z : W ↦ z.1.1) hsymm
  have hA₀_contract : ∀ x : Wpos, x ≠ 0 →
      ∑ i : Fin q, (A₀ x i) ^ 2 < ∑ j : Fin p, (x : Fin p → ℝ) j ^ 2 := by
    intro x hx
    have hw_mem : (A₀ x, (x : Fin p → ℝ)) ∈ W := by
      rw [← hA₀_graph, mem_positiveTwoPlaneOfGraph_iff]
      exact ⟨x, rfl, rfl⟩
    have hw_ne : (A₀ x, (x : Fin p → ℝ)) ≠ 0 := fun h ↦
      hx (Subtype.ext (congrArg Prod.snd h))
    have hpos := hW.apply_pos hw_mem hw_ne
    simp only [indefiniteForm_apply, ← sq] at hpos
    linarith
  refine ⟨A₀, ⟨hA₀_graph, hA₀_contract⟩, ?_⟩
  rintro A ⟨hgraph, _⟩
  ext x i
  have hmem : (A x, (x : Fin p → ℝ)) ∈ W := by
    have hm : (A x, (x : Fin p → ℝ)) ∈ positiveTwoPlaneOfGraph A :=
      (mem_positiveTwoPlaneOfGraph_iff A _).mpr ⟨x, rfl, rfl⟩
    rwa [hgraph] at hm
  have hproj : projEquiv ⟨(A x, (x : Fin p → ℝ)), hmem⟩ = x := rfl
  have hsymm : projEquiv.symm x = ⟨(A x, (x : Fin p → ℝ)), hmem⟩ :=
    projEquiv.symm_apply_eq.mpr hproj.symm
  have hfst : A₀ x = A x := congrArg (fun z : W ↦ z.1.1) hsymm
  exact congrFun hfst.symm i

end GraphRepresentation

section DiscAndRetraction

/-- Classical boolean indicator of whether `P.orientation` equals `b.orientation`. -/
noncomputable def orientSign {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (P : OrientedPositiveGrassmannian B)
    (b : Basis (Fin 2) ℝ P.subspace) : Bool := by
  classical
  exact decide (P.orientation = b.orientation)

private theorem orientSign_eq_true_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (P : OrientedPositiveGrassmannian B)
    (b : Basis (Fin 2) ℝ P.subspace) :
    orientSign P b = true ↔ P.orientation = b.orientation := by
  unfold orientSign
  classical
  exact decide_eq_true_iff

private theorem orientSign_eq_false_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (P : OrientedPositiveGrassmannian B)
    (b : Basis (Fin 2) ℝ P.subspace) :
    orientSign P b = false ↔ P.orientation ≠ b.orientation := by
  unfold orientSign
  classical
  exact decide_eq_false_iff_not

/-- Standard graph basis of a positive two-plane `P` in signature `(2, 1)`. -/
noncomputable def sig21StdBasis (P : OrientedPositiveGrassmannian (indefiniteForm 2 1)) :
    Basis (Fin 2) ℝ P.subspace :=
  let h := P.isPositive.existsUnique_graphSlope
  let Wpos := P.subspace.map (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))
  have hWpos_top : Wpos = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h.1.trans (by simp))
  let A := Classical.choose h.2
  have hx_mem : ∀ x : Fin 2 → ℝ, x ∈ Wpos := fun _ ↦ hWpos_top.symm ▸ Submodule.mem_top
  (Pi.basisFun ℝ (Fin 2)).map
    { toFun := fun x : Fin 2 → ℝ ↦
        ⟨(A ⟨x, hx_mem x⟩, x), by
          have hm : (A ⟨x, hx_mem x⟩, x) ∈ positiveTwoPlaneOfGraph A :=
            (mem_positiveTwoPlaneOfGraph_iff A _).mpr ⟨⟨x, hx_mem x⟩, rfl, rfl⟩
          rwa [(Classical.choose_spec h.2).1.1] at hm⟩
      invFun := fun w : P.subspace ↦ w.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ by
        apply Subtype.ext
        have hw : (w : (Fin 1 → ℝ) × (Fin 2 → ℝ)) ∈ positiveTwoPlaneOfGraph A :=
          (Classical.choose_spec h.2).1.1.symm ▸ w.2
        obtain ⟨x', hx1, hx2⟩ := (mem_positiveTwoPlaneOfGraph_iff A w.1).mp hw
        have hx_eq : x' = ⟨w.1.2, hx_mem w.1.2⟩ := Subtype.ext hx2
        subst hx_eq
        exact Prod.ext hx1 rfl
      map_add' := fun x y ↦ by
        have hsum : (⟨x + y, hx_mem (x + y)⟩ : Wpos) = ⟨x, hx_mem x⟩ + ⟨y, hx_mem y⟩ :=
          Subtype.ext rfl
        apply Subtype.ext
        apply Prod.ext
        · change A ⟨x + y, hx_mem (x + y)⟩ = A ⟨x, hx_mem x⟩ + A ⟨y, hx_mem y⟩
          rw [hsum, map_add]
        · rfl
      map_smul' := fun c x ↦ by
        have hsmul : (⟨c • x, hx_mem (c • x)⟩ : Wpos) = c • ⟨x, hx_mem x⟩ :=
          Subtype.ext rfl
        apply Subtype.ext
        apply Prod.ext
        · simp only [RingHom.id_apply]
          change A ⟨c • x, hx_mem (c • x)⟩ = c • A ⟨x, hx_mem x⟩
          rw [hsmul, LinearMap.map_smul]
        · rfl }

/-- Forward coordinate map from `OrientedPositiveGrassmannian (indefiniteForm 2 1)` to
`Bool × {ab : ℝ × ℝ // ab.1 ^ 2 + ab.2 ^ 2 < 1}`. -/
def sig21ToDisc (P : OrientedPositiveGrassmannian (indefiniteForm 2 1)) :
    Bool × {ab : ℝ × ℝ // ab.1 ^ 2 + ab.2 ^ 2 < 1} :=
  let h := P.isPositive.existsUnique_graphSlope
  let Wpos := P.subspace.map (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))
  have hWpos_top : Wpos = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h.1.trans (by simp))
  let A := Classical.choose h.2
  let e0 : Wpos := ⟨Pi.single 0 1, hWpos_top.symm ▸ Submodule.mem_top⟩
  let e1 : Wpos := ⟨Pi.single 1 1, hWpos_top.symm ▸ Submodule.mem_top⟩
  let a : ℝ := A e0 0
  let b : ℝ := A e1 0
  have hab : a ^ 2 + b ^ 2 < 1 := by
    by_cases hab0 : a = 0 ∧ b = 0
    · simp [hab0.1, hab0.2]
    · let v : Wpos := a • e0 + b • e1
      have hv_val : (v : Fin 2 → ℝ) = ![a, b] := by
        ext j
        fin_cases j <;> simp [v, e0, e1]
      have hv_ne : v ≠ 0 := by
        intro hv
        apply hab0
        have hv' : (![a, b] : Fin 2 → ℝ) = 0 := by rw [← hv_val]; exact congrArg Subtype.val hv
        exact ⟨congrFun hv' 0, congrFun hv' 1⟩
      have hc : A v 0 ^ 2 < a ^ 2 + b ^ 2 := by
        have hc0 : ∑ i : Fin 1, A v i ^ 2 < ∑ j : Fin 2, (v : Fin 2 → ℝ) j ^ 2 :=
          (Classical.choose_spec h.2).1.2 v hv_ne
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Fin.sum_univ_two, hv_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
        exact hc0
      have hAv : A v 0 = a ^ 2 + b ^ 2 := by
        simp only [v, map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
        ring
      rw [hAv] at hc
      nlinarith
  (orientSign P (sig21StdBasis P), ⟨(a, b), hab⟩)

/-- Graph subspace in signature `(2, 1)` with slope `(x₀, x₁) ↦ a x₀ + b x₁`. -/
def sig21PlaneOfCoords (a b : ℝ) : Submodule ℝ ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  positiveTwoPlaneOfGraph
    { toFun := fun x : (⊤ : Submodule ℝ (Fin 2 → ℝ)) ↦ fun _ ↦ a * x.1 0 + b * x.1 1
      map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring }

/-- Canonical coordinate basis of `sig21PlaneOfCoords a b`. -/
def sig21PlaneBasis (a b : ℝ) : Basis (Fin 2) ℝ (sig21PlaneOfCoords a b) :=
  let A : (⊤ : Submodule ℝ (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun x ↦ fun _ ↦ a * x.1 0 + b * x.1 1
      map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring }
  (Pi.basisFun ℝ (Fin 2)).map
    { toFun := fun x : Fin 2 → ℝ ↦
        ⟨(A ⟨x, Submodule.mem_top⟩, x), by
          change (A ⟨x, Submodule.mem_top⟩, x) ∈ positiveTwoPlaneOfGraph A
          rw [mem_positiveTwoPlaneOfGraph_iff]
          exact ⟨⟨x, Submodule.mem_top⟩, rfl, rfl⟩⟩
      invFun := fun w ↦ w.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ by
        apply Subtype.ext
        obtain ⟨x', hx1, hx2⟩ := (mem_positiveTwoPlaneOfGraph_iff A w.1).mp w.2
        have hx_eq : x' = ⟨w.1.2, Submodule.mem_top⟩ := Subtype.ext hx2
        subst hx_eq
        exact Prod.ext hx1 rfl
      map_add' := fun _ _ ↦ by ext <;> simp [A]; ring
      map_smul' := fun _ _ ↦ by ext <;> simp [A]; ring }

/-- Inverse graph map from `Bool × {ab : ℝ × ℝ // ab.1 ^ 2 + ab.2 ^ 2 < 1}` to
`OrientedPositiveGrassmannian (indefiniteForm 2 1)`. -/
def sig21OfDisc (p : Bool × {ab : ℝ × ℝ // ab.1 ^ 2 + ab.2 ^ 2 < 1}) :
    OrientedPositiveGrassmannian (indefiniteForm 2 1) :=
  let a := p.2.1.1
  let b := p.2.1.2
  have hpos : IsPositiveTwoPlane (indefiniteForm 2 1) (sig21PlaneOfCoords a b) := by
    refine isPositiveTwoPlane_positiveTwoPlaneOfGraph (by simp) _ fun x hx ↦ ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk]
    have hx01 : x.1 0 ≠ 0 ∨ x.1 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext j
      fin_cases j <;> simp [h.1, h.2]
    have hxsq_pos : 0 < x.1 0 ^ 2 + x.1 1 ^ 2 := by
      rcases hx01 with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hcs : (a * x.1 0 + b * x.1 1) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x.1 0 ^ 2 + x.1 1 ^ 2) := by
      nlinarith [sq_nonneg (a * x.1 1 - b * x.1 0)]
    have hab := p.2.2
    nlinarith
  { subspace := sig21PlaneOfCoords a b
    isPositive := hpos
    orientation :=
      if p.1 then (sig21PlaneBasis a b).orientation else -(sig21PlaneBasis a b).orientation }

/-- **Signature-`(2, 1)` Disc Model**: `OrientedPositiveGrassmannian (indefiniteForm 2 1)` is
in bijection with `Bool × {ab : ℝ × ℝ // ab.1 ^ 2 + ab.2 ^ 2 < 1}` (two open unit discs). -/
def signatureTwoOneEquivDisc :
    OrientedPositiveGrassmannian (indefiniteForm 2 1) ≃
      Bool × {ab : ℝ × ℝ // ab.1 ^ 2 + ab.2 ^ 2 < 1} where
  toFun := sig21ToDisc
  invFun := sig21OfDisc
  left_inv P := by
    set a := (sig21ToDisc P).2.1.1
    set b := (sig21ToDisc P).2.1.2
    have hAA' : ∀ x : Fin 2 → ℝ,
        (fun _ : Fin 1 ↦ a * x 0 + b * x 1) =
          (Classical.choose P.isPositive.existsUnique_graphSlope.2)
            ⟨x, (Submodule.eq_top_of_finrank_eq
              (P.isPositive.existsUnique_graphSlope.1.trans (by simp))).symm ▸
                Submodule.mem_top⟩ := by
      intro x
      set h := P.isPositive.existsUnique_graphSlope
      set Wpos := P.subspace.map (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))
      have hWpos_top : Wpos = ⊤ := Submodule.eq_top_of_finrank_eq (h.1.trans (by simp))
      set A := Classical.choose h.2
      set e0 : Wpos := ⟨Pi.single 0 1, hWpos_top.symm ▸ Submodule.mem_top⟩
      set e1 : Wpos := ⟨Pi.single 1 1, hWpos_top.symm ▸ Submodule.mem_top⟩
      have hx : (⟨x, hWpos_top.symm ▸ Submodule.mem_top⟩ : Wpos) = x 0 • e0 + x 1 • e1 := by
        ext j
        fin_cases j <;> simp [e0, e1]
      ext i
      fin_cases i
      change a * x 0 + b * x 1 = A ⟨x, hWpos_top.symm ▸ Submodule.mem_top⟩ 0
      rw [hx]
      simp only [map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change A e0 0 * x 0 + A e1 0 * x 1 = x 0 * A e0 0 + x 1 * A e1 0
      ring
    have hsub : sig21PlaneOfCoords a b = P.subspace := by
      set h := P.isPositive.existsUnique_graphSlope
      have hA := (Classical.choose_spec h.2).1.1
      rw [← hA]
      ext ⟨y, x⟩
      simp only [sig21PlaneOfCoords, mem_positiveTwoPlaneOfGraph_iff, LinearMap.coe_mk,
        AddHom.coe_mk]
      constructor
      · rintro ⟨x', hy, rfl⟩
        exact ⟨⟨x'.1, _⟩, (hAA' x'.1).symm.trans hy, rfl⟩
      · rintro ⟨x', hy, rfl⟩
        exact ⟨⟨x'.1, Submodule.mem_top⟩, (hAA' x'.1).trans hy, rfl⟩
    have hmap_basis :
        (sig21PlaneBasis a b).map (LinearEquiv.ofEq _ _ hsub) = sig21StdBasis P := by
      ext i <;> [exact congrFun (hAA' _) _; rfl]
    change sig21OfDisc (sig21ToDisc P) = P
    dsimp only [sig21OfDisc]
    refine OrientedPositiveGrassmannian.ext_of_orientation_map hsub ?_
    by_cases hs : (sig21ToDisc P).1
    · simp only [hs, ↓reduceIte]
      have hor' : P.orientation = (sig21StdBasis P).orientation :=
        (orientSign_eq_true_iff P (sig21StdBasis P)).mp hs
      rw [← Basis.orientation_map, hmap_basis, hor']
    · have hs' : (sig21ToDisc P).1 = false := Bool.eq_false_iff.mpr hs
      rw [hs']
      simp only [Bool.false_eq_true, ↓reduceIte, Orientation.map_neg]
      rw [← Basis.orientation_map, hmap_basis]
      have hne : P.orientation ≠ (sig21StdBasis P).orientation :=
        (orientSign_eq_false_iff P (sig21StdBasis P)).mp hs'
      exact ((Basis.orientation_ne_iff_eq_neg (sig21StdBasis P) P.orientation).mp hne).symm
  right_inv p := by
    rcases p with ⟨s, ⟨⟨a, b⟩, hab⟩⟩
    set P := sig21OfDisc (s, ⟨(a, b), hab⟩)
    set h := P.isPositive.existsUnique_graphSlope
    set Wpos := P.subspace.map (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))
    have hWpos_top : Wpos = ⊤ := Submodule.eq_top_of_finrank_eq (h.1.trans (by simp))
    set A₁ := Classical.choose h.2
    have hA₁_spec := Classical.choose_spec h.2
    have hA_eq : ∀ x : Fin 2 → ℝ,
        A₁ ⟨x, hWpos_top.symm ▸ Submodule.mem_top⟩ = (fun _ : Fin 1 ↦ a * x 0 + b * x 1) := by
      intro x
      have hmem : ((fun _ : Fin 1 ↦ a * x 0 + b * x 1), x) ∈ P.subspace := by
        change _ ∈ sig21PlaneOfCoords a b
        rw [sig21PlaneOfCoords, mem_positiveTwoPlaneOfGraph_iff]
        exact ⟨⟨x, Submodule.mem_top⟩, rfl, rfl⟩
      have hm : ((fun _ : Fin 1 ↦ a * x 0 + b * x 1), x) ∈ positiveTwoPlaneOfGraph A₁ :=
        hA₁_spec.1.1.symm ▸ hmem
      obtain ⟨x', hx1, hx2⟩ := (mem_positiveTwoPlaneOfGraph_iff A₁ _).mp hm
      have hx' : x' = ⟨x, hWpos_top.symm ▸ Submodule.mem_top⟩ := Subtype.ext hx2
      subst hx'
      exact hx1
    have hbasis_eq : sig21StdBasis P = sig21PlaneBasis a b := by
      ext i <;> [exact congrFun (hA_eq _) _; rfl]
    apply Prod.ext
    · change orientSign P (sig21StdBasis P) = s
      rw [hbasis_eq]
      dsimp only [P, sig21OfDisc]
      cases s
      · rw [orientSign_eq_false_iff]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Basis.orientation_ne_iff_eq_neg _ _).mpr rfl
      · rw [orientSign_eq_true_iff]
        simp
    · apply Subtype.ext
      apply Prod.ext
      · change A₁ ⟨Pi.single 0 1, hWpos_top.symm ▸ Submodule.mem_top⟩ 0 = a
        rw [hA_eq]; simp
      · change A₁ ⟨Pi.single 1 1, hWpos_top.symm ▸ Submodule.mem_top⟩ 0 = b
        rw [hA_eq]; simp

/-- Canonical linear equivalence identifying $\mathbb{R}^2$ with $\{0\} \times \mathbb{R}^2$. -/
def sig20BaseEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ((Fin 0 → ℝ) × (Fin 2 → ℝ)) where
  toFun x := (0, x)
  invFun w := w.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  map_add' _ _ := Prod.ext (Subsingleton.elim _ _) rfl
  map_smul' _ _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- Standard coordinate basis of `⊤ ≤ (Fin 0 → ℝ) × (Fin 2 → ℝ)`. -/
noncomputable def sig20TopBasis :
    Basis (Fin 2) ℝ (⊤ : Submodule ℝ ((Fin 0 → ℝ) × (Fin 2 → ℝ))) :=
  (Pi.basisFun ℝ (Fin 2)).map
    (sig20BaseEquiv.trans
      (LinearEquiv.ofTop (⊤ : Submodule ℝ ((Fin 0 → ℝ) × (Fin 2 → ℝ))) rfl).symm)

/-- Standard coordinate basis of `P.subspace` in signature `(2, 0)`. -/
noncomputable def sig20PlaneBasis
    (P : OrientedPositiveGrassmannian (indefiniteForm 2 0)) :
    Basis (Fin 2) ℝ P.subspace :=
  have htop : P.subspace = ⊤ :=
    Submodule.eq_top_of_finrank_eq (P.isPositive.finrank_eq_two.trans (by simp))
  sig20TopBasis.map (LinearEquiv.ofEq ⊤ P.subspace htop.symm)

/-- Orientation sign map from `OrientedPositiveGrassmannian (indefiniteForm 2 0)` to `Bool`. -/
def sig20ToBool (P : OrientedPositiveGrassmannian (indefiniteForm 2 0)) : Bool :=
  orientSign P (sig20PlaneBasis P)

/-- Oriented plane in `OrientedPositiveGrassmannian (indefiniteForm 2 0)` determined by `Bool`. -/
def sig20OfBool (s : Bool) :
    OrientedPositiveGrassmannian (indefiniteForm 2 0) :=
  { subspace := ⊤
    isPositive := by
      refine ⟨by simp, ?_⟩
      rintro ⟨y, x⟩ _ hv0
      have hx0 : x ≠ 0 := by
        intro hx
        apply hv0
        ext i
        · exact Fin.elim0 i
        · exact congrFun hx i
      simp only [indefiniteForm_apply, Finset.univ_eq_empty, Finset.sum_empty, neg_zero,
        zero_add]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
    orientation := if s then sig20TopBasis.orientation else -sig20TopBasis.orientation }

/-- **Signature-`(2, 0)` Discrete Two-Point Model**:
`OrientedPositiveGrassmannian (indefiniteForm 2 0)` consists of precisely two points,
corresponding to the two orientations of $\mathbb{R}^2$. -/
def signatureTwoZeroEquivBool :
    OrientedPositiveGrassmannian (indefiniteForm 2 0) ≃ Bool where
  toFun := sig20ToBool
  invFun := sig20OfBool
  left_inv P := by
    have htop : P.subspace = ⊤ :=
      Submodule.eq_top_of_finrank_eq (P.isPositive.finrank_eq_two.trans (by simp))
    change sig20OfBool (orientSign P (sig20PlaneBasis P)) = P
    dsimp only [sig20OfBool]
    refine OrientedPositiveGrassmannian.ext_of_orientation_map htop.symm ?_
    by_cases hs : orientSign P (sig20PlaneBasis P)
    · simp only [hs, ↓reduceIte]
      have hor' : P.orientation = (sig20PlaneBasis P).orientation :=
        (orientSign_eq_true_iff P (sig20PlaneBasis P)).mp hs
      rw [hor', sig20PlaneBasis, Basis.orientation_map]
    · have hs' : orientSign P (sig20PlaneBasis P) = false := Bool.eq_false_iff.mpr hs
      rw [hs']
      simp only [Bool.false_eq_true, ↓reduceIte, Orientation.map_neg]
      have hne : P.orientation ≠ (sig20PlaneBasis P).orientation :=
        (orientSign_eq_false_iff P (sig20PlaneBasis P)).mp hs'
      have hor' : P.orientation = -(sig20PlaneBasis P).orientation :=
        (Basis.orientation_ne_iff_eq_neg (sig20PlaneBasis P) P.orientation).mp hne
      rw [hor', sig20PlaneBasis, Basis.orientation_map]
  right_inv s := by
    change orientSign (sig20OfBool s) (sig20PlaneBasis (sig20OfBool s)) = s
    have hbasis : sig20PlaneBasis (sig20OfBool s) = sig20TopBasis := by
      ext i <;> rfl
    rw [hbasis]
    dsimp only [sig20OfBool]
    cases s
    · rw [orientSign_eq_false_iff]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (Basis.orientation_ne_iff_eq_neg _ _).mpr rfl
    · rw [orientSign_eq_true_iff]
      simp

/-- Canonical zero-slope inclusion $\mathrm{Gr}_{++}(\mathbb{R}^{0, p}) \hookrightarrow
\mathrm{Gr}_{++}(\mathbb{R}^{q, p})$ embedding positive two-planes in $\{0\} \times \mathbb{R}^p$.
-/
def zeroSlopeSlice (p q : ℕ) :
    OrientedPositiveGrassmannian (indefiniteForm p 0) ↪
      OrientedPositiveGrassmannian (indefiniteForm p q) where
  toFun P :=
    let ι : ((Fin 0 → ℝ) × (Fin p → ℝ)) →ₗ[ℝ] ((Fin q → ℝ) × (Fin p → ℝ)) :=
      { toFun := fun w ↦ (0, w.2)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    have hι : Function.Injective ι := by
      intro w₁ w₂ h
      ext i
      · exact Fin.elim0 i
      · exact congrFun (congrArg Prod.snd h) i
    let e := Submodule.equivMapOfInjective ι hι P.subspace
    { subspace := P.subspace.map ι
      isPositive := by
        refine ⟨e.finrank_eq.symm.trans P.isPositive.finrank_eq_two, ?_⟩
        rintro _ ⟨w, hwW, rfl⟩ hw0
        have hw_ne : w ≠ 0 := fun h ↦ hw0 (by simp [ι, h])
        have hpos := P.isPositive.apply_pos hwW hw_ne
        simpa [ι, indefiniteForm_apply] using hpos
      orientation := P.orientation.map (Fin 2) e }
  inj' := by
    intro P Q h
    let ι : ((Fin 0 → ℝ) × (Fin p → ℝ)) →ₗ[ℝ] ((Fin q → ℝ) × (Fin p → ℝ)) :=
      { toFun := fun w ↦ (0, w.2)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    have hι : Function.Injective ι := by
      intro w₁ w₂ h'
      ext i
      · exact Fin.elim0 i
      · exact congrFun (congrArg Prod.snd h') i
    rcases P with ⟨WP, hpP, oP⟩
    rcases Q with ⟨WQ, hpQ, oQ⟩
    have hmap : WP.map ι = WQ.map ι :=
      congrArg OrientedPositiveGrassmannian.subspace h
    have hsub : WP = WQ := Submodule.map_injective_of_injective hι hmap
    subst hsub
    let e := Submodule.equivMapOfInjective ι hι WP
    have hor : oP.map (Fin 2) e = oQ.map (Fin 2) e :=
      eq_of_heq (OrientedPositiveGrassmannian.mk.inj h).2
    congr 1
    exact (Orientation.map (Fin 2) e).injective hor

/-- Scaling the slope linear map $A \mapsto c A$ induces a canonical linear equivalence between
the corresponding two-dimensional graph subspaces. -/
noncomputable def graphScaleEquiv {p q : ℕ} {Wpos : Submodule ℝ (Fin p → ℝ)}
    (A : Wpos →ₗ[ℝ] (Fin q → ℝ)) (c : ℝ) :
    positiveTwoPlaneOfGraph A ≃ₗ[ℝ] positiveTwoPlaneOfGraph (c • A) where
  toFun w :=
    ⟨(c • w.1.1, w.1.2), by
      obtain ⟨x', hx1, hx2⟩ := (mem_positiveTwoPlaneOfGraph_iff A w.1).mp w.2
      exact (mem_positiveTwoPlaneOfGraph_iff (c • A) _).mpr ⟨x', by simp [hx1], hx2⟩⟩
  invFun w :=
    ⟨(A ⟨w.1.2, by
        obtain ⟨x', _, hx2⟩ := (mem_positiveTwoPlaneOfGraph_iff (c • A) w.1).mp w.2
        rw [← hx2]; exact x'.2⟩, w.1.2), by
      obtain ⟨x', _, hx2⟩ := (mem_positiveTwoPlaneOfGraph_iff (c • A) w.1).mp w.2
      exact (mem_positiveTwoPlaneOfGraph_iff A _).mpr
        ⟨_, by congr 1; exact Subtype.ext hx2, hx2⟩⟩
  left_inv w := by
    apply Subtype.ext
    obtain ⟨x', hx1, hx2⟩ := (mem_positiveTwoPlaneOfGraph_iff A w.1).mp w.2
    have hx' : (⟨w.1.2, by rw [← hx2]; exact x'.2⟩ : Wpos) = x' := Subtype.ext hx2.symm
    dsimp only
    rw [hx', hx1]
  right_inv w := by
    apply Subtype.ext
    obtain ⟨x', hx1, hx2⟩ := (mem_positiveTwoPlaneOfGraph_iff (c • A) w.1).mp w.2
    have hx' : (⟨w.1.2, by rw [← hx2]; exact x'.2⟩ : Wpos) = x' := Subtype.ext hx2.symm
    dsimp only
    rw [hx']
    exact Prod.ext hx1 rfl
  map_add' _ _ := by
    apply Subtype.ext
    apply Prod.ext
    · ext i; simp; ring
    · rfl
  map_smul' r w := by
    apply Subtype.ext
    apply Prod.ext
    · ext i; simp; ring
    · rfl

/-- **Linear Deformation Retraction Homotopy**: for every $t \in \mathbb{R}$ with $|1 - t| \le 1$
(in particular $t \in [0, 1]$), scaling the graph slope $A \mapsto (1 - t) A$ defines a self-map
of $\mathrm{Gr}_{++}(\mathbb{R}^{q, p})$ connecting the identity at $t = 0$ to a retraction onto
`zeroSlopeSlice p q` at $t = 1$. -/
def signatureGrassmannianRetractHomotopy (p q : ℕ) (t : ℝ) (ht : |1 - t| ≤ 1)
    (P : OrientedPositiveGrassmannian (indefiniteForm p q)) :
    OrientedPositiveGrassmannian (indefiniteForm p q) :=
  let h := P.isPositive.existsUnique_graphSlope
  let A := Classical.choose h.2
  have hA := Classical.choose_spec h.2
  let At := (1 - t) • A
  have hAt_pos : IsPositiveTwoPlane (indefiniteForm p q) (positiveTwoPlaneOfGraph At) := by
    refine isPositiveTwoPlane_positiveTwoPlaneOfGraph h.1 At fun x hx ↦ ?_
    have hc := hA.1.2 x hx
    have hsq_le : (1 - t) ^ 2 ≤ 1 := by
      have : |1 - t| ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using ht)
      simpa [sq_abs] using this
    have hsum_nonneg : 0 ≤ ∑ i : Fin q, (A x i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have heq : ∑ i : Fin q, (At x i) ^ 2 = (1 - t) ^ 2 * ∑ i : Fin q, (A x i) ^ 2 := by
      simp only [At, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [heq]
    nlinarith
  let e : P.subspace ≃ₗ[ℝ] positiveTwoPlaneOfGraph At :=
    (LinearEquiv.ofEq _ _ hA.1.1.symm).trans (graphScaleEquiv A (1 - t))
  { subspace := positiveTwoPlaneOfGraph At
    isPositive := hAt_pos
    orientation := P.orientation.map (Fin 2) e }

@[simp]
theorem signatureGrassmannianRetractHomotopy_zero (p q : ℕ)
    (P : OrientedPositiveGrassmannian (indefiniteForm p q)) :
    signatureGrassmannianRetractHomotopy p q 0 (by norm_num) P = P := by
  dsimp only [signatureGrassmannianRetractHomotopy]
  set h := P.isPositive.existsUnique_graphSlope
  set A := Classical.choose h.2
  have hA := Classical.choose_spec h.2
  have hA1 : positiveTwoPlaneOfGraph A = P.subspace := hA.1.1
  have hsub : positiveTwoPlaneOfGraph ((1 - (0 : ℝ)) • A) = P.subspace := by
    simp [hA1]
  refine OrientedPositiveGrassmannian.ext_of_orientation_map hsub ?_
  induction P.orientation using Module.Ray.ind with | h g hg =>
  simp only [Orientation.map_apply, ray_eq_iff]
  refine Eq.ndrec (motive := fun f ↦ SameRay ℝ f g) SameRay.rfl ?_
  ext v
  simp only [AlternatingMap.compLinearMap_apply]
  congr 1
  funext k
  refine Subtype.ext (Prod.ext ?_ rfl)
  obtain ⟨x', hx1, hx2⟩ := (mem_positiveTwoPlaneOfGraph_iff A (v k).1).mp (hA1.symm ▸ (v k).2)
  have hx' : (⟨(v k).1.2, by rw [← hx2]; exact x'.2⟩ :
      Submodule.map (LinearMap.snd ℝ (Fin q → ℝ) (Fin p → ℝ)) P.subspace) = x' :=
    Subtype.ext hx2.symm
  simp only [LinearEquiv.trans_symm, LinearEquiv.ofEq_symm, graphScaleEquiv]
  change (v k).1.1 = A ⟨(v k).1.2, _⟩
  rw [hx', hx1]

private theorem orientation_map_map {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂]
    [AddCommGroup M₃] [Module ℝ M₃] (o : Orientation ℝ M₁ (Fin 2))
    (f : M₁ ≃ₗ[ℝ] M₂) (g : M₂ ≃ₗ[ℝ] M₃) :
    (o.map (Fin 2) f).map (Fin 2) g = o.map (Fin 2) (f.trans g) := by
  induction o using Module.Ray.ind with | h α hα =>
  simp only [Orientation.map_apply, ray_eq_iff]
  refine Eq.ndrec (motive := fun β ↦ SameRay ℝ β _) SameRay.rfl ?_
  ext v
  simp [AlternatingMap.compLinearMap_apply]

theorem signatureGrassmannianRetractHomotopy_one_mem_range (p q : ℕ)
    (P : OrientedPositiveGrassmannian (indefiniteForm p q)) :
    signatureGrassmannianRetractHomotopy p q 1 (by norm_num) P ∈
      Set.range (zeroSlopeSlice p q) := by
  let P₁ := signatureGrassmannianRetractHomotopy p q 1 (by norm_num) P
  have hP₁_fst : ∀ w : P₁.subspace, w.1.1 = 0 := by
    rintro ⟨⟨y, x⟩, hw⟩
    obtain ⟨x', hx1, _⟩ := (mem_positiveTwoPlaneOfGraph_iff _ (y, x)).mp hw
    dsimp only at hx1 ⊢
    rw [← hx1]
    simp
  let proj0 : ((Fin q → ℝ) × (Fin p → ℝ)) →ₗ[ℝ] ((Fin 0 → ℝ) × (Fin p → ℝ)) :=
    { toFun := fun w ↦ (0, w.2)
      map_add' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      map_smul' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) rfl }
  let inrq : ((Fin 0 → ℝ) × (Fin p → ℝ)) →ₗ[ℝ] ((Fin q → ℝ) × (Fin p → ℝ)) :=
    { toFun := fun w ↦ (0, w.2)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let W₀ : Submodule ℝ ((Fin 0 → ℝ) × (Fin p → ℝ)) := P₁.subspace.map proj0
  let e : P₁.subspace ≃ₗ[ℝ] W₀ :=
    { toFun := fun w ↦ ⟨proj0 w.1, Submodule.mem_map_of_mem w.2⟩
      invFun := fun w ↦ ⟨inrq w.1, by
        obtain ⟨v, hvP, hveq⟩ := w.2
        have hv0 : v.1 = 0 := hP₁_fst ⟨v, hvP⟩
        have hveq2 : v.2 = w.1.2 := congrArg Prod.snd hveq
        have hvv : inrq w.1 = v := Prod.ext hv0.symm hveq2.symm
        rwa [hvv]⟩
      left_inv := fun w ↦ Subtype.ext (Prod.ext (hP₁_fst w).symm rfl)
      right_inv := fun w ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
      map_add' := fun _ _ ↦ Subtype.ext (proj0.map_add _ _)
      map_smul' := fun r _ ↦ Subtype.ext (proj0.map_smul r _) }
  let Q : OrientedPositiveGrassmannian (indefiniteForm p 0) :=
    { subspace := W₀
      isPositive := by
        refine ⟨e.finrank_eq.symm.trans P₁.isPositive.finrank_eq_two, ?_⟩
        rintro _ ⟨v, hvP, rfl⟩ hv0
        have hv_ne : v ≠ 0 := fun hv ↦ hv0 (by simp [proj0, hv])
        have hpos := P₁.isPositive.apply_pos hvP hv_ne
        have hv_fst : v.1 = 0 := hP₁_fst ⟨v, hvP⟩
        simpa [proj0, indefiniteForm_apply, hv_fst] using hpos
      orientation := P₁.orientation.map (Fin 2) e }
  refine ⟨Q, ?_⟩
  have hsub : (zeroSlopeSlice p q Q).subspace = P₁.subspace := by
    ext ⟨y, x⟩
    simp only [zeroSlopeSlice, Q, W₀, proj0]
    constructor
    · rintro ⟨_, ⟨v, hvP, rfl⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hv_fst : v.1 = 0 := hP₁_fst ⟨v, hvP⟩
      rwa [← hv_fst]
    · intro hvP
      have hv_fst : y = 0 := hP₁_fst ⟨(y, x), hvP⟩
      exact ⟨(0, x), ⟨(y, x), hvP, rfl⟩, Prod.ext hv_fst.symm rfl⟩
  refine OrientedPositiveGrassmannian.ext_of_orientation_map hsub ?_
  have hZ : (zeroSlopeSlice p q Q).orientation =
      P₁.orientation.map (Fin 2)
        (e.trans (Submodule.equivMapOfInjective inrq
          (fun _ _ h' ↦ Prod.ext (Subsingleton.elim _ _)
            (congrArg (fun w : (Fin q → ℝ) × (Fin p → ℝ) ↦ w.2) h'))
          W₀)) := by
    rw [← orientation_map_map P₁.orientation e]
    rfl
  refine (congrArg (Orientation.map (Fin 2)
    (LinearEquiv.ofEq ((zeroSlopeSlice p q) Q).subspace P₁.subspace hsub)) hZ).trans
    ((orientation_map_map P₁.orientation _ _).trans ?_)
  have hid : P₁.orientation.map (Fin 2) (LinearEquiv.refl ℝ P₁.subspace) = P₁.orientation := by
    induction P₁.orientation using Module.Ray.ind with | h α hα => rfl
  refine (congrArg
    (fun f : P₁.subspace ≃ₗ[ℝ] P₁.subspace ↦ P₁.orientation.map (Fin 2) f) ?_).trans hid
  ext w
  · exact congrFun (hP₁_fst w).symm _
  · rfl

end DiscAndRetraction

section CartanTypeIV

/-- The **Cartan Type~IV Lie ball** $\mathcal{D}_n \subset \mathbb{C}^n$ defined by
$\sum_{j=1}^n |z_j|^2 < 1$ and
$1 - 2\sum_{j=1}^n |z_j|^2 + \bigl|\sum_{j=1}^n z_j^2\bigr|^2 > 0$. -/
def cartanTypeIVBall (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | (∑ j : Fin n, ‖z.ofLp j‖ ^ 2 < 1) ∧
    0 < 1 - 2 * (∑ j : Fin n, ‖z.ofLp j‖ ^ 2) + ‖∑ j : Fin n, z.ofLp j ^ 2‖ ^ 2}

/-- The Cartan Type~IV Lie ball is contained in the open unit ball of
`EuclideanSpace ℂ (Fin n)`. -/
theorem cartanTypeIVBall_subset_ball (n : ℕ) :
    cartanTypeIVBall n ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right]
  have hsum : ‖z‖ ^ 2 = ∑ j : Fin n, ‖z.ofLp j‖ ^ 2 := EuclideanSpace.norm_sq_eq z
  have hlt : ‖z‖ ^ 2 < 1 := hsum ▸ hz.1
  nlinarith [norm_nonneg z]

/-- Forward chart map from $\mathrm{Bool} \times \mathcal{D}_n$ into
$\mathcal{Q}_{++}(\mathbb{R}^{n, 2})$. -/
def lebrunChartForward (n : ℕ) (s : Bool) (z : cartanTypeIVBall n) :
    PositiveNullLine (indefiniteForm 2 n) :=
  let S : ℂ := ∑ j : Fin n, z.1.ofLp j ^ 2
  let a₀ : ℂ := (1 + S) / 2
  let a₁ : ℂ := if s then (1 - S) / (2 * Complex.I) else (S - 1) / (2 * Complex.I)
  let x : (Fin n → ℝ) × (Fin 2 → ℝ) :=
    (fun j ↦ (z.1.ofLp j).re, ![a₀.re, a₁.re])
  let y : (Fin n → ℝ) × (Fin 2 → ℝ) :=
    (fun j ↦ (z.1.ofLp j).im, ![a₀.im, a₁.im])
  have ha_sq : a₀ ^ 2 + a₁ ^ 2 = S := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    by_cases hs : s
    · simp only [a₀, a₁, hs, ↓reduceIte]
      have h1 : ((1 - S) / (2 * Complex.I)) ^ 2 = -((1 - S) / 2) ^ 2 := by
        rw [div_pow, mul_pow, hI2]; ring
      rw [h1]
      ring
    · simp only [a₀, a₁, hs, Bool.false_eq_true, ↓reduceIte]
      have h1 : ((S - 1) / (2 * Complex.I)) ^ 2 = -((S - 1) / 2) ^ 2 := by
        rw [div_pow, mul_pow, hI2]; ring
      rw [h1]
      ring
  have ha_norm : ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 = (1 + ‖S‖ ^ 2) / 2 := by
    have hp : ‖a₀ + Complex.I * a₁‖ ^ 2 + ‖a₀ - Complex.I * a₁‖ ^ 2 =
        2 * (‖a₀‖ ^ 2 + ‖a₁‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    have hu : (a₀ + Complex.I * a₁ = 1 ∧ a₀ - Complex.I * a₁ = S) ∨
        (a₀ + Complex.I * a₁ = S ∧ a₀ - Complex.I * a₁ = 1) := by
      by_cases hs : s
      · left
        simp only [a₀, a₁, hs, ↓reduceIte]
        constructor <;> field_simp [Complex.I_ne_zero] <;> ring
      · right
        simp only [a₀, a₁, hs, Bool.false_eq_true, ↓reduceIte]
        constructor <;> field_simp [Complex.I_ne_zero] <;> ring
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, norm_one, one_pow] at hp
      linarith
    · rw [h1, h2, norm_one, one_pow] at hp
      linarith
  have hv : IsPositiveNullVector (indefiniteForm 2 n) (x, y) := by
    rw [(isPositiveNullVector_iff (isSymm_indefiniteForm 2 n))]
    have hre_sq : (a₀ ^ 2 + a₁ ^ 2).re = S.re := congrArg Complex.re ha_sq
    have him_sq : (a₀ ^ 2 + a₁ ^ 2).im = S.im := congrArg Complex.im ha_sq
    simp only [Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im, Complex.re_sum,
      Complex.im_sum, S] at hre_sq him_sq
    have h1 : indefiniteForm 2 n x x = indefiniteForm 2 n y y := by
      simp only [indefiniteForm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, x, y]
      rw [← sub_eq_zero]
      have hsub_sum :
          (-(∑ j : Fin n, (z.1.ofLp j).re * (z.1.ofLp j).re) + (a₀.re * a₀.re + a₁.re * a₁.re)) -
            (-(∑ j : Fin n, (z.1.ofLp j).im * (z.1.ofLp j).im) +
              (a₀.im * a₀.im + a₁.im * a₁.im)) =
          (a₀.re * a₀.re - a₀.im * a₀.im + (a₁.re * a₁.re - a₁.im * a₁.im)) -
            ∑ j : Fin n,
              ((z.1.ofLp j).re * (z.1.ofLp j).re - (z.1.ofLp j).im * (z.1.ofLp j).im) := by
        rw [Finset.sum_sub_distrib]
        ring
      rw [hsub_sum, hre_sq, sub_self]
    have h2 : indefiniteForm 2 n x y = 0 := by
      simp only [indefiniteForm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, x, y]
      have hadd_sum :
          -(∑ j : Fin n, (z.1.ofLp j).re * (z.1.ofLp j).im) + (a₀.re * a₀.im + a₁.re * a₁.im) =
          ((a₀.re * a₀.im + a₀.im * a₀.re + (a₁.re * a₁.im + a₁.im * a₁.re)) -
            ∑ j : Fin n,
              ((z.1.ofLp j).re * (z.1.ofLp j).im + (z.1.ofLp j).im * (z.1.ofLp j).re)) / 2 := by
        rw [Finset.sum_add_distrib]
        have hsymm : ∑ j : Fin n, (z.1.ofLp j).im * (z.1.ofLp j).re =
            ∑ j : Fin n, (z.1.ofLp j).re * (z.1.ofLp j).im :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hsymm]
        ring
      rw [hadd_sum, him_sq, sub_self, zero_div]
    have h3 : 0 < indefiniteForm 2 n x x + indefiniteForm 2 n y y := by
      have hz_norm : ∀ j : Fin n, (z.1.ofLp j).re ^ 2 + (z.1.ofLp j).im ^ 2 =
          ‖z.1.ofLp j‖ ^ 2 := fun j ↦ by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have ha₀_norm : a₀.re ^ 2 + a₀.im ^ 2 = ‖a₀‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have ha₁_norm : a₁.re ^ 2 + a₁.im ^ 2 = ‖a₁‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h2_cond := z.2.2
      simp only [indefiniteForm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, x, y]
      have hsum_z : ∑ j : Fin n, ((z.1.ofLp j).re * (z.1.ofLp j).re +
          (z.1.ofLp j).im * (z.1.ofLp j).im) = ∑ j : Fin n, ‖z.1.ofLp j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := hz_norm j
        linarith
      have hlin : -(∑ j : Fin n, (z.1.ofLp j).re * (z.1.ofLp j).re) +
          (a₀.re * a₀.re + a₁.re * a₁.re) +
          (-(∑ j : Fin n, (z.1.ofLp j).im * (z.1.ofLp j).im) +
            (a₀.im * a₀.im + a₁.im * a₁.im)) =
          ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 - ∑ j : Fin n, ‖z.1.ofLp j‖ ^ 2 := by
        have hcomb :
            -(∑ j : Fin n, (z.1.ofLp j).re * (z.1.ofLp j).re) +
              (a₀.re * a₀.re + a₁.re * a₁.re) +
              (-(∑ j : Fin n, (z.1.ofLp j).im * (z.1.ofLp j).im) +
                (a₀.im * a₀.im + a₁.im * a₁.im)) =
            (a₀.re ^ 2 + a₀.im ^ 2) + (a₁.re ^ 2 + a₁.im ^ 2) -
              ∑ j : Fin n, ((z.1.ofLp j).re * (z.1.ofLp j).re +
                (z.1.ofLp j).im * (z.1.ofLp j).im) := by
          rw [Finset.sum_add_distrib]
          ring
        rw [hcomb, hsum_z, ha₀_norm, ha₁_norm]
      rw [hlin, ha_norm]
      linarith
    exact ⟨h1, h2, h3⟩
  Quotient.mk _ ⟨(x, y), hv⟩

/-- Representative-level LeBrun inhomogeneous chart inverse sending a positive null vector to
its connected-component sign and Cartan Type~IV Lie-ball coordinates. -/
noncomputable def lebrunChartInverseRaw (n : ℕ)
    (v : {v // IsPositiveNullVector (indefiniteForm 2 n) v}) :
    Bool × cartanTypeIVBall n :=
  let zc : Fin n → ℂ := fun j ↦ ⟨v.1.1.1 j, v.1.2.1 j⟩
  let a₀ : ℂ := ⟨v.1.1.2 0, v.1.2.2 0⟩
  let a₁ : ℂ := ⟨v.1.1.2 1, v.1.2.2 1⟩
  let uPlus : ℂ := a₀ + Complex.I * a₁
  let uMinus : ℂ := a₀ - Complex.I * a₁
  have hv := (isPositiveNullVector_iff (isSymm_indefiniteForm 2 n)).mp v.2
  have ha_sq : a₀ ^ 2 + a₁ ^ 2 = ∑ j : Fin n, zc j ^ 2 := by
    apply Complex.ext
    · have h1 := hv.1
      simp only [indefiniteForm_apply, Fin.sum_univ_two] at h1
      simp only [Complex.add_re, sq, Complex.mul_re, Complex.re_sum, a₀, a₁, zc]
      rw [Finset.sum_sub_distrib]
      linarith
    · have h2 := hv.2.1
      simp only [indefiniteForm_apply, Fin.sum_univ_two] at h2
      simp only [Complex.add_im, sq, Complex.mul_im, Complex.im_sum, a₀, a₁, zc]
      rw [Finset.sum_add_distrib]
      have hsymm : ∑ j : Fin n, v.1.2.1 j * v.1.1.1 j =
          ∑ j : Fin n, v.1.1.1 j * v.1.2.1 j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hsymm]
      linarith
  have ha_norm : ∑ j : Fin n, ‖zc j‖ ^ 2 < ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 := by
    have h3 := hv.2.2
    simp only [indefiniteForm_apply, Fin.sum_univ_two] at h3
    have h1 : ∀ j, ‖zc j‖ ^ 2 = v.1.1.1 j * v.1.1.1 j + v.1.2.1 j * v.1.2.1 j := fun j ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have h2 : ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 =
        v.1.1.2 0 * v.1.1.2 0 + v.1.2.2 0 * v.1.2.2 0 +
          v.1.1.2 1 * v.1.1.2 1 + v.1.2.2 1 * v.1.2.2 1 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [a₀, a₁]; ring
    simp only [h1, h2, Finset.sum_add_distrib]
    linarith
  have hu_prod : uPlus * uMinus = ∑ j : Fin n, zc j ^ 2 := by
    have : uPlus * uMinus = a₀ ^ 2 + a₁ ^ 2 := by
      simp only [uPlus, uMinus]
      calc
        (a₀ + Complex.I * a₁) * (a₀ - Complex.I * a₁) = a₀ ^ 2 - Complex.I ^ 2 * a₁ ^ 2 := by
          ring
        _ = a₀ ^ 2 + a₁ ^ 2 := by rw [Complex.I_sq]; ring
    exact this.trans ha_sq
  have hu_norm : 2 * ∑ j : Fin n, ‖zc j‖ ^ 2 < ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 := by
    have hp : ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 = 2 * (‖a₀‖ ^ 2 + ‖a₁‖ ^ 2) := by
      simp only [uPlus, uMinus, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      ring
    linarith
  if huP : uPlus ≠ 0 ∧ ∑ j : Fin n, ‖zc j / uPlus‖ ^ 2 < 1 then
    let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ zc j / uPlus)
    have hz_mem : z ∈ cartanTypeIVBall n := by
      refine ⟨huP.2, ?_⟩
      have hS : ∑ j : Fin n, z.ofLp j ^ 2 = uMinus / uPlus := by
        have : ∑ j : Fin n, (zc j / uPlus) ^ 2 = (∑ j : Fin n, zc j ^ 2) / uPlus ^ 2 := by
          simp only [div_pow, ← Finset.sum_div]
        rw [this, ← hu_prod, sq, mul_div_mul_left _ _ huP.1]
      rw [hS]
      simp only [z, norm_div]
      have huP_norm_ne : ‖uPlus‖ ≠ 0 := norm_ne_zero_iff.mpr huP.1
      have huP_pos : 0 < ‖uPlus‖ ^ 2 := sq_pos_of_ne_zero huP_norm_ne
      have hsum_div : ∑ j : Fin n, (‖zc j‖ / ‖uPlus‖) ^ 2 =
          (∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uPlus‖ ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
      rw [hsum_div, div_pow]
      have hmul : (1 - 2 * ((∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uPlus‖ ^ 2) +
          ‖uMinus‖ ^ 2 / ‖uPlus‖ ^ 2) * ‖uPlus‖ ^ 2 =
          ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 - 2 * ∑ j : Fin n, ‖zc j‖ ^ 2 := by
        field_simp [huP_norm_ne]
        ring
      have hpos_prod : 0 < (1 - 2 * ((∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uPlus‖ ^ 2) +
          ‖uMinus‖ ^ 2 / ‖uPlus‖ ^ 2) * ‖uPlus‖ ^ 2 := by
        rw [hmul]; linarith
      exact pos_of_mul_pos_left hpos_prod huP_pos.le
    (true, ⟨z, hz_mem⟩)
  else
    have huM : uMinus ≠ 0 := by
      intro huM0
      have huP0 : uPlus ≠ 0 := by
        intro huP0'
        rw [huP0', huM0, norm_zero] at hu_norm
        have hnonneg : 0 ≤ ∑ j : Fin n, ‖zc j‖ ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        linarith
      have hlt1 : ∑ j : Fin n, ‖zc j / uPlus‖ ^ 2 < 1 := by
        rw [huM0, norm_zero] at hu_norm
        have huP_pos : 0 < ‖uPlus‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr huP0)
        have hdiv : ∑ j : Fin n, ‖zc j / uPlus‖ ^ 2 =
            (∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uPlus‖ ^ 2 := by
          simp only [norm_div, div_pow, ← Finset.sum_div]
        rw [hdiv, div_lt_one huP_pos]
        linarith
      exact huP ⟨huP0, hlt1⟩
    let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ zc j / uMinus)
    have hz_mem : z ∈ cartanTypeIVBall n := by
      have hS : ∑ j : Fin n, z.ofLp j ^ 2 = uPlus / uMinus := by
        have : ∑ j : Fin n, (zc j / uMinus) ^ 2 = (∑ j : Fin n, zc j ^ 2) / uMinus ^ 2 := by
          simp only [div_pow, ← Finset.sum_div]
        rw [this, ← hu_prod, sq, mul_comm uPlus uMinus, mul_div_mul_left _ _ huM]
      have huM_norm_ne : ‖uMinus‖ ≠ 0 := norm_ne_zero_iff.mpr huM
      have huM_pos : 0 < ‖uMinus‖ ^ 2 := sq_pos_of_ne_zero huM_norm_ne
      have h2nd : 0 < 1 - 2 * (∑ j : Fin n, ‖z.ofLp j‖ ^ 2) +
          ‖∑ j : Fin n, z.ofLp j ^ 2‖ ^ 2 := by
        rw [hS]
        simp only [z, norm_div]
        have hsum_div : ∑ j : Fin n, (‖zc j‖ / ‖uMinus‖) ^ 2 =
            (∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uMinus‖ ^ 2 := by
          simp only [div_pow, ← Finset.sum_div]
        rw [hsum_div, div_pow]
        have hmul : (1 - 2 * ((∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uMinus‖ ^ 2) +
            ‖uPlus‖ ^ 2 / ‖uMinus‖ ^ 2) * ‖uMinus‖ ^ 2 =
            ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 - 2 * ∑ j : Fin n, ‖zc j‖ ^ 2 := by
          field_simp [huM_norm_ne]
          ring
        have hpos_prod : 0 < (1 - 2 * ((∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uMinus‖ ^ 2) +
            ‖uPlus‖ ^ 2 / ‖uMinus‖ ^ 2) * ‖uMinus‖ ^ 2 := by
          rw [hmul]; linarith
        exact pos_of_mul_pos_left hpos_prod huM_pos.le
      have h1st : ∑ j : Fin n, ‖z.ofLp j‖ ^ 2 < 1 := by
        have htri : ‖∑ j : Fin n, z.ofLp j ^ 2‖ ≤ ∑ j : Fin n, ‖z.ofLp j‖ ^ 2 := by
          calc
            ‖∑ j : Fin n, z.ofLp j ^ 2‖ ≤ ∑ j : Fin n, ‖z.ofLp j ^ 2‖ := norm_sum_le _ _
            _ = ∑ j : Fin n, ‖z.ofLp j‖ ^ 2 := by simp [norm_pow]
        have hsq_le : ‖∑ j : Fin n, z.ofLp j ^ 2‖ ^ 2 ≤
            (∑ j : Fin n, ‖z.ofLp j‖ ^ 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]; exact htri)
        have hne1 : ∑ j : Fin n, ‖z.ofLp j‖ ^ 2 ≠ 1 := by
          intro heq1
          rw [heq1] at hsq_le h2nd
          linarith
        by_contra hge1
        push Not at hge1
        have hgt1 : 1 < ∑ j : Fin n, ‖z.ofLp j‖ ^ 2 := lt_of_le_of_ne hge1 (Ne.symm hne1)
        have hge_prod : ‖uMinus‖ ^ 2 ≤ ∑ j : Fin n, ‖zc j‖ ^ 2 := by
          have hdiv : ∑ j : Fin n, ‖z.ofLp j‖ ^ 2 =
              (∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uMinus‖ ^ 2 := by
            simp only [z, norm_div, div_pow, ← Finset.sum_div]
          rw [hdiv, one_lt_div huM_pos] at hgt1
          exact hgt1.le
        have hle_prod : ‖uPlus‖ ^ 2 ≤ ∑ j : Fin n, ‖zc j‖ ^ 2 := by
          by_cases huP0 : uPlus = 0
          · rw [huP0, norm_zero, zero_pow two_ne_zero]
            exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
          · have huP_pos : 0 < ‖uPlus‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr huP0)
            have hnot_lt : ¬ ∑ j : Fin n, ‖zc j / uPlus‖ ^ 2 < 1 :=
              fun hlt ↦ huP ⟨huP0, hlt⟩
            have hdiv : ∑ j : Fin n, ‖zc j / uPlus‖ ^ 2 =
                (∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uPlus‖ ^ 2 := by
              simp only [norm_div, div_pow, ← Finset.sum_div]
            rw [hdiv, not_lt, one_le_div huP_pos] at hnot_lt
            exact hnot_lt
        linarith
      exact ⟨h1st, h2nd⟩
    (false, ⟨z, hz_mem⟩)

/-- `lebrunChartInverseRaw` is invariant under nonzero complex scalar multiplication of positive
null vectors. -/
theorem lebrunChartInverseRaw_sound (n : ℕ)
    (v₁ v₂ : {v // IsPositiveNullVector (indefiniteForm 2 n) v})
    (hrel : positiveNullVectorSetoid (indefiniteForm 2 n) v₁ v₂) :
    lebrunChartInverseRaw n v₁ = lebrunChartInverseRaw n v₂ := by
  rcases hrel with ⟨w, hw⟩
  have hw' : complexSmul (w : ℂ) v₁.1 = v₂.1 := hw
  have hz_eq : ∀ j : Fin n,
      (⟨v₂.1.1.1 j, v₂.1.2.1 j⟩ : ℂ) = (w : ℂ) * ⟨v₁.1.1.1 j, v₁.1.2.1 j⟩ := by
    intro j
    rw [← hw']
    apply Complex.ext <;> simp [complexSmul, Complex.mul_re, Complex.mul_im]; ring
  have ha0_eq : (⟨v₂.1.1.2 0, v₂.1.2.2 0⟩ : ℂ) = (w : ℂ) * ⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ := by
    rw [← hw']
    apply Complex.ext <;> simp [complexSmul, Complex.mul_re, Complex.mul_im]; ring
  have ha1_eq : (⟨v₂.1.1.2 1, v₂.1.2.2 1⟩ : ℂ) = (w : ℂ) * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩ := by
    rw [← hw']
    apply Complex.ext <;> simp [complexSmul, Complex.mul_re, Complex.mul_im]; ring
  have huP_eq : (⟨v₂.1.1.2 0, v₂.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₂.1.1.2 1, v₂.1.2.2 1⟩ =
      (w : ℂ) * ((⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩) := by
    rw [ha0_eq, ha1_eq]; ring
  have huM_eq : (⟨v₂.1.1.2 0, v₂.1.2.2 0⟩ : ℂ) - Complex.I * ⟨v₂.1.1.2 1, v₂.1.2.2 1⟩ =
      (w : ℂ) * ((⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) - Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩) := by
    rw [ha0_eq, ha1_eq]; ring
  have hratioP : ∀ j : Fin n,
      (⟨v₂.1.1.1 j, v₂.1.2.1 j⟩ : ℂ) /
        ((⟨v₂.1.1.2 0, v₂.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₂.1.1.2 1, v₂.1.2.2 1⟩) =
      (⟨v₁.1.1.1 j, v₁.1.2.1 j⟩ : ℂ) /
        ((⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩) := by
    intro j
    rw [hz_eq j, huP_eq, mul_div_mul_left _ _ w.ne_zero]
  have hratioM : ∀ j : Fin n,
      (⟨v₂.1.1.1 j, v₂.1.2.1 j⟩ : ℂ) /
        ((⟨v₂.1.1.2 0, v₂.1.2.2 0⟩ : ℂ) - Complex.I * ⟨v₂.1.1.2 1, v₂.1.2.2 1⟩) =
      (⟨v₁.1.1.1 j, v₁.1.2.1 j⟩ : ℂ) /
        ((⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) - Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩) := by
    intro j
    rw [hz_eq j, huM_eq, mul_div_mul_left _ _ w.ne_zero]
  have hiff : ((⟨v₂.1.1.2 0, v₂.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₂.1.1.2 1, v₂.1.2.2 1⟩ ≠ 0 ∧
      ∑ j : Fin n, ‖(⟨v₂.1.1.1 j, v₂.1.2.1 j⟩ : ℂ) /
        ((⟨v₂.1.1.2 0, v₂.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₂.1.1.2 1, v₂.1.2.2 1⟩)‖ ^ 2 < 1) ↔
      ((⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩ ≠ 0 ∧
      ∑ j : Fin n, ‖(⟨v₁.1.1.1 j, v₁.1.2.1 j⟩ : ℂ) /
        ((⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩)‖ ^ 2 < 1) := by
    simp only [huP_eq, mul_ne_zero_iff, w.ne_zero, ne_eq, not_false_eq_true, true_and]
    refine and_congr_right fun _ ↦ ?_
    have hsum_eq : ∑ j : Fin n, ‖(⟨v₂.1.1.1 j, v₂.1.2.1 j⟩ : ℂ) /
        ((w : ℂ) * ((⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) +
          Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩))‖ ^ 2 =
        ∑ j : Fin n, ‖(⟨v₁.1.1.1 j, v₁.1.2.1 j⟩ : ℂ) /
          ((⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hr := hratioP j
      rw [huP_eq] at hr
      rw [hr]
    rw [hsum_eq]
  dsimp only [lebrunChartInverseRaw]
  by_cases hcond : (⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩ ≠ 0 ∧
      ∑ j : Fin n, ‖(⟨v₁.1.1.1 j, v₁.1.2.1 j⟩ : ℂ) /
        ((⟨v₁.1.1.2 0, v₁.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v₁.1.1.2 1, v₁.1.2.2 1⟩)‖ ^ 2 < 1
  · have hcond2 := hiff.mpr hcond
    rw [dite_eq_left hcond, dite_eq_left hcond2]
    refine Prod.ext rfl (Subtype.ext ?_)
    ext j
    exact (hratioP j).symm
  · have hcond2 : ¬ _ := fun h ↦ hcond (hiff.mp h)
    rw [dite_eq_right hcond, dite_eq_right hcond2]
    refine Prod.ext rfl (Subtype.ext ?_)
    ext j
    exact (hratioM j).symm

/-- Quotient-descended LeBrun inhomogeneous chart inverse from $\mathcal{Q}_{++}(\mathbb{R}^{n, 2})$
to `Bool × cartanTypeIVBall n`. -/
noncomputable def lebrunChartInverse (n : ℕ) :
    PositiveNullLine (indefiniteForm 2 n) → Bool × cartanTypeIVBall n :=
  @Quotient.lift _ _ (positiveNullVectorSetoid (indefiniteForm 2 n))
    (lebrunChartInverseRaw n) (lebrunChartInverseRaw_sound n)

/-- **LeBrun Inhomogeneous Chart Bijection**: `Bool × cartanTypeIVBall n` is in canonical
bijection with the positive null-line space $\mathcal{Q}_{++}(\mathbb{R}^{n, 2})$. -/
def lebrunCartanEquiv (n : ℕ) :
    Bool × cartanTypeIVBall n ≃
      PositiveNullLine (indefiniteForm 2 n) where
  toFun p := lebrunChartForward n p.1 p.2
  invFun := lebrunChartInverse n
  left_inv p := by
    rcases p with ⟨s, z⟩
    simp only [lebrunChartInverse, lebrunChartForward, Quotient.lift_mk]
    unfold lebrunChartInverseRaw
    by_cases hs : s
    · subst hs
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
      have huP : ((1 + ∑ j : Fin n, z.1.ofLp j ^ 2) / 2 : ℂ) +
          Complex.I * ((1 - ∑ j : Fin n, z.1.ofLp j ^ 2) / (2 * Complex.I)) = 1 := by
        field_simp [Complex.I_ne_zero]; ring
      have hcond : ((1 + ∑ j : Fin n, z.1.ofLp j ^ 2) / 2 : ℂ) +
          Complex.I * ((1 - ∑ j : Fin n, z.1.ofLp j ^ 2) / (2 * Complex.I)) ≠ 0 ∧
          ∑ j : Fin n, ‖z.1.ofLp j / (((1 + ∑ j : Fin n, z.1.ofLp j ^ 2) / 2 : ℂ) +
            Complex.I * ((1 - ∑ j : Fin n, z.1.ofLp j ^ 2) / (2 * Complex.I)))‖ ^ 2 < 1 := by
        simp only [huP]
        simpa using z.2.1
      rw [dite_eq_left hcond]
      refine Prod.ext rfl (Subtype.ext ?_)
      ext j
      simp only [huP]; simp
    · have hs' : s = false := Bool.eq_false_iff.mpr hs
      subst hs'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte]
      have huP : ((1 + ∑ j : Fin n, z.1.ofLp j ^ 2) / 2 : ℂ) +
          Complex.I * ((∑ j : Fin n, z.1.ofLp j ^ 2 - 1) / (2 * Complex.I)) =
          ∑ j : Fin n, z.1.ofLp j ^ 2 := by
        field_simp [Complex.I_ne_zero]; ring
      have huM : ((1 + ∑ j : Fin n, z.1.ofLp j ^ 2) / 2 : ℂ) -
          Complex.I * ((∑ j : Fin n, z.1.ofLp j ^ 2 - 1) / (2 * Complex.I)) = 1 := by
        field_simp [Complex.I_ne_zero]; ring
      have hcond : ¬ (((1 + ∑ j : Fin n, z.1.ofLp j ^ 2) / 2 : ℂ) +
          Complex.I * ((∑ j : Fin n, z.1.ofLp j ^ 2 - 1) / (2 * Complex.I)) ≠ 0 ∧
          ∑ j : Fin n, ‖z.1.ofLp j / (((1 + ∑ j : Fin n, z.1.ofLp j ^ 2) / 2 : ℂ) +
            Complex.I * ((∑ j : Fin n, z.1.ofLp j ^ 2 - 1) / (2 * Complex.I)))‖ ^ 2 < 1) := by
        rintro ⟨hSne, hlt⟩
        simp only [huP] at hSne hlt
        set S : ℂ := ∑ j : Fin n, z.1.ofLp j ^ 2
        have hdiv : ∑ j : Fin n, ‖z.1.ofLp j / S‖ ^ 2 =
            (∑ j : Fin n, ‖z.1.ofLp j‖ ^ 2) / ‖S‖ ^ 2 := by
          simp only [norm_div, div_pow, ← Finset.sum_div]
        have hS_pos : 0 < ‖S‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hSne)
        rw [hdiv, div_lt_one hS_pos] at hlt
        have htri : ‖S‖ ≤ ∑ j : Fin n, ‖z.1.ofLp j‖ ^ 2 := by
          calc
            ‖S‖ ≤ ∑ j : Fin n, ‖z.1.ofLp j ^ 2‖ := norm_sum_le _ _
            _ = ∑ j : Fin n, ‖z.1.ofLp j‖ ^ 2 := by simp [norm_pow]
        have hsq : ‖S‖ ^ 2 ≤ (∑ j : Fin n, ‖z.1.ofLp j‖ ^ 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]; exact htri)
        have h1 := z.2.1
        nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg ‖z.1.ofLp j‖]
      rw [dite_eq_right hcond]
      refine Prod.ext rfl (Subtype.ext ?_)
      ext j
      simp only [huM]; simp
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h v =>
      dsimp only [lebrunChartInverse]
      rw [Quotient.lift_mk]
      apply Quotient.sound
      unfold lebrunChartInverseRaw
      let zc : Fin n → ℂ := fun j ↦ ⟨v.1.1.1 j, v.1.2.1 j⟩
      let a₀ : ℂ := ⟨v.1.1.2 0, v.1.2.2 0⟩
      let a₁ : ℂ := ⟨v.1.1.2 1, v.1.2.2 1⟩
      let uPlus : ℂ := a₀ + Complex.I * a₁
      let uMinus : ℂ := a₀ - Complex.I * a₁
      have hv := (isPositiveNullVector_iff (isSymm_indefiniteForm 2 n)).mp v.2
      have ha_sq : a₀ ^ 2 + a₁ ^ 2 = ∑ j : Fin n, zc j ^ 2 := by
        apply Complex.ext
        · have h1 := hv.1
          simp only [indefiniteForm_apply, Fin.sum_univ_two] at h1
          simp only [Complex.add_re, sq, Complex.mul_re, Complex.re_sum, a₀, a₁, zc]
          rw [Finset.sum_sub_distrib]
          linarith
        · have h2 := hv.2.1
          simp only [indefiniteForm_apply, Fin.sum_univ_two] at h2
          simp only [Complex.add_im, sq, Complex.mul_im, Complex.im_sum, a₀, a₁, zc]
          rw [Finset.sum_add_distrib]
          have hsymm : ∑ j : Fin n, v.1.2.1 j * v.1.1.1 j =
              ∑ j : Fin n, v.1.1.1 j * v.1.2.1 j :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [hsymm]
          linarith
      have hu_prod : uPlus * uMinus = ∑ j : Fin n, zc j ^ 2 := by
        have : uPlus * uMinus = a₀ ^ 2 + a₁ ^ 2 := by
          simp only [uPlus, uMinus]
          calc
            (a₀ + Complex.I * a₁) * (a₀ - Complex.I * a₁) = a₀ ^ 2 - Complex.I ^ 2 * a₁ ^ 2 := by
              ring
            _ = a₀ ^ 2 + a₁ ^ 2 := by rw [Complex.I_sq]; ring
        exact this.trans ha_sq
      by_cases hcond : (⟨v.1.1.2 0, v.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v.1.1.2 1, v.1.2.2 1⟩ ≠ 0 ∧
          ∑ j : Fin n, ‖(⟨v.1.1.1 j, v.1.2.1 j⟩ : ℂ) /
            ((⟨v.1.1.2 0, v.1.2.2 0⟩ : ℂ) + Complex.I * ⟨v.1.1.2 1, v.1.2.2 1⟩)‖ ^ 2 < 1
      · rw [dite_eq_left hcond]
        dsimp only [lebrunChartForward]
        refine ⟨Units.mk0 uPlus hcond.1, ?_⟩
        have hS : ∑ j : Fin n, (zc j / uPlus) ^ 2 = uMinus / uPlus := by
          simp only [div_pow, ← Finset.sum_div]
          rw [← hu_prod, sq, mul_div_mul_left _ _ hcond.1]
        have ha0_eq : uPlus * ((1 + uMinus / uPlus) / 2) = a₀ := by
          have : uPlus * (1 + uMinus / uPlus) = uPlus + uMinus := by
            rw [mul_add, mul_one, mul_div_cancel₀ _ hcond.1]
          have hsum : uPlus + uMinus = 2 * a₀ := by simp only [uPlus, uMinus]; ring
          calc
            uPlus * ((1 + uMinus / uPlus) / 2) = (uPlus * (1 + uMinus / uPlus)) / 2 := by ring
            _ = (2 * a₀) / 2 := by rw [this, hsum]
            _ = a₀ := by ring
        have ha1_eq : uPlus * ((1 - uMinus / uPlus) / (2 * Complex.I)) = a₁ := by
          have : uPlus * (1 - uMinus / uPlus) = uPlus - uMinus := by
            rw [mul_sub, mul_one, mul_div_cancel₀ _ hcond.1]
          have hdiff : uPlus - uMinus = 2 * Complex.I * a₁ := by simp only [uPlus, uMinus]; ring
          calc
            uPlus * ((1 - uMinus / uPlus) / (2 * Complex.I)) =
                (uPlus * (1 - uMinus / uPlus)) / (2 * Complex.I) := by ring
            _ = (2 * Complex.I * a₁) / (2 * Complex.I) := by rw [this, hdiff]
            _ = a₁ := mul_div_cancel_left₀ a₁ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        apply Prod.ext
        · apply Prod.ext
          · ext j
            have hj := congrArg Complex.re (mul_div_cancel₀ (zc j) hcond.1)
            simpa [complexSmul, Complex.mul_re, zc, uPlus] using hj
          · ext j
            fin_cases j
            · have h0 := congrArg Complex.re ha0_eq
              simp [hS, complexSmul, Complex.mul_re, zc, a₀, a₁, uPlus] at h0 ⊢
              linarith
            · have h1 := congrArg Complex.re ha1_eq
              simp [hS, complexSmul, Complex.mul_re, zc, a₀, a₁, uPlus] at h1 ⊢
              linarith
        · apply Prod.ext
          · ext j
            have hj := congrArg Complex.im (mul_div_cancel₀ (zc j) hcond.1)
            simp [complexSmul, Complex.mul_im, zc, uPlus] at hj ⊢
            linarith
          · ext j
            fin_cases j
            · have h0 := congrArg Complex.im ha0_eq
              simp [hS, complexSmul, Complex.mul_im, zc, a₀, a₁, uPlus] at h0 ⊢
              linarith
            · have h1 := congrArg Complex.im ha1_eq
              simp [hS, complexSmul, Complex.mul_im, zc, a₀, a₁, uPlus] at h1 ⊢
              linarith
      · rw [dite_eq_right hcond]
        dsimp only [lebrunChartForward]
        have huM : uMinus ≠ 0 := by
          intro huM0
          have ha_norm : ∑ j : Fin n, ‖zc j‖ ^ 2 < ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 := by
            have h3 := hv.2.2
            simp only [indefiniteForm_apply, Fin.sum_univ_two] at h3
            have h1 : ∀ j, ‖zc j‖ ^ 2 = v.1.1.1 j * v.1.1.1 j + v.1.2.1 j * v.1.2.1 j := fun j ↦ by
              rw [Complex.sq_norm, Complex.normSq_apply]
            have h2 : ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 =
                v.1.1.2 0 * v.1.1.2 0 + v.1.2.2 0 * v.1.2.2 0 +
                  v.1.1.2 1 * v.1.1.2 1 + v.1.2.2 1 * v.1.2.2 1 := by
              rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
              simp [a₀, a₁]; ring
            simp only [h1, h2, Finset.sum_add_distrib]; linarith
          have hu_norm : 2 * ∑ j : Fin n, ‖zc j‖ ^ 2 < ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 := by
            have hp : ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 = 2 * (‖a₀‖ ^ 2 + ‖a₁‖ ^ 2) := by
              simp only [uPlus, uMinus, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
                Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
                Complex.I_re, Complex.I_im]
              ring
            linarith
          rw [huM0, norm_zero] at hu_norm
          have huP0 : uPlus ≠ 0 := by
            intro huP0'
            rw [huP0', norm_zero] at hu_norm
            have hnonneg : 0 ≤ ∑ j : Fin n, ‖zc j‖ ^ 2 :=
              Finset.sum_nonneg fun j _ ↦ sq_nonneg _
            linarith
          have huP_pos : 0 < ‖uPlus‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr huP0)
          have hlt1 : ∑ j : Fin n, ‖zc j / uPlus‖ ^ 2 < 1 := by
            have hdiv : ∑ j : Fin n, ‖zc j / uPlus‖ ^ 2 =
                (∑ j : Fin n, ‖zc j‖ ^ 2) / ‖uPlus‖ ^ 2 := by
              simp only [norm_div, div_pow, ← Finset.sum_div]
            rw [hdiv, div_lt_one huP_pos]; linarith
          exact hcond ⟨huP0, hlt1⟩
        refine ⟨Units.mk0 uMinus huM, ?_⟩
        have hS : ∑ j : Fin n, (zc j / uMinus) ^ 2 = uPlus / uMinus := by
          simp only [div_pow, ← Finset.sum_div]
          rw [← hu_prod, sq, mul_comm uPlus uMinus, mul_div_mul_left _ _ huM]
        have ha0_eq : uMinus * ((1 + uPlus / uMinus) / 2) = a₀ := by
          have : uMinus * (1 + uPlus / uMinus) = uMinus + uPlus := by
            rw [mul_add, mul_one, mul_div_cancel₀ _ huM]
          have hsum : uMinus + uPlus = 2 * a₀ := by simp only [uPlus, uMinus]; ring
          calc
            uMinus * ((1 + uPlus / uMinus) / 2) = (uMinus * (1 + uPlus / uMinus)) / 2 := by ring
            _ = (2 * a₀) / 2 := by rw [this, hsum]
            _ = a₀ := by ring
        have ha1_eq : uMinus * ((uPlus / uMinus - 1) / (2 * Complex.I)) = a₁ := by
          have : uMinus * (uPlus / uMinus - 1) = uPlus - uMinus := by
            rw [mul_sub, mul_one, mul_div_cancel₀ _ huM]
          have hdiff : uPlus - uMinus = 2 * Complex.I * a₁ := by simp only [uPlus, uMinus]; ring
          calc
            uMinus * ((uPlus / uMinus - 1) / (2 * Complex.I)) =
                (uMinus * (uPlus / uMinus - 1)) / (2 * Complex.I) := by ring
            _ = (2 * Complex.I * a₁) / (2 * Complex.I) := by rw [this, hdiff]
            _ = a₁ := mul_div_cancel_left₀ a₁ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        apply Prod.ext
        · apply Prod.ext
          · ext j
            have hj := congrArg Complex.re (mul_div_cancel₀ (zc j) huM)
            simpa [complexSmul, Complex.mul_re, zc, uMinus] using hj
          · ext j
            fin_cases j
            · have h0 := congrArg Complex.re ha0_eq
              simp [hS, complexSmul, Complex.mul_re, zc, a₀, a₁, uMinus] at h0 ⊢
              linarith
            · have h1 := congrArg Complex.re ha1_eq
              simp [hS, complexSmul, Complex.mul_re, zc, a₀, a₁, uMinus] at h1 ⊢
              linarith
        · apply Prod.ext
          · ext j
            have hj := congrArg Complex.im (mul_div_cancel₀ (zc j) huM)
            simp [complexSmul, Complex.mul_im, zc, uMinus] at hj ⊢
            linarith
          · ext j
            fin_cases j
            · have h0 := congrArg Complex.im ha0_eq
              simp [hS, complexSmul, Complex.mul_im, zc, a₀, a₁, uMinus] at h0 ⊢
              linarith
            · have h1 := congrArg Complex.im ha1_eq
              simp [hS, complexSmul, Complex.mul_im, zc, a₀, a₁, uMinus] at h1 ⊢
              linarith

/-- **Stein / Bounded-Domain Obstruction on Cartan Type~IV Ball**: any nonempty compact complex
manifold immersing holomorphically into `EuclideanSpace ℂ (Fin n)` (and hence into
`cartanTypeIVBall n`) has complex dimension `0` (`Subsingleton E`). -/
theorem subsingleton_of_compact_holomorphic_immersion_into_cartanBall
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [Nonempty M]
    {n : ℕ} {i : M → EuclideanSpace ℂ (Fin n)}
    (hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 2 i)
    (hinj : ∀ x : M,
      Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) i x)) :
    Subsingleton E :=
  SiegelGeometry.subsingleton_of_compact_holomorphic_immersion_into_innerProduct hi hinj

end CartanTypeIV

end PseudoEuclidean
