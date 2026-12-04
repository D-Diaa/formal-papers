/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.HyperbolicQuadric
public import Mathlib.LinearAlgebra.Orientation

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Oriented Positive Two-Plane Grassmannians and LeBrun's Null-Line Correspondence

For a real vector space $V$ equipped with a symmetric bilinear form
$B \colon V \times V \to \mathbb{R}$, this module develops the oriented positive two-plane
Grassmannian `PseudoEuclidean.OrientedPositiveGrassmannian B` ($\mathrm{Gr}_{++}(V, B)$), its
orientation-reversal involution and unoriented quotient `PseudoEuclidean.PositiveGrassmannian B`,
orthogonal hyperplane slices `PseudoEuclidean.orthSlice`, LeBrun's canonical bijection
`PseudoEuclidean.OrientedPositiveGrassmannian.lebrunEquiv` onto the projective locus
`PseudoEuclidean.PositiveNullLine B` of positive null-lines in $V \otimes_{\mathbb{R}} \mathbb{C}$,
and the canonical linear complex structure on $\mathrm{Hom}_{\mathbb{R}}(W, U)$ induced by the
$+90^\circ$ oriented rotation on a positive two-plane $W$.

## Main declarations

- `PseudoEuclidean.IsPositiveTwoPlane`, `PseudoEuclidean.isPositiveTwoPlane_def`,
  `PseudoEuclidean.isPositiveTwoPlane_iff`, `PseudoEuclidean.IsPositiveTwoPlane.finrank_eq_two`,
  `PseudoEuclidean.IsPositiveTwoPlane.apply_pos`,
  `PseudoEuclidean.IsPositiveTwoPlane.disjoint_orthogonal`,
  `PseudoEuclidean.IsPositiveTwoPlane.isCompl_orthogonal`:
  predicate for two-dimensional subspaces $W \le V$ on which $B$ restricts to a positive definite
  inner product, together with orthogonality splitting $V = W \oplus W^\perp$.
- `PseudoEuclidean.OrientedPositiveGrassmannian`,
  `PseudoEuclidean.OrientedPositiveGrassmannian.orientReverse`,
  `PseudoEuclidean.OrientedPositiveGrassmannian.orientReverse_involutive`,
  `PseudoEuclidean.OrientedPositiveGrassmannian.orientReverse_ne_self`,
  `PseudoEuclidean.PositiveGrassmannian`, `PseudoEuclidean.toPositiveGrassmannian`,
  `PseudoEuclidean.toPositiveGrassmannian_eq_iff`:
  the oriented positive two-plane Grassmannian $\mathrm{Gr}_{++}(V, B)$, its fixed-point-free
  orientation-reversal involution, and the unoriented quotient
  $\mathrm{Gr}_{++}^{\mathrm{un}}(V, B)$.
- `PseudoEuclidean.orthSubmodule`, `PseudoEuclidean.orthSlice`,
  `PseudoEuclidean.mem_range_orthSlice_iff`:
  orthogonal slice embedding $\mathrm{Gr}_{++}(u^\perp, B|_{u^\perp}) \hookrightarrow
  \mathrm{Gr}_{++}(V, B)$ and its characterization via orthogonality to $u$.
- `PseudoEuclidean.complexBilin`, `PseudoEuclidean.IsPositiveNullVector`,
  `PseudoEuclidean.isPositiveNullVector_iff`, `PseudoEuclidean.PositiveNullLine`,
  `PseudoEuclidean.OrientedPositiveGrassmannian.lebrunEquiv`,
  `PseudoEuclidean.OrientedPositiveGrassmannian.lebrunEquiv_orientReverse`:
  complexified bilinear pairing on $V \times V \cong V \otimes_{\mathbb{R}} \mathbb{C}$, positive
  null-vectors and positive null-lines, and LeBrun's bijection
  $\mathrm{Gr}_{++}(V, B) \simeq \mathcal{Q}_{++}(V, B)$ intertwining orientation reversal with
  complex conjugation.
- `PseudoEuclidean.IsPositiveTwoPlane.exists_orthonormalBasis`,
  `PseudoEuclidean.OrientedPositiveGrassmannian.exists_pos_orthonormalBasis`,
  `PseudoEuclidean.orientedRotation`, `PseudoEuclidean.orientedRotation_comp_self`,
  `PseudoEuclidean.tangentComplexStructure`,
  `PseudoEuclidean.tangentComplexStructure_apply_apply`:
  existence of positively oriented $B$-orthonormal bases, the $+90^\circ$ oriented rotation
  $J_W \in \mathrm{End}_{\mathbb{R}}(W)$ with $J_W^2 = -\mathrm{id}_W$, and the canonical linear
  complex structure $\varphi \mapsto \varphi \circ J_W$ on $\mathrm{Hom}_{\mathbb{R}}(W, U)$.
-/

@[expose] public section

noncomputable section

open Module
open scoped Real

namespace PseudoEuclidean

section PositiveTwoPlane

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subspace `W ≤ V` is a `B`-positive two-plane if `finrank ℝ W = 2` and `B x x > 0` for
every nonzero `x ∈ W`. -/
def IsPositiveTwoPlane (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) : Prop :=
  Module.finrank ℝ W = 2 ∧ ∀ x ∈ W, x ≠ 0 → 0 < B x x

/-- Unfolding identity for `PseudoEuclidean.IsPositiveTwoPlane`. -/
theorem isPositiveTwoPlane_def (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) :
    IsPositiveTwoPlane B W = (Module.finrank ℝ W = 2 ∧ ∀ x ∈ W, x ≠ 0 → 0 < B x x) :=
  rfl

/-- Characterization of `PseudoEuclidean.IsPositiveTwoPlane`. -/
@[simp, grind =]
theorem isPositiveTwoPlane_iff {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} :
    IsPositiveTwoPlane B W ↔ Module.finrank ℝ W = 2 ∧ ∀ x ∈ W, x ≠ 0 → 0 < B x x :=
  Iff.rfl

theorem IsPositiveTwoPlane.finrank_eq_two {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}
    (hW : IsPositiveTwoPlane B W) : Module.finrank ℝ W = 2 :=
  hW.1

theorem IsPositiveTwoPlane.apply_pos {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}
    (hW : IsPositiveTwoPlane B W) {x : V} (hxW : x ∈ W) (hx : x ≠ 0) : 0 < B x x :=
  hW.2 x hxW hx

/-- A `B`-positive two-plane meets its `B`-orthogonal complement trivially. -/
theorem IsPositiveTwoPlane.disjoint_orthogonal {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}
    (hW : IsPositiveTwoPlane B W) : Disjoint W (B.orthogonal W) := by
  rw [Submodule.disjoint_def]
  intro x hxW hxO
  by_contra hx0
  have hpos := hW.apply_pos hxW hx0
  have hzero : B x x = 0 := hxO x hxW
  linarith

/-- On a finite-dimensional real space with a non-degenerate symmetric bilinear form `B`, a
`B`-positive two-plane `W` and its orthogonal complement `B.orthogonal W` are complementary. -/
theorem IsPositiveTwoPlane.isCompl_orthogonal [FiniteDimensional ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {W : Submodule ℝ V} (hW : IsPositiveTwoPlane B W) :
    IsCompl W (B.orthogonal W) := by
  have hdisj := hW.disjoint_orthogonal
  refine ⟨hdisj, ?_⟩
  have hsum := B.finrank_add_finrank_orthogonal hB.isRefl W
  have htop : W ⊓ B.orthogonal ⊤ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨_, hx⟩
    exact hnd.2 x fun y ↦ hx y Submodule.mem_top
  rw [htop, finrank_bot, add_zero] at hsum
  have hle := Submodule.finrank_sup_add_finrank_inf_eq W (B.orthogonal W)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hle
  exact codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq (by linarith))

/-- Existence of a `B`-orthonormal basis `(e₀, e₁)` of a `B`-positive two-plane `W`. -/
theorem IsPositiveTwoPlane.exists_orthonormalBasis {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {W : Submodule ℝ V} (hW : IsPositiveTwoPlane B W) :
    ∃ b : Basis (Fin 2) ℝ W,
      B (b 0) (b 0) = 1 ∧ B (b 1) (b 1) = 1 ∧ B (b 0) (b 1) = 0 := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ hW.finrank_eq_two
  let b₀ : Basis (Fin 2) ℝ W := Module.finBasisOfFinrankEq ℝ W hW.finrank_eq_two
  have hv₀_ne : (b₀ 0 : V) ≠ 0 := by
    intro h
    exact b₀.ne_zero 0 (Subtype.ext h)
  have hv₀_pos : 0 < B (b₀ 0) (b₀ 0) := hW.apply_pos (b₀ 0).2 hv₀_ne
  let c₀ : ℝ := (Real.sqrt (B (b₀ 0) (b₀ 0)))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (Real.sqrt_pos.mpr hv₀_pos)
  let e₀ : W := c₀ • b₀ 0
  have he₀_norm : B e₀ e₀ = 1 := by
    have hsq : Real.sqrt (B (b₀ 0) (b₀ 0)) ^ 2 = B (b₀ 0) (b₀ 0) :=
      Real.sq_sqrt hv₀_pos.le
    simp only [e₀, c₀, Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc
      (Real.sqrt (B (b₀ 0) (b₀ 0)))⁻¹ * ((Real.sqrt (B (b₀ 0) (b₀ 0)))⁻¹ * B (b₀ 0) (b₀ 0)) =
          ((Real.sqrt (B (b₀ 0) (b₀ 0)))⁻¹) ^ 2 * (Real.sqrt (B (b₀ 0) (b₀ 0)) ^ 2) := by
        rw [hsq]; ring
      _ = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (Real.sqrt_pos.mpr hv₀_pos).ne')]
  let w₁ : W := b₀ 1 - B e₀ (b₀ 1) • e₀
  have hw₁_ne : w₁ ≠ 0 := by
    intro h
    have hdep : b₀ 1 = (B e₀ (b₀ 1) * c₀) • b₀ 0 := by
      have h1 : b₀ 1 = B e₀ (b₀ 1) • e₀ := sub_eq_zero.mp h
      calc
        b₀ 1 = B e₀ (b₀ 1) • e₀ := h1
        _ = (B e₀ (b₀ 1) * c₀) • b₀ 0 := smul_smul _ _ _
    have hli := Fintype.linearIndependent_iff.mp b₀.linearIndependent ![B e₀ (b₀ 1) * c₀, -1] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul, ← hdep,
        add_neg_cancel])
    have h10 := hli 1
    simp at h10
  have hw₁_coe_ne : (w₁ : V) ≠ 0 := fun h ↦ hw₁_ne (Subtype.ext h)
  have hw₁_pos : 0 < B w₁ w₁ := hW.apply_pos w₁.2 hw₁_coe_ne
  let c₁ : ℝ := (Real.sqrt (B w₁ w₁))⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (Real.sqrt_pos.mpr hw₁_pos)
  let e₁ : W := c₁ • w₁
  have he₁_norm : B e₁ e₁ = 1 := by
    have hsq : Real.sqrt (B w₁ w₁) ^ 2 = B w₁ w₁ := Real.sq_sqrt hw₁_pos.le
    simp only [e₁, c₁, Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc
      (Real.sqrt (B w₁ w₁))⁻¹ * ((Real.sqrt (B w₁ w₁))⁻¹ * B w₁ w₁) =
          ((Real.sqrt (B w₁ w₁)))⁻¹ ^ 2 * (Real.sqrt (B w₁ w₁) ^ 2) := by
        rw [hsq]; ring
      _ = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (Real.sqrt_pos.mpr hw₁_pos).ne')]
  have he₀_e₁ : B e₀ e₁ = 0 := by
    simp only [e₁, w₁, Submodule.coe_smul, Submodule.coe_sub, LinearMap.map_smul,
      LinearMap.map_sub, smul_eq_mul, he₀_norm, mul_one, sub_self, mul_zero]
  have hli : LinearIndependent ℝ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hg0 : B e₀ (g 0 • e₀ + g 1 • e₁) = 0 := by
      have : ((g 0 • e₀ + g 1 • e₁ : W) : V) = 0 := congrArg Subtype.val hg
      simp only [Submodule.coe_add, Submodule.coe_smul] at this
      rw [this, map_zero]
    have hg1 : B e₁ (g 0 • e₀ + g 1 • e₁) = 0 := by
      have : ((g 0 • e₀ + g 1 • e₁ : W) : V) = 0 := congrArg Subtype.val hg
      simp only [Submodule.coe_add, Submodule.coe_smul] at this
      rw [this, map_zero]
    have he₁_e₀ : B e₁ e₀ = 0 := (hB.eq e₁ e₀).trans he₀_e₁
    simp only [map_add, LinearMap.map_smul, smul_eq_mul,
      he₀_norm, he₁_norm, he₀_e₁, he₁_e₀, mul_one, mul_zero, add_zero, zero_add] at hg0 hg1
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hW.finrank_eq_two]), ?_, ?_, ?_⟩
  · simpa using he₀_norm
  · simpa using he₁_norm
  · simpa using he₀_e₁

end PositiveTwoPlane

section OrientedPositiveGrassmannian

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The oriented positive Grassmannian $\mathrm{Gr}_{++}(V, B)$ of oriented two-dimensional
subspaces of $V$ on which $B$ restricts to a positive definite inner product. -/
@[ext]
structure OrientedPositiveGrassmannian (B : LinearMap.BilinForm ℝ V) where
  /-- The underlying two-dimensional subspace $W \le V$. -/
  subspace : Submodule ℝ V
  /-- Positive definiteness of $B|_W$ and $\dim_{\mathbb{R}} W = 2$. -/
  isPositive : IsPositiveTwoPlane B subspace
  /-- Orientation of the two-plane $W$. -/
  orientation : Orientation ℝ subspace (Fin 2)

namespace OrientedPositiveGrassmannian

variable {B : LinearMap.BilinForm ℝ V}

/-- Extensionality helper transporting orientations along a subspace equality via
`LinearEquiv.ofEq`. -/
theorem ext_of_orientation_map {P₁ P₂ : OrientedPositiveGrassmannian B}
    (hsub : P₁.subspace = P₂.subspace)
    (hor : Orientation.map (Fin 2) (LinearEquiv.ofEq _ _ hsub) P₁.orientation = P₂.orientation) :
    P₁ = P₂ := by
  rcases P₁ with ⟨W₁, hp₁, o₁⟩
  rcases P₂ with ⟨W₂, hp₂, o₂⟩
  dsimp only at hsub hor
  subst hsub
  simpa using hor

/-- Orientation-reversal involution $(W, o) \mapsto (W, -o)$ on $\mathrm{Gr}_{++}(V, B)$. -/
def orientReverse (P : OrientedPositiveGrassmannian B) : OrientedPositiveGrassmannian B where
  subspace := P.subspace
  isPositive := P.isPositive
  orientation := -P.orientation

@[simp]
theorem orientReverse_subspace (P : OrientedPositiveGrassmannian B) :
    P.orientReverse.subspace = P.subspace :=
  rfl

@[simp]
theorem orientReverse_orientation (P : OrientedPositiveGrassmannian B) :
    P.orientReverse.orientation = -P.orientation :=
  rfl

@[simp]
theorem orientReverse_orientReverse (P : OrientedPositiveGrassmannian B) :
    P.orientReverse.orientReverse = P := by
  rcases P with ⟨W, hp, o⟩
  dsimp [orientReverse]
  rw [neg_neg]

theorem orientReverse_involutive :
    Function.Involutive (orientReverse (B := B)) :=
  orientReverse_orientReverse

/-- Reversing the orientation of a positive two-plane never fixes it. -/
theorem orientReverse_ne_self (hB : B.IsSymm) (P : OrientedPositiveGrassmannian B) :
    P.orientReverse ≠ P := by
  intro h
  rcases P with ⟨W, hp, o⟩
  have hor : -o = o := eq_of_heq (OrientedPositiveGrassmannian.mk.inj h).2
  obtain ⟨b, _, _, _⟩ := hp.exists_orthonormalBasis hB
  rcases b.orientation_eq_or_eq_neg o with ho | ho
  · rw [ho] at hor
    exact (b.orientation_ne_iff_eq_neg (-b.orientation)).mpr rfl hor
  · rw [ho, neg_neg] at hor
    exact (b.orientation_ne_iff_eq_neg (-b.orientation)).mpr rfl hor.symm

/-- Existence of a positively oriented $B$-orthonormal basis of `P.subspace`. -/
theorem exists_pos_orthonormalBasis (hB : B.IsSymm) (P : OrientedPositiveGrassmannian B) :
    ∃ b : Basis (Fin 2) ℝ P.subspace,
      b.orientation = P.orientation ∧
        B (b 0) (b 0) = 1 ∧ B (b 1) (b 1) = 1 ∧ B (b 0) (b 1) = 0 := by
  obtain ⟨b, h0, h1, h01⟩ := P.isPositive.exists_orthonormalBasis hB
  rcases b.orientation_eq_or_eq_neg P.orientation with ho | ho
  · exact ⟨b, ho.symm, h0, h1, h01⟩
  · let w : Fin 2 → ℝˣ := ![1, -1]
    let b' := b.unitsSMul w
    have hb'_or : b'.orientation = P.orientation := by
      rw [b.orientation_unitsSMul w, Fin.prod_univ_two]
      simp [w, ho]
    refine ⟨b', hb'_or, ?_, ?_, ?_⟩
    · simp [b', w, Basis.unitsSMul_apply, h0]
    · simp [b', w, Basis.unitsSMul_apply, h1]
    · simp [b', w, Basis.unitsSMul_apply, h01]

end OrientedPositiveGrassmannian

/-- Setoid identifying opposite orientations $(W, o) \sim (W, -o)$ on
`OrientedPositiveGrassmannian B`. -/
def orientReverseSetoid (B : LinearMap.BilinForm ℝ V) :
    Setoid (OrientedPositiveGrassmannian B) where
  r P Q := Q = P ∨ Q = P.orientReverse
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro P Q (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (by simp)
      trans := by
        rintro P Q R (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (by simp) }

/-- The unoriented positive Grassmannian $\mathrm{Gr}_{++}^{\mathrm{un}}(V, B)$ obtained by
quotienting $\mathrm{Gr}_{++}(V, B)$ by orientation reversal. -/
def PositiveGrassmannian (B : LinearMap.BilinForm ℝ V) : Type _ :=
  Quotient (orientReverseSetoid B)

/-- Canonical quotient map $\mathrm{Gr}_{++}(V, B) \to \mathrm{Gr}_{++}^{\mathrm{un}}(V, B)$. -/
def toPositiveGrassmannian {B : LinearMap.BilinForm ℝ V} (P : OrientedPositiveGrassmannian B) :
    PositiveGrassmannian B :=
  Quotient.mk (orientReverseSetoid B) P

/-- Two oriented positive two-planes map to the same unoriented positive two-plane if and only if
they agree up to orientation reversal. -/
@[simp, grind =]
theorem toPositiveGrassmannian_eq_iff {B : LinearMap.BilinForm ℝ V}
    {P Q : OrientedPositiveGrassmannian B} :
    toPositiveGrassmannian P = toPositiveGrassmannian Q ↔ Q = P ∨ Q = P.orientReverse :=
  Quotient.eq'

end OrientedPositiveGrassmannian

section OrthogonalSlice

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The `B`-orthogonal complement $\{w \in V \mid B(u, w) = 0\}$ of a single vector `u : V`. -/
def orthSubmodule (B : LinearMap.BilinForm ℝ V) (u : V) : Submodule ℝ V :=
  B.orthogonal (Submodule.span ℝ {u})

@[simp, grind =]
theorem mem_orthSubmodule_iff {B : LinearMap.BilinForm ℝ V} {u w : V} :
    w ∈ orthSubmodule B u ↔ B u w = 0 := by
  simp only [orthSubmodule, LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_span_singleton]
  constructor
  · intro h; exact h u ⟨1, one_smul ℝ u⟩
  · rintro h _ ⟨c, rfl⟩; simp [h]

/-- Canonical embedding of the orthogonal slice $\mathrm{Gr}_{++}(u^\perp, B|_{u^\perp})$ into
$\mathrm{Gr}_{++}(V, B)$. -/
def orthSlice (B : LinearMap.BilinForm ℝ V) (u : V) :
    OrientedPositiveGrassmannian (B.restrict (orthSubmodule B u)) ↪
      OrientedPositiveGrassmannian B where
  toFun P :=
    let e := Submodule.equivMapOfInjective (orthSubmodule B u).subtype
      (Submodule.injective_subtype _) P.subspace
    { subspace := P.subspace.map (orthSubmodule B u).subtype
      isPositive := by
        refine ⟨e.finrank_eq.symm.trans P.isPositive.finrank_eq_two, ?_⟩
        rintro _ ⟨x, hxW, rfl⟩ hx0
        exact P.isPositive.apply_pos hxW (fun h ↦ hx0 (congrArg Subtype.val h))
      orientation := P.orientation.map (Fin 2) e }
  inj' := by
    intro P Q h
    rcases P with ⟨WP, hpP, oP⟩
    rcases Q with ⟨WQ, hpQ, oQ⟩
    have hmap : WP.map (orthSubmodule B u).subtype = WQ.map (orthSubmodule B u).subtype :=
      congrArg OrientedPositiveGrassmannian.subspace h
    have hsub : WP = WQ :=
      Submodule.map_injective_of_injective (Submodule.injective_subtype _) hmap
    subst hsub
    let e := Submodule.equivMapOfInjective (orthSubmodule B u).subtype
      (Submodule.injective_subtype _) WP
    have hor : oP.map (Fin 2) e = oQ.map (Fin 2) e :=
      eq_of_heq (OrientedPositiveGrassmannian.mk.inj h).2
    congr 1
    exact (Orientation.map (Fin 2) e).injective hor

/-- An oriented positive two-plane lies in the image of `orthSlice B u` if and only if every
vector in it is `B`-orthogonal to `u`. -/
theorem mem_range_orthSlice_iff {B : LinearMap.BilinForm ℝ V} {u : V}
    {P : OrientedPositiveGrassmannian B} :
    P ∈ Set.range (orthSlice B u) ↔ ∀ w ∈ P.subspace, B u w = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ w hw
    rcases hw with ⟨x, _, rfl⟩
    exact mem_orthSubmodule_iff.mp x.2
  · intro horth
    have hle : P.subspace ≤ orthSubmodule B u := fun w hw ↦ mem_orthSubmodule_iff.mpr (horth w hw)
    let W' : Submodule ℝ (orthSubmodule B u) := P.subspace.comap (orthSubmodule B u).subtype
    have hmap : W'.map (orthSubmodule B u).subtype = P.subspace :=
      Submodule.map_comap_eq_of_le (show P.subspace ≤ (orthSubmodule B u).subtype.range by
        simpa using hle)
    let e : W' ≃ₗ[ℝ] P.subspace :=
      (Submodule.equivMapOfInjective (orthSubmodule B u).subtype
        (Submodule.injective_subtype _) W').trans (LinearEquiv.ofEq _ _ hmap)
    let Q : OrientedPositiveGrassmannian (B.restrict (orthSubmodule B u)) :=
      { subspace := W'
        isPositive := by
          refine ⟨e.finrank_eq.trans P.isPositive.finrank_eq_two, ?_⟩
          intro x hxW hx0
          have hxP : (x : V) ∈ P.subspace := hxW
          have hx0' : (x : V) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
          exact P.isPositive.apply_pos hxP hx0'
        orientation := P.orientation.map (Fin 2) e.symm }
    refine ⟨Q, OrientedPositiveGrassmannian.ext_of_orientation_map hmap ?_⟩
    change (Orientation.map (Fin 2) (LinearEquiv.ofEq _ _ hmap))
      ((Orientation.map (Fin 2)
          (Submodule.equivMapOfInjective (orthSubmodule B u).subtype
            (Submodule.injective_subtype _) W'))
        ((Orientation.map (Fin 2) e.symm) P.orientation)) = P.orientation
    induction P.orientation using Module.Ray.ind with | h g hg =>
    rw [Orientation.map_apply, Orientation.map_apply, Orientation.map_apply, ray_eq_iff]
    refine Eq.ndrec (motive := fun f ↦ SameRay ℝ f g) SameRay.rfl ?_
    ext v
    simp only [AlternatingMap.compLinearMap_apply]
    congr 1
    ext k
    dsimp only [e]
    simp

end OrthogonalSlice

section LeBrunNullLines

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Complex-bilinear extension $B_{\mathbb{C}}((x_1, y_1), (x_2, y_2)) =
(B(x_1, x_2) - B(y_1, y_2)) + i (B(x_1, y_2) + B(y_1, x_2))$ on $V \times V \cong
V \otimes_{\mathbb{R}} \mathbb{C}$. -/
def complexBilin (B : LinearMap.BilinForm ℝ V) (v₁ v₂ : V × V) : ℂ :=
  ⟨B v₁.1 v₂.1 - B v₁.2 v₂.2, B v₁.1 v₂.2 + B v₁.2 v₂.1⟩

@[simp, grind =]
theorem complexBilin_re (B : LinearMap.BilinForm ℝ V) (v₁ v₂ : V × V) :
    (complexBilin B v₁ v₂).re = B v₁.1 v₂.1 - B v₁.2 v₂.2 :=
  rfl

@[simp, grind =]
theorem complexBilin_im (B : LinearMap.BilinForm ℝ V) (v₁ v₂ : V × V) :
    (complexBilin B v₁ v₂).im = B v₁.1 v₂.2 + B v₁.2 v₂.1 :=
  rfl

/-- Complex scalar action `(a + b i) • (x, y) = (a • x - b • y, b • x + a • y)` on `V × V`. -/
def complexSmul (z : ℂ) (v : V × V) : V × V :=
  (z.re • v.1 - z.im • v.2, z.im • v.1 + z.re • v.2)

@[simp]
theorem complexSmul_one (v : V × V) : complexSmul 1 v = v := by
  ext <;> simp [complexSmul]

theorem complexSmul_mul (z w : ℂ) (v : V × V) :
    complexSmul (z * w) v = complexSmul z (complexSmul w v) := by
  ext <;> simp only [complexSmul, Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_sub,
    smul_add, smul_smul] <;> module

theorem complexBilin_complexSmul_left (B : LinearMap.BilinForm ℝ V) (z : ℂ) (v₁ v₂ : V × V) :
    complexBilin B (complexSmul z v₁) v₂ = z * complexBilin B v₁ v₂ := by
  apply Complex.ext
  · simp only [complexBilin_re, complexBilin_im, complexSmul, Complex.mul_re, map_sub, map_add,
      LinearMap.map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  · simp only [complexBilin_re, complexBilin_im, complexSmul, Complex.mul_im, map_sub, map_add,
      LinearMap.map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring

theorem complexBilin_complexSmul_right (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (z : ℂ) (v₁ v₂ : V × V) :
    complexBilin B v₁ (complexSmul z v₂) = z * complexBilin B v₁ v₂ := by
  have hsymm : ∀ a b : V × V, complexBilin B a b = complexBilin B b a := fun a b ↦ by
    apply Complex.ext
    · simp only [complexBilin_re, hB.eq]
    · simp only [complexBilin_im, hB.eq]; ring
  rw [hsymm, complexBilin_complexSmul_left, hsymm]

/-- Complex conjugation `(x, y) ↦ (x, -y)` on `V × V`. -/
def complexConj (v : V × V) : V × V :=
  (v.1, -v.2)

omit [Module ℝ V] in
@[simp]
theorem complexConj_complexConj (v : V × V) : complexConj (complexConj v) = v := by
  ext <;> simp [complexConj]

theorem complexConj_complexSmul (z : ℂ) (v : V × V) :
    complexConj (complexSmul z v) = complexSmul (starRingEnd ℂ z) (complexConj v) := by
  ext <;> simp only [complexConj, complexSmul, Complex.conj_re, Complex.conj_im, neg_smul,
    smul_neg, sub_neg_eq_add] <;> module

/-- A vector $v = (x, y) \in V \times V$ is a *positive null-vector* with respect to $B$ if
$B_{\mathbb{C}}(v, v) = 0$ and $\mathrm{Re}\,B_{\mathbb{C}}(v, \overline{v}) > 0$. -/
def IsPositiveNullVector (B : LinearMap.BilinForm ℝ V) (v : V × V) : Prop :=
  complexBilin B v v = 0 ∧ 0 < (complexBilin B v (complexConj v)).re

/-- Characterization of positive null-vectors $v = (x, y)$ in terms of $B(x, x)$, $B(y, y)$,
and $B(x, y)$ for a symmetric bilinear form $B$. -/
@[simp, grind =]
theorem isPositiveNullVector_iff {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {v : V × V} :
    IsPositiveNullVector B v ↔
      B v.1 v.1 = B v.2 v.2 ∧ B v.1 v.2 = 0 ∧ 0 < B v.1 v.1 + B v.2 v.2 := by
  simp only [IsPositiveNullVector, Complex.ext_iff, complexBilin_re, complexBilin_im,
    Complex.zero_re, Complex.zero_im, complexConj, map_neg, sub_neg_eq_add, hB.eq v.2 v.1]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨sub_eq_zero.mp h1, ?_, h3⟩
    linarith
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨sub_eq_zero.mpr h1, by linarith⟩, h3⟩

/-- Multiplication by `z ∈ ℂˣ` preserves positive null-vectors. -/
theorem IsPositiveNullVector.complexSmul {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {z : ℂ} (hz : z ≠ 0) {v : V × V} (hv : IsPositiveNullVector B v) :
    IsPositiveNullVector B (complexSmul z v) := by
  rw [IsPositiveNullVector] at hv ⊢
  refine ⟨?_, ?_⟩
  · rw [complexBilin_complexSmul_left, complexBilin_complexSmul_right B hB, hv.1,
      mul_zero, mul_zero]
  · rw [complexConj_complexSmul, complexBilin_complexSmul_left,
      complexBilin_complexSmul_right B hB, ← mul_assoc, Complex.mul_conj]
    have hre : ((Complex.normSq z : ℂ) * complexBilin B v (complexConj v)).re =
        Complex.normSq z * (complexBilin B v (complexConj v)).re := by
      simp
    rw [hre]
    exact mul_pos (Complex.normSq_pos.mpr hz) hv.2

/-- Setoid on positive null-vectors identifying `v` and `complexSmul z v` for `z : ℂˣ`. -/
def positiveNullVectorSetoid (B : LinearMap.BilinForm ℝ V) :
    Setoid {v : V × V // IsPositiveNullVector B v} where
  r v₁ v₂ := ∃ z : ℂˣ, complexSmul (z : ℂ) v₁.1 = v₂.1
  iseqv :=
    { refl := fun v ↦ ⟨1, complexSmul_one v.1⟩
      symm := by
        rintro v₁ v₂ ⟨z, hz⟩
        refine ⟨z⁻¹, ?_⟩
        rw [← hz, ← complexSmul_mul, Units.inv_mul, complexSmul_one]
      trans := by
        rintro v₁ v₂ v₃ ⟨z, hz⟩ ⟨w, hw⟩
        refine ⟨w * z, ?_⟩
        rw [Units.val_mul, complexSmul_mul, hz, hw] }

/-- The space $\mathcal{Q}_{++}(V, B)$ of positive null-lines in
$\mathbb{P}(V \otimes_{\mathbb{R}} \mathbb{C})$. -/
def PositiveNullLine (B : LinearMap.BilinForm ℝ V) : Type _ :=
  Quotient (positiveNullVectorSetoid B)

/-- Complex conjugation involution on $\mathcal{Q}_{++}(V, B)$. -/
def PositiveNullLine.conj {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) :
    PositiveNullLine B → PositiveNullLine B :=
  Quotient.map
    (fun v : {v : V × V // IsPositiveNullVector B v} ↦
      (⟨complexConj v.1, by
        obtain ⟨h1, h2, h3⟩ := (isPositiveNullVector_iff hB).mp v.2
        exact (isPositiveNullVector_iff hB).mpr
          ⟨by simp [complexConj, h1], by simp [complexConj, h2], by simp [complexConj]; linarith⟩⟩ :
        {v : V × V // IsPositiveNullVector B v}))
    (by
      rintro v₁ v₂ ⟨z, hz⟩
      refine ⟨Units.map (starRingEnd ℂ : ℂ →* ℂ) z, ?_⟩
      have hval : ((Units.map (starRingEnd ℂ : ℂ →* ℂ) z : ℂˣ) : ℂ) = starRingEnd ℂ (z : ℂ) := rfl
      rw [hval, ← complexConj_complexSmul, hz])

/-- For any positive null-vector `(x, y)`, the vectors `x` and `y` are linearly independent. -/
theorem IsPositiveNullVector.linearIndependent {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {v : V × V} (hv : IsPositiveNullVector B v) :
    LinearIndependent ℝ ![v.1, v.2] := by
  obtain ⟨h1, h2, h3⟩ := (isPositiveNullVector_iff hB).mp hv
  have hx_pos : 0 < B v.1 v.1 := by linarith
  have hy_pos : 0 < B v.2 v.2 := by linarith
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : B v.1 (g 0 • v.1 + g 1 • v.2) = 0 := by rw [hg, map_zero]
  have hg2 : B v.2 (g 0 • v.1 + g 1 • v.2) = 0 := by rw [hg, map_zero]
  have h21 : B v.2 v.1 = 0 := (hB.eq v.2 v.1).trans h2
  simp only [map_add, LinearMap.map_smul, smul_eq_mul, h2, h21, mul_zero, add_zero, zero_add]
    at hg1 hg2
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hg1).resolve_right hx_pos.ne'
  · exact (mul_eq_zero.mp hg2).resolve_right hy_pos.ne'

/-- The two-plane spanned by `(x, y)` for a positive null-vector `v = (x, y)` is `B`-positive. -/
theorem IsPositiveNullVector.isPositiveTwoPlane_span {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {v : V × V} (hv : IsPositiveNullVector B v) :
    IsPositiveTwoPlane B (Submodule.span ℝ (Set.range ![v.1, v.2])) := by
  obtain ⟨h1, h2, h3⟩ := (isPositiveNullVector_iff hB).mp hv
  have hx_pos : 0 < B v.1 v.1 := by linarith
  have hli := hv.linearIndependent hB
  refine ⟨?_, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · intro w hw hw0
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hw0
      rw [Fin.sum_univ_two]
      simp [h.1, h.2]
    have h21 : B v.2 v.1 = 0 := (hB.eq v.2 v.1).trans h2
    have hquad : B (c 0 • v.1 + c 1 • v.2) (c 0 • v.1 + c 1 • v.2) =
        (c 0 ^ 2 + c 1 ^ 2) * B v.1 v.1 := by
      simp only [map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, h1, h2, h21]
      ring
    rw [hquad]
    have hsum_pos : 0 < c 0 ^ 2 + c 1 ^ 2 := by
      rcases hc with h0 | h1'
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1')
    exact mul_pos hsum_pos hx_pos

/-- Canonical basis of the two-plane spanned by a positive null-vector `v = (v.1, v.2)`. -/
def basisOfPosNull {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {v : V × V} (hv : IsPositiveNullVector B v) :
    Basis (Fin 2) ℝ (Submodule.span ℝ (Set.range ![v.1, v.2])) :=
  Basis.span (hv.linearIndependent hB)

/-- Inverse map from positive null-lines to `OrientedPositiveGrassmannian B`. -/
def positiveNullLineToGrassmannian {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) :
    PositiveNullLine B → OrientedPositiveGrassmannian B :=
  Quotient.lift
    (fun v : {v : V × V // IsPositiveNullVector B v} ↦
      ({ subspace := Submodule.span ℝ (Set.range ![v.1.1, v.1.2])
         isPositive := v.2.isPositiveTwoPlane_span hB
         orientation := (basisOfPosNull hB v.2).orientation } : OrientedPositiveGrassmannian B))
    (by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨z, hz⟩
      have hz' : complexSmul (z : ℂ) v₁ = v₂ := hz
      have hv₂_eq : v₂ = (z.val.re • v₁.1 - z.val.im • v₁.2,
          z.val.im • v₁.1 + z.val.re • v₁.2) := hz'.symm
      have hspan : Submodule.span ℝ (Set.range ![v₁.1, v₁.2]) =
          Submodule.span ℝ (Set.range ![v₂.1, v₂.2]) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          have hz_norm : z.val.re ^ 2 + z.val.im ^ 2 ≠ 0 := by
            simpa [Complex.normSq_apply, sq] using (Complex.normSq_pos.mpr z.ne_zero).ne'
          fin_cases i
          · have hcomb : v₁.1 = (z.val.re ^ 2 + z.val.im ^ 2)⁻¹ •
                (z.val.re • v₂.1 + z.val.im • v₂.2) := by
              rw [hv₂_eq]
              have hvec : z.val.re • (z.val.re • v₁.1 - z.val.im • v₁.2) +
                  z.val.im • (z.val.im • v₁.1 + z.val.re • v₁.2) =
                  (z.val.re ^ 2 + z.val.im ^ 2) • v₁.1 := by
                simp only [smul_sub, smul_add, smul_smul]; module
              rw [hvec, smul_smul, inv_mul_cancel₀ hz_norm, one_smul]
            rw [hcomb]
            exact Submodule.smul_mem _ _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
          · have hcomb : v₁.2 = (z.val.re ^ 2 + z.val.im ^ 2)⁻¹ •
                ((-z.val.im) • v₂.1 + z.val.re • v₂.2) := by
              rw [hv₂_eq]
              have hvec : (-z.val.im) • (z.val.re • v₁.1 - z.val.im • v₁.2) +
                  z.val.re • (z.val.im • v₁.1 + z.val.re • v₁.2) =
                  (z.val.re ^ 2 + z.val.im ^ 2) • v₁.2 := by
                simp only [smul_sub, smul_add, smul_smul]; module
              rw [hvec, smul_smul, inv_mul_cancel₀ hz_norm, one_smul]
            rw [hcomb]
            exact Submodule.smul_mem _ _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          rw [hv₂_eq]
          fin_cases i
          · exact Submodule.sub_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
          · exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      let e := LinearEquiv.ofEq _ _ hspan
      have hor :
          ((basisOfPosNull hB hv₁).map e).orientation = (basisOfPosNull hB hv₂).orientation := by
        let b₁' := (basisOfPosNull hB hv₁).map e
        let b₂ := basisOfPosNull hB hv₂
        rw [b₁'.orientation_eq_iff_det_pos b₂]
        have hb₁0 : (b₁' 0 : V) = v₁.1 :=
          congrArg Subtype.val (Basis.span_apply (hv₁.linearIndependent hB) 0)
        have hb₁1 : (b₁' 1 : V) = v₁.2 :=
          congrArg Subtype.val (Basis.span_apply (hv₁.linearIndependent hB) 1)
        have hb₂0 : b₂ 0 = z.val.re • b₁' 0 - z.val.im • b₁' 1 := by
          ext
          dsimp only [b₂, basisOfPosNull]
          rw [congrArg Subtype.val (Basis.span_apply (hv₂.linearIndependent hB) 0)]
          simp [hv₂_eq, hb₁0, hb₁1]
        have hb₂1 : b₂ 1 = z.val.im • b₁' 0 + z.val.re • b₁' 1 := by
          ext
          dsimp only [b₂, basisOfPosNull]
          rw [congrArg Subtype.val (Basis.span_apply (hv₂.linearIndependent hB) 1)]
          simp [hv₂_eq, hb₁0, hb₁1]
        have hdet : b₁'.det b₂ = z.val.re ^ 2 + z.val.im ^ 2 := by
          rw [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Basis.toMatrix_apply,
            Basis.toMatrix_apply, Basis.toMatrix_apply]
          have h00 : b₁'.repr (b₂ 0) 0 = z.val.re := by simp [hb₂0]
          have h10 : b₁'.repr (b₂ 0) 1 = -z.val.im := by simp [hb₂0]
          have h01 : b₁'.repr (b₂ 1) 0 = z.val.im := by simp [hb₂1]
          have h11 : b₁'.repr (b₂ 1) 1 = z.val.re := by simp [hb₂1]
          rw [h00, h10, h01, h11]
          ring
        rw [hdet]
        simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr z.ne_zero
      exact OrientedPositiveGrassmannian.ext_of_orientation_map hspan
        (((basisOfPosNull hB hv₁).orientation_map e).symm.trans hor))

/-- Forward map from `OrientedPositiveGrassmannian B` to positive null-lines. -/
def grassmannianToPositiveNullLine {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) (P : OrientedPositiveGrassmannian B) : PositiveNullLine B :=
  let b := Classical.choose (P.exists_pos_orthonormalBasis hB)
  have hb := Classical.choose_spec (P.exists_pos_orthonormalBasis hB)
  Quotient.mk (positiveNullVectorSetoid B)
    ⟨((b 0 : V), (b 1 : V)),
      (isPositiveNullVector_iff hB).mpr
        ⟨hb.2.1.trans hb.2.2.1.symm, hb.2.2.2, by linarith [hb.2.1, hb.2.2.1]⟩⟩

/-- **LeBrun's Null-Line Bijection**: for any symmetric bilinear form $B$ on $V$, the oriented
positive Grassmannian $\mathrm{Gr}_{++}(V, B)$ is canonically in bijection with the space
$\mathcal{Q}_{++}(V, B)$ of positive null-lines in $V \otimes_{\mathbb{R}} \mathbb{C}$. -/
def OrientedPositiveGrassmannian.lebrunEquiv {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) :
    OrientedPositiveGrassmannian B ≃ PositiveNullLine B where
  toFun := grassmannianToPositiveNullLine hB
  invFun := positiveNullLineToGrassmannian hB
  left_inv P := by
    dsimp only [grassmannianToPositiveNullLine]
    set b := Classical.choose (P.exists_pos_orthonormalBasis hB)
    have hb := Classical.choose_spec (P.exists_pos_orthonormalBasis hB)
    dsimp only [positiveNullLineToGrassmannian, Quotient.lift_mk]
    have hspan : Submodule.span ℝ (Set.range ![(b 0 : V), (b 1 : V)]) = P.subspace := by
      have hr : Set.range ![(b 0 : V), (b 1 : V)] =
          P.subspace.subtype '' Set.range (fun i : Fin 2 ↦ b i) := by
        ext x
        simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact ⟨b 0, ⟨0, rfl⟩, rfl⟩
          · exact ⟨b 1, ⟨1, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          fin_cases i
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [hr, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    refine OrientedPositiveGrassmannian.ext_of_orientation_map hspan ?_
    rw [← Basis.orientation_map]
    refine Eq.trans ?_ hb.1
    congr 1
    ext i
    fin_cases i <;> simp [basisOfPosNull, Basis.span_apply]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h v =>
      dsimp only [positiveNullLineToGrassmannian, Quotient.lift_mk,
        grassmannianToPositiveNullLine]
      set P : OrientedPositiveGrassmannian B :=
        { subspace := Submodule.span ℝ (Set.range ![v.1.1, v.1.2])
          isPositive := v.2.isPositiveTwoPlane_span hB
          orientation := (basisOfPosNull hB v.2).orientation }
      set b := Classical.choose (P.exists_pos_orthonormalBasis hB)
      have hb := Classical.choose_spec (P.exists_pos_orthonormalBasis hB)
      apply Quotient.sound
      obtain ⟨hv1, hv2, hv3⟩ := (isPositiveNullVector_iff hB).mp v.2
      have hv1_pos : 0 < B v.1.1 v.1.1 := by linarith
      let r : ℝ := Real.sqrt (B v.1.1 v.1.1)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hv1_pos
      have hr_sq : r ^ 2 = B v.1.1 v.1.1 := Real.sq_sqrt hv1_pos.le
      let b₀ := basisOfPosNull hB v.2
      let a₁ : ℝ := b₀.repr (b 0) 0
      let a₂ : ℝ := b₀.repr (b 0) 1
      let c₁ : ℝ := b₀.repr (b 1) 0
      let c₂ : ℝ := b₀.repr (b 1) 1
      have hb0_expand : (b 0 : V) = a₁ • v.1.1 + a₂ • v.1.2 := by
        have h := b₀.sum_repr (b 0)
        rw [Fin.sum_univ_two] at h
        have hval := congrArg Subtype.val h
        simpa [a₁, a₂, b₀, basisOfPosNull, Basis.span_apply] using hval.symm
      have hb1_expand : (b 1 : V) = c₁ • v.1.1 + c₂ • v.1.2 := by
        have h := b₀.sum_repr (b 1)
        rw [Fin.sum_univ_two] at h
        have hval := congrArg Subtype.val h
        simpa [c₁, c₂, b₀, basisOfPosNull, Basis.span_apply] using hval.symm
      have h21 : B v.1.2 v.1.1 = 0 := (hB.eq v.1.2 v.1.1).trans hv2
      have hnorm0 : (a₁ ^ 2 + a₂ ^ 2) * r ^ 2 = 1 := by
        have h0 := hb.2.1
        rw [hb0_expand] at h0
        simp only [map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hv2, h21] at h0
        rw [← hv1, ← hr_sq] at h0
        linarith
      have hnorm1 : (c₁ ^ 2 + c₂ ^ 2) * r ^ 2 = 1 := by
        have h1 := hb.2.2.1
        rw [hb1_expand] at h1
        simp only [map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hv2, h21] at h1
        rw [← hv1, ← hr_sq] at h1
        linarith
      have horth : (a₁ * c₁ + a₂ * c₂) * r ^ 2 = 0 := by
        have h01 := hb.2.2.2
        rw [hb0_expand, hb1_expand] at h01
        simp only [map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hv2, h21] at h01
        rw [← hv1, ← hr_sq] at h01
        linarith
      have hdet_pos : 0 < a₁ * c₂ - a₂ * c₁ := by
        have hor : b₀.orientation = b.orientation := hb.1.symm
        rw [b₀.orientation_eq_iff_det_pos b, Basis.det_apply, Matrix.det_fin_two,
          Basis.toMatrix_apply, Basis.toMatrix_apply, Basis.toMatrix_apply,
          Basis.toMatrix_apply] at hor
        dsimp only [a₁, a₂, c₁, c₂] at hor ⊢
        linarith
      have horth' : a₁ * c₁ + a₂ * c₂ = 0 :=
        (mul_eq_zero.mp horth).resolve_right (pow_ne_zero 2 hr_pos.ne')
      have hdet_r2 : (a₁ * c₂ - a₂ * c₁) * r ^ 2 = 1 := by
        have hid : (a₁ * c₂ - a₂ * c₁) ^ 2 + (a₁ * c₁ + a₂ * c₂) ^ 2 =
            (a₁ ^ 2 + a₂ ^ 2) * (c₁ ^ 2 + c₂ ^ 2) := by ring
        have hsq_eq : (a₁ * c₂ - a₂ * c₁) ^ 2 * r ^ 4 = 1 := by
          calc
            (a₁ * c₂ - a₂ * c₁) ^ 2 * r ^ 4 =
                ((a₁ * c₂ - a₂ * c₁) ^ 2 + (a₁ * c₁ + a₂ * c₂) ^ 2) * r ^ 4 := by
              rw [horth']; ring
            _ = ((a₁ ^ 2 + a₂ ^ 2) * r ^ 2) * ((c₁ ^ 2 + c₂ ^ 2) * r ^ 2) := by
              rw [hid]; ring
            _ = 1 := by rw [hnorm0, hnorm1, mul_one]
        have hpos' : 0 < (a₁ * c₂ - a₂ * c₁) * r ^ 2 :=
          mul_pos hdet_pos (pow_pos hr_pos 2)
        nlinarith
      have hcr1 : c₁ = -a₂ := by
        have hlin : (c₂ * r ^ 2) * (a₁ * c₁ + a₂ * c₂) - a₂ * ((c₁ ^ 2 + c₂ ^ 2) * r ^ 2) =
            c₁ * ((a₁ * c₂ - a₂ * c₁) * r ^ 2) := by ring
        rw [horth', hnorm1, hdet_r2] at hlin
        linarith
      have hcr2 : c₂ = a₁ := by
        have hlin : a₁ * ((c₁ ^ 2 + c₂ ^ 2) * r ^ 2) - (c₁ * r ^ 2) * (a₁ * c₁ + a₂ * c₂) =
            c₂ * ((a₁ * c₂ - a₂ * c₁) * r ^ 2) := by ring
        rw [horth', hnorm1, hdet_r2] at hlin
        linarith
      let z₀ : ℂ := ⟨r ^ 2 * a₁, r ^ 2 * a₂⟩
      have hz₀_ne : z₀ ≠ 0 := by
        intro h
        have ha1 : r ^ 2 * a₁ = 0 := congrArg Complex.re h
        have ha2 : r ^ 2 * a₂ = 0 := congrArg Complex.im h
        have ha1' : a₁ = 0 := (mul_eq_zero.mp ha1).resolve_left (pow_ne_zero 2 hr_pos.ne')
        have ha2' : a₂ = 0 := (mul_eq_zero.mp ha2).resolve_left (pow_ne_zero 2 hr_pos.ne')
        simp [ha1', ha2'] at hnorm0
      refine ⟨Units.mk0 z₀ hz₀_ne, ?_⟩
      apply Prod.ext
      · change (r ^ 2 * a₁) • (b 0 : V) - (r ^ 2 * a₂) • (b 1 : V) = v.1.1
        rw [hb0_expand, hb1_expand, hcr1, hcr2]
        have hvec : (r ^ 2 * a₁) • (a₁ • v.1.1 + a₂ • v.1.2) -
            (r ^ 2 * a₂) • (-a₂ • v.1.1 + a₁ • v.1.2) =
            ((a₁ ^ 2 + a₂ ^ 2) * r ^ 2) • v.1.1 := by
          simp only [smul_add, neg_smul, smul_smul]; module
        rw [hvec, hnorm0, one_smul]
      · change (r ^ 2 * a₂) • (b 0 : V) + (r ^ 2 * a₁) • (b 1 : V) = v.1.2
        rw [hb0_expand, hb1_expand, hcr1, hcr2]
        have hvec : (r ^ 2 * a₂) • (a₁ • v.1.1 + a₂ • v.1.2) +
            (r ^ 2 * a₁) • (-a₂ • v.1.1 + a₁ • v.1.2) =
            ((a₁ ^ 2 + a₂ ^ 2) * r ^ 2) • v.1.2 := by
          simp only [smul_add, neg_smul, smul_smul]; module
        rw [hvec, hnorm0, one_smul]

/-- LeBrun's bijection intertwines orientation reversal with complex conjugation. -/
theorem OrientedPositiveGrassmannian.lebrunEquiv_orientReverse {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) (P : OrientedPositiveGrassmannian B) :
    P.orientReverse.lebrunEquiv hB = (P.lebrunEquiv hB).conj hB := by
  apply (OrientedPositiveGrassmannian.lebrunEquiv hB).symm.injective
  rw [Equiv.symm_apply_apply]
  let Q : OrientedPositiveGrassmannian B :=
    positiveNullLineToGrassmannian hB ((grassmannianToPositiveNullLine hB P).conj hB)
  change P.orientReverse = Q
  suffices hQP : Q.orientReverse = P by
    rw [← hQP, OrientedPositiveGrassmannian.orientReverse_orientReverse]
  set b := Classical.choose (P.exists_pos_orthonormalBasis hB)
  have hb := Classical.choose_spec (P.exists_pos_orthonormalBasis hB)
  have hb0 : B (b 0) (b 0) = 1 := hb.2.1
  have hb1 : B (b 1) (b 1) = 1 := hb.2.2.1
  have hb01 : B (b 0) (b 1) = 0 := hb.2.2.2
  have hv_conj : IsPositiveNullVector B ((b 0 : V), -(b 1 : V)) :=
    (isPositiveNullVector_iff hB).mpr
      ⟨by simp [hb0, hb1], by simp [hb01], by simp [hb0, hb1]⟩
  have hQ_eq : Q =
      { subspace := Submodule.span ℝ (Set.range ![(b 0 : V), -(b 1 : V)])
        isPositive := hv_conj.isPositiveTwoPlane_span hB
        orientation := (basisOfPosNull hB hv_conj).orientation } := by
    dsimp only [Q]
    rw [grassmannianToPositiveNullLine, PositiveNullLine.conj, Quotient.map_mk,
      positiveNullLineToGrassmannian, Quotient.lift_mk]
    rfl
  rw [hQ_eq]
  let b' := b.unitsSMul ![1, -1]
  have hspan : Submodule.span ℝ (Set.range ![(b 0 : V), -(b 1 : V)]) = P.subspace := by
    have hr : Set.range ![(b 0 : V), -(b 1 : V)] =
        P.subspace.subtype '' Set.range (fun i : Fin 2 ↦ b' i) := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype, b', Basis.unitsSMul_apply]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨b 0, ⟨0, by simp⟩, by simp⟩
        · exact ⟨-b 1, ⟨1, by simp⟩, by simp⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        fin_cases i
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    rw [hr, ← Submodule.map_span, b'.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine OrientedPositiveGrassmannian.ext_of_orientation_map hspan ?_
  have hor_rev :
      (basisOfPosNull hB hv_conj).orientation =
        -((basisOfPosNull hB hv_conj).unitsSMul ![1, -1]).orientation := by
    rw [(basisOfPosNull hB hv_conj).orientation_unitsSMul ![1, -1], Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, inv_neg, inv_one]
    induction (basisOfPosNull hB hv_conj).orientation using Module.Ray.ind with | h g hg =>
    rw [smul_rayOfNeZero, neg_rayOfNeZero, ray_eq_iff]
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, neg_neg]
    exact SameRay.rfl
  change (Orientation.map (Fin 2) (LinearEquiv.ofEq _ _ hspan))
      (-(basisOfPosNull hB hv_conj).orientation) = P.orientation
  rw [hor_rev, neg_neg, ← Basis.orientation_map]
  have hmap_b :
      ((basisOfPosNull hB hv_conj).unitsSMul ![1, -1]).map
        (LinearEquiv.ofEq _ _ hspan) = b := by
    ext i
    fin_cases i <;> simp [basisOfPosNull, Basis.span_apply, Basis.unitsSMul_apply]
  rw [hmap_b, hb.1]

end LeBrunNullLines

section TangentComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The $+90^\circ$ oriented rotation $J_W \in \mathrm{End}_{\mathbb{R}}(W)$ on a `B`-positive
two-plane `P : OrientedPositiveGrassmannian B`, defined in a positively oriented orthonormal basis
`(e₀, e₁)` by `J_W(e₀) = e₁` and `J_W(e₁) = -e₀`. -/
def orientedRotation {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) : P.subspace ≃ₗ[ℝ] P.subspace :=
  let b := Classical.choose (P.exists_pos_orthonormalBasis hB)
  b.equiv (b.unitsSMul ![-1, 1]) (Equiv.swap 0 1)

@[simp]
theorem orientedRotation_apply_zero {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) :
    let b := Classical.choose (P.exists_pos_orthonormalBasis hB)
    orientedRotation hB P (b 0) = b 1 := by
  simp [orientedRotation, Basis.unitsSMul_apply]

@[simp]
theorem orientedRotation_apply_one {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) :
    let b := Classical.choose (P.exists_pos_orthonormalBasis hB)
    orientedRotation hB P (b 1) = -b 0 := by
  simp [orientedRotation, Basis.unitsSMul_apply]

/-- The $+90^\circ$ rotation satisfies $J_W^2 = -\mathrm{id}_W$. -/
theorem orientedRotation_comp_self {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) :
    (orientedRotation hB P).toLinearMap ∘ₗ (orientedRotation hB P).toLinearMap = -LinearMap.id := by
  let b := Classical.choose (P.exists_pos_orthonormalBasis hB)
  apply b.ext
  intro i
  fin_cases i
  · change orientedRotation hB P (orientedRotation hB P (b 0)) = -b 0
    rw [orientedRotation_apply_zero, orientedRotation_apply_one]
  · change orientedRotation hB P (orientedRotation hB P (b 1)) = -b 1
    rw [orientedRotation_apply_one, map_neg, orientedRotation_apply_zero]

/-- Canonical linear complex structure $\varphi \mapsto \varphi \circ J_W$ on
$\mathrm{Hom}_{\mathbb{R}}(W, U)$ induced by the $+90^\circ$ oriented rotation $J_W$. -/
def tangentComplexStructure {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) (U : Type*) [AddCommGroup U] [Module ℝ U] :
    (P.subspace →ₗ[ℝ] U) ≃ₗ[ℝ] (P.subspace →ₗ[ℝ] U) where
  toFun φ := φ ∘ₗ (orientedRotation hB P).toLinearMap
  invFun φ := -(φ ∘ₗ (orientedRotation hB P).toLinearMap)
  left_inv φ := by
    ext x
    have hsq : orientedRotation hB P (orientedRotation hB P x) = -x :=
      LinearMap.congr_fun (orientedRotation_comp_self hB P) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.neg_apply]
    rw [hsq, map_neg, neg_neg]
  right_inv φ := by
    ext x
    have hsq : orientedRotation hB P (orientedRotation hB P x) = -x :=
      LinearMap.congr_fun (orientedRotation_comp_self hB P) x
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hsq, map_neg, neg_neg]
  map_add' φ ψ := LinearMap.add_comp _ _ _
  map_smul' c φ := LinearMap.smul_comp _ _ _

/-- The tangent complex structure squares to $-\mathrm{id}$: $I_P(I_P(\varphi)) = -\varphi$. -/
theorem tangentComplexStructure_apply_apply {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) {U : Type*} [AddCommGroup U] [Module ℝ U]
    (φ : P.subspace →ₗ[ℝ] U) :
    tangentComplexStructure hB P U (tangentComplexStructure hB P U φ) = -φ := by
  ext x
  have hsq : orientedRotation hB P (orientedRotation hB P x) = -x :=
    LinearMap.congr_fun (orientedRotation_comp_self hB P) x
  change φ (orientedRotation hB P (orientedRotation hB P x)) = -φ x
  rw [hsq, map_neg]

end TangentComplexStructure

end PseudoEuclidean
