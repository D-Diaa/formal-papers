/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Orthogonal Tangential Structures and Stiefel–Borel Base Spaces

Develops orthogonal tangential structures in Euclidean dimension $d$, including
`TangentialStructure`, the standard unoriented, framed, and oriented examples (the latter modeled
via the two-sheeted `OrientationSignCarrier`), equivariant continuous morphisms
`TangentialStructureHom`, orthonormal $d$-frames `OrthonormalStiefel` with their ambient
row-padding stabilization, and the finite-level Stiefel–Borel base spaces `StiefelBorelBase` with
stabilization and tangential pushforward maps.

## Main definitions

- `PaperLib.AlgebraicTopology.ClassifyingSpace.OrthogonalGroup`: the real orthogonal group
  $\mathrm{O}(d)$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.TangentialStructure`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.unorientedTangentialStructure`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.framedTangentialStructure`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.OrientationSignCarrier`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.orientedTangentialStructure`: orthogonal
  tangential structures in dimension $d$ together with the unoriented, framed, and oriented
  structures.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.TangentialStructureHom`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.TangentialStructureHom.id`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.TangentialStructureHom.comp`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.TangentialStructureHom.toUnoriented`:
  $\mathrm{O}(d)$-equivariant continuous morphisms between tangential structures.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.OrthonormalStiefel`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.standardOrthonormalStiefel`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.padStiefelRow`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.OrthonormalStiefel.stabilize`: orthonormal Stiefel
  manifolds $V_d(\mathbb{R}^{d+n})$ and their ambient stabilization maps.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.StiefelBorelBase`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.StiefelBorelBase.mk`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.StiefelBorelBase.stabilize`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.StiefelBorelBase.mapTangential`: finite-level
  Stiefel–Borel tangential base spaces
  $B_n(\Theta) = V_d(\mathbb{R}^{d+n}) \times_{\mathrm{O}(d)} \Theta$, ambient stabilization, and
  covariant tangential pushforward.

## Main results

- `PaperLib.AlgebraicTopology.ClassifyingSpace.orthogonal_det_sq_eq_one`: determinant-square
  identity $(\det g)^2 = 1$ for $g \in \mathrm{O}(d)$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.OrientationSignCarrier.pos_ne_neg`: distinctness
  of the positive and negative orientation signs in $\{u \in \mathbb{R} \mid u^2 = 1\}$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.OrthonormalStiefel.stabilize_smul`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.OrthonormalStiefel.continuous_stabilize`:
  equivariance and continuity of ambient Stiefel stabilization.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.StiefelBorelBase.mk_smul`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.StiefelBorelBase.stabilize_mk`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.StiefelBorelBase.mapTangential_mk`: quotient
  invariance and pointwise formulas for Borel stabilization and tangential pushforward.

## References

- S. Galatius, I. Madsen, U. Tillmann, and M. Weiss, *The homotopy type of the cobordism category*,
  *Acta Math.* **202** (2009), no. 2, 195–239.
-/

public section
noncomputable section
open Matrix Topology
universe u v u'
namespace PaperLib.AlgebraicTopology.ClassifyingSpace

/-! ### 1. Orthogonal Tangential Structures and Equivariant Morphisms -/

/-- The real orthogonal group $\mathrm{O}(d) \le \mathrm{Mat}_{d \times d}(\mathbb{R})$. -/
abbrev OrthogonalGroup (d : ℕ) : Type := ↥(Matrix.orthogonalGroup (Fin d) ℝ)

/-- Every matrix $g \in \mathrm{O}(d)$ has determinant square $(\det g)^2 = 1$. -/
theorem orthogonal_det_sq_eq_one {d : ℕ} (g : OrthogonalGroup d) : (Matrix.det g.1) ^ 2 = 1 := by
  have h : g.1 * g.1.transpose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp g.2)
  simpa [Matrix.det_mul, Matrix.det_transpose, ← sq] using congrArg Matrix.det h

/-- An orthogonal tangential structure in dimension $d$: a Hausdorff topological space equipped
with a jointly continuous left action of $\mathrm{O}(d)$, modeling $\theta^* \mathrm{EO}(d)$ for
$\theta \colon B \to \mathrm{BO}(d)$. -/
structure TangentialStructure (d : ℕ) : Type (u + 1) where
  /-- Underlying topological carrier of tangential labels. -/
  carrier : Type u
  /-- Topology on `TangentialStructure.carrier`. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- Hausdorff separation on `TangentialStructure.carrier`. -/
  [t2Space : T2Space carrier]
  /-- Left action of $\mathrm{O}(d)$ on `TangentialStructure.carrier`. -/
  [mulAction : MulAction (OrthogonalGroup d) carrier]
  /-- Joint continuity of the $\mathrm{O}(d)$-action on `TangentialStructure.carrier`. -/
  [continuousSMul : ContinuousSMul (OrthogonalGroup d) carrier]

attribute [instance] TangentialStructure.topologicalSpace TangentialStructure.t2Space
  TangentialStructure.mulAction TangentialStructure.continuousSMul

/-- Canonical unoriented tangential structure $\theta = \mathrm{id}_{\mathrm{BO}(d)}$. -/
@[expose] def unorientedTangentialStructure (d : ℕ) : TangentialStructure.{u} d where
  carrier := PUnit.{u + 1}
  continuousSMul := ⟨continuous_const⟩

instance instInhabitedTangentialStructure (d : ℕ) : Inhabited (TangentialStructure.{u} d) :=
  ⟨unorientedTangentialStructure.{u} d⟩

/-- Canonical framed tangential structure $\theta \colon \mathrm{EO}(d) \to \mathrm{BO}(d)$. -/
@[expose] def framedTangentialStructure (d : ℕ) : TangentialStructure.{0} d where
  carrier := OrthogonalGroup d
  continuousSMul :=
    ⟨Continuous.subtype_mk
      (continuous_mul.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _⟩

/-- Two-sheeted real orientation cover $\{u \in \mathbb{R} \mid u^2 = 1\} = \{+1, -1\}$. -/
@[expose] def OrientationSignCarrier : Type := { u : ℝ // u ^ 2 = 1 }

namespace OrientationSignCarrier

instance instTopologicalSpace : TopologicalSpace OrientationSignCarrier :=
  inferInstanceAs (TopologicalSpace { u : ℝ // u ^ 2 = 1 })

instance instT2Space : T2Space OrientationSignCarrier :=
  inferInstanceAs (T2Space { u : ℝ // u ^ 2 = 1 })

/-- Positive orientation $+1 \in \{u \in \mathbb{R} \mid u^2 = 1\}$. -/
@[expose] def pos : OrientationSignCarrier := ⟨1, one_pow 2⟩

/-- Negative orientation $-1 \in \{u \in \mathbb{R} \mid u^2 = 1\}$. -/
@[expose] def neg : OrientationSignCarrier := ⟨-1, neg_one_sq⟩

@[simp, grind =] theorem val_pos : pos.1 = 1 := rfl

@[simp, grind =] theorem val_neg : neg.1 = -1 := rfl

/-- Positive and negative orientation signs are distinct. -/
theorem pos_ne_neg : pos ≠ neg := fun h ↦ by
  have hval : (1 : ℝ) = -1 := congrArg Subtype.val h; linarith

instance instInhabited : Inhabited OrientationSignCarrier := ⟨pos⟩

instance instMulActionOrthogonal (d : ℕ) :
    MulAction (OrthogonalGroup d) OrientationSignCarrier where
  smul g u := ⟨Matrix.det g.1 * u.1, by rw [mul_pow, orthogonal_det_sq_eq_one g, u.2, one_mul]⟩
  one_smul u := Subtype.ext (by change Matrix.det (1 : OrthogonalGroup d).1 * u.1 = u.1; simp)
  mul_smul g₁ g₂ u := Subtype.ext (by
    change Matrix.det (g₁.1 * g₂.1) * u.1 = Matrix.det g₁.1 * (Matrix.det g₂.1 * u.1)
    rw [Matrix.det_mul, mul_assoc])

instance instContinuousSMulOrthogonal (d : ℕ) :
    ContinuousSMul (OrthogonalGroup d) OrientationSignCarrier where
  continuous_smul := Continuous.subtype_mk
    ((Continuous.matrix_det (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)) _

end OrientationSignCarrier

/-- Canonical oriented tangential structure $\theta \colon \mathrm{BSO}(d) \to \mathrm{BO}(d)$. -/
@[expose] def orientedTangentialStructure (d : ℕ) : TangentialStructure.{0} d where
  carrier := OrientationSignCarrier

/-- An $\mathrm{O}(d)$-equivariant continuous morphism between tangential structures. -/
structure TangentialStructureHom {d : ℕ}
    (Θ₁ : TangentialStructure.{u} d) (Θ₂ : TangentialStructure.{v} d) where
  /-- Underlying continuous map between tangential label spaces. -/
  toContinuousMap : C(Θ₁.carrier, Θ₂.carrier)
  /-- Equivariance under the left $\mathrm{O}(d)$-action. -/
  map_smul' : ∀ (g : OrthogonalGroup d) (x : Θ₁.carrier),
    toContinuousMap (g • x) = g • toContinuousMap x

namespace TangentialStructureHom

variable {d : ℕ}

instance instFunLike {Θ₁ : TangentialStructure.{u} d} {Θ₂ : TangentialStructure.{v} d} :
    FunLike (TangentialStructureHom Θ₁ Θ₂) Θ₁.carrier Θ₂.carrier where
  coe φ := φ.toContinuousMap
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {Θ₁ : TangentialStructure.{u} d} {Θ₂ : TangentialStructure.{v} d}
    {φ ψ : TangentialStructureHom Θ₁ Θ₂} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

@[simp, grind =] theorem map_smul {Θ₁ : TangentialStructure.{u} d}
    {Θ₂ : TangentialStructure.{v} d} (φ : TangentialStructureHom Θ₁ Θ₂)
    (g : OrthogonalGroup d) (x : Θ₁.carrier) : φ (g • x) = g • φ x := φ.map_smul' g x

/-- Identity morphism on a tangential structure. -/
@[expose] def id (Θ : TangentialStructure.{u} d) : TangentialStructureHom Θ Θ :=
  ⟨ContinuousMap.id Θ.carrier, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (Θ : TangentialStructure.{u} d) (x : Θ.carrier) :
    TangentialStructureHom.id Θ x = x := rfl

/-- Composition of morphisms of tangential structures. -/
@[expose] def comp {Θ₁ : TangentialStructure.{u} d} {Θ₂ : TangentialStructure.{v} d}
    {Θ₃ : TangentialStructure.{u'} d} (ψ : TangentialStructureHom Θ₂ Θ₃)
    (φ : TangentialStructureHom Θ₁ Θ₂) : TangentialStructureHom Θ₁ Θ₃ where
  toContinuousMap := ψ.toContinuousMap.comp φ.toContinuousMap
  map_smul' g x := by change ψ (φ (g • x)) = g • ψ (φ x); rw [φ.map_smul, ψ.map_smul]

@[simp, grind =] theorem comp_apply {Θ₁ : TangentialStructure.{u} d}
    {Θ₂ : TangentialStructure.{v} d} {Θ₃ : TangentialStructure.{u'} d}
    (ψ : TangentialStructureHom Θ₂ Θ₃) (φ : TangentialStructureHom Θ₁ Θ₂) (x : Θ₁.carrier) :
    (ψ.comp φ) x = ψ (φ x) := rfl

/-- Terminal morphism forgetting any tangential structure to the unoriented structure. -/
@[expose] def toUnoriented (Θ : TangentialStructure.{u} d) :
    TangentialStructureHom Θ (unorientedTangentialStructure.{v} d) :=
  ⟨ContinuousMap.const Θ.carrier PUnit.unit, fun _ _ ↦ rfl⟩

end TangentialStructureHom

/-! ### 2. Stiefel–Borel Base Spaces -/

/-- The orthonormal Stiefel manifold $V_d(\mathbb{R}^{d+n})$ of $(d+n) \times d$ real matrices $A$
satisfying $A^{\mathsf{T}} A = I_d$. -/
abbrev OrthonormalStiefel (d n : ℕ) : Type :=
  { A : Matrix (Fin (d + n)) (Fin d) ℝ // A.transpose * A = 1 }

/-- Canonical standard orthonormal $d$-frame $E_{d, n}$ placing $I_d$ in the first $d$ rows. -/
@[expose] def standardOrthonormalStiefel (d n : ℕ) : OrthonormalStiefel d n :=
  ⟨Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0, by
    ext j₁ j₂
    change ∑ k : Fin (d + n),
        (if k.1 = j₁.1 then (1 : ℝ) else 0) * (if k.1 = j₂.1 then (1 : ℝ) else 0) =
      (1 : Matrix (Fin d) (Fin d) ℝ) j₁ j₂
    simp only [Matrix.one_apply]
    have hj₁ : j₁.1 < d + n := lt_of_lt_of_le j₁.2 (Nat.le_add_right d n)
    rw [Finset.sum_eq_single (⟨j₁.1, hj₁⟩ : Fin (d + n))]
    · by_cases h : j₁ = j₂
      · subst h; simp
      · simp [h, Fin.val_ne_of_ne h]
    · intro k _ hk
      have hne : k.1 ≠ j₁.1 := fun heq ↦ hk (Fin.ext heq)
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs⟩

instance instInhabitedOrthonormalStiefel (d n : ℕ) : Inhabited (OrthonormalStiefel d n) :=
  ⟨standardOrthonormalStiefel d n⟩

private lemma orthogonal_inv_transpose_mul {d : ℕ} (g : OrthogonalGroup d) :
    ((g⁻¹ : OrthogonalGroup d).1).transpose * (g⁻¹ : OrthogonalGroup d).1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp (g⁻¹ : OrthogonalGroup d).2)

/-- Left action of $g \in \mathrm{O}(d)$ on `OrthonormalStiefel d n` via $A \mapsto A g^{-1}$. -/
instance instMulActionOrthonormalStiefel (d n : ℕ) :
    MulAction (OrthogonalGroup d) (OrthonormalStiefel d n) where
  smul g A := ⟨A.1 * (g⁻¹ : OrthogonalGroup d).1, by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1.transpose, A.2,
      Matrix.one_mul, orthogonal_inv_transpose_mul g]⟩
  one_smul A := Subtype.ext (by change A.1 * ((1 : OrthogonalGroup d)⁻¹).1 = A.1; simp)
  mul_smul g₁ g₂ A := Subtype.ext (by
    change A.1 * ((g₁ * g₂ : OrthogonalGroup d)⁻¹).1 =
      A.1 * (g₂⁻¹ : OrthogonalGroup d).1 * (g₁⁻¹ : OrthogonalGroup d).1
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc])

instance instContinuousSMulOrthonormalStiefel (d n : ℕ) :
    ContinuousSMul (OrthogonalGroup d) (OrthonormalStiefel d n) where
  continuous_smul := by
    have hinv : Continuous (fun g : OrthogonalGroup d ↦ (g⁻¹ : OrthogonalGroup d).1) := by
      have htr : ∀ g : OrthogonalGroup d, (g⁻¹ : OrthogonalGroup d).1 = g.1.transpose := fun g ↦ by
        have hmul : g.1 * g.1.transpose = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp g.2)
        have hmul' : (g⁻¹ : OrthogonalGroup d).1 * g.1 = 1 :=
          congrArg Subtype.val (inv_mul_cancel g)
        calc (g⁻¹ : OrthogonalGroup d).1
            = (g⁻¹ : OrthogonalGroup d).1 * (g.1 * g.1.transpose) := by rw [hmul, Matrix.mul_one]
          _ = ((g⁻¹ : OrthogonalGroup d).1 * g.1) * g.1.transpose := (Matrix.mul_assoc _ _ _).symm
          _ = g.1.transpose := by rw [hmul', Matrix.one_mul]
      simpa [htr] using Continuous.matrix_transpose continuous_subtype_val
    exact Continuous.subtype_mk
      (Continuous.matrix_mul (continuous_subtype_val.comp continuous_snd)
        (hinv.comp continuous_fst)) _

/-- Appends a terminal zero row to a $(d+n) \times d$ real matrix. -/
@[expose] def padStiefelRow {d n : ℕ} (A : Matrix (Fin (d + n)) (Fin d) ℝ) :
    Matrix (Fin (d + (n + 1))) (Fin d) ℝ :=
  Matrix.of fun (i : Fin ((d + n) + 1)) j ↦
    Fin.lastCases (0 : ℝ) (fun k : Fin (d + n) ↦ A k j) i

/-- Appending a zero row preserves $A^{\mathsf{T}} A$. -/
theorem padStiefelRow_transpose_mul {d n : ℕ} (A : Matrix (Fin (d + n)) (Fin d) ℝ) :
    (padStiefelRow A).transpose * padStiefelRow A = A.transpose * A := by
  ext j₁ j₂
  change ∑ i : Fin ((d + n) + 1),
      Fin.lastCases (0 : ℝ) (fun k : Fin (d + n) ↦ A k j₁) i *
        Fin.lastCases (0 : ℝ) (fun k : Fin (d + n) ↦ A k j₂) i =
    ∑ k : Fin (d + n), A k j₁ * A k j₂
  rw [Fin.sum_univ_castSucc]; simp

/-- Appending a zero row commutes with right multiplication on columns. -/
theorem padStiefelRow_mul {d n : ℕ} (A : Matrix (Fin (d + n)) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    padStiefelRow (A * B) = padStiefelRow A * B := by
  ext (i : Fin ((d + n) + 1)) j
  refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [padStiefelRow, Matrix.mul_apply]

/-- Ambient stabilization $V_d(\mathbb{R}^{d+n}) \hookrightarrow V_d(\mathbb{R}^{d+n+1})$. -/
@[expose] def OrthonormalStiefel.stabilize {d n : ℕ} (A : OrthonormalStiefel d n) :
    OrthonormalStiefel d (n + 1) :=
  ⟨padStiefelRow A.1, (padStiefelRow_transpose_mul A.1).trans A.2⟩

@[simp, grind =] theorem OrthonormalStiefel.stabilize_smul {d n : ℕ}
    (g : OrthogonalGroup d) (A : OrthonormalStiefel d n) :
    (g • A).stabilize = g • A.stabilize :=
  Subtype.ext (padStiefelRow_mul A.1 (g⁻¹ : OrthogonalGroup d).1)

/-- Continuity of ambient Stiefel stabilization. -/
theorem OrthonormalStiefel.continuous_stabilize (d n : ℕ) :
    Continuous (OrthonormalStiefel.stabilize (d := d) (n := n)) := by
  refine Continuous.subtype_mk (continuous_pi fun (i : Fin ((d + n) + 1)) ↦
    continuous_pi fun j ↦ ?_) _
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp only [padStiefelRow, Matrix.of_apply, Fin.lastCases_last]
    exact continuous_const
  · simp only [padStiefelRow, Matrix.of_apply, Fin.lastCases_castSucc]
    exact (continuous_apply j).comp ((continuous_apply k).comp continuous_subtype_val)

/-- Diagonal $\mathrm{O}(d)$-orbit relation on $V_d(\mathbb{R}^{d+n}) \times \Theta$. -/
@[expose] def StiefelBorelRel (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ)
    (p q : OrthonormalStiefel d n × Θ.carrier) : Prop :=
  ∃ g : OrthogonalGroup d, p = (g • q.1, g • q.2)

/-- Setoid on $V_d(\mathbb{R}^{d+n}) \times \Theta$ defining $B_n(\Theta)$. -/
@[expose] def stiefelBorelSetoid (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ) :
    Setoid (OrthonormalStiefel d n × Θ.carrier) where
  r := StiefelBorelRel d Θ n
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := by rintro _ q ⟨g, rfl⟩; exact ⟨g⁻¹, by simp⟩
      trans := by rintro _ _ r ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ * g₂, by simp [mul_smul]⟩ }

/-- Finite-level Stiefel–Borel tangential base space
$B_n(\Theta) = V_d(\mathbb{R}^{d+n}) \times_{\mathrm{O}(d)} \Theta$. -/
abbrev StiefelBorelBase (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ) : Type u :=
  Quotient (stiefelBorelSetoid d Θ n)

namespace StiefelBorelBase

/-- Quotient projection $V_d(\mathbb{R}^{d+n}) \times \Theta \to B_n(\Theta)$. -/
@[expose] def mk {d : ℕ} {Θ : TangentialStructure.{u} d} {n : ℕ}
    (A : OrthonormalStiefel d n) (ϑ : Θ.carrier) : StiefelBorelBase d Θ n :=
  Quotient.mk (stiefelBorelSetoid d Θ n) (A, ϑ)

@[simp, grind =] theorem mk_smul {d : ℕ} {Θ : TangentialStructure.{u} d} {n : ℕ}
    (g : OrthogonalGroup d) (A : OrthonormalStiefel d n) (ϑ : Θ.carrier) :
    mk (g • A) (g • ϑ) = mk A ϑ := Quotient.sound ⟨g, rfl⟩

/-- Ambient stabilization $B_n(\Theta) \to B_{n+1}(\Theta)$. -/
@[expose] def stabilize {d : ℕ} {Θ : TangentialStructure.{u} d} {n : ℕ} :
    C(StiefelBorelBase d Θ n, StiefelBorelBase d Θ (n + 1)) where
  toFun := Quotient.lift (fun p ↦ mk p.1.stabilize p.2) (by
    rintro _ q ⟨g, rfl⟩; simp [OrthonormalStiefel.stabilize_smul])
  continuous_toFun := continuous_quot_lift _
    (continuous_quotient_mk'.comp
      ((OrthonormalStiefel.continuous_stabilize d n).prodMap continuous_id))

@[simp, grind =] theorem stabilize_mk {d : ℕ} {Θ : TangentialStructure.{u} d} {n : ℕ}
    (A : OrthonormalStiefel d n) (ϑ : Θ.carrier) :
    stabilize (mk A ϑ) = mk A.stabilize ϑ := rfl

/-- Functorial pushforward $B_n(\Theta_1) \to B_n(\Theta_2)$ along a tangential morphism. -/
@[expose] def mapTangential {d : ℕ} {Θ₁ : TangentialStructure.{u} d}
    {Θ₂ : TangentialStructure.{v} d} {n : ℕ} (φ : TangentialStructureHom Θ₁ Θ₂) :
    C(StiefelBorelBase d Θ₁ n, StiefelBorelBase d Θ₂ n) where
  toFun := Quotient.lift (fun p ↦ mk p.1 (φ p.2)) (by
    rintro _ q ⟨g, rfl⟩; simp [φ.map_smul])
  continuous_toFun := continuous_quot_lift _
    (continuous_quotient_mk'.comp (continuous_id.prodMap φ.toContinuousMap.continuous))

@[simp, grind =] theorem mapTangential_mk {d : ℕ} {Θ₁ : TangentialStructure.{u} d}
    {Θ₂ : TangentialStructure.{v} d} {n : ℕ} (φ : TangentialStructureHom Θ₁ Θ₂)
    (A : OrthonormalStiefel d n) (ϑ : Θ₁.carrier) :
    mapTangential φ (mk A ϑ) = mk A (φ ϑ) := rfl

end StiefelBorelBase

end PaperLib.AlgebraicTopology.ClassifyingSpace
