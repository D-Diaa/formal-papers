module

public import PaperLib.Dynamics.Surface.Origami
public import PaperLib.Geometry.EuclideanConeSurface.EquilateralMetric

/-!
# Quadrangulation Ribbon Graph and Equilateral Surface Realization of Origamis

Realizes every connected finite combinatorial origami `O : Dynamics.Origami Sq` (`Sq : Type`) as
an equilateral translation surface `O.Surface hconn` via its canonical quadrangulation ribbon graph
`O.toRibbonGraph : PaperLib.RibbonGraph.{0}`, establishes the face and vertex bijections, vertex
ramification scaling $4 e_O(v)$, cone angles $2\pi e_O(v)$, Euler characteristic
$|V(O)| - |\mathrm{Sq}| = 2 - 2 g(O)$, connectedness equivalence, and discrete Gauss--Bonnet total
curvature.

## Main declarations

- `Dynamics.Origami.toRibbonGraph`, `Dynamics.Origami.toRibbonGraph_def`,
  `Dynamics.Origami.rot_toRibbonGraph_apply`, `Dynamics.Origami.rot_inv_toRibbonGraph_apply`,
  `Dynamics.Origami.edgeRev_toRibbonGraph_apply`, `Dynamics.Origami.facePerm_toRibbonGraph_apply`,
  `Dynamics.Origami.faceOf_toRibbonGraph_eq_iff`, `Dynamics.Origami.toRibbonGraphFaceEquiv`,
  `Dynamics.Origami.faceCount_toRibbonGraph`, `Dynamics.Origami.edgeCount_toRibbonGraph`,
  `Dynamics.Origami.faceDegree_toRibbonGraph`, `Dynamics.Origami.isQuadrangulation_toRibbonGraph`,
  `Dynamics.Origami.three_le_faceDegree_toRibbonGraph`, `Dynamics.Origami.toRibbonGraphVertexEquiv`,
  `Dynamics.Origami.vertexCount_toRibbonGraph`, `Dynamics.Origami.vertexDegree_toRibbonGraph`,
  `Dynamics.Origami.equilateralVertexAngle_toRibbonGraph`,
  `Dynamics.Origami.eulerChar_toRibbonGraph`,
  `Dynamics.Origami.genus_toRibbonGraph`, `Dynamics.Origami.isConnected_toRibbonGraph_iff`,
  `Dynamics.Origami.toRibbonGraph_isConnected`:
  combinatorial quadrangulation ribbon graph of `O`, vertex/face correspondences, and cone angles.
- `Dynamics.Origami.Surface`, `Dynamics.Origami.surface_def`,
  `Dynamics.Origami.surfaceChartedSpace`, `Dynamics.Origami.surfaceIsManifold`,
  `Dynamics.Origami.surfaceConeSurface`, `Dynamics.Origami.surfaceVertexPoint`,
  `Dynamics.Origami.surfaceVertexPoint_def`, `Dynamics.Origami.surfaceVertexPoint_injective`,
  `Dynamics.Origami.surfaceFaceCenter`, `Dynamics.Origami.surfaceFaceCenter_def`,
  `Dynamics.Origami.surfaceFaceCenter_injective`, `Dynamics.Origami.eulerChar_surface`,
  `Dynamics.Origami.coneAngle_surfaceVertexPoint`, `Dynamics.Origami.totalCurvature_surface`:
  canonical equilateral Euclidean cone-surface carrier and geometric invariants.
-/

public section

open PaperLib
open Real
open scoped Manifold

namespace Dynamics
namespace Origami

/-! ### 1. Quadrangulation Ribbon Graph `Origami.toRibbonGraph` -/

section ToRibbonGraph

variable {Sq : Type} [Fintype Sq] [DecidableEq Sq]

/-- The canonical quadrangulation `PaperLib.RibbonGraph.{0}` associated to an origami `O` on a
finite square set `Sq`: darts are `Sq × Fin 4` (bottom `0`, right `1`, top `2`, left `3` sides
counterclockwise around each square), glued across edges by `(σa, σb)`. -/
@[expose, reducible] def toRibbonGraph (O : Origami Sq) : PaperLib.RibbonGraph.{0} where
  D := Sq × Fin 4
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot :=
    { toFun := fun p ↦ match p.2 with
        | 0 => (O.σa⁻¹ p.1, 1) | 1 => (O.σb⁻¹ p.1, 2)
        | 2 => (O.σa p.1, 3)   | 3 => (O.σb p.1, 0)
      invFun := fun p ↦ match p.2 with
        | 0 => (O.σb⁻¹ p.1, 3) | 1 => (O.σa p.1, 0)
        | 2 => (O.σb p.1, 1)   | 3 => (O.σa⁻¹ p.1, 2)
      left_inv := fun ⟨s, i⟩ ↦ by fin_cases i <;> simp
      right_inv := fun ⟨s, i⟩ ↦ by fin_cases i <;> simp }
  edgeRev :=
    { toFun := fun p ↦ match p.2 with
        | 0 => (O.σb⁻¹ p.1, 2) | 1 => (O.σa p.1, 3)
        | 2 => (O.σb p.1, 0)   | 3 => (O.σa⁻¹ p.1, 1)
      invFun := fun p ↦ match p.2 with
        | 0 => (O.σb⁻¹ p.1, 2) | 1 => (O.σa p.1, 3)
        | 2 => (O.σb p.1, 0)   | 3 => (O.σa⁻¹ p.1, 1)
      left_inv := fun ⟨s, i⟩ ↦ by fin_cases i <;> simp
      right_inv := fun ⟨s, i⟩ ↦ by fin_cases i <;> simp }
  isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr
    ⟨by rintro ⟨s, i⟩; fin_cases i <;> simp,
     by rintro ⟨s, i⟩ h; have hsnd := congrArg Prod.snd h; fin_cases i <;> simp at hsnd⟩

/-- Definitional identification of `O.toRibbonGraph.D` with `Sq × Fin 4`. -/
lemma toRibbonGraph_def (O : Origami Sq) : O.toRibbonGraph.D = (Sq × Fin 4) := rfl

/-- Pointwise action of `O.toRibbonGraph.rot` on `(s, i)`. -/
@[simp]
lemma rot_toRibbonGraph_apply (O : Origami Sq) (s : Sq) (i : Fin 4) :
    O.toRibbonGraph.rot (s, i) = match i with
      | 0 => (O.σa⁻¹ s, 1) | 1 => (O.σb⁻¹ s, 2)
      | 2 => (O.σa s, 3)   | 3 => (O.σb s, 0) := rfl

/-- Pointwise action of `O.toRibbonGraph.rot⁻¹` on `(s, i)`. -/
@[simp]
lemma rot_inv_toRibbonGraph_apply (O : Origami Sq) (s : Sq) (i : Fin 4) :
    O.toRibbonGraph.rot⁻¹ (s, i) = match i with
      | 0 => (O.σb⁻¹ s, 3) | 1 => (O.σa s, 0)
      | 2 => (O.σb s, 1)   | 3 => (O.σa⁻¹ s, 2) := rfl

/-- Pointwise action of `O.toRibbonGraph.edgeRev` on `(s, i)`. -/
@[simp]
lemma edgeRev_toRibbonGraph_apply (O : Origami Sq) (s : Sq) (i : Fin 4) :
    O.toRibbonGraph.edgeRev (s, i) = match i with
      | 0 => (O.σb⁻¹ s, 2) | 1 => (O.σa s, 3)
      | 2 => (O.σb s, 0)   | 3 => (O.σa⁻¹ s, 1) := rfl

/-- Pointwise action of `O.toRibbonGraph.facePerm` on `(s, i)`: advances `i ↦ i + 1`
counterclockwise around square `s`. -/
@[simp]
lemma facePerm_toRibbonGraph_apply (O : Origami Sq) (s : Sq) (i : Fin 4) :
    O.toRibbonGraph.facePerm (s, i) = (s, i + 1) := by
  rw [O.toRibbonGraph.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply,
    edgeRev_toRibbonGraph_apply]
  fin_cases i <;> simp

private lemma facePerm_pow_toRibbonGraph (O : Origami Sq) (n : ℕ) (s : Sq) (i : Fin 4) :
    (O.toRibbonGraph.facePerm ^ n) (s, i) =
      (s, ⟨(i.1 + n) % 4, Nat.mod_lt _ (by decide)⟩) := by
  induction n with
  | zero => exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt i.2).symm)
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, facePerm_toRibbonGraph_apply]
    refine Prod.ext rfl (Fin.ext ?_)
    change ((i.1 + n) % 4 + 1) % 4 = (i.1 + (n + 1)) % 4
    omega

private lemma facePerm_zpow_toRibbonGraph_fst (O : Origami Sq) (k : ℤ) (s : Sq) (i : Fin 4) :
    ((O.toRibbonGraph.facePerm ^ k) (s, i)).1 = s := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, facePerm_pow_toRibbonGraph]
  | negSucc n =>
    let j : Fin 4 := ⟨(i.1 + (4 - (n + 1) % 4)) % 4, Nat.mod_lt _ (by decide)⟩
    have hinv : (O.toRibbonGraph.facePerm ^ Int.negSucc n) (s, i) = (s, j) := by
      rw [zpow_negSucc, Equiv.Perm.inv_eq_iff_eq, facePerm_pow_toRibbonGraph]
      have hi : i.1 < 4 := i.2
      exact Prod.ext rfl (Fin.ext (by change i.1 = (j.1 + (n + 1)) % 4; dsimp [j]; omega))
    rw [hinv]

/-- Two darts of `O.toRibbonGraph` lie on the same face iff they belong to the same square `s`. -/
@[simp]
lemma faceOf_toRibbonGraph_eq_iff (O : Origami Sq) (s₁ s₂ : Sq) (i₁ i₂ : Fin 4) :
    O.toRibbonGraph.faceOf (s₁, i₁) = O.toRibbonGraph.faceOf (s₂, i₂) ↔ s₁ = s₂ := by
  rw [O.toRibbonGraph.faceOf_eq_faceOf_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 := congrArg Prod.fst hk
    rwa [facePerm_zpow_toRibbonGraph_fst] at h1
  · rintro rfl
    refine ⟨((i₂ - i₁ : Fin 4).val : ℤ), ?_⟩
    rw [zpow_natCast, facePerm_pow_toRibbonGraph]
    refine Prod.ext rfl ?_
    fin_cases i₁ <;> fin_cases i₂ <;> rfl

/-- Canonical bijection between the faces of `O.toRibbonGraph` and the square set `Sq`. -/
def toRibbonGraphFaceEquiv (O : Origami Sq) : O.toRibbonGraph.Face ≃ Sq where
  toFun := Quotient.lift Prod.fst fun a b ⟨k, hk⟩ ↦ by
    have h1 := congrArg Prod.fst hk
    rwa [facePerm_zpow_toRibbonGraph_fst] at h1
  invFun s := O.toRibbonGraph.faceOf (s, 0)
  left_inv f := by
    obtain ⟨⟨s, i⟩, rfl⟩ := O.toRibbonGraph.faceOf_surjective f
    exact (O.faceOf_toRibbonGraph_eq_iff s s 0 i).mpr rfl
  right_inv _ := rfl

/-- Evaluation of `O.toRibbonGraphFaceEquiv` on a face class `faceOf (s, i)`. -/
@[simp, grind =]
lemma toRibbonGraphFaceEquiv_faceOf (O : Origami Sq) (s : Sq) (i : Fin 4) :
    O.toRibbonGraphFaceEquiv (O.toRibbonGraph.faceOf (s, i)) = s := by
  rw [toRibbonGraphFaceEquiv]; rfl

/-- Evaluation of `O.toRibbonGraphFaceEquiv.symm` on a square `s`. -/
@[simp, grind =]
lemma toRibbonGraphFaceEquiv_symm_apply (O : Origami Sq) (s : Sq) :
    O.toRibbonGraphFaceEquiv.symm s = O.toRibbonGraph.faceOf (s, 0) := by
  rw [toRibbonGraphFaceEquiv]; rfl

/-- `O.toRibbonGraph` has `Fintype.card Sq` faces. -/
@[simp]
lemma faceCount_toRibbonGraph (O : Origami Sq) :
    O.toRibbonGraph.faceCount = Fintype.card Sq := by
  rw [O.toRibbonGraph.faceCount_def]
  exact Fintype.card_congr O.toRibbonGraphFaceEquiv

/-- `O.toRibbonGraph` has `2 * Fintype.card Sq` edges. -/
@[simp]
lemma edgeCount_toRibbonGraph (O : Origami Sq) :
    O.toRibbonGraph.edgeCount = 2 * Fintype.card Sq := by
  have h := O.toRibbonGraph.two_mul_edgeCount
  have hd : Fintype.card O.toRibbonGraph.D = 4 * Fintype.card Sq := by
    change Fintype.card (Sq × Fin 4) = 4 * Fintype.card Sq
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  omega

/-- Every face of `O.toRibbonGraph` has degree `4` (it is a quadrangulation). -/
@[simp]
lemma faceDegree_toRibbonGraph (O : Origami Sq) (f : O.toRibbonGraph.Face) :
    O.toRibbonGraph.faceDegree f = 4 := by
  obtain ⟨⟨s, i⟩, rfl⟩ := O.toRibbonGraph.faceOf_surjective f
  rw [O.toRibbonGraph.faceDegree_def]
  have heq : (Finset.univ.filter fun d : O.toRibbonGraph.D ↦
      O.toRibbonGraph.faceOf d = O.toRibbonGraph.faceOf (s, i)) =
      Finset.univ.image (fun j : Fin 4 ↦ (s, j)) := by
    ext ⟨s', j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      O.faceOf_toRibbonGraph_eq_iff, eq_comm]
    exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Finset.card_fin]

/-- `O.toRibbonGraph` is a quadrangulation (`IsQuadrangulation`). -/
lemma isQuadrangulation_toRibbonGraph (O : Origami Sq) : O.toRibbonGraph.IsQuadrangulation :=
  (O.toRibbonGraph.isQuadrangulation_iff).mpr O.faceDegree_toRibbonGraph

/-- Every face of `O.toRibbonGraph` has degree at least `3` (in fact `4`). -/
lemma three_le_faceDegree_toRibbonGraph (O : Origami Sq) (f : O.toRibbonGraph.Face) :
    3 ≤ O.toRibbonGraph.faceDegree f := by
  rw [O.faceDegree_toRibbonGraph f]
  decide

private lemma rot_pow_four_two (O : Origami Sq) (s : Sq) :
    (O.toRibbonGraph.rot ^ 4) (s, 2) = (O.cornerPerm⁻¹ s, 2) := by
  have h4 : O.toRibbonGraph.rot ^ 4 =
      O.toRibbonGraph.rot * (O.toRibbonGraph.rot *
        (O.toRibbonGraph.rot * O.toRibbonGraph.rot)) := by
    rw [show O.toRibbonGraph.rot ^ 4 =
        O.toRibbonGraph.rot * (O.toRibbonGraph.rot * O.toRibbonGraph.rot ^ 2) from by
          rw [← pow_succ', ← pow_succ']]
    rw [pow_two]
  rw [h4, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    rot_toRibbonGraph_apply, rot_toRibbonGraph_apply, rot_toRibbonGraph_apply,
    rot_toRibbonGraph_apply]
  congr 1

private lemma rot_pow_four_mul_two (O : Origami Sq) (n : ℕ) (s : Sq) :
    (O.toRibbonGraph.rot ^ (4 * n)) (s, 2) = ((O.cornerPerm⁻¹ ^ n) s, 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, add_comm (4 * n) 4, pow_add, Equiv.Perm.mul_apply, ih,
      rot_pow_four_two, pow_succ', Equiv.Perm.mul_apply]

private lemma rot_zpow_four_mul_two (O : Origami Sq) (m : ℤ) (s : Sq) :
    (O.toRibbonGraph.rot ^ (4 * m)) (s, 2) = ((O.cornerPerm⁻¹ ^ m) s, 2) := by
  cases m with
  | ofNat n =>
    norm_cast
    exact rot_pow_four_mul_two O n s
  | negSucc n =>
    have hexp : 4 * Int.negSucc n = -((4 * (n + 1) : ℕ) : ℤ) := by
      simp only [Int.negSucc_eq]
      push_cast
      ring
    rw [hexp, zpow_neg, Equiv.Perm.inv_eq_iff_eq, zpow_natCast, rot_pow_four_mul_two,
      zpow_negSucc]
    simp

private lemma four_dvd_of_rot_zpow_two_snd (O : Origami Sq) {k : ℤ} {s s' : Sq}
    (hk : (O.toRibbonGraph.rot ^ k) (s, 2) = (s', 2)) : (4 : ℤ) ∣ k := by
  let q : ℤ := k / 4
  let r : ℤ := k % 4
  have hqr : k = 4 * q + r := (Int.mul_ediv_add_emod k 4).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by decide)
  have hr4 : r < 4 := Int.emod_lt_of_pos k (by decide)
  obtain ⟨rn, hrn⟩ := Int.eq_ofNat_of_zero_le hr0
  have hrn4 : rn < 4 := by omega
  have hsnd : (((O.toRibbonGraph.rot ^ rn) ((O.cornerPerm⁻¹ ^ q) s, 2)).2) = 2 := by
    have hrot : (O.toRibbonGraph.rot ^ k) (s, 2) =
        (O.toRibbonGraph.rot ^ rn) ((O.cornerPerm⁻¹ ^ q) s, 2) := by
      conv_lhs => rw [hqr, add_comm (4 * q) r, zpow_add, Equiv.Perm.mul_apply,
        rot_zpow_four_mul_two, hrn, zpow_natCast]
    exact (congrArg Prod.snd hrot).symm.trans (congrArg Prod.snd hk)
  have hrn0 : rn = 0 := by
    have hrot1 (x : Sq) : O.toRibbonGraph.rot (x, 2) = (O.σa x, 3) := rfl
    have hrot2 (x : Sq) : (O.toRibbonGraph.rot ^ 2) (x, 2) = (O.σb (O.σa x), 0) := by
      rw [pow_two, Equiv.Perm.mul_apply, hrot1]; rfl
    have hrot3 (x : Sq) : (O.toRibbonGraph.rot ^ 3) (x, 2) = (O.σa⁻¹ (O.σb (O.σa x)), 1) := by
      rw [pow_succ' O.toRibbonGraph.rot 2, Equiv.Perm.mul_apply, hrot2]; rfl
    rcases (show rn = 0 ∨ rn = 1 ∨ rn = 2 ∨ rn = 3 by omega) with rfl | rfl | rfl | rfl
    · rfl
    · rw [pow_one, hrot1] at hsnd; exact False.elim ((by decide : (3 : Fin 4) ≠ 2) hsnd)
    · rw [hrot2] at hsnd; exact False.elim ((by decide : (0 : Fin 4) ≠ 2) hsnd)
    · rw [hrot3] at hsnd; exact False.elim ((by decide : (1 : Fin 4) ≠ 2) hsnd)
  refine ⟨q, ?_⟩
  linarith [show r = 0 by rw [hrn, hrn0]; rfl]

private lemma rot_sameCycle_two_iff (O : Origami Sq) (s₁ s₂ : Sq) :
    O.toRibbonGraph.rot.SameCycle (s₁, 2) (s₂, 2) ↔ O.cornerPerm.SameCycle s₁ s₂ := by
  rw [← Equiv.Perm.sameCycle_inv (f := O.cornerPerm)]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := four_dvd_of_rot_zpow_two_snd O hk
    rw [rot_zpow_four_mul_two] at hk
    exact ⟨m, congrArg Prod.fst hk⟩
  · rintro ⟨m, hm⟩
    exact ⟨4 * m, by rw [rot_zpow_four_mul_two, hm]⟩

private def dartToCornerSquare (O : Origami Sq) : Sq × Fin 4 → Sq
  | (s, 0) => O.σb⁻¹ (O.σa⁻¹ s)
  | (s, 1) => O.σb⁻¹ s
  | (s, 2) => s
  | (s, 3) => O.σa⁻¹ s

private lemma vertexOf_toRibbonGraph_eq_two (O : Origami Sq) (d : Sq × Fin 4) :
    O.toRibbonGraph.vertexOf d = O.toRibbonGraph.vertexOf (dartToCornerSquare O d, 2) := by
  rcases d with ⟨s, i⟩
  rw [O.toRibbonGraph.vertexOf_eq_vertexOf_iff]
  fin_cases i
  · exact ⟨(2 : ℤ), by rw [zpow_two, Equiv.Perm.mul_apply]; rfl⟩
  · exact ⟨(1 : ℤ), by rw [zpow_one]; rfl⟩
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨(-1 : ℤ), by rw [zpow_neg_one]; rfl⟩

/-- Canonical bijection between the vertices of `O.toRibbonGraph` and the origami vertices
`O.Vertices`, matching `O.toRibbonGraph.vertexOf (s, 2)` with `O.vertexMk s`. -/
def toRibbonGraphVertexEquiv (O : Origami Sq) : O.toRibbonGraph.Vertex ≃ O.Vertices where
  toFun := Quotient.lift (fun d ↦ O.vertexMk (dartToCornerSquare O d)) fun d₁ d₂ h ↦ by
    have h1 : O.toRibbonGraph.vertexOf (dartToCornerSquare O d₁, 2) =
        O.toRibbonGraph.vertexOf (dartToCornerSquare O d₂, 2) := by
      rw [← vertexOf_toRibbonGraph_eq_two O d₁, ← vertexOf_toRibbonGraph_eq_two O d₂]
      exact Quotient.sound h
    rw [O.toRibbonGraph.vertexOf_eq_vertexOf_iff, rot_sameCycle_two_iff] at h1
    exact (O.vertexMk_eq_iff _ _).mpr h1
  invFun := Quotient.lift (fun s ↦ O.toRibbonGraph.vertexOf (s, 2)) fun s₁ s₂ h ↦
    O.toRibbonGraph.vertexOf_eq_vertexOf_iff.mpr ((rot_sameCycle_two_iff O s₁ s₂).mpr h)
  left_inv v := by
    obtain ⟨d, rfl⟩ := O.toRibbonGraph.vertexOf_surjective v
    exact (vertexOf_toRibbonGraph_eq_two O d).symm
  right_inv v := by
    obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
    rfl

/-- Evaluation of `O.toRibbonGraphVertexEquiv` on `(s, 2)`. -/
@[simp, grind =]
lemma toRibbonGraphVertexEquiv_vertexOf_two (O : Origami Sq) (s : Sq) :
    O.toRibbonGraphVertexEquiv (O.toRibbonGraph.vertexOf (s, 2)) = O.vertexMk s := by
  rw [toRibbonGraphVertexEquiv]; rfl

/-- Evaluation of `O.toRibbonGraphVertexEquiv.symm` on `O.vertexMk s`. -/
@[simp, grind =]
lemma toRibbonGraphVertexEquiv_symm_vertexMk (O : Origami Sq) (s : Sq) :
    O.toRibbonGraphVertexEquiv.symm (O.vertexMk s) = O.toRibbonGraph.vertexOf (s, 2) := by
  rw [toRibbonGraphVertexEquiv]; rfl

/-- Identification of the bottom-left dart vertex `vertexOf (s, 0)` with
`O.toRibbonGraphVertexEquiv.symm (O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s)))`. -/
lemma toRibbonGraph_vertexOf_zero (O : Origami Sq) (s : Sq) :
    O.toRibbonGraph.vertexOf (s, 0) =
      O.toRibbonGraphVertexEquiv.symm (O.vertexMk (O.σb⁻¹ (O.σa⁻¹ s))) := by
  rw [toRibbonGraphVertexEquiv_symm_vertexMk]
  exact vertexOf_toRibbonGraph_eq_two O (s, 0)

/-- `O.toRibbonGraph` has `Fintype.card O.Vertices` vertices. -/
@[simp]
lemma vertexCount_toRibbonGraph (O : Origami Sq) :
    O.toRibbonGraph.vertexCount = Fintype.card O.Vertices := by
  rw [O.toRibbonGraph.vertexCount_def]
  exact Fintype.card_congr O.toRibbonGraphVertexEquiv

/-- The degree of a vertex `v` in `O.toRibbonGraph` equals `4 * O.vertexRamification` of its
corresponding origami vertex. -/
@[simp]
lemma vertexDegree_toRibbonGraph (O : Origami Sq) (v : O.toRibbonGraph.Vertex) :
    O.toRibbonGraph.vertexDegree v = 4 * O.vertexRamification (O.toRibbonGraphVertexEquiv v) := by
  obtain ⟨w, rfl⟩ := O.toRibbonGraphVertexEquiv.symm.surjective v
  obtain ⟨s, rfl⟩ := O.vertexMk_surjective w
  rw [Equiv.apply_symm_apply, toRibbonGraphVertexEquiv_symm_vertexMk,
    O.toRibbonGraph.vertexDegree_vertexOf_eq_minimalPeriod, O.vertexRamification_vertexMk]
  have hper : ∀ n : ℕ, (O.toRibbonGraph.rot ^ (n : ℤ)) (s, 2) = (s, 2) ↔
      4 ∣ n ∧ (O.cornerPerm ^ ((n / 4 : ℕ) : ℤ)) s = s := fun n ↦ by
    constructor
    · intro hn
      obtain ⟨m, hm⟩ := four_dvd_of_rot_zpow_two_snd O hn
      have hn4 : 4 ∣ n := Int.natCast_dvd_natCast.mp ⟨m, hm⟩
      have hm_eq : m = ((n / 4 : ℕ) : ℤ) := by omega
      rw [hm_eq] at hm
      rw [hm, rot_zpow_four_mul_two, Prod.mk.injEq] at hn
      refine ⟨hn4, ?_⟩
      have hinv : ((O.cornerPerm ^ ((n / 4 : ℕ) : ℤ))⁻¹) s = s := by
        simpa [inv_zpow] using hn.1
      exact (Equiv.Perm.inv_eq_iff_eq.mp hinv).symm
    · rintro ⟨⟨q, hq⟩, hm⟩
      have hq' : n / 4 = q := by omega
      rw [hq'] at hm
      have hzn : (n : ℤ) = 4 * (q : ℤ) := by exact_mod_cast hq
      rw [hzn, rot_zpow_four_mul_two, Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      rw [inv_zpow, Equiv.Perm.inv_eq_iff_eq]
      exact hm.symm
  have hd1_z : (Function.minimalPeriod O.toRibbonGraph.rot (s, 2) : ℤ) ∣
      ((4 * Function.minimalPeriod O.cornerPerm s : ℕ) : ℤ) := by
    rw [O.toRibbonGraph.rot.minimalPeriod_dvd_iff_zpow_eq, hper]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by decide), ← O.cornerPerm.minimalPeriod_dvd_iff_zpow_eq]
  have hd1 : Function.minimalPeriod O.toRibbonGraph.rot (s, 2) ∣
      4 * Function.minimalPeriod O.cornerPerm s := Int.natCast_dvd.mp hd1_z
  have hd2 : 4 * Function.minimalPeriod O.cornerPerm s ∣
      Function.minimalPeriod O.toRibbonGraph.rot (s, 2) := by
    have hpt := (O.toRibbonGraph.rot.minimalPeriod_dvd_iff_zpow_eq (s, 2)
      (Function.minimalPeriod O.toRibbonGraph.rot (s, 2))).mp dvd_rfl
    rw [hper] at hpt
    obtain ⟨q, hq⟩ := hpt.1
    rw [hq, Nat.mul_div_cancel_left _ (by decide),
      ← O.cornerPerm.minimalPeriod_dvd_iff_zpow_eq] at hpt
    rw [hq]
    exact Nat.mul_dvd_mul_left 4 (Int.natCast_dvd.mp hpt.2)
  exact Nat.dvd_antisymm hd1 hd2

/-- The equilateral cone angle at vertex `v` of `O.toRibbonGraph` equals
`2 * π * O.vertexRamification (O.toRibbonGraphVertexEquiv v)`. -/
@[simp]
lemma equilateralVertexAngle_toRibbonGraph (O : Origami Sq) (v : O.toRibbonGraph.Vertex) :
    TauCeti.equilateralVertexAngle O.toRibbonGraph v =
      2 * Real.pi * (O.vertexRamification (O.toRibbonGraphVertexEquiv v) : ℝ) := by
  rw [TauCeti.equilateralVertexAngle_of_isRegularFaceMap O.toRibbonGraph
      (O.toRibbonGraph.isRegularFaceMap_iff 4 |>.mpr O.faceDegree_toRibbonGraph) v,
    TauCeti.regularPolygonInteriorAngle_def, vertexDegree_toRibbonGraph]
  push_cast
  ring

/-- The Euler characteristic of `O.toRibbonGraph` equals `|V(O)| - |Sq|`. -/
@[simp]
lemma eulerChar_toRibbonGraph (O : Origami Sq) :
    O.toRibbonGraph.eulerChar = (Fintype.card O.Vertices : ℤ) - (Fintype.card Sq : ℤ) := by
  rw [O.toRibbonGraph.eulerChar_def, vertexCount_toRibbonGraph, edgeCount_toRibbonGraph,
    faceCount_toRibbonGraph]
  push_cast
  ring

/-- On a nonempty finite square set, `O.toRibbonGraph.genus` equals `O.genus`. -/
@[simp]
lemma genus_toRibbonGraph [Nonempty Sq] (O : Origami Sq) :
    O.toRibbonGraph.genus = O.genus := by
  rw [O.toRibbonGraph.genus_def, eulerChar_toRibbonGraph, O.genus_of_nonempty]
  have hle : Fintype.card O.Vertices ≤ Fintype.card Sq := O.card_vertices_le_card
  omega

/-- `O.toRibbonGraph` is connected if and only if `O` is connected. -/
theorem isConnected_toRibbonGraph_iff (O : Origami Sq) :
    O.toRibbonGraph.IsConnected ↔ O.IsConnected := by
  rw [O.toRibbonGraph.isConnected_iff, O.isConnected_iff]
  constructor
  · rintro ⟨⟨⟨s₀, i₀⟩⟩, htrans⟩
    refine ⟨⟨s₀⟩, ⟨fun s₁ s₂ ↦ ?_⟩⟩
    obtain ⟨⟨g, hg⟩, hgs⟩ := htrans.exists_smul_eq (s₁, 0) (s₂, 0)
    let H : Subgroup (Equiv.Perm O.toRibbonGraph.D) :=
      { carrier := {τ | ∀ (s : Sq) (i : Fin 4), ∃ h ∈ O.monodromySubgroup, (τ (s, i)).1 = h s}
        one_mem' := by intro s i; exact ⟨1, Subgroup.one_mem _, rfl⟩
        mul_mem' := by
          intro τ₁ τ₂ h₁ h₂ s i
          obtain ⟨k₂, hk₂, hτ₂⟩ := h₂ s i
          obtain ⟨k₁, hk₁, hτ₁⟩ := h₁ (τ₂ (s, i)).1 (τ₂ (s, i)).2
          exact ⟨k₁ * k₂, Subgroup.mul_mem _ hk₁ hk₂,
            by rw [Equiv.Perm.mul_apply, hτ₁, hτ₂, Equiv.Perm.mul_apply]⟩
        inv_mem' := by
          intro τ h s i
          obtain ⟨k, hk, hτ⟩ := h (τ⁻¹ (s, i)).1 (τ⁻¹ (s, i)).2
          have happly : (τ (τ⁻¹ (s, i))).1 = s := congrArg Prod.fst (τ.apply_symm_apply (s, i))
          rw [hτ] at happly
          exact ⟨k⁻¹, Subgroup.inv_mem _ hk, (Equiv.Perm.inv_eq_iff_eq.mpr happly.symm).symm⟩ }
    have hle : O.toRibbonGraph.monodromyGroup ≤ H := by
      rw [O.toRibbonGraph.monodromyGroup_def, Subgroup.closure_le]
      rintro τ (rfl | rfl) s i
      · fin_cases i
        · exact ⟨O.σa⁻¹, O.σa_inv_mem_monodromySubgroup, rfl⟩
        · exact ⟨O.σb⁻¹, O.σb_inv_mem_monodromySubgroup, rfl⟩
        · exact ⟨O.σa, O.σa_mem_monodromySubgroup, rfl⟩
        · exact ⟨O.σb, O.σb_mem_monodromySubgroup, rfl⟩
      · fin_cases i
        · exact ⟨O.σb⁻¹, O.σb_inv_mem_monodromySubgroup, rfl⟩
        · exact ⟨O.σa, O.σa_mem_monodromySubgroup, rfl⟩
        · exact ⟨O.σb, O.σb_mem_monodromySubgroup, rfl⟩
        · exact ⟨O.σa⁻¹, O.σa_inv_mem_monodromySubgroup, rfl⟩
    obtain ⟨h, hh, hhs⟩ := hle hg s₁ 0
    have hgs' : (g (s₁, 0)).1 = s₂ := congrArg Prod.fst hgs
    exact ⟨⟨h, hh⟩, hgs'.symm ▸ hhs.symm⟩
  · rintro ⟨⟨s₀⟩, htrans⟩
    refine ⟨⟨(s₀, 0)⟩, ⟨fun d₁ d₂ ↦ ?_⟩⟩
    rcases d₁ with ⟨s₁, i₁⟩
    rcases d₂ with ⟨s₂, i₂⟩
    have hface : ∀ (s : Sq) (j : Fin 4),
        ∃ g ∈ O.toRibbonGraph.monodromyGroup, g (s, 0) = (s, j) := fun s j ↦
      ⟨O.toRibbonGraph.facePerm ^ (j : ℕ),
        Subgroup.pow_mem _ O.toRibbonGraph.facePerm_mem_monodromyGroup _, by
        rw [facePerm_pow_toRibbonGraph]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))⟩
    obtain ⟨g₁, hg₁, hg₁eq⟩ := hface s₁ i₁
    obtain ⟨g₂, hg₂, hg₂eq⟩ := hface s₂ i₂
    let K : Subgroup (Equiv.Perm Sq) :=
      { carrier := {h | ∀ s : Sq, ∃ g ∈ O.toRibbonGraph.monodromyGroup, g (s, 0) = (h s, 0)}
        one_mem' := by intro s; exact ⟨1, Subgroup.one_mem _, rfl⟩
        mul_mem' := by
          intro h₁ h₂ hh₁ hh₂ s
          obtain ⟨g₂', hg₂', h2⟩ := hh₂ s
          obtain ⟨g₁', hg₁', h1⟩ := hh₁ (h₂ s)
          exact ⟨g₁' * g₂', Subgroup.mul_mem _ hg₁' hg₂',
            by rw [Equiv.Perm.mul_apply, h2, h1, Equiv.Perm.mul_apply]⟩
        inv_mem' := by
          intro h hh s
          obtain ⟨g', hg', h0⟩ := hh (h⁻¹ s)
          exact ⟨g'⁻¹, Subgroup.inv_mem _ hg', by
            rw [Equiv.Perm.inv_eq_iff_eq, h0]
            exact Prod.ext (h.apply_symm_apply s).symm rfl⟩ }
    have hle : O.monodromySubgroup ≤ K := by
      rw [O.monodromySubgroup_def, Subgroup.closure_le]
      rintro h (rfl | rfl) s
      · refine ⟨O.toRibbonGraph.facePerm * O.toRibbonGraph.edgeRev * O.toRibbonGraph.facePerm,
          Subgroup.mul_mem _ (Subgroup.mul_mem _ O.toRibbonGraph.facePerm_mem_monodromyGroup
            O.toRibbonGraph.edgeRev_mem_monodromyGroup) O.toRibbonGraph.facePerm_mem_monodromyGroup,
          ?_⟩
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, facePerm_toRibbonGraph_apply O s 0,
          show (0 : Fin 4) + 1 = 1 from rfl, edgeRev_toRibbonGraph_apply O s 1,
          facePerm_toRibbonGraph_apply O (O.σa s) 3]
        rfl
      · refine ⟨O.toRibbonGraph.edgeRev * (O.toRibbonGraph.facePerm ^ 2),
          Subgroup.mul_mem _ O.toRibbonGraph.edgeRev_mem_monodromyGroup
            (Subgroup.pow_mem _ O.toRibbonGraph.facePerm_mem_monodromyGroup 2), ?_⟩
        rw [Equiv.Perm.mul_apply, pow_two, Equiv.Perm.mul_apply,
          facePerm_toRibbonGraph_apply O s 0, show (0 : Fin 4) + 1 = 1 from rfl,
          facePerm_toRibbonGraph_apply O s 1, show (1 : Fin 4) + 1 = 2 from rfl,
          edgeRev_toRibbonGraph_apply O s 2]
    obtain ⟨⟨h, hh⟩, hhs⟩ := htrans.exists_smul_eq s₁ s₂
    obtain ⟨g, hg, hgs⟩ := hle hh s₁
    rw [show h s₁ = s₂ from hhs] at hgs
    refine ⟨⟨g₂ * g * g₁⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hg₂ hg)
      (Subgroup.inv_mem _ hg₁)⟩, ?_⟩
    change g₂ (g (g₁⁻¹ (s₁, i₁))) = (s₂, i₂)
    rw [show g₁⁻¹ (s₁, i₁) = (s₁, 0) from (Equiv.Perm.inv_eq_iff_eq.mpr hg₁eq.symm), hgs, hg₂eq]

/-- Connectedness of `O` implies connectedness of `O.toRibbonGraph`. -/
lemma toRibbonGraph_isConnected (O : Origami Sq) (hconn : O.IsConnected) :
    O.toRibbonGraph.IsConnected :=
  O.isConnected_toRibbonGraph_iff.mpr hconn

end ToRibbonGraph

noncomputable section

/-! ### 2. Equilateral Translation Surface `Origami.Surface` -/

section SurfaceCarrier

variable {Sq : Type} [Fintype Sq] [DecidableEq Sq]

/-- The equilateral translation surface associated to a connected finite origami `O`, realized as
`TauCeti.EquilateralSurface O.toRibbonGraph (O.toRibbonGraph_isConnected hconn)`. -/
@[expose] def Surface (O : Origami Sq) (hconn : O.IsConnected) : Type :=
  TauCeti.EquilateralSurface O.toRibbonGraph (O.toRibbonGraph_isConnected hconn)

/-- Definitional identification of `O.Surface hconn` with `TauCeti.EquilateralSurface`. -/
lemma surface_def (O : Origami Sq) (hconn : O.IsConnected) :
    O.Surface hconn =
      TauCeti.EquilateralSurface O.toRibbonGraph (O.toRibbonGraph_isConnected hconn) := rfl

/-- Quotient topology on `O.Surface hconn`. -/
instance instTopologicalSpaceSurface (O : Origami Sq) (hconn : O.IsConnected) :
    TopologicalSpace (O.Surface hconn) :=
  inferInstanceAs (TopologicalSpace (TauCeti.EquilateralSurface _ _))

/-- Compactness of `O.Surface hconn`. -/
instance instCompactSpaceSurface (O : Origami Sq) (hconn : O.IsConnected) :
    CompactSpace (O.Surface hconn) :=
  inferInstanceAs (CompactSpace (TauCeti.EquilateralSurface _ _))

/-- Hausdorffness of `O.Surface hconn`. -/
instance instT2SpaceSurface (O : Origami Sq) (hconn : O.IsConnected) :
    T2Space (O.Surface hconn) :=
  inferInstanceAs (T2Space (TauCeti.EquilateralSurface _ _))

/-- Path-connectedness of `O.Surface hconn`. -/
instance instPathConnectedSpaceSurface (O : Origami Sq) (hconn : O.IsConnected) :
    PathConnectedSpace (O.Surface hconn) :=
  inferInstanceAs (PathConnectedSpace (TauCeti.EquilateralSurface _ _))

/-- Connectedness of `O.Surface hconn`. -/
instance instConnectedSpaceSurface (O : Origami Sq) (hconn : O.IsConnected) :
    ConnectedSpace (O.Surface hconn) :=
  inferInstanceAs (ConnectedSpace (TauCeti.EquilateralSurface _ _))

/-- Second-countability of `O.Surface hconn`. -/
instance instSecondCountableTopologySurface (O : Origami Sq) (hconn : O.IsConnected) :
    SecondCountableTopology (O.Surface hconn) :=
  inferInstanceAs (SecondCountableTopology (TauCeti.EquilateralSurface _ _))

/-- Finite CW-complex structure on `O.Surface hconn`. -/
instance instFiniteCWTypeSurface (O : Origami Sq) (hconn : O.IsConnected) :
    TauCeti.FiniteCWType (O.Surface hconn) :=
  inferInstanceAs (TauCeti.FiniteCWType (TauCeti.EquilateralSurface _ _))

/-- `ChartedSpace ℂ` structure on `O.Surface hconn` from `TauCeti.equilateralChartedSpace`. -/
@[expose, instance_reducible]
def surfaceChartedSpace (O : Origami Sq) (hconn : O.IsConnected) :
    ChartedSpace ℂ (O.Surface hconn) :=
  TauCeti.equilateralChartedSpace (O.toRibbonGraph_isConnected hconn)
    O.three_le_faceDegree_toRibbonGraph

/-- `C^1` manifold structure on `O.Surface hconn`. -/
lemma surfaceIsManifold (O : Origami Sq) (hconn : O.IsConnected) :
    @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 (O.Surface hconn) _ (O.surfaceChartedSpace hconn) :=
  TauCeti.equilateralIsManifold (O.toRibbonGraph_isConnected hconn)
    O.three_le_faceDegree_toRibbonGraph

/-- Canonical `TauCeti.EuclideanConeSurface` metric structure on `O.Surface hconn`. -/
def surfaceConeSurface (O : Origami Sq) (hconn : O.IsConnected) :
    @TauCeti.EuclideanConeSurface (O.Surface hconn) _ (O.surfaceChartedSpace hconn)
      (O.surfaceIsManifold hconn) :=
  TauCeti.equilateralConeSurface (O.toRibbonGraph_isConnected hconn)
    O.three_le_faceDegree_toRibbonGraph

/-- Canonical embedding of origami vertices `O.Vertices` into `O.Surface hconn`. -/
@[expose] def surfaceVertexPoint (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    O.Surface hconn :=
  TauCeti.vertexPoint (hconn := O.toRibbonGraph_isConnected hconn)
    (O.toRibbonGraphVertexEquiv.symm v)

/-- Definitional formula for `O.surfaceVertexPoint`. -/
lemma surfaceVertexPoint_def (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    O.surfaceVertexPoint hconn v =
      TauCeti.vertexPoint (hconn := O.toRibbonGraph_isConnected hconn)
        (O.toRibbonGraphVertexEquiv.symm v) := rfl

/-- Injectivity of `O.surfaceVertexPoint hconn`. -/
lemma surfaceVertexPoint_injective (O : Origami Sq) (hconn : O.IsConnected) :
    Function.Injective (O.surfaceVertexPoint hconn) :=
  TauCeti.vertexPoint_injective.comp O.toRibbonGraphVertexEquiv.symm.injective

/-- Canonical embedding of square centers `Sq` into `O.Surface hconn`. -/
@[expose] def surfaceFaceCenter (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    O.Surface hconn :=
  TauCeti.faceCenter (hconn := O.toRibbonGraph_isConnected hconn) (O.toRibbonGraphFaceEquiv.symm s)

/-- Definitional formula for `O.surfaceFaceCenter`. -/
lemma surfaceFaceCenter_def (O : Origami Sq) (hconn : O.IsConnected) (s : Sq) :
    O.surfaceFaceCenter hconn s =
      TauCeti.faceCenter (hconn := O.toRibbonGraph_isConnected hconn)
        (O.toRibbonGraphFaceEquiv.symm s) := rfl

/-- Injectivity of `O.surfaceFaceCenter hconn`. -/
lemma surfaceFaceCenter_injective (O : Origami Sq) (hconn : O.IsConnected) :
    Function.Injective (O.surfaceFaceCenter hconn) :=
  TauCeti.faceCenter_injective.comp O.toRibbonGraphFaceEquiv.symm.injective

/-- Topological Euler characteristic of `O.Surface hconn`: `|V(O)| - |Sq| = 2 - 2 g(O)`. -/
@[simp]
lemma eulerChar_surface (O : Origami Sq) (hconn : O.IsConnected) :
    TauCeti.eulerChar (O.Surface hconn) =
      (Fintype.card O.Vertices : ℤ) - (Fintype.card Sq : ℤ) := by
  change TauCeti.eulerChar
    (TauCeti.EquilateralSurface O.toRibbonGraph (O.toRibbonGraph_isConnected hconn)) = _
  rw [TauCeti.eulerChar_equilateralSurface, O.eulerChar_toRibbonGraph]

/-- Cone angle at `O.surfaceVertexPoint hconn v` equals `2 * π * O.vertexRamification v`. -/
@[simp]
lemma coneAngle_surfaceVertexPoint (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    @TauCeti.EuclideanConeSurface.coneAngle _ _ (O.surfaceChartedSpace hconn)
        (O.surfaceIsManifold hconn) (O.surfaceConeSurface hconn)
        (O.surfaceVertexPoint hconn v) =
      2 * Real.pi * (O.vertexRamification v : ℝ) := by
  rw [surfaceVertexPoint_def, surfaceConeSurface,
    TauCeti.equilateralConeSurface_coneAngle_vertexPoint, O.equilateralVertexAngle_toRibbonGraph,
    Equiv.apply_symm_apply]

/-- Discrete Gauss--Bonnet total curvature of `O.Surface hconn`. -/
@[simp]
lemma totalCurvature_surface (O : Origami Sq) (hconn : O.IsConnected) :
    @TauCeti.EuclideanConeSurface.totalCurvature _ _ (O.surfaceChartedSpace hconn)
        (O.surfaceIsManifold hconn) (O.surfaceConeSurface hconn) =
      2 * Real.pi * ((Fintype.card O.Vertices : ℝ) - (Fintype.card Sq : ℝ)) := by
  change @TauCeti.EuclideanConeSurface.totalCurvature _ _
      (TauCeti.equilateralChartedSpace (O.toRibbonGraph_isConnected hconn)
        O.three_le_faceDegree_toRibbonGraph)
      (TauCeti.equilateralIsManifold (O.toRibbonGraph_isConnected hconn)
        O.three_le_faceDegree_toRibbonGraph)
      (TauCeti.equilateralConeSurface (O.toRibbonGraph_isConnected hconn)
        O.three_le_faceDegree_toRibbonGraph) = _
  rw [TauCeti.equilateralConeSurface_totalCurvature, O.eulerChar_toRibbonGraph]
  push_cast
  ring

end SurfaceCarrier

end

end Origami
end Dynamics
