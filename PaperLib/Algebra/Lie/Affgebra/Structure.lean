module

public import PaperLib.Algebra.NonAssociative.Biderivation.Commuting
public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import PaperLib.Algebra.Lie.Affgebra.Basic
public import TauCeti.Algebra.Lie.AffineLine

import Mathlib.Tactic.Abel

/-!
# Coordinate Realizations, Lie Subaffgebras, and Canonical Lie Affgebras

This module develops coordinate realizations of Lie affgebras
(`LieAlgebra.LieAffgebra.CoordLieAffgebra`), the structural generalized derivation identity
(`LieAlgebra.IsStructEnd`), quasicentroid and centroid criteria, coordinate characterization of Lie
affgebra homomorphisms (`LieAlgebra.LieAffgebra.CoordLieAffgebra.hom_iff`), Lie subaffgebras
(`LieAlgebra.IsLieSubaffgebra`, `LieAlgebra.LieSubaffgebra`) and their coordinate characterization,
the canonical Lie affgebra (`LieAlgebra.LieAffgebra.CanonicalLieAffgebra`), and explicit
examples on `TauCeti.LieAlgebra.AffineLine`.

## Main declarations

- `LieAlgebra.IsStructEnd`, `LieAlgebra.isStructEnd_def`, `LieAlgebra.isStructEnd_iff`,
  `LieAlgebra.IsStructEnd.lie_eq`, `LieAlgebra.IsStructEnd.isQuasiCentroidMap`,
  `LieAlgebra.IsStructEnd.lie_self_apply`,
  `LieAlgebra.IsStructEnd.isLieDerivation_sub_iff_isCentroidMap`: structural generalized derivation
  pairs $(\kappa, \lambda)$ on a Lie algebra and their quasicentroid / centroid relations.
- `LieAlgebra.LieAffgebra.CoordLieAffgebra`,
  `LieAlgebra.LieAffgebra.CoordLieAffgebra.instLieAffgebra`,
  `LieAlgebra.LieAffgebra.structKappa`, `LieAlgebra.LieAffgebra.structLambda`,
  `LieAlgebra.LieAffgebra.structConst`, `LieAlgebra.LieAffgebra.coordEquiv`,
  `LieAlgebra.LieAffgebra.CoordLieAffgebra.hom_iff`,
  `LieAlgebra.LieAffgebra.CoordLieAffgebra.homOfCoord`: coordinate realization
  $\mathfrak{a}(\mathfrak{g}; \kappa, \lambda, s)$, structural endomorphisms at an arbitrary
  basepoint, coordinate equivalence, and homomorphism characterization.
- `LieAlgebra.IsLieSubaffgebra`, `LieAlgebra.LieSubaffgebra`,
  `LieAlgebra.LieAffgebra.CoordLieAffgebra.isLieSubaffgebra_vadd_iff`,
  `LieAlgebra.LieAffgebra.CoordLieAffgebra.subaffgebraEquiv`: Lie subaffgebras and their coordinate
  characterization $a + \mathfrak{h}$.
- `LieAlgebra.LieAffgebra.CanonicalLieAffgebra`,
  `LieAlgebra.LieAffgebra.CanonicalLieAffgebra.affBracket_apply`: the canonical Lie affgebra
  $\mathfrak{a}_{\mathrm{can}}(\mathfrak{g})$.
- `LieAlgebra.LieAffgebra.CanonicalLieAffgebra.affineLine_affBracket_dilation_translation`,
  `LieAlgebra.LieAffgebra.CanonicalLieAffgebra.affineLine_idempotent`,
  `LieAlgebra.LieAffgebra.CanonicalLieAffgebra.affineLine_isLieSubaffgebra_translationIdeal`:
  explicit examples on `TauCeti.LieAlgebra.AffineLine ℚ`.
-/

@[expose] public section

open AbelianHeap PaperLib.AbelianHeap

namespace LieAlgebra

section StructuralEndomorphisms

variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

/-- A pair `(κ, lam)` of `k`-linear endomorphisms of a Lie algebra `g` satisfies the **structural
generalized derivation identity** if `lam ⁅x, y⁆ = ⁅lam x, y⁆ - ⁅x, κ y⁆ + ⁅x, lam y⁆` for all
`x, y : g`. -/
def IsStructEnd (κ lam : Module.End k g) : Prop :=
  ∀ x y : g, lam ⁅x, y⁆ = ⁅lam x, y⁆ - ⁅x, κ y⁆ + ⁅x, lam y⁆

/-- Propositional unfolding of `LieAlgebra.IsStructEnd`. -/
theorem isStructEnd_def (κ lam : Module.End k g) :
    IsStructEnd κ lam = (∀ x y : g, lam ⁅x, y⁆ = ⁅lam x, y⁆ - ⁅x, κ y⁆ + ⁅x, lam y⁆) := rfl

/-- Characterization of `LieAlgebra.IsStructEnd`. -/
theorem isStructEnd_iff {κ lam : Module.End k g} :
    IsStructEnd κ lam ↔ ∀ x y : g, lam ⁅x, y⁆ = ⁅lam x, y⁆ - ⁅x, κ y⁆ + ⁅x, lam y⁆ := Iff.rfl

/-- Equal scalar multiples `(γ • id, γ • id)` satisfy `IsStructEnd`. -/
theorem isStructEnd_diag_smul_id (γ : k) :
    IsStructEnd (γ • (LinearMap.id : Module.End k g)) (γ • (LinearMap.id : Module.End k g)) := by
  intro x y
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_lie, lie_smul]
  abel

/-- The identity pair `(id, id)` satisfies `IsStructEnd`. -/
theorem isStructEnd_id_id :
    IsStructEnd (LinearMap.id : Module.End k g) (LinearMap.id : Module.End k g) := by
  intro x y
  simp only [LinearMap.id_apply]
  abel

/-- Every `κ` participating in a structural pair `(κ, lam)` belongs to the quasicentroid of
`CommutatorRing g`: `⁅κ x, y⁆ = ⁅x, κ y⁆` for all `x, y : g`. -/
theorem IsStructEnd.lie_eq {κ lam : Module.End k g} (h : IsStructEnd κ lam) (x y : g) :
    ⁅κ x, y⁆ = ⁅x, κ y⁆ := by
  have h1 := h x y
  have h2 := h y x
  have hsum : lam (⁅x, y⁆ + ⁅y, x⁆) = (⁅lam x, y⁆ - ⁅x, κ y⁆ + ⁅x, lam y⁆) +
      (⁅lam y, x⁆ - ⁅y, κ x⁆ + ⁅y, lam x⁆) := by
    rw [map_add, h1, h2]
  rw [← lie_skew x y, neg_add_cancel, map_zero] at hsum
  have hsym1 : ⁅lam y, x⁆ = -⁅x, lam y⁆ := (lie_skew (lam y) x).symm
  have hsym2 : ⁅y, lam x⁆ = -⁅lam x, y⁆ := (lie_skew y (lam x)).symm
  have hsym3 : ⁅y, κ x⁆ = -⁅κ x, y⁆ := (lie_skew y (κ x)).symm
  rw [hsym1, hsym2, hsym3] at hsum
  have hzero : ⁅κ x, y⁆ - ⁅x, κ y⁆ = 0 := by
    calc ⁅κ x, y⁆ - ⁅x, κ y⁆
        = (⁅lam x, y⁆ - ⁅x, κ y⁆ + ⁅x, lam y⁆) +
            (-⁅x, lam y⁆ - -⁅κ x, y⁆ + -⁅lam x, y⁆) := by abel
      _ = 0 := hsum.symm
  exact sub_eq_zero.mp hzero

/-- Bridge to `PaperLib.NonAssocRing.IsQuasiCentroidMap` on `CommutatorRing g`. -/
theorem IsStructEnd.isQuasiCentroidMap {κ lam : Module.End k g} (h : IsStructEnd κ lam) :
    PaperLib.NonAssocRing.IsQuasiCentroidMap (toCommutatorRingEnd κ) := by
  rw [PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
  intro x y
  exact h.lie_eq x y

/-- Diagonal centrality `⁅x, κ x⁆ = 0` holds over any commutative ring `k` for every structural
endomorphism pair `(κ, lam)`. -/
theorem IsStructEnd.lie_self_apply {κ lam : Module.End k g}
    (h : IsStructEnd κ lam) (x : g) : ⁅x, κ x⁆ = 0 := by
  have h1 := h x x
  rw [lie_self, map_zero] at h1
  have hsk : ⁅lam x, x⁆ + ⁅x, lam x⁆ = 0 := by
    rw [← lie_skew x (lam x)]
    abel
  calc ⁅x, κ x⁆
      = (⁅lam x, x⁆ + ⁅x, lam x⁆) - (⁅lam x, x⁆ - ⁅x, κ x⁆ + ⁅x, lam x⁆) := by abel
    _ = 0 := by rw [hsk, ← h1, sub_self]

/-- The structural identity difference `(lam - κ)` satisfies the commutator discrepancy
`⁅x, (lam - κ) y⁆ - ⁅y, (lam - κ) x⁆ - (lam - κ) ⁅x, y⁆ = κ ⁅x, y⁆ - ⁅κ x, y⁆`, so `lam - κ`
is a Lie derivation (`IsDeltaDerivation 1 (lam - κ)`) if and only if `κ` belongs to the centroid of
`CommutatorRing g`. -/
theorem IsStructEnd.isLieDerivation_sub_iff_isCentroidMap {κ lam : Module.End k g}
    (h : IsStructEnd κ lam) :
    IsDeltaDerivation (1 : k) (lam - κ) ↔ NonAssocRing.IsCentroidMap (toCommutatorRingEnd κ) := by
  have hdiff : ∀ x y : g,
      (lam - κ) ⁅x, y⁆ - (⁅(lam - κ) x, y⁆ + ⁅x, (lam - κ) y⁆) = ⁅κ x, y⁆ - κ ⁅x, y⁆ := by
    intro x y
    simp only [LinearMap.sub_apply, sub_lie, lie_sub, h x y, h.lie_eq x y]
    abel
  rw [isDeltaDerivation_iff, NonAssocRing.isCentroidMap_iff]
  constructor
  · intro hd x y
    have hxy := hd x y
    rw [one_smul] at hxy
    have heq := hdiff x y
    rw [hxy, sub_self] at heq
    have h1 : κ (x * y) = ((toCommutatorRingEnd κ x : CommutatorRing g) * y : CommutatorRing g) :=
      (sub_eq_zero.mp heq.symm).symm
    have h2 : κ (x * y) = (x : CommutatorRing g) * toCommutatorRingEnd κ y :=
      h1.trans (h.lie_eq x y)
    exact ⟨h1, h2⟩
  · intro hc x y
    rw [one_smul]
    have h1 : ⁅κ x, y⁆ = κ ⁅x, y⁆ := (hc x y).1.symm
    have heq := hdiff x y
    rw [h1, sub_self] at heq
    exact sub_eq_zero.mp heq

end StructuralEndomorphisms

section CoordinateLieAffgebras

namespace LieAffgebra

/-- Coordinate Lie affgebra $\mathfrak{a}(\mathfrak{g}; \kappa, \lambda, s)$ built from a Lie
algebra `g`, structural endomorphisms `κ, lam : Module.End k g`, and constant term `s : g` with
bracket `{x, y} = ⁅x, y⁆ + κ x + lam (y - x) + s`. -/
@[ext]
structure CoordLieAffgebra (k g : Type*) where
  /-- Underlying vector of `g`. -/
  val : g

namespace CoordLieAffgebra

/-- Equivalence between `g` and `CoordLieAffgebra k g`. -/
def ofCoord (k g : Type*) : g ≃ CoordLieAffgebra k g where
  toFun := CoordLieAffgebra.mk
  invFun := CoordLieAffgebra.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem ofCoord_apply {k g : Type*} (x : g) : (ofCoord k g x).val = x := rfl

@[simp, grind =]
theorem ofCoord_symm_apply {k g : Type*} (x : CoordLieAffgebra k g) :
    (ofCoord k g).symm x = x.val := rfl

section AddGroup
variable {k g : Type*} [AddCommGroup g]

/-- Additive abelian group structure on `CoordLieAffgebra k g` transported from `g`. -/
instance instAddCommGroup : AddCommGroup (CoordLieAffgebra k g) :=
  (ofCoord k g).symm.addCommGroup

@[simp, grind =]
theorem val_zero : (0 : CoordLieAffgebra k g).val = 0 := rfl

@[simp, grind =]
theorem val_add (x y : CoordLieAffgebra k g) : (x + y).val = x.val + y.val := rfl

@[simp, grind =]
theorem val_sub (x y : CoordLieAffgebra k g) : (x - y).val = x.val - y.val := rfl

@[simp, grind =]
theorem val_neg (x : CoordLieAffgebra k g) : (-x).val = -x.val := rfl

variable (k g) in
/-- Additive equivalence between `CoordLieAffgebra k g` and `g`. -/
def addEquivCoord : CoordLieAffgebra k g ≃+ g where
  toEquiv := (ofCoord k g).symm
  map_add' _ _ := rfl

end AddGroup

section ModuleStruct
variable {k g : Type*} [CommRing k] [AddCommGroup g] [Module k g]

/-- `k`-module structure on `CoordLieAffgebra k g` transported from `g`. -/
instance instModule : Module k (CoordLieAffgebra k g) :=
  (addEquivCoord k g).module k

@[simp, grind =]
theorem val_smul (c : k) (x : CoordLieAffgebra k g) : (c • x).val = c • x.val := rfl

variable (k g) in
/-- `k`-linear equivalence between `g` and `CoordLieAffgebra k g`. -/
def linearEquiv : g ≃ₗ[k] CoordLieAffgebra k g where
  __ := ofCoord k g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem linearEquiv_apply (x : g) : (linearEquiv k g x).val = x := rfl

@[simp, grind =]
theorem linearEquiv_symm_apply (x : CoordLieAffgebra k g) : (linearEquiv k g).symm x = x.val := rfl

/-- Canonical `HeapAffineSpace` structure on `CoordLieAffgebra k g` as a self-torsor. -/
instance instHeapAffineSpace : HeapAffineSpace k (CoordLieAffgebra k g) :=
  AddTorsor.toHeapAffineSpace k (CoordLieAffgebra k g) (CoordLieAffgebra k g)

@[simp, grind =]
theorem val_heapOp (x y z : CoordLieAffgebra k g) :
    (heapOp x y z).val = x.val - y.val + z.val := rfl

/-- Coordinate formula for the ternary affine action on `CoordLieAffgebra k g`. -/
@[grind =]
theorem val_affAct (c : k) (x y : CoordLieAffgebra k g) :
    (HeapAffineSpace.affAct c x y).val = x.val + c • (y.val - x.val) := by
  change c • (y.val - x.val) + x.val = x.val + c • (y.val - x.val)
  abel

end ModuleStruct

/-- Construct the coordinate `LieAffgebra` structure on `CoordLieAffgebra k g` from any structural
pair `(κ, lam)` satisfying `LieAlgebra.IsStructEnd κ lam` and constant `s : g`. -/
@[instance_reducible]
def instLieAffgebra {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    {κ lam : Module.End k g} (h : IsStructEnd κ lam) (s : g) :
    LieAffgebra k (CoordLieAffgebra k g) where
  affBracket x y :=
    ⟨⁅x.val, y.val⁆ + κ x.val + lam (y.val - x.val) + s⟩
  affBracket_heapOp_left x₁ x₂ x₃ y := CoordLieAffgebra.ext (by
    simp only [val_heapOp, sub_lie, add_lie, map_add, map_sub]
    abel)
  affBracket_heapOp_right x y₁ y₂ y₃ := CoordLieAffgebra.ext (by
    simp only [val_heapOp, lie_sub, lie_add, map_add, map_sub]
    abel)
  affBracket_affAct_left c x₁ x₂ y := CoordLieAffgebra.ext (by
    simp only [val_affAct, add_lie, smul_lie, sub_lie, map_add, map_sub, map_smul, smul_sub,
      smul_add]
    abel)
  affBracket_affAct_right c x y₁ y₂ := CoordLieAffgebra.ext (by
    simp only [val_affAct, lie_add, lie_smul, lie_sub, map_add, map_sub, map_smul, smul_sub,
      smul_add]
    abel)
  affBracket_antisymm x y := CoordLieAffgebra.ext (by
    simp only [val_heapOp, lie_self, sub_self, map_zero, add_zero, map_sub]
    rw [← lie_skew x.val y.val]
    abel)
  affBracket_jacobi x y z := CoordLieAffgebra.ext (by
    have hdiag : ∀ a : g, ⁅a, κ a⁆ = 0 := h.lie_self_apply
    have hterm : ∀ a b c : g,
        ⁅a, ⁅b, c⁆ + κ b + lam (c - b) + s⁆ + κ a +
          lam (⁅b, c⁆ + κ b + lam (c - b) + s - a) + s -
        (⁅a, ⁅a, a⁆ + κ a + lam (a - a) + s⁆ + κ a +
          lam (⁅a, a⁆ + κ a + lam (a - a) + s - a) + s) =
        ⁅a, ⁅b, c⁆⁆ + ⁅a, κ (b - a)⁆ + ⁅a, lam (c - b)⁆ +
          lam ⁅b, c⁆ + lam (κ (b - a)) + lam (lam (c - b)) := by
      intro a b c
      simp only [lie_self, sub_self, map_zero, add_zero, zero_add, hdiag a, lie_add, lie_sub,
        map_add, map_sub]
      abel
    simp only [val_heapOp]
    have hsub1 := hterm x.val y.val z.val
    have hsub2 := hterm y.val z.val x.val
    have hsub3 := hterm z.val x.val y.val
    have hj_cyc : ⁅x.val, ⁅y.val, z.val⁆⁆ + ⁅y.val, ⁅z.val, x.val⁆⁆ +
        ⁅z.val, ⁅x.val, y.val⁆⁆ = 0 := by
      have hl := leibniz_lie x.val y.val z.val
      have h1 : ⁅z.val, ⁅x.val, y.val⁆⁆ = -⁅⁅x.val, y.val⁆, z.val⁆ := (lie_skew _ _).symm
      have h2 : ⁅z.val, x.val⁆ = -⁅x.val, z.val⁆ := (lie_skew _ _).symm
      rw [h1, h2, lie_neg, hl]
      abel
    have hcyc_k : lam (κ (y.val - x.val)) + lam (κ (z.val - y.val)) +
        lam (κ (x.val - z.val)) = 0 := by
      rw [← map_add, ← map_add, ← map_add, ← map_add]
      have h0 : y.val - x.val + (z.val - y.val) + (x.val - z.val) = 0 := by abel
      rw [h0, map_zero, map_zero]
    have hcyc_l : lam (lam (z.val - y.val)) + lam (lam (x.val - z.val)) +
        lam (lam (y.val - x.val)) = 0 := by
      rw [← map_add, ← map_add, ← map_add, ← map_add]
      have h0 : z.val - y.val + (x.val - z.val) + (y.val - x.val) = 0 := by abel
      rw [h0, map_zero, map_zero]
    have hswap : ∀ a b : g, ⁅a, κ b⁆ = -⁅b, κ a⁆ := fun a b ↦ by
      calc ⁅a, κ b⁆ = ⁅κ a, b⁆ := (h.lie_eq a b).symm
        _ = -⁅b, κ a⁆ := (lie_skew (κ a) b).symm
    have hstr_xy : ⁅x.val, κ (y.val - x.val)⁆ + ⁅y.val, κ (z.val - y.val)⁆ +
        ⁅z.val, κ (x.val - z.val)⁆ +
        (⁅x.val, lam (z.val - y.val)⁆ + ⁅y.val, lam (x.val - z.val)⁆ +
          ⁅z.val, lam (y.val - x.val)⁆) +
        (lam ⁅y.val, z.val⁆ + lam ⁅z.val, x.val⁆ + lam ⁅x.val, y.val⁆) = 0 := by
      rw [h y.val z.val, h z.val x.val, h x.val y.val]
      simp only [map_sub, lie_sub]
      have hl_yx : ⁅z.val, lam y.val⁆ = -⁅lam y.val, z.val⁆ := (lie_skew _ _).symm
      have hl_zy : ⁅x.val, lam z.val⁆ = -⁅lam z.val, x.val⁆ := (lie_skew _ _).symm
      have hl_xz : ⁅y.val, lam x.val⁆ = -⁅lam x.val, y.val⁆ := (lie_skew _ _).symm
      rw [hdiag x.val, hdiag y.val, hdiag z.val, hl_yx, hl_zy, hl_xz,
        hswap x.val y.val, hswap y.val z.val, hswap z.val x.val]
      abel
    have htotal :
        ((⁅x.val, ⁅y.val, z.val⁆ + κ y.val + lam (z.val - y.val) + s⁆ + κ x.val +
            lam (⁅y.val, z.val⁆ + κ y.val + lam (z.val - y.val) + s - x.val) + s) -
          (⁅x.val, ⁅x.val, x.val⁆ + κ x.val + lam (x.val - x.val) + s⁆ + κ x.val +
            lam (⁅x.val, x.val⁆ + κ x.val + lam (x.val - x.val) + s - x.val) + s)) +
        ((⁅y.val, ⁅z.val, x.val⁆ + κ z.val + lam (x.val - z.val) + s⁆ + κ y.val +
            lam (⁅z.val, x.val⁆ + κ z.val + lam (x.val - z.val) + s - y.val) + s) -
          (⁅y.val, ⁅y.val, y.val⁆ + κ y.val + lam (y.val - y.val) + s⁆ + κ y.val +
            lam (⁅y.val, y.val⁆ + κ y.val + lam (y.val - y.val) + s - y.val) + s)) +
        ((⁅z.val, ⁅x.val, y.val⁆ + κ x.val + lam (y.val - x.val) + s⁆ + κ z.val +
            lam (⁅x.val, y.val⁆ + κ x.val + lam (y.val - x.val) + s - z.val) + s) -
          (⁅z.val, ⁅z.val, z.val⁆ + κ z.val + lam (z.val - z.val) + s⁆ + κ z.val +
            lam (⁅z.val, z.val⁆ + κ z.val + lam (z.val - z.val) + s - z.val) + s)) = 0 := by
      rw [hsub1, hsub2, hsub3]
      calc (⁅x.val, ⁅y.val, z.val⁆⁆ + ⁅x.val, κ (y.val - x.val)⁆ +
              ⁅x.val, lam (z.val - y.val)⁆ + lam ⁅y.val, z.val⁆ + lam (κ (y.val - x.val)) +
              lam (lam (z.val - y.val))) +
            (⁅y.val, ⁅z.val, x.val⁆⁆ + ⁅y.val, κ (z.val - y.val)⁆ +
              ⁅y.val, lam (x.val - z.val)⁆ + lam ⁅z.val, x.val⁆ + lam (κ (z.val - y.val)) +
              lam (lam (x.val - z.val))) +
            (⁅z.val, ⁅x.val, y.val⁆⁆ + ⁅z.val, κ (x.val - z.val)⁆ +
              ⁅z.val, lam (y.val - x.val)⁆ + lam ⁅x.val, y.val⁆ + lam (κ (x.val - z.val)) +
              lam (lam (y.val - x.val)))
          = (⁅x.val, ⁅y.val, z.val⁆⁆ + ⁅y.val, ⁅z.val, x.val⁆⁆ + ⁅z.val, ⁅x.val, y.val⁆⁆) +
            (⁅x.val, κ (y.val - x.val)⁆ + ⁅y.val, κ (z.val - y.val)⁆ +
              ⁅z.val, κ (x.val - z.val)⁆ +
              (⁅x.val, lam (z.val - y.val)⁆ + ⁅y.val, lam (x.val - z.val)⁆ +
                ⁅z.val, lam (y.val - x.val)⁆) +
              (lam ⁅y.val, z.val⁆ + lam ⁅z.val, x.val⁆ + lam ⁅x.val, y.val⁆)) +
            (lam (κ (y.val - x.val)) + lam (κ (z.val - y.val)) + lam (κ (x.val - z.val))) +
            (lam (lam (z.val - y.val)) + lam (lam (x.val - z.val)) +
              lam (lam (y.val - x.val))) := by abel
        _ = 0 := by rw [hj_cyc, hstr_xy, hcyc_k, hcyc_l]; abel
    calc _ = (((⁅x.val, ⁅y.val, z.val⁆ + κ y.val + lam (z.val - y.val) + s⁆ + κ x.val +
                lam (⁅y.val, z.val⁆ + κ y.val + lam (z.val - y.val) + s - x.val) + s) -
              (⁅x.val, ⁅x.val, x.val⁆ + κ x.val + lam (x.val - x.val) + s⁆ + κ x.val +
                lam (⁅x.val, x.val⁆ + κ x.val + lam (x.val - x.val) + s - x.val) + s)) +
            ((⁅y.val, ⁅z.val, x.val⁆ + κ z.val + lam (x.val - z.val) + s⁆ + κ y.val +
                lam (⁅z.val, x.val⁆ + κ z.val + lam (x.val - z.val) + s - y.val) + s) -
              (⁅y.val, ⁅y.val, y.val⁆ + κ y.val + lam (y.val - y.val) + s⁆ + κ y.val +
                lam (⁅y.val, y.val⁆ + κ y.val + lam (y.val - y.val) + s - y.val) + s)) +
            ((⁅z.val, ⁅x.val, y.val⁆ + κ x.val + lam (y.val - x.val) + s⁆ + κ z.val +
                lam (⁅x.val, y.val⁆ + κ x.val + lam (y.val - x.val) + s - z.val) + s) -
              (⁅z.val, ⁅z.val, z.val⁆ + κ z.val + lam (z.val - z.val) + s⁆ + κ z.val +
                lam (⁅z.val, z.val⁆ + κ z.val + lam (z.val - z.val) + s - z.val) + s))) +
            (⁅z.val, ⁅z.val, z.val⁆ + κ z.val + lam (z.val - z.val) + s⁆ + κ z.val +
              lam (⁅z.val, z.val⁆ + κ z.val + lam (z.val - z.val) + s - z.val) + s) := by abel
      _ = ⁅z.val, ⁅z.val, z.val⁆ + κ z.val + lam (z.val - z.val) + s⁆ + κ z.val +
            lam (⁅z.val, z.val⁆ + κ z.val + lam (z.val - z.val) + s - z.val) + s := by
          rw [htotal, zero_add])

end CoordLieAffgebra

section RecoverAndEquiv

variable {k α : Type*} [CommRing k] [LieAffgebra k α]

/-- The first structural endomorphism `κ_o : T_o α →ₗ[k] T_o α` defined by
`κ_o(x) = {x, x} - {o, o}` in `T_o α`. -/
def structKappa (o : α) : Module.End k (TangentLieAlgebra k o) where
  toFun x := toTangent k o (toRetract o (diagBracketMap (k := k) (ofRetract o (ofTangent k o x))) -
    toRetract o (affBracket (k := k) o o))
  map_add' x y := TangentLieAlgebra.ext (by
    simp only [ofTangent_toTangent, ofTangent_add, ofRetract_add, diagBracketMap.map_heapOp,
      toRetract_heapOp, diagBracketMap_apply]
    abel)
  map_smul' c x := TangentLieAlgebra.ext (by
    simp only [ofTangent_toTangent, ofTangent_smul, HeapAffineSpace.ofRetract_smul,
      diagBracketMap.map_affAct, HeapAffineSpace.toRetract_affAct_general, diagBracketMap_apply,
      smul_sub, sub_smul, one_smul, RingHom.id_apply]
    abel)

@[simp, grind =]
theorem ofTangent_structKappa_apply (o : α) (x : TangentLieAlgebra k o) :
    ofTangent k o (structKappa (k := k) o x) =
      toRetract o (affBracket (k := k) (ofRetract o (ofTangent k o x))
        (ofRetract o (ofTangent k o x))) -
      toRetract o (affBracket (k := k) o o) := rfl

/-- The second structural endomorphism `λ_o : T_o α →ₗ[k] T_o α` defined by
`λ_o(x) = {o, x} - {o, o}` in `T_o α`. -/
def structLambda (o : α) : Module.End k (TangentLieAlgebra k o) where
  toFun x := toTangent k o
    (toRetract o (affBracket (k := k) o (ofRetract o (ofTangent k o x))) -
      toRetract o (affBracket (k := k) o o))
  map_add' x y := TangentLieAlgebra.ext (by
    simp only [ofTangent_toTangent, ofTangent_add, ofRetract_add, affBracket_heapOp_right,
      toRetract_heapOp]
    abel)
  map_smul' c x := TangentLieAlgebra.ext (by
    simp only [ofTangent_toTangent, ofTangent_smul, HeapAffineSpace.ofRetract_smul,
      affBracket_affAct_right, HeapAffineSpace.toRetract_affAct_general, smul_sub, sub_smul,
      one_smul, RingHom.id_apply]
    abel)

@[simp, grind =]
theorem ofTangent_structLambda_apply (o : α) (x : TangentLieAlgebra k o) :
    ofTangent k o (structLambda (k := k) o x) =
      toRetract o (affBracket (k := k) o (ofRetract o (ofTangent k o x))) -
      toRetract o (affBracket (k := k) o o) := rfl

/-- The constant term `s_o = {o, o}` evaluated in `T_o α`. -/
def structConst (o : α) : TangentLieAlgebra k o :=
  toTangent k o (toRetract o (affBracket (k := k) o o))

@[simp, grind =]
theorem ofTangent_structConst (o : α) :
    ofTangent k o (structConst (k := k) o) = toRetract o (affBracket (k := k) o o) := rfl

/-- The pair `(structKappa o, structLambda o)` satisfies `LieAlgebra.IsStructEnd`. -/
theorem isStructEnd_structKappa_structLambda (o : α) :
    IsStructEnd (structKappa (k := k) o) (structLambda (k := k) o) := by
  intro x y
  apply TangentLieAlgebra.ext
  have hts := tangent_struct_end_eq (k := k) o (ofTangent k o x) (ofTangent k o y)
  simpa only [ofTangent_structLambda_apply, ofTangent_structKappa_apply, ofTangent_lie,
    ofTangent_add, ofTangent_sub, toTangent_ofTangent, ofTangent_toTangent] using hts

/-- In any Lie affgebra `α`, `structKappa o` satisfies diagonal centrality
`⁅x, structKappa o x⁆ = 0` in `TangentLieAlgebra k o`. -/
theorem bracket_self_structKappa (o : α) (x : TangentLieAlgebra k o) :
    ⁅x, structKappa (k := k) o x⁆ = 0 :=
  (isStructEnd_structKappa_structLambda (k := k) o).lie_self_apply x

/-- Explicit `LieAffgebraEquiv` between any Lie affgebra `α` and its coordinate realization
`CoordLieAffgebra k (TangentLieAlgebra k o)` at an arbitrary basepoint `o : α`. -/
def coordEquiv (o : α) :
    @LieAffgebraEquiv k α (CoordLieAffgebra k (TangentLieAlgebra k o)) _ _
      (CoordLieAffgebra.instLieAffgebra
        (isStructEnd_structKappa_structLambda (k := k) o) (structConst (k := k) o)) :=
  @LieAffgebraEquiv.mk k α (CoordLieAffgebra k (TangentLieAlgebra k o)) _ _
    (CoordLieAffgebra.instLieAffgebra
      (isStructEnd_structKappa_structLambda (k := k) o) (structConst (k := k) o))
    { toFun := fun x ↦ ⟨toTangent k o (toRetract o x)⟩
      invFun := fun x ↦ ofRetract o (ofTangent k o x.val)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ CoordLieAffgebra.ext (by simp)
      map_heapOp' := fun x y z ↦ CoordLieAffgebra.ext (by
        simp only [CoordLieAffgebra.val_heapOp]
        exact toRetract_heapOp o x y z)
      map_affAct' := fun c x y ↦ CoordLieAffgebra.ext (by
        simp only [CoordLieAffgebra.val_affAct]
        change toRetract o (HeapAffineSpace.affAct c x y) =
          toRetract o x + c • (toRetract o y - toRetract o x)
        rw [HeapAffineSpace.toRetract_affAct_general, smul_sub, sub_smul, one_smul]
        abel) }
    (fun x y ↦ CoordLieAffgebra.ext (by
      let _ := CoordLieAffgebra.instLieAffgebra
        (isStructEnd_structKappa_structLambda (k := k) o) (structConst (k := k) o)
      have hbr :
          (affBracket (k := k) (⟨toTangent k o (toRetract o x)⟩ :
              CoordLieAffgebra k (TangentLieAlgebra k o))
            ⟨toTangent k o (toRetract o y)⟩).val =
            ⁅toTangent k o (toRetract o x), toTangent k o (toRetract o y)⁆ +
              structKappa (k := k) o (toTangent k o (toRetract o x)) +
              structLambda (k := k) o (toTangent k o (toRetract o y) -
                toTangent k o (toRetract o x)) +
              structConst (k := k) o := rfl
      change toTangent k o (toRetract o (affBracket (k := k) x y)) =
        (affBracket (k := k) (⟨toTangent k o (toRetract o x)⟩ :
            CoordLieAffgebra k (TangentLieAlgebra k o))
          ⟨toTangent k o (toRetract o y)⟩).val
      rw [hbr]
      apply TangentLieAlgebra.ext
      have hx : ofRetract o (toRetract o x) = x := ofRetract_toRetract o x
      have hy : ofRetract o (toRetract o y) = y := ofRetract_toRetract o y
      have hsub : ofTangent k o (toTangent k o (toRetract o y) - toTangent k o (toRetract o x)) =
          toRetract o y - toRetract o x := rfl
      have hts := toRetract_affBracket_eq (k := k) o (toRetract o x) (toRetract o y)
      rw [hx, hy] at hts
      simp only [ofTangent_toTangent, ofTangent_add, ofTangent_structKappa_apply,
        ofTangent_structLambda_apply, ofTangent_structConst, hsub, hx]
      exact hts))

@[simp]
theorem coordEquiv_apply (o x : α) :
    (coordEquiv (k := k) o x).val = toTangent k o (toRetract o x) := rfl

@[simp, grind =]
theorem coordEquiv_symm_apply (o : α) (x : CoordLieAffgebra k (TangentLieAlgebra k o)) :
    @LieAffgebraEquiv.symm k α _ _ _
      (CoordLieAffgebra.instLieAffgebra
        (isStructEnd_structKappa_structLambda (k := k) o) (structConst (k := k) o))
      (coordEquiv (k := k) o) x = ofRetract o (ofTangent k o x.val) := rfl

end RecoverAndEquiv

namespace CoordLieAffgebra

section CoordinateHom

variable {k g g' : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
  [LieRing g'] [LieAlgebra k g']
  {κ lam : Module.End k g} (h : IsStructEnd κ lam) (s : g)
  {κ' lam' : Module.End k g'} (h' : IsStructEnd κ' lam') (s' : g')

@[simp]
theorem affBracket_val (x y : CoordLieAffgebra k g) :
    let _ := instLieAffgebra h s
    (affBracket (k := k) x y).val = ⁅x.val, y.val⁆ + κ x.val + lam (y.val - x.val) + s := rfl

/-- Bundle a map `x ↦ ψ x + q` on coordinate Lie affgebras as a `HeapAffineMap`. -/
def affineMapOfLinear (ψ : g →ₗ[k] g') (q : g') :
    HeapAffineMap k (CoordLieAffgebra k g) (CoordLieAffgebra k g') where
  toFun x := ⟨ψ x.val + q⟩
  map_heapOp' x y z := CoordLieAffgebra.ext (by
    simp only [val_heapOp, map_add, map_sub]
    abel)
  map_affAct' c x y := CoordLieAffgebra.ext (by
    simp only [val_affAct]
    have hsub : (ψ y.val + q) - (ψ x.val + q) = ψ y.val - ψ x.val := by abel
    rw [hsub, map_add, map_smul, map_sub]
    abel)

@[simp, grind =]
theorem affineMapOfLinear_apply (ψ : g →ₗ[k] g') (q : g') (x : CoordLieAffgebra k g) :
    (affineMapOfLinear ψ q x).val = ψ x.val + q := rfl

/-- Coordinate characterization of Lie affgebra homomorphisms: `x ↦ ψ x + q` is a Lie affgebra
homomorphism `CoordLieAffgebra k g → CoordLieAffgebra k g'` if and only if `ψ` is a Lie algebra
homomorphism satisfying `ψ ∘ κ = κ' ∘ ψ`, `ψ ∘ lam = (ad q + lam') ∘ ψ`, and
`ψ s = s' - q + κ' q`. -/
theorem hom_iff (ψ : g →ₗ[k] g') (q : g') :
    let _ := instLieAffgebra h s
    let _ := instLieAffgebra h' s'
    (∀ x y : CoordLieAffgebra k g,
      affineMapOfLinear ψ q (affBracket (k := k) x y) =
        affBracket (k := k) (affineMapOfLinear ψ q x) (affineMapOfLinear ψ q y)) ↔
      (∀ x y : g, ψ ⁅x, y⁆ = ⁅ψ x, ψ y⁆) ∧
      (ψ.comp κ = κ'.comp ψ) ∧
      (ψ.comp lam = (ad k g' q + lam').comp ψ) ∧
      (ψ s = s' - q + κ' q) := by
  let _ := instLieAffgebra h s
  let _ := instLieAffgebra h' s'
  constructor
  · intro hm
    have h00 := congrArg CoordLieAffgebra.val (hm ⟨0⟩ ⟨0⟩)
    simp only [affineMapOfLinear_apply, affBracket_val, lie_self, map_zero, sub_self, zero_add,
      add_zero] at h00
    have hs : ψ s = s' - q + κ' q := by
      calc ψ s = (ψ s + q) - q := by abel
        _ = (κ' q + s') - q := by rw [h00]
        _ = s' - q + κ' q := by abel
    have hk : ψ.comp κ = κ'.comp ψ := by
      ext x
      have hxx := congrArg CoordLieAffgebra.val (hm ⟨x⟩ ⟨x⟩)
      simp only [affineMapOfLinear_apply, affBracket_val, lie_self, sub_self, map_zero, add_zero,
        map_add, hs] at hxx
      change ψ (κ x) = κ' (ψ x)
      calc ψ (κ x) = (0 + ψ (κ x) + (s' - q + κ' q) + q) - (0 + (κ' q + s')) := by abel
        _ = ((0 + (κ' (ψ x) + κ' q) + s') - (0 + (κ' q + s'))) := by rw [hxx]
        _ = κ' (ψ x) := by abel
    have hl : ψ.comp lam = (ad k g' q + lam').comp ψ := by
      ext x
      have h0x := congrArg CoordLieAffgebra.val (hm ⟨0⟩ ⟨x⟩)
      simp only [affineMapOfLinear_apply, affBracket_val, zero_lie, map_zero, zero_add, sub_zero,
        map_add, add_zero, hs, LinearMap.add_apply, LinearMap.comp_apply,
        ad_apply] at h0x ⊢
      have hsubq : ψ x + q - q = ψ x := add_sub_cancel_right _ _
      rw [lie_add, lie_self, add_zero, hsubq] at h0x
      calc ψ (lam x) = (ψ (lam x) + (s' - q + κ' q) + q) - (κ' q + s') := by abel
        _ = (⁅q, ψ x⁆ + κ' q + lam' (ψ x) + s') - (κ' q + s') := by rw [h0x]
        _ = ⁅q, ψ x⁆ + lam' (ψ x) := by abel
    have hlie : ∀ x y : g, ψ ⁅x, y⁆ = ⁅ψ x, ψ y⁆ := by
      intro x y
      have hxy := congrArg CoordLieAffgebra.val (hm ⟨x⟩ ⟨y⟩)
      have hkx : ψ (κ x) = κ' (ψ x) := LinearMap.congr_fun hk x
      have hlpt : ∀ z : g, ψ (lam z) = ⁅q, ψ z⁆ + lam' (ψ z) := fun z ↦ by
        simpa using LinearMap.congr_fun hl z
      simp only [affineMapOfLinear_apply, affBracket_val, map_add, hkx, hs, map_sub, hlpt,
        add_lie, lie_add, lie_self] at hxy
      have hcancel : lam' (ψ y) + lam' q - (lam' (ψ x) + lam' q) = lam' (ψ y) - lam' (ψ x) := by
        abel
      have hskew : ⁅ψ x, q⁆ = -⁅q, ψ x⁆ := (lie_skew (ψ x) q).symm
      rw [hcancel, hskew] at hxy
      calc ψ ⁅x, y⁆
          = (ψ ⁅x, y⁆ + κ' (ψ x) + ((⁅q, ψ y⁆ + lam' (ψ y)) - (⁅q, ψ x⁆ + lam' (ψ x))) +
              (s' - q + κ' q) + q) -
            (κ' (ψ x) + κ' q + (⁅q, ψ y⁆ + (-⁅q, ψ x⁆ + 0) + (lam' (ψ y) - lam' (ψ x))) + s') :=
          by abel
        _ = (⁅ψ x, ψ y⁆ + ⁅q, ψ y⁆ + (-⁅q, ψ x⁆ + 0) + (κ' (ψ x) + κ' q) +
              (lam' (ψ y) - lam' (ψ x)) + s') -
            (κ' (ψ x) + κ' q + (⁅q, ψ y⁆ + (-⁅q, ψ x⁆ + 0) + (lam' (ψ y) - lam' (ψ x))) + s') :=
          by rw [hxy]
        _ = ⁅ψ x, ψ y⁆ := by abel
    exact ⟨hlie, hk, hl, hs⟩
  · rintro ⟨hlie, hk, hl, hs⟩ x y
    apply CoordLieAffgebra.ext
    have hkx : ψ (κ x.val) = κ' (ψ x.val) := LinearMap.congr_fun hk x.val
    have hlpt : ∀ z : g, ψ (lam z) = ⁅q, ψ z⁆ + lam' (ψ z) := fun z ↦ by
      simpa using LinearMap.congr_fun hl z
    simp only [affineMapOfLinear_apply, affBracket_val, map_add, hlie, hkx, hs,
      add_lie, lie_add, lie_self, map_sub, hlpt]
    rw [← lie_skew q (ψ x.val)]
    abel

/-- Bundle `x ↦ ψ x + q` as a `LieAffgebraHom` given the coordinate compatibility conditions. -/
def homOfCoord (ψ : g →ₗ⁅k⁆ g') (q : g')
    (hk : (ψ : g →ₗ[k] g').comp κ = κ'.comp (ψ : g →ₗ[k] g'))
    (hl : (ψ : g →ₗ[k] g').comp lam = (ad k g' q + lam').comp (ψ : g →ₗ[k] g'))
    (hs : ψ s = s' - q + κ' q) :
    @LieAffgebraHom k (CoordLieAffgebra k g) (CoordLieAffgebra k g') _
      (instLieAffgebra h s) (instLieAffgebra h' s') :=
  @LieAffgebraHom.mk k (CoordLieAffgebra k g) (CoordLieAffgebra k g') _
    (instLieAffgebra h s) (instLieAffgebra h' s')
    (affineMapOfLinear (ψ : g →ₗ[k] g') q)
    ((hom_iff h s h' s' (ψ : g →ₗ[k] g') q).mpr ⟨ψ.map_lie, hk, hl, hs⟩)

@[simp]
theorem homOfCoord_apply (ψ : g →ₗ⁅k⁆ g') (q : g')
    (hk : (ψ : g →ₗ[k] g').comp κ = κ'.comp (ψ : g →ₗ[k] g'))
    (hl : (ψ : g →ₗ[k] g').comp lam = (ad k g' q + lam').comp (ψ : g →ₗ[k] g'))
    (hs : ψ s = s' - q + κ' q) (x : CoordLieAffgebra k g) :
    (homOfCoord h s h' s' ψ q hk hl hs x).val = ψ x.val + q := rfl

end CoordinateHom

end CoordLieAffgebra

end LieAffgebra

end CoordinateLieAffgebras

section LieSubaffgebras

open LieAffgebra

/-- A nonempty subset `S : Set α` of a Lie affgebra `α` is a **Lie subaffgebra** if it is closed
under the abelian heap operation, the affine action, and the affine Lie bracket. -/
class IsLieSubaffgebra (k : Type*) {α : Type*} [Ring k] [LieAffgebra k α]
    (S : Set α) : Prop where
  /-- Nonemptiness of a Lie subaffgebra. -/
  nonempty : S.Nonempty
  /-- Closure under the ternary abelian heap operation. -/
  heapOp_mem : ∀ {x y z : α}, x ∈ S → y ∈ S → z ∈ S → heapOp x y z ∈ S
  /-- Closure under the ternary affine action. -/
  affAct_mem : ∀ (c : k) {x y : α}, x ∈ S → y ∈ S → HeapAffineSpace.affAct c x y ∈ S
  /-- Closure under the affine Lie bracket. -/
  affBracket_mem : ∀ {x y : α}, x ∈ S → y ∈ S → affBracket (k := k) x y ∈ S

/-- Characterization of `LieAlgebra.IsLieSubaffgebra`. -/
theorem isLieSubaffgebra_iff {k α : Type*} [Ring k] [LieAffgebra k α] {S : Set α} :
    IsLieSubaffgebra k S ↔
      S.Nonempty ∧
      (∀ {x y z : α}, x ∈ S → y ∈ S → z ∈ S → heapOp x y z ∈ S) ∧
      (∀ (c : k) {x y : α}, x ∈ S → y ∈ S → HeapAffineSpace.affAct c x y ∈ S) ∧
      (∀ {x y : α}, x ∈ S → y ∈ S → affBracket (k := k) x y ∈ S) :=
  ⟨fun h ↦ ⟨h.nonempty, h.heapOp_mem, h.affAct_mem, h.affBracket_mem⟩,
    fun ⟨hne, hh, ha, hb⟩ ↦ ⟨hne, hh, ha, hb⟩⟩

/-- Bundled type of **Lie subaffgebras** of a Lie affgebra `α`, represented as subsets satisfying
`LieAlgebra.IsLieSubaffgebra k S`. -/
def LieSubaffgebra (k α : Type*) [Ring k] [LieAffgebra k α] : Type _ :=
  { S : Set α // IsLieSubaffgebra k S }

namespace LieSubaffgebra

section API
variable {k α : Type*} [Ring k] [LieAffgebra k α]

/-- Coercion of a `LieSubaffgebra` to its underlying set. -/
instance instSetLike : SetLike (LieSubaffgebra k α) α where
  coe S := S.1
  coe_injective _ _ h := Subtype.ext h

@[ext]
theorem ext {S₁ S₂ : LieSubaffgebra k α} (h : ∀ x : α, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  Subtype.ext (Set.ext h)

/-- Every Lie subaffgebra is nonempty as a subset of `α`. -/
theorem nonempty (S : LieSubaffgebra k α) : (S : Set α).Nonempty := S.2.nonempty

/-- Closure of a `LieSubaffgebra` under the ternary heap operation. -/
theorem heapOp_mem (S : LieSubaffgebra k α) {x y z : α} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) : heapOp x y z ∈ S :=
  S.2.heapOp_mem hx hy hz

/-- Closure of a `LieSubaffgebra` under the ternary affine action. -/
theorem affAct_mem (S : LieSubaffgebra k α) (c : k) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    HeapAffineSpace.affAct c x y ∈ S :=
  S.2.affAct_mem c hx hy

/-- Closure of a `LieSubaffgebra` under the affine Lie bracket. -/
theorem affBracket_mem (S : LieSubaffgebra k α) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    affBracket (k := k) x y ∈ S :=
  S.2.affBracket_mem hx hy

/-- Every Lie subaffgebra carries a natural `LieAffgebra` structure on its subtype. -/
instance instLieAffgebraSubtype (S : LieSubaffgebra k α) : LieAffgebra k S where
  heapOp x y z := ⟨heapOp x.1 y.1 z.1, S.heapOp_mem x.2 y.2 z.2⟩
  heapOp_assoc _ _ _ _ _ := Subtype.ext (heapOp_assoc _ _ _ _ _)
  heapOp_self_left _ _ := Subtype.ext (heapOp_self_left _ _)
  heapOp_self_right _ _ := Subtype.ext (heapOp_self_right _ _)
  heapOp_comm _ _ _ := Subtype.ext (heapOp_comm _ _ _)
  nonempty := ⟨⟨S.nonempty.some, S.nonempty.some_mem⟩⟩
  affAct c x y := ⟨HeapAffineSpace.affAct c x.1 y.1, S.affAct_mem c x.2 y.2⟩
  affAct_heapOp_right _ _ _ _ _ := Subtype.ext (HeapAffineSpace.affAct_heapOp_right _ _ _ _ _)
  affAct_heapOp_left _ _ _ _ _ := Subtype.ext (HeapAffineSpace.affAct_heapOp_left _ _ _ _ _)
  one_affAct _ _ := Subtype.ext (HeapAffineSpace.one_affAct _ _)
  mul_affAct _ _ _ _ := Subtype.ext (HeapAffineSpace.mul_affAct _ _ _ _)
  zero_affAct _ _ := Subtype.ext (HeapAffineSpace.zero_affAct _ _)
  affAct_base_change _ _ _ _ := Subtype.ext (HeapAffineSpace.affAct_base_change _ _ _ _)
  affBracket x y := ⟨affBracket (k := k) x.1 y.1, S.affBracket_mem x.2 y.2⟩
  affBracket_heapOp_left _ _ _ _ := Subtype.ext (affBracket_heapOp_left _ _ _ _)
  affBracket_heapOp_right _ _ _ _ := Subtype.ext (affBracket_heapOp_right _ _ _ _)
  affBracket_affAct_left _ _ _ _ := Subtype.ext (affBracket_affAct_left _ _ _ _)
  affBracket_affAct_right _ _ _ _ := Subtype.ext (affBracket_affAct_right _ _ _ _)
  affBracket_antisymm _ _ := Subtype.ext (affBracket_antisymm _ _)
  affBracket_jacobi _ _ _ := Subtype.ext (affBracket_jacobi _ _ _)

/-- The canonical inclusion `S → α` as a `LieAffgebraHom`. -/
def subtype (S : LieSubaffgebra k α) : LieAffgebraHom k S α where
  toFun := Subtype.val
  map_heapOp' _ _ _ := rfl
  map_affAct' _ _ _ := rfl
  map_affBracket' _ _ := rfl

@[simp, grind =]
theorem subtype_apply (S : LieSubaffgebra k α) (x : S) : S.subtype x = x.1 := rfl

/-- The whole space `Set.univ` as the top Lie subaffgebra. -/
instance instTop : Top (LieSubaffgebra k α) where
  top := ⟨Set.univ, ⟨⟨(HeapAffineSpace.nonempty k (α := α)).some, trivial⟩,
    fun {_ _ _} _ _ _ ↦ trivial, fun _ {_ _} _ _ ↦ trivial, fun {_ _} _ _ ↦ trivial⟩⟩

@[simp]
theorem mem_top (x : α) : x ∈ (⊤ : LieSubaffgebra k α) := trivial

/-- An idempotent point `e` determines a singleton Lie subaffgebra `{e}`. -/
def singletonOfIdempotent {e : α} (he : IsIdempotentPoint (k := k) e) : LieSubaffgebra k α :=
  ⟨{e}, ⟨⟨e, rfl⟩,
    fun {_ _ _} hx hy hz ↦ by
      rw [Set.mem_singleton_iff] at hx hy hz ⊢
      rw [hx, hy, hz, heapOp_idem],
    fun c {_ _} hx hy ↦ by
      rw [Set.mem_singleton_iff] at hx hy ⊢
      rw [hx, hy, HeapAffineSpace.affAct_self],
    fun {_ _} hx hy ↦ by
      rw [Set.mem_singleton_iff] at hx hy ⊢
      rw [hx, hy]
      exact he⟩⟩

@[simp, grind =]
theorem mem_singletonOfIdempotent {e : α} (he : IsIdempotentPoint (k := k) e) (x : α) :
    x ∈ singletonOfIdempotent he ↔ x = e := Iff.rfl

/-- The preimage of a Lie subaffgebra along a `LieAffgebraHom`, provided it is nonempty. -/
def comap {β : Type*} [LieAffgebra k β] (f : LieAffgebraHom k α β) (S : LieSubaffgebra k β)
    (hne : (f ⁻¹' (S : Set β)).Nonempty) : LieSubaffgebra k α :=
  ⟨f ⁻¹' (S : Set β),
    ⟨hne,
      fun {x y z} hx hy hz ↦ by
        change f (heapOp x y z) ∈ S
        rw [f.map_heapOp]
        exact S.heapOp_mem hx hy hz,
      fun c {x y} hx hy ↦ by
        change f (HeapAffineSpace.affAct c x y) ∈ S
        rw [f.map_affAct]
        exact S.affAct_mem c hx hy,
      fun {x y} hx hy ↦ by
        change f (affBracket (k := k) x y) ∈ S
        rw [f.map_affBracket]
        exact S.affBracket_mem hx hy⟩⟩

@[simp, grind =]
theorem mem_comap {β : Type*} [LieAffgebra k β] (f : LieAffgebraHom k α β)
    (S : LieSubaffgebra k β) (hne : (f ⁻¹' (S : Set β)).Nonempty) (x : α) :
    x ∈ comap f S hne ↔ f x ∈ S := Iff.rfl

/-- The range of a `LieAffgebraHom` as a Lie subaffgebra. -/
def range {β : Type*} [LieAffgebra k β] (f : LieAffgebraHom k α β) : LieSubaffgebra k β :=
  ⟨Set.range f,
    ⟨⟨f (HeapAffineSpace.nonempty k (α := α)).some, ⟨_, rfl⟩⟩,
      fun {_ _ _} ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ↦ ⟨heapOp x y z, by rw [f.map_heapOp, hx, hy, hz]⟩,
      fun c {_ _} ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨HeapAffineSpace.affAct c x y, by rw [f.map_affAct, hx, hy]⟩,
      fun {_ _} ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨affBracket (k := k) x y, by rw [f.map_affBracket, hx, hy]⟩⟩⟩

@[simp, grind =]
theorem mem_range {β : Type*} [LieAffgebra k β] (f : LieAffgebraHom k α β) (y : β) :
    y ∈ range f ↔ ∃ x : α, f x = y := Iff.rfl

end API

end LieSubaffgebra

namespace LieAffgebra.CoordLieAffgebra

section AffineTranslate

variable {k g : Type*} [CommSemiring k] [AddCommGroup g] [Module k g]

/-- The affine subspace `a +ᵥ h0` inside `CoordLieAffgebra k g` associated with a point `a : g`
and a `k`-submodule `h0 : Submodule k g`. -/
def affineTranslate (a : g) (h0 : Submodule k g) : Set (CoordLieAffgebra k g) :=
  { x : CoordLieAffgebra k g | x.val - a ∈ h0 }

@[simp, grind =]
theorem mem_affineTranslate_iff (a : g) (h0 : Submodule k g) (x : CoordLieAffgebra k g) :
    x ∈ affineTranslate a h0 ↔ x.val - a ∈ h0 := Iff.rfl

end AffineTranslate

section SubaffgebraChar

variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
  {κ lam : Module.End k g} (h : IsStructEnd κ lam) (s : g)

private theorem isLieSubaffgebra_affineTranslate_iff (a : g) (h0 : Submodule k g) :
    let _ := instLieAffgebra h s
    @IsLieSubaffgebra k (CoordLieAffgebra k g) _ (instLieAffgebra h s)
      (affineTranslate a h0) ↔
      (∀ x y : g, x ∈ h0 → y ∈ h0 → ⁅x, y⁆ ∈ h0) ∧
      κ a - a + s ∈ h0 ∧
      (∀ x : g, x ∈ h0 → κ x ∈ h0) ∧
      (∀ x : g, x ∈ h0 → (lam + ad k g a) x ∈ h0) := by
  let _ := instLieAffgebra h s
  rw [isLieSubaffgebra_iff]
  constructor
  · rintro ⟨_, _, _, hbr⟩
    have ha : (⟨a⟩ : CoordLieAffgebra k g) ∈ affineTranslate a h0 := by
      simp [mem_affineTranslate_iff]
    have h00 : κ a - a + s ∈ h0 := by
      have hmem := hbr ha ha
      rw [mem_affineTranslate_iff, affBracket_val] at hmem
      simp only [lie_self, sub_self, map_zero, add_zero, zero_add] at hmem
      have heq : κ a - a + s = κ a + s - a := by abel
      rwa [heq]
    have hkap : ∀ x : g, x ∈ h0 → κ x ∈ h0 := by
      intro x hx
      have hax : (⟨a + x⟩ : CoordLieAffgebra k g) ∈ affineTranslate a h0 := by
        simpa [mem_affineTranslate_iff] using hx
      have hmem := hbr hax hax
      rw [mem_affineTranslate_iff, affBracket_val] at hmem
      simp only [lie_self, sub_self, map_zero, add_zero, zero_add, map_add] at hmem
      have hk := h0.sub_mem hmem h00
      have heq : (κ a + κ x + s - a) - (κ a - a + s) = κ x := by abel
      rwa [heq] at hk
    have hlam : ∀ x : g, x ∈ h0 → (lam + ad k g a) x ∈ h0 := by
      intro x hx
      have hax : (⟨a + x⟩ : CoordLieAffgebra k g) ∈ affineTranslate a h0 := by
        simpa [mem_affineTranslate_iff] using hx
      have hmem := hbr ha hax
      rw [mem_affineTranslate_iff, affBracket_val] at hmem
      simp only [add_sub_cancel_left, lie_add, lie_self, zero_add,
        LinearMap.add_apply, ad_apply] at hmem ⊢
      have hl := h0.sub_mem hmem h00
      have heq : (⁅a, x⁆ + κ a + lam x + s - a) - (κ a - a + s) = lam x + ⁅a, x⁆ := by abel
      rwa [heq] at hl
    have hlie : ∀ x y : g, x ∈ h0 → y ∈ h0 → ⁅x, y⁆ ∈ h0 := by
      intro x y hx hy
      have hax : (⟨a + x⟩ : CoordLieAffgebra k g) ∈ affineTranslate a h0 := by
        simpa [mem_affineTranslate_iff] using hx
      have hay : (⟨a + y⟩ : CoordLieAffgebra k g) ∈ affineTranslate a h0 := by
        simpa [mem_affineTranslate_iff] using hy
      have hmem := hbr hax hay
      rw [mem_affineTranslate_iff, affBracket_val] at hmem
      have hax' : (a + y) - (a + x) = y - x := by abel
      rw [hax', add_lie, lie_add, lie_add, lie_self, zero_add, map_add, map_sub] at hmem
      have hlx : lam x + ⁅a, x⁆ ∈ h0 := hlam x hx
      have hly : lam y + ⁅a, y⁆ ∈ h0 := hlam y hy
      have hkxy : κ x ∈ h0 := hkap x hx
      have hrem : (lam y + ⁅a, y⁆) - (lam x + ⁅a, x⁆) ∈ h0 := h0.sub_mem hly hlx
      have h1 := h0.sub_mem hmem (h0.add_mem h00 hkxy)
      have h2 := h0.sub_mem h1 hrem
      have hsk : ⁅x, a⁆ = -⁅a, x⁆ := (lie_skew x a).symm
      rw [hsk] at h2
      have heq : (⁅a, y⁆ + (-⁅a, x⁆ + ⁅x, y⁆) + (κ a + κ x) + (lam y - lam x) + s - a) -
          (κ a - a + s + κ x) - (lam y + ⁅a, y⁆ - (lam x + ⁅a, x⁆)) = ⁅x, y⁆ := by abel
      rwa [heq] at h2
    exact ⟨hlie, h00, hkap, hlam⟩
  · rintro ⟨hlie, h00, hkap, hlam⟩
    refine ⟨⟨⟨a⟩, by simp [mem_affineTranslate_iff]⟩, ?_, ?_, ?_⟩
    · intro x y z hx hy hz
      rw [mem_affineTranslate_iff] at hx hy hz ⊢
      have heq : (x.val - y.val + z.val) - a = (x.val - a) - (y.val - a) + (z.val - a) := by
        abel
      rw [val_heapOp, heq]
      exact h0.add_mem (h0.sub_mem hx hy) hz
    · intro c x y hx hy
      rw [mem_affineTranslate_iff] at hx hy ⊢
      have heq : (x.val + c • (y.val - x.val)) - a =
          (x.val - a) + c • ((y.val - a) - (x.val - a)) := by
        have hsub : (y.val - a) - (x.val - a) = y.val - x.val := by abel
        rw [hsub]
        abel
      rw [val_affAct, heq]
      exact h0.add_mem hx (h0.smul_mem c (h0.sub_mem hy hx))
    · intro x y hx hy
      rw [mem_affineTranslate_iff] at hx hy ⊢
      have hx' : x.val = a + (x.val - a) := by abel
      have hy' : y.val = a + (y.val - a) := by abel
      have hsub : y.val - x.val = (y.val - a) - (x.val - a) := by abel
      rw [affBracket_val]
      have hexp : ⁅x.val, y.val⁆ + κ x.val + lam (y.val - x.val) + s - a =
          ⁅x.val - a, y.val - a⁆ + κ (x.val - a) +
            ((lam + ad k g a) ((y.val - a) - (x.val - a))) +
            (κ a - a + s) := by
        have hbr : ⁅x.val, y.val⁆ =
            ⁅a, y.val - a⁆ + (⁅x.val - a, a⁆ + ⁅x.val - a, y.val - a⁆) := by
          nth_rw 1 [hx', hy']
          rw [add_lie, lie_add, lie_add, lie_self, zero_add]
        have hkap_eq : κ x.val = κ a + κ (x.val - a) := by
          nth_rw 1 [hx']
          exact map_add κ a (x.val - a)
        have had : (lam + ad k g a) ((y.val - a) - (x.val - a)) =
            lam (y.val - x.val) + ⁅a, y.val - a⁆ - ⁅a, x.val - a⁆ := by
          rw [LinearMap.add_apply, ad_apply, lie_sub, ← hsub]
          abel
        rw [hbr, hkap_eq, had, ← lie_skew a (x.val - a)]
        abel
      rw [hexp]
      exact h0.add_mem (h0.add_mem (h0.add_mem (hlie _ _ hx hy) (hkap _ hx))
        (hlam _ (h0.sub_mem hy hx))) h00

/-- Coordinate characterization of Lie subaffgebras: for `a : g` and `h0 : LieSubalgebra k g`,
the affine subspace `a +ᵥ h0` is a Lie subaffgebra of `CoordLieAffgebra k g` if and only if
`κ a - a + s ∈ h0`, `h0` is `κ`-invariant, and `h0` is `(lam + ad a)`-invariant. -/
theorem isLieSubaffgebra_vadd_iff (a : g) (h0 : LieSubalgebra k g) :
    let _ := instLieAffgebra h s
    IsLieSubaffgebra k (affineTranslate a h0.toSubmodule) ↔
      κ a - a + s ∈ h0 ∧
      (∀ x : g, x ∈ h0 → κ x ∈ h0) ∧
      (∀ x : g, x ∈ h0 → (lam + ad k g a) x ∈ h0) := by
  let _ := instLieAffgebra h s
  have heq := isLieSubaffgebra_affineTranslate_iff h s a h0.toSubmodule
  dsimp only at heq ⊢
  rw [heq]
  exact ⟨fun ⟨_, h00, hk, hl⟩ ↦ ⟨h00, hk, hl⟩,
    fun ⟨h00, hk, hl⟩ ↦ ⟨fun _ _ hx hy ↦ h0.lie_mem hx hy, h00, hk, hl⟩⟩

/-- General submodule characterization of Lie subaffgebras: for `h0 : Submodule k g`,
`a +ᵥ h0` is a Lie subaffgebra of `CoordLieAffgebra k g` if and only if `h0` is closed under
the Lie bracket, `κ a - a + s ∈ h0`, `h0` is `κ`-invariant, and `h0` is `(lam + ad a)`-invariant. -/
theorem isLieSubaffgebra_submodule_iff (a : g) (h0 : Submodule k g) :
    let _ := instLieAffgebra h s
    IsLieSubaffgebra k (affineTranslate a h0) ↔
      (∀ x y : g, x ∈ h0 → y ∈ h0 → ⁅x, y⁆ ∈ h0) ∧
      κ a - a + s ∈ h0 ∧
      (∀ x : g, x ∈ h0 → κ x ∈ h0) ∧
      (∀ x : g, x ∈ h0 → (lam + ad k g a) x ∈ h0) :=
  isLieSubaffgebra_affineTranslate_iff h s a h0

/-- When `a = 0` and `s = 0`, a submodule `h0 : Submodule k g` is a Lie subaffgebra of
`CoordLieAffgebra k g` if and only if `h0` is closed under the Lie bracket and invariant under
both `κ` and `lam`. -/
theorem isLieSubaffgebra_zero_iff (h0 : Submodule k g) :
    let _ := instLieAffgebra h (0 : g)
    IsLieSubaffgebra k (affineTranslate (0 : g) h0) ↔
      (∀ x y : g, x ∈ h0 → y ∈ h0 → ⁅x, y⁆ ∈ h0) ∧
      (∀ x : g, x ∈ h0 → κ x ∈ h0) ∧
      (∀ x : g, x ∈ h0 → lam x ∈ h0) := by
  let _ := instLieAffgebra h (0 : g)
  have heq := isLieSubaffgebra_affineTranslate_iff h 0 0 h0
  dsimp only at heq ⊢
  rw [heq]
  simp only [map_zero, sub_zero, add_zero, zero_mem, true_and]

/-- Restrict a `k`-linear endomorphism `f : Module.End k g` to an invariant `LieSubalgebra k g`. -/
def restrictEnd {h0 : LieSubalgebra k g} (f : Module.End k g)
    (hf : ∀ x : g, x ∈ h0 → f x ∈ h0) : Module.End k h0 where
  toFun x := ⟨f x.1, hf x.1 x.2⟩
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul f c x.1)

@[simp, grind =]
theorem restrictEnd_apply {h0 : LieSubalgebra k g} (f : Module.End k g)
    (hf : ∀ x : g, x ∈ h0 → f x ∈ h0) (x : h0) :
    (restrictEnd f hf x).1 = f x.1 := rfl

include h in
/-- Restriction of a structural pair `(κ, lam)` to an invariant `LieSubalgebra k g` satisfies
`LieAlgebra.IsStructEnd`. -/
theorem isStructEnd_restrict {a : g} {h0 : LieSubalgebra k g}
    (hk : ∀ x : g, x ∈ h0 → κ x ∈ h0)
    (hl : ∀ x : g, x ∈ h0 → (lam + ad k g a) x ∈ h0) :
    IsStructEnd (restrictEnd κ hk)
      (restrictEnd (lam + ad k g a) hl) := by
  intro x y
  apply Subtype.ext
  have hxy := h x.1 y.1
  have hjac : ⁅a, ⁅x.1, y.1⁆⁆ = ⁅⁅a, x.1⁆, y.1⁆ + ⁅x.1, ⁅a, y.1⁆⁆ :=
    leibniz_lie a x.1 y.1
  change lam ⁅x.1, y.1⁆ + ⁅a, ⁅x.1, y.1⁆⁆ =
    ⁅lam x.1 + ⁅a, x.1⁆, y.1⁆ - ⁅x.1, κ y.1⁆ + ⁅x.1, lam y.1 + ⁅a, y.1⁆⁆
  rw [hxy, hjac, add_lie, lie_add]
  abel

/-- Explicit `LieAffgebraEquiv` between a coordinate Lie subaffgebra `a +ᵥ h0` and the restricted
coordinate Lie affgebra `CoordLieAffgebra k h0`. -/
def subaffgebraEquiv (a : g) (h0 : LieSubalgebra k g)
    (h00 : κ a - a + s ∈ h0) (hk : ∀ x : g, x ∈ h0 → κ x ∈ h0)
    (hl : ∀ x : g, x ∈ h0 → (lam + ad k g a) x ∈ h0) :
    @LieAffgebraEquiv k (CoordLieAffgebra k h0)
      (⟨affineTranslate a h0.toSubmodule,
          @Iff.mpr _ _ (isLieSubaffgebra_vadd_iff h s a h0) ⟨h00, hk, hl⟩⟩ :
        @LieSubaffgebra k (CoordLieAffgebra k g) _ (instLieAffgebra h s))
      _
      (instLieAffgebra (isStructEnd_restrict h hk hl) ⟨κ a - a + s, h00⟩)
      (@LieSubaffgebra.instLieAffgebraSubtype k (CoordLieAffgebra k g) _
        (instLieAffgebra h s) _) :=
  let _ := instLieAffgebra h s
  let hb : IsLieSubaffgebra k (affineTranslate a h0.toSubmodule) :=
    (isLieSubaffgebra_vadd_iff h s a h0).mpr ⟨h00, hk, hl⟩
  let b : LieSubaffgebra k (CoordLieAffgebra k g) := ⟨affineTranslate a h0.toSubmodule, hb⟩
  @LieAffgebraEquiv.mk k (CoordLieAffgebra k h0) b _
    (instLieAffgebra (isStructEnd_restrict h hk hl) ⟨κ a - a + s, h00⟩)
    (LieSubaffgebra.instLieAffgebraSubtype b)
    { toFun := fun x ↦ ⟨⟨a + x.val.1⟩, by
        change (a + x.val.1) - a ∈ h0.toSubmodule
        simp⟩
      invFun := fun y ↦ ⟨⟨y.1.val - a, y.2⟩⟩
      left_inv := fun x ↦ CoordLieAffgebra.ext (Subtype.ext (by simp))
      right_inv := fun y ↦ Subtype.ext (CoordLieAffgebra.ext (by simp))
      map_heapOp' := fun x y z ↦ Subtype.ext (CoordLieAffgebra.ext (by
        change a + (x.val.1 - y.val.1 + z.val.1) = (a + x.val.1) - (a + y.val.1) + (a + z.val.1)
        abel))
      map_affAct' := fun c x y ↦ Subtype.ext (CoordLieAffgebra.ext (by
        change a + (c • (y.val.1 - x.val.1) + x.val.1) =
          c • ((a + y.val.1) - (a + x.val.1)) + (a + x.val.1)
        have heq : (a + y.val.1) - (a + x.val.1) = y.val.1 - x.val.1 := by abel
        rw [heq]
        abel)) }
    (fun x y ↦ Subtype.ext (CoordLieAffgebra.ext (by
      let _ := instLieAffgebra (isStructEnd_restrict h hk hl) ⟨κ a - a + s, h00⟩
      let u : b := ⟨⟨a + x.val.1⟩, by change (a + x.val.1) - a ∈ h0.toSubmodule; simp⟩
      let v : b := ⟨⟨a + y.val.1⟩, by change (a + y.val.1) - a ∈ h0.toSubmodule; simp⟩
      have hbr1 :
          (affBracket (k := k) x y).val =
            ⁅x.val, y.val⁆ + restrictEnd κ hk x.val +
              restrictEnd (lam + ad k g a) hl (y.val - x.val) +
              ⟨κ a - a + s, h00⟩ := rfl
      have hbr2 :
          (affBracket (k := k) u v).1.val =
            ⁅a + x.val.1, a + y.val.1⁆ + κ (a + x.val.1) +
              lam ((a + y.val.1) - (a + x.val.1)) + s := rfl
      change a + (affBracket (k := k) x y).val.1 = (affBracket (k := k) u v).1.val
      rw [hbr1]
      dsimp only [AddMemClass.coe_add, LieSubalgebra.coe_bracket, restrictEnd_apply,
        LinearMap.add_apply, ad_apply, AddSubgroupClass.coe_sub]
      have hgoal : a + (⁅x.val.1, y.val.1⁆ + κ x.val.1 + (lam (y.val.1 - x.val.1) +
          ⁅a, y.val.1 - x.val.1⁆) + (κ a - a + s)) =
          ⁅a + x.val.1, a + y.val.1⁆ + κ (a + x.val.1) +
            lam ((a + y.val.1) - (a + x.val.1)) + s := by
        have heq : (a + y.val.1) - (a + x.val.1) = y.val.1 - x.val.1 := by abel
        rw [heq, add_lie, lie_add, lie_add, lie_self, zero_add, map_add, lie_sub,
          ← lie_skew a x.val.1]
        abel
      exact hgoal.trans hbr2.symm)))

end SubaffgebraChar

end LieAffgebra.CoordLieAffgebra

end LieSubaffgebras

section CanonicalAndWitnesses

namespace LieAffgebra

/-- The **canonical Lie affgebra** `CanonicalLieAffgebra k g` associated with a Lie algebra `g`
has structural parameters `κ = id`, `lam = id`, `s = 0` and bracket `{x, y} = ⁅x, y⁆ + y`. -/
def CanonicalLieAffgebra (k g : Type*) : Type _ := CoordLieAffgebra k g

namespace CanonicalLieAffgebra

/-- Canonical equivalence between `g` and `CanonicalLieAffgebra k g`. -/
def ofLie (k g : Type*) : g ≃ CanonicalLieAffgebra k g :=
  { toFun := CoordLieAffgebra.mk
    invFun := CoordLieAffgebra.val
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

@[simp, grind =]
theorem ofLie_apply {k g : Type*} (x : g) : (ofLie k g x).val = x := rfl

@[simp, grind =]
theorem ofLie_symm_apply {k g : Type*} (x : CanonicalLieAffgebra k g) :
    (ofLie k g).symm x = x.val := rfl

@[ext]
theorem ext {k g : Type*} {x y : CanonicalLieAffgebra k g}
    (h : (ofLie k g).symm x = (ofLie k g).symm y) : x = y :=
  CoordLieAffgebra.ext h

section AddGroupAPI
variable {k g : Type*} [AddCommGroup g]

/-- Additive abelian group structure on `CanonicalLieAffgebra k g`. -/
instance instAddCommGroup : AddCommGroup (CanonicalLieAffgebra k g) :=
  inferInstanceAs (AddCommGroup (CoordLieAffgebra k g))

@[simp, grind =]
theorem val_zero : (0 : CanonicalLieAffgebra k g).val = 0 := rfl

@[simp, grind =]
theorem val_add (x y : CanonicalLieAffgebra k g) : (x + y).val = x.val + y.val := rfl

@[simp, grind =]
theorem val_sub (x y : CanonicalLieAffgebra k g) : (x - y).val = x.val - y.val := rfl

@[simp, grind =]
theorem val_neg (x : CanonicalLieAffgebra k g) : (-x).val = -x.val := rfl

end AddGroupAPI

section ModuleAPI
variable {k g : Type*} [CommRing k] [AddCommGroup g] [Module k g]

/-- `k`-module structure on `CanonicalLieAffgebra k g`. -/
instance instModule : Module k (CanonicalLieAffgebra k g) :=
  inferInstanceAs (Module k (CoordLieAffgebra k g))

@[simp, grind =]
theorem val_smul (c : k) (x : CanonicalLieAffgebra k g) : (c • x).val = c • x.val := rfl

end ModuleAPI

section API
variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

/-- Canonical `LieAffgebra` structure on `CanonicalLieAffgebra k g` with `κ = id`, `lam = id`,
and `s = 0`. -/
instance instLieAffgebra : LieAffgebra k (CanonicalLieAffgebra k g) :=
  CoordLieAffgebra.instLieAffgebra (isStructEnd_id_id (k := k) (g := g)) 0

@[simp, grind =]
theorem val_heapOp (x y z : CanonicalLieAffgebra k g) :
    (heapOp x y z).val = x.val - y.val + z.val := rfl

@[simp, grind =]
theorem val_affAct (c : k) (x y : CanonicalLieAffgebra k g) :
    (HeapAffineSpace.affAct c x y).val = x.val + c • (y.val - x.val) :=
  CoordLieAffgebra.val_affAct c x y

@[simp, grind =]
theorem affBracket_apply (x y : CanonicalLieAffgebra k g) :
    (affBracket (k := k) x y).val = ⁅x.val, y.val⁆ + y.val := by
  change ⁅x.val, y.val⁆ + x.val + (y.val - x.val) + 0 = ⁅x.val, y.val⁆ + y.val
  abel

/-- Every point of `CanonicalLieAffgebra k g` is idempotent. -/
theorem isIdempotentPoint_all (x : CanonicalLieAffgebra k g) :
    IsIdempotentPoint (k := k) x := by
  rw [isIdempotentPoint_iff]
  apply CanonicalLieAffgebra.ext
  rw [ofLie_symm_apply, ofLie_symm_apply, affBracket_apply, lie_self, zero_add]

end API

section Witnesses

/-- Concrete non-vacuity witness on the 2-dimensional nonabelian Lie algebra
`TauCeti.LieAlgebra.AffineLine ℚ`: `{dilation ℚ, translation ℚ} = 2 • translation ℚ`. -/
theorem affineLine_affBracket_dilation_translation :
    affBracket (k := ℚ)
      (ofLie ℚ (TauCeti.LieAlgebra.AffineLine ℚ) (TauCeti.LieAlgebra.AffineLine.dilation ℚ))
      (ofLie ℚ (TauCeti.LieAlgebra.AffineLine ℚ)
        (TauCeti.LieAlgebra.AffineLine.translation ℚ)) =
      ofLie ℚ (TauCeti.LieAlgebra.AffineLine ℚ)
        ((2 : ℚ) • TauCeti.LieAlgebra.AffineLine.translation ℚ) := by
  apply CanonicalLieAffgebra.ext
  rw [ofLie_symm_apply, ofLie_symm_apply, affBracket_apply, ofLie_apply, ofLie_apply,
    ofLie_apply, TauCeti.LieAlgebra.AffineLine.lie_dilation_translation, two_smul]

/-- Concrete witness of an idempotent point on
`CanonicalLieAffgebra ℚ (TauCeti.LieAlgebra.AffineLine ℚ)`. -/
theorem affineLine_idempotent (x : CanonicalLieAffgebra ℚ (TauCeti.LieAlgebra.AffineLine ℚ)) :
    IsIdempotentPoint (k := ℚ) x :=
  isIdempotentPoint_all x

/-- The abelian ideal of translations inside `TauCeti.LieAlgebra.AffineLine ℚ` forms a Lie
subaffgebra of `CoordLieAffgebra ℚ (TauCeti.LieAlgebra.AffineLine ℚ)`. -/
theorem affineLine_isLieSubaffgebra_translationIdeal :
    let _ := CoordLieAffgebra.instLieAffgebra
      (isStructEnd_id_id (k := ℚ) (g := TauCeti.LieAlgebra.AffineLine ℚ)) 0
    IsLieSubaffgebra ℚ
      (CoordLieAffgebra.affineTranslate (0 : TauCeti.LieAlgebra.AffineLine ℚ)
        (TauCeti.LieAlgebra.AffineLine.translationIdeal ℚ).toSubmodule) := by
  let _ := CoordLieAffgebra.instLieAffgebra
    (isStructEnd_id_id (k := ℚ) (g := TauCeti.LieAlgebra.AffineLine ℚ)) 0
  have heq := CoordLieAffgebra.isLieSubaffgebra_zero_iff
    (isStructEnd_id_id (k := ℚ) (g := TauCeti.LieAlgebra.AffineLine ℚ))
    (TauCeti.LieAlgebra.AffineLine.translationIdeal ℚ).toSubmodule
  dsimp only at heq ⊢
  rw [heq]
  refine ⟨fun _ _ _ hy ↦ (TauCeti.LieAlgebra.AffineLine.translationIdeal ℚ).lie_mem hy,
    fun _ hx ↦ hx, fun _ hx ↦ hx⟩

end Witnesses

end CanonicalLieAffgebra

end LieAffgebra

end CanonicalAndWitnesses

end LieAlgebra
