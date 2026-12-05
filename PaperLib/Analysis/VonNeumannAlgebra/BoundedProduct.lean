module

public import PaperLib.Analysis.VonNeumannAlgebra.Weights
public import PaperLib.Order.Domain.Kegelspitze
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.VonNeumannAlgebra.Lattice

/-!
# Bounded Direct Products of Concrete Von Neumann Algebras

This module introduces bundled concrete von Neumann algebras (`VonNeumannAlgebra.VNObject`), their
operator unit intervals `[0, 1]_M` (`VonNeumannAlgebra.unitInterval`) equipped with their
canonical `Order.Kegelspitze` structure via Vigier's monotone net convergence theorem, and
bounded direct products (`VonNeumannAlgebra.piProduct`) acting diagonally on Hilbert direct sums
`ℓ²(ι, Hᵢ)`. All proofs use standard Lean axioms only.

## Main declarations

- `VonNeumannAlgebra.VNObject`: bundled concrete von Neumann algebra on a complex Hilbert space.
- `VonNeumannAlgebra.unitInterval`, `VonNeumannAlgebra.unitInterval.instKegelspitze`:
  the operator unit interval `[0, 1]_M` as a Kegelspitze.
- `VonNeumannAlgebra.piProduct`, `VonNeumannAlgebra.piProduct.mk`,
  `VonNeumannAlgebra.piProduct.proj`, `VonNeumannAlgebra.piProduct.inl`,
  `VonNeumannAlgebra.piProduct.ext_proj`, `VonNeumannAlgebra.piProduct.le_iff_proj`,
  `VonNeumannAlgebra.piProduct.reindexEquiv`: bounded direct product of concrete von Neumann
  algebras, its coordinate projections and inclusions, order reflection, and reindexing.
-/

public section

open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal
open Filter Topology PaperLib

universe u

namespace VonNeumannAlgebra

/-! ### 1. Bundled Concrete Von Neumann Algebras -/

/-- A bundled concrete von Neumann algebra acting on a complex Hilbert space `H : Type u`. -/
structure VNObject : Type (u + 1) where
  /-- Underlying complex Hilbert space. -/
  H : Type u
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  /-- Concrete von Neumann algebra on `H`. -/
  alg : VonNeumannAlgebra H

attribute [instance] VNObject.instNormedAddCommGroup VNObject.instInnerProductSpace
  VNObject.instCompleteSpace

namespace VNObject

/-- Construct a `VNObject` from a concrete von Neumann algebra `M : VonNeumannAlgebra H`. -/
abbrev of {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : VNObject.{u} := ⟨H, M⟩

/-- The algebra of all bounded linear operators `B(H)` as a `VNObject`. -/
@[expose] noncomputable def ofHilbert (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : VNObject.{u} := ⟨H, ⊤⟩

theorem ofHilbert_def (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ofHilbert H = ⟨H, ⊤⟩ := rfl

@[simp] theorem ofHilbert_H (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : (ofHilbert H).H = H := rfl

@[simp] theorem ofHilbert_alg (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : (ofHilbert H).alg = (⊤ : VonNeumannAlgebra H) := rfl

end VNObject

/-! ### 2. Operator Unit Interval `[0, 1]_M` and Kegelspitze Structure -/

section UnitInterval

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator unit interval `[0, 1]_M = {x ∈ M | 0 ≤ x ≤ 1}` of a concrete von Neumann
algebra `M`. -/
@[ext]
structure unitInterval (M : VonNeumannAlgebra H) : Type u where
  /-- Underlying element of `M`. -/
  val : M
  /-- Nonnegativity `0 ≤ val`. -/
  nonneg : (0 : M) ≤ val
  /-- Unit upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

namespace unitInterval

variable {M : VonNeumannAlgebra H}

/-- Coercion from `unitInterval M` to `M`. -/
instance instCoeOut : CoeOut (unitInterval M) M := ⟨unitInterval.val⟩

/-- Partial order on `unitInterval M` induced by the order on `M`. -/
noncomputable instance instPartialOrder : PartialOrder (unitInterval M) :=
  PartialOrder.lift unitInterval.val (fun _ _ h ↦ unitInterval.ext h)

/-- Coercion to `H →L[ℂ] H`. -/
abbrev toCLM (x : unitInterval M) : H →L[ℂ] H := (x.val : H →L[ℂ] H)

theorem isSelfAdjoint_val (x : unitInterval M) : IsSelfAdjoint x.val := by
  have hpos : (x.val : H →L[ℂ] H).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr x.nonneg)
  exact Subtype.ext hpos.isSelfAdjoint.star_eq

theorem le_iff_val {x y : unitInterval M} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

private lemma isSelfAdjoint_coe_iff {x : M} :
    IsSelfAdjoint (x : H →L[ℂ] H) ↔ IsSelfAdjoint x :=
  ⟨fun h ↦ Subtype.ext h.star_eq, fun h ↦ congrArg Subtype.val h.star_eq⟩

private lemma le_iff_re_inner {a b : M} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    a ≤ b ↔ ∀ ξ : H, (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re ≤ (⟪ξ, (b : H →L[ℂ] H) ξ⟫_ℂ).re := by
  change (a : H →L[ℂ] H) ≤ (b : H →L[ℂ] H) ↔ _
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun h ξ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h.re_inner_nonneg_right ξ
    rwa [RCLike.re_to_complex, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at h0
  · rw [ContinuousLinearMap.isPositive_def']
    refine ⟨(isSelfAdjoint_coe_iff.mpr hb).sub (isSelfAdjoint_coe_iff.mpr ha), fun ξ ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
      inner_conj_symm, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]
    exact h ξ

private lemma re_inner_mono {x y : unitInterval M} (h : x ≤ y) (ξ : H) :
    (⟪ξ, (x.val : H →L[ℂ] H) ξ⟫_ℂ).re ≤ (⟪ξ, (y.val : H →L[ℂ] H) ξ⟫_ℂ).re :=
  (le_iff_re_inner x.isSelfAdjoint_val y.isSelfAdjoint_val).mp h ξ

private lemma real_smul_nonneg_mem {r : ℝ} (hr : 0 ≤ r) {x : M} (hx : 0 ≤ x) :
    0 ≤ (r : ℂ) • x := by
  change (0 : H →L[ℂ] H) ≤ (r : ℂ) • (x : H →L[ℂ] H)
  have hpos : (x : H →L[ℂ] H).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hx)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun ξ ↦ ?_⟩
  · change star ((r : ℂ) • (x : H →L[ℂ] H)) = (r : ℂ) • (x : H →L[ℂ] H)
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hpos.isSelfAdjoint.star_eq]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
      smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    exact mul_nonneg hr (by simpa using hpos.re_inner_nonneg_left ξ)

private lemma real_smul_le_smul {r : ℝ} (hr : 0 ≤ r) {x y : M} (hxy : x ≤ y) :
    (r : ℂ) • x ≤ (r : ℂ) • y := by
  have h1 := real_smul_nonneg_mem hr (sub_nonneg.mpr hxy); rwa [smul_sub, sub_nonneg] at h1

/-- Least element `0` of `unitInterval M`. -/
instance instBot : Bot (unitInterval M) where bot := ⟨0, le_rfl, zero_le_one⟩

/-- Greatest element `1` of `unitInterval M`. -/
instance instTop : Top (unitInterval M) where top := ⟨1, zero_le_one, le_rfl⟩

@[simp] theorem coe_bot (M : VonNeumannAlgebra H) : ((⊥ : unitInterval M) : M) = 0 := rfl

@[simp] theorem coe_top (M : VonNeumannAlgebra H) : ((⊤ : unitInterval M) : M) = 1 := rfl

/-- Order-bounded instance on `unitInterval M`. -/
instance instBoundedOrder : BoundedOrder (unitInterval M) where
  bot_le x := x.nonneg
  le_top x := x.le_one

/-- Convex combination `(1 - p) • x + p • y` inside `unitInterval M` for `p ∈ (0, 1)`. -/
@[expose] noncomputable def baryOp (p : Set.Ioo (0 : ℝ) 1) (x y : unitInterval M) :
    unitInterval M :=
  ⟨((1 - (p : ℝ) : ℝ) : ℂ) • x.val + ((p : ℝ) : ℂ) • y.val, by
    exact add_nonneg (real_smul_nonneg_mem (sub_nonneg.mpr p.2.2.le) x.nonneg)
      (real_smul_nonneg_mem p.2.1.le y.nonneg), by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1.le; have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2.le
    have hsum : ((1 - (p : ℝ) : ℝ) : ℂ) • (1 : M) + ((p : ℝ) : ℂ) • (1 : M) = 1 := by
      rw [← add_smul]; norm_cast; simp
    exact (add_le_add (real_smul_le_smul hp1 x.le_one) (real_smul_le_smul hp0 y.le_one)).trans_eq
      hsum⟩

/-- Definitional unfolding of `baryOp`. -/
theorem baryOp_def (p : Set.Ioo (0 : ℝ) 1) (x y : unitInterval M) :
    (baryOp p x y : M) = ((1 - (p : ℝ) : ℝ) : ℂ) • x.val + ((p : ℝ) : ℂ) • y.val := rfl

/-- Canonical barycentric algebra structure on `unitInterval M`. -/
noncomputable instance instBarycentricAlgebra : BarycentricAlgebra (unitInterval M) where
  op := baryOp
  op_self p x := by ext; simp only [baryOp_def, ← add_smul]; norm_cast; simp
  op_symm p x y := by
    ext; simp only [baryOp_def, BarycentricAlgebra.coe_compl]
    rw [show (1 - (1 - (p : ℝ)) : ℝ) = (p : ℝ) by ring, add_comm]
  op_assoc p r x y z := by
    ext
    simp only [baryOp_def, BarycentricAlgebra.coe_dualMul, BarycentricAlgebra.coe_divDualMul,
      smul_add, smul_smul, add_assoc]
    set u : ℝ := (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ)
    have hu : u ≠ 0 := by
      have := p.2.1; have := r.2.1; have := p.2.2; have := r.2.2; dsimp [u]; nlinarith
    have hpr : (p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ) = u := by dsimp [u]; ring
    rw [hpr, show ((1 - (p : ℝ) : ℝ) : ℂ) * ((1 - (r : ℝ) : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) from by
        exact_mod_cast (by dsimp [u]; ring : (1 - (p : ℝ)) * (1 - (r : ℝ)) = 1 - u),
      show ((1 - (p : ℝ) : ℝ) : ℂ) * ((r : ℝ) : ℂ) =
          ((u : ℝ) : ℂ) * ((1 - (p : ℝ) / u : ℝ) : ℂ) from by
        exact_mod_cast (by rw [one_sub_div hu, mul_div_cancel₀ _ hu]; dsimp [u]; ring :
          (1 - (p : ℝ)) * (r : ℝ) = u * (1 - (p : ℝ) / u)),
      show ((p : ℝ) : ℂ) = ((u : ℝ) : ℂ) * (((p : ℝ) / u : ℝ) : ℂ) from by
        exact_mod_cast (mul_div_cancel₀ (p : ℝ) hu).symm]

/-- Canonical pointed barycentric algebra structure on `unitInterval M`. -/
noncomputable instance instPointedBarycentricAlgebra :
    Order.PointedBarycentricAlgebra (unitInterval M) where

@[simp, grind =]
theorem coe_op (p : Set.Ioo (0 : ℝ) 1) (x y : unitInterval M) :
    ((BarycentricAlgebra.op p x y : unitInterval M) : M) =
      ((1 - (p : ℝ) : ℝ) : ℂ) • x.val + ((p : ℝ) : ℂ) • y.val := rfl

@[simp, grind =]
theorem coe_convComb (r : Set.Icc (0 : ℝ) 1) (x y : unitInterval M) :
    ((BarycentricAlgebra.convComb r x y : unitInterval M) : M) =
      ((r : ℝ) : ℂ) • x.val + ((1 - (r : ℝ) : ℝ) : ℂ) • y.val := by
  classical
  rw [BarycentricAlgebra.convComb_def]
  split_ifs with h1 h0
  · rw [h1]; simp
  · rw [h0]; simp
  · simp only [coe_op]; rw [show (1 - (1 - (r : ℝ)) : ℝ) = (r : ℝ) by ring]

@[simp, grind =]
theorem coe_smulUnit (r : Set.Icc (0 : ℝ) 1) (x : unitInterval M) :
    ((Order.PointedBarycentricAlgebra.smulUnit r x : unitInterval M) : M) =
      ((r : ℝ) : ℂ) • x.val := by
  rw [Order.PointedBarycentricAlgebra.smulUnit_def, coe_convComb, coe_bot, smul_zero, add_zero]

private lemma exists_lub_unitInterval {D : Set (unitInterval M)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) :
    ∃ u : unitInterval M, IsLUB D u ∧ IsLUB (unitInterval.val '' D) u.val := by
  obtain ⟨u, hu_lub, hu_nonneg⟩ := exists_isLUB_of_directedOn_of_bddAbove_nonneg
    (hne.image unitInterval.val) (by rintro _ ⟨x, _, rfl⟩; exact x.nonneg)
    (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))
    ⟨1, by rintro _ ⟨x, _, rfl⟩; exact x.le_one⟩
  refine ⟨⟨u, hu_nonneg, hu_lub.2 (by rintro _ ⟨x, _, rfl⟩; exact x.le_one)⟩,
    ⟨fun x hx ↦ hu_lub.1 ⟨x, hx, rfl⟩,
      fun b hb ↦ hu_lub.2 (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)⟩, hu_lub⟩

/-- Vigier directed-completeness of `unitInterval M`: every nonempty upward-directed subset of
`[0, 1]_M` admits a least upper bound in `[0, 1]_M`. -/
instance instIsDirectedComplete : Order.IsDirectedComplete (unitInterval M) where
  exists_isLUB := fun _ hne hdir ↦ let ⟨u, hu, _⟩ := exists_lub_unitInterval hne hdir; ⟨u, hu⟩

private lemma re_inner_directed_lub {D : Set (unitInterval M)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) {u : unitInterval M} (hu : IsLUB D u) (ξ : H) :
    IsLUB ((fun x : unitInterval M ↦ (⟪ξ, (x.val : H →L[ℂ] H) ξ⟫_ℂ).re) '' D)
      (⟪ξ, (u.val : H →L[ℂ] H) ξ⟫_ℂ).re := by
  have hSdir : DirectedOn (· ≤ ·) (unitInterval.val '' D) :=
    directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)
  obtain ⟨w, hwD, hwS⟩ := exists_lub_unitInterval hne hdir
  rw [hu.unique hwD]
  have hsot := tendsto_sot_of_isLUB_directedOn (hne.image unitInterval.val)
    (by rintro _ ⟨x, _, rfl⟩; exact isSelfAdjoint_val x) hSdir hwS
  have hcont : Continuous (fun T : H →Lₚₜ[ℂ] H ↦ (⟪ξ, T ξ⟫_ℂ).re) :=
    Complex.continuous_re.comp ((continuous_const.inner continuous_id).comp
      (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H ξ).continuous)
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact re_inner_mono (hwD.1 hx) ξ, fun c hc ↦ ?_⟩
  have : Nonempty ↥(unitInterval.val '' D) := (hne.image unitInterval.val).to_subtype
  have : IsDirected ↥(unitInterval.val '' D) (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨z, hz, ha, hb⟩ := hSdir a.1 a.2 b.1 b.2; exact ⟨⟨z, hz⟩, ha, hb⟩⟩
  exact le_of_tendsto (hcont.continuousAt.tendsto.comp hsot)
    (Filter.Eventually.of_forall fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ hc ⟨x, hx, rfl⟩)

private lemma re_inner_nonneg_of_unitInterval (x : unitInterval M) (ξ : H) :
    0 ≤ (⟪ξ, (x.val : H →L[ℂ] H) ξ⟫_ℂ).re := by
  simpa using (le_iff_re_inner (by simp : IsSelfAdjoint (0 : M)) x.isSelfAdjoint_val).mp x.nonneg ξ

private lemma exists_gt_sub_of_isLUB_real {S : Set ℝ} (_hne : S.Nonempty) {u : ℝ} (hu : IsLUB S u)
    {δ : ℝ} (hδ : 0 < δ) : ∃ s ∈ S, u - δ < s := by
  by_contra h; push Not at h; linarith [hu.2 h]

private lemma re_inner_smul_real (r : ℝ) (x : M) (ξ : H) :
    (⟪ξ, (((r : ℂ) • x : M) : H →L[ℂ] H) ξ⟫_ℂ).re = r * (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re := by
  rw [SetLike.val_smul, smul_apply, inner_smul_right, Complex.re_ofReal_mul]

private lemma re_inner_add_mem (x y : M) (ξ : H) :
    (⟪ξ, ((x + y : M) : H →L[ℂ] H) ξ⟫_ℂ).re =
      (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re + (⟪ξ, (y : H →L[ℂ] H) ξ⟫_ℂ).re := by
  rw [AddMemClass.coe_add, add_apply, inner_add_right, Complex.add_re]

private lemma exists_gt_sub_of_isLUB_proj {α : Type*} {D : Set α} (hne : D.Nonempty)
    (g : α → unitInterval M) (hdir : DirectedOn (fun a b ↦ g a ≤ g b) D)
    {u : unitInterval M} (hu : IsLUB (g '' D) u) (ξ : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p ∈ D, (⟪ξ, (u.val : H →L[ℂ] H) ξ⟫_ℂ).re - δ <
      (⟪ξ, ((g p).val : H →L[ℂ] H) ξ⟫_ℂ).re := by
  obtain ⟨_, ⟨y, ⟨p, hp, rfl⟩, rfl⟩, hy⟩ := exists_gt_sub_of_isLUB_real ((hne.image _).image _)
    (re_inner_directed_lub (hne.image g) (directedOn_image.mpr hdir) hu ξ) hδ
  exact ⟨p, hp, hy⟩

/-- Every concrete von Neumann algebra unit interval `[0, 1]_M` is a Kegelspitze. -/
noncomputable instance instKegelspitze : Order.Kegelspitze (unitInterval M) where
  scottContinuous_smulUnit := fun D hne hdir ⟨r, x⟩ hDlub ↦ by
    obtain ⟨hD1, hD2⟩ := isLUB_prod.mp hDlub
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [le_iff_val,
        le_iff_re_inner (Order.PointedBarycentricAlgebra.smulUnit p.1 p.2).isSelfAdjoint_val
          (Order.PointedBarycentricAlgebra.smulUnit r x).isSelfAdjoint_val]
      intro ξ; rw [coe_smulUnit, coe_smulUnit, re_inner_smul_real, re_inner_smul_real]
      exact mul_le_mul (Subtype.coe_le_coe.mpr (hDlub.1 hp).1)
        (re_inner_mono (hDlub.1 hp).2 ξ) (re_inner_nonneg_of_unitInterval p.2 ξ) r.2.1
    · rw [le_iff_val, le_iff_re_inner
        (Order.PointedBarycentricAlgebra.smulUnit r x).isSelfAdjoint_val b.isSelfAdjoint_val]
      intro ξ; rw [coe_smulUnit, re_inner_smul_real]; by_contra hlt; push Not at hlt
      let a := (⟪ξ, (x.val : H →L[ℂ] H) ξ⟫_ℂ).re; let c := (⟪ξ, (b.val : H →L[ℂ] H) ξ⟫_ℂ).re
      have ha0 : 0 ≤ a := re_inner_nonneg_of_unitInterval x ξ
      let ε := (r : ℝ) * a - c; have hε : 0 < ε := sub_pos.mpr hlt
      let δ₁ := ε / (2 * (a + 1)); let δ₂ := ε / 2
      have hδ₁ : 0 < δ₁ := div_pos hε (by positivity)
      have hD1R : IsLUB ((fun q : Set.Icc (0 : ℝ) 1 ↦ (q : ℝ)) '' (Prod.fst '' D)) (r : ℝ) := by
        refine ⟨by rintro _ ⟨q, hq, rfl⟩; exact Subtype.coe_le_coe.mpr (hD1.1 hq), fun m hm ↦ ?_⟩
        obtain ⟨p₀, hp₀⟩ := hne
        have hm0 : 0 ≤ m := le_trans p₀.1.2.1 (hm ⟨p₀.1, ⟨p₀, hp₀, rfl⟩, rfl⟩)
        by_cases hm1 : m ≤ 1
        · exact Subtype.coe_le_coe.mpr
            (hD1.2 (fun q hq ↦ Subtype.coe_le_coe.mp (hm ⟨q, hq, rfl⟩)) :
              r ≤ (⟨m, hm0, hm1⟩ : Set.Icc (0 : ℝ) 1))
        · exact le_trans r.2.2 (le_of_not_ge hm1)
      obtain ⟨_, ⟨q₁, ⟨p₁, hp₁, rfl⟩, rfl⟩, hq₁⟩ :=
        exists_gt_sub_of_isLUB_real ((hne.image _).image _) hD1R hδ₁
      obtain ⟨p₂, hp₂, hy₂⟩ :=
        exists_gt_sub_of_isLUB_proj hne Prod.snd (hdir.mono fun _ _ h ↦ h.2) hD2 ξ (half_pos hε)
      obtain ⟨p, hpD, hp₁p, hp₂p⟩ := hdir p₁ hp₁ p₂ hp₂
      have hpx : a - δ₂ < (⟪ξ, (p.2.val : H →L[ℂ] H) ξ⟫_ℂ).re :=
        lt_of_lt_of_le hy₂ (re_inner_mono hp₂p.2 ξ)
      have hpb : (p.1 : ℝ) * (⟪ξ, (p.2.val : H →L[ℂ] H) ξ⟫_ℂ).re ≤ c := by
        have h := re_inner_mono (hb ⟨p, hpD, rfl⟩) ξ
        rwa [coe_smulUnit, re_inner_smul_real] at h
      have hlt1 : (r : ℝ) - (p.1 : ℝ) < δ₁ := by
        linarith [lt_of_lt_of_le hq₁ (Subtype.coe_le_coe.mpr hp₁p.1)]
      have h1' : ((r : ℝ) - (p.1 : ℝ)) * a < ε / 2 := calc
        ((r : ℝ) - (p.1 : ℝ)) * a ≤ δ₁ * a := mul_le_mul_of_nonneg_right hlt1.le ha0
        _ < δ₁ * (a + 1) := mul_lt_mul_of_pos_left (by linarith) hδ₁
        _ = ε / 2 := by dsimp [δ₁]; field_simp
      have h2' : (p.1 : ℝ) * (a - (⟪ξ, (p.2.val : H →L[ℂ] H) ξ⟫_ℂ).re) ≤ δ₂ :=
        (mul_le_mul p.1.2.2 (by linarith) (by linarith [re_inner_mono (hDlub.1 hpD).2 ξ])
          zero_le_one).trans_eq (one_mul _)
      dsimp [ε, δ₂] at h1' h2'; linarith
  scottContinuous_convComb r := fun D hne hdir ⟨x, y⟩ hDlub ↦ by
    obtain ⟨hD1, hD2⟩ := isLUB_prod.mp hDlub
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [le_iff_val, le_iff_re_inner (BarycentricAlgebra.convComb r p.1 p.2).isSelfAdjoint_val
        (BarycentricAlgebra.convComb r x y).isSelfAdjoint_val]
      intro ξ; rw [coe_convComb, coe_convComb, re_inner_add_mem, re_inner_add_mem,
        re_inner_smul_real, re_inner_smul_real, re_inner_smul_real, re_inner_smul_real]
      have h1 := re_inner_mono (hDlub.1 hp).1 ξ; have h2 := re_inner_mono (hDlub.1 hp).2 ξ
      nlinarith [r.2.1, r.2.2]
    · rw [le_iff_val, le_iff_re_inner (BarycentricAlgebra.convComb r x y).isSelfAdjoint_val
        b.isSelfAdjoint_val]
      intro ξ; rw [coe_convComb, re_inner_add_mem, re_inner_smul_real, re_inner_smul_real]
      by_contra hlt; push Not at hlt
      let ax := (⟪ξ, (x.val : H →L[ℂ] H) ξ⟫_ℂ).re; let ay := (⟪ξ, (y.val : H →L[ℂ] H) ξ⟫_ℂ).re
      let c := (⟪ξ, (b.val : H →L[ℂ] H) ξ⟫_ℂ).re
      let δ := (r : ℝ) * ax + (1 - (r : ℝ)) * ay - c; have hδ : 0 < δ := sub_pos.mpr hlt
      obtain ⟨p₁, hp₁, hx₁⟩ :=
        exists_gt_sub_of_isLUB_proj hne Prod.fst (hdir.mono fun _ _ h ↦ h.1) hD1 ξ hδ
      obtain ⟨p₂, hp₂, hy₂⟩ :=
        exists_gt_sub_of_isLUB_proj hne Prod.snd (hdir.mono fun _ _ h ↦ h.2) hD2 ξ hδ
      obtain ⟨p, hpD, hp₁p, hp₂p⟩ := hdir p₁ hp₁ p₂ hp₂
      have hpx := lt_of_lt_of_le hx₁ (re_inner_mono hp₁p.1 ξ)
      have hpy := lt_of_lt_of_le hy₂ (re_inner_mono hp₂p.2 ξ)
      have hpb : (r : ℝ) * (⟪ξ, (p.1.val : H →L[ℂ] H) ξ⟫_ℂ).re +
          (1 - (r : ℝ)) * (⟪ξ, (p.2.val : H →L[ℂ] H) ξ⟫_ℂ).re ≤ c := by
        have h := re_inner_mono (hb ⟨p, hpD, rfl⟩) ξ
        rwa [coe_convComb, re_inner_add_mem, re_inner_smul_real, re_inner_smul_real] at h
      by_cases hr : (r : ℝ) = 0
      · rw [hr] at hpb; have hδ0 : δ = ay - c := by dsimp [δ]; rw [hr]; ring
        linarith
      · have h1' := mul_lt_mul_of_pos_left hpx (lt_of_le_of_ne r.2.1 (Ne.symm hr))
        have h2' := mul_le_mul_of_nonneg_left hpy.le (sub_nonneg.mpr r.2.2)
        have hsum : (r : ℝ) * (ax - δ) + (1 - (r : ℝ)) * (ay - δ) = c := by dsimp [δ]; ring
        linarith

end unitInterval
end UnitInterval

/-! ### 3. Bounded Products of Concrete Von Neumann Algebras -/

section PiProduct

variable {ι : Type u} (M : ι → VNObject.{u})

/-- Carrier set of the bounded product `∏ i, (M i).alg` inside `B(ℓ²(ι, (M i).H))`. -/
@[expose] def piProductCarrier :
    Set (lp (fun i ↦ (M i).H) 2 →L[ℂ] lp (fun i ↦ (M i).H) 2) :=
  { T | ∃ (f : ∀ i, (M i).H →L[ℂ] (M i).H) (K : ℝ) (hK : 0 ≤ K) (hfK : ∀ i, ‖f i‖ ≤ K),
      (∀ i, f i ∈ (M i).alg) ∧ T = lp.mapCLM 2 f hK hfK }

theorem piProductCarrier_def :
    piProductCarrier M =
      { T | ∃ (f : ∀ i, (M i).H →L[ℂ] (M i).H) (K : ℝ) (hK : 0 ≤ K) (hfK : ∀ i, ‖f i‖ ≤ K),
        (∀ i, f i ∈ (M i).alg) ∧ T = lp.mapCLM 2 f hK hfK } := rfl

private lemma eval_mapCLM_apply {f : ∀ j, (M j).H →L[ℂ] (M j).H} {K : ℝ} (hK : 0 ≤ K)
    (hfK : ∀ j, ‖f j‖ ≤ K) (x : lp (fun j ↦ (M j).H) 2) (j : ι) :
    lp.mapCLM 2 f hK hfK x j = f j (x j) := by
  simpa only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply] using
    congrArg (fun L ↦ L x) (lp.evalCLM_comp_mapCLM (𝕜 := ℂ) (p := 2) f hK hfK j)

private lemma mapCLM_mem_centralizer {g : ∀ j, (M j).H →L[ℂ] (M j).H} {Kg : ℝ}
    (hKg : 0 ≤ Kg) (hgK : ∀ j, ‖g j‖ ≤ Kg)
    (hcomm : ∀ j, ∀ A ∈ (M j).alg, A * g j = g j * A) :
    lp.mapCLM 2 g hKg hgK ∈ Set.centralizer (piProductCarrier M) := by
  rintro T ⟨f, Kf, hKf, hfK, hfM, rfl⟩
  have h1 : lp.mapCLM 2 f hKf hfK * lp.mapCLM 2 g hKg hgK =
      lp.mapCLM 2 (fun j ↦ f j ∘L g j) (mul_nonneg hKf hKg)
        (fun j ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hfK j) (hgK j) (norm_nonneg _) hKf)) :=
    (lp.mapCLM_comp (p := 2) f g hKf hfK hKg hgK _ _).symm
  have h2 : lp.mapCLM 2 g hKg hgK * lp.mapCLM 2 f hKf hfK =
      lp.mapCLM 2 (fun j ↦ g j ∘L f j) (mul_nonneg hKg hKf)
        (fun j ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hgK j) (hfK j) (norm_nonneg _) hKg)) :=
    (lp.mapCLM_comp (p := 2) g f hKg hgK hKf hfK _ _).symm
  rw [h1, h2]
  exact lp.mapCLM_congr (funext fun j ↦ hcomm j (f j) (hfM j)) _ _ _ _

private noncomputable def coordProj [DecidableEq ι] (i : ι) :
    lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2 :=
  lp.mapCLM 2 (fun j ↦ if j = i then ContinuousLinearMap.id ℂ ((M j).H) else 0)
    zero_le_one (fun _ ↦ by split_ifs <;> simp [ContinuousLinearMap.norm_id_le])

private lemma coordProj_apply [DecidableEq ι] (i : ι) (x : lp (fun j ↦ (M j).H) 2) (j : ι) :
    coordProj M i x j = if j = i then x j else 0 := by
  rw [coordProj, eval_mapCLM_apply]; split_ifs <;> simp

private lemma coordProj_eq_single [DecidableEq ι] (i : ι) (x : lp (fun j ↦ (M j).H) 2) :
    coordProj M i x = lp.single 2 i (x i) := by
  ext j; rcases eq_or_ne j i with rfl | h
  · rw [coordProj_apply, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]
    exact (lp.single_apply_self (E := fun k ↦ (M k).H) 2 j (x j)).symm
  · rw [coordProj_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    exact (lp.single_apply_ne (E := fun k ↦ (M k).H) 2 i (x i) h).symm

private lemma coordProj_mem_centralizer [DecidableEq ι] (i : ι) :
    coordProj M i ∈ Set.centralizer (piProductCarrier M) :=
  mapCLM_mem_centralizer M zero_le_one _ fun j A _ ↦ by ext v; split_ifs <;> simp

private noncomputable def singleOp [DecidableEq ι] (i : ι) (C : (M i).H →L[ℂ] (M i).H) (j : ι) :
    (M j).H →L[ℂ] (M j).H := if h : j = i then h ▸ C else 0

private lemma singleOp_self [DecidableEq ι] (i : ι) (C : (M i).H →L[ℂ] (M i).H) :
    singleOp M i C i = C := by simp [singleOp]

private lemma singleOp_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) (C : (M i).H →L[ℂ] (M i).H) :
    singleOp M i C j = 0 := by simp [singleOp, h]

private lemma norm_singleOp_le [DecidableEq ι] (i j : ι) (C : (M i).H →L[ℂ] (M i).H) :
    ‖singleOp M i C j‖ ≤ ‖C‖ := by
  rcases eq_or_ne j i with rfl | h
  · rw [singleOp_self]
  · rw [singleOp_ne M h, norm_zero]; exact norm_nonneg C

private lemma single_comp_mem_centralizer [DecidableEq ι] (i : ι)
    {C : (M i).H →L[ℂ] (M i).H} (hC : C ∈ (M i).alg.commutant) :
    lp.mapCLM 2 (singleOp M i C) (norm_nonneg C) (fun j ↦ norm_singleOp_le M i j C) ∈
      Set.centralizer (piProductCarrier M) :=
  mapCLM_mem_centralizer M (norm_nonneg C) _ fun j A hA ↦ by
    rcases eq_or_ne j i with rfl | h
    · simpa [singleOp_self] using (VonNeumannAlgebra.mem_commutant_iff.mp hC) A hA
    · simp [singleOp_ne M h C]

/-- The `StarSubalgebra` underlying the bounded product `∏ i, (M i).alg`. -/
@[expose] noncomputable def piProductStarSubalgebra :
    StarSubalgebra ℂ (lp (fun i ↦ (M i).H) 2 →L[ℂ] lp (fun i ↦ (M i).H) 2) where
  carrier := piProductCarrier M
  mul_mem' := by
    rintro _ _ ⟨f, Kf, hKf, hfK, hfM, rfl⟩ ⟨g, Kg, hKg, hgK, hgM, rfl⟩
    exact ⟨fun i ↦ f i * g i, Kf * Kg, mul_nonneg hKf hKg,
      fun i ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hfK i) (hgK i) (norm_nonneg _) hKf),
      fun i ↦ mul_mem (hfM i) (hgM i), (lp.mapCLM_comp (p := 2) f g hKf hfK hKg hgK _ _).symm⟩
  one_mem' :=
    ⟨fun _ ↦ 1, 1, zero_le_one, fun _ ↦ ContinuousLinearMap.norm_id_le,
      fun i ↦ one_mem (M i).alg, (lp.mapCLM_id (p := 2) zero_le_one _).symm⟩
  add_mem' := by
    rintro _ _ ⟨f, Kf, hKf, hfK, hfM, rfl⟩ ⟨g, Kg, hKg, hgK, hgM, rfl⟩
    exact ⟨fun i ↦ f i + g i, Kf + Kg, add_nonneg hKf hKg,
      fun i ↦ (norm_add_le _ _).trans (add_le_add (hfK i) (hgK i)),
      fun i ↦ add_mem (hfM i) (hgM i), (lp.mapCLM_add (p := 2) f g hKf hfK hKg hgK _ _).symm⟩
  zero_mem' :=
    ⟨fun _ ↦ 0, 0, le_rfl, fun _ ↦ by simp, fun i ↦ zero_mem (M i).alg,
      (lp.mapCLM_zero (p := 2) le_rfl _).symm⟩
  algebraMap_mem' c := by
    refine ⟨fun i ↦ algebraMap ℂ ((M i).H →L[ℂ] (M i).H) c, ‖c‖, norm_nonneg c,
      fun i ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg c) ContinuousLinearMap.norm_id_le,
      fun i ↦ algebraMap_mem (M i).alg c, ?_⟩
    rw [lp.eq_mapCLM_iff]; intro i; ext x
    simp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    rfl
  star_mem' := by
    rintro _ ⟨f, Kf, hKf, hfK, hfM, rfl⟩
    exact ⟨fun i ↦ star (f i), Kf, hKf, fun i ↦ by simpa using hfK i,
      fun i ↦ star_mem (hfM i), lp.star_mapCLM f hKf hfK hKf (fun i ↦ by simpa using hfK i)⟩

@[simp] theorem coe_piProductStarSubalgebra :
    (piProductStarSubalgebra M :
      Set (lp (fun i ↦ (M i).H) 2 →L[ℂ] lp (fun i ↦ (M i).H) 2)) = piProductCarrier M := rfl

@[simp] theorem mem_piProductStarSubalgebra
    {T : lp (fun i ↦ (M i).H) 2 →L[ℂ] lp (fun i ↦ (M i).H) 2} :
    T ∈ piProductStarSubalgebra M ↔ T ∈ piProductCarrier M := Iff.rfl

private noncomputable def diagEntry [DecidableEq ι]
    (T : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2) (i : ι) :
    (M i).H →L[ℂ] (M i).H :=
  lp.evalCLM ℂ (fun j ↦ (M j).H) 2 i ∘L T ∘L
    lp.singleContinuousLinearMap ℂ (fun j ↦ (M j).H) 2 i

private lemma diagEntry_apply_eq [DecidableEq ι]
    (T : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2) (i : ι) (v : (M i).H) :
    diagEntry M T i v = T (lp.single (E := fun j ↦ (M j).H) 2 i v) i := by
  simp only [diagEntry, ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
    lp.singleContinuousLinearMap_apply]

private lemma diagEntry_apply [DecidableEq ι]
    (T : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2)
    (hT : T ∈ (piProductCarrier M).centralizer.centralizer) (i : ι)
    (x : lp (fun j ↦ (M j).H) 2) : T x i = diagEntry M T i (x i) := by
  have hT_comm : T * coordProj M i = coordProj M i * T :=
    (hT (coordProj M i) (coordProj_mem_centralizer M i)).symm
  have h1 : (coordProj M i * T) x i = T x i := by
    change coordProj M i (T x) i = T x i
    rw [coordProj_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have h3 : (T * coordProj M i) x i = diagEntry M T i (x i) := by
    change T (coordProj M i x) i = _; rw [coordProj_eq_single, diagEntry_apply_eq]
  rw [← h1, ← hT_comm, h3]

private lemma norm_diagEntry_le [DecidableEq ι]
    (T : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2) (i : ι) :
    ‖diagEntry M T i‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
  rw [diagEntry_apply_eq]
  exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ i).trans
    ((T.le_opNorm _).trans_eq (by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]))

private lemma diagEntry_mem_alg [DecidableEq ι]
    (T : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2)
    (hT : T ∈ (piProductCarrier M).centralizer.centralizer) (i : ι) :
    diagEntry M T i ∈ (M i).alg := by
  rw [← SetLike.mem_coe, ← (M i).alg.centralizer_centralizer]
  intro C hC
  have hC' : C ∈ (M i).alg.commutant := by
    rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant]; exact hC
  let g := singleOp M i C; have hgK : ∀ j, ‖g j‖ ≤ ‖C‖ := fun j ↦ norm_singleOp_le M i j C
  have hCcomm := hT _ (single_comp_mem_centralizer M i hC'); ext v
  have hlhs : (lp.mapCLM 2 g (norm_nonneg C) hgK (T (lp.single 2 i v))) i =
      C (diagEntry M T i v) := by
    rw [eval_mapCLM_apply]; dsimp only [g]; rw [singleOp_self, diagEntry_apply_eq]
  have hrhs : (T (lp.mapCLM 2 g (norm_nonneg C) hgK (lp.single 2 i v))) i =
      diagEntry M T i (C v) := by
    rw [lp.mapCLM_single]; dsimp only [g]; rw [singleOp_self, diagEntry_apply_eq]
  have hEq := congrArg (fun L : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2 ↦
    L (lp.single (E := fun j ↦ (M j).H) 2 i v) i) hCcomm
  change (lp.mapCLM 2 g (norm_nonneg C) hgK (T (lp.single 2 i v))) i =
    (T (lp.mapCLM 2 g (norm_nonneg C) hgK (lp.single 2 i v))) i at hEq
  rw [hlhs, hrhs] at hEq; exact hEq

/-- The bounded product `∏ i, M i` of a family of concrete von Neumann algebras, acting
diagonally on the Hilbert direct sum `ℓ²(ι, (M i).H)`. -/
@[expose] noncomputable def piProduct : VNObject.{u} where
  H := lp (fun i ↦ (M i).H) 2
  alg :=
    { toStarSubalgebra := piProductStarSubalgebra M
      centralizer_centralizer' := by
        classical
        apply Set.Subset.antisymm
        · intro T hT
          have hT_eq : T = lp.mapCLM 2 (diagEntry M T) (norm_nonneg T)
              (norm_diagEntry_le M T) := by
            rw [lp.eq_mapCLM_iff]; intro i; ext x
            simp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply]
            exact diagEntry_apply M T hT i x
          exact ⟨diagEntry M T, ‖T‖, norm_nonneg T, norm_diagEntry_le M T,
            diagEntry_mem_alg M T hT, hT_eq⟩
        · exact Set.subset_centralizer_centralizer }

theorem piProduct_H : (piProduct M).H = lp (fun i ↦ (M i).H) 2 := rfl

namespace piProduct

theorem mem_iff {T : (piProduct M).H →L[ℂ] (piProduct M).H} :
    T ∈ (piProduct M).alg ↔
      ∃ (f : ∀ i, (M i).H →L[ℂ] (M i).H) (K : ℝ) (hK : 0 ≤ K) (hfK : ∀ i, ‖f i‖ ≤ K),
        (∀ i, f i ∈ (M i).alg) ∧ T = lp.mapCLM 2 f hK hfK := Iff.rfl

/-- Construct an element of `(piProduct M).alg` from a uniformly norm-bounded family of elements
`f i : (M i).alg`. -/
@[expose] noncomputable def mk (f : ∀ i, (M i).alg) {K : ℝ} (hK : 0 ≤ K)
    (hfK : ∀ i, ‖(f i : (M i).H →L[ℂ] (M i).H)‖ ≤ K) : (piProduct M).alg :=
  ⟨lp.mapCLM 2 (fun i ↦ (f i : (M i).H →L[ℂ] (M i).H)) hK hfK,
    ⟨fun i ↦ (f i : (M i).H →L[ℂ] (M i).H), K, hK, hfK, fun i ↦ (f i).2, rfl⟩⟩

@[simp, grind =]
theorem coe_mk (f : ∀ i, (M i).alg) {K : ℝ} (hK : 0 ≤ K)
    (hfK : ∀ i, ‖(f i : (M i).H →L[ℂ] (M i).H)‖ ≤ K) :
    (mk M f hK hfK : (piProduct M).H →L[ℂ] (piProduct M).H) =
      lp.mapCLM 2 (fun i ↦ (f i : (M i).H →L[ℂ] (M i).H)) hK hfK := rfl

private lemma projCLM_eq_of_eq_mapCLM [DecidableEq ι] (i : ι)
    {T : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2}
    {f : ∀ j, (M j).H →L[ℂ] (M j).H} {K : ℝ} {hK : 0 ≤ K} {hfK : ∀ j, ‖f j‖ ≤ K}
    (hT : T = lp.mapCLM 2 f hK hfK) :
    lp.evalCLM ℂ (fun j ↦ (M j).H) 2 i ∘L T ∘L
      lp.singleContinuousLinearMap ℂ (fun j ↦ (M j).H) 2 i = f i := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply, hT,
    lp.singleContinuousLinearMap_apply]
  rw [lp.mapCLM_single, lp.single_apply_self]

/-- The `i`-th coordinate projection `⋆`-homomorphism `(piProduct M).alg →⋆ₐ[ℂ] (M i).alg`. -/
@[expose] noncomputable def proj (i : ι) : (piProduct M).alg →⋆ₐ[ℂ] (M i).alg where
  toFun x :=
    ⟨lp.evalCLM ℂ (fun j ↦ (M j).H) 2 i ∘L
        (id x.1 : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2) ∘L
        (let _ := Classical.decEq ι; lp.singleContinuousLinearMap ℂ (fun j ↦ (M j).H) 2 i), by
      let _ := Classical.decEq ι
      rcases x.2 with ⟨f, K, hK, hfK, hfM, hx⟩
      have hx' : (id x.1 : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2) =
          lp.mapCLM 2 f hK hfK := hx
      rw [projCLM_eq_of_eq_mapCLM M i hx']; exact hfM i⟩
  map_one' := by
    let _ := Classical.decEq ι; ext v
    simp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
      lp.singleContinuousLinearMap_apply]
    exact lp.single_apply_self (E := fun j ↦ (M j).H) 2 i v
  map_mul' x y := by
    let _ := Classical.decEq ι; let H := lp (fun j ↦ (M j).H) 2
    rcases x.2 with ⟨f, Kf, hKf, hfK, _, hx⟩; rcases y.2 with ⟨g, Kg, hKg, hgK, _, hy⟩
    have hx' : (id x.1 : H →L[ℂ] H) = lp.mapCLM 2 f hKf hfK := hx
    have hy' : (id y.1 : H →L[ℂ] H) = lp.mapCLM 2 g hKg hgK := hy
    ext v
    simp only [MulMemClass.coe_mul, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      lp.evalCLM_apply, lp.singleContinuousLinearMap_apply]
    change (id x.1 : H →L[ℂ] H) ((id y.1 : H →L[ℂ] H) (lp.single 2 i v)) i =
      (id x.1 : H →L[ℂ] H) (lp.single 2 i ((id y.1 : H →L[ℂ] H) (lp.single 2 i v) i)) i
    rw [hx', hy', lp.mapCLM_single, lp.single_apply_self]
  map_zero' := by
    let _ := Classical.decEq ι; let H := lp (fun j ↦ (M j).H) 2; ext v
    simp only [ZeroMemClass.coe_zero, zero_apply, ContinuousLinearMap.comp_apply,
      lp.evalCLM_apply, lp.singleContinuousLinearMap_apply]
    change (0 : H →L[ℂ] H) (lp.single 2 i v) i = 0; simp
  map_add' x y := by
    let _ := Classical.decEq ι; let H := lp (fun j ↦ (M j).H) 2; ext v
    simp only [AddMemClass.coe_add, add_apply, ContinuousLinearMap.comp_apply,
      lp.evalCLM_apply, lp.singleContinuousLinearMap_apply]
    change ((id x.1 : H →L[ℂ] H) + (id y.1 : H →L[ℂ] H)) (lp.single 2 i v) i =
      (id x.1 : H →L[ℂ] H) (lp.single 2 i v) i + (id y.1 : H →L[ℂ] H) (lp.single 2 i v) i
    simp
  commutes' c := by
    let _ := Classical.decEq ι; ext v
    simp only [Algebra.algebraMap_eq_smul_one, SetLike.val_smul, OneMemClass.coe_one,
      smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      lp.evalCLM_apply, lp.singleContinuousLinearMap_apply]
    change (c • lp.single (E := fun j ↦ (M j).H) 2 i v) i = c • v; simp
  map_star' x := by
    let _ := Classical.decEq ι; let H := lp (fun j ↦ (M j).H) 2
    rcases x.2 with ⟨f, K, hK, hfK, _, hx⟩
    have hx' : (id x.1 : H →L[ℂ] H) = lp.mapCLM 2 f hK hfK := hx
    ext v
    simp only [StarMemClass.coe_star, ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
      lp.singleContinuousLinearMap_apply]
    change (star (id x.1 : H →L[ℂ] H)) (lp.single 2 i v) i =
      (star (lp.evalCLM ℂ (fun j ↦ (M j).H) 2 i ∘L (id x.1 : H →L[ℂ] H) ∘L
        lp.singleContinuousLinearMap ℂ (fun j ↦ (M j).H) 2 i)) v
    rw [projCLM_eq_of_eq_mapCLM M i hx', hx',
      lp.star_mapCLM f hK hfK hK (fun j ↦ by simpa using hfK j),
      lp.mapCLM_single, lp.single_apply_self]

private lemma proj_val_eq_of_eq_mapCLM {x : (piProduct M).alg}
    {f : ∀ i, (M i).H →L[ℂ] (M i).H} {K : ℝ} {hK : 0 ≤ K} {hfK : ∀ i, ‖f i‖ ≤ K}
    (hx : (x.1 : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2) =
      lp.mapCLM 2 f hK hfK) (i : ι) :
    ((proj M i x : (M i).alg) : (M i).H →L[ℂ] (M i).H) = f i := by
  let _ := Classical.decEq ι; exact projCLM_eq_of_eq_mapCLM M i hx

@[simp]
theorem coe_proj_apply [DecidableEq ι] (i : ι) (x : (piProduct M).alg) (v : (M i).H) :
    ((proj M i x : (M i).alg) : (M i).H →L[ℂ] (M i).H) v =
      (show lp (fun j ↦ (M j).H) 2 from
        (id x.1 : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2) (lp.single 2 i v)) i := by
  rcases x.2 with ⟨f, K, hK, hfK, _, hx⟩
  have hx' : (id x.1 : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2) =
      lp.mapCLM 2 f hK hfK := hx
  rw [proj_val_eq_of_eq_mapCLM M hx' i, hx', lp.mapCLM_single, lp.single_apply_self]

@[simp] theorem proj_one (i : ι) : proj M i 1 = 1 := map_one (proj M i)

@[simp] theorem proj_zero (i : ι) : proj M i 0 = 0 := map_zero (proj M i)

@[simp] theorem proj_mul (i : ι) (x y : (piProduct M).alg) :
    proj M i (x * y) = proj M i x * proj M i y := map_mul (proj M i) x y

@[simp] theorem proj_add (i : ι) (x y : (piProduct M).alg) :
    proj M i (x + y) = proj M i x + proj M i y := map_add (proj M i) x y

@[simp] theorem proj_sub (i : ι) (x y : (piProduct M).alg) :
    proj M i (x - y) = proj M i x - proj M i y := map_sub (proj M i) x y

theorem proj_smul (i : ι) (c : ℂ) (x : (piProduct M).alg) :
    proj M i (c • x) = c • proj M i x := map_smul (proj M i) c x

@[simp] theorem proj_star (i : ι) (x : (piProduct M).alg) :
    proj M i (star x) = star (proj M i x) := map_star (proj M i) x

@[simp, grind =]
theorem proj_mk (f : ∀ i, (M i).alg) {K : ℝ} (hK : 0 ≤ K)
    (hfK : ∀ i, ‖(f i : (M i).H →L[ℂ] (M i).H)‖ ≤ K) (i : ι) :
    proj M i (mk M f hK hfK) = f i :=
  Subtype.ext (proj_val_eq_of_eq_mapCLM M (x := mk M f hK hfK) (K := K) (hK := hK) (hfK := hfK)
    rfl i)

lemma norm_proj_le (x : (piProduct M).alg) (i : ι) :
    ‖((proj M i x : (M i).alg) : (M i).H →L[ℂ] (M i).H)‖ ≤
      ‖(x.1 : (piProduct M).H →L[ℂ] (piProduct M).H)‖ := by
  rcases x.2 with ⟨f, K, hK, hfK, _, hx⟩; rw [proj_val_eq_of_eq_mapCLM M hx i]
  have hx' : (x.1 : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2) =
      lp.mapCLM 2 f hK hfK := hx
  rw [show ‖(x.1 : (piProduct M).H →L[ℂ] (piProduct M).H)‖ =
      ‖(x.1 : lp (fun j ↦ (M j).H) 2 →L[ℂ] lp (fun j ↦ (M j).H) 2)‖ from rfl, hx']
  exact lp.norm_le_norm_mapCLM f hK hfK i

theorem mk_proj (x : (piProduct M).alg) :
    mk M (fun i ↦ proj M i x) (norm_nonneg (x.1 : (piProduct M).H →L[ℂ] (piProduct M).H))
      (norm_proj_le M x) = x := by
  rcases x.2 with ⟨f, K, hK, hfK, _, hx⟩
  exact Subtype.ext ((lp.mapCLM_congr (funext fun i ↦ proj_val_eq_of_eq_mapCLM M hx i)
    (norm_nonneg (x.1 : (piProduct M).H →L[ℂ] (piProduct M).H)) (norm_proj_le M x)
    hK hfK).trans hx.symm)

theorem ext_proj {x y : (piProduct M).alg} (h : ∀ i, proj M i x = proj M i y) : x = y := by
  rw [← mk_proj M x, ← mk_proj M y]
  exact Subtype.ext (lp.mapCLM_congr (funext fun i ↦ congrArg Subtype.val (h i))
    (norm_nonneg (x.1 : (piProduct M).H →L[ℂ] (piProduct M).H)) (norm_proj_le M x)
    (norm_nonneg (y.1 : (piProduct M).H →L[ℂ] (piProduct M).H)) (norm_proj_le M y))

theorem le_iff_proj {x y : (piProduct M).alg} : x ≤ y ↔ ∀ i, proj M i x ≤ proj M i y := by
  classical
  let H := lp (fun j ↦ (M j).H) 2
  rcases (y - x).2 with ⟨f, K, hK, hfK, _, hxy⟩
  have hxy' : ((y - x : (piProduct M).alg).1 : H →L[ℂ] H) = lp.mapCLM 2 f hK hfK := hxy
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · rw [← sub_nonneg, ← proj_sub]
    change (0 : (M i).H →L[ℂ] (M i).H) ≤
      ((proj M i (y - x) : (M i).alg) : (M i).H →L[ℂ] (M i).H)
    rw [proj_val_eq_of_eq_mapCLM M hxy' i]
    have hpos : (lp.mapCLM 2 f hK hfK).IsPositive := by
      rw [← hxy']
      exact ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr (sub_nonneg.mpr h))
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨((lp.isSelfAdjoint_mapCLM_iff f hK hfK).mp hpos.isSelfAdjoint) i, fun v ↦ ?_⟩
    have hv := hpos.re_inner_nonneg_left (lp.single 2 i v); rw [lp.mapCLM_single] at hv
    have hin : ⟪lp.single (E := fun j ↦ (M j).H) 2 i (f i v),
        lp.single (E := fun j ↦ (M j).H) 2 i v⟫_ℂ = ⟪f i v, v⟫_ℂ := by
      rw [lp.inner_eq_tsum]
      exact (tsum_eq_single i fun j hj ↦ by
        rw [lp.single_apply_ne (E := fun j ↦ (M j).H) 2 i (f i v) hj, inner_zero_left]).trans
        (by rw [lp.single_apply_self, lp.single_apply_self])
    rwa [hin] at hv
  · have hf_pos : ∀ i, (f i).IsPositive := fun i ↦ by
      rw [← proj_val_eq_of_eq_mapCLM M hxy' i, proj_sub]
      exact ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr (sub_nonneg.mpr (h i)))
    rw [← sub_nonneg]; change (0 : H →L[ℂ] H) ≤ ((y - x : (piProduct M).alg).1 : H →L[ℂ] H)
    rw [hxy', ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨(lp.isSelfAdjoint_mapCLM_iff f hK hfK).mpr fun i ↦ (hf_pos i).isSelfAdjoint,
      fun ξ ↦ ?_⟩
    have hsum : Summable (fun i ↦ ⟪f i (ξ i), ξ i⟫_ℂ) :=
      (lp.hasSum_inner (𝕜 := ℂ) (lp.mapCLM 2 f hK hfK ξ) ξ).summable.congr
        fun i ↦ by rw [eval_mapCLM_apply]
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
      show ⟪lp.mapCLM 2 f hK hfK ξ, ξ⟫_ℂ = ∑' i, ⟪f i (ξ i), ξ i⟫_ℂ from
        by rw [lp.inner_eq_tsum]; exact tsum_congr fun i ↦ by rw [eval_mapCLM_apply],
      Complex.re_tsum hsum]
    exact tsum_nonneg fun i ↦ by simpa using (hf_pos i).re_inner_nonneg_left (ξ i)

lemma norm_dite_alg_le [DecidableEq ι] (i j : ι) (a : (M i).alg) :
    ‖((if h : j = i then h ▸ a else 0 : (M j).alg) : (M j).H →L[ℂ] (M j).H)‖ ≤
      ‖(a : (M i).H →L[ℂ] (M i).H)‖ := by
  rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Non-unital coordinate inclusion `(M i).alg →⋆ₙₐ[ℂ] (piProduct M).alg` placing an element
in the `i`-th summand and `0` elsewhere. -/
@[expose] noncomputable def inl [DecidableEq ι] (i : ι) : (M i).alg →⋆ₙₐ[ℂ] (piProduct M).alg where
  toFun a :=
    mk M (fun j ↦ if h : j = i then h ▸ a else 0) (norm_nonneg (a : (M i).H →L[ℂ] (M i).H))
      (fun j ↦ norm_dite_alg_le M i j a)
  map_mul' a b := by
    apply ext_proj M; intro j; rw [proj_mul, proj_mk, proj_mk, proj_mk]
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  map_zero' := by
    apply ext_proj M; intro j; rw [proj_zero, proj_mk]
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  map_add' a b := by
    apply ext_proj M; intro j; rw [proj_add, proj_mk, proj_mk, proj_mk]
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  map_smul' c a := by
    apply ext_proj M; intro j; rw [proj_smul, proj_mk, proj_mk]
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  map_star' a := by
    apply ext_proj M; intro j; rw [proj_star, proj_mk, proj_mk]
    rcases eq_or_ne j i with rfl | h <;> simp [*]

theorem inl_def [DecidableEq ι] (i : ι) (a : (M i).alg) :
    inl M i a = mk M (fun j ↦ if h : j = i then h ▸ a else 0)
      (norm_nonneg (a : (M i).H →L[ℂ] (M i).H)) (fun j ↦ norm_dite_alg_le M i j a) := rfl

@[simp, grind =] theorem proj_inl_self [DecidableEq ι] (i : ι) (a : (M i).alg) :
    proj M i (inl M i a) = a := by rw [inl_def, proj_mk]; simp

@[simp, grind =] theorem proj_inl_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) (a : (M i).alg) :
    proj M j (inl M i a) = 0 := by rw [inl_def, proj_mk]; simp [h]

lemma norm_reindex_proj_le {κ : Type u} (N : κ → VNObject.{u}) (e : ι ≃ κ)
    (x : (piProduct (fun i ↦ N (e i))).alg) (k : κ) :
    ‖((e.apply_symm_apply k ▸ proj (fun i ↦ N (e i)) (e.symm k) x :
        (N k).alg) : (N k).H →L[ℂ] (N k).H)‖ ≤
      ‖(x.1 : (piProduct (fun i ↦ N (e i))).H →L[ℂ] (piProduct (fun i ↦ N (e i))).H)‖ := by
  have h1 := norm_proj_le (fun i ↦ N (e i)) x (e.symm k)
  have hrec : ∀ {k₁ k₂ : κ} (hk : k₁ = k₂) (a : (N k₁).alg),
      ‖((hk ▸ a : (N k₂).alg) : (N k₂).H →L[ℂ] (N k₂).H)‖ =
        ‖(a : (N k₁).H →L[ℂ] (N k₁).H)‖ := fun hk a ↦ by subst hk; rfl
  rwa [hrec (e.apply_symm_apply k)]

private lemma proj_eq_rec {κ : Type u} (N : κ → VNObject.{u})
    (x : (piProduct N).alg) {k₁ k₂ : κ} (h : k₁ = k₂) :
    proj N k₂ x = h ▸ proj N k₁ x := by subst h; rfl

private lemma rec_map_op {κ : Type u} {F : κ → Type*} {k₁ k₂ : κ} (h : k₁ = k₂)
    {β : Type*} (op : ∀ k, F k → β → F k) (a : F k₁) (b : β) :
    (h ▸ op k₁ a b : F k₂) = op k₂ (h ▸ a) b := by subst h; rfl

private lemma rec_map_op₂ {κ : Type u} {F : κ → Type*} {k₁ k₂ : κ} (h : k₁ = k₂)
    (op : ∀ k, F k → F k → F k) (a b : F k₁) :
    (h ▸ op k₁ a b : F k₂) = op k₂ (h ▸ a) (h ▸ b) := by subst h; rfl

private lemma rec_map_op₁ {κ : Type u} {F : κ → Type*} {k₁ k₂ : κ} (h : k₁ = k₂)
    (op : ∀ k, F k → F k) (a : F k₁) :
    (h ▸ op k₁ a : F k₂) = op k₂ (h ▸ a) := by subst h; rfl

/-- Reindexing equivalence between bounded products along an index equivalence `e : ι ≃ κ`. -/
@[expose] noncomputable def reindexEquiv {κ : Type u} (N : κ → VNObject.{u}) (e : ι ≃ κ) :
    (piProduct (fun i ↦ N (e i))).alg ≃⋆ₐ[ℂ] (piProduct N).alg where
  toFun x := mk N (fun k ↦ e.apply_symm_apply k ▸ proj (fun i ↦ N (e i)) (e.symm k) x)
    (norm_nonneg (x.1 : _ →L[ℂ] _)) (norm_reindex_proj_le N e x)
  invFun y := mk (fun i ↦ N (e i)) (fun i ↦ proj N (e i) y)
    (norm_nonneg (y.1 : _ →L[ℂ] _)) (fun i ↦ norm_proj_le N y (e i))
  left_inv x := by
    apply ext_proj; intro i; rw [proj_mk, proj_mk]
    have h1 : e.symm (e i) = i := e.symm_apply_apply i
    have hproj : ∀ {i₁ i₂ : ι} (hi : i₁ = i₂) (a : (N (e i₁)).alg),
        (hi ▸ a : (N (e i₂)).alg) = ((congrArg e hi ▸ a : (N (e i₂)).alg)) :=
      fun hi a ↦ by subst hi; rfl
    rw [show e.apply_symm_apply (e i) = congrArg e (e.symm_apply_apply i) from
      Subsingleton.elim _ _, ← hproj h1]
    exact (proj_eq_rec (fun j ↦ N (e j)) x h1).symm
  right_inv y := by
    apply ext_proj; intro k; rw [proj_mk, proj_mk]
    exact (proj_eq_rec N y (e.apply_symm_apply k)).symm
  map_mul' x y := by
    apply ext_proj; intro k; rw [proj_mul, proj_mk, proj_mk, proj_mk, proj_mul]
    exact rec_map_op₂ (F := fun k ↦ (N k).alg) (e.apply_symm_apply k) (fun _ a b ↦ a * b) _ _
  map_add' x y := by
    apply ext_proj; intro k; rw [proj_add, proj_mk, proj_mk, proj_mk, proj_add]
    exact rec_map_op₂ (F := fun k ↦ (N k).alg) (e.apply_symm_apply k) (fun _ a b ↦ a + b) _ _
  map_smul' c x := by
    apply ext_proj; intro k; rw [proj_smul, proj_mk, proj_mk, proj_smul]
    exact rec_map_op (F := fun k ↦ (N k).alg) (e.apply_symm_apply k) (fun _ a c ↦ c • a) _ c
  map_star' x := by
    apply ext_proj; intro k; rw [proj_star, proj_mk, proj_mk, proj_star]
    exact rec_map_op₁ (F := fun k ↦ (N k).alg) (e.apply_symm_apply k) (fun _ a ↦ star a) _

@[simp]
theorem proj_reindexEquiv {κ : Type u} (N : κ → VNObject.{u}) (e : ι ≃ κ)
    (x : (piProduct (fun i ↦ N (e i))).alg) (k : κ) :
    proj N k (reindexEquiv N e x) =
      e.apply_symm_apply k ▸ proj (fun i ↦ N (e i)) (e.symm k) x := by
  dsimp only [reindexEquiv]; exact proj_mk N _ _ _ k

@[simp]
theorem proj_reindexEquiv_symm {κ : Type u} (N : κ → VNObject.{u}) (e : ι ≃ κ)
    (y : (piProduct N).alg) (i : ι) :
    proj (fun j ↦ N (e j)) i ((reindexEquiv N e).symm y) = proj N (e i) y := by
  dsimp only [reindexEquiv]; exact proj_mk (fun j ↦ N (e j)) _ _ _ i

end piProduct

end PiProduct

end VonNeumannAlgebra
