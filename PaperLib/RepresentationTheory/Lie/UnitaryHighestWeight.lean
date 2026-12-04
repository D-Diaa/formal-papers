/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.CompactRealForm
public import PaperLib.LinearAlgebra.SesquilinearForm.PosDef
public import TauCeti.Algebra.Lie.HighestWeight.Basic
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
public import TauCeti.Algebra.Lie.Sl2.Standard

import Mathlib.Algebra.Lie.Classical
import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.Sl2.HighestWeight

/-!
# Contravariant Hermitian Forms and Unitary Highest-Weight Modules

This module introduces contravariant positive-definite Hermitian forms with respect to a
conjugate-linear Lie involution `LieAlgebra.ConjLieInvolution`, establishes orthogonal stability
and finite-dimensional complete reducibility (`PaperLib.LieModule.IsContravariantHermitian`),
develops unitary highest-weight modules (`PaperLib.LieModule.IsUnitaryHighestWeight`) with coroot
nonnegativity and irreducibility without finite-dimensionality assumptions, and constructs the
spin-`1/2` unitary highest-weight representation over `sl(2, ℂ)`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LieModule.IsContravariantHermitian`: `θ`-contravariant positive-definite Hermitian
  forms on complex Lie modules.
* `PaperLib.LieModule.IsContravariantHermitian.orthogonal`: the `B`-orthogonal Lie submodule of a
  complex `L`-submodule.
* `PaperLib.LieModule.IsUnitaryHighestWeight`: cyclic highest-weight modules equipped with a
  `θ`-contravariant positive-definite Hermitian form.
* `PaperLib.LieModule.spinHalfForm`: the standard positive-definite Hermitian form on the
  spin-`1/2` `sl(2, ℂ)`-module `TauCeti.Sl2Std ℂ 1`.

## Main results

* `PaperLib.LieModule.IsContravariantHermitian.skew_of_mem_fixedRealSubalgebra`: elements of
  `θ.fixedRealSubalgebra` act skew-Hermitianly with respect to `B`.
* `PaperLib.LieModule.IsContravariantHermitian.isCompl_orthogonal`: orthogonal complete
  reducibility `IsCompl W (hB.orthogonal W)` on finite-dimensional representations.
* `PaperLib.LieModule.IsUnitaryHighestWeight.apply_coroot_nonneg`: highest weights of unitary
  highest-weight modules take real nonnegative values on positive coroots.
* `PaperLib.LieModule.IsUnitaryHighestWeight.isIrreducible`: any unitary highest-weight module
  whose Cartan subalgebra is `θ`-stable is irreducible without assuming finite dimensionality.
* `PaperLib.LieModule.spinHalf_isContravariantHermitian`,
  `PaperLib.LieModule.spinHalf_isUnitaryHighestWeight`: verification that the spin-`1/2` module
  `TauCeti.Sl2Std ℂ 1` is a unitary highest-weight module of highest weight `1`.

## References

* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972] (1972),
  Graduate Texts in Mathematics 9, §§7.2, 20.1--20.3, MR323842.
* A. W. Knapp, *Lie Groups Beyond an Introduction* (2002), Progress in Mathematics 140, Chapters I
  and VI, §1, MR1920389.
-/

public section

open scoped ComplexOrder

namespace PaperLib.LieModule

open _root_.LieModule

/-! ### 1. Contravariant Hermitian forms -/

section ContravariantHermitian

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V]

/-- A Hermitian form `B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ` on a complex `L`-module `V` is **contravariant**
with respect to `θ : LieAlgebra.ConjLieInvolution L` if `B` is positive definite and
`B ⁅θ x, u⁆ v + B u ⁅x, v⁆ = 0` for all `x : L` and `u, v : V`. -/
def IsContravariantHermitian (θ : LieAlgebra.ConjLieInvolution L)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  B.IsPosDef ∧ ∀ (x : L) (u v : V), B ⁅θ x, u⁆ v + B u ⁅x, v⁆ = 0

/-- Characterization of `PaperLib.LieModule.IsContravariantHermitian`. -/
@[grind =]
theorem isContravariantHermitian_iff {θ : LieAlgebra.ConjLieInvolution L}
    {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    IsContravariantHermitian θ B ↔
      B.IsPosDef ∧ ∀ (x : L) (u v : V), B ⁅θ x, u⁆ v + B u ⁅x, v⁆ = 0 := Iff.rfl

namespace IsContravariantHermitian

variable {θ : LieAlgebra.ConjLieInvolution L} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

/-- The underlying positive-definite Hermitian form of a contravariant Hermitian form. -/
theorem isPosDef (hB : IsContravariantHermitian θ B) : B.IsPosDef := hB.1

/-- A contravariant Hermitian form is conjugate-symmetric. -/
theorem isSymm (hB : IsContravariantHermitian θ B) : B.IsSymm := hB.1.isSymm

/-- Contravariance relation `B ⁅θ x, u⁆ v + B u ⁅x, v⁆ = 0`. -/
theorem contravariant (hB : IsContravariantHermitian θ B) (x : L) (u v : V) :
    B ⁅θ x, u⁆ v + B u ⁅x, v⁆ = 0 := hB.2 x u v

/-- Moving `x : L` from the second slot to the first slot introduces `-θ x`. -/
theorem apply_lie_right (hB : IsContravariantHermitian θ B) (x : L) (u v : V) :
    B u ⁅x, v⁆ = -B ⁅θ x, u⁆ v :=
  eq_neg_of_add_eq_zero_right (hB.contravariant x u v)

/-- Moving `x : L` from the first slot to the second slot introduces `-θ x`. -/
theorem apply_lie_left (hB : IsContravariantHermitian θ B) (x : L) (u v : V) :
    B ⁅x, u⁆ v = -B u ⁅θ x, v⁆ := by
  have h := hB.contravariant (θ x) u v
  rw [θ.apply_apply x] at h
  exact eq_neg_of_add_eq_zero_left h

/-- On the compact real form `θ.fixedRealSubalgebra`, the action is skew-Hermitian. -/
theorem skew_of_mem_fixedRealSubalgebra [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]
    (hB : IsContravariantHermitian θ B) {x : L} (hx : x ∈ θ.fixedRealSubalgebra) (u v : V) :
    B ⁅x, u⁆ v = -B u ⁅x, v⁆ := by
  have h := hB.apply_lie_left x u v
  rwa [(LieAlgebra.ConjLieInvolution.mem_fixedRealSubalgebra_iff θ).mp hx] at h

/-- The `B`-orthogonal complement of a complex `L`-submodule `W`. -/
def orthogonal (hB : IsContravariantHermitian θ B)
    (W : LieSubmodule ℂ L V) : LieSubmodule ℂ L V where
  carrier := {v : V | ∀ w ∈ W, B w v = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {v₁ v₂} h₁ h₂ w hw := by simp [h₁ w hw, h₂ w hw]
  smul_mem' c {v} hv w hw := by simp [hv w hw]
  lie_mem {x v} hv w hw := by
    rw [hB.apply_lie_right x w v, hv ⁅θ x, w⁆ (W.lie_mem hw), neg_zero]

/-- Membership in `hB.orthogonal W` means orthogonality to every element of `W`. -/
@[grind =]
theorem mem_orthogonal_iff (hB : IsContravariantHermitian θ B)
    {W : LieSubmodule ℂ L V} {v : V} : v ∈ hB.orthogonal W ↔ ∀ w ∈ W, B w v = 0 := Iff.rfl

/-- The orthogonal complement of `⊥` is `⊤`. -/
@[simp]
theorem orthogonal_bot (hB : IsContravariantHermitian θ B) : hB.orthogonal ⊥ = ⊤ :=
  eq_top_iff.mpr fun _ _ w hw ↦ by
    rw [(LieSubmodule.mem_bot w).mp hw, map_zero, LinearMap.zero_apply]

/-- The orthogonal complement of `⊤` is `⊥`. -/
@[simp]
theorem orthogonal_top (hB : IsContravariantHermitian θ B) : hB.orthogonal ⊤ = ⊥ :=
  eq_bot_iff.mpr fun v hv ↦ (LieSubmodule.mem_bot v).mpr
    (hB.isPosDef.apply_self_eq_zero_iff.mp (hv v (LieSubmodule.mem_top v)))

/-- Taking orthogonal complements reverses inclusion of Lie submodules. -/
@[gcongr]
theorem orthogonal_antitone (hB : IsContravariantHermitian θ B) : Antitone hB.orthogonal :=
  fun _ _ hle _ hv w hw ↦ hv w (hle hw)

/-- A Lie submodule and its `B`-orthogonal complement are disjoint. -/
theorem disjoint_orthogonal (hB : IsContravariantHermitian θ B) (W : LieSubmodule ℂ L V) :
    Disjoint W (hB.orthogonal W) :=
  disjoint_iff.mpr <| eq_bot_iff.mpr fun v ⟨hvW, hvO⟩ ↦
    (LieSubmodule.mem_bot v).mpr (hB.isPosDef.apply_self_eq_zero_iff.mp (hvO v hvW))

/-- The infimum of a Lie submodule with its `B`-orthogonal complement is `⊥`. -/
@[simp]
theorem inf_orthogonal_eq_bot (hB : IsContravariantHermitian θ B) (W : LieSubmodule ℂ L V) :
    W ⊓ hB.orthogonal W = ⊥ :=
  (hB.disjoint_orthogonal W).eq_bot

/-- Orthogonal complete reducibility on finite-dimensional representations. -/
theorem isCompl_orthogonal [FiniteDimensional ℂ V]
    (hB : IsContravariantHermitian θ B) (W : LieSubmodule ℂ L V) :
    IsCompl W (hB.orthogonal W) := by
  let instModR : Module ℝ V := Module.complexToReal V
  let instTowerR : IsScalarTower ℝ ℂ V := RestrictScalars.isScalarTower ℝ ℂ V
  have instFinR : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  -- Step 1: Form the real symmetric bilinear part `Bre (x, y) = (B x y).re`.
  let Bre : LinearMap.BilinForm ℝ V :=
    LinearMap.mk₂ ℝ (fun x y ↦ (B x y).re)
      (fun _ _ _ ↦ by simp)
      (fun r x y ↦ by
        rw [← algebraMap_smul ℂ r x, Complex.coe_algebraMap, map_smulₛₗ, LinearMap.smul_apply,
          Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul, smul_eq_mul])
      (fun _ _ _ ↦ by simp)
      (fun r x y ↦ by
        rw [← algebraMap_smul ℂ r y, Complex.coe_algebraMap, map_smul, smul_eq_mul,
          Complex.re_ofReal_mul, smul_eq_mul])
  have hsymm : Bre.IsRefl := (LinearMap.BilinForm.isSymm_iff.mpr ⟨fun x y ↦ by
    simpa [Bre, Complex.star_def, Complex.conj_re] using
      congrArg Complex.re (hB.isSymm.eq x y)⟩).isRefl
  -- Step 2: Positive definiteness of `B` makes `Bre` nondegenerate on `W`.
  let WR : Submodule ℝ V := W.toSubmodule.restrictScalars ℝ
  have hnondeg : (Bre.restrict WR).Nondegenerate := by
    refine ⟨fun ⟨x, hx⟩ h0 ↦ Subtype.ext ?_, fun ⟨x, hx⟩ h0 ↦ Subtype.ext ?_⟩ <;>
      exact hB.isPosDef.apply_self_eq_zero_iff.mp (Complex.ext (by simpa [Bre] using h0 ⟨x, hx⟩)
        (hB.isPosDef.isPosSemidef.im_apply_self_eq_zero x))
  -- Step 3: Lift the real orthogonal splitting to `W ⊔ hB.orthogonal W = ⊤`.
  have hcomplR := Bre.isCompl_orthogonal_of_restrict_nondegenerate hsymm hnondeg
  refine ⟨hB.disjoint_orthogonal W, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
  obtain ⟨w, hw, u, hu, rfl⟩ :=
    Submodule.mem_sup.mp (hcomplR.sup_eq_top ▸ Submodule.mem_top (x := v))
  refine Submodule.add_mem_sup hw fun z hz ↦ Complex.ext (by simpa [Bre] using hu z hz) ?_
  simpa [Bre] using hu (Complex.I • z) (W.smul_mem Complex.I hz)

end IsContravariantHermitian

end ContravariantHermitian

/-! ### 2. Unitary highest-weight modules -/

section UnitaryHighestWeight

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [IsTriangularizable ℂ H L] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule L V]

/-- A cyclic highest-weight module `(V, v)` of highest weight `lam` is a **unitary highest-weight
module** (with respect to `θ`) if it admits a `θ`-contravariant positive-definite Hermitian form
`B`. -/
def IsUnitaryHighestWeight (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (θ : LieAlgebra.ConjLieInvolution L) (lam : Module.Dual ℂ H) (v : V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  TauCeti.IsHighestWeightVector b lam v ∧ LieSubmodule.lieSpan ℂ L {v} = ⊤ ∧
    IsContravariantHermitian θ B

/-- Characterization of `PaperLib.LieModule.IsUnitaryHighestWeight`. -/
@[grind =]
theorem isUnitaryHighestWeight_iff {b : (LieAlgebra.IsKilling.rootSystem H).Base}
    {θ : LieAlgebra.ConjLieInvolution L} {lam : Module.Dual ℂ H} {v : V}
    {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    IsUnitaryHighestWeight b θ lam v B ↔
      TauCeti.IsHighestWeightVector b lam v ∧ LieSubmodule.lieSpan ℂ L {v} = ⊤ ∧
        IsContravariantHermitian θ B := Iff.rfl

namespace IsUnitaryHighestWeight

variable {b : (LieAlgebra.IsKilling.rootSystem H).Base}
  {θ : LieAlgebra.ConjLieInvolution L} {lam : Module.Dual ℂ H} {v : V}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

/-- Extract the underlying highest-weight vector witness. -/
theorem isHighestWeightVector (h : IsUnitaryHighestWeight b θ lam v B) :
    TauCeti.IsHighestWeightVector b lam v := h.1

/-- Extract cyclicity `LieSubmodule.lieSpan ℂ L {v} = ⊤`. -/
theorem lieSpan_eq_top (h : IsUnitaryHighestWeight b θ lam v B) :
    LieSubmodule.lieSpan ℂ L {v} = ⊤ := h.2.1

/-- Extract the contravariant Hermitian form witness. -/
theorem isContravariantHermitian (h : IsUnitaryHighestWeight b θ lam v B) :
    IsContravariantHermitian θ B := h.2.2

/-- In any unitary highest-weight module, the highest weight takes real nonnegative values on
positive coroots `α^∨` whose root vectors satisfy `θ e = -f` and `⁅e, f⁆ = α^∨`. -/
theorem apply_coroot_nonneg (h : IsUnitaryHighestWeight b θ lam v B)
    {α : H.root} (hα : α ∈ TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b)
    {e f : L} (he : e ∈ LieAlgebra.rootSpace H (α : H → ℂ))
    (hθe : θ e = -f) (hef : ⁅e, f⁆ = (LieAlgebra.IsKilling.coroot (α : Weight ℂ H L) : L)) :
    0 ≤ lam (LieAlgebra.IsKilling.coroot (α : Weight ℂ H L)) := by
  have hev : ⁅e, v⁆ = 0 := h.isHighestWeightVector.lie_eq_zero_of_mem_rootSpace hα he
  have hcor : ⁅e, ⁅f, v⁆⁆ = lam (LieAlgebra.IsKilling.coroot (α : Weight ℂ H L)) • v := by
    rw [leibniz_lie, hev, lie_zero, add_zero, hef, h.isHighestWeightVector.lie_eq_smul]
  have hid : lam (LieAlgebra.IsKilling.coroot (α : Weight ℂ H L)) * B v v = B ⁅f, v⁆ ⁅f, v⁆ := by
    calc lam (LieAlgebra.IsKilling.coroot (α : Weight ℂ H L)) * B v v
        = B v (lam (LieAlgebra.IsKilling.coroot (α : Weight ℂ H L)) • v) := by simp
      _ = B v ⁅e, ⁅f, v⁆⁆ := by rw [hcor]
      _ = -B ⁅θ e, v⁆ ⁅f, v⁆ := h.isContravariantHermitian.apply_lie_right e v _
      _ = B ⁅f, v⁆ ⁅f, v⁆ := by simp [hθe]
  have hvpos : 0 < (B v v).re :=
    h.isContravariantHermitian.isPosDef.re_apply_self_pos h.isHighestWeightVector.ne_zero
  have hvim : (B v v).im = 0 :=
    h.isContravariantHermitian.isPosDef.isPosSemidef.im_apply_self_eq_zero v
  have hfnonneg : 0 ≤ (B ⁅f, v⁆ ⁅f, v⁆).re :=
    h.isContravariantHermitian.isPosDef.isPosSemidef.re_apply_self_nonneg ⁅f, v⁆
  have hfim : (B ⁅f, v⁆ ⁅f, v⁆).im = 0 :=
    h.isContravariantHermitian.isPosDef.isPosSemidef.im_apply_self_eq_zero ⁅f, v⁆
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · have hid_re := congrArg Complex.re hid
    simp only [Complex.mul_re, hvim, mul_zero, sub_zero] at hid_re
    exact nonneg_of_mul_nonneg_left (hid_re ▸ hfnonneg) hvpos
  · have hid_im := congrArg Complex.im hid
    simp only [Complex.mul_im, hvim, mul_zero, zero_add, hfim] at hid_im
    exact (mul_eq_zero.mp hid_im).resolve_right hvpos.ne'

section Irreducibility

variable [LieModule ℂ L V]

omit [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTriangularizable ℂ H L] in
/-- Any finite sum of generalized `H`-weight vectors lying in an `H`-submodule `W` has each
component in `W`, without assuming finite dimensionality of `V`. -/
private lemma weight_components_mem_of_sum_mem (W : LieSubmodule ℂ L V)
    (s : Finset (H → ℂ)) (f : (H → ℂ) → V)
    (hf : ∀ χ ∈ s, f χ ∈ genWeightSpace V χ) (hsum : ∑ χ ∈ s, f χ ∈ W) :
    ∀ χ ∈ s, f χ ∈ W.restr H := by
  let q : V →ₗ⁅ℂ, H⁆ (V ⧸ W.restr H) := LieSubmodule.Quotient.mk' (W.restr H)
  have hind : iSupIndep fun χ : H → ℂ ↦
      ((genWeightSpace (V ⧸ W.restr H) χ : LieSubmodule ℂ H (V ⧸ W.restr H)) :
        Submodule ℂ (V ⧸ W.restr H)) :=
    (LieSubmodule.iSupIndep_toSubmodule).mpr
      (LieModule.iSupIndep_genWeightSpace ℂ H (V ⧸ W.restr H))
  have h0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind s (fun χ ↦ q (f χ))
    (fun χ hχ ↦ LieModule.map_genWeightSpace_le q ⟨f χ, hf χ hχ, rfl⟩)
    (by rw [← map_sum, LieSubmodule.Quotient.mk_eq_zero]; exact hsum)
  exact fun χ hχ ↦ (LieSubmodule.Quotient.mk_eq_zero (W.restr H)).mp (h0 χ hχ)

/-- Every element of a cyclic highest-weight module decomposes as a finite sum of generalized
`H`-weight vectors. -/
private lemma exists_finset_sum_genWeightSpace (h : IsUnitaryHighestWeight b θ lam v B) (w : V) :
    ∃ (s : Finset (H → ℂ)) (f : (H → ℂ) → V),
      (∀ χ ∈ s, f χ ∈ genWeightSpace V χ) ∧ w = ∑ χ ∈ s, f χ := by
  classical
  have htop : (⨆ χ : H → ℂ, genWeightSpace V χ : LieSubmodule ℂ H V) = ⊤ := top_unique <|
    (TauCeti.iSup_genWeightSpace_sub_posRootCone_eq_top_of_isHighestWeightVector_of_lieSpan_eq_top
      h.isHighestWeightVector h.lieSpan_eq_top).ge.trans (iSup₂_le fun _ _ ↦ le_iSup _ _)
  have hw : w ∈ ⨆ χ : H → ℂ, genWeightSpace V χ := htop ▸ trivial
  refine LieSubmodule.iSup_induction (motive := fun z ↦ ∃ (s : Finset (H → ℂ))
    (f : (H → ℂ) → V), (∀ χ ∈ s, f χ ∈ genWeightSpace V χ) ∧ z = ∑ χ ∈ s, f χ)
    _ hw (fun χ z hz ↦ ⟨{χ}, fun _ ↦ z, by simp [hz], by simp⟩)
    ⟨∅, 0, by simp, by simp⟩ ?_
  rintro z₁ z₂ ⟨s₁, f₁, hf₁, rfl⟩ ⟨s₂, f₂, hf₂, rfl⟩
  refine ⟨s₁ ∪ s₂, fun χ ↦ (if χ ∈ s₁ then f₁ χ else 0) + (if χ ∈ s₂ then f₂ χ else 0),
    fun χ _ ↦ Submodule.add_mem _ (by split_ifs with h1 <;> [exact hf₁ χ h1; exact zero_mem _])
      (by split_ifs with h2 <;> [exact hf₂ χ h2; exact zero_mem _]), ?_⟩
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr Finset.subset_union_left,
    Finset.inter_eq_right.mpr Finset.subset_union_right]

omit [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] [H.IsCartanSubalgebra]
  [IsTriangularizable ℂ H L] [LieModule ℂ L V] in
/-- If `H` is `θ`-stable and two linear functionals `χ, lam : H → ℂ` differ, there exists a
`θ`-anti-fixed Cartan element separating them. -/
private lemma exists_antiFixed_cartan_ne (hH : ∀ x : H, θ (x : L) ∈ H)
    {χ lam : Module.Dual ℂ H} (hχ : χ ≠ lam) :
    ∃ x : H, θ (x : L) = -(x : L) ∧ χ x ≠ lam x := by
  obtain ⟨y, hy⟩ : ∃ y : H, χ y ≠ lam y := by
    by_contra hall
    exact hχ (DFunLike.ext _ _ fun y ↦ not_ne_iff.mp (not_exists.mp hall y))
  let a : H := ⟨(y : L) - θ (y : L), H.sub_mem y.2 (hH y)⟩
  let b' : H := ⟨Complex.I • ((y : L) + θ (y : L)), H.smul_mem Complex.I (H.add_mem y.2 (hH y))⟩
  have ha_θ : θ (a : L) = -(a : L) := by
    dsimp only [a]
    rw [sub_eq_add_neg, LieAlgebra.ConjLieInvolution.map_add,
      LieAlgebra.ConjLieInvolution.map_neg, LieAlgebra.ConjLieInvolution.apply_apply]
    abel
  have hb_θ : θ (b' : L) = -(b' : L) := by
    simp only [b', LieAlgebra.ConjLieInvolution.map_smul, LieAlgebra.ConjLieInvolution.map_add,
      LieAlgebra.ConjLieInvolution.apply_apply, Complex.star_def, Complex.conj_I, neg_smul,
      add_comm]
  have h2y : y + y = a - Complex.I • b' := Subtype.ext (by
    change (y : L) + (y : L) = (a : L) - Complex.I • (b' : L)
    dsimp only [a, b']
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    abel)
  by_cases ha : χ a ≠ lam a
  · exact ⟨a, ha_θ, ha⟩
  · refine ⟨b', hb_θ, fun hb ↦ hy ?_⟩
    have hchi2 := congrArg χ h2y
    have hlam2 := congrArg lam h2y
    simp only [map_add, map_sub, map_smul, smul_eq_mul, not_ne_iff.mp ha, hb] at hchi2
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at hlam2
    exact mul_left_cancel₀ two_ne_zero (by linear_combination hchi2 - hlam2)

/-- A highest-weight vector is `B`-orthogonal to every generalized eigenvector of a `θ`-anti-fixed
Cartan element whose eigenvalue differs from `lam x`. -/
private lemma apply_highestWeight_eq_zero_of_antiFixed_of_pow_eq_zero
    (hB : IsContravariantHermitian θ B) (hv : TauCeti.IsHighestWeightVector b lam v)
    {x : H} (hxθ : θ (x : L) = -(x : L)) {c : ℂ} (hc : c ≠ lam x) :
    ∀ (m : ℕ) (u : V), ((toEnd ℂ H V x - c • 1) ^ m) u = 0 → B v u = 0 := by
  have hsymm_x : ∀ u w : V, B u ⁅(x : L), w⁆ = B ⁅(x : L), u⁆ w := fun u w ↦ by
    have hc0 := hB.apply_lie_right (x : L) u w
    rwa [hxθ, neg_lie, map_neg, LinearMap.neg_apply, neg_neg] at hc0
  have hlam_real : star (lam x) = lam x := by
    have hvv : lam x * B v v = star (lam x) * B v v := by
      calc lam x * B v v = B v (lam x • v) := by simp
        _ = B v ⁅(x : L), v⁆ := by rw [hv.lie_eq_smul]
        _ = B ⁅(x : L), v⁆ v := hsymm_x v v
        _ = star (lam x) * B v v := by rw [hv.lie_eq_smul]; simp
    exact (mul_right_cancel₀ (hB.isPosDef.apply_self_ne_zero hv.ne_zero) hvv).symm
  intro m
  induction m with
  | zero => intro u hu0; rw [pow_zero, one_apply_eq_self] at hu0; rw [hu0, map_zero]
  | succ m ihm =>
      intro u hu0
      rw [pow_succ, mul_apply_eq_comp] at hu0
      have ihu := ihm _ hu0
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        toEnd_apply_apply, LieSubalgebra.coe_bracket_of_module] at ihu
      have hl : (lam x - c) * B v u = 0 := calc
        (lam x - c) * B v u = star (lam x) * B v u - c * B v u := by rw [hlam_real]; ring
        _ = B ⁅(x : L), v⁆ u - c * B v u := by rw [hv.lie_eq_smul]; simp
        _ = B v (⁅(x : L), u⁆ - c • u) := by rw [map_sub, map_smul, hsymm_x]; simp
        _ = 0 := ihu
      exact (mul_eq_zero.mp hl).resolve_left (sub_ne_zero.mpr hc.symm)

/-- Any unitary highest-weight module whose Cartan subalgebra is `θ`-stable is irreducible
(no finite-dimensionality assumption on `V` is required). -/
theorem isIrreducible (h : IsUnitaryHighestWeight b θ lam v B)
    (hH : ∀ x : H, θ (x : L) ∈ H) : IsIrreducible ℂ L V := by
  classical
  have : Nontrivial V := ⟨⟨v, 0, h.isHighestWeightVector.ne_zero⟩⟩
  refine IsIrreducible.mk fun W hW ↦ ?_
  by_cases hvW : v ∈ W
  · exact eq_top_iff.mpr (h.lieSpan_eq_top ▸ LieSubmodule.lieSpan_le.mpr (by simpa))
  · exfalso
    have hB : IsContravariantHermitian θ B := h.isContravariantHermitian
    -- Step 1: Every generalized `H`-weight component inside `W` is `B`-orthogonal to `v`.
    have hcomp_ortho : ∀ (χ : H → ℂ) {z : V}, z ∈ W.restr H → z ∈ genWeightSpace V χ →
        B v z = 0 := fun χ z hzW hzχ ↦ by
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hne_bot : genWeightSpace V χ ≠ ⊥ := fun hb ↦
          hz0 ((LieSubmodule.mem_bot _).mp (hb ▸ hzχ))
        obtain ⟨ν, _, rfl⟩ :=
          TauCeti.exists_sub_eq_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
            h.isHighestWeightVector h.lieSpan_eq_top hne_bot
        by_cases hχ : lam - ν = lam
        · have hspan :=
            TauCeti.genWeightSpace_eq_span_singleton_of_isHighestWeightVector_of_lieSpan_eq_top
              h.isHighestWeightVector h.lieSpan_eq_top
          have hz_span : z ∈ Submodule.span ℂ {v} := by rw [← hspan, ← hχ]; exact hzχ
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz_span
          have hc0 : c = 0 := by by_contra hc; exact hvW (by simpa [hc] using W.smul_mem c⁻¹ hzW)
          simp [hc0]
        · obtain ⟨x, hxθ, hxne⟩ := exists_antiFixed_cartan_ne hH hχ
          obtain ⟨n, hn⟩ := (mem_genWeightSpace V (lam - ν : Module.Dual ℂ H) z).mp hzχ x
          exact apply_highestWeight_eq_zero_of_antiFixed_of_pow_eq_zero
            hB h.isHighestWeightVector hxθ hxne n z hn
    -- Step 2: Decompose any `w ∈ W` into generalized weight vectors to place `v ∈ hB.orthogonal W`.
    have hv_ortho : v ∈ hB.orthogonal W := fun w hw ↦ by
      obtain ⟨s, f, hf, rfl⟩ := exists_finset_sum_genWeightSpace h w
      have hmem := weight_components_mem_of_sum_mem W s f hf hw
      rw [← hB.isSymm.eq, map_sum]
      simp [Finset.sum_eq_zero fun χ hχ ↦ hcomp_ortho χ (hmem χ hχ) (hf χ hχ)]
    -- Step 3: Cyclicity of `v` forces `hB.orthogonal W = ⊤`, contradicting `W ≠ ⊥`.
    have horth_top : hB.orthogonal W = ⊤ :=
      eq_top_iff.mpr (h.lieSpan_eq_top ▸ LieSubmodule.lieSpan_le.mpr (by simpa))
    exact hW (eq_bot_iff.mpr fun w hw ↦ (LieSubmodule.mem_bot _).mpr
      (hB.isPosDef.apply_self_eq_zero_iff.mp ((horth_top ▸ trivial : w ∈ hB.orthogonal W) w hw)))

end Irreducibility

end IsUnitaryHighestWeight

end UnitaryHighestWeight

/-! ### 3. Spin-1/2 unitary highest-weight representation -/

section SpinHalfRepresentation

/-- Standard positive-definite Hermitian form on the spin-`1/2` `sl(2, ℂ)`-module. -/
noncomputable def spinHalfForm : TauCeti.Sl2Std ℂ 1 →ₗ⋆[ℂ] TauCeti.Sl2Std ℂ 1 →ₗ[ℂ] ℂ :=
  (LinearMap.stdHermitianFinTwo.comp (TauCeti.Sl2Std.basis ℂ 1).equivFun.toLinearMap).compl₂
    (TauCeti.Sl2Std.basis ℂ 1).equivFun.toLinearMap

/-- Evaluation formula for `PaperLib.LieModule.spinHalfForm`. -/
@[simp, grind =]
theorem spinHalfForm_apply (u v : TauCeti.Sl2Std ℂ 1) :
    spinHalfForm u v = star (u 0) * v 0 + star (u 1) * v 1 := by
  simp [spinHalfForm, TauCeti.Sl2Std.basis_repr_apply, LinearMap.stdHermitianFinTwo_apply]

/-- `spinHalfForm` is positive definite on `TauCeti.Sl2Std ℂ 1`. -/
theorem isPosDef_spinHalfForm : spinHalfForm.IsPosDef :=
  LinearMap.isPosDef_stdHermitianFinTwo.congr (TauCeti.Sl2Std.basis ℂ 1).equivFun

/-- `spinHalfForm` is `slConjInvolution (Fin 2)`-contravariant on `TauCeti.Sl2Std ℂ 1`. -/
theorem spinHalf_isContravariantHermitian :
    IsContravariantHermitian (LieAlgebra.slConjInvolution (Fin 2)) spinHalfForm := by
  refine ⟨isPosDef_spinHalfForm, fun A u v ↦ ?_⟩
  let b := TauCeti.slFinTwoBasis ℂ
  let Φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ spinHalfForm ⁅LieAlgebra.slConjInvolution (Fin 2) x, u⁆ v +
        spinHalfForm u ⁅x, v⁆
      map_add' := fun x y ↦ by
        simp only [LieAlgebra.ConjLieInvolution.map_add, add_lie, map_add, LinearMap.add_apply]
        abel
      map_smul' := fun c x ↦ by
        simp only [LieAlgebra.ConjLieInvolution.map_smul, smul_lie, LinearMap.map_smulₛₗ,
          RingHomCompTriple.comp_apply, RingHom.id_apply, LinearMap.smul_apply, RCLike.star_def,
          map_smul, smul_eq_mul]
        ring }
  refine LinearMap.congr_fun (b.ext (f₁ := Φ) (f₂ := 0) fun i ↦ ?_) A
  change spinHalfForm ⁅LieAlgebra.slConjInvolution (Fin 2) (b i), u⁆ v +
    spinHalfForm u ⁅b i, v⁆ = 0
  have hθ0 : LieAlgebra.slConjInvolution (Fin 2) (b 0) = -b 1 := Subtype.ext (by
    ext r s; fin_cases r <;> fin_cases s <;> simp [b])
  have hθ1 : LieAlgebra.slConjInvolution (Fin 2) (b 1) = -b 0 := Subtype.ext (by
    ext r s; fin_cases r <;> fin_cases s <;> simp [b])
  have hθ2 : LieAlgebra.slConjInvolution (Fin 2) (b 2) = -b 2 := Subtype.ext (by
    ext r s; fin_cases r <;> fin_cases s <;> simp [b])
  fin_cases i
  · change spinHalfForm ⁅LieAlgebra.slConjInvolution (Fin 2) (b 0), u⁆ v +
      spinHalfForm u ⁅b 0, v⁆ = 0
    rw [hθ0, neg_lie, map_neg, LinearMap.neg_apply]
    simp only [b, TauCeti.Sl2Std.lie_slFinTwoBasis_one, TauCeti.Sl2Std.lie_slFinTwoBasis_zero,
      spinHalfForm_apply, TauCeti.Sl2Std.lower_apply, TauCeti.Sl2Std.raise_apply]
    simp
  · change spinHalfForm ⁅LieAlgebra.slConjInvolution (Fin 2) (b 1), u⁆ v +
      spinHalfForm u ⁅b 1, v⁆ = 0
    rw [hθ1, neg_lie, map_neg, LinearMap.neg_apply]
    simp only [b, TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.lie_slFinTwoBasis_one,
      spinHalfForm_apply, TauCeti.Sl2Std.raise_apply, TauCeti.Sl2Std.lower_apply]
    simp
  · change spinHalfForm ⁅LieAlgebra.slConjInvolution (Fin 2) (b 2), u⁆ v +
      spinHalfForm u ⁅b 2, v⁆ = 0
    rw [hθ2, neg_lie, map_neg, LinearMap.neg_apply]
    simp only [b, TauCeti.Sl2Std.lie_slFinTwoBasis_two,
      spinHalfForm_apply, TauCeti.Sl2Std.diag_apply]
    simp only [Nat.cast_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
      mul_zero, sub_zero, one_mul, Nat.mod_succ, mul_one, star_mul', star_sub, star_one,
      star_ofNat]
    ring

/-- The spin-`1/2` representation `TauCeti.Sl2Std ℂ 1` is a unitary highest-weight module. -/
theorem spinHalf_isUnitaryHighestWeight :
    IsUnitaryHighestWeight (TauCeti.slTwoPositiveBase ℂ) (LieAlgebra.slConjInvolution (Fin 2))
      (TauCeti.slTwoWeight (1 : ℂ)) (TauCeti.Sl2Std.basis ℂ 1 0) spinHalfForm :=
  ⟨by simpa using TauCeti.Sl2Std.isHighestWeightVector_basis_zero (K := ℂ) (n := 1),
    TauCeti.lieSpan_singleton_eq_top_of_ne_zero ((TauCeti.Sl2Std.basis ℂ 1).ne_zero 0),
    spinHalf_isContravariantHermitian⟩

end SpinHalfRepresentation

end PaperLib.LieModule
