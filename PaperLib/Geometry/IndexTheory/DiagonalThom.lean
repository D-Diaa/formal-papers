/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.BoxKunneth
public import PaperLib.Geometry.IndexTheory.BoxPoincare
public import PaperLib.Geometry.IndexTheory.LocalDegree
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PaperLib.Geometry.Manifold.TopFormFubini

/-!
# Diagonal Thom Class and Pairing Identities on Open Subsets of `ℝ^N`

Given open subsets `V ≤ U` of `ℝ^N` with `closure V` compact and an `ε₀`-collar around `closure V`
inside `U`, any compactly supported closed `N`-form `η` on `ℝ^N` supported in `ball 0 ε`
(`0 < ε < ε₀`) pulls back along `(u, v) ↦ u - v` to a compact-in-the-first-factor closed `N`-form
on `U × V` representing the diagonal Thom class `[τ_η] ∈ H^N_{c,1}(U × V)`.

We construct the pairing functional `diagPair` on `H^N_{c,1}(U × V)` against `(γ, δ)` with
`γ ∈ Z^q(U)` and `δ ∈ Z^{N-q}_c(V)`, evaluate it on Künneth exterior wedge products
(`diagPair_kunneth_ne`, `diagPair_kunneth_diag`), and evaluate it on `diagThomClass η` via the
orientation-preserving shear `(z, y) ↦ (z + y, y)` and straight-line homotopy
(`diagPair_diagThomClass`).

## Main declarations

* `TauCeti.diagThomClass`: the diagonal Thom class `[boxDiff^* η] ∈ H^N_{c,1}(U × V)`.
* `TauCeti.integral_pullbackGraph_diagThomClass_eq_displacement`: graph-pullback integral equals
  the displacement pullback integral.
* `TauCeti.diagPair`: cohomology pairing functional `H^N_{c,1}(U × V) →ₗ ℝ`.
* `TauCeti.diagPair_kunneth_ne`, `TauCeti.diagPair_kunneth_diag`: evaluation on Künneth terms.
* `TauCeti.diagPair_diagThomClass`: evaluation on `diagThomClass η`.
-/

public section

noncomputable section

open Set Filter TopologicalSpace Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

/-! ### 0. Smooth-Form Algebraic and Orientation Reindexing Helpers -/

section FormCastHelpers

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- Degree cast linear equivalence on smooth real forms. -/
abbrev castSF {a b : ℕ} (h : a = b) :
    SmoothForm I M ℝ a ≃ₗ[ℝ] SmoothForm I M ℝ b :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h

/-- Pullback of smooth forms commutes with degree cast `castSF`. -/
theorem smoothForm_mpullback_cast {a b : ℕ} (h : a = b)
    (f : M → M') (hf : ContMDiff I I' ∞ f) (φ : SmoothForm I' M' ℝ a) :
    SmoothForm.mpullback f hf (castSF h φ) = castSF h (SmoothForm.mpullback f hf φ) := by
  subst h; rfl

/-- Wedge product commutes with degree cast `castSF` in the left factor. -/
theorem smoothForm_wedge_cast_left {a a' b : ℕ} (h : a = a')
    (φ : SmoothForm I M ℝ a) (ψ : SmoothForm I M ℝ b) :
    SmoothForm.wedge (castSF h φ) ψ =
      castSF (congrArg (· + b) h) (SmoothForm.wedge φ ψ) := by
  subst h; rfl

/-- Left additivity of the wedge product of smooth forms. -/
theorem smoothForm_wedge_add_left {k l : ℕ}
    (φ₁ φ₂ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge (φ₁ + φ₂) ψ = SmoothForm.wedge φ₁ ψ + SmoothForm.wedge φ₂ ψ := by
  apply Subtype.ext
  simpa only [SmoothForm.coe_wedge, Submodule.coe_add] using
    RoughForm.wedge_add_left φ₁.1 φ₂.1 ψ.1

/-- Right additivity of the wedge product of smooth forms. -/
theorem smoothForm_wedge_add_right {k l : ℕ}
    (φ : SmoothForm I M ℝ k) (ψ₁ ψ₂ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ (ψ₁ + ψ₂) = SmoothForm.wedge φ ψ₁ + SmoothForm.wedge φ ψ₂ := by
  apply Subtype.ext
  simpa only [SmoothForm.coe_wedge, Submodule.coe_add] using
    RoughForm.wedge_add_right φ.1 ψ₁.1 ψ₂.1

/-- Left `ℝ`-homogeneity of the wedge product of smooth forms. -/
theorem smoothForm_wedge_smul_left {k l : ℕ} (c : ℝ)
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge (c • φ) ψ = c • SmoothForm.wedge φ ψ := by
  apply Subtype.ext
  simpa only [SmoothForm.coe_wedge, Submodule.coe_smul] using
    RoughForm.wedge_smul_left c φ.1 ψ.1

/-- Right `ℝ`-homogeneity of the wedge product of smooth forms. -/
theorem smoothForm_wedge_smul_right {k l : ℕ} (c : ℝ)
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ (c • ψ) = c • SmoothForm.wedge φ ψ := by
  apply Subtype.ext
  simpa only [SmoothForm.coe_wedge, Submodule.coe_smul] using
    RoughForm.wedge_smul_right c φ.1 ψ.1

/-- The wedge product of `0` on the left with any smooth form vanishes. -/
theorem smoothForm_wedge_zero_left {k l : ℕ} (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge (0 : SmoothForm I M ℝ k) ψ = 0 := by
  rw [← zero_smul ℝ (0 : SmoothForm I M ℝ k), smoothForm_wedge_smul_left, zero_smul]

/-- The wedge product of any smooth form with `0` on the right vanishes. -/
theorem smoothForm_wedge_zero_right {k l : ℕ} (φ : SmoothForm I M ℝ k) :
    SmoothForm.wedge φ (0 : SmoothForm I M ℝ l) = 0 := by
  rw [← zero_smul ℝ (0 : SmoothForm I M ℝ l), smoothForm_wedge_smul_right, zero_smul]

/-- Graded commutativity of the wedge product of smooth forms, expressed via `castSF`. -/
theorem smoothForm_wedge_comm_cast {k l : ℕ}
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ ψ =
      (-1 : ℝ) ^ (k * l) • castSF (Nat.add_comm l k) (SmoothForm.wedge ψ φ) := by
  ext x v
  rw [SmoothForm.wedge_comm, Submodule.coe_smul, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, SmoothForm.cast_apply]

/-- Associativity of the wedge product of smooth forms, expressed via `castSF`. -/
theorem smoothForm_wedge_assoc_cast {k l m : ℕ}
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) (χ : SmoothForm I M ℝ m) :
    SmoothForm.wedge (SmoothForm.wedge φ ψ) χ =
      castSF (Nat.add_assoc k l m).symm (SmoothForm.wedge φ (SmoothForm.wedge ψ χ)) := by
  ext x v
  rw [SmoothForm.wedge_assoc_apply, SmoothForm.cast_apply]

/-- Polymorphic Leibniz rule for `(γ ∧ ψ) ∧ δ` when `γ` and `δ` are closed. -/
private theorem mextDerivₗ_wedge_wedge_of_closed_sides {q m r : ℕ}
    (γ : SmoothForm I M ℝ q) (hγ : mextDerivₗ I q γ = 0)
    (ψ : SmoothForm I M ℝ m)
    (δ : SmoothForm I M ℝ r) (hδ : mextDerivₗ I r δ = 0) :
    mextDerivₗ I (q + m + r) (SmoothForm.wedge (SmoothForm.wedge γ ψ) δ) =
      (-1 : ℝ) ^ q • castSF (by omega : q + (m + 1) + r = q + m + r + 1)
        (SmoothForm.wedge (SmoothForm.wedge γ (mextDerivₗ I m ψ)) δ) := by
  rw [SmoothForm.mextDerivₗ_wedge, hδ, smoothForm_wedge_zero_right, map_zero, smul_zero, add_zero,
    SmoothForm.mextDerivₗ_wedge, hγ, smoothForm_wedge_zero_left, map_zero, zero_add,
    smoothForm_wedge_smul_left, smoothForm_wedge_cast_left, map_smul, SmoothForm.cast_cast]

/-- Polymorphic Leibniz rule for `(θ ∧ ψ₁) ∧ ψ₂` when `ψ₁` and `ψ₂` are closed. -/
private theorem mextDerivₗ_wedge_wedge_of_closed_right {q m r : ℕ}
    (θ : SmoothForm I M ℝ q)
    (ψ₁ : SmoothForm I M ℝ m) (hψ₁ : mextDerivₗ I m ψ₁ = 0)
    (ψ₂ : SmoothForm I M ℝ r) (hψ₂ : mextDerivₗ I r ψ₂ = 0) :
    mextDerivₗ I (q + m + r) (SmoothForm.wedge (SmoothForm.wedge θ ψ₁) ψ₂) =
      castSF (by omega : q + 1 + m + r = q + m + r + 1)
        (SmoothForm.wedge (SmoothForm.wedge (mextDerivₗ I q θ) ψ₁) ψ₂) := by
  rw [SmoothForm.mextDerivₗ_wedge, hψ₂, smoothForm_wedge_zero_right, map_zero, smul_zero, add_zero,
    SmoothForm.mextDerivₗ_wedge, hψ₁, smoothForm_wedge_zero_right, map_zero, smul_zero, add_zero,
    smoothForm_wedge_cast_left, SmoothForm.cast_cast]

/-- Polymorphic pullback of a double wedge product. -/
private theorem mpullback_wedge_wedge {k₁ k₂ k₃ : ℕ}
    (f : M → M') (hf : ContMDiff I I' ∞ f)
    (α : SmoothForm I' M' ℝ k₁) (β : SmoothForm I' M' ℝ k₂) (γ : SmoothForm I' M' ℝ k₃) :
    SmoothForm.mpullback f hf (SmoothForm.wedge (SmoothForm.wedge α β) γ) =
      SmoothForm.wedge
        (SmoothForm.wedge (SmoothForm.mpullback f hf α) (SmoothForm.mpullback f hf β))
        (SmoothForm.mpullback f hf γ) := by
  rw [SmoothForm.mpullback_wedge, SmoothForm.mpullback_wedge]

/-- Polymorphic reassociation `(π₁^* γ ∧ cast (α × β)) ∧ π₂^* δ = cast ((γ ∧ α) × (β ∧ δ))`. -/
private theorem wedge_wedge_cast_extWedge_eq {q k₁ k₂ n r : ℕ} (hk : k₁ + k₂ = n)
    (γ : SmoothForm I M ℝ q) (α : SmoothForm I M ℝ k₁)
    (β : SmoothForm I' M' ℝ k₂) (δ : SmoothForm I' M' ℝ r) :
    SmoothForm.wedge
        (SmoothForm.wedge
          (SmoothForm.mpullback (I := I.prod I') (I' := I) (Prod.fst : M × M' → M)
            contMDiff_fst γ)
          (castSF hk (SmoothForm.extWedge (I₁ := I) (I₂ := I') α β)))
        (SmoothForm.mpullback (I := I.prod I') (I' := I') (Prod.snd : M × M' → M')
          contMDiff_snd δ) =
      castSF (by omega : (q + k₁) + (k₂ + r) = q + n + r)
        (SmoothForm.extWedge (I₁ := I) (I₂ := I')
          (SmoothForm.wedge γ α) (SmoothForm.wedge β δ)) := by
  subst hk
  ext x v
  rw [SmoothForm.cast_apply, SmoothForm.extWedge_def, SmoothForm.extWedge_def,
    SmoothForm.mpullback_wedge, SmoothForm.mpullback_wedge]
  let pγ := SmoothForm.mpullback (I := I.prod I') (I' := I)
    (Prod.fst : M × M' → M) contMDiff_fst γ
  let pα := SmoothForm.mpullback (I := I.prod I') (I' := I)
    (Prod.fst : M × M' → M) contMDiff_fst α
  let pβ := SmoothForm.mpullback (I := I.prod I') (I' := I')
    (Prod.snd : M × M' → M') contMDiff_snd β
  let pδ := SmoothForm.mpullback (I := I.prod I') (I' := I')
    (Prod.snd : M × M' → M') contMDiff_snd δ
  have hcast : SmoothForm.wedge pγ (SmoothForm.wedge pα pβ) =
      castSF (Nat.add_assoc q k₁ k₂) (SmoothForm.wedge (SmoothForm.wedge pγ pα) pβ) := by
    ext y w
    rw [SmoothForm.cast_apply, SmoothForm.wedge_assoc_apply]
    congr 1
  change (SmoothForm.wedge (SmoothForm.wedge pγ (SmoothForm.wedge pα pβ)) pδ).1 x v =
    (SmoothForm.wedge (SmoothForm.wedge pγ pα) (SmoothForm.wedge pβ pδ)).1 x _
  rw [hcast, smoothForm_wedge_cast_left, SmoothForm.cast_apply, SmoothForm.wedge_assoc_apply]
  congr 1

/-- Polymorphic subtraction linearity in the first slot of `SmoothForm.wedge`. -/
private theorem smoothForm_wedge_sub_left {k l : ℕ}
    (φ₁ φ₂ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge (φ₁ - φ₂) ψ = SmoothForm.wedge φ₁ ψ - SmoothForm.wedge φ₂ ψ := by
  have hneg : SmoothForm.wedge (-φ₂) ψ = -(SmoothForm.wedge φ₂ ψ) := by
    rw [← neg_one_smul ℝ φ₂, smoothForm_wedge_smul_left, neg_one_smul]
  rw [sub_eq_add_neg, smoothForm_wedge_add_left, hneg, ← sub_eq_add_neg]

/-- Polymorphic swap-and-associate
`(π₂^* γ ∧ π₁^* η) ∧ π₂^* δ = (-1)^(q*k) • cast (η × (γ ∧ δ))`. -/
private theorem wedge_snd_fst_snd_eq {q k r : ℕ}
    (γ : SmoothForm I' M' ℝ q) (η : SmoothForm I M ℝ k) (δ : SmoothForm I' M' ℝ r) :
    SmoothForm.wedge
        (SmoothForm.wedge
          (SmoothForm.mpullback (I := I.prod I') (I' := I') (Prod.snd : M × M' → M')
            contMDiff_snd γ)
          (SmoothForm.mpullback (I := I.prod I') (I' := I) (Prod.fst : M × M' → M)
            contMDiff_fst η))
        (SmoothForm.mpullback (I := I.prod I') (I' := I') (Prod.snd : M × M' → M')
          contMDiff_snd δ) =
      (-1 : ℝ) ^ (q * k) • castSF (by omega : k + (q + r) = q + k + r)
        (SmoothForm.extWedge (I₁ := I) (I₂ := I') η (SmoothForm.wedge γ δ)) := by
  let pγ := SmoothForm.mpullback (I := I.prod I') (I' := I') (Prod.snd : M × M' → M')
    contMDiff_snd γ
  let pη := SmoothForm.mpullback (I := I.prod I') (I' := I) (Prod.fst : M × M' → M)
    contMDiff_fst η
  let pδ := SmoothForm.mpullback (I := I.prod I') (I' := I') (Prod.snd : M × M' → M')
    contMDiff_snd δ
  change SmoothForm.wedge (SmoothForm.wedge pγ pη) pδ = _
  rw [smoothForm_wedge_comm_cast pγ pη, smoothForm_wedge_smul_left, smoothForm_wedge_cast_left,
    smoothForm_wedge_assoc_cast, SmoothForm.cast_cast]
  have hγδ : SmoothForm.wedge pγ pδ =
      SmoothForm.mpullback (I := I.prod I') (I' := I') (Prod.snd : M × M' → M') contMDiff_snd
        (SmoothForm.wedge γ δ) := (SmoothForm.mpullback_wedge _ _ γ δ).symm
  rw [hγδ, ← SmoothForm.extWedge_def]

/-- The topological support of `φ ∧ ψ` is contained in the topological support of `φ`. -/
theorem tsupport_smoothForm_wedge_subset_left {k l : ℕ}
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    _root_.tsupport (α := E [⋀^Fin (k + l)]→L[ℝ] ℝ) (SmoothForm.wedge φ ψ).1 ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ.1 := by
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def]
  exact RoughForm.tsupport_wedgeWith_subset_left (ContinuousLinearMap.mul ℝ ℝ) φ.1 ψ.1

/-- The topological support of `φ ∧ ψ` is contained in the topological support of `ψ`. -/
theorem tsupport_smoothForm_wedge_subset_right {k l : ℕ}
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    _root_.tsupport (α := E [⋀^Fin (k + l)]→L[ℝ] ℝ) (SmoothForm.wedge φ ψ).1 ⊆
      _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) ψ.1 := by
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def]
  exact RoughForm.tsupport_wedgeWith_subset_right (ContinuousLinearMap.mul ℝ ℝ) φ.1 ψ.1

/-- Reindexing an orientation along `finCongr h` commutes with restriction to an open subset. -/
theorem orientation_reindex_restrict [FiniteDimensional ℝ E]
    {a b : ℕ} (h : a = b) (o : Manifold.Orientation I M (Fin a)) (U : Opens M) :
    (o.reindex (finCongr h)).restrict U = (o.restrict U).reindex (finCongr h) := by
  subst h
  rw [orientation_reindex_finCongr_refl, orientation_reindex_finCongr_refl]

/-- Product of reindexed orientations equals the reindexing of the product orientation along
`finCongr`. -/
theorem orientation_prod_reindex_finCongr [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (o₁ : Manifold.Orientation I M (Fin a)) (o₂ : Manifold.Orientation I' M' (Fin b)) :
    (o₁.reindex (finCongr ha)).prod (o₂.reindex (finCongr hb)) =
      (o₁.prod o₂).reindex (finCongr (by omega : a + b = a' + b')) := by
  subst ha
  subst hb
  rw [orientation_reindex_finCongr_refl, orientation_reindex_finCongr_refl,
    orientation_reindex_finCongr_refl]

private theorem integralTopForm_mpullback_cast [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {a b : ℕ} (h : a = b)
    (o : Manifold.Orientation I M (Fin a)) (o' : Manifold.Orientation I' M' (Fin a))
    {f : M → M'} (hf : IsOpenEmbedding f) (hfs : ContMDiff I I' ∞ f)
    (ho : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o' f x)
    (φ : SmoothForm I' M' ℝ b)
    (hφ : _root_.tsupport (α := E' [⋀^Fin b]→L[ℝ] ℝ) φ.1 ⊆ range f) :
    integralTopForm (o.reindex (finCongr h)) (SmoothForm.mpullback f hfs φ).1 =
      integralTopForm (o'.reindex (finCongr h)) φ.1 := by
  subst h
  rw [orientation_reindex_finCongr_refl, orientation_reindex_finCongr_refl,
    SmoothForm.coe_mpullback]
  exact hf.integralTopForm_mpullback_of_isOrientationPreservingAt ho hφ

/-- Reindexed Fubini theorem for exterior wedge products on open subsets of normed spaces. -/
private theorem integralTopForm_reindex_extWedge_opens
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {n₁ n₂ m₁ m₂ k : ℕ} (h₁ : n₁ = m₁) (h₂ : n₂ = m₂) (hk : m₁ + m₂ = k)
    (o₁ : Manifold.Orientation 𝓘(ℝ, E₁) E₁ (Fin n₁))
    (o₂ : Manifold.Orientation 𝓘(ℝ, E₂) E₂ (Fin n₂))
    (U : Opens E₁) (V : Opens E₂)
    (α : compactlySupportedForms 𝓘(ℝ, E₁) U m₁)
    (β : compactlySupportedForms 𝓘(ℝ, E₂) V m₂) :
    integralTopForm (((o₁.restrict U).prod (o₂.restrict V)).reindex
        (finCongr (by omega : n₁ + n₂ = k)))
        (castSF hk (SmoothForm.extWedge α.1 β.1)).1 =
      integralTopForm ((o₁.reindex (finCongr h₁)).restrict U) α.1.1 *
        integralTopForm ((o₂.reindex (finCongr h₂)).restrict V) β.1.1 := by
  subst h₁
  subst h₂
  subst hk
  rw [orientation_reindex_finCongr_refl, orientation_reindex_finCongr_refl,
    orientation_reindex_finCongr_refl, SmoothForm.extWedge_def]
  exact PaperLib.Geometry.Manifold.integralTopForm_wedge_mpullback_opens o₁ o₂ U V α β

/-- Polymorphic diagonal Künneth pairing on open subsets of any finite-dimensional space `E`. -/
private theorem integralTopForm_pair_cast_extWedge_opens
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {n q k₁ k₂ : ℕ} (hk : k₁ + k₂ = n) (hq₁ : n = q + k₁) (hq₂ : n = k₂ + (n - q))
    (o : Manifold.Orientation 𝓘(ℝ, E₁) E₁ (Fin n)) (U V : Opens E₁)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (γ : closedForms 𝓘(ℝ, E₁) U q) (α : compactlySupportedClosedForms 𝓘(ℝ, E₁) U k₁)
    (β : closedForms 𝓘(ℝ, E₁) V k₂) (δ : compactlySupportedClosedForms 𝓘(ℝ, E₁) V (n - q)) :
    integralTopForm (((o.restrict U).prod (o.restrict V)).reindex
        (finCongr (by omega : n + n = q + n + (n - q))))
        (SmoothForm.wedge
          (SmoothForm.wedge
            (SmoothForm.mpullback (Prod.fst : U × V → U) contMDiff_fst γ.1)
            (castSF hk (SmoothForm.extWedge α.1 β.1)))
          (SmoothForm.mpullback (Prod.snd : U × V → V) contMDiff_snd δ.1)).1 =
      poincarePairing 𝓘(ℝ, E₁) U ((o.reindex (finCongr hq₁)).restrict U)
          (deRhamCohomology.mk 𝓘(ℝ, E₁) q γ)
          (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, E₁) k₁ α) *
        poincarePairing 𝓘(ℝ, E₁) V ((o.reindex (finCongr hq₂)).restrict V)
          (deRhamCohomology.mk 𝓘(ℝ, E₁) k₂ β)
          (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, E₁) (n - q) δ) := by
  rw [wedge_wedge_cast_extWedge_eq hk γ.1 α.1 β.1 δ.1, poincarePairing_mk, poincarePairing_mk]
  have hγα_cs : SmoothForm.wedge γ.1 α.1 ∈ compactlySupportedForms 𝓘(ℝ, E₁) U (q + k₁) := by
    rw [mem_compactlySupportedForms]
    exact ((mem_compactlySupportedForms 𝓘(ℝ, E₁)).mp
      ((mem_compactlySupportedClosedForms 𝓘(ℝ, E₁)).mp α.2).1).of_isClosed_subset
      (_root_.isClosed_tsupport _) (tsupport_smoothForm_wedge_subset_right γ.1 α.1)
  have hβδ_cs : SmoothForm.wedge β.1 δ.1 ∈ compactlySupportedForms 𝓘(ℝ, E₁) V (k₂ + (n - q)) := by
    rw [mem_compactlySupportedForms]
    exact ((mem_compactlySupportedForms 𝓘(ℝ, E₁)).mp
      ((mem_compactlySupportedClosedForms 𝓘(ℝ, E₁)).mp δ.2).1).of_isClosed_subset
      (_root_.isClosed_tsupport _) (tsupport_smoothForm_wedge_subset_right β.1 δ.1)
  rw [← SmoothForm.coe_wedge γ.1 α.1, ← SmoothForm.coe_wedge β.1 δ.1]
  exact integralTopForm_reindex_extWedge_opens hq₁ hq₂
    (by omega : (q + k₁) + (k₂ + (n - q)) = q + n + (n - q)) o o U V
    ⟨SmoothForm.wedge γ.1 α.1, hγα_cs⟩ ⟨SmoothForm.wedge β.1 δ.1, hβδ_cs⟩

/-- Polymorphic Stokes invariance: integrating `(α ∧ ψ₁) ∧ ψ₂` against closed `ψ₁, ψ₂` depends
only on the cohomology class of `α` when all `(β ∧ ψ₁) ∧ ψ₂` have compact support. -/
private theorem integralTopForm_wedge_eq_of_sub_exact_gen
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {q m r : ℕ} (o : Manifold.Orientation I M (Fin (q + m + r)))
    (α₁ α₂ : SmoothForm I M ℝ q) (hex : α₁ - α₂ ∈ exactForms I M q)
    (ψ₁ : SmoothForm I M ℝ m) (hdψ₁ : mextDerivₗ I m ψ₁ = 0)
    (ψ₂ : SmoothForm I M ℝ r) (hdψ₂ : mextDerivₗ I r ψ₂ = 0)
    (hcs : ∀ {s : ℕ} (α : SmoothForm I M ℝ s),
      IsCompact (_root_.tsupport (α := E [⋀^Fin (s + m + r)]→L[ℝ] ℝ)
        (SmoothForm.wedge (SmoothForm.wedge α ψ₁) ψ₂).1)) :
    integralTopForm o (SmoothForm.wedge (SmoothForm.wedge α₁ ψ₁) ψ₂).1 =
      integralTopForm o (SmoothForm.wedge (SmoothForm.wedge α₂ ψ₁) ψ₂).1 := by
  cases q with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot, sub_eq_zero] at hex
    rw [hex]
  | succ q' =>
    rw [exactForms_succ, LinearMap.mem_range] at hex
    obtain ⟨θ, hθ⟩ := hex
    have hdiff : SmoothForm.wedge (SmoothForm.wedge α₁ ψ₁) ψ₂ -
        SmoothForm.wedge (SmoothForm.wedge α₂ ψ₁) ψ₂ =
        SmoothForm.wedge (SmoothForm.wedge (α₁ - α₂) ψ₁) ψ₂ :=
      (smoothForm_wedge_sub_left (SmoothForm.wedge α₁ ψ₁) (SmoothForm.wedge α₂ ψ₁) ψ₂).symm.trans
        (congrArg (fun x ↦ SmoothForm.wedge x ψ₂) (smoothForm_wedge_sub_left α₁ α₂ ψ₁).symm)
    have hd_eq : mextDerivₗ I (q' + m + r) (SmoothForm.wedge (SmoothForm.wedge θ ψ₁) ψ₂) =
        castSF (by omega : q' + 1 + m + r = q' + m + r + 1)
          (SmoothForm.wedge (SmoothForm.wedge (α₁ - α₂) ψ₁) ψ₂) := by
      rw [mextDerivₗ_wedge_wedge_of_closed_right θ ψ₁ hdψ₁ ψ₂ hdψ₂, hθ]
    have hzero : integralTopForm o (SmoothForm.wedge (SmoothForm.wedge (α₁ - α₂) ψ₁) ψ₂).1 = 0 := by
      have hst := integralTopForm_mextDeriv_eq_zero
        (o.reindex (finCongr (by omega : q' + 1 + m + r = q' + m + r + 1)))
        ((SmoothForm.wedge (SmoothForm.wedge θ ψ₁) ψ₂).isSmoothForm.of_le (by simp)) (hcs θ)
      rw [← mextDerivₗ_apply, hd_eq, integralTopForm_reindex_cast] at hst
      exact hst
    have hadd := integralTopForm_add o
      ((SmoothForm.wedge (SmoothForm.wedge (α₁ - α₂) ψ₁) ψ₂).isSmoothForm.of_le (by simp))
      ((SmoothForm.wedge (SmoothForm.wedge α₂ ψ₁) ψ₂).isSmoothForm.of_le (by simp))
      (hcs (α₁ - α₂)) (hcs α₂)
    have hsum : SmoothForm.wedge (SmoothForm.wedge (α₁ - α₂) ψ₁) ψ₂ +
        SmoothForm.wedge (SmoothForm.wedge α₂ ψ₁) ψ₂ =
        SmoothForm.wedge (SmoothForm.wedge α₁ ψ₁) ψ₂ := by
      rw [← hdiff, sub_add_cancel]
    rw [← Submodule.coe_add, hsum, hzero, zero_add] at hadd
    exact hadd

/-- Polymorphic Fubini evaluation of `(π₂^* γV ∧ π₁^* ηB) ∧ π₂^* δ` on `B × V`. -/
private theorem integralTopForm_wedge_snd_fst_snd_opens
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {n q : ℕ} (hq : q ≤ n)
    (o : Manifold.Orientation 𝓘(ℝ, E₁) E₁ (Fin n)) (B V : Opens E₁)
    [SigmaCompactSpace V]
    (γV : closedForms 𝓘(ℝ, E₁) V q)
    (ηB : compactlySupportedClosedForms 𝓘(ℝ, E₁) B n)
    (δ : compactlySupportedClosedForms 𝓘(ℝ, E₁) V (n - q)) :
    integralTopForm (((o.restrict B).prod (o.restrict V)).reindex
        (finCongr (by omega : n + n = q + n + (n - q))))
        (SmoothForm.wedge
          (SmoothForm.wedge
            (SmoothForm.mpullback (Prod.snd : B × V → V) contMDiff_snd γV.1)
            (SmoothForm.mpullback (Prod.fst : B × V → B) contMDiff_fst ηB.1))
          (SmoothForm.mpullback (Prod.snd : B × V → V) contMDiff_snd δ.1)).1 =
      (-1 : ℝ) ^ (q * n) * integralTopForm (o.restrict B) ηB.1.1 *
        poincarePairing 𝓘(ℝ, E₁) V
          ((o.reindex (finCongr (by omega : n = q + (n - q)))).restrict V)
          (deRhamCohomology.mk 𝓘(ℝ, E₁) q γV)
          (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, E₁) (n - q) δ) := by
  rw [wedge_snd_fst_snd_eq γV.1 ηB.1 δ.1, Submodule.coe_smul, integralTopForm_smul]
  have hγVδ_cs : SmoothForm.wedge γV.1 δ.1 ∈ compactlySupportedForms 𝓘(ℝ, E₁) V (q + (n - q)) := by
    rw [mem_compactlySupportedForms]
    exact ((mem_compactlySupportedForms 𝓘(ℝ, E₁)).mp
      ((mem_compactlySupportedClosedForms 𝓘(ℝ, E₁)).mp δ.2).1).of_isClosed_subset
      (_root_.isClosed_tsupport _) (tsupport_smoothForm_wedge_subset_right γV.1 δ.1)
  have hfub := integralTopForm_reindex_extWedge_opens
    (rfl : n = n) (by omega : n = q + (n - q)) (by omega : n + (q + (n - q)) = q + n + (n - q))
    o o B V ⟨ηB.1, ((mem_compactlySupportedClosedForms 𝓘(ℝ, E₁)).mp ηB.2).1⟩
    ⟨SmoothForm.wedge γV.1 δ.1, hγVδ_cs⟩
  rw [orientation_reindex_finCongr_refl] at hfub
  rw [hfub, poincarePairing_mk, ← SmoothForm.coe_wedge γV.1 δ.1, mul_assoc]

end FormCastHelpers

/-! ### 1. Diagonal Thom Form and Class on `U × V` -/

section DiagThomDef

variable {N : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}

/-- The difference map `(u, v) ↦ u - v` from `U × V` into `ℝ^N`. -/
def boxDiff (U V : Opens (EuclideanSpace ℝ (Fin N))) :
    U × V → EuclideanSpace ℝ (Fin N) :=
  fun p ↦ p.1.1 - p.2.1

/-- The difference map `boxDiff U V : U × V → ℝ^N` is smooth. -/
theorem contMDiff_boxDiff (U V : Opens (EuclideanSpace ℝ (Fin N))) :
    ContMDiff ((𝓡 N).prod (𝓡 N)) (𝓡 N) ∞ (boxDiff U V) := by
  let EN := EuclideanSpace ℝ (Fin N)
  let subCLM : EN × EN →L[ℝ] EN :=
    ContinuousLinearMap.fst ℝ EN EN - ContinuousLinearMap.snd ℝ EN EN
  have hpair : ContMDiff ((𝓡 N).prod (𝓡 N)) 𝓘(ℝ, EN × EN) ∞
      (fun p : U × V ↦ (p.1.1, p.2.1)) :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
      (contMDiff_subtype_val.comp contMDiff_snd)
  exact subCLM.contMDiff.comp hpair

/-- Raw diagonal Thom form `boxDiff^* η` on `U × V` for a closed `N`-form `η` on `ℝ^N`. -/
def diagThomFormRaw (U V : Opens (EuclideanSpace ℝ (Fin N)))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N) :
    SmoothForm ((𝓡 N).prod (𝓡 N)) (U × V) ℝ N :=
  SmoothForm.mpullback (boxDiff U V) (contMDiff_boxDiff U V) η.1

/-- When `closure V` is compact with an `ε₀`-collar in `U` and `tsupport η ⊆ ball 0 ε` with
`0 < ε < ε₀`, `boxDiff^* η` has support contained in `K ×ˢ univ` for a compact `K ⊆ U`. -/
theorem diagThomFormRaw_mem_compactFirstForms
    (hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε) :
    diagThomFormRaw U V η ∈ compactFirstForms (𝓡 N) (𝓡 N) U V N := by
  let EN := EuclideanSpace ℝ (Fin N)
  let K_E : Set EN :=
    (fun p : EN × EN ↦ p.1 + p.2) '' (closure (V : Set EN) ×ˢ Metric.closedBall (0 : EN) ε)
  have hK_E_comp : IsCompact K_E :=
    (hV_comp.prod (isCompact_closedBall (0 : EN) ε)).image continuous_add
  have hK_E_sub : K_E ⊆ (U : Set EN) := by
    rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    refine hball y hy ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hz).trans hε_lt.le
  let K : Set U := (Subtype.val : U → EN) ⁻¹' K_E
  have hK_img : (Subtype.val : U → EN) '' K = K_E := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx; exact ⟨⟨x, hK_E_sub hx⟩, hx, rfl⟩
  have hK_comp : IsCompact K :=
    (IsEmbedding.subtypeVal.isCompact_iff).mpr (hK_img.symm ▸ hK_E_comp)
  rw [mem_compactFirstForms]
  refine ⟨K, hK_comp, ?_⟩
  rw [diagThomFormRaw, SmoothForm.coe_mpullback]
  refine (RoughForm.tsupport_mpullback_subset_preimage
    (contMDiff_boxDiff U V).continuous η.1.1).trans ?_
  rintro ⟨u, v⟩ huv
  refine ⟨?_, trivial⟩
  change u.1 ∈ K_E
  refine ⟨(v.1, u.1 - v.1), ⟨subset_closure v.2, Metric.ball_subset_closedBall (hη_supp huv)⟩,
    add_sub_cancel _ _⟩

/-- The diagonal Thom form as a bundled element of `compactFirstClosedForms`. -/
def diagThomForm
    (hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε) :
    compactFirstClosedForms (𝓡 N) (𝓡 N) U V N :=
  ⟨diagThomFormRaw U V η,
    (mem_compactFirstClosedForms (𝓡 N) (𝓡 N)).mpr
      ⟨diagThomFormRaw_mem_compactFirstForms hV_comp hε_lt hball η hη_supp,
        mpullback_mem_closedForms (contMDiff_boxDiff U V)
          ((mem_compactlySupportedClosedForms (𝓡 N)).mp η.2).2⟩⟩

/-- The diagonal Thom class `[boxDiff^* η] ∈ H^N_{c,1}(U × V)`. -/
def diagThomClass
    (hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε) :
    compactFirstDeRhamCohomology (𝓡 N) (𝓡 N) U V N :=
  compactFirstDeRhamCohomology.mk (𝓡 N) (𝓡 N) N
    (diagThomForm hV_comp hε_lt hball η hη_supp)

/-- Pulling `diagThomClass` back along the graph `u ↦ (u, F u)` and integrating over `U` equals
the integral of `(boxDisplacement F)^* η` over `U`. -/
theorem integral_pullbackGraph_diagThomClass_eq_displacement
    (hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε)
    (F : U → V) (hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F) :
    compactlySupportedDeRhamCohomology.integral ((euclideanOrientation N).restrict U)
        (compactFirstDeRhamCohomology.pullbackGraph hF N
          (diagThomClass hV_comp hε_lt hball η hη_supp)) =
      integralTopForm ((euclideanOrientation N).restrict U)
        (mpullback (𝓡 N) (𝓡 N) (boxDisplacement F) η.1.1) := by
  rw [diagThomClass, compactFirstDeRhamCohomology.pullbackGraph_mk,
    compactlySupportedDeRhamCohomology.integral_mk]
  change integralTopForm ((euclideanOrientation N).restrict U)
      (SmoothForm.mpullback (fun u : U ↦ (u, F u)) (contMDiff_id.prodMk hF)
        (SmoothForm.mpullback (boxDiff U V) (contMDiff_boxDiff U V) η.1)).1 = _
  rw [← LinearMap.comp_apply,
    ← SmoothForm.mpullback_comp (fun u : U ↦ (u, F u)) (boxDiff U V)
      (contMDiff_id.prodMk hF) (contMDiff_boxDiff U V),
    SmoothForm.coe_mpullback]
  have hfn : boxDiff U V ∘ (fun u : U ↦ (u, F u)) = boxDisplacement F :=
    funext fun u ↦ (boxDisplacement_apply F u).symm
  rw [hfn]

end DiagThomDef

/-! ### 2. Pairing Functional `diagPair` on `H^N_{c,1}(U × V)` -/

section DiagPairDef

variable {N : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}

/-- The raw `(q + k + (N - q))`-form `(π₁^* γ ∧ φ) ∧ π₂^* δ` on `U × V`. -/
def pairFormRaw {q k : ℕ} (γ : SmoothForm (𝓡 N) U ℝ q)
    (φ : SmoothForm ((𝓡 N).prod (𝓡 N)) (U × V) ℝ k)
    (δ : SmoothForm (𝓡 N) V ℝ (N - q)) :
    SmoothForm ((𝓡 N).prod (𝓡 N)) (U × V) ℝ (q + k + (N - q)) :=
  SmoothForm.wedge
    (SmoothForm.wedge
      (SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
        (Prod.fst : U × V → U) contMDiff_fst γ) φ)
    (SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
      (Prod.snd : U × V → V) contMDiff_snd δ)

/-- If `φ` is compactly supported in the first factor and `δ` is compactly supported on `V`, then
`pairFormRaw γ φ δ` has compact support on `U × V`. -/
theorem isCompact_tsupport_pairFormRaw {q k : ℕ} (γ : SmoothForm (𝓡 N) U ℝ q)
    {φ : SmoothForm ((𝓡 N).prod (𝓡 N)) (U × V) ℝ k}
    (hφ : φ ∈ compactFirstForms (𝓡 N) (𝓡 N) U V k)
    (δ : compactlySupportedForms (𝓡 N) V (N - q)) :
    IsCompact (_root_.tsupport
      (α := (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
        [⋀^Fin (q + k + (N - q))]→L[ℝ] ℝ)
      (pairFormRaw γ φ δ.1).1) := by
  obtain ⟨K₁, hK₁, hφ_sub⟩ := (mem_compactFirstForms (𝓡 N) (𝓡 N)).mp hφ
  have hK₂ : IsCompact (_root_.tsupport
      (α := EuclideanSpace ℝ (Fin N) [⋀^Fin (N - q)]→L[ℝ] ℝ) δ.1.1) :=
    (mem_compactlySupportedForms (𝓡 N)).mp δ.2
  refine (hK₁.prod hK₂).of_isClosed_subset
    (_root_.isClosed_tsupport
      (α := (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
        [⋀^Fin (q + k + (N - q))]→L[ℝ] ℝ) _) ?_
  intro p hp
  have h1 : p ∈ _root_.tsupport
      (α := (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) [⋀^Fin k]→L[ℝ] ℝ) φ.1 :=
    tsupport_smoothForm_wedge_subset_right _ _ (tsupport_smoothForm_wedge_subset_left _ _ hp)
  have h2 : p.2 ∈ _root_.tsupport
      (α := EuclideanSpace ℝ (Fin N) [⋀^Fin (N - q)]→L[ℝ] ℝ) δ.1.1 := by
    have hright := tsupport_smoothForm_wedge_subset_right _ _ hp
    rw [SmoothForm.coe_mpullback] at hright
    exact RoughForm.tsupport_mpullback_subset_preimage continuous_snd δ.1.1 hright
  exact ⟨(hφ_sub h1).1, h2⟩

/-- Product orientation on `U × V` reindexed to `Fin (q + N + (N - q))`. -/
def prodOrientPair {q : ℕ} (hq : q ≤ N) (U V : Opens (EuclideanSpace ℝ (Fin N))) :
    Manifold.Orientation ((𝓡 N).prod (𝓡 N)) (U × V) (Fin (q + N + (N - q))) :=
  (((euclideanOrientation N).restrict U).prod ((euclideanOrientation N).restrict V)).reindex
    (finCongr (by omega : N + N = q + N + (N - q)))

/-- Exterior derivative of `pairFormRaw γ ψ δ` when `γ` and `δ` are closed. -/
private theorem mextDerivₗ_pairFormRaw {m q : ℕ}
    {U' V' : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (γ : closedForms (𝓡 (m + 1)) U' q)
    (ψ : SmoothForm ((𝓡 (m + 1)).prod (𝓡 (m + 1))) (U' × V') ℝ m)
    (δ : closedForms (𝓡 (m + 1)) V' (m + 1 - q)) :
    mextDerivₗ ((𝓡 (m + 1)).prod (𝓡 (m + 1))) (q + m + (m + 1 - q)) (pairFormRaw γ.1 ψ δ.1) =
      (-1 : ℝ) ^ q • castSF (by omega : q + (m + 1) + (m + 1 - q) = q + m + (m + 1 - q) + 1)
        (pairFormRaw γ.1 (mextDerivₗ ((𝓡 (m + 1)).prod (𝓡 (m + 1))) m ψ) δ.1) :=
  mextDerivₗ_wedge_wedge_of_closed_sides
    (SmoothForm.mpullback (Prod.fst : U' × V' → U') contMDiff_fst γ.1)
    (by
      rw [SmoothForm.mextDerivₗ_mpullback, (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp γ.2,
        map_zero])
    ψ
    (SmoothForm.mpullback (Prod.snd : U' × V' → V') contMDiff_snd δ.1)
    (by
      rw [SmoothForm.mextDerivₗ_mpullback, (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp δ.2,
        map_zero])

/-- Stokes invariance: `pairFormRaw γ (dψ) δ` integrates to zero for `ψ ∈ compactFirstForms`. -/
private theorem integralTopForm_pairFormRaw_mextDeriv_eq_zero {m q : ℕ} (hq : q ≤ m + 1)
    {U' V' : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (γ : closedForms (𝓡 (m + 1)) U' q)
    (δ : compactlySupportedClosedForms (𝓡 (m + 1)) V' (m + 1 - q))
    {ψ : SmoothForm ((𝓡 (m + 1)).prod (𝓡 (m + 1))) (U' × V') ℝ m}
    (hψ : ψ ∈ compactFirstForms (𝓡 (m + 1)) (𝓡 (m + 1)) U' V' m) :
    integralTopForm (prodOrientPair hq U' V')
        (pairFormRaw γ.1 (mextDerivₗ ((𝓡 (m + 1)).prod (𝓡 (m + 1))) m ψ) δ.1).1 = 0 := by
  have heq : q + (m + 1) + (m + 1 - q) = q + m + (m + 1 - q) + 1 := by omega
  let o' := (prodOrientPair hq U' V').reindex (finCongr heq)
  have hstokes : integralTopForm o'
      (mextDerivₗ ((𝓡 (m + 1)).prod (𝓡 (m + 1))) (q + m + (m + 1 - q))
        (pairFormRaw γ.1 ψ δ.1)).1 = 0 := by
    rw [mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero o'
      ((pairFormRaw γ.1 ψ δ.1).isSmoothForm.of_le (by simp))
      (isCompact_tsupport_pairFormRaw γ.1 hψ
        ⟨δ.1, ((mem_compactlySupportedClosedForms (𝓡 (m + 1))).mp δ.2).1⟩)
  rw [mextDerivₗ_pairFormRaw γ ψ
    ⟨δ.1, ((mem_compactlySupportedClosedForms (𝓡 (m + 1))).mp δ.2).2⟩] at hstokes
  rw [Submodule.coe_smul, integralTopForm_smul, integralTopForm_reindex_cast] at hstokes
  have hsgn : (-1 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
  exact (mul_eq_zero.mp hstokes).resolve_left hsgn

/-- Closed-form pairing linear map `φ ↦ ∫_{U×V} (π₁^* γ ∧ φ) ∧ π₂^* δ`. -/
private def diagPairClosed {q : ℕ} (hq : q ≤ N)
    (γ : closedForms (𝓡 N) U q)
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - q)) :
    compactFirstClosedForms (𝓡 N) (𝓡 N) U V N →ₗ[ℝ] ℝ where
  toFun φ := integralTopForm (prodOrientPair hq U V) (pairFormRaw γ.1 φ.1 δ.1).1
  map_add' φ₁ φ₂ := by
    have hadd : pairFormRaw γ.1 (φ₁ + φ₂).1 δ.1 =
        pairFormRaw γ.1 φ₁.1 δ.1 + pairFormRaw γ.1 φ₂.1 δ.1 := by
      simp only [pairFormRaw, Submodule.coe_add, smoothForm_wedge_add_right,
        smoothForm_wedge_add_left]
    rw [hadd, Submodule.coe_add]
    exact integralTopForm_add (prodOrientPair hq U V)
      ((pairFormRaw γ.1 φ₁.1 δ.1).isSmoothForm.of_le (by simp))
      ((pairFormRaw γ.1 φ₂.1 δ.1).isSmoothForm.of_le (by simp))
      (isCompact_tsupport_pairFormRaw γ.1 ((mem_compactFirstClosedForms _ _).mp φ₁.2).1
        ⟨δ.1, ((mem_compactlySupportedClosedForms (𝓡 N)).mp δ.2).1⟩)
      (isCompact_tsupport_pairFormRaw γ.1 ((mem_compactFirstClosedForms _ _).mp φ₂.2).1
        ⟨δ.1, ((mem_compactlySupportedClosedForms (𝓡 N)).mp δ.2).1⟩)
  map_smul' c φ := by
    have hsmul : pairFormRaw γ.1 (c • φ).1 δ.1 = c • pairFormRaw γ.1 φ.1 δ.1 := by
      simp only [pairFormRaw, Submodule.coe_smul, smoothForm_wedge_smul_right,
        smoothForm_wedge_smul_left]
    rw [hsmul, Submodule.coe_smul, integralTopForm_smul, RingHom.id_apply, smul_eq_mul]

/-- The cohomology pairing functional `H^N_{c,1}(U × V) →ₗ ℝ` sending `[φ]` to
`∫_{U × V} (π₁^* γ ∧ φ) ∧ π₂^* δ`. -/
def diagPair {q : ℕ} (hq : q ≤ N)
    (γ : closedForms (𝓡 N) U q)
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - q)) :
    compactFirstDeRhamCohomology (𝓡 N) (𝓡 N) U V N →ₗ[ℝ] ℝ :=
  LinearMap.liftOfSurjective
    (f := compactFirstDeRhamCohomology.mk (𝓡 N) (𝓡 N) (M₁ := U) (M₂ := V) N)
    (compactFirstDeRhamCohomology.mk_surjective (𝓡 N) (𝓡 N) N)
    ⟨diagPairClosed hq γ δ, by
      intro φ hφ
      rw [LinearMap.mem_ker, compactFirstDeRhamCohomology.mk_eq_zero_iff] at hφ
      rw [LinearMap.mem_ker]
      cases N with
      | zero =>
        rw [exactCompactFirstForms_zero, Submodule.mem_bot] at hφ
        change integralTopForm (prodOrientPair hq U V) (pairFormRaw γ.1 φ.1 δ.1).1 = 0
        rw [hφ, pairFormRaw, smoothForm_wedge_zero_right, smoothForm_wedge_zero_left]
        exact integralTopForm_zero _
      | succ m =>
        rw [exactCompactFirstForms_succ, Submodule.mem_map] at hφ
        obtain ⟨ψ, hψ, hψφ⟩ := hφ
        change integralTopForm (prodOrientPair hq U V) (pairFormRaw γ.1 φ.1 δ.1).1 = 0
        rw [← hψφ]
        exact integralTopForm_pairFormRaw_mextDeriv_eq_zero hq γ δ hψ⟩

@[simp]
theorem diagPair_mk {q : ℕ} (hq : q ≤ N)
    (γ : closedForms (𝓡 N) U q)
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - q))
    (φ : compactFirstClosedForms (𝓡 N) (𝓡 N) U V N) :
    diagPair hq γ δ (compactFirstDeRhamCohomology.mk (𝓡 N) (𝓡 N) N φ) =
      integralTopForm (prodOrientPair hq U V) (pairFormRaw γ.1 φ.1 δ.1).1 :=
  LinearMap.equivOfSurjective_apply _ _

end DiagPairDef

/-! ### 3. Evaluation of `diagPair` on Künneth Exterior Wedge Products -/

section DiagPairKunneth

variable {N : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}

/-- Pure reassociation identity
`(π₁^* γ ∧ cast (π₁^* α ∧ π₂^* β)) ∧ π₂^* δ = cast ((γ ∧ α) × (β ∧ δ))`. -/
private theorem pairFormRaw_cast_extWedge_eq {q k₁ k₂ : ℕ} (hk : k₁ + k₂ = N)
    (γ : SmoothForm (𝓡 N) U ℝ q)
    (α : SmoothForm (𝓡 N) U ℝ k₁) (β : SmoothForm (𝓡 N) V ℝ k₂)
    (δ : SmoothForm (𝓡 N) V ℝ (N - q)) :
    pairFormRaw γ (castSF hk (SmoothForm.extWedge α β)) δ =
      castSF (by omega : (q + k₁) + (k₂ + (N - q)) = q + N + (N - q))
        (SmoothForm.extWedge (SmoothForm.wedge γ α) (SmoothForm.wedge β δ)) :=
  wedge_wedge_cast_extWedge_eq hk γ α β δ

/-- Off-diagonal Künneth terms (`p.1 ≠ N - q`) are annihilated by `diagPair hq γ δ`. -/
theorem diagPair_kunneth_ne {q : ℕ} (hq : q ≤ N)
    (γ : closedForms (𝓡 N) U q)
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - q))
    (p : Fin (N + 1)) (hp : p.1 ≠ N - q)
    (a : compactlySupportedDeRhamCohomology (𝓡 N) U p.1)
    (b : deRhamCohomology (𝓡 N) V (N - p.1)) :
    diagPair hq γ δ
        (compactFirstDeRhamCohomology.castDegree (𝓡 N) (𝓡 N) (by omega : p.1 + (N - p.1) = N)
          (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓡 N) (I₂ := 𝓡 N) p.1 (N - p.1) a b)) =
      0 := by
  obtain ⟨α, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective (𝓡 N) p.1 a
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective (𝓡 N) (N - p.1) b
  rw [compactFirstDeRhamCohomology.extWedge_mk, compactFirstDeRhamCohomology.castDegree_mk,
    diagPair_mk]
  change integralTopForm (prodOrientPair hq U V)
      (pairFormRaw γ.1 (castSF (by omega : p.1 + (N - p.1) = N)
        (SmoothForm.extWedge α.1 β.1)) δ.1).1 = 0
  rw [pairFormRaw_cast_extWedge_eq (by omega : p.1 + (N - p.1) = N)]
  have hzero : SmoothForm.extWedge (SmoothForm.wedge γ.1 α.1) (SmoothForm.wedge β.1 δ.1) = 0 := by
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hβδ : SmoothForm.wedge β.1 δ.1 = 0 :=
        SmoothForm.eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; omega) _
      rw [hβδ, SmoothForm.extWedge_def, map_zero, smoothForm_wedge_zero_right]
    · have hγα : SmoothForm.wedge γ.1 α.1 = 0 :=
        SmoothForm.eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; omega) _
      rw [hγα, SmoothForm.extWedge_def, map_zero, smoothForm_wedge_zero_left]
  rw [hzero, map_zero]
  exact integralTopForm_zero _

/-- Unfolding `diagPair` on `castDegree (extWedge [α] [β])` into `pairFormRaw`. -/
private theorem diagPair_mk_cast_extWedge (p : Fin (N + 1))
    (γ : closedForms (𝓡 N) U (N - p.1))
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - (N - p.1)))
    (α : compactlySupportedClosedForms (𝓡 N) U p.1)
    (β : closedForms (𝓡 N) V (N - p.1)) :
    diagPair (Nat.sub_le N p.1) γ δ
        (compactFirstDeRhamCohomology.castDegree (𝓡 N) (𝓡 N) (by omega : p.1 + (N - p.1) = N)
          (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓡 N) (I₂ := 𝓡 N) p.1 (N - p.1)
            (compactlySupportedDeRhamCohomology.mk (𝓡 N) p.1 α)
            (deRhamCohomology.mk (𝓡 N) (N - p.1) β))) =
      integralTopForm (prodOrientPair (Nat.sub_le N p.1) U V)
        (pairFormRaw γ.1 (castSF (by omega : p.1 + (N - p.1) = N)
          (SmoothForm.extWedge α.1 β.1)) δ.1).1 := by
  have h1 := congrArg (diagPair (Nat.sub_le N p.1) γ δ)
    ((congrArg (compactFirstDeRhamCohomology.castDegree (𝓡 N) (𝓡 N)
        (by omega : p.1 + (N - p.1) = N))
      (compactFirstDeRhamCohomology.extWedge_mk (I₁ := 𝓡 N) (I₂ := 𝓡 N) α β)).trans
      (compactFirstDeRhamCohomology.castDegree_mk (𝓡 N) (𝓡 N)
        (by omega : p.1 + (N - p.1) = N) _))
  exact h1.trans (diagPair_mk (Nat.sub_le N p.1) γ δ _)

/-- Diagonal Künneth evaluation: for `p : Fin (N + 1)` with `q := N - p.1`,
`diagPair` evaluates on `castDegree (extWedge a b)` to the product of the Poincaré pairings
on `U` and `V`. -/
theorem diagPair_kunneth_diag (p : Fin (N + 1))
    (γ : closedForms (𝓡 N) U (N - p.1))
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - (N - p.1)))
    (a : compactlySupportedDeRhamCohomology (𝓡 N) U p.1)
    (b : deRhamCohomology (𝓡 N) V (N - p.1)) :
    diagPair (Nat.sub_le N p.1) γ δ
        (compactFirstDeRhamCohomology.castDegree (𝓡 N) (𝓡 N) (by omega : p.1 + (N - p.1) = N)
          (compactFirstDeRhamCohomology.extWedge (I₁ := 𝓡 N) (I₂ := 𝓡 N) p.1 (N - p.1) a b)) =
      poincarePairing (𝓡 N) U
          (((euclideanOrientation N).reindex
            (finCongr (by omega : N = (N - p.1) + p.1))).restrict U)
          (deRhamCohomology.mk (𝓡 N) (N - p.1) γ) a *
        poincarePairing (𝓡 N) V
          (((euclideanOrientation N).reindex
            (finCongr (by omega : N = (N - p.1) + (N - (N - p.1))))).restrict V)
          b (compactlySupportedDeRhamCohomology.mk (𝓡 N) (N - (N - p.1)) δ) := by
  obtain ⟨α, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective (𝓡 N) p.1 a
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective (𝓡 N) (N - p.1) b
  exact (diagPair_mk_cast_extWedge p γ δ α β).trans
    (integralTopForm_pair_cast_extWedge_opens (by omega : p.1 + (N - p.1) = N)
      (by omega : N = (N - p.1) + p.1) (by omega : N = (N - p.1) + (N - (N - p.1)))
      (euclideanOrientation N) U V γ α β δ)

end DiagPairKunneth

/-! ### 4. Evaluation of `diagPair` on `diagThomClass` via Shear and Homotopy -/

section DiagPairThom

variable {N : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}

/-- The ambient linear shear `(z, y) ↦ (z + y, y)` on `ℝ^N × ℝ^N`. -/
private def shearCLE (N : ℕ) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  { toFun := fun p ↦ (p.1 + p.2, p.2)
    invFun := fun p ↦ (p.1 - p.2, p.2)
    left_inv := fun ⟨z, y⟩ ↦ Prod.ext (add_sub_cancel_right z y) rfl
    right_inv := fun ⟨u, v⟩ ↦ Prod.ext (sub_add_cancel u v) rfl
    map_add' := fun ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ ↦ Prod.ext (by simp [add_add_add_comm]) rfl
    map_smul' := fun c ⟨z, y⟩ ↦ Prod.ext (by simp [smul_add]) rfl
    continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
    continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd }

/-- The ambient shear `(z, y) ↦ (z + y, y)` has determinant `+1`. -/
private theorem det_shearCLE (N : ℕ) :
    LinearMap.det (shearCLE N).toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let bb := b.prod b
  rw [← LinearMap.det_toMatrix bb]
  have hM : LinearMap.toMatrix bb bb (shearCLE N).toLinearMap =
      Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) 1 0 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    cases j with
    | inl j =>
      have hv : (shearCLE N) (bb (Sum.inl j)) = bb (Sum.inl j) := by
        simp [bb, shearCLE]
      change bb.repr ((shearCLE N) (bb (Sum.inl j))) i = _
      rw [hv, bb.repr_self]
      cases i with
      | inl i => simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
      | inr i => simp
    | inr j =>
      have hv : (shearCLE N) (bb (Sum.inr j)) = bb (Sum.inl j) + bb (Sum.inr j) := by
        simp [bb, shearCLE]
      change bb.repr ((shearCLE N) (bb (Sum.inr j))) i = _
      rw [hv, map_add, bb.repr_self, bb.repr_self, Finsupp.add_apply]
      cases i with
      | inl i => simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
      | inr i => simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- The open ball `ball 0 ε` in `ℝ^N` as an element of `Opens`. -/
private def openBallOpens (N : ℕ) (ε : ℝ) : Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε, Metric.isOpen_ball⟩

/-- The shear open embedding `B_ε × V → U × V`, `(z, y) ↦ (z + y, y)`. -/
private def boxShear {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N)))) :
    openBallOpens N ε × V → U × V :=
  fun p ↦ (⟨p.1.1 + p.2.1, hball p.2.1 (subset_closure p.2.2) (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact (mem_ball_zero_iff.mp p.1.2).le.trans hε_lt.le)⟩, p.2)

private theorem contMDiff_boxShear {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N)))) :
    ContMDiff ((𝓡 N).prod (𝓡 N)) ((𝓡 N).prod (𝓡 N)) ∞
      (boxShear (U := U) (V := V) hε_lt hball) := by
  have h1 : ContMDiff ((𝓡 N).prod (𝓡 N)) (𝓡 N) ∞
      (fun p : openBallOpens N ε × V ↦ (boxShear hε_lt hball p).1) :=
    (ContMDiff.subtypeVal_comp_iff U _).mp
      ((contMDiff_subtype_val.comp contMDiff_fst).add (contMDiff_subtype_val.comp contMDiff_snd))
  exact h1.prodMk contMDiff_snd

private theorem isOpenEmbedding_boxShear {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N)))) :
    IsOpenEmbedding (boxShear (U := U) (V := V) hε_lt hball) := by
  let g : U × V → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) :=
    Prod.map Subtype.val Subtype.val
  let j : openBallOpens N ε × V → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) :=
    Prod.map Subtype.val Subtype.val
  have hg : IsOpenEmbedding g :=
    U.isOpen.isOpenEmbedding_subtypeVal.prodMap V.isOpen.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding j :=
    (openBallOpens N ε).isOpen.isOpenEmbedding_subtypeVal.prodMap
      V.isOpen.isOpenEmbedding_subtypeVal
  have hcomp : g ∘ boxShear hε_lt hball = (shearCLE N) ∘ j := by
    funext ⟨z, y⟩; rfl
  have hgf : IsOpenEmbedding (g ∘ boxShear hε_lt hball) := by
    rw [hcomp]
    exact (shearCLE N).toHomeomorph.isOpenEmbedding.comp hj
  refine ⟨hgf.isEmbedding.of_comp (contMDiff_boxShear hε_lt hball).continuous hg.continuous, ?_⟩
  have hr : range (boxShear hε_lt hball) = g ⁻¹' range (g ∘ boxShear hε_lt hball) := by
    ext p
    simp only [mem_preimage, mem_range, Function.comp_apply]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, congrArg g hq⟩, fun ⟨q, hq⟩ ↦ ⟨q, hg.injective hq⟩⟩
  rw [hr]
  exact hgf.isOpen_range.preimage hg.continuous

/-- The tangent orientation of `oN.restrict W` at `w : W` equals `oN.orientationAt 0`. -/
private theorem orientationAt_restrict_eq_zero (W : Opens (EuclideanSpace ℝ (Fin N))) (w : W) :
    (((euclideanOrientation N).restrict W).orientationAt w :
        _root_.Orientation ℝ (EuclideanSpace ℝ (Fin N)) (Fin N)) =
      (euclideanOrientation N).orientationAt 0 := by
  let EN := EuclideanSpace ℝ (Fin N)
  let oN := euclideanOrientation N
  let oW := oN.restrict W
  have hpres : Manifold.Orientation.IsOrientationPreservingAt oW oN Subtype.val w :=
    oN.isOrientationPreservingAt_restrict W w
  have hmap := (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq oW oN
    Subtype.val w (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 N) w)
    (TauCeti.Manifold.mfderiv_subtype_val w).symm).mp hpres
  have hid : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 N) w).toLinearEquiv =
      LinearEquiv.refl ℝ EN := by
    ext v; exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply w v
  have h1 : _root_.Orientation.map (Fin N)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 N) w).toLinearEquiv (oW.orientationAt w) =
      _root_.Orientation.map (Fin N) (LinearEquiv.refl ℝ EN)
        (oW.orientationAt w : _root_.Orientation ℝ EN (Fin N)) :=
    congrArg (fun f ↦ _root_.Orientation.map (Fin N) f _) hid
  rw [h1, _root_.Orientation.map_refl] at hmap
  exact hmap.trans (Manifold.Orientation.orientationAt_eq_orientationAt oN w.1 0)

/-- The manifold derivative of `boxShear` is the linear shear `shearCLE N`. -/
private theorem mfderiv_boxShear {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (p : openBallOpens N ε × V) :
    mfderiv ((𝓡 N).prod (𝓡 N)) ((𝓡 N).prod (𝓡 N)) (boxShear hε_lt hball) p =
      (shearCLE N).toContinuousLinearMap := by
  let EN := EuclideanSpace ℝ (Fin N)
  let B := openBallOpens N ε
  let addCLM : EN × EN →L[ℝ] EN :=
    ContinuousLinearMap.fst ℝ EN EN + ContinuousLinearMap.snd ℝ EN EN
  have hB_val : ContMDiff (𝓡 N) (𝓡 N) ∞ (Subtype.val : B → EN) := contMDiff_subtype_val
  have hV_val : ContMDiff (𝓡 N) (𝓡 N) ∞ (Subtype.val : V → EN) := contMDiff_subtype_val
  have hU_val : ContMDiff (𝓡 N) (𝓡 N) ∞ (Subtype.val : U → EN) := contMDiff_subtype_val
  have hproj : HasMFDerivAt ((𝓡 N).prod (𝓡 N)) ((𝓡 N).prod (𝓡 N))
      (Prod.map (Subtype.val : B → EN) (Subtype.val : V → EN)) p
      (ContinuousLinearMap.id ℝ (EN × EN)) := by
    have hmf := ((hB_val.prodMap hV_val).mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    have hEq : mfderiv ((𝓡 N).prod (𝓡 N)) ((𝓡 N).prod (𝓡 N))
        (Prod.map (Subtype.val : B → EN) (Subtype.val : V → EN)) p =
        ContinuousLinearMap.id ℝ (EN × EN) := by
      rw [mfderiv_prodMap (hB_val.mdifferentiableAt (by simp)) (hV_val.mdifferentiableAt (by simp)),
        TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.mfderiv_subtype_val]
      ext ⟨v, w⟩
      · exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply p.1 v
      · exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply p.2 w
    rwa [hEq] at hmf
  have hsum : HasMFDerivAt ((𝓡 N).prod (𝓡 N)) (𝓡 N)
      addCLM (p.1.1, p.2.1) addCLM := addCLM.hasFDerivAt.hasMFDerivAt
  have ha_mf : mfderiv ((𝓡 N).prod (𝓡 N)) (𝓡 N) (fun q : B × V ↦ q.1.1 + q.2.1) p = addCLM := by
    have hmf := (hsum.comp p hproj).mfderiv
    exact ContinuousLinearMap.ext fun v ↦ congrArg (fun L ↦ L v) hmf
  have hopen : HasMFDerivAt (𝓡 N) (𝓡 N) (Subtype.val : U → EN) (boxShear hε_lt hball p).1
      (ContinuousLinearMap.id ℝ EN) := by
    have hmf := (hU_val.mdifferentiableAt (x := (boxShear hε_lt hball p).1) (by simp)).hasMFDerivAt
    have hEq : mfderiv (𝓡 N) (𝓡 N) (Subtype.val : U → EN) (boxShear hε_lt hball p).1 =
        ContinuousLinearMap.id ℝ EN := by
      rw [TauCeti.Manifold.mfderiv_subtype_val]
      ext v; exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply _ v
    rwa [hEq] at hmf
  have hf1_md := (contMDiff_boxShear hε_lt hball).fst.mdifferentiableAt (x := p) (by simp)
  have hcomp_mf := (hopen.comp p hf1_md.hasMFDerivAt).mfderiv
  have h1_eq : mfderiv ((𝓡 N).prod (𝓡 N)) (𝓡 N)
      (fun q : B × V ↦ (boxShear hε_lt hball q).1) p = addCLM := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congrArg (fun L ↦ L v) hcomp_mf
    have hv' := congrArg (fun L ↦ L v) ha_mf
    exact hv.symm.trans hv'
  have h1 : HasMFDerivAt ((𝓡 N).prod (𝓡 N)) (𝓡 N)
      (fun q : B × V ↦ (boxShear hε_lt hball q).1) p addCLM :=
    h1_eq ▸ hf1_md.hasMFDerivAt
  have h2 : HasMFDerivAt ((𝓡 N).prod (𝓡 N)) (𝓡 N)
      (fun q : B × V ↦ (boxShear hε_lt hball q).2) p (ContinuousLinearMap.snd ℝ EN EN) :=
    hasMFDerivAt_snd p
  exact (h1.prodMk h2).mfderiv

/-- The shear `boxShear : B_ε × V → U × V` preserves product orientations at every point. -/
private theorem isOrientationPreservingAt_boxShear {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (p : openBallOpens N ε × V) :
    Manifold.Orientation.IsOrientationPreservingAt
      (((euclideanOrientation N).restrict (openBallOpens N ε)).prod
        ((euclideanOrientation N).restrict V))
      (((euclideanOrientation N).restrict U).prod ((euclideanOrientation N).restrict V))
      (boxShear hε_lt hball) p := by
  let EN := EuclideanSpace ℝ (Fin N)
  let B := openBallOpens N ε
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ _ p (shearCLE N)
    (mfderiv_boxShear hε_lt hball p).symm).mpr ?_
  have hL : ((((euclideanOrientation N).restrict B).prod
      ((euclideanOrientation N).restrict V)).orientationAt p :
      _root_.Orientation ℝ (EN × EN) (Fin (N + N))) =
      _root_.Orientation.prod ((euclideanOrientation N).orientationAt 0)
        ((euclideanOrientation N).orientationAt 0) finrank_euclideanSpace_fin
        finrank_euclideanSpace_fin := by
    rw [Manifold.Orientation.orientationAt_prod]
    congr 1
    · exact orientationAt_restrict_eq_zero B p.1
    · exact orientationAt_restrict_eq_zero V p.2
  have hR : ((((euclideanOrientation N).restrict U).prod
      ((euclideanOrientation N).restrict V)).orientationAt (boxShear hε_lt hball p) :
      _root_.Orientation ℝ (EN × EN) (Fin (N + N))) =
      _root_.Orientation.prod ((euclideanOrientation N).orientationAt 0)
        ((euclideanOrientation N).orientationAt 0) finrank_euclideanSpace_fin
        finrank_euclideanSpace_fin := by
    rw [Manifold.Orientation.orientationAt_prod]
    congr 1
    · exact orientationAt_restrict_eq_zero U (boxShear hε_lt hball p).1
    · exact orientationAt_restrict_eq_zero V (boxShear hε_lt hball p).2
  change _root_.Orientation.map (Fin (N + N)) (shearCLE N).toLinearEquiv
    ((((euclideanOrientation N).restrict B).prod
      ((euclideanOrientation N).restrict V)).orientationAt p :
      _root_.Orientation ℝ (EN × EN) (Fin (N + N))) = _
  rw [hL, hR]
  refine (_root_.Orientation.map_eq_iff_det_pos _ (shearCLE N).toLinearEquiv
    (by simp [Module.finrank_prod])).mpr ?_
  rw [det_shearCLE]
  exact zero_lt_one

/-- Straight-line homotopy `((z, y), t) ↦ y + t • z` from `ι ∘ snd` to `(boxShear ·).1`. -/
private theorem boxAdd_cohomology_eq_snd (hVU : V ≤ U) {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (q : ℕ) :
    deRhamCohomology.map (fun p : openBallOpens N ε × V ↦ (boxShear hε_lt hball p).1)
        (contMDiff_boxShear hε_lt hball).fst q =
      deRhamCohomology.map ((Opens.inclusion hVU) ∘ Prod.snd)
        ((contMDiff_inclusion hVU).comp contMDiff_snd) q := by
  let B := openBallOpens N ε
  have hmem (p : (B × V) × Set.Icc (0 : ℝ) 1) :
      p.1.2.1 + (p.2 : ℝ) • p.1.1.1 ∈ (U : Set (EuclideanSpace ℝ (Fin N))) := by
    refine hball p.1.2.1 (subset_closure p.1.2.2) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg p.2.2.1]
    have hnorm : ‖p.1.1.1‖ < ε := mem_ball_zero_iff.mp p.1.1.2
    have hle : (p.2 : ℝ) * ‖p.1.1.1‖ ≤ 1 * ‖p.1.1.1‖ :=
      mul_le_mul_of_nonneg_right p.2.2.2 (norm_nonneg _)
    linarith
  let H : (B × V) × Set.Icc (0 : ℝ) 1 → U := fun p ↦ ⟨p.1.2.1 + (p.2 : ℝ) • p.1.1.1, hmem p⟩
  have hH : ContMDiff (((𝓡 N).prod (𝓡 N)).prod (𝓡∂ 1)) (𝓡 N) ∞ H := by
    refine (ContMDiff.subtypeVal_comp_iff U H).mp ?_
    have hz : ContMDiff (((𝓡 N).prod (𝓡 N)).prod (𝓡∂ 1)) (𝓡 N) ∞
        (fun p : (B × V) × Set.Icc (0 : ℝ) 1 ↦ p.1.1.1) :=
      contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_fst)
    have hy : ContMDiff (((𝓡 N).prod (𝓡 N)).prod (𝓡∂ 1)) (𝓡 N) ∞
        (fun p : (B × V) × Set.Icc (0 : ℝ) 1 ↦ p.1.2.1) :=
      contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_fst)
    have ht : ContMDiff (((𝓡 N).prod (𝓡 N)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun p : (B × V) × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
      (contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_snd
    exact hy.add (ht.smul hz)
  refine (deRhamCohomology.map_eq_of_homotopy
    ((contMDiff_inclusion hVU).comp contMDiff_snd)
    (contMDiff_boxShear hε_lt hball).fst hH
    (fun ⟨z, y⟩ ↦ Subtype.ext (by simp [H, Opens.inclusion]))
    (fun ⟨z, y⟩ ↦ Subtype.ext (by simp [H, boxShear, add_comm])) q).symm

/-- Exact-difference invariance on `B × V`: if `α₁ - α₂` is exact on `B × V`, then
`(α₁ ∧ π₁^* ηB) ∧ π₂^* δ` and `(α₂ ∧ π₁^* ηB) ∧ π₂^* δ` have the same integral on `B × V`. -/
private theorem integral_wedge_eq_of_sub_exact {q : ℕ}
    (B : Opens (EuclideanSpace ℝ (Fin N)))
    (o : Manifold.Orientation ((𝓡 N).prod (𝓡 N)) (B × V) (Fin (q + N + (N - q))))
    (α₁ α₂ : SmoothForm ((𝓡 N).prod (𝓡 N)) (B × V) ℝ q)
    (hex : α₁ - α₂ ∈ exactForms ((𝓡 N).prod (𝓡 N)) (B × V) q)
    (ηB : compactlySupportedClosedForms (𝓡 N) B N)
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - q)) :
    integralTopForm o
        (SmoothForm.wedge
          (SmoothForm.wedge α₁
            (SmoothForm.mpullback (Prod.fst : B × V → B) contMDiff_fst ηB.1))
          (SmoothForm.mpullback (Prod.snd : B × V → V) contMDiff_snd δ.1)).1 =
      integralTopForm o
        (SmoothForm.wedge
          (SmoothForm.wedge α₂
            (SmoothForm.mpullback (Prod.fst : B × V → B) contMDiff_fst ηB.1))
          (SmoothForm.mpullback (Prod.snd : B × V → V) contMDiff_snd δ.1)).1 := by
  let ψ₁ := SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
    (Prod.fst : B × V → B) contMDiff_fst ηB.1
  let ψ₂ := SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
    (Prod.snd : B × V → V) contMDiff_snd δ.1
  have hdψ₁ : mextDerivₗ ((𝓡 N).prod (𝓡 N)) N ψ₁ = 0 := by
    rw [SmoothForm.mextDerivₗ_mpullback,
      (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp
        ((mem_compactlySupportedClosedForms (𝓡 N)).mp ηB.2).2, map_zero]
  have hdψ₂ : mextDerivₗ ((𝓡 N).prod (𝓡 N)) (N - q) ψ₂ = 0 := by
    rw [SmoothForm.mextDerivₗ_mpullback,
      (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp
        ((mem_compactlySupportedClosedForms (𝓡 N)).mp δ.2).2, map_zero]
  have hcs_gen {r : ℕ} (α : SmoothForm ((𝓡 N).prod (𝓡 N)) (B × V) ℝ r) :
      IsCompact (_root_.tsupport
        (α := (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
          [⋀^Fin (r + N + (N - q))]→L[ℝ] ℝ)
        (SmoothForm.wedge (SmoothForm.wedge α ψ₁) ψ₂).1) := by
    have hK₁ := (mem_compactlySupportedForms (𝓡 N)).mp
      ((mem_compactlySupportedClosedForms (𝓡 N)).mp ηB.2).1
    have hK₂ := (mem_compactlySupportedForms (𝓡 N)).mp
      ((mem_compactlySupportedClosedForms (𝓡 N)).mp δ.2).1
    refine (hK₁.prod hK₂).of_isClosed_subset (_root_.isClosed_tsupport _) fun p hp ↦ ?_
    have h1 := tsupport_smoothForm_wedge_subset_right _ _
      (tsupport_smoothForm_wedge_subset_left _ _ hp)
    have h2 := tsupport_smoothForm_wedge_subset_right _ _ hp
    rw [SmoothForm.coe_mpullback] at h1 h2
    exact ⟨RoughForm.tsupport_mpullback_subset_preimage continuous_fst ηB.1.1 h1,
      RoughForm.tsupport_mpullback_subset_preimage continuous_snd δ.1.1 h2⟩
  exact integralTopForm_wedge_eq_of_sub_exact_gen o α₁ α₂ hex
    ψ₁ hdψ₁ ψ₂ hdψ₂ hcs_gen

/-- Restriction of a compactly supported closed `N`-form on `ℝ^N` supported in `ball 0 ε` to the
open ball `openBallOpens N ε`, preserving its integral. -/
private theorem exists_restrict_openBall {ε : ℝ}
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε) :
    ∃ ηB : compactlySupportedClosedForms (𝓡 N) (openBallOpens N ε) N,
      ηB.1 = SmoothForm.mpullback (Subtype.val : openBallOpens N ε → EuclideanSpace ℝ (Fin N))
        contMDiff_subtype_val η.1 ∧
      integralTopForm ((euclideanOrientation N).restrict (openBallOpens N ε)) ηB.1.1 =
        integralTopForm (euclideanOrientation N) η.1.1 := by
  let B := openBallOpens N ε
  have hηB_cs : SmoothForm.mpullback (Subtype.val : B → EuclideanSpace ℝ (Fin N))
      contMDiff_subtype_val η.1 ∈ compactlySupportedForms (𝓡 N) B N := by
    rw [mem_compactlySupportedForms, SmoothForm.coe_mpullback]
    have hK_E := (mem_compactlySupportedForms (𝓡 N)).mp
      ((mem_compactlySupportedClosedForms (𝓡 N)).mp η.2).1
    have hK_B : IsCompact ((Subtype.val : B → EuclideanSpace ℝ (Fin N)) ⁻¹'
        _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1) := by
      have himg : (Subtype.val : B → EuclideanSpace ℝ (Fin N)) ''
          ((Subtype.val : B → EuclideanSpace ℝ (Fin N)) ⁻¹'
            _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1) =
          _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 :=
        image_preimage_eq_iff.mpr (by rwa [Subtype.range_coe])
      exact (IsEmbedding.subtypeVal.isCompact_iff).mpr (himg.symm ▸ hK_E)
    exact hK_B.of_isClosed_subset (_root_.isClosed_tsupport _)
      (RoughForm.tsupport_mpullback_subset_preimage continuous_subtype_val η.1.1)
  refine ⟨⟨SmoothForm.mpullback (Subtype.val : B → EuclideanSpace ℝ (Fin N))
      contMDiff_subtype_val η.1,
    (mem_compactlySupportedClosedForms (𝓡 N)).mpr
      ⟨hηB_cs, mpullback_mem_closedForms contMDiff_subtype_val
        ((mem_compactlySupportedClosedForms (𝓡 N)).mp η.2).2⟩⟩, rfl, ?_⟩
  rw [SmoothForm.coe_mpullback]
  have hoe : IsOpenEmbedding (Subtype.val : B → EuclideanSpace ℝ (Fin N)) :=
    B.isOpen.isOpenEmbedding_subtypeVal
  exact hoe.integralTopForm_mpullback_of_isOrientationPreservingAt
    (fun z ↦ (euclideanOrientation N).isOrientationPreservingAt_restrict B z)
    (by rwa [Subtype.range_coe])

/-- Pullback of `pairFormRaw γ (diagThomFormRaw η) δ` along the shear `boxShear`. -/
private theorem mpullback_boxShear_pairFormRaw {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (ηB : compactlySupportedClosedForms (𝓡 N) (openBallOpens N ε) N)
    (hηB_eq : ηB.1 = SmoothForm.mpullback
      (Subtype.val : openBallOpens N ε → EuclideanSpace ℝ (Fin N)) contMDiff_subtype_val η.1)
    {q : ℕ} (γ : closedForms (𝓡 N) U q)
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - q)) :
    SmoothForm.mpullback (boxShear hε_lt hball) (contMDiff_boxShear hε_lt hball)
        (pairFormRaw γ.1 (diagThomFormRaw U V η) δ.1) =
      SmoothForm.wedge
        (SmoothForm.wedge
          (SmoothForm.mpullback (fun p : openBallOpens N ε × V ↦ (boxShear hε_lt hball p).1)
            (contMDiff_boxShear hε_lt hball).fst γ.1)
          (SmoothForm.mpullback (Prod.fst : openBallOpens N ε × V → openBallOpens N ε)
            contMDiff_fst ηB.1))
        (SmoothForm.mpullback (Prod.snd : openBallOpens N ε × V → V) contMDiff_snd δ.1) := by
  let B := openBallOpens N ε
  have h1 : SmoothForm.mpullback (boxShear hε_lt hball) (contMDiff_boxShear hε_lt hball)
      (SmoothForm.mpullback (Prod.fst : U × V → U) contMDiff_fst γ.1) =
      SmoothForm.mpullback (fun p : B × V ↦ (boxShear hε_lt hball p).1)
        (contMDiff_boxShear hε_lt hball).fst γ.1 :=
    (LinearMap.congr_fun
      (SmoothForm.mpullback_comp (boxShear hε_lt hball) (Prod.fst : U × V → U)
        (contMDiff_boxShear hε_lt hball) contMDiff_fst) γ.1).symm
  have h2 : SmoothForm.mpullback (boxShear hε_lt hball) (contMDiff_boxShear hε_lt hball)
      (SmoothForm.mpullback (boxDiff U V) (contMDiff_boxDiff U V) η.1) =
      SmoothForm.mpullback (Prod.fst : B × V → B) contMDiff_fst ηB.1 := by
    rw [hηB_eq, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← SmoothForm.mpullback_comp, ← SmoothForm.mpullback_comp]
    have hfn : boxDiff U V ∘ boxShear hε_lt hball =
        (Subtype.val : B → EuclideanSpace ℝ (Fin N)) ∘ Prod.fst := by
      funext ⟨z, y⟩; simp [boxDiff, boxShear]
    simp only [hfn]; rfl
  have h3 : SmoothForm.mpullback (boxShear hε_lt hball) (contMDiff_boxShear hε_lt hball)
      (SmoothForm.mpullback (Prod.snd : U × V → V) contMDiff_snd δ.1) =
      SmoothForm.mpullback (Prod.snd : B × V → V) contMDiff_snd δ.1 :=
    (LinearMap.congr_fun
      (SmoothForm.mpullback_comp (boxShear hε_lt hball) (Prod.snd : U × V → V)
        (contMDiff_boxShear hε_lt hball) contMDiff_snd) δ.1).symm
  have h0 := mpullback_wedge_wedge (boxShear hε_lt hball) (contMDiff_boxShear hε_lt hball)
    (SmoothForm.mpullback (Prod.fst : U × V → U) contMDiff_fst γ.1)
    (SmoothForm.mpullback (boxDiff U V) (contMDiff_boxDiff U V) η.1)
    (SmoothForm.mpullback (Prod.snd : U × V → V) contMDiff_snd δ.1)
  exact h0.trans
    (congrArg₂ (fun a b ↦ SmoothForm.wedge a b)
      (congrArg₂ (fun a b ↦ SmoothForm.wedge a b) h1 h2) h3)

/-- The support of `pairFormRaw γ (diagThomFormRaw η) δ` lies inside the range of `boxShear`. -/
private theorem tsupport_pairFormRaw_diagThom_subset_range_boxShear
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε)
    {q : ℕ} (γ : closedForms (𝓡 N) U q)
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - q)) :
    _root_.tsupport
      (α := (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
        [⋀^Fin (q + N + (N - q))]→L[ℝ] ℝ)
      (pairFormRaw γ.1 (diagThomFormRaw U V η) δ.1).1 ⊆
      range (boxShear (U := U) (V := V) hε_lt hball) := by
  rintro ⟨u, v⟩ huv
  have h2 := tsupport_smoothForm_wedge_subset_right _ _
    (tsupport_smoothForm_wedge_subset_left _ _ huv)
  rw [diagThomFormRaw, SmoothForm.coe_mpullback] at h2
  have hdiff_mem : u.1 - v.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε :=
    hη_supp (RoughForm.tsupport_mpullback_subset_preimage (contMDiff_boxDiff U V).continuous
      η.1.1 h2)
  refine ⟨(⟨u.1 - v.1, hdiff_mem⟩, v), Prod.ext (Subtype.ext ?_) rfl⟩
  exact sub_add_cancel u.1 v.1

/-- The difference between the pullbacks of a closed form `γ` along `(z, y) ↦ z + y` and
`(z, y) ↦ y` is exact on `B × V`. -/
private theorem boxAdd_sub_snd_mem_exactForms (hVU : V ≤ U)
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    {q : ℕ} (γ : closedForms (𝓡 N) U q) :
    SmoothForm.mpullback (fun p : openBallOpens N ε × V ↦ (boxShear hε_lt hball p).1)
        (contMDiff_boxShear hε_lt hball).fst γ.1 -
      SmoothForm.mpullback ((Opens.inclusion hVU) ∘ (Prod.snd : openBallOpens N ε × V → V))
        ((contMDiff_inclusion hVU).comp contMDiff_snd) γ.1 ∈
      exactForms ((𝓡 N).prod (𝓡 N)) (openBallOpens N ε × V) q := by
  let B := openBallOpens N ε
  have hhom : deRhamCohomology.map (fun p : B × V ↦ (boxShear hε_lt hball p).1)
        (contMDiff_boxShear hε_lt hball).fst q (deRhamCohomology.mk (𝓡 N) q γ) =
      deRhamCohomology.map ((Opens.inclusion hVU) ∘ Prod.snd)
        ((contMDiff_inclusion hVU).comp contMDiff_snd) q (deRhamCohomology.mk (𝓡 N) q γ) := by
    rw [boxAdd_cohomology_eq_snd hVU hε_lt hball q]
  rw [deRhamCohomology.map_mk, deRhamCohomology.map_mk] at hhom
  have h0 : deRhamCohomology.mk ((𝓡 N).prod (𝓡 N)) q
      (closedForms.mpullback (fun p : B × V ↦ (boxShear hε_lt hball p).1)
        (contMDiff_boxShear hε_lt hball).fst q γ -
      closedForms.mpullback ((Opens.inclusion hVU) ∘ (Prod.snd : B × V → V))
        ((contMDiff_inclusion hVU).comp contMDiff_snd) q γ) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hhom
  have h0' := (deRhamCohomology.mk_eq_zero_iff ((𝓡 N).prod (𝓡 N)) q _).mp h0
  simpa only [Submodule.coe_sub, closedForms.coe_mpullback] using h0'

/-- Pulling `diagPair hq γ δ (diagThomClass η)` back along `boxShear` reduces it to an integral
over `B × V`. -/
private theorem diagPair_diagThomClass_eq_shear
    (hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε)
    (ηB : compactlySupportedClosedForms (𝓡 N) (openBallOpens N ε) N)
    (hηB_eq : ηB.1 = SmoothForm.mpullback
      (Subtype.val : openBallOpens N ε → EuclideanSpace ℝ (Fin N)) contMDiff_subtype_val η.1)
    {q : ℕ} (hq : q ≤ N)
    (γ : closedForms (𝓡 N) U q)
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - q)) :
    diagPair hq γ δ (diagThomClass hV_comp hε_lt hball η hη_supp) =
      integralTopForm ((((euclideanOrientation N).restrict (openBallOpens N ε)).prod
          ((euclideanOrientation N).restrict V)).reindex
          (finCongr (by omega : N + N = q + N + (N - q))))
        (SmoothForm.wedge
          (SmoothForm.wedge
            (SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
              (fun p : openBallOpens N ε × V ↦ (boxShear hε_lt hball p).1)
              (contMDiff_boxShear hε_lt hball).fst γ.1)
            (SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
              (Prod.fst : openBallOpens N ε × V → openBallOpens N ε)
              contMDiff_fst ηB.1))
          (SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
            (Prod.snd : openBallOpens N ε × V → V) contMDiff_snd δ.1)).1 := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := openBallOpens N ε
  have h0 : diagPair hq γ δ (diagThomClass hV_comp hε_lt hball η hη_supp) =
      integralTopForm (prodOrientPair hq U V)
        (pairFormRaw γ.1 (diagThomFormRaw U V η) δ.1).1 :=
    diagPair_mk hq γ δ (diagThomForm hV_comp hε_lt hball η hη_supp)
  have hcov := integralTopForm_mpullback_cast
    (by omega : N + N = q + N + (N - q))
    (((euclideanOrientation N).restrict B).prod ((euclideanOrientation N).restrict V))
    (((euclideanOrientation N).restrict U).prod ((euclideanOrientation N).restrict V))
    (isOpenEmbedding_boxShear hε_lt hball) (contMDiff_boxShear hε_lt hball)
    (isOrientationPreservingAt_boxShear hε_lt hball)
    (pairFormRaw γ.1 (diagThomFormRaw U V η) δ.1)
    (tsupport_pairFormRaw_diagThom_subset_range_boxShear hε_lt hball η hη_supp γ δ)
  have hpb := congrArg
    (fun φ : SmoothForm ((𝓡 N).prod (𝓡 N)) (B × V) ℝ (q + N + (N - q)) ↦
      integralTopForm ((((euclideanOrientation N).restrict B).prod
        ((euclideanOrientation N).restrict V)).reindex
        (finCongr (by omega : N + N = q + N + (N - q)))) φ.1)
    (mpullback_boxShear_pairFormRaw hε_lt hball η ηB hηB_eq γ δ)
  exact h0.trans (hcov.symm.trans hpb)

/-- **Diagonal Thom class pairing formula.** Evaluating `diagPair hq γ δ` on `diagThomClass η`
yields `(-1)^(q * N) * (∫ η) * poincarePairing V (ι^* [γ]) [δ]`. -/
theorem diagPair_diagThomClass (hVU : V ≤ U)
    (hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    {ε₀ ε : ℝ} (hε_lt : ε < ε₀)
    (hball : ∀ y ∈ closure (V : Set (EuclideanSpace ℝ (Fin N))),
      Metric.closedBall y ε₀ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))))
    (η : compactlySupportedClosedForms (𝓡 N) (EuclideanSpace ℝ (Fin N)) N)
    (hη_supp : _root_.tsupport (α := EuclideanSpace ℝ (Fin N) [⋀^Fin N]→L[ℝ] ℝ) η.1.1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε)
    {q : ℕ} (hq : q ≤ N)
    (γ : closedForms (𝓡 N) U q)
    (δ : compactlySupportedClosedForms (𝓡 N) V (N - q)) :
    diagPair hq γ δ (diagThomClass hV_comp hε_lt hball η hη_supp) =
      (-1 : ℝ) ^ (q * N) * integralTopForm (euclideanOrientation N) η.1.1 *
        poincarePairing (𝓡 N) V
          (((euclideanOrientation N).reindex
            (finCongr (by omega : N = q + (N - q)))).restrict V)
          (deRhamCohomology.map (Opens.inclusion hVU) (contMDiff_inclusion hVU) q
            (deRhamCohomology.mk (𝓡 N) q γ))
          (compactlySupportedDeRhamCohomology.mk (𝓡 N) (N - q) δ) := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := openBallOpens N ε
  let oBV := (((euclideanOrientation N).restrict B).prod
    ((euclideanOrientation N).restrict V)).reindex (finCongr (by omega : N + N = q + N + (N - q)))
  obtain ⟨ηB, hηB_eq, hηB_int⟩ := exists_restrict_openBall η hη_supp
  let γV := closedForms.mpullback (Opens.inclusion hVU) (contMDiff_inclusion hVU) q γ
  have hγV_eq : SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
      ((Opens.inclusion hVU) ∘ (Prod.snd : B × V → V))
      ((contMDiff_inclusion hVU).comp (contMDiff_snd (I := 𝓡 N) (J := 𝓡 N))) γ.1 =
      SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
        (Prod.snd : B × V → V) (contMDiff_snd (I := 𝓡 N) (J := 𝓡 N)) γV.1 := by
    rw [closedForms.coe_mpullback]
    exact LinearMap.congr_fun (SmoothForm.mpullback_comp (I := (𝓡 N).prod (𝓡 N))
      (I' := 𝓡 N) (I'' := 𝓡 N) (Prod.snd : B × V → V) (Opens.inclusion hVU)
      (contMDiff_snd (I := 𝓡 N) (J := 𝓡 N)) (contMDiff_inclusion hVU)) γ.1
  have h1 := diagPair_diagThomClass_eq_shear hV_comp hε_lt hball η hη_supp ηB hηB_eq hq γ δ
  have h2 := integral_wedge_eq_of_sub_exact B oBV _ _
    (boxAdd_sub_snd_mem_exactForms hVU hε_lt hball γ) ηB δ
  have h2' := h2.trans (congrArg
    (fun α : SmoothForm ((𝓡 N).prod (𝓡 N)) (B × V) ℝ q ↦
      integralTopForm oBV
        (SmoothForm.wedge
          (SmoothForm.wedge α
            (SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
              (Prod.fst : B × V → B) contMDiff_fst ηB.1))
          (SmoothForm.mpullback (I := (𝓡 N).prod (𝓡 N)) (I' := 𝓡 N)
            (Prod.snd : B × V → V) contMDiff_snd δ.1)).1)
    hγV_eq)
  have h3 := integralTopForm_wedge_snd_fst_snd_opens hq (euclideanOrientation N) B V γV ηB δ
  have h123 := h1.trans (h2'.trans h3)
  rw [h123, hηB_int, deRhamCohomology.map_mk]

end DiagPairThom

end TauCeti
