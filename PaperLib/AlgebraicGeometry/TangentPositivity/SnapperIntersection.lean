/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.Topology.KrullDimension.ClosedCover
public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreVanishing

/-!
# Snapper Intersection Theory and Hilbert Polynomials

This module develops standard Lean axioms Snapper–Kleiman intersection theory for coherent sheaves
and
invertible sheaves on proper schemes over a field carrying an ample invertible sheaf:

* `AlgebraicGeometry.sheafChi`: the sheaf Euler characteristic `χ(X, M)`, defined as the
  alternating `tsum` of `finrank k (Cohomology M i)`, with exactness, isomorphism invariance,
  and closed-immersion / affine-morphism pushforward invariance.
* `AlgebraicGeometry.supportSet` and `AlgebraicGeometry.supportDim`: the stalk support of an
  `𝒪_X`-module and its topological Krull dimension, with stalk exactness, tensor invariance,
  closed-immersion pushforward invariance, and zero-dimensional tensor invariance
  (`nonempty_tensor_iso_of_supportDim_le_zero`).
* `AlgebraicGeometry.snapperDiff`: the iterated difference `Δ_{L₁, …, Lᵣ}(M)`, together
  with prime avoidance over infinite fields, section cutting, and the Snapper vanishing theorem
  `snapperDiff_eq_zero_of_supportDim_lt`.
* `AlgebraicGeometry.hilbertPoly`: the Snapper–Kleiman Hilbert polynomial `P(t) ∈ ℚ[t]`
  satisfying `P(t) = χ(X, M ⊗ L^{⊗ t})` for all `t : ℤ`, with `natDegree ≤ d` and leading
  coefficient `Δ_{L, …, L}(M) / d!`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

universe u

private lemma isQuasicoherent_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsQuasicoherent :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  inferInstance

private lemma isLocallyFree_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsLocallyFree :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsLocallyFree

private lemma isFiniteType_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFiniteType :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

private lemma isFinitePresentation_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation :=
  ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.2

private lemma isCoherent_tensor_invertible {X : Scheme.{u}} (M : X.Modules) [M.IsCoherent]
    (L : InvertibleSheaf X) : (M ⊗ L.obj).IsCoherent := by
  have _ : L.obj.IsFinitePresentation := isFinitePresentation_invertibleObj L
  exact Scheme.Modules.isCoherent_tensorObj_of_left M L.obj

private lemma isQuasicoherent_tensor_invertible {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (L : InvertibleSheaf X) : (M ⊗ L.obj).IsQuasicoherent := by
  have _ : L.obj.IsQuasicoherent := isQuasicoherent_invertibleObj L
  exact Scheme.Modules.isQuasicoherent_tensorObj X M L.obj

private def isoOfMkEq {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (h : LineBundleClass.mk L₁ = LineBundleClass.mk L₂) : L₁.obj ≅ L₂.obj :=
  Classical.choice (LineBundleClass.mk_eq_mk_iff.mp h)

private def isoTensorDualObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj ⊗ L.dual.obj ≅ 𝟙_ X.Modules :=
  (InvertibleSheaf.tensorProductObjIso L L.dual).symm ≪≫
    isoOfMkEq (by rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      mul_inv_cancel, LineBundleClass.mk_trivial]) ≪≫
    InvertibleSheaf.trivialObjIsoUnit X

private def isoDualTensorObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.dual.obj ⊗ L.obj ≅ 𝟙_ X.Modules :=
  (β_ L.dual.obj L.obj) ≪≫ isoTensorDualObj L

private def isoTensorProductObj {X : Scheme.{u}} (L K : InvertibleSheaf X) :
    (L.tensorProduct K).obj ≅ L.obj ⊗ K.obj :=
  InvertibleSheaf.tensorProductObjIso L K

private def isoTensorProductDualObj {X : Scheme.{u}} (L K : InvertibleSheaf X) :
    (L.tensorProduct K).dual.obj ≅ K.dual.obj ⊗ L.dual.obj :=
  isoOfMkEq (by
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_tensorProduct, mul_inv_rev,
      LineBundleClass.mk_tensorProduct, LineBundleClass.inv_mk, LineBundleClass.inv_mk]) ≪≫
    isoTensorProductObj K.dual L.dual

private def isoDoubleDualObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.dual.dual.obj ≅ L.obj :=
  isoOfMkEq (by rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv])

private def isoTrivialDualObj (X : Scheme.{u}) :
    (InvertibleSheaf.trivial X).dual.obj ≅ 𝟙_ X.Modules :=
  isoOfMkEq (by rw [← LineBundleClass.inv_mk, LineBundleClass.mk_trivial, inv_one]) ≪≫
    InvertibleSheaf.trivialObjIsoUnit X

private def isoTensorRightCancel {X : Scheme.{u}} (M : X.Modules) (L : InvertibleSheaf X) :
    (M ⊗ L.obj) ⊗ L.dual.obj ≅ M :=
  (α_ M L.obj L.dual.obj) ≪≫ whiskerLeftIso M (isoTensorDualObj L) ≪≫ (ρ_ M)

private def isoTensorSwapRight {X : Scheme.{u}} (M A B : X.Modules) :
    (M ⊗ A) ⊗ B ≅ (M ⊗ B) ⊗ A :=
  (α_ M A B) ≪≫ whiskerLeftIso M (β_ A B) ≪≫ (α_ M B A).symm

private lemma subsingleton_of_isZero_addCommGrp {A : AddCommGrpCat.{u}} (hA : IsZero A) :
    Subsingleton A :=
  (subsingleton_iff_forall_eq 0).mpr fun x ↦ by
    simpa using ConcreteCategory.congr_hom (hA.eq_of_src (𝟙 A) 0) x

private abbrev kernelImageShortComplex {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    ShortComplex X.Modules :=
  ShortComplex.mk (kernel.ι φ) (factorThruImage φ) (by
    rw [← cancel_mono (image.ι φ), Category.assoc, image.fac, kernel.condition, zero_comp])

private lemma shortExact_kernelImageShortComplex {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    (kernelImageShortComplex φ).ShortExact := by
  have hK : IsLimit (KernelFork.ofι (kernel.ι φ) (kernelImageShortComplex φ).zero) := by
    refine KernelFork.IsLimit.ofι _ _ (fun {W} g hg ↦ kernel.lift φ g ?_) (fun g hg ↦ ?_)
      (fun g hg m hm ↦ ?_)
    · rw [← image.fac φ, ← Category.assoc, hg, zero_comp]
    · exact kernel.lift_ι φ g _
    · rw [← cancel_mono (kernel.ι φ), hm, kernel.lift_ι]
  exact ShortComplex.ShortExact.mk'
    ((kernelImageShortComplex φ).exact_of_f_is_kernel hK) inferInstance inferInstance

private abbrev imageCokernelShortComplex {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    ShortComplex X.Modules :=
  ShortComplex.mk (image.ι φ) (cokernel.π φ) (by
    rw [← cancel_epi (factorThruImage φ), ← Category.assoc, image.fac, cokernel.condition,
      comp_zero])

private lemma shortExact_imageCokernelShortComplex {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) : (imageCokernelShortComplex φ).ShortExact := by
  have hC : IsColimit
      (CokernelCofork.ofπ (cokernel.π φ) (imageCokernelShortComplex φ).zero) := by
    refine CokernelCofork.IsColimit.ofπ _ _
      (fun {W} g hg ↦ cokernel.desc φ g ?_) (fun g hg ↦ ?_)
      (fun g hg m hm ↦ ?_)
    · rw [← image.fac φ, Category.assoc]
      rw [hg, comp_zero]
    · exact cokernel.π_desc φ g _
    · rw [← cancel_epi (cokernel.π φ), hm, cokernel.π_desc]
  exact ShortComplex.ShortExact.mk'
    ((imageCokernelShortComplex φ).exact_of_g_is_cokernel hC) inferInstance inferInstance

/-! ### 1. Euler Characteristic -/

section EulerCharacteristic

variable (k : Type u) [Field k]

/-- The sheaf Euler characteristic `χ(X, M) = ∑' i, (-1)^i dim_k H^i(X, M)` of an `𝒪_X`-module
on a scheme over a field `k`. -/
def sheafChi {X : Scheme.{u}} [X.Over (Spec (.of k))] (M : X.Modules) : ℤ :=
  ∑' i : ℕ, (-1 : ℤ) ^ i * (Module.finrank k (Cohomology M i) : ℤ)

private lemma eulerCharBelow_eq_sum {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M : X.Modules) (N : ℕ) :
    eulerCharBelow k X M N =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank k (Cohomology M i) : ℤ) := by
  induction N with
  | zero => simp [eulerCharBelow_zero]
  | succ N ih => rw [eulerCharBelow_succ, ih, Finset.sum_range_succ]

/-- When cohomology vanishes in degrees `≥ N`, `sheafChi` agrees with `eulerCharBelow` at `N`. -/
theorem sheafChi_eq_eulerCharBelow {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M : X.Modules) (N : ℕ) (hN : ∀ i : ℕ, N ≤ i → Subsingleton (Cohomology M i)) :
    sheafChi k M = eulerCharBelow k X M N := by
  unfold sheafChi; rw [eulerCharBelow_eq_sum, tsum_eq_sum (s := Finset.range N)]
  intro i hi
  have _ : Subsingleton (Cohomology M i) := hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  simp [Module.finrank_zero_of_subsingleton]

/-- Isomorphic `𝒪_X`-modules have equal Euler characteristics. -/
theorem sheafChi_congr {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {M N : X.Modules} (e : M ≅ N) : sheafChi k M = sheafChi k N := by
  unfold sheafChi; refine tsum_congr fun i ↦ ?_; rw [finrank_cohomology_congr k e i]

/-- A zero `𝒪_X`-module has zero Euler characteristic. -/
theorem sheafChi_zero {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {M : X.Modules} (hM : IsZero M) : sheafChi k M = 0 := by
  have hsub : ∀ i : ℕ, 0 ≤ i → Subsingleton (Cohomology M i) := fun i _ ↦
    subsingleton_of_isZero_addCommGrp ((cohomologyFunctor X i).map_isZero hM)
  rw [sheafChi_eq_eulerCharBelow k M 0 hsub, eulerCharBelow_zero]

/-- Pushforward along a closed immersion over `k` preserves `sheafChi`. -/
theorem sheafChi_pushforward_closedImmersion {Z X : Scheme.{u}}
    [Scheme.Over Z (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    (f : Z ⟶ X) [IsClosedImmersion f] [f.IsOver (Spec (.of k))] (M : Z.Modules) :
    sheafChi k ((pushforward f).obj M) = sheafChi k M := by
  unfold sheafChi; refine tsum_congr fun i ↦ ?_
  rw [(Scheme.Hom.cohomologyPushforwardBaseLinearEquiv f k M i).finrank_eq]

/-- Pushforward of a quasi-coherent module along an affine morphism over `k` preserves
`sheafChi`, given a finite affine open cover of the target with affine intersections. -/
theorem sheafChi_pushforward_isAffineHom {Z X : Scheme.{u}}
    [Scheme.Over Z (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (f : Z ⟶ X) [IsAffineHom f] [f.IsOver (Spec (.of k))]
    {ι : Type u} [Finite ι] (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : ⨆ i, U i = ⊤) (M : Z.Modules) [M.IsQuasicoherent] :
    sheafChi k ((pushforward f).obj M) = sheafChi k M := by
  unfold sheafChi; refine tsum_congr fun i ↦ ?_
  have heq : Module.finrank k (Cohomology ((pushforward f).obj M) i) =
      Module.finrank k (Cohomology M i) :=
    (Scheme.Hom.cohomologyPushforwardBaseLinearEquivOfIsAffineHom f U hU hcover k M i).finrank_eq
  rw [heq]

/-- Additivity of `sheafChi` on a short exact sequence with finite-dimensional cohomology
vanishing above a uniform bound. -/
theorem sheafChi_shortExact_of_bound {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (N : ℕ)
    (hfin₁ : ∀ i < N + 1, 0 < i → FiniteDimensional k (Cohomology S.X₁ i))
    (hfin₂ : ∀ i < N + 1, FiniteDimensional k (Cohomology S.X₂ i))
    (hvan₁ : ∀ i, N + 1 ≤ i → Subsingleton (Cohomology S.X₁ i))
    (hvan₂ : ∀ i, N + 1 ≤ i → Subsingleton (Cohomology S.X₂ i))
    (hvan₃ : ∀ i, N + 1 ≤ i → Subsingleton (Cohomology S.X₃ i)) :
    sheafChi k S.X₂ = sheafChi k S.X₁ + sheafChi k S.X₃ := by
  rw [sheafChi_eq_eulerCharBelow k S.X₂ (N + 1) hvan₂,
    sheafChi_eq_eulerCharBelow k S.X₁ (N + 1) hvan₁,
    sheafChi_eq_eulerCharBelow k S.X₃ (N + 1) hvan₃]
  exact eulerCharBelow_eq_add k hS (N + 1) hfin₁ hfin₂ (hvan₁ (N + 1) le_rfl)

/-- Additivity of `sheafChi` on a short exact sequence of coherent sheaves on a proper
`k`-scheme carrying an ample invertible sheaf. -/
theorem sheafChi_shortExact {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (H : InvertibleSheaf X) (hH : H.IsAmple)
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent] :
    sheafChi k S.X₂ = sheafChi k S.X₁ + sheafChi k S.X₃ := by
  obtain ⟨d, hd⟩ := hasQuasicoherentCohomologicalDim_of_isProper_of_isAmple (R := k) H hH
  have hvan (M : X.Modules) [M.IsQuasicoherent] :
      ∀ i, d + 1 ≤ i → Subsingleton (Cohomology M i) := fun i hi ↦
    Scheme.hasQuasicoherentCohomologicalDim_iff.mp hd M i (Nat.lt_of_succ_le hi)
  exact sheafChi_shortExact_of_bound k hS d
    (fun i _ _ ↦ serre_finiteness_of_isAmple (R := k) H hH S.X₁ i)
    (fun i _ ↦ serre_finiteness_of_isAmple (R := k) H hH S.X₂ i)
    (hvan S.X₁) (hvan S.X₂) (hvan S.X₃)

/-- For any morphism `φ : M ⟶ N` of coherent sheaves on a proper `k`-scheme carrying an ample
invertible sheaf, `χ(N) - χ(M) = χ(cokernel φ) - χ(kernel φ)`. -/
theorem sheafChi_sub_eq_cokernel_sub_kernel {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (H : InvertibleSheaf X) (hH : H.IsAmple)
    {M N : X.Modules} [M.IsCoherent] [N.IsCoherent] (φ : M ⟶ N) :
    sheafChi k N - sheafChi k M =
      sheafChi k (cokernel φ) - sheafChi k (kernel φ) := by
  have h₁ := sheafChi_shortExact k H hH (shortExact_kernelImageShortComplex φ)
  have h₂ := sheafChi_shortExact k H hH (shortExact_imageCokernelShortComplex φ)
  dsimp only [kernelImageShortComplex, imageCokernelShortComplex] at h₁ h₂; omega

end EulerCharacteristic

/-! ### 2. Support, Krull Dimension, and Zero-Dimensional Invariance -/

section Support

variable {X : Scheme.{u}}

/-- The stalk support `{x : X | Nontrivial (M.presheaf.stalk x)}` of an `𝒪_X`-module. -/
@[expose] def supportSet (M : X.Modules) : Set X :=
  {x : X | Nontrivial (M.presheaf.stalk x)}

/-- The topological Krull dimension of the support of an `𝒪_X`-module. -/
@[expose] def supportDim (M : X.Modules) : WithBot ℕ∞ :=
  topologicalKrullDim (supportSet M)

/-- Membership in `supportSet M` means the stalk at `x` is nontrivial. -/
@[simp]
theorem mem_supportSet_iff (M : X.Modules) (x : X) :
    x ∈ supportSet M ↔ Nontrivial (M.presheaf.stalk x) :=
  Iff.rfl

/-- `supportSet` coincides with the support of the annihilator ideal sheaf when `M` is
quasicoherent with finitely generated sections over affine opens. -/
theorem supportSet_eq_support_annihilator (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) :
    supportSet M = (M.annihilator hM).support := by
  ext x
  exact (mem_support_annihilator_iff_nontrivial_stalk M hM).symm

/-- The support of a coherent (more generally, quasicoherent finite-type) module is closed. -/
theorem isClosed_supportSet (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    IsClosed (supportSet M) :=
  isClosed_setOf_nontrivial_stalk M fun U ↦
    Scheme.Modules.finite_sections_of_isAffineOpen M U.1 U.2

/-- An `𝒪_X`-module with empty support is zero. -/
theorem isZero_of_supportSet_eq_empty {M : X.Modules} (h : supportSet M = ∅) :
    IsZero M := by
  have hst : ∀ x : X, IsZero ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj ((toSheaf X).obj M)) := by
    intro x
    have hsub : Subsingleton (M.presheaf.stalk x) :=
      not_nontrivial_iff_subsingleton.mp fun hnt ↦ by
        have hx : x ∈ supportSet M := hnt
        rw [h] at hx; exact hx
    refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
    ext a
    exact @Subsingleton.elim (M.presheaf.stalk x) hsub _ _
  have hsh : IsZero ((toSheaf X).obj M) :=
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero ((toSheaf X).obj M)).mpr hst
  rw [Limits.IsZero.iff_id_eq_zero]
  apply (toSheaf X).map_injective
  rw [(toSheaf X).map_id, (toSheaf X).map_zero]; exact hsh.eq_of_src _ _

/-- A module has `supportDim M < 0` iff its support is empty. -/
theorem supportSet_eq_empty_of_supportDim_lt_zero {M : X.Modules} (h : supportDim M < 0) :
    supportSet M = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have _ : Nonempty (IrreducibleCloseds (supportSet M)) :=
    ⟨⟨closure {⟨x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact not_le_of_gt h (Order.krullDim_nonneg (α := IrreducibleCloseds (supportSet M)))

/-- Isomorphic modules have the same support. -/
theorem supportSet_congr {M N : X.Modules} (e : M ≅ N) :
    supportSet M = supportSet N := by
  ext x
  let f := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
    ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapIso ((toSheaf X).mapIso e))
  exact f.addCommGroupIsoToAddEquiv.nontrivial_congr

/-- Isomorphic modules have the same support dimension. -/
theorem supportDim_congr {M N : X.Modules} (e : M ≅ N) :
    supportDim M = supportDim N := by
  unfold supportDim; rw [supportSet_congr e]

/-- Support dimension is monotone under inclusion of supports. -/
theorem supportDim_le_of_subset {M N : X.Modules} (h : supportSet M ⊆ supportSet N) :
    supportDim M ≤ supportDim N :=
  (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

private abbrev moduleStalkFunctor (X : Scheme.{u}) (x : X) :
    X.Modules ⥤ AddCommGrpCat.{u} :=
  toSheaf X ⋙ TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

private instance (X : Scheme.{u}) (x : X) :
    PreservesFiniteLimits (moduleStalkFunctor X x) :=
  comp_preservesFiniteLimits _ _

private instance (X : Scheme.{u}) (x : X) :
    PreservesFiniteColimits (moduleStalkFunctor X x) :=
  comp_preservesFiniteColimits _ _

/-- The support of the middle term of a short exact sequence is the union of the supports of
the outer terms. -/
theorem supportSet_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    supportSet S.X₂ = supportSet S.X₁ ∪ supportSet S.X₃ := by
  ext x
  let Sx := S.map (moduleStalkFunctor X x)
  have hSx : Sx.ShortExact := hS.map_of_exact (moduleStalkFunctor X x)
  have hf : Function.Injective Sx.f := (AddCommGrpCat.mono_iff_injective Sx.f).mp hSx.mono_f
  have hg : Function.Surjective Sx.g := (AddCommGrpCat.epi_iff_surjective Sx.g).mp hSx.epi_g
  simp only [mem_supportSet_iff, Set.mem_union]
  constructor
  · intro hnt
    by_cases h3 : Nontrivial (S.X₃.presheaf.stalk x)
    · exact Or.inr h3
    · left
      have h3' : Subsingleton Sx.X₃ := not_nontrivial_iff_subsingleton.mp h3
      have _ : Nontrivial Sx.X₂ := hnt
      obtain ⟨b, hb⟩ := exists_ne (0 : Sx.X₂)
      have hgb : Sx.g b = 0 := @Subsingleton.elim Sx.X₃ h3' _ _
      obtain ⟨a, ha⟩ := ((ShortComplex.ab_exact_iff_function_exact Sx).mp hSx.exact b).mp hgb
      exact ⟨⟨a, (0 : Sx.X₁), fun h0 ↦ hb (by rw [← ha, h0, map_zero])⟩⟩
  · rintro (h1 | h3)
    · have _ : Nontrivial Sx.X₁ := h1
      obtain ⟨a, ha⟩ := exists_ne (0 : Sx.X₁)
      exact ⟨⟨Sx.f a, (0 : Sx.X₂), fun h0 ↦ ha (hf (h0.trans (map_zero _).symm))⟩⟩
    · have _ : Nontrivial Sx.X₃ := h3
      obtain ⟨c, hc⟩ := exists_ne (0 : Sx.X₃)
      obtain ⟨b, rfl⟩ := hg c
      exact ⟨⟨b, (0 : Sx.X₂), fun h0 ↦ hc (by rw [h0, map_zero])⟩⟩

/-- A monomorphism induces an inclusion of supports. -/
theorem supportSet_subset_of_mono {M N : X.Modules} (f : M ⟶ N) [Mono f] :
    supportSet M ⊆ supportSet N := by
  intro x hx
  have _ : Nontrivial ((moduleStalkFunctor X x).obj M) := hx
  have hf : Function.Injective ((moduleStalkFunctor X x).map f) :=
    (AddCommGrpCat.mono_iff_injective _).mp ((moduleStalkFunctor X x).map_mono f)
  obtain ⟨a, ha⟩ := exists_ne (0 : (moduleStalkFunctor X x).obj M)
  exact ⟨⟨(moduleStalkFunctor X x).map f a, (0 : (moduleStalkFunctor X x).obj N),
    fun h0 ↦ ha (hf (h0.trans (map_zero _).symm))⟩⟩

/-- An epimorphism induces a reverse inclusion of supports. -/
theorem supportSet_subset_of_epi {M N : X.Modules} (f : M ⟶ N) [Epi f] :
    supportSet N ⊆ supportSet M := by
  intro x hx
  have _ : Nontrivial ((moduleStalkFunctor X x).obj N) := hx
  have hf : Function.Surjective ((moduleStalkFunctor X x).map f) :=
    (AddCommGrpCat.epi_iff_surjective _).mp ((moduleStalkFunctor X x).map_epi f)
  obtain ⟨c, hc⟩ := exists_ne (0 : (moduleStalkFunctor X x).obj N)
  obtain ⟨b, rfl⟩ := hf c
  exact ⟨⟨b, (0 : (moduleStalkFunctor X x).obj M), fun h0 ↦ hc (by rw [h0, map_zero])⟩⟩

private lemma subsingleton_stalk_of_isZero_restrict {F : X.Modules} {U : X.Opens}
    (hF : IsZero (F.restrict U.ι)) {x : X} (hx : x ∈ U) :
    Subsingleton (F.presheaf.stalk x) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun g ↦ ?_
  obtain ⟨W, hxW, s, rfl⟩ := F.presheaf.exists_germ_eq g
  let W₁ : U.toScheme.Opens := U.ι ⁻¹ᵁ W
  have hle : U.ι ''ᵁ W₁ ≤ W := U.ι.image_preimage_le W
  have hx₁ : x ∈ U.ι ''ᵁ W₁ := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]; exact ⟨hx, hxW⟩
  let s₁ : Γ(F, U.ι ''ᵁ W₁) := F.presheaf.map (homOfLE hle).op s
  have hs₁ : s₁ = 0 := by
    have h0 : (F.restrictAppIso U.ι W₁).inv s₁ = 0 := by
      simpa using ConcreteCategory.congr_hom
        congr(Hom.app $(hF.eq_of_src (𝟙 _) 0) W₁) ((F.restrictAppIso U.ι W₁).inv s₁)
    rw [← Iso.inv_hom_id_apply (F.restrictAppIso U.ι W₁) s₁, h0, map_zero]
  rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hle) x hx₁ s]
  change F.presheaf.germ (U.ι ''ᵁ W₁) x hx₁ s₁ = 0; rw [hs₁, map_zero]

private lemma mem_supportSet_iff_of_restrictIso {F G : X.Modules} {U : X.Opens}
    (e : F.restrict U.ι ≅ G.restrict U.ι) {x : X} (hx : x ∈ U) :
    x ∈ supportSet F ↔ x ∈ supportSet G := by
  suffices h : ∀ {A B : X.Modules}, (A.restrict U.ι ≅ B.restrict U.ι) →
      Subsingleton (B.presheaf.stalk x) → Subsingleton (A.presheaf.stalk x) by
    simp only [mem_supportSet_iff, ← not_subsingleton_iff_nontrivial]
    exact ⟨fun hF hG ↦ hF (h e hG), fun hG hF ↦ hG (h e.symm hF)⟩
  intro A B e' hB
  refine (subsingleton_iff_forall_eq 0).mpr fun g ↦ ?_
  obtain ⟨W, hxW, s, rfl⟩ := A.presheaf.exists_germ_eq g
  let W₁ : U.toScheme.Opens := U.ι ⁻¹ᵁ W
  have hle : U.ι ''ᵁ W₁ ≤ W := U.ι.image_preimage_le W
  have hx₁ : x ∈ U.ι ''ᵁ W₁ := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]; exact ⟨hx, hxW⟩
  let s₁ : Γ(A, U.ι ''ᵁ W₁) := A.presheaf.map (homOfLE hle).op s
  let t : Γ(B, U.ι ''ᵁ W₁) :=
    (B.restrictAppIso U.ι W₁).hom ((e'.hom.app W₁) ((A.restrictAppIso U.ι W₁).inv s₁))
  have ht0 : B.presheaf.germ (U.ι ''ᵁ W₁) x hx₁ t =
      B.presheaf.germ (U.ι ''ᵁ W₁) x hx₁ 0 := Subsingleton.elim _ _
  obtain ⟨V, hxV, iV₁, _, hVeq⟩ := TopCat.Presheaf.germ_eq B.presheaf x hx₁ hx₁ t 0 ht0
  rw [map_zero] at hVeq
  have hVsubU : V ≤ U := iV₁.le.trans (U.ι_image_le W₁)
  let V' : U.toScheme.Opens := U.ι ⁻¹ᵁ V
  have hV'eq : U.ι ''ᵁ V' = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hVsubU
  have hV'le : V' ≤ W₁ := fun y hy ↦ hle (iV₁.le hy)
  let j : V' ⟶ W₁ := homOfLE hV'le
  have himgle : U.ι ''ᵁ V' ≤ U.ι ''ᵁ W₁ := Scheme.Hom.image_mono U.ι hV'le
  have ht_res : B.presheaf.map (homOfLE himgle).op t = 0 := by
    have heq : homOfLE himgle = eqToHom hV'eq ≫ iV₁ := Subsingleton.elim _ _
    rw [heq, op_comp, Functor.map_comp]; simp [hVeq]
  have he_zero : e'.hom.app V' ((A.restrict U.ι).presheaf.map j.op
      ((A.restrictAppIso U.ι W₁).inv s₁)) = 0 := by
    have hnat : e'.hom.app V' ((A.restrict U.ι).presheaf.map j.op
        ((A.restrictAppIso U.ι W₁).inv s₁)) =
        (B.restrict U.ι).presheaf.map j.op
          (e'.hom.app W₁ ((A.restrictAppIso U.ι W₁).inv s₁)) :=
      e'.hom.mapPresheaf.naturality_apply j.op ((A.restrictAppIso U.ι W₁).inv s₁)
    rw [hnat]
    have hstep := restrictAppIso_inv_map_apply U.ι B j.op t
    rw [Iso.hom_inv_id_apply (B.restrictAppIso U.ι W₁)] at hstep
    exact hstep.trans (by rw [ht_res, map_zero])
  have hs_res_r : (A.restrict U.ι).presheaf.map j.op
      ((A.restrictAppIso U.ι W₁).inv s₁) = 0 := by
    have hcomp := ConcreteCategory.congr_hom (congr(Hom.app $(e'.hom_inv_id) V'))
      ((A.restrict U.ι).presheaf.map j.op ((A.restrictAppIso U.ι W₁).inv s₁))
    simp only [Hom.comp_app, Hom.id_app, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_id,
      AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hcomp
    rw [he_zero, map_zero] at hcomp; exact hcomp.symm
  have hs_res : A.presheaf.map (homOfLE himgle).op s₁ = 0 := by
    have hstep := map_restrictAppIso_hom_apply U.ι A j.op ((A.restrictAppIso U.ι W₁).inv s₁)
    rw [hs_res_r, map_zero, Iso.inv_hom_id_apply] at hstep; exact hstep.symm
  have hxV' : x ∈ U.ι ''ᵁ V' := hV'eq.symm ▸ hxV
  rw [← TopCat.Presheaf.germ_res_apply A.presheaf (homOfLE hle) x hx₁ s]
  change A.presheaf.germ (U.ι ''ᵁ W₁) x hx₁ s₁ = 0
  rw [← TopCat.Presheaf.germ_res_apply A.presheaf (homOfLE himgle) x hxV' s₁, hs_res, map_zero]

/-- Tensoring a module by an invertible sheaf does not change its support. -/
theorem supportSet_tensor_invertible (M : X.Modules) (L : InvertibleSheaf X) :
    supportSet (M ⊗ L.obj) = supportSet M := by
  ext x
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  have _ : L.obj.IsQuasicoherent := isQuasicoherent_invertibleObj L
  obtain ⟨U, t, hxU⟩ := exists_mem_trivialization L.obj x
  let eL : (Scheme.Modules.pullback U.ι).obj L.obj ≅ 𝟙_ U.toScheme.Modules :=
    ((restrictFunctorIsoPullback U.ι).app L.obj).symm ≪≫
      (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t).symm
  let ePull : (Scheme.Modules.pullback U.ι).obj (M ⊗ L.obj) ≅
      (Scheme.Modules.pullback U.ι).obj M :=
    ((pullbackTensorRightIso U.ι L.obj).app M) ≪≫
      whiskerLeftIso ((Scheme.Modules.pullback U.ι).obj M) eL ≪≫
      (ρ_ ((Scheme.Modules.pullback U.ι).obj M))
  let eRest : (M ⊗ L.obj).restrict U.ι ≅ M.restrict U.ι :=
    ((restrictFunctorIsoPullback U.ι).app (M ⊗ L.obj)) ≪≫ ePull ≪≫
      ((restrictFunctorIsoPullback U.ι).app M).symm
  exact mem_supportSet_iff_of_restrictIso eRest hxU

/-- Tensoring a module by an invertible sheaf does not change its support dimension. -/
theorem supportDim_tensor_invertible (M : X.Modules) (L : InvertibleSheaf X) :
    supportDim (M ⊗ L.obj) = supportDim M := by
  unfold supportDim; rw [supportSet_tensor_invertible]

/-- The support of the pushforward along a closed immersion is the image of the support. -/
theorem supportSet_pushforward_closedImmersion {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Z.Modules) :
    supportSet ((pushforward i).obj G) = i.base '' supportSet G := by
  ext x
  by_cases hx : x ∈ Set.range i.base
  · obtain ⟨z, rfl⟩ := hx
    have hiff : Subsingleton (((pushforward i).obj G).presheaf.stalk (i.base z)) ↔
        Subsingleton (G.presheaf.stalk z) := by
      constructor
      · intro hX
        refine (subsingleton_iff_forall_eq 0).mpr fun g ↦ ?_
        obtain ⟨W, hzW, s, rfl⟩ := G.presheaf.exists_germ_eq g
        obtain ⟨Vset, hVopen, hVeq⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
        let V : X.Opens := ⟨Vset, hVopen⟩
        have hpre : i ⁻¹ᵁ V = W := Opens.ext hVeq
        have hzV : i.base z ∈ V := by
          have : z ∈ i.base ⁻¹' Vset := hVeq.symm ▸ hzW
          exact this
        let s' : Γ((pushforward i).obj G, V) := G.presheaf.map (eqToHom hpre).op s
        have hg0 : ((pushforward i).obj G).presheaf.germ V (i.base z) hzV s' =
            ((pushforward i).obj G).presheaf.germ V (i.base z) hzV 0 := Subsingleton.elim _ _
        obtain ⟨V₁, hzV₁, j₁, _, hV₁eq⟩ := TopCat.Presheaf.germ_eq
          ((pushforward i).obj G).presheaf (i.base z) hzV hzV s' 0 hg0
        rw [map_zero] at hV₁eq
        have hW₁le : i ⁻¹ᵁ V₁ ≤ W := hpre ▸ ((Opens.map i.base).map j₁).le
        have hzV₁' : z ∈ i ⁻¹ᵁ V₁ := hzV₁
        rw [← TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hW₁le) z hzV₁' s]
        have hcomp : G.presheaf.map (homOfLE hW₁le).op s =
            ((pushforward i).obj G).presheaf.map j₁.op s' := by
          change G.presheaf.map (homOfLE hW₁le).op s =
            G.presheaf.map ((Opens.map i.base).map j₁).op (G.presheaf.map (eqToHom hpre).op s)
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
        have h0 : G.presheaf.map (homOfLE hW₁le).op s = 0 := hcomp.trans hV₁eq
        rw [h0, map_zero]
      · intro hZ
        refine (subsingleton_iff_forall_eq 0).mpr fun g ↦ ?_
        obtain ⟨V, hzV, s, rfl⟩ := ((pushforward i).obj G).presheaf.exists_germ_eq g
        let s₀ : Γ(G, i ⁻¹ᵁ V) := s
        have hzV' : z ∈ i ⁻¹ᵁ V := hzV
        have hg0 : G.presheaf.germ (i ⁻¹ᵁ V) z hzV' s₀ =
            G.presheaf.germ (i ⁻¹ᵁ V) z hzV' 0 := Subsingleton.elim _ _
        obtain ⟨W, hzW, jW, _, hWeq⟩ := TopCat.Presheaf.germ_eq G.presheaf z hzV' hzV' s₀ 0 hg0
        rw [map_zero] at hWeq
        obtain ⟨V₁set, hV₁open, hV₁eq⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
        let V₁ : X.Opens := ⟨V₁set, hV₁open⟩
        let V' : X.Opens := V ⊓ V₁
        have hzV₁ : i.base z ∈ V₁ := by
          have : z ∈ i.base ⁻¹' V₁set := hV₁eq.symm ▸ hzW; exact this
        have hpre' : i ⁻¹ᵁ V' = W := by
          ext y
          have hy : y ∈ i.base ⁻¹' V₁set ↔ y ∈ W := by rw [hV₁eq]; rfl
          exact ⟨fun h ↦ hy.mp h.2, fun h ↦ ⟨jW.le h, hy.mpr h⟩⟩
        rw [← TopCat.Presheaf.germ_res_apply ((pushforward i).obj G).presheaf
          (homOfLE inf_le_left : V' ⟶ V) (i.base z) ⟨hzV, hzV₁⟩ s]
        have hzero : ((pushforward i).obj G).presheaf.map
            (homOfLE inf_le_left : V' ⟶ V).op s = 0 := by
          change G.presheaf.map
            ((Opens.map i.base).map (homOfLE inf_le_left : V' ⟶ V)).op s₀ = 0
          have heq : (Opens.map i.base).map (homOfLE inf_le_left : V' ⟶ V) =
              eqToHom hpre' ≫ jW := Subsingleton.elim _ _
          rw [heq, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hWeq, map_zero]
        rw [hzero, map_zero]
    simp only [mem_supportSet_iff, Set.mem_image, ← not_subsingleton_iff_nontrivial]
    exact ⟨fun hnt ↦ ⟨z, fun hsub ↦ hnt (hiff.mpr hsub), rfl⟩,
      fun ⟨z', hz', heq⟩ hsub ↦ hz' (i.isClosedEmbedding.injective heq ▸ hiff.mp hsub)⟩
  · simp only [mem_supportSet_iff, Set.mem_image]
    refine ⟨fun hnt ↦ False.elim ?_, fun ⟨z, _, heq⟩ ↦ (hx ⟨z, heq⟩).elim⟩
    let V : X.Opens := ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hsub : Subsingleton (((pushforward i).obj G).presheaf.stalk x) := by
      refine (subsingleton_iff_forall_eq 0).mpr fun g ↦ ?_
      obtain ⟨W, hxW, s, rfl⟩ := ((pushforward i).obj G).presheaf.exists_germ_eq g
      have hpreWV : i ⁻¹ᵁ (W ⊓ V) = ⊥ := by ext z; simp [V]
      have hsubSec : Subsingleton Γ((pushforward i).obj G, W ⊓ V) := by
        change Subsingleton Γ(G, i ⁻¹ᵁ (W ⊓ V)); rw [hpreWV]
        have hT : IsTerminal (G.presheaf.obj (op ⊥)) :=
          TopCat.Sheaf.isTerminalOfEmpty (⟨G.presheaf, G.isSheaf⟩ :
            TopCat.Sheaf AddCommGrpCat.{u} Z)
        exact subsingleton_of_isZero_addCommGrp
          ((Limits.isZero_zero AddCommGrpCat.{u}).of_iso
            ((Limits.isZero_zero AddCommGrpCat.{u}).isTerminal.uniqueUpToIso hT).symm)
      rw [← TopCat.Presheaf.germ_res_apply ((pushforward i).obj G).presheaf
        (homOfLE inf_le_left : W ⊓ V ⟶ W) x ⟨hxW, hx⟩ s]
      rw [Subsingleton.elim (((pushforward i).obj G).presheaf.map
        (homOfLE inf_le_left : W ⊓ V ⟶ W).op s) 0, map_zero]
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub

/-- Pushforward along a closed immersion preserves `supportDim`. -/
theorem supportDim_pushforward_closedImmersion {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Z.Modules) :
    supportDim ((pushforward i).obj G) = supportDim G := by
  unfold supportDim; rw [supportSet_pushforward_closedImmersion]
  let f : supportSet G → (i.base '' supportSet G) :=
    fun z ↦ ⟨i.base z.1, ⟨z.1, z.2, rfl⟩⟩
  have hf_emb : Topology.IsEmbedding f := by
    refine ⟨⟨?_⟩, fun _ _ h ↦
      Subtype.ext (i.isClosedEmbedding.injective (congrArg Subtype.val h))⟩
    have hcomp : Subtype.val ∘ f = i.base ∘ (Subtype.val : supportSet G → Z) := rfl
    have hind : Topology.IsInducing (Subtype.val ∘ f) := by
      rw [hcomp]
      exact i.isClosedEmbedding.isInducing.comp Topology.IsEmbedding.subtypeVal.isInducing
    exact (Topology.IsEmbedding.subtypeVal.isInducing.of_comp_iff.mp hind).eq_induced
  have hf_surj : Function.Surjective f := fun ⟨_, ⟨z, hz, rfl⟩⟩ ↦ ⟨⟨z, hz⟩, rfl⟩
  exact (hf_emb.toHomeomorphOfSurjective hf_surj).isHomeomorph.topologicalKrullDim_eq.symm

/-- If a coherent sheaf `M` on a locally Noetherian scheme has `supportDim M ≤ 0`, then
`M ⊗ L.obj ≅ M` for every invertible sheaf `L`. -/
theorem nonempty_tensor_iso_of_supportDim_le_zero [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsCoherent] (hdim : supportDim M ≤ 0) (L : InvertibleSheaf X) :
    Nonempty (M ⊗ L.obj ≅ M) := by
  have hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U) := fun U ↦
    Scheme.Modules.finite_sections_of_isAffineOpen M U.1 U.2
  let I := M.annihilator hM
  obtain ⟨G, ⟨eG⟩⟩ := exists_iso_pushforward_subschemeι_annihilator M hM
  have hZdim : topologicalKrullDim I.subscheme ≤ 0 := by
    have hrange : Set.range I.subschemeι.base = supportSet M := by
      rw [supportSet_eq_support_annihilator M hM, Scheme.IdealSheafData.range_subschemeι]
    have heq : topologicalKrullDim I.subscheme = supportDim M := by
      unfold supportDim; rw [← hrange]; exact (Topology.IsEmbedding.toHomeomorph
        I.subschemeι.isClosedEmbedding.isEmbedding).isHomeomorph.topologicalKrullDim_eq
    exact heq.le.trans hdim
  have _ : IsLocallyNoetherian I.subscheme :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have _ : IsLocallyArtinian I.subscheme :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero hZdim
  have _ : DiscreteTopology I.subscheme := inferInstance
  let LZ : InvertibleSheaf I.subscheme := (InvertibleSheaf.pullback I.subschemeι).obj L
  have hLZ : LineBundleClass.mk LZ = LineBundleClass.mk (InvertibleSheaf.trivial I.subscheme) := by
    rw [LineBundleClass.mk_trivial]
    exact LineBundleClass.eq_one_of_discreteTopology (LineBundleClass.mk LZ)
  let eLZobj : LZ.obj ≅ 𝟙_ I.subscheme.Modules :=
    isoOfMkEq hLZ ≪≫ InvertibleSheaf.trivialObjIsoUnit I.subscheme
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hpullE : ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj = LZ.obj :=
    (FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι E).trans
      (InvertibleSheaf.pullback_obj_obj I.subschemeι L).symm
  let eProj : L.obj ⊗ (pushforward I.subschemeι).obj G ≅
      (pushforward I.subschemeι).obj (LZ.obj ⊗ G) :=
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso I.subschemeι E).app G ≪≫
      (pushforward I.subschemeι).mapIso (whiskerRightIso (eqToIso hpullE) G)
  exact ⟨(β_ M L.obj) ≪≫ whiskerLeftIso L.obj eG ≪≫ eProj ≪≫
    (pushforward I.subschemeι).mapIso (whiskerRightIso eLZobj G ≪≫ λ_ G) ≪≫ eG.symm⟩

/-- On a locally Noetherian `k`-scheme, tensoring a coherent sheaf of `supportDim ≤ 0` by any
invertible sheaf preserves its Euler characteristic. -/
theorem sheafChi_tensor_eq_of_supportDim_le_zero (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsCoherent] (hdim : supportDim M ≤ 0) (L : InvertibleSheaf X) :
    sheafChi k (M ⊗ L.obj) = sheafChi k M := by
  obtain ⟨e⟩ := nonempty_tensor_iso_of_supportDim_le_zero M hdim L
  exact sheafChi_congr k e

end Support

/-! ### 3. Prime Avoidance, Section Cutting, and Snapper Vanishing -/

section PrimeAvoidanceAndSnapper

variable {k : Type u} [Field k]

/-- Over an infinite field, a vector space is not covered by finitely many proper subspaces. -/
theorem exists_notMem_of_forall_ne_top [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} (S : Finset ι) (W : ι → Submodule k V) (hW : ∀ i ∈ S, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ S, v ∉ W i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih (fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))
    by_cases hua : u ∉ W a
    · exact ⟨u, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hua) (hu i)⟩
    · have hua' : u ∈ W a := not_not.mp hua
      have hne : W a ≠ ⊤ := hW a (Finset.mem_insert_self a s)
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ W a := by
        by_contra hall
        push Not at hall
        exact hne (eq_top_iff.mpr fun x _ ↦ hall x)
      have hfin_i : ∀ i ∈ s, Set.Finite {c : k | u + c • w ∈ W i} := by
        intro i hi
        refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ ?_
        by_contra hne_c
        have hdiff : (c₁ - c₂) • w ∈ W i := by
          simpa [sub_smul] using (W i).sub_mem hc₁ hc₂
        have hw_mem : w ∈ W i := by
          have h := (W i).smul_mem (c₁ - c₂)⁻¹ hdiff
          rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne_c)] at h
        exact hu i hi (by simpa using (W i).sub_mem hc₁ ((W i).smul_mem c₁ hw_mem))
      have hbad : Set.Finite (({0} : Set k) ∪ ⋃ i ∈ s, {c : k | u + c • w ∈ W i}) :=
        (Set.finite_singleton 0).union (s.finite_toSet.biUnion hfin_i)
      obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hbad).nonempty
      have hc0 : c ≠ 0 := fun h0 ↦ hc.2 (Or.inl h0)
      refine ⟨u + c • w, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        have hcw : c • w ∈ W i := by simpa using (W i).sub_mem hmem hua'
        have hw' := (W i).smul_mem c⁻¹ hcw
        rw [inv_smul_smul₀ hc0] at hw'; exact hw hw'
      · exact fun hmem ↦ hc.2 (Or.inr (Set.mem_biUnion his hmem))

/-- Over an infinite field, a globally generated invertible sheaf admits a global section
simultaneously nonvanishing at any finite set of points. -/
theorem exists_section_forall_mem_nonvanishingLocus [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (A : InvertibleSheaf X) (hA : A.IsGloballyGenerated) (S : Finset X) :
    ∃ s : Γ(A.obj, ⊤), ∀ x ∈ S, x ∈ A.obj.nonvanishingLocus s := by
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X A.obj := A.property
  let W : X → Submodule k Γ(A.obj, ⊤) := fun x ↦
    { carrier := {s : Γ(A.obj, ⊤) | x ∉ A.obj.nonvanishingLocus s}
      add_mem' := by
        intro s₁ s₂ hs₁ hs₂
        obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible A.obj x
        have hiff (s : Γ(A.obj, ⊤)) :
            x ∈ A.obj.nonvanishingLocus s ↔
              IsLocalRing.residue (X.presheaf.stalk x)
                (e.symm (A.obj.presheaf.germ ⊤ x (Opens.mem_top x) s)) ≠ 0 := by
          rw [mem_nonvanishingLocus_iff_of_mem (Opens.mem_top x),
            IsLocalRing.residue_ne_zero_iff_isUnit]
          constructor
          · intro htop
            have hmem : e 1 ∈ Submodule.span (X.presheaf.stalk x)
                {A.obj.presheaf.germ ⊤ x (Opens.mem_top x) s} := htop.symm ▸ Submodule.mem_top
            obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
            have hr' : e.symm (A.obj.presheaf.germ ⊤ x (Opens.mem_top x) s) * r = 1 := by
              apply e.injective
              rw [mul_comm, ← smul_eq_mul, _root_.map_smul, e.apply_symm_apply, hr]
            exact isUnit_iff_exists_inv.mpr ⟨r, hr'⟩
          · intro hu
            rw [Submodule.span_singleton_eq_top_iff]
            intro m
            obtain ⟨r, hr⟩ := hu.exists_left_inv
            refine ⟨e.symm m * r, ?_⟩
            apply e.symm.injective
            rw [_root_.map_smul, smul_eq_mul, mul_assoc, hr, mul_one]
        rw [Set.mem_ofPred_eq, hiff] at hs₁ hs₂ ⊢
        push Not at hs₁ hs₂ ⊢
        rw [map_add, map_add, map_add, hs₁, hs₂, add_zero]
      zero_mem' := by simp [nonvanishingLocus_zero]
      smul_mem' := by
        intro c s hs; rw [Set.mem_ofPred_eq] at hs ⊢
        change x ∉ A.obj.nonvanishingLocus ((baseRingToGlobalSections k X c) • s)
        rw [nonvanishingLocus_smul]; exact fun hmem ↦ hs hmem.2 }
  have hW : ∀ x ∈ S, W x ≠ ⊤ := by
    intro x _ htop
    obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hA x
    exact (htop.symm ▸ Submodule.mem_top : s ∈ W x) hs
  obtain ⟨s, hs⟩ := exists_notMem_of_forall_ne_top (k := k) S W hW
  exact ⟨s, fun x hx ↦ not_not.mp (hs x hx)⟩

/-- The section-cutting morphism `ψ_s : N ⊗ A^∨ ⟶ N` induced by a global section
`s : Γ(A.obj, ⊤)` of an invertible sheaf `A`. -/
def sectionCutHom {X : Scheme.{u}} (N : X.Modules) (A : InvertibleSheaf X)
    (s : Γ(A.obj, ⊤)) : N ⊗ A.dual.obj ⟶ N :=
  let σ : 𝟙_ X.Modules ⟶ A.obj := A.obj.unitHomEquivTop.symm s
  (ρ_ (N ⊗ A.dual.obj)).inv ≫ ((N ⊗ A.dual.obj) ◁ σ) ≫
    (α_ N A.dual.obj A.obj).hom ≫ (N ◁ (isoDualTensorObj A).hom) ≫ (ρ_ N).hom

private lemma isIso_pullback_sectionCutHom {X : Scheme.{u}} (N : X.Modules)
    [N.IsQuasicoherent] (A : InvertibleSheaf X) (s : Γ(A.obj, ⊤)) :
    IsIso ((Scheme.Modules.pullback (A.obj.nonvanishingLocus s).ι).map (sectionCutHom N A s)) := by
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X A.obj := A.property
  let U : X.Opens := A.obj.nonvanishingLocus s
  let σ : 𝟙_ X.Modules ⟶ A.obj := A.obj.unitHomEquivTop.symm s
  have hσ_app : ∀ V ≤ U, IsIso (σ.app V) := by
    intro V hV
    have hbij : Function.Bijective (fun r : Γ(X, V) ↦
        r • A.obj.presheaf.map (homOfLE le_top : V ⟶ ⊤).op s) := by
      have h := (le_nonvanishingLocus_iff (M := A.obj) (U := ⊤) (W := U) s
        (homOfLE le_top)).mp le_rfl V (homOfLE hV)
      convert h using 1
    have hfun : (σ.app V : Γ(𝟙_ X.Modules, V) → Γ(A.obj, V)) =
        fun r : Γ(X, V) ↦ r • A.obj.presheaf.map (homOfLE le_top : V ⟶ ⊤).op s := by
      funext r
      exact unitHomEquivTop_symm_val_app A.obj s V r
    rw [ConcreteCategory.isIso_iff_bijective, hfun]; exact hbij
  have _ : IsIso ((Scheme.Modules.pullback U.ι).map σ) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback U.ι) σ).mp
      (isIso_restrictFunctor_map_of_isIso_app σ U hσ_app)
  have _ : (N ⊗ A.dual.obj).IsQuasicoherent := isQuasicoherent_tensor_invertible N A.dual
  have _ : IsIso ((Scheme.Modules.pullback U.ι).map ((N ⊗ A.dual.obj) ◁ σ)) := by
    have hnat : (Scheme.Modules.pullback U.ι).map ((N ⊗ A.dual.obj) ◁ σ) ≫
        (pullbackTensorLeftIso U.ι (N ⊗ A.dual.obj)).hom.app A.obj =
        (pullbackTensorLeftIso U.ι (N ⊗ A.dual.obj)).hom.app (𝟙_ X.Modules) ≫
          ((Scheme.Modules.pullback U.ι).obj (N ⊗ A.dual.obj) ◁
            (Scheme.Modules.pullback U.ι).map σ) :=
      ((pullbackTensorLeftIso U.ι (N ⊗ A.dual.obj)).hom).naturality σ
    have h2 : (Scheme.Modules.pullback U.ι).map ((N ⊗ A.dual.obj) ◁ σ) =
        (pullbackTensorLeftIso U.ι (N ⊗ A.dual.obj)).hom.app (𝟙_ X.Modules) ≫
          ((Scheme.Modules.pullback U.ι).obj (N ⊗ A.dual.obj) ◁
            (Scheme.Modules.pullback U.ι).map σ) ≫
          (pullbackTensorLeftIso U.ι (N ⊗ A.dual.obj)).inv.app A.obj := by
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    rw [h2]; infer_instance
  unfold sectionCutHom; simp only [Functor.map_comp]; infer_instance

/-- The kernel of `sectionCutHom N A s` is supported in `supportSet N \ A.obj.nonvanishingLocus s`.
-/
theorem supportSet_kernel_sectionCutHom_subset {X : Scheme.{u}} (N : X.Modules)
    [N.IsQuasicoherent] (A : InvertibleSheaf X) (s : Γ(A.obj, ⊤)) :
    supportSet (kernel (sectionCutHom N A s)) ⊆
      supportSet N \ (A.obj.nonvanishingLocus s : Set X) := by
  intro x hx
  refine ⟨by have h := supportSet_subset_of_mono (kernel.ι (sectionCutHom N A s)) hx
             rwa [supportSet_tensor_invertible] at h, fun hxU ↦ ?_⟩
  let U : X.Opens := A.obj.nonvanishingLocus s
  have _ : IsIso ((Scheme.Modules.pullback U.ι).map (sectionCutHom N A s)) :=
    isIso_pullback_sectionCutHom N A s
  have hzero_pull : IsZero ((Scheme.Modules.pullback U.ι).obj (kernel (sectionCutHom N A s))) :=
    (Limits.isZero_kernel_of_mono _).of_iso
      (PreservesKernel.iso (Scheme.Modules.pullback U.ι) (sectionCutHom N A s))
  exact not_subsingleton_iff_nontrivial.mpr hx
    (subsingleton_stalk_of_isZero_restrict
      (hzero_pull.of_iso ((restrictFunctorIsoPullback U.ι).app _)) hxU)

/-- The cokernel of `sectionCutHom N A s` is supported in
`supportSet N \ A.obj.nonvanishingLocus s`. -/
theorem supportSet_cokernel_sectionCutHom_subset {X : Scheme.{u}} (N : X.Modules)
    [N.IsQuasicoherent] (A : InvertibleSheaf X) (s : Γ(A.obj, ⊤)) :
    supportSet (cokernel (sectionCutHom N A s)) ⊆
      supportSet N \ (A.obj.nonvanishingLocus s : Set X) := by
  intro x hx
  refine ⟨supportSet_subset_of_epi (cokernel.π (sectionCutHom N A s)) hx, fun hxU ↦ ?_⟩
  let U : X.Opens := A.obj.nonvanishingLocus s
  have _ : IsIso ((Scheme.Modules.pullback U.ι).map (sectionCutHom N A s)) :=
    isIso_pullback_sectionCutHom N A s
  have hzero_pull : IsZero ((Scheme.Modules.pullback U.ι).obj (cokernel (sectionCutHom N A s))) :=
    (Limits.isZero_cokernel_of_epi _).of_iso
      (PreservesCokernel.iso (Scheme.Modules.pullback U.ι) (sectionCutHom N A s))
  exact not_subsingleton_iff_nontrivial.mpr hx
    (subsingleton_stalk_of_isZero_restrict
      (hzero_pull.of_iso ((restrictFunctorIsoPullback U.ι).app _)) hxU)

variable (k)

/-- The Snapper iterated difference operator `Δ_{L₁, …, Lᵣ}(M)`, defined recursively by
`Δ_{[]}(M) = χ(X, M)` and `Δ_{L :: Ls}(M) = Δ_{Ls}(M) - Δ_{Ls}(M ⊗ L^∨)`. -/
def snapperDiff {X : Scheme.{u}} [X.Over (Spec (.of k))] :
    List (InvertibleSheaf X) → X.Modules → ℤ
  | [], M => sheafChi k M
  | L :: Ls, M => snapperDiff Ls M - snapperDiff Ls (M ⊗ L.dual.obj)

/-- Definitional equation of `snapperDiff` on the empty list. -/
@[simp]
theorem snapperDiff_nil {X : Scheme.{u}} [X.Over (Spec (.of k))] (M : X.Modules) :
    snapperDiff k [] M = sheafChi k M := by rfl

/-- Definitional equation of `snapperDiff` on a cons list. -/
@[simp]
theorem snapperDiff_cons {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : InvertibleSheaf X) (Ls : List (InvertibleSheaf X)) (M : X.Modules) :
    snapperDiff k (L :: Ls) M = snapperDiff k Ls M - snapperDiff k Ls (M ⊗ L.dual.obj) := by
  rfl

/-- `snapperDiff` is invariant under isomorphisms of the module. -/
theorem snapperDiff_congr {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (Ls : List (InvertibleSheaf X)) {M N : X.Modules} (e : M ≅ N) :
    snapperDiff k Ls M = snapperDiff k Ls N := by
  induction Ls generalizing M N with
  | nil => exact sheafChi_congr k e
  | cons L Ls ih =>
    simp only [snapperDiff_cons]; rw [ih e, ih (whiskerRightIso e L.dual.obj)]

/-- `snapperDiff` is invariant under replacing each line bundle by an isomorphic one. -/
theorem snapperDiff_congr_list {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {Ls₁ Ls₂ : List (InvertibleSheaf X)}
    (h : List.Forall₂
      (fun L₁ L₂ ↦ LineBundleClass.mk L₁ = LineBundleClass.mk L₂) Ls₁ Ls₂)
    (M : X.Modules) :
    snapperDiff k Ls₁ M = snapperDiff k Ls₂ M := by
  induction h generalizing M with
  | nil => rfl
  | @cons L₁ L₂ Ls₁ Ls₂ hL hLs ih =>
    simp only [snapperDiff_cons]
    let eDual : L₁.dual.obj ≅ L₂.dual.obj :=
      isoOfMkEq (by rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, hL])
    rw [ih M, ih (M ⊗ L₁.dual.obj), snapperDiff_congr k Ls₂ (whiskerLeftIso M eDual)]

private theorem snapperDiff_congr_head {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {L₁ L₂ : InvertibleSheaf X} (hL : LineBundleClass.mk L₁ = LineBundleClass.mk L₂)
    (Ls : List (InvertibleSheaf X)) (M : X.Modules) :
    snapperDiff k (L₁ :: Ls) M = snapperDiff k (L₂ :: Ls) M :=
  snapperDiff_congr_list k (List.Forall₂.cons hL (by
    clear hL; induction Ls with | nil => exact .nil | cons _ _ ih => exact .cons rfl ih)) M

/-- `snapperDiff` vanishes on a zero module. -/
theorem snapperDiff_zero {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (Ls : List (InvertibleSheaf X)) {M : X.Modules} (hM : IsZero M) :
    snapperDiff k Ls M = 0 := by
  induction Ls generalizing M with
  | nil => exact sheafChi_zero k hM
  | cons L Ls ih =>
    simp only [snapperDiff_cons]
    have hML : IsZero (M ⊗ L.dual.obj) := (tensorRight L.dual.obj).map_isZero hM
    rw [ih hM, ih hML, sub_zero]

/-- Swapping two adjacent invertible sheaves in `snapperDiff` leaves the value unchanged. -/
theorem snapperDiff_swap {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L₁ L₂ : InvertibleSheaf X) (Ls : List (InvertibleSheaf X)) (M : X.Modules) :
    snapperDiff k (L₁ :: L₂ :: Ls) M = snapperDiff k (L₂ :: L₁ :: Ls) M := by
  simp only [snapperDiff_cons]
  have h := snapperDiff_congr k Ls (isoTensorSwapRight M L₁.dual.obj L₂.dual.obj); omega

/-- `snapperDiff` is symmetric under arbitrary permutations of its list of line bundles. -/
theorem snapperDiff_perm {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {Ls₁ Ls₂ : List (InvertibleSheaf X)} (h : Ls₁.Perm Ls₂) (M : X.Modules) :
    snapperDiff k Ls₁ M = snapperDiff k Ls₂ M := by
  induction h generalizing M with
  | nil => rfl
  | cons L _ ih => simp only [snapperDiff_cons]; rw [ih M, ih (M ⊗ L.dual.obj)]
  | swap L₂ L₁ Ls => exact snapperDiff_swap k L₁ L₂ Ls M
  | trans _ _ ih₁ ih₂ => exact (ih₁ M).trans (ih₂ M)

/-- Additivity of `snapperDiff` on a short exact sequence of coherent sheaves. -/
theorem snapperDiff_shortExact {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (H : InvertibleSheaf X) (hH : H.IsAmple)
    (Ls : List (InvertibleSheaf X)) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent] :
    snapperDiff k Ls S.X₂ = snapperDiff k Ls S.X₁ + snapperDiff k Ls S.X₃ := by
  induction Ls generalizing S with
  | nil => exact sheafChi_shortExact k H hH hS
  | cons L Ls ih =>
    simp only [snapperDiff_cons]
    have _ : L.dual.obj.IsLocallyFree := isLocallyFree_invertibleObj L.dual
    have _ : L.dual.obj.IsFiniteType := isFiniteType_invertibleObj L.dual
    let SL := S.map (tensorRight L.dual.obj)
    have hSL : SL.ShortExact := shortExact_map_tensorRight L.dual.obj hS
    have _ : SL.X₁.IsCoherent := isCoherent_tensor_invertible S.X₁ L.dual
    have _ : SL.X₂.IsCoherent := isCoherent_tensor_invertible S.X₂ L.dual
    have _ : SL.X₃.IsCoherent := isCoherent_tensor_invertible S.X₃ L.dual
    have h1 := ih hS
    have h2 := ih hSL
    change snapperDiff k Ls (S.X₂ ⊗ L.dual.obj) =
      snapperDiff k Ls (S.X₁ ⊗ L.dual.obj) + snapperDiff k Ls (S.X₃ ⊗ L.dual.obj) at h2; omega

/-- For any morphism `φ : M ⟶ N` of coherent sheaves,
`Δ_{Ls}(N) - Δ_{Ls}(M) = Δ_{Ls}(cokernel φ) - Δ_{Ls}(kernel φ)`. -/
theorem snapperDiff_sub_eq_cokernel_sub_kernel {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (H : InvertibleSheaf X) (hH : H.IsAmple)
    (Ls : List (InvertibleSheaf X)) {M N : X.Modules} [M.IsCoherent] [N.IsCoherent]
    (φ : M ⟶ N) :
    snapperDiff k Ls N - snapperDiff k Ls M =
      snapperDiff k Ls (cokernel φ) - snapperDiff k Ls (kernel φ) := by
  have h₁ := snapperDiff_shortExact k H hH Ls (shortExact_kernelImageShortComplex φ)
  have h₂ := snapperDiff_shortExact k H hH Ls (shortExact_imageCokernelShortComplex φ)
  dsimp only [kernelImageShortComplex, imageCokernelShortComplex] at h₁ h₂; omega

/-- Pushforward along a closed immersion intertwines `snapperDiff` with pullback of line bundles. -/
theorem snapperDiff_pushforward_closedImmersion {Z X : Scheme.{u}}
    [Scheme.Over Z (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (Ls : List (InvertibleSheaf X)) (G : Z.Modules) :
    snapperDiff k Ls ((pushforward i).obj G) =
      snapperDiff k (Ls.map (InvertibleSheaf.pullback i).obj) G := by
  induction Ls generalizing G with
  | nil => exact sheafChi_pushforward_closedImmersion k i G
  | cons L Ls ih =>
    simp only [List.map_cons, snapperDiff_cons]
    let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L.dual
    let LZ : InvertibleSheaf Z := (InvertibleSheaf.pullback i).obj L
    have hpullE : ((FiniteLocallyFreeSheaf.pullback i).obj E).obj =
        ((InvertibleSheaf.pullback i).obj L.dual).obj :=
      (FiniteLocallyFreeSheaf.pullback_obj_obj i E).trans
        (InvertibleSheaf.pullback_obj_obj i L.dual).symm
    have hdual_mk : LineBundleClass.mk ((InvertibleSheaf.pullback i).obj L.dual) =
        LineBundleClass.mk LZ.dual := by
      have h1 := LineBundleClass.pullback_inv i (LineBundleClass.mk L)
      simpa only [LineBundleClass.inv_mk, LineBundleClass.pullback_mk, LZ] using h1
    let eProj : (pushforward i).obj G ⊗ L.dual.obj ≅
        (pushforward i).obj (G ⊗ LZ.dual.obj) :=
      (β_ ((pushforward i).obj G) L.dual.obj) ≪≫
        (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i E).app G ≪≫
        (pushforward i).mapIso
          (whiskerRightIso (eqToIso hpullE ≪≫ isoOfMkEq hdual_mk) G ≪≫ (β_ LZ.dual.obj G))
    rw [ih G, snapperDiff_congr k Ls eProj, ih (G ⊗ LZ.dual.obj)]

/-- Telescoping identity for `snapperDiff`:
`Δ_{L :: Ls}(M) = Δ_{(L ⊗ B) :: Ls}(M ⊗ B) - Δ_{B :: Ls}(M ⊗ B)`. -/
theorem snapperDiff_telescope {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L B : InvertibleSheaf X) (Ls : List (InvertibleSheaf X)) (M : X.Modules) :
    snapperDiff k (L :: Ls) M =
      snapperDiff k ((L.tensorProduct B) :: Ls) (M ⊗ B.obj) -
        snapperDiff k (B :: Ls) (M ⊗ B.obj) := by
  simp only [snapperDiff_cons]
  have h1 := snapperDiff_congr k Ls (isoTensorRightCancel M B)
  let e2 : (M ⊗ B.obj) ⊗ (L.tensorProduct B).dual.obj ≅ M ⊗ L.dual.obj :=
    whiskerLeftIso (M ⊗ B.obj) (isoTensorProductDualObj L B) ≪≫
      (α_ (M ⊗ B.obj) B.dual.obj L.dual.obj).symm ≪≫
      whiskerRightIso (isoTensorRightCancel M B) L.dual.obj
  have h2 := snapperDiff_congr k Ls e2; omega

private lemma withBot_lt_of_lt_succ {a b : WithBot ℕ∞} {n : ℕ}
    (hba : b < a) (han : a < ((n + 1 : ℕ) : WithBot ℕ∞)) :
    b < (n : WithBot ℕ∞) := by
  cases a with
  | bot => exact (not_lt_bot hba).elim
  | coe a' =>
    cases a' with
    | top => exact (not_le_of_gt han (WithBot.coe_le_coe.mpr le_top)).elim
    | coe m =>
      have hm : m < n + 1 := by exact_mod_cast han
      exact lt_of_lt_of_le hba (by exact_mod_cast Nat.le_of_lt_succ hm)

/-- **Snapper Vanishing Theorem**: on a proper scheme `X` over an infinite field `k` carrying an
ample invertible sheaf `H`, `Δ_{L₁, …, Lᵣ}(M) = 0` whenever `M` is coherent and
`supportDim M < r`. -/
theorem snapperDiff_eq_zero_of_supportDim_lt [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (Ls : List (InvertibleSheaf X)) (M : X.Modules) [M.IsCoherent]
    (hdim : supportDim M < (Ls.length : WithBot ℕ∞)) :
    snapperDiff k Ls M = 0 := by
  classical
  have _ : CompactSpace X := (InvertibleSheaf.isAmple_iff.mp hH).compactSpace
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  induction Ls generalizing M with
  | nil =>
    have h0 : supportDim M < 0 := by simpa using hdim
    exact snapperDiff_zero k [] (isZero_of_supportSet_eq_empty
      (supportSet_eq_empty_of_supportDim_lt_zero h0))
  | cons L Ls ih =>
    have hstep : ∀ (A : InvertibleSheaf X), A.IsGloballyGenerated →
        ∀ (N : X.Modules) [N.IsCoherent],
          supportDim N < ((Ls.length + 1 : ℕ) : WithBot ℕ∞) →
            snapperDiff k (A :: Ls) N = 0 := by
      intro A hA N _ hNdim
      by_cases hEmpty : supportSet N = ∅
      · exact snapperDiff_zero k (A :: Ls) (isZero_of_supportSet_eq_empty hEmpty)
      · have hNe : (supportSet N).Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
        have hClosed : IsClosed (supportSet N) := isClosed_supportSet N
        let _ : Nonempty (supportSet N) := hNe.to_subtype
        let _ : NoetherianSpace (supportSet N) := inferInstance
        let 𝒞 : Finset (Set (supportSet N)) :=
          (NoetherianSpace.finite_irreducibleComponents (α := supportSet N)).toFinset
        let genPt : Set (supportSet N) → X := fun C ↦
          if hC : C ∈ irreducibleComponents (supportSet N) then
            (hC.1.image Subtype.val continuous_subtype_val.continuousOn).genericPoint
          else hNe.some
        obtain ⟨s, hs⟩ :=
          exists_section_forall_mem_nonvanishingLocus (k := k) A hA (𝒞.image genPt)
        let U : X.Opens := A.obj.nonvanishingLocus s
        have hDense : Dense ((Subtype.val : supportSet N → X) ⁻¹' (U : Set X)) := by
          rw [dense_iff_inter_open]
          intro V hVopen ⟨y, hyV⟩
          let C := irreducibleComponent y
          have hCmem : C ∈ irreducibleComponents (supportSet N) :=
            irreducibleComponent_mem_irreducibleComponents y
          have hCclosed : IsClosed (Subtype.val '' C) :=
            hClosed.isClosedEmbedding_subtypeVal.isClosedMap C
              (isClosed_of_mem_irreducibleComponents C hCmem)
          have hCirred : IsIrreducible (Subtype.val '' C) :=
            hCmem.1.image Subtype.val continuous_subtype_val.continuousOn
          let η : X := hCirred.genericPoint
          have hη_mem : η ∈ Subtype.val '' C := by
            rw [← hCirred.closure_genericPoint hCclosed]; exact subset_closure (Set.mem_singleton η)
          obtain ⟨η', _, hη'val⟩ := hη_mem
          have hηU : η ∈ U := by
            have hη_eq : genPt C = η := by simp [genPt, hCmem, η]
            rw [← hη_eq]; exact hs (genPt C) (Finset.mem_image_of_mem genPt
              ((Set.Finite.mem_toFinset _).mpr hCmem))
          have hη'V : η' ∈ V := by
            have hy_cl : y.1 ∈ closure ({η} : Set X) := by
              rw [hCirred.closure_genericPoint hCclosed]; exact ⟨y, mem_irreducibleComponent, rfl⟩
            obtain ⟨W, hWopen, hWV⟩ := isOpen_induced_iff.mp hVopen
            have hyW : y.1 ∈ W := by
              have hy' : y ∈ Subtype.val ⁻¹' W := by rwa [hWV]
              exact hy'
            obtain ⟨z, hzW, hz_eq⟩ := mem_closure_iff.mp hy_cl W hWopen hyW
            have hηW : η ∈ W := Set.mem_singleton_iff.mp hz_eq ▸ hzW
            have hmem : η' ∈ Subtype.val ⁻¹' W := by change η'.1 ∈ W; rwa [hη'val]
            rwa [hWV] at hmem
          exact ⟨η', hη'V, by change η'.1 ∈ (U : Set X); rwa [hη'val]⟩
        have hNneTop : topologicalKrullDim (supportSet N) ≠ ⊤ := by
          intro htop
          rw [supportDim, htop] at hNdim; exact not_le_of_gt hNdim (WithBot.coe_le_coe.mpr le_top)
        have hComplLt : topologicalKrullDim ↥(((Subtype.val : supportSet N → X) ⁻¹'
            (U : Set X))ᶜ) < topologicalKrullDim (supportSet N) :=
          (U.isOpen.preimage continuous_subtype_val).topologicalKrullDim_compl_lt hDense hNneTop
        have hSdiffLt : topologicalKrullDim ↥(supportSet N \ (U : Set X)) < supportDim N := by
          have he := (Topology.IsEmbedding.subtypeVal
            (p := (· ∈ supportSet N))).topologicalKrullDim_preimage ((U : Set X)ᶜ)
          rw [Subtype.range_val, ← Set.sdiff_eq_compl_inter] at he; exact he ▸ hComplLt
        let ψ := sectionCutHom N A s
        have _ : (N ⊗ A.dual.obj).IsCoherent := isCoherent_tensor_invertible N A.dual
        have hKdim : supportDim (kernel ψ) < (Ls.length : WithBot ℕ∞) :=
          withBot_lt_of_lt_succ (lt_of_le_of_lt
            ((Topology.IsEmbedding.inclusion
              (supportSet_kernel_sectionCutHom_subset N A s)).isInducing.topologicalKrullDim_le)
            hSdiffLt) hNdim
        have hCdim : supportDim (cokernel ψ) < (Ls.length : WithBot ℕ∞) :=
          withBot_lt_of_lt_succ (lt_of_le_of_lt
            ((Topology.IsEmbedding.inclusion
              (supportSet_cokernel_sectionCutHom_subset N A s)).isInducing.topologicalKrullDim_le)
            hSdiffLt) hNdim
        rw [snapperDiff_cons, snapperDiff_sub_eq_cokernel_sub_kernel k H hH Ls ψ,
          ih (cokernel ψ) hCdim, ih (kernel ψ) hKdim, sub_zero]
    have ha : (LineBundleClass.mk H).IsAmple := InvertibleSheaf.isAmple_iff.mp hH
    obtain ⟨N₁, _, hgen₁⟩ :=
      ha.exists_forall_ge_isGloballyGenerated (InvertibleSheaf.trivial X)
    obtain ⟨N₂, _, hgen₂⟩ := ha.exists_forall_ge_isGloballyGenerated L
    let m : ℕ := max N₁ N₂
    let B : InvertibleSheaf X := H.npow m
    have hBgg : B.IsGloballyGenerated :=
      (hgen₁ m (le_max_left _ _) B
        (by rw [LineBundleClass.mk_trivial, mul_one, InvertibleSheaf.mk_npow])).1
    have hLBgg : (L.tensorProduct B).IsGloballyGenerated :=
      (hgen₂ m (le_max_right _ _) (L.tensorProduct B)
        (by rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, mul_comm])).1
    have _ : (M ⊗ B.obj).IsCoherent := isCoherent_tensor_invertible M B
    have hMBdim : supportDim (M ⊗ B.obj) < ((Ls.length + 1 : ℕ) : WithBot ℕ∞) := by
      rw [supportDim_tensor_invertible]; simpa using hdim
    rw [snapperDiff_telescope k L B Ls M, hstep (L.tensorProduct B) hLBgg (M ⊗ B.obj) hMBdim,
      hstep B hBgg (M ⊗ B.obj) hMBdim, sub_zero]

end PrimeAvoidanceAndSnapper

/-! ### 4. Multilinearity and the Snapper–Kleiman Hilbert Polynomial -/

section MultilinearityAndHilbertPoly

variable (k : Type u) [Field k]

/-- Twisting `M` on the right by `B.dual` does not change `Δ_{Ls}(M)` when
`supportDim M ≤ Ls.length`. -/
theorem snapperDiff_dual_right_eq_of_supportDim_le [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (Ls : List (InvertibleSheaf X)) (M : X.Modules) [M.IsCoherent]
    (hdim : supportDim M ≤ (Ls.length : WithBot ℕ∞)) (B : InvertibleSheaf X) :
    snapperDiff k Ls (M ⊗ B.dual.obj) = snapperDiff k Ls M := by
  have hlt : supportDim M < ((B :: Ls).length : WithBot ℕ∞) :=
    lt_of_le_of_lt hdim (by simp only [List.length_cons]; exact_mod_cast Nat.lt_succ_self Ls.length)
  have h0 := snapperDiff_eq_zero_of_supportDim_lt k H hH (B :: Ls) M hlt
  rw [snapperDiff_cons] at h0; omega

/-- Twisting `M` on the right by `B` does not change `Δ_{Ls}(M)` when
`supportDim M ≤ Ls.length`. -/
theorem snapperDiff_tensor_right_eq_of_supportDim_le [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (Ls : List (InvertibleSheaf X)) (M : X.Modules) [M.IsCoherent]
    (hdim : supportDim M ≤ (Ls.length : WithBot ℕ∞)) (B : InvertibleSheaf X) :
    snapperDiff k Ls (M ⊗ B.obj) = snapperDiff k Ls M := by
  have h := snapperDiff_dual_right_eq_of_supportDim_le k H hH Ls M hdim B.dual
  rwa [snapperDiff_congr k Ls (whiskerLeftIso M (isoDoubleDualObj B))] at h

/-- `snapperDiff` vanishes when its leading line bundle is trivial. -/
theorem snapperDiff_trivial_left {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (Ls : List (InvertibleSheaf X)) (M : X.Modules) :
    snapperDiff k (InvertibleSheaf.trivial X :: Ls) M = 0 := by
  rw [snapperDiff_cons, snapperDiff_congr k Ls
    (whiskerLeftIso M (isoTrivialDualObj X) ≪≫ (ρ_ M)), sub_self]

/-- **Multilinearity of `snapperDiff` at top dimension**: when `supportDim M ≤ Ls.length + 1`,
`Δ_{(L₁ ⊗ L₂) :: Ls}(M) = Δ_{L₁ :: Ls}(M) + Δ_{L₂ :: Ls}(M)`. -/
theorem snapperDiff_tensor_left [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (L₁ L₂ : InvertibleSheaf X) (Ls : List (InvertibleSheaf X))
    (M : X.Modules) [M.IsCoherent]
    (hdim : supportDim M ≤ ((Ls.length + 1 : ℕ) : WithBot ℕ∞)) :
    snapperDiff k ((L₁.tensorProduct L₂) :: Ls) M =
      snapperDiff k (L₁ :: Ls) M + snapperDiff k (L₂ :: Ls) M := by
  have htel := snapperDiff_telescope k L₁ L₂ Ls M
  have h1 := snapperDiff_tensor_right_eq_of_supportDim_le k H hH
    ((L₁.tensorProduct L₂) :: Ls) M (by simpa using hdim) L₂
  have h2 := snapperDiff_tensor_right_eq_of_supportDim_le k H hH
    (L₂ :: Ls) M (by simpa using hdim) L₂; omega

/-- Taking the dual of the leading line bundle negates `snapperDiff` at top dimension. -/
theorem snapperDiff_dual_left [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (L : InvertibleSheaf X) (Ls : List (InvertibleSheaf X))
    (M : X.Modules) [M.IsCoherent]
    (hdim : supportDim M ≤ ((Ls.length + 1 : ℕ) : WithBot ℕ∞)) :
    snapperDiff k (L.dual :: Ls) M = - snapperDiff k (L :: Ls) M := by
  have h := snapperDiff_tensor_left k H hH L L.dual Ls M hdim
  have htriv : snapperDiff k ((L.tensorProduct L.dual) :: Ls) M = 0 := by
    have hmk : LineBundleClass.mk (L.tensorProduct L.dual) =
        LineBundleClass.mk (InvertibleSheaf.trivial X) := by
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_cancel,
        LineBundleClass.mk_trivial]
    rw [snapperDiff_congr_head k hmk Ls M, snapperDiff_trivial_left]
  omega

/-- Replacing the leading line bundle by `L.npow m` multiplies `snapperDiff` by `m`. -/
theorem snapperDiff_npow_left [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (L : InvertibleSheaf X) (m : ℕ) (Ls : List (InvertibleSheaf X))
    (M : X.Modules) [M.IsCoherent]
    (hdim : supportDim M ≤ ((Ls.length + 1 : ℕ) : WithBot ℕ∞)) :
    snapperDiff k ((L.npow m) :: Ls) M = (m : ℤ) * snapperDiff k (L :: Ls) M := by
  induction m with
  | zero =>
    have hmk : LineBundleClass.mk (L.npow 0) = LineBundleClass.mk (InvertibleSheaf.trivial X) :=
      by rw [InvertibleSheaf.mk_npow, pow_zero, LineBundleClass.mk_trivial]
    rw [snapperDiff_congr_head k hmk Ls M, snapperDiff_trivial_left]; simp
  | succ m ih =>
    have hmk : LineBundleClass.mk (L.npow (m + 1)) =
        LineBundleClass.mk ((L.npow m).tensorProduct L) := by
      rw [InvertibleSheaf.mk_npow, LineBundleClass.mk_tensorProduct,
        InvertibleSheaf.mk_npow, pow_succ]
    rw [snapperDiff_congr_head k hmk Ls M,
      snapperDiff_tensor_left k H hH (L.npow m) L Ls M hdim, ih]
    push_cast; ring

/-- Replacing the leading line bundle by `L.zpow m` multiplies `snapperDiff` by `m`. -/
theorem snapperDiff_zpow_left [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (L : InvertibleSheaf X) (m : ℤ) (Ls : List (InvertibleSheaf X))
    (M : X.Modules) [M.IsCoherent]
    (hdim : supportDim M ≤ ((Ls.length + 1 : ℕ) : WithBot ℕ∞)) :
    snapperDiff k ((L.zpow m) :: Ls) M = m * snapperDiff k (L :: Ls) M := by
  cases m with
  | ofNat n =>
    have hmk : LineBundleClass.mk (L.zpow (Int.ofNat n)) = LineBundleClass.mk (L.npow n) := by
      rw [InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_npow, Int.ofNat_eq_natCast, zpow_natCast]
    rw [snapperDiff_congr_head k hmk Ls M]; exact snapperDiff_npow_left k H hH L n Ls M hdim
  | negSucc n =>
    have hmk : LineBundleClass.mk (L.zpow (Int.negSucc n)) =
        LineBundleClass.mk (L.npow (n + 1)).dual := by
      rw [InvertibleSheaf.mk_zpow, ← LineBundleClass.inv_mk,
        InvertibleSheaf.mk_npow, zpow_negSucc]
    rw [snapperDiff_congr_head k hmk Ls M,
      snapperDiff_dual_left k H hH (L.npow (n + 1)) Ls M hdim,
      snapperDiff_npow_left k H hH L (n + 1) Ls M hdim, Int.negSucc_eq]
    push_cast; ring

/-- The ascending binomial polynomial `t(t+1)⋯(t+j-1) / j!` in `ℚ[t]`, satisfying
`ascBinom (j+1) (t) - ascBinom (j+1) (t-1) = ascBinom j (t)`. -/
def ascBinom : ℕ → Polynomial ℚ
  | 0 => 1
  | j + 1 => ascBinom j * (Polynomial.X + Polynomial.C (j : ℚ)) *
      Polynomial.C (((j + 1 : ℕ) : ℚ)⁻¹)

/-- Evaluation of `ascBinom 0` is `1`. -/
@[simp]
theorem ascBinom_zero : ascBinom 0 = 1 := by rfl

/-- Recursive formula for `ascBinom (j + 1)`. -/
theorem ascBinom_succ (j : ℕ) :
    ascBinom (j + 1) = ascBinom j * (Polynomial.X + Polynomial.C (j : ℚ)) *
      Polynomial.C (((j + 1 : ℕ) : ℚ)⁻¹) := by rfl

/-- `ascBinom 0` evaluates to `1` at `0`, while `ascBinom (j + 1)` evaluates to `0` at `0`. -/
theorem ascBinom_eval_zero (j : ℕ) :
    (ascBinom j).eval 0 = if j = 0 then 1 else 0 := by
  induction j with
  | zero => simp [ascBinom_zero]
  | succ j ih =>
    rw [ascBinom_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add, Nat.succ_ne_zero, ↓reduceIte]
    cases j with
    | zero => simp
    | succ j' => rw [ih]; simp

/-- Backward-difference identity for `ascBinom`:
`(ascBinom (j + 1)).eval t - (ascBinom (j + 1)).eval (t - 1) = (ascBinom j).eval t`. -/
theorem ascBinom_eval_sub_one (j : ℕ) (t : ℚ) :
    (ascBinom (j + 1)).eval t - (ascBinom (j + 1)).eval (t - 1) = (ascBinom j).eval t := by
  induction j with
  | zero => simp [ascBinom_succ, ascBinom_zero]
  | succ j ih =>
    have hne : ((j + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [ascBinom_succ (j + 1)]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hprev : (ascBinom (j + 1)).eval (t - 1) =
        (ascBinom (j + 1)).eval t - (ascBinom j).eval t := by linarith
    have hmul : (ascBinom (j + 1)).eval t * ((j + 1 : ℕ) : ℚ) =
        (ascBinom j).eval t * (t + (j : ℚ)) := by
      rw [ascBinom_succ j]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hne1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hne1]
    rw [hprev]
    field_simp [hne]
    push_cast at hmul ⊢
    nlinarith [hmul]

/-- Degree and leading coefficient of `ascBinom j`. -/
theorem ascBinom_natDegree_and_coeff (j : ℕ) :
    (ascBinom j).natDegree = j ∧ (ascBinom j).coeff j = ((j.factorial : ℕ) : ℚ)⁻¹ := by
  induction j with
  | zero => simp [ascBinom_zero]
  | succ j ih =>
    obtain ⟨hdeg, hcoeff⟩ := ih
    rw [ascBinom_succ]
    have hne_c : (((j + 1 : ℕ) : ℚ)⁻¹) ≠ 0 := by positivity
    have hne_p : ascBinom j ≠ 0 := by
      intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff
      exact (by positivity : (((j.factorial : ℕ) : ℚ)⁻¹) ≠ 0) hcoeff.symm
    have hXne : Polynomial.X + Polynomial.C (j : ℚ) ≠ 0 := Polynomial.X_add_C_ne_zero (j : ℚ)
    have hdeg1 : (ascBinom j * (Polynomial.X + Polynomial.C (j : ℚ))).natDegree = j + 1 := by
      rw [Polynomial.natDegree_mul hne_p hXne, hdeg, Polynomial.natDegree_X_add_C]
    have hdeg2 : (ascBinom j * (Polynomial.X + Polynomial.C (j : ℚ)) *
        Polynomial.C (((j + 1 : ℕ) : ℚ)⁻¹)).natDegree = j + 1 := by
      rw [Polynomial.natDegree_mul (mul_ne_zero hne_p hXne) (Polynomial.C_ne_zero.mpr hne_c),
        hdeg1, Polynomial.natDegree_C, add_zero]
    refine ⟨hdeg2, ?_⟩
    have hcoeff1 : (ascBinom j * (Polynomial.X + Polynomial.C (j : ℚ))).coeff (j + 1) =
        ((j.factorial : ℕ) : ℚ)⁻¹ := by
      rw [← hdeg1, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_X_add_C, mul_one, ← Polynomial.coeff_natDegree, hdeg, hcoeff]
    rw [Polynomial.coeff_mul_C, hcoeff1, Nat.factorial_succ, ← mul_inv]
    congr 1; push_cast; ring

/-- The degree of `ascBinom j` is `j`. -/
theorem ascBinom_natDegree (j : ℕ) : (ascBinom j).natDegree = j :=
  (ascBinom_natDegree_and_coeff j).1

/-- The `j`-th coefficient of `ascBinom j` is `(j!)⁻¹`. -/
theorem ascBinom_coeff_self (j : ℕ) : (ascBinom j).coeff j = ((j.factorial : ℕ) : ℚ)⁻¹ :=
  (ascBinom_natDegree_and_coeff j).2

/-- The Snapper–Kleiman Hilbert polynomial of `M` with respect to `L` up to degree `d`. -/
def hilbertPoly {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (d : ℕ) (M : X.Modules) (L : InvertibleSheaf X) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((snapperDiff k (List.replicate j L) M : ℤ) : ℚ) * ascBinom j

/-- The Hilbert polynomial `hilbertPoly k d M L` has degree at most `d`. -/
theorem hilbertPoly_natDegree_le {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (d : ℕ) (M : X.Modules) (L : InvertibleSheaf X) :
    (hilbertPoly k d M L).natDegree ≤ d := by
  unfold hilbertPoly
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun j hj ↦ ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by rw [ascBinom_natDegree]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- The degree-`d` coefficient of `hilbertPoly k d M L` is `Δ_{L, …, L}(M) / d!`. -/
theorem hilbertPoly_coeff_top {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (d : ℕ) (M : X.Modules) (L : InvertibleSheaf X) :
    (hilbertPoly k d M L).coeff d =
      ((snapperDiff k (List.replicate d L) M : ℤ) : ℚ) / (d.factorial : ℚ) := by
  unfold hilbertPoly
  have hsum : (∑ j ∈ Finset.range (d + 1),
      Polynomial.C ((snapperDiff k (List.replicate j L) M : ℤ) : ℚ) * ascBinom j).coeff d =
      ∑ j ∈ Finset.range (d + 1),
        (Polynomial.C ((snapperDiff k (List.replicate j L) M : ℤ) : ℚ) * ascBinom j).coeff d :=
    map_sum (Polynomial.lcoeff ℚ d) _ _
  rw [hsum, Finset.sum_eq_single d]
  · rw [Polynomial.coeff_C_mul, ascBinom_coeff_self, div_eq_mul_inv]
  · intro j hj hne
    have hlt : j < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [ascBinom_natDegree]; exact hlt), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

/-- **Snapper–Kleiman Hilbert Polynomial Theorem**: on a proper scheme `X` over an infinite
field `k` carrying an ample invertible sheaf `H`, for every coherent `M` with `supportDim M ≤ d`,
every invertible sheaf `L`, and every integer `t : ℤ`,
`(hilbertPoly k d M L).eval (t : ℚ) = χ(X, M ⊗ L^{⊗ t})`. -/
theorem hilbertPoly_eval_int [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    (d : ℕ) (M : X.Modules) [M.IsCoherent]
    (hdim : supportDim M ≤ (d : WithBot ℕ∞)) (L : InvertibleSheaf X) (t : ℤ) :
    (hilbertPoly k d M L).eval (t : ℚ) =
      ((sheafChi k (M ⊗ (L.zpow t).obj) : ℤ) : ℚ) := by
  have hshift (r : ℕ) (m : ℤ) :
      snapperDiff k (List.replicate r L) (M ⊗ (L.zpow m).obj) -
        snapperDiff k (List.replicate r L) (M ⊗ (L.zpow (m - 1)).obj) =
      snapperDiff k (List.replicate (r + 1) L) (M ⊗ (L.zpow m).obj) := by
    rw [List.replicate_succ, snapperDiff_cons]
    have hmk : LineBundleClass.mk (L.zpow (m - 1)) =
        LineBundleClass.mk ((L.zpow m).tensorProduct L.dual) := by
      rw [InvertibleSheaf.mk_zpow, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow,
        ← LineBundleClass.inv_mk, zpow_sub_one]
    let eM : M ⊗ (L.zpow (m - 1)).obj ≅ (M ⊗ (L.zpow m).obj) ⊗ L.dual.obj :=
      whiskerLeftIso M (isoOfMkEq hmk ≪≫ isoTensorProductObj (L.zpow m) L.dual) ≪≫
        (α_ M (L.zpow m).obj L.dual.obj).symm
    rw [snapperDiff_congr k (List.replicate r L) eM]
  have hkey : ∀ (s r : ℕ), r + s = d + 1 → ∀ m : ℤ,
      (∑ j ∈ Finset.range s,
        ((snapperDiff k (List.replicate (r + j) L) M : ℤ) : ℚ) * (ascBinom j).eval (m : ℚ)) =
      ((snapperDiff k (List.replicate r L) (M ⊗ (L.zpow m).obj) : ℤ) : ℚ) := by
    intro s
    induction s with
    | zero =>
      intro r hr m; simp only [Finset.range_zero, Finset.sum_empty]
      have _ : (M ⊗ (L.zpow m).obj).IsCoherent := isCoherent_tensor_invertible M (L.zpow m)
      have hlt : supportDim (M ⊗ (L.zpow m).obj) <
          ((List.replicate r L).length : WithBot ℕ∞) := by
        rw [supportDim_tensor_invertible, List.length_replicate]
        exact lt_of_le_of_lt hdim (by exact_mod_cast (by omega : d < r))
      rw [snapperDiff_eq_zero_of_supportDim_lt k H hH (List.replicate r L) _ hlt]; simp
    | succ s ih =>
      intro r hr m
      let F : ℤ → ℚ := fun x ↦
        (∑ j ∈ Finset.range (s + 1),
          ((snapperDiff k (List.replicate (r + j) L) M : ℤ) : ℚ) *
            (ascBinom j).eval (x : ℚ)) -
        ((snapperDiff k (List.replicate r L) (M ⊗ (L.zpow x).obj) : ℤ) : ℚ)
      suffices hF : ∀ x : ℤ, F x = 0 from sub_eq_zero.mp (hF m)
      have hF0 : F 0 = 0 := by
        dsimp only [F]
        rw [Int.cast_zero]
        have hsum0 : (∑ j ∈ Finset.range (s + 1),
            ((snapperDiff k (List.replicate (r + j) L) M : ℤ) : ℚ) * (ascBinom j).eval 0) =
            ((snapperDiff k (List.replicate r L) M : ℤ) : ℚ) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; simp [ascBinom_eval_zero, hj]
          · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos s))).elim
        let eM0 : M ⊗ (L.zpow 0).obj ≅ M :=
          whiskerLeftIso M (isoOfMkEq (by rw [InvertibleSheaf.mk_zpow, zpow_zero,
            LineBundleClass.mk_trivial]) ≪≫ InvertibleSheaf.trivialObjIsoUnit X) ≪≫ (ρ_ M)
        rw [hsum0, snapperDiff_congr k (List.replicate r L) eM0, sub_self]
      have hFstep : ∀ x : ℤ, F x = F (x - 1) := by
        intro x
        have hdiff_sum :
            (∑ j ∈ Finset.range (s + 1),
              ((snapperDiff k (List.replicate (r + j) L) M : ℤ) : ℚ) *
                (ascBinom j).eval (x : ℚ)) -
            (∑ j ∈ Finset.range (s + 1),
              ((snapperDiff k (List.replicate (r + j) L) M : ℤ) : ℚ) *
                (ascBinom j).eval ((x - 1 : ℤ) : ℚ)) =
            ∑ j ∈ Finset.range s,
              ((snapperDiff k (List.replicate (r + 1 + j) L) M : ℤ) : ℚ) *
                (ascBinom j).eval (x : ℚ) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
          simp only [add_zero, ascBinom_zero, Polynomial.eval_one, mul_one, sub_self]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_sub, Int.cast_sub, Int.cast_one, ascBinom_eval_sub_one j (x : ℚ),
            show r + (j + 1) = r + 1 + j by omega]
        have hdiff_sn :
            ((snapperDiff k (List.replicate r L) (M ⊗ (L.zpow x).obj) : ℤ) : ℚ) -
            ((snapperDiff k (List.replicate r L) (M ⊗ (L.zpow (x - 1)).obj) : ℤ) : ℚ) =
            ((snapperDiff k (List.replicate (r + 1) L) (M ⊗ (L.zpow x).obj) : ℤ) : ℚ) := by
          exact_mod_cast hshift r x
        have hih := ih (r + 1) (by omega) x
        dsimp only [F]
        linarith
      intro x
      induction x using Int.induction_on with
      | zero => exact hF0
      | succ n ihn =>
        have hs := hFstep ((n : ℤ) + 1)
        rw [add_sub_cancel_right] at hs; exact hs.trans ihn
      | pred n ihn =>
        exact (hFstep (-(n : ℤ))).symm.trans ihn
  have h0 := hkey (d + 1) 0 (by omega) t
  unfold hilbertPoly
  have heval : (∑ j ∈ Finset.range (d + 1),
      Polynomial.C ((snapperDiff k (List.replicate j L) M : ℤ) : ℚ) *
        ascBinom j).eval (t : ℚ) =
      ∑ j ∈ Finset.range (d + 1),
        (Polynomial.C ((snapperDiff k (List.replicate j L) M : ℤ) : ℚ) *
          ascBinom j).eval (t : ℚ) :=
    map_sum (Polynomial.evalRingHom (t : ℚ)) _ _
  rw [heval]; simpa only [Polynomial.eval_mul, Polynomial.eval_C, zero_add, List.replicate_zero,
    snapperDiff_nil] using h0

end MultilinearityAndHilbertPoly

end AlgebraicGeometry

end
