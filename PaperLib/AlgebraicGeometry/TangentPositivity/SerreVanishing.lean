module

public import PaperLib.AlgebraicGeometry.Cohomology.Acyclicity
public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck

import PaperLib.AlgebraicGeometry.Modules.TwistedSection
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Restriction.Monoidal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Serre Theorem A, Finiteness, and Serre Vanishing (under standard Lean axioms)

This module proves Serre's Theorem A (asymptotic global generation), Serre's Finiteness Theorem,
and Serre's Vanishing Theorem for coherent sheaves on proper schemes over a Noetherian commutative
ring equipped with an ample invertible sheaf, entirely under standard Lean axioms.

## Main declarations

* `AlgebraicGeometry.exists_modTensorPowSection_eq`: Stacks Project Tag 01PW section extension
  from a nonvanishing locus `X_s` for an arbitrary quasi-coherent module on a quasi-compact
  quasi-separated scheme.
* `AlgebraicGeometry.serre_theoremA_projectiveSpace`: every coherent sheaf on `ℙ^r_R` (`R`
  Noetherian) is a quotient of a finite direct sum of twisting sheaves `𝒪(-k)`.
* `AlgebraicGeometry.serre_finiteness_projectiveSpace` and
  `AlgebraicGeometry.serre_vanishing_projectiveSpace`: Serre finiteness and Serre vanishing on
  `ℙ^{r+1}_R` over a Noetherian ring `R`.
* `AlgebraicGeometry.serre_finiteness_of_isAmple`,
  `AlgebraicGeometry.serre_vanishing_of_isAmple`,
  `AlgebraicGeometry.serre_theoremA_of_isAmple`, and
  `AlgebraicGeometry.hasQuasicoherentCohomologicalDim_of_isProper_of_isAmple`:
  the general proper + ample versions over any Noetherian commutative ring `R`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### 1. Pure-Tensor Section Calculus for Arbitrary `𝒪_X`-Modules -/

section ModTensorPow

variable {X : Scheme.{u}}

/-- Pure tensor of local sections `a ∈ Γ(A, U)` and `b ∈ Γ(B, U)` in `Γ(A ⊗ B, U)`. -/
def modTmul (A B : X.Modules) (U : X.Opens) (a : Γ(A, U)) (b : Γ(B, U)) : Γ(A ⊗ B, U) :=
  Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A B (a ⊗ₜ b)

private def modTmulBilin (A B : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.sectionsFunctor U).obj A) →ₗ[Γ(X, U)]
      ((Scheme.Modules.sectionsFunctor U).obj B) →ₗ[Γ(X, U)]
        ((Scheme.Modules.sectionsFunctor U).obj (A ⊗ B)) :=
  LinearMap.compr₂ (TensorProduct.mk Γ(X, U) _ _)
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A B).hom

private lemma map_modTmul (A B : X.Modules) {U V : X.Opens} (j : V ⟶ U)
    (a : Γ(A, U)) (b : Γ(B, U)) :
    (A ⊗ B).presheaf.map j.op (modTmul A B U a b) =
      modTmul A B V (A.presheaf.map j.op a) (B.presheaf.map j.op b) :=
  Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul A B j a b

private lemma modTmul_zero_right (A B : X.Modules) (U : X.Opens) (a : Γ(A, U)) :
    modTmul A B U a 0 = 0 :=
  map_zero (modTmulBilin A B U a)

private lemma modTmul_sub_right (A B : X.Modules) (U : X.Opens) (a : Γ(A, U))
    (b₁ b₂ : Γ(B, U)) :
    modTmul A B U a (b₁ - b₂) = modTmul A B U a b₁ - modTmul A B U a b₂ :=
  map_sub (modTmulBilin A B U a) b₁ b₂

private lemma modTmul_smul_left (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (a : Γ(A, U)) (b : Γ(B, U)) :
    modTmul A B U (r • a) b = r • modTmul A B U a b :=
  LinearMap.map_smul₂ (modTmulBilin A B U) r a b

private lemma modTmul_smul_right (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (a : Γ(A, U)) (b : Γ(B, U)) :
    modTmul A B U a (r • b) = r • modTmul A B U a b :=
  map_smul (modTmulBilin A B U a) r b

/-- Iterated left tensoring `L^{⊗ k} ⊗ M` for an invertible sheaf `L` and an arbitrary
`𝒪_X`-module `M`. -/
@[expose] def modTensorPow (L : InvertibleSheaf X) (M : X.Modules) : ℕ → X.Modules
  | 0 => M
  | k + 1 => L.obj ⊗ modTensorPow L M k

private lemma isQuasicoherent_invertibleObj (L : InvertibleSheaf X) :
    L.obj.IsQuasicoherent :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  inferInstance

private lemma isLocallyFree_invertibleObj (L : InvertibleSheaf X) :
    L.obj.IsLocallyFree :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsLocallyFree

private lemma isFiniteType_invertibleObj (L : InvertibleSheaf X) :
    L.obj.IsFiniteType :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

private lemma isFinitePresentation_invertibleObj (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation :=
  ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.2

private lemma isQuasicoherent_modTensorPow (L : InvertibleSheaf X) (M : X.Modules)
    [M.IsQuasicoherent] : ∀ k : ℕ, (modTensorPow L M k).IsQuasicoherent
  | 0 => inferInstanceAs M.IsQuasicoherent
  | k + 1 => by
    have _ : L.obj.IsQuasicoherent := isQuasicoherent_invertibleObj L
    have _ : (modTensorPow L M k).IsQuasicoherent := isQuasicoherent_modTensorPow L M k
    exact inferInstanceAs (L.obj ⊗ modTensorPow L M k).IsQuasicoherent

/-- Canonical isomorphism `modTensorPow L M k ≅ M ⊗ (L.zpow k).obj`. -/
def modTensorPowIsoZpow (L : InvertibleSheaf X) (M : X.Modules) :
    (k : ℕ) → modTensorPow L M k ≅ M ⊗ (L.zpow (k : ℤ)).obj
  | 0 =>
    (ρ_ M).symm ≪≫
      whiskerLeftIso M ((InvertibleSheaf.trivialObjIsoUnit X).symm ≪≫
        eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.zpow_zero.symm))
  | k + 1 =>
    have hk : (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
    whiskerLeftIso L.obj (modTensorPowIsoZpow L M k) ≪≫
      (α_ L.obj M (L.zpow (k : ℤ)).obj).symm ≪≫
      whiskerRightIso (β_ L.obj M) (L.zpow (k : ℤ)).obj ≪≫
      α_ M L.obj (L.zpow (k : ℤ)).obj ≪≫
      whiskerLeftIso M (L.objTensorZpowIso (k : ℤ) ≪≫
        eqToIso (congrArg (fun z : ℤ ↦ (L.zpow z).obj) hk))

/-- Pure-tensor section `s^{⊗ k} ⊗ t ∈ Γ(modTensorPow L M k, U)`. -/
def modTensorPowSection (L : InvertibleSheaf X) (M : X.Modules) :
    (k : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(M, U) → Γ(modTensorPow L M k, U)
  | 0, _, _, t => t
  | k + 1, U, s, t => modTmul L.obj (modTensorPow L M k) U s (modTensorPowSection L M k U s t)

/-- Multiply a section of `modTensorPow L M m` on the left by `d` copies of `s ∈ Γ(L.obj, U)`. -/
def modMulPowSection (L : InvertibleSheaf X) (M : X.Modules) {m : ℕ} :
    (d : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(modTensorPow L M m, U) →
      Γ(modTensorPow L M (m + d), U)
  | 0, _, _, w => w
  | d + 1, U, s, w => modTmul L.obj (modTensorPow L M (m + d)) U s (modMulPowSection L M d U s w)

@[simp]
lemma modTensorPow_zero (L : InvertibleSheaf X) (M : X.Modules) :
    modTensorPow L M 0 = M := by rfl

@[simp]
lemma modTensorPow_succ (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ) :
    modTensorPow L M (k + 1) = L.obj ⊗ modTensorPow L M k := by rfl

@[simp]
lemma modTensorPowSection_zero (L : InvertibleSheaf X) (M : X.Modules)
    (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    modTensorPowSection L M 0 U s t = t := by rfl

@[simp]
lemma modTensorPowSection_succ (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    modTensorPowSection L M (k + 1) U s t =
      modTmul L.obj (modTensorPow L M k) U s (modTensorPowSection L M k U s t) := by rfl

@[simp]
lemma modMulPowSection_zero_steps (L : InvertibleSheaf X) (M : X.Modules) {m : ℕ}
    (U : X.Opens) (s : Γ(L.obj, U)) (w : Γ(modTensorPow L M m, U)) :
    modMulPowSection L M 0 U s w = w := by rfl

@[simp]
lemma modMulPowSection_succ_steps (L : InvertibleSheaf X) (M : X.Modules) {m : ℕ} (d : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) (w : Γ(modTensorPow L M m, U)) :
    modMulPowSection L M (d + 1) U s w =
      modTmul L.obj (modTensorPow L M (m + d)) U s (modMulPowSection L M d U s w) := by rfl

private lemma map_modTensorPowSection (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    (modTensorPow L M k).presheaf.map j.op (modTensorPowSection L M k U s t) =
      modTensorPowSection L M k V (L.obj.presheaf.map j.op s) (M.presheaf.map j.op t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (L.obj ⊗ modTensorPow L M k).presheaf.map j.op
      (modTmul L.obj (modTensorPow L M k) U s (modTensorPowSection L M k U s t)) = _
    rw [map_modTmul, ih]; rfl

private lemma modTensorPowSection_smul_left (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    modTensorPowSection L M k U (r • s) t = r ^ k • modTensorPowSection L M k U s t := by
  induction k with
  | zero => change t = r ^ 0 • t; rw [pow_zero, one_smul]
  | succ k ih =>
    change modTmul L.obj (modTensorPow L M k) U (r • s) (modTensorPowSection L M k U (r • s) t) =
      r ^ (k + 1) • modTmul L.obj (modTensorPow L M k) U s (modTensorPowSection L M k U s t)
    rw [ih, modTmul_smul_left, modTmul_smul_right, smul_smul, ← pow_succ']

private lemma modTensorPowSection_smul_right (L : InvertibleSheaf X) (M : X.Modules) (k : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    modTensorPowSection L M k U s (r • t) = r • modTensorPowSection L M k U s t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change modTmul L.obj (modTensorPow L M k) U s (modTensorPowSection L M k U s (r • t)) =
      r • modTmul L.obj (modTensorPow L M k) U s (modTensorPowSection L M k U s t)
    rw [ih, modTmul_smul_right]

private lemma map_modMulPowSection (L : InvertibleSheaf X) (M : X.Modules) {m : ℕ}
    (d : ℕ) {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (w : Γ(modTensorPow L M m, U)) :
    (modTensorPow L M (m + d)).presheaf.map j.op (modMulPowSection L M d U s w) =
      modMulPowSection L M d V (L.obj.presheaf.map j.op s)
        ((modTensorPow L M m).presheaf.map j.op w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (L.obj ⊗ modTensorPow L M (m + d)).presheaf.map j.op
      (modTmul L.obj (modTensorPow L M (m + d)) U s (modMulPowSection L M d U s w)) = _
    rw [map_modTmul, ih]; rfl

private lemma modMulPowSection_sub (L : InvertibleSheaf X) (M : X.Modules) {m : ℕ}
    (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (w₁ w₂ : Γ(modTensorPow L M m, U)) :
    modMulPowSection L M d U s (w₁ - w₂) =
      modMulPowSection L M d U s w₁ - modMulPowSection L M d U s w₂ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change modTmul L.obj (modTensorPow L M (m + d)) U s (modMulPowSection L M d U s (w₁ - w₂)) =
      modTmul L.obj (modTensorPow L M (m + d)) U s (modMulPowSection L M d U s w₁) -
        modTmul L.obj (modTensorPow L M (m + d)) U s (modMulPowSection L M d U s w₂)
    rw [ih, modTmul_sub_right]

private lemma modMulPowSection_zero (L : InvertibleSheaf X) (M : X.Modules) (m d : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    modMulPowSection L M (m := m) d U s 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change modTmul L.obj (modTensorPow L M (m + d)) U s (modMulPowSection L M d U s 0) = 0
    rw [ih, modTmul_zero_right]

private lemma modMulPowSection_smul_right (L : InvertibleSheaf X) (M : X.Modules) {m : ℕ}
    (d : ℕ) (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (w : Γ(modTensorPow L M m, U)) :
    modMulPowSection L M d U s (r • w) = r • modMulPowSection L M d U s w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change modTmul L.obj (modTensorPow L M (m + d)) U s (modMulPowSection L M d U s (r • w)) =
      r • modTmul L.obj (modTensorPow L M (m + d)) U s (modMulPowSection L M d U s w)
    rw [ih, modTmul_smul_right]

private lemma modMulPowSection_smul (L : InvertibleSheaf X) (M : X.Modules) {m : ℕ}
    (d : ℕ) (U : X.Opens) (r : Γ(X, U)) (e : Γ(L.obj, U)) (w : Γ(modTensorPow L M m, U)) :
    modMulPowSection L M d U (r • e) w = modMulPowSection L M d U e (r ^ d • w) := by
  induction d with
  | zero => change w = r ^ 0 • w; rw [pow_zero, one_smul]
  | succ d ih =>
    change modTmul L.obj (modTensorPow L M (m + d)) U (r • e)
        (modMulPowSection L M d U (r • e) w) =
      modTmul L.obj (modTensorPow L M (m + d)) U e
        (modMulPowSection L M d U e (r ^ (d + 1) • w))
    rw [modTmul_smul_left, ih, ← modTmul_smul_right, ← modMulPowSection_smul_right,
      smul_smul, ← pow_succ']

private lemma modMulPowSection_modTensorPowSection (L : InvertibleSheaf X) (M : X.Modules)
    (m d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    modMulPowSection L M d U s (modTensorPowSection L M m U s t) =
      modTensorPowSection L M (m + d) U s t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change modTmul L.obj (modTensorPow L M (m + d)) U s
        (modMulPowSection L M d U s (modTensorPowSection L M m U s t)) =
      modTmul L.obj (modTensorPow L M (m + d)) U s (modTensorPowSection L M (m + d) U s t)
    rw [ih]

/-- **Section extension from `X_s` for arbitrary quasi-coherent modules (Stacks Project 01PW)**:
let `X` be a quasi-compact quasi-separated scheme, `L` an invertible sheaf, `M` a quasi-coherent
`𝒪_X`-module, `s ∈ Γ(L, X)`, and `t ∈ Γ(M, X_s)`. Then there exist `k : ℕ` and a global section
`u ∈ Γ(L^{⊗ k} ⊗ M, X)` whose restriction to `X_s` is `s|_{X_s}^{⊗ k} ⊗ t`. -/
theorem exists_modTensorPowSection_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (M : X.Modules) [M.IsQuasicoherent]
    (s : Γ(L.obj, ⊤)) (t : Γ(M, L.obj.nonvanishingLocus s)) :
    ∃ (k : ℕ) (u : Γ(modTensorPow L M k, ⊤)),
      (modTensorPow L M k).presheaf.map (L.obj.nonvanishingLocus s).leTop.op u =
        modTensorPowSection L M k (L.obj.nonvanishingLocus s)
          (L.obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op s) t := by
  classical
  let Us : X.Opens := L.obj.nonvanishingLocus s
  have hchart (x : X) : ∃ W : X.affineOpens, x ∈ W.1 ∧
      ∃ (T : X.Opens)
        (_ : SheafOfModules.free (R := X.ringCatSheaf.over T) PUnit ≅ L.obj.over T),
        W.1 ≤ T := by
    obtain ⟨T, tr, hxT⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWT⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxT T.isOpen
    exact ⟨⟨W, hW⟩, hxW, T, tr, hWT⟩
  choose W hxW T tr hWT using hchart
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ((W x).1 : Set X))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  have hFcov : (⊤ : X.Opens) ≤ ⨆ i : F, (W i.1).1 := fun x _ ↦ by
    obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hxz⟩
  let e (i : F) : Γ(L.obj, (W i.1).1) := L.obj.presheaf.map (homOfLE (hWT i.1)).op
    (Scheme.Modules.trivializationGenerator L.obj (tr i.1))
  let f (i : F) : Γ(X, (W i.1).1) := Scheme.Modules.trivializationCoordinate L.obj (tr i.1)
    (homOfLE (hWT i.1)) (L.obj.presheaf.map (W i.1).1.leTop.op s)
  have hsf (i : F) : L.obj.presheaf.map (W i.1).1.leTop.op s = f i • e i :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj (tr i.1)
      (homOfLE (hWT i.1)) (L.obj.presheaf.map (W i.1).1.leTop.op s)
  have hbasic (i : F) : X.basicOpen (f i) = (W i.1).1 ⊓ Us := by
    rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen (tr i.1) (homOfLE (hWT i.1)),
      Scheme.Modules.nonvanishingLocus_map]
  have hext (i : F) := M.exists_pow_smul_eq_map (W i.1).2 (f i) (hbasic i) inf_le_left
    (M.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op t)
  choose m₀ v₀ hv₀ using hext
  let m : ℕ := Finset.univ.sup m₀
  have hm_ge (i : F) : m₀ i ≤ m := Finset.le_sup (f := m₀) (Finset.mem_univ i)
  let v (i : F) : Γ(M, (W i.1).1) := f i ^ (m - m₀ i) • v₀ i
  let w (i : F) : Γ(modTensorPow L M m, (W i.1).1) :=
    modTensorPowSection L M m (W i.1).1 (e i) (v i)
  let target₀ : Γ(modTensorPow L M m, Us) :=
    modTensorPowSection L M m Us (L.obj.presheaf.map Us.leTop.op s) t
  have hw_res (i : F) : (modTensorPow L M m).presheaf.map
      (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (w i) =
      (modTensorPow L M m).presheaf.map
        (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op target₀ := by
    have hv_res : M.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (v i) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (f i) ^ m •
          M.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op t := by
      rw [Scheme.Modules.map_smul, map_pow, ← hv₀ i, smul_smul, ← pow_add,
        Nat.sub_add_cancel (hm_ge i)]
    have hs_res : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
        (L.obj.presheaf.map Us.leTop.op s) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (f i) •
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (e i) := by
      have htop : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
          (L.obj.presheaf.map Us.leTop.op s) =
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op
            (L.obj.presheaf.map (W i.1).1.leTop.op s) := by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]; rfl
      rw [htop, hsf i, Scheme.Modules.map_smul]
    dsimp only [w, target₀]
    rw [map_modTensorPowSection, map_modTensorPowSection, hv_res,
      hs_res, modTensorPowSection_smul_right, modTensorPowSection_smul_left]
  have _ : (modTensorPow L M m).IsQuasicoherent := isQuasicoherent_modTensorPow L M m
  have hoverlap (p : F × F) : ∃ d₀ : ℕ,
      X.presheaf.map (homOfLE (inf_le_left : (W p.1.1).1 ⊓ (W p.2.1).1 ≤ (W p.1.1).1)).op
          (f p.1) ^ d₀ •
        ((modTensorPow L M m).presheaf.map (homOfLE inf_le_left).op (w p.1) -
          (modTensorPow L M m).presheaf.map (homOfLE inf_le_right).op (w p.2)) = 0 := by
    let O : X.Opens := (W p.1.1).1 ⊓ (W p.2.1).1
    have hOc : IsCompact (O : Set X) :=
      QuasiSeparatedSpace.inter_isCompact ((W p.1.1).1 : Set X) ((W p.2.1).1 : Set X)
        (W p.1.1).1.isOpen (W p.1.1).2.isCompact (W p.2.1).1.isOpen (W p.2.1).2.isCompact
    let fp := X.presheaf.map (homOfLE (inf_le_left : O ≤ (W p.1.1).1)).op (f p.1)
    refine (modTensorPow L M m).exists_pow_smul_eq_zero_of_isCompact hOc fp _ ?_
    have hbo : X.basicOpen fp ≤ O ⊓ Us := by
      rw [X.basicOpen_res, hbasic p.1]; exact inf_le_inf_left O inf_le_right
    have h1 : X.basicOpen fp ≤ (W p.1.1).1 ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_left)
    have h2 : X.basicOpen fp ≤ (W p.2.1).1 ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_right)
    rw [Scheme.Modules.basicOpenRestrict_apply, map_sub, sub_eq_zero,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_left)
        (homOfLE h1 ≫ homOfLE inf_le_left),
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_right)
        (homOfLE h2 ≫ homOfLE inf_le_left),
      op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
      hw_res p.1, hw_res p.2, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  choose d₀ hd₀ using hoverlap
  let d : ℕ := Finset.univ.sup d₀
  let k : ℕ := m + d
  let z (i : F) : Γ(modTensorPow L M k, (W i.1).1) :=
    modMulPowSection L M d (W i.1).1 (L.obj.presheaf.map (W i.1).1.leTop.op s) (w i)
  have hcompat : TopCat.Presheaf.IsCompatible (modTensorPow L M k).presheaf
      (fun i : F ↦ (W i.1).1) z := by
    intro i j
    let O : X.Opens := (W i.1).1 ⊓ (W j.1).1
    have hkill : X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (f i) ^ d •
        ((modTensorPow L M m).presheaf.map (homOfLE inf_le_left).op (w i) -
          (modTensorPow L M m).presheaf.map (homOfLE inf_le_right).op (w j)) = 0 := by
      have hle : d₀ (i, j) ≤ d := Finset.le_sup (f := d₀) (Finset.mem_univ (i, j))
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hd₀ (i, j), smul_zero]
    have hsO : L.obj.presheaf.map O.leTop.op s =
        X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (f i) •
          L.obj.presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (e i) := by
      have htop : L.obj.presheaf.map O.leTop.op s = L.obj.presheaf.map
          (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (L.obj.presheaf.map (W i.1).1.leTop.op s) := by
        rw [← Functor.map_comp_apply]; rfl
      rw [htop, hsf i, Scheme.Modules.map_smul]
    change (modTensorPow L M k).presheaf.map (homOfLE (inf_le_left : O ≤ (W i.1).1)).op (z i) =
      (modTensorPow L M k).presheaf.map (homOfLE (inf_le_right : O ≤ (W j.1).1)).op (z j)
    rw [← sub_eq_zero]; dsimp only [z]; rw [map_modMulPowSection, map_modMulPowSection,
      ← Functor.map_comp_apply L.obj.presheaf, ← Functor.map_comp_apply L.obj.presheaf,
      Subsingleton.elim ((W i.1).1.leTop.op ≫ (homOfLE (inf_le_left : O ≤ (W i.1).1)).op)
        O.leTop.op,
      Subsingleton.elim ((W j.1).1.leTop.op ≫ (homOfLE (inf_le_right : O ≤ (W j.1).1)).op)
        O.leTop.op,
      ← modMulPowSection_sub, hsO, modMulPowSection_smul, hkill, modMulPowSection_zero]
  let S_sheaf : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(modTensorPow L M k).presheaf, (modTensorPow L M k).isSheaf⟩
  obtain ⟨u, hu, -⟩ := S_sheaf.existsUnique_gluing' (fun i : F ↦ (W i.1).1) ⊤
    (fun i ↦ (W i.1).1.leTop) hFcov z hcompat
  refine ⟨k, u, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' S_sheaf
    (fun i : F ↦ (W i.1).1 ⊓ Us) Us (fun i ↦ homOfLE inf_le_right)
    (by rw [← iSup_inf_eq]; exact le_inf (le_top.trans hFcov) le_rfl) _ _ fun i ↦ ?_
  change (modTensorPow L M k).presheaf.map (homOfLE inf_le_right).op _ =
    (modTensorPow L M k).presheaf.map (homOfLE inf_le_right).op _
  have hu_i : (modTensorPow L M k).presheaf.map
      (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op
        ((modTensorPow L M k).presheaf.map Us.leTop.op u) =
      (modTensorPow L M k).presheaf.map
        (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op (z i) := by
    rw [← hu i, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  rw [hu_i]; dsimp only [z]
  have hs_eq : L.obj.presheaf.map (homOfLE (inf_le_left : (W i.1).1 ⊓ Us ≤ (W i.1).1)).op
      (L.obj.presheaf.map (W i.1).1.leTop.op s) = L.obj.presheaf.map
        (homOfLE (inf_le_right : (W i.1).1 ⊓ Us ≤ Us)).op (L.obj.presheaf.map Us.leTop.op s) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  rw [map_modMulPowSection, hw_res i, hs_eq, ← map_modMulPowSection,
    modMulPowSection_modTensorPowSection]

end ModTensorPow

/-! ### 2. Serre Theorem A (Asymptotic Global Generation) -/

section SerreTheoremA

variable {X : Scheme.{u}}

/-- A morphism `φ : A ⟶ B` of quasi-coherent `𝒪_X`-modules that is surjective on sections over
every member of an affine open cover of `X` is an epimorphism. -/
theorem epi_of_surjective_on_affine_cover {A B : X.Modules} [B.IsQuasicoherent]
    (φ : A ⟶ B) {ι : Type*} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcov : ⨆ i, U i = ⊤) (hsurj : ∀ i, Function.Surjective (φ.app (U i))) :
    Epi φ := by
  have : Sheaf.IsLocallySurjective
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map φ) := by
    constructor
    intro V s x hx
    let sB : Γ(B, V) := s
    have hxtop : x ∈ ⨆ i, U i := hcov ▸ Opens.mem_top x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxtop
    obtain ⟨f, hbf_le_V, hxf⟩ := (hU i).exists_basicOpen_le ⟨x, hx⟩ hxi
    obtain ⟨n, v, hv⟩ := B.exists_pow_smul_eq_map (hU i) f rfl (X.basicOpen_le f)
      (B.presheaf.map (homOfLE hbf_le_V).op sB)
    obtain ⟨a, ha⟩ := hsurj i v
    have _ := (hU i).isLocalization_basicOpen f
    have hunit : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) :=
      IsLocalization.Away.algebraMap_isUnit f
    let uinv : Γ(X, X.basicOpen f) := ((hunit.pow n).unit⁻¹ : Γ(X, X.basicOpen f)ˣ)
    let a' : Γ(A, X.basicOpen f) := uinv • A.presheaf.map (homOfLE (X.basicOpen_le f)).op a
    refine ⟨X.basicOpen f, homOfLE hbf_le_V, ⟨a', ?_⟩, hxf⟩
    have hnat : φ.app (X.basicOpen f) (A.presheaf.map (homOfLE (X.basicOpen_le f)).op a) =
        B.presheaf.map (homOfLE (X.basicOpen_le f)).op (φ.app (U i) a) :=
      φ.mapPresheaf.naturality_apply (homOfLE (X.basicOpen_le f)).op a
    have hsmul : φ.app (X.basicOpen f) a' =
        uinv • φ.app (X.basicOpen f) (A.presheaf.map (homOfLE (X.basicOpen_le f)).op a) :=
      (φ.val.app (op (X.basicOpen f))).hom.map_smul uinv _
    change φ.app (X.basicOpen f) a' = B.presheaf.map (homOfLE hbf_le_V).op sB
    rw [hsmul, hnat, ha, ← hv, smul_smul]
    have hmul : uinv * X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n = 1 :=
      Units.inv_mul (hunit.pow n).unit
    rw [hmul, one_smul]
  exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).epi_of_epi_map
    (Sheaf.epi_of_isLocallySurjective _)

private def leftMulSectionHom (L : InvertibleSheaf X) (M : X.Modules) (s : Γ(L.obj, ⊤)) :
    M ⟶ L.obj ⊗ M :=
  (λ_ M).inv ≫ (L.obj.unitHomEquivTop.symm s ▷ M)

private lemma leftMulSectionHom_app (L : InvertibleSheaf X) (M : X.Modules) (s : Γ(L.obj, ⊤))
    (U : X.Opens) (t : Γ(M, U)) :
    (leftMulSectionHom L M s).app U t = modTmul L.obj M U (L.obj.presheaf.map U.leTop.op s) t := by
  let F := Scheme.Modules.sectionsFunctor U
  let φ : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  let e1 : F.obj (𝟙_ X.Modules) := Functor.LaxMonoidal.ε F (1 : Γ(X, U))
  have he1 : e1 = (1 : Γ(X, U)) := by
    change Functor.LaxMonoidal.ε F (1 : Γ(X, U)) = (1 : Γ(X, U))
    rw [Scheme.Modules.sectionsFunctor_ε]; rfl
  have h1 : F.map (λ_ M).inv t = Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M (e1 ⊗ₜ t) := by
    have hlu : (λ_ (F.obj M)).hom ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] t) = t := one_smul _ t
    have happ := ConcreteCategory.congr_hom (Functor.LaxMonoidal.left_unitality F M)
      ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] t)
    have hrhs : (Functor.LaxMonoidal.ε F ▷ F.obj M ≫ Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M ≫
        F.map (λ_ M).hom) ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] t) =
        F.map (λ_ M).hom (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M (e1 ⊗ₜ t)) := by
      change F.map (λ_ M).hom (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M
        ((Functor.LaxMonoidal.ε F ▷ F.obj M) ((1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] t))) = _
      congr 2
    have ht : t = F.map (λ_ M).hom (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M (e1 ⊗ₜ t)) :=
      hlu.symm.trans (happ.trans hrhs)
    have hcomp := ConcreteCategory.congr_hom
      (show F.map (λ_ M).hom ≫ F.map (λ_ M).inv = 𝟙 (F.obj (𝟙_ X.Modules ⊗ M)) by
        rw [← F.map_comp, Iso.hom_inv_id, F.map_id])
      (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M (e1 ⊗ₜ t))
    exact (congrArg (F.map (λ_ M).inv) ht).trans hcomp
  have h2 : F.map (φ ▷ M) (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M (e1 ⊗ₜ t)) =
      Functor.LaxMonoidal.μ F L.obj M ((F.map φ e1) ⊗ₜ t) :=
    (ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural_left F φ M) (e1 ⊗ₜ t)).symm
  have h3 : F.map φ e1 = L.obj.presheaf.map U.leTop.op s := by
    rw [he1]
    change (L.obj.unitHomEquivTop.symm s).val.app (op U) (1 : Γ(X, U)) = _
    rw [Scheme.Modules.unitHomEquivTop_symm_val_app, one_smul]
  change (F.map (φ ▷ M)) (F.map (λ_ M).inv t) = modTmul L.obj M U _ t
  rw [h1, h2, h3]; rfl

private lemma isIso_restrictFunctor_leftMulSectionHom (L : InvertibleSheaf X) (M : X.Modules)
    (s : Γ(L.obj, ⊤)) :
    IsIso ((Scheme.Modules.restrictFunctor (L.obj.nonvanishingLocus s).ι).map
      (leftMulSectionHom L M s)) := by
  let U := L.obj.nonvanishingLocus s
  let F := Scheme.Modules.restrictFunctor U.ι
  let φ : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  have hφ : IsIso (F.map φ) := by
    refine Scheme.Modules.isIso_restrictFunctor_map_of_isIso_app φ U fun V hV ↦ ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    have hbij := (L.obj.le_nonvanishingLocus_iff s U.leTop).mp le_rfl V (homOfLE hV)
    rw [Subsingleton.elim (homOfLE hV ≫ U.leTop) V.leTop] at hbij
    have hfun : (⇑(φ.app V) : Γ(𝟙_ X.Modules, V) → Γ(L.obj, V)) =
        fun r : Γ(X, V) ↦ r • L.obj.presheaf.map V.leTop.op s :=
      funext fun r ↦ L.obj.unitHomEquivTop_symm_val_app s V r
    rw [hfun]; exact hbij
  have hwh : IsIso (F.map (φ ▷ M)) := by
    have hnat := Functor.LaxMonoidal.μ_natural_left F φ M
    have h1 : IsIso (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M ≫ F.map (φ ▷ M)) := by
      rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) M) _
  have hcomp : F.map (leftMulSectionHom L M s) = F.map (λ_ M).inv ≫ F.map (φ ▷ M) :=
    F.map_comp (λ_ M).inv (φ ▷ M)
  change IsIso (F.map (leftMulSectionHom L M s))
  rw [hcomp]
  infer_instance

private def iterLeftMulHom (L : InvertibleSheaf X) (M : X.Modules) (s : Γ(L.obj, ⊤)) :
    (k : ℕ) → M ⟶ modTensorPow L M k
  | 0 => 𝟙 M
  | k + 1 => iterLeftMulHom L M s k ≫ leftMulSectionHom L (modTensorPow L M k) s

private lemma iterLeftMulHom_app (L : InvertibleSheaf X) (M : X.Modules) (s : Γ(L.obj, ⊤))
    (U : X.Opens) (t : Γ(M, U)) :
    ∀ k : ℕ, (iterLeftMulHom L M s k).app U t =
      modTensorPowSection L M k U (L.obj.presheaf.map U.leTop.op s) t
  | 0 => rfl
  | k + 1 => by
    change (leftMulSectionHom L (modTensorPow L M k) s).app U
        ((iterLeftMulHom L M s k).app U t) = _
    rw [iterLeftMulHom_app L M s U t k, leftMulSectionHom_app]; rfl

private lemma surjective_modTensorPowSection_on_nonvanishingLocus (L : InvertibleSheaf X)
    (M : X.Modules) (s : Γ(L.obj, ⊤)) (k : ℕ) :
    Function.Surjective (fun t : Γ(M, L.obj.nonvanishingLocus s) ↦
      modTensorPowSection L M k (L.obj.nonvanishingLocus s)
        (L.obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op s) t) := by
  let U := L.obj.nonvanishingLocus s
  have hiso : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (iterLeftMulHom L M s k)) := by
    induction k with
    | zero => change IsIso ((Scheme.Modules.restrictFunctor U.ι).map (𝟙 M)); infer_instance
    | succ k ih =>
      change IsIso ((Scheme.Modules.restrictFunctor U.ι).map
        (iterLeftMulHom L M s k ≫ leftMulSectionHom L (modTensorPow L M k) s))
      rw [Functor.map_comp]
      have _ := isIso_restrictFunctor_leftMulSectionHom L (modTensorPow L M k) s
      infer_instance
  let W' : U.toScheme.Opens := U.ι ⁻¹ᵁ U
  have hWW' : U.ι ''ᵁ W' = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_idem]
  have hiso_app : IsIso ((iterLeftMulHom L M s k).app (U.ι ''ᵁ W')) := by
    change IsIso (((Scheme.Modules.restrictFunctor U.ι).map (iterLeftMulHom L M s k)).app W')
    infer_instance
  rw [hWW'] at hiso_app
  have hsurj := ((ConcreteCategory.isIso_iff_bijective _).mp hiso_app).2
  intro y
  obtain ⟨t, ht⟩ := hsurj y
  exact ⟨t, (iterLeftMulHom_app L M s U t k).symm.trans ht⟩

private lemma modTensorPow_eqToIso_map (L : InvertibleSheaf X) (M : X.Modules)
    {m n : ℕ} (h : m = n) (U : X.Opens) (u : Γ(modTensorPow L M m, ⊤)) :
    (modTensorPow L M n).presheaf.map U.leTop.op
        ((eqToIso (congrArg (modTensorPow L M) h)).hom.app ⊤ u) =
      (eqToIso (congrArg (modTensorPow L M) h)).hom.app U
        ((modTensorPow L M m).presheaf.map U.leTop.op u) := by
  subst h; rfl

private lemma modTensorPow_eqToIso_section (L : InvertibleSheaf X) (M : X.Modules)
    {m n : ℕ} (h : m = n) (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    (eqToIso (congrArg (modTensorPow L M) h)).hom.app U (modTensorPowSection L M m U s t) =
      modTensorPowSection L M n U s t := by
  subst h; rfl

/-- **Global generation of high twists (`Serre Theorem A` in cover form)**:
if `X` is compact and quasi-separated, `L` is an invertible sheaf admitting finitely many global
sections `s_1, …, s_r` whose nonvanishing loci are affine and cover `X`, and `M` is a
quasi-coherent `𝒪_X`-module of finite type, then there exists `k₀ : ℕ` such that for every
`k ≥ k₀`, `M ⊗ L^{⊗ k}` is a quotient of a finite free sheaf `⨁_{Fin N} 𝒪_X`. -/
theorem exists_epi_biproduct_unit_tensor_zpow_of_affine_section_cover
    [CompactSpace X] [QuasiSeparatedSpace X] [HasFiniteBiproducts X.Modules]
    (L : InvertibleSheaf X) {r : ℕ} (s : Fin r → Γ(L.obj, ⊤))
    (haff : ∀ i : Fin r, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (hcov : ⨆ i : Fin r, L.obj.nonvanishingLocus (s i) = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ (N : ℕ) (φ : (⨁ fun _ : Fin N ↦ 𝟙_ X.Modules) ⟶ M ⊗ (L.zpow (k : ℤ)).obj),
        Epi φ := by
  classical
  have hfin (i : Fin r) :
      Module.Finite Γ(X, L.obj.nonvanishingLocus (s i))
        Γ(M, L.obj.nonvanishingLocus (s i)) :=
    M.finite_sections_of_isAffineOpen (L.obj.nonvanishingLocus (s i)) (haff i)
  have hgen (i : Fin r) : ∃ (S : Finset Γ(M, L.obj.nonvanishingLocus (s i))),
      Submodule.span Γ(X, L.obj.nonvanishingLocus (s i))
        (S : Set Γ(M, L.obj.nonvanishingLocus (s i))) = ⊤ :=
    (hfin i).fg_top
  choose S hS using hgen
  let idx := Σ i : Fin r, S i
  have hext (a : idx) :=
    exists_modTensorPowSection_eq L M (s a.1) a.2.1
  choose k_a u_a hu_a using hext
  let k₀ : ℕ := Finset.univ.sup k_a
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hadd (a : idx) : k_a a + (k - k_a a) = k :=
    Nat.add_sub_of_le ((Finset.le_sup (f := k_a) (Finset.mem_univ a)).trans hk)
  let v (a : idx) : Γ(modTensorPow L M k, ⊤) :=
    (eqToIso (congrArg (modTensorPow L M) (hadd a))).hom.app ⊤
      (modMulPowSection L M (k - k_a a) ⊤ (s a.1) (u_a a))
  let gHom (a : idx) : 𝟙_ X.Modules ⟶ modTensorPow L M k :=
    (modTensorPow L M k).unitHomEquivTop.symm (v a)
  let eIdx : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  let ψ : (⨁ fun _ : Fin (Fintype.card idx) ↦ 𝟙_ X.Modules) ⟶ modTensorPow L M k :=
    biproduct.desc fun j ↦ gHom (eIdx.symm j)
  have _ : (modTensorPow L M k).IsQuasicoherent := isQuasicoherent_modTensorPow L M k
  have hψ_epi : Epi ψ := by
    refine epi_of_surjective_on_affine_cover ψ (fun i ↦ L.obj.nonvanishingLocus (s i)) haff hcov
      fun i y ↦ ?_
    let Ui := L.obj.nonvanishingLocus (s i)
    obtain ⟨t, rfl⟩ := surjective_modTensorPowSection_on_nonvanishingLocus L M (s i) k y
    have ht_mem : t ∈ Submodule.span Γ(X, Ui) ((S i : Finset _) : Set _) := by
      rw [hS i]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ht_mem
    · intro g hg
      let a : idx := ⟨i, ⟨g, hg⟩⟩
      let j : Fin (Fintype.card idx) := eIdx a
      let pre : Γ(⨁ fun _ : Fin (Fintype.card idx) ↦ 𝟙_ X.Modules, Ui) :=
        (biproduct.ι (fun _ : Fin (Fintype.card idx) ↦ 𝟙_ X.Modules) j).app Ui (1 : Γ(X, Ui))
      refine ⟨pre, ?_⟩
      have hcomp : ψ.app Ui pre = (gHom a).app Ui (1 : Γ(X, Ui)) := by
        have hfac : biproduct.ι (fun _ : Fin (Fintype.card idx) ↦ 𝟙_ X.Modules) j ≫ ψ = gHom a := by
          dsimp only [ψ]
          rw [biproduct.ι_desc, Equiv.symm_apply_apply]
        change (biproduct.ι (fun _ : Fin (Fintype.card idx) ↦ 𝟙_ X.Modules) j ≫ ψ).app Ui _ = _
        rw [hfac]
      rw [hcomp]
      have h1 : (gHom a).app Ui (1 : Γ(X, Ui)) =
          (modTensorPow L M k).presheaf.map Ui.leTop.op (v a) := by
        change ((modTensorPow L M k).unitHomEquivTop.symm (v a)).val.app (op Ui) (1 : Γ(X, Ui)) = _
        rw [Scheme.Modules.unitHomEquivTop_symm_val_app, one_smul]
      rw [h1]
      have hres : (modTensorPow L M (k_a a + (k - k_a a))).presheaf.map Ui.leTop.op
          (modMulPowSection L M (k - k_a a) ⊤ (s i) (u_a a)) =
          modTensorPowSection L M (k_a a + (k - k_a a)) Ui
            (L.obj.presheaf.map Ui.leTop.op (s i)) g := by
        rw [map_modMulPowSection, hu_a a, modMulPowSection_modTensorPowSection]
      dsimp only [v]
      rw [modTensorPow_eqToIso_map L M (hadd a) Ui, hres,
        modTensorPow_eqToIso_section L M (hadd a) Ui]
    · dsimp only
      refine ⟨0, ?_⟩
      rw [← iterLeftMulHom_app, map_zero (ψ.app Ui).hom,
        map_zero ((iterLeftMulHom L M (s i) k).app Ui).hom]
    · intro x₁ x₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      dsimp only at hp₁ hp₂ ⊢
      refine ⟨p₁ + p₂, ?_⟩
      rw [map_add, hp₁, hp₂, ← iterLeftMulHom_app, ← iterLeftMulHom_app, ← iterLeftMulHom_app,
        map_add]
    · intro c x _ ⟨p, hp⟩
      dsimp only at hp ⊢
      refine ⟨c • p, ?_⟩
      have hsm : ψ.app Ui (c • p) = c • ψ.app Ui p := (ψ.val.app (op Ui)).hom.map_smul c p
      rw [hsm, hp, modTensorPowSection_smul_right]
  exact ⟨Fintype.card idx, ψ ≫ (modTensorPowIsoZpow L M k).hom, inferInstance⟩

/-- Tensoring a finite biproduct on the right with a fixed object distributes into the biproduct
of tensored summands. -/
private def biproductTensorRightIso [HasFiniteBiproducts X.Modules] {J : Type} [Fintype J]
    (F : J → X.Modules) (N : X.Modules) :
    (⨁ F) ⊗ N ≅ ⨁ (fun j ↦ F j ⊗ N) :=
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rightDistributor F N

private lemma epi_tensorRight_invertible {A B : X.Modules} (φ : A ⟶ B) [Epi φ]
    (L : InvertibleSheaf X) : Epi (φ ▷ L.obj) := by
  have _ : L.obj.IsLocallyFree := isLocallyFree_invertibleObj L
  have _ : L.obj.IsFiniteType := isFiniteType_invertibleObj L
  exact Functor.map_epi (tensorRight L.obj) φ

/-- Twisting down the epimorphism from
`exists_epi_biproduct_unit_tensor_zpow_of_affine_section_cover` yields a finite presentation of
`M` by negative powers `L^{⊗ (-k)}`. -/
theorem exists_epi_biproduct_zpow_neg_of_affine_section_cover
    [CompactSpace X] [QuasiSeparatedSpace X] [HasFiniteBiproducts X.Modules]
    (L : InvertibleSheaf X) {r : ℕ} (s : Fin r → Γ(L.obj, ⊤))
    (haff : ∀ i : Fin r, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (hcov : ⨆ i : Fin r, L.obj.nonvanishingLocus (s i) = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ (k N : ℕ) (φ : (⨁ fun _ : Fin N ↦ (L.zpow (-(k : ℤ))).obj) ⟶ M), Epi φ := by
  obtain ⟨k, hk⟩ :=
    exists_epi_biproduct_unit_tensor_zpow_of_affine_section_cover L s haff hcov M
  obtain ⟨N, ψ, hψ⟩ := hk k le_rfl
  obtain ⟨ez⟩ := L.nonempty_tensor_zpow_iso (k : ℤ) (-(k : ℤ))
  have hzero : (k : ℤ) + -(k : ℤ) = 0 := add_neg_cancel _
  let eCancel : (M ⊗ (L.zpow (k : ℤ)).obj) ⊗ (L.zpow (-(k : ℤ))).obj ≅ M :=
    α_ M (L.zpow (k : ℤ)).obj (L.zpow (-(k : ℤ))).obj ≪≫
      whiskerLeftIso M (ez ≪≫ eqToIso (congrArg (fun z : ℤ ↦ (L.zpow z).obj) hzero) ≪≫
        eqToIso (congrArg ObjectProperty.FullSubcategory.obj L.zpow_zero) ≪≫
        InvertibleSheaf.trivialObjIsoUnit X) ≪≫ ρ_ M
  let eSrc : (⨁ fun _ : Fin N ↦ (L.zpow (-(k : ℤ))).obj) ≅
      (⨁ fun _ : Fin N ↦ 𝟙_ X.Modules) ⊗ (L.zpow (-(k : ℤ))).obj :=
    biproduct.mapIso (fun _ ↦ (λ_ (L.zpow (-(k : ℤ))).obj).symm) ≪≫
      (biproductTensorRightIso (fun _ : Fin N ↦ 𝟙_ X.Modules) (L.zpow (-(k : ℤ))).obj).symm
  have _ : Epi (ψ ▷ (L.zpow (-(k : ℤ))).obj) :=
    epi_tensorRight_invertible ψ (L.zpow (-(k : ℤ)))
  exact ⟨k, N, eSrc.hom ≫ (ψ ▷ (L.zpow (-(k : ℤ))).obj) ≫ eCancel.hom, inferInstance⟩

end SerreTheoremA

/-! ### 3. Serre Theorem A, Finiteness, and Serre Vanishing on `ℙ^r_R` -/

section ProjectiveSpaceSerre

variable {R : Type u} [CommRing R]

local notation3 "𝒜sym" R:arg d:arg =>
  TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (d + 1) → R)

private lemma isLocallyNoetherian_proj_sym [IsNoetherianRing R] (d : ℕ) :
    IsLocallyNoetherian (Proj (𝒜sym R d)) := by
  let b := Pi.basisFun R (Fin (d + 1))
  let e := projSymmetricAlgebraIsoProjectiveSpace b
  have _ : IsNoetherian (Spec (.of R)) := inferInstance
  have _ : IsNoetherian (projectiveSpace R d) :=
    isNoetherian_of_finiteType (projectiveSpace R d ↘ Spec (.of R))
  exact isLocallyNoetherian_of_isOpenImmersion e.hom

private lemma nonempty_zpow_symTwistingOne_iso (d : ℕ) (m : ℤ) :
    Nonempty (((symTwistingOne R (Fin (d + 1) → R)).zpow m).obj ≅
      Proj.twistingSheaf (𝒜sym R d) m) := by
  have hcover :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (d + 1) → R) id (by simp)
  have hmk : LineBundleClass.mk ((symTwistingOne R (Fin (d + 1) → R)).zpow m) =
      LineBundleClass.mk
        (⟨Proj.twistingSheaf (𝒜sym R d) m, inferInstance⟩ :
          InvertibleSheaf (Proj (𝒜sym R d))) := by
    rw [InvertibleSheaf.mk_zpow]
    exact (Proj.lineBundleClass_twistingSheaf_eq_zpow
      (_root_.SymmetricAlgebra.ι R (Fin (d + 1) → R))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (d + 1) → R)) hcover m).symm
  exact LineBundleClass.mk_eq_mk_iff.mp hmk

private lemma isCoherent_twistingSheaf_sym [IsNoetherianRing R] (d : ℕ) (m : ℤ) :
    (Proj.twistingSheaf (𝒜sym R d) m).IsCoherent := by
  have _ : IsLocallyNoetherian (Proj (𝒜sym R d)) := isLocallyNoetherian_proj_sym d
  rw [Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType]
  let L : InvertibleSheaf (Proj (𝒜sym R d)) := ⟨Proj.twistingSheaf (𝒜sym R d) m, inferInstance⟩
  exact ⟨isQuasicoherent_invertibleObj L, isFiniteType_invertibleObj L⟩

private lemma isCoherent_biproduct_const {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasFiniteBiproducts X.Modules]
    (M : X.Modules) [M.IsCoherent] (N : ℕ) :
    (⨁ fun _ : Fin N ↦ M).IsCoherent := by
  have _ : (⨁ fun _ : Fin N ↦ M).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
      (fun _ ↦ inferInstanceAs M.IsQuasicoherent) (biproduct.isColimit _)
  rw [Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType]
  refine ⟨inferInstance, ?_⟩
  rw [Scheme.Modules.isFiniteType_iff_finite_sections]
  intro U hU
  have _ : Module.Finite Γ(X, U) Γ(M, U) := M.finite_sections_of_isAffineOpen U hU
  have _ : Module.Finite Γ(X, U) (Fin N → Γ(M, U)) := inferInstance
  let e : Γ(⨁ fun _ : Fin N ↦ M, U) ≃ₗ[Γ(X, U)] (Fin N → Γ(M, U)) :=
    { toFun := fun x i ↦ (biproduct.π (fun _ : Fin N ↦ M) i).app U x
      map_add' := fun x y ↦ by
        ext i; exact map_add ((biproduct.π (fun _ : Fin N ↦ M) i).app U).hom x y
      map_smul' := fun r x ↦ by
        ext i; exact ((biproduct.π (fun _ : Fin N ↦ M) i).val.app (op U)).hom.map_smul r x
      invFun := fun f ↦ ∑ i : Fin N, (biproduct.ι (fun _ : Fin N ↦ M) i).app U (f i)
      left_inv := fun x ↦ by
        have hsum : (∑ i : Fin N, biproduct.π (fun _ : Fin N ↦ M) i ≫
            biproduct.ι (fun _ : Fin N ↦ M) i) = 𝟙 (⨁ fun _ : Fin N ↦ M) := biproduct.total
        have happ : ∀ (s : Finset (Fin N))
            (g : Fin N → ((⨁ fun _ : Fin N ↦ M) ⟶ (⨁ fun _ : Fin N ↦ M))),
            (∑ i ∈ s, g i).app U x = ∑ i ∈ s, (g i).app U x := by
          intro s g
          induction s using Finset.cons_induction with
          | empty =>
            change (0 : (⨁ fun _ : Fin N ↦ M) ⟶ _).app U x = 0; rfl
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
        have htot := congrArg (fun h : (⨁ fun _ : Fin N ↦ M) ⟶ _ ↦ h.app U x) hsum
        rw [happ Finset.univ] at htot
        exact htot
      right_inv := fun f ↦ by
        ext j
        dsimp only
        rw [map_sum ((biproduct.π (fun _ : Fin N ↦ M) j).app U).hom]
        rw [Finset.sum_eq_single j]
        · change (biproduct.ι (fun _ : Fin N ↦ M) j ≫
              biproduct.π (fun _ : Fin N ↦ M) j).app U (f j) = f j
          rw [biproduct.ι_π_self]; rfl
        · intro i _ hij
          change (biproduct.ι (fun _ : Fin N ↦ M) i ≫
              biproduct.π (fun _ : Fin N ↦ M) j).app U (f i) = 0
          rw [biproduct.ι_π_ne _ hij]; rfl
        · intro hj; exact (hj (Finset.mem_univ j)).elim }
  exact Module.Finite.equiv e.symm

/-- **Serre Theorem A on projective space `ℙ^d_R`** (`R` Noetherian): every coherent sheaf on
`Proj (Sym_R (Fin (d + 1) → R))` admits a surjection from a finite direct sum `⨁_{Fin N} 𝒪(-k)`
whose kernel is coherent. -/
theorem serre_theoremA_projectiveSpace [IsNoetherianRing R] (d : ℕ)
    [HasFiniteBiproducts (Proj (𝒜sym R d)).Modules]
    (M : (Proj (𝒜sym R d)).Modules) [M.IsCoherent] :
    ∃ (k N : ℕ) (S : ShortComplex (Proj (𝒜sym R d)).Modules),
      S.ShortExact ∧ S.X₁.IsCoherent ∧
        S.X₂ = (⨁ fun _ : Fin N ↦ Proj.twistingSheaf (𝒜sym R d) (-(k : ℤ))) ∧
        S.X₃ = M := by
  have _ : IsLocallyNoetherian (Proj (𝒜sym R d)) := isLocallyNoetherian_proj_sym d
  let L := symTwistingOne R (Fin (d + 1) → R)
  have hL : L.IsAmple := by
    rw [InvertibleSheaf.isAmple_iff]
    exact TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R (Fin (d + 1) → R) Nat.one_pos
  have _ : CompactSpace (Proj (𝒜sym R d)) := (InvertibleSheaf.isAmple_iff.mp hL).compactSpace
  have _ : QuasiSeparatedSpace (Proj (𝒜sym R d)) :=
    (InvertibleSheaf.isAmple_iff.mp hL).quasiSeparatedSpace
  let s : Fin (d + 1) → Γ(L.obj, ⊤) := fun i ↦
    (symUniversalPair R (Fin (d + 1) → R)).linearMap (Pi.single i 1)
  have hloc (i : Fin (d + 1)) : L.obj.nonvanishingLocus (s i) =
      Proj.basicOpen (𝒜sym R d)
        (_root_.SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single i 1)) :=
    nonvanishingLocus_symUniversalLinearMap R (Fin (d + 1) → R) (Pi.single i 1)
  have haff (i : Fin (d + 1)) : IsAffineOpen (L.obj.nonvanishingLocus (s i)) := by
    rw [hloc i]
    exact Proj.isAffineOpen_basicOpen (𝒜sym R d)
      (_root_.SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single i 1))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (d + 1) → R) _) Nat.one_pos
  have hcov : ⨆ i : Fin (d + 1), L.obj.nonvanishingLocus (s i) = ⊤ := by
    simp_rw [hloc]
    exact TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (d + 1) → R)
      (fun i : Fin (d + 1) ↦ Pi.single i (1 : R))
      (by
        rw [Submodule.eq_top_iff']
        intro v
        have hv : v = ∑ i : Fin (d + 1), v i • Pi.single i (1 : R) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨k, N, φ, hφ⟩ := exists_epi_biproduct_zpow_neg_of_affine_section_cover L s haff hcov M
  obtain ⟨ek⟩ := nonempty_zpow_symTwistingOne_iso (R := R) d (-(k : ℤ))
  let E : (Proj (𝒜sym R d)).Modules := ⨁ fun _ : Fin N ↦ Proj.twistingSheaf (𝒜sym R d) (-(k : ℤ))
  let ψ : E ⟶ M := (biproduct.mapIso fun _ ↦ ek.symm).hom ≫ φ
  have _ : Epi ψ := inferInstance
  have _ : (Proj.twistingSheaf (𝒜sym R d) (-(k : ℤ))).IsCoherent :=
    isCoherent_twistingSheaf_sym d (-(k : ℤ))
  have _ : E.IsCoherent := isCoherent_biproduct_const _ N
  let S : ShortComplex (Proj (𝒜sym R d)).Modules :=
    ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel ψ)) inferInstance inferInstance
  exact ⟨k, N, S, hS, inferInstance, rfl, rfl⟩

private lemma moduleFinite_of_exact {A B C : Type*} [IsNoetherianRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hex : Function.Exact f g)
    [Module.Finite R A] [Module.Finite R C] : Module.Finite R B := by
  have hrg : LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp hex).symm
  have _ : Module.Finite R (LinearMap.ker g) := by
    rw [← hrg]
    exact Module.Finite.range f
  have _ : _root_.IsNoetherian R C := isNoetherian_of_isNoetherianRing_of_finite R C
  have _ : Module.Finite R (LinearMap.range g) := inferInstance
  have _ : Module.Finite R (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

private lemma subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma moduleFinite_cohomology_congr {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} (e : M ≅ N) (q : ℕ) :
    Module.Finite R (Cohomology M q) ↔ Module.Finite R (Cohomology N q) := by
  let f := Scheme.Modules.cohomologyMapBaseLinear R X e.hom q
  let g := Scheme.Modules.cohomologyMapBaseLinear R X e.inv q
  let lin : Cohomology M q ≃ₗ[R] Cohomology N q :=
    LinearEquiv.ofLinearMap f g
      (LinearMap.ext fun y ↦ by
        change (f.comp g) y = y
        rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, e.inv_hom_id,
          Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply])
      (LinearMap.ext fun x ↦ by
        change (g.comp f) x = x
        rw [← Scheme.Modules.cohomologyMapBaseLinear_comp, e.hom_inv_id,
          Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply])
  exact Module.Finite.equiv_iff lin

/-- **Serre Finiteness on projective space `ℙ^{r+1}_R`** (`R` Noetherian): for every coherent
sheaf `M` on `ℙ^{r+1}_R` and every `q : ℕ`, `H^q(ℙ^{r+1}_R, M)` is a finitely generated
`R`-module. -/
theorem serre_finiteness_projectiveSpace [IsNoetherianRing R] (r : ℕ) :
    ∀ (q : ℕ) (M : (Proj (𝒜sym R (r + 1))).Modules), [M.IsCoherent] →
      Module.Finite R (Cohomology M q) := by
  let _ : HasFiniteBiproducts (Proj (𝒜sym R (r + 1))).Modules := Abelian.hasFiniteBiproducts
  let b := Pi.basisFun R (Fin (r + 2))
  have hdim : (Proj (𝒜sym R (r + 1))).HasQuasicoherentCohomologicalDim (r + 1) :=
    b.hasQuasicoherentCohomologicalDim_proj (Fintype.card_fin (r + 2))
  suffices hstep : ∀ t : ℕ, ∀ (q : ℕ), r + 2 ≤ q + t →
      ∀ (M : (Proj (𝒜sym R (r + 1))).Modules), [M.IsCoherent] →
        Module.Finite R (Cohomology M q) by
    intro q M _
    exact hstep (r + 2) q (by omega) M
  intro t
  induction t with
  | zero =>
    intro q hq M _
    have _ : Subsingleton (Cohomology M q) :=
      Scheme.Modules.hasCohomologicalAmplitude_iff.mp
        (Scheme.hasQuasicoherentCohomologicalDim_iff.mp hdim M) q (by omega)
    infer_instance
  | succ t ih =>
    intro q hq M _
    obtain ⟨k, N, S, hS, hK, hE, hM⟩ := serre_theoremA_projectiveSpace (R := R) (r + 1) M
    have _ : S.X₁.IsCoherent := hK
    have _ : Module.Finite R (Cohomology S.X₁ (q + 1)) := ih (q + 1) (by omega) S.X₁
    have _ : Module.Finite R (Cohomology S.X₂ q) := by
      rw [hE]
      have _ : Module.Finite R (Cohomology (Proj.twistingSheaf (𝒜sym R (r + 1)) (-(k : ℤ))) q) :=
        b.finite_cohomology_twistingSheaf (-(k : ℤ)) q
      exact (Module.Finite.equiv_iff
        (Scheme.Modules.cohomologyBiproductLinearEquiv R
          (fun _ : Fin N ↦ Proj.twistingSheaf (𝒜sym R (r + 1)) (-(k : ℤ))) q)).mpr inferInstance
    have hex := Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R
      (Proj (𝒜sym R (r + 1))) hS q
    rw [← hM]
    exact moduleFinite_of_exact _ _ hex

private lemma subsingleton_cohomology_tensor_of_hasQuasicoherentCohomologicalDim
    {X : Scheme.{u}} {d : ℕ} (hdim : X.HasQuasicoherentCohomologicalDim d)
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] {q : ℕ} (hq : d < q) :
    Subsingleton (Cohomology (M ⊗ N) q) :=
  Scheme.Modules.hasCohomologicalAmplitude_iff.mp
    (Scheme.hasQuasicoherentCohomologicalDim_iff.mp hdim (M ⊗ N)) q hq

/-- **Serre Vanishing on projective space `ℙ^{r+1}_R`** (`R` Noetherian): for every coherent sheaf
`M` on `ℙ^{r+1}_R`, there exists `m₀ : ℤ` such that `H^q(ℙ^{r+1}_R, M ⊗ 𝒪(m)) = 0` for all
`m ≥ m₀` and all `q > 0`. -/
theorem serre_vanishing_projectiveSpace [IsNoetherianRing R] (r : ℕ) :
    ∀ (M : (Proj (𝒜sym R (r + 1))).Modules), [M.IsCoherent] →
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology (M ⊗ Proj.twistingSheaf (𝒜sym R (r + 1)) m) q) := by
  let _ : HasFiniteBiproducts (Proj (𝒜sym R (r + 1))).Modules := Abelian.hasFiniteBiproducts
  let b := Pi.basisFun R (Fin (r + 2))
  have hdim : (Proj (𝒜sym R (r + 1))).HasQuasicoherentCohomologicalDim (r + 1) :=
    b.hasQuasicoherentCohomologicalDim_proj (Fintype.card_fin (r + 2))
  have hcover :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (r + 2) → R) id (by simp)
  have hsingle : ∀ t : ℕ, ∀ (q : ℕ), 0 < q → r + 2 ≤ q + t →
      ∀ (M : (Proj (𝒜sym R (r + 1))).Modules), [M.IsCoherent] →
        ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
          Subsingleton (Cohomology (M ⊗ Proj.twistingSheaf (𝒜sym R (r + 1)) m) q) := by
    intro t
    induction t with
    | zero =>
      intro q _ hq M _
      refine ⟨0, fun m _ ↦ ?_⟩
      exact @subsingleton_cohomology_tensor_of_hasQuasicoherentCohomologicalDim _ _ hdim M
        (Proj.twistingSheaf (𝒜sym R (r + 1)) m) inferInstance
        (Proj.isQuasicoherent_twistingSheaf (𝒜sym R (r + 1)) m) q (by omega)
    | succ t ih =>
      intro q hqpos hq M _
      obtain ⟨k, N, S, hS, hK, hE, hM⟩ := serre_theoremA_projectiveSpace (R := R) (r + 1) M
      have _ : S.X₁.IsCoherent := hK
      obtain ⟨m₁, hm₁⟩ := ih (q + 1) (Nat.succ_pos q) (by omega) S.X₁
      refine ⟨max m₁ ((k : ℤ) - (r + 1 : ℤ)), fun m hm ↦ ?_⟩
      let Om := Proj.twistingSheaf (𝒜sym R (r + 1)) m
      let LOm : InvertibleSheaf (Proj (𝒜sym R (r + 1))) := ⟨Om, inferInstance⟩
      have _ : Om.IsLocallyFree := isLocallyFree_invertibleObj LOm
      have _ : Om.IsFiniteType := isFiniteType_invertibleObj LOm
      have hSm : (S.map (tensorRight Om)).ShortExact :=
        Scheme.Modules.shortExact_map_tensorRight Om hS
      have hsub₁ : Subsingleton (Cohomology (S.X₁ ⊗ Om) (q + 1)) :=
        hm₁ m (le_trans (le_max_left _ _) hm)
      have hsub₂ : Subsingleton (Cohomology (S.X₂ ⊗ Om) q) := by
        rw [hE]
        let eTwist : (⨁ fun _ : Fin N ↦ Proj.twistingSheaf (𝒜sym R (r + 1)) (-(k : ℤ))) ⊗ Om ≅
            ⨁ fun _ : Fin N ↦ Proj.twistingSheaf (𝒜sym R (r + 1)) (-(k : ℤ) + m) :=
          biproductTensorRightIso _ Om ≪≫
            biproduct.mapIso fun _ ↦
              Proj.twistingSheafMonoidalIso (_root_.SymmetricAlgebra.ι R (Fin (r + 2) → R))
                (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (r + 2) → R))
                hcover (-(k : ℤ)) m
        refine (subsingleton_cohomology_congr eTwist q).mpr ?_
        have _ : Subsingleton
            (Cohomology (Proj.twistingSheaf (𝒜sym R (r + 1)) (-(k : ℤ) + m)) q) :=
          b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
            (by rw [Fintype.card_fin]; have := le_trans (le_max_right m₁ _) hm; omega) hqpos
        exact (Equiv.subsingleton_congr (Scheme.Modules.cohomologyBiproductLinearEquiv R
          (fun _ : Fin N ↦ Proj.twistingSheaf (𝒜sym R (r + 1)) (-(k : ℤ) + m)) q).toEquiv).mpr
          inferInstance
      rw [← hM]
      exact Scheme.Modules.subsingleton_cohomology_X₃ hSm q (q + 1) rfl hsub₂ hsub₁
  intro M _
  have hall (q : Fin (r + 1)) :
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
        Subsingleton (Cohomology (M ⊗ Proj.twistingSheaf (𝒜sym R (r + 1)) m) (q.1 + 1)) :=
    hsingle (r + 2) (q.1 + 1) (Nat.succ_pos _) (by omega) M
  choose mf hmf using hall
  refine ⟨Finset.univ.sup' Finset.univ_nonempty mf, fun m hm q hq ↦ ?_⟩
  by_cases hqr : q ≤ r + 1
  · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have hqlt : q' < r + 1 := by omega
    exact hmf ⟨q', hqlt⟩ m
      ((Finset.le_sup' mf (Finset.mem_univ (⟨q', hqlt⟩ : Fin (r + 1)))).trans hm)
  · exact @subsingleton_cohomology_tensor_of_hasQuasicoherentCohomologicalDim _ _ hdim M
      (Proj.twistingSheaf (𝒜sym R (r + 1)) m) inferInstance
      (Proj.isQuasicoherent_twistingSheaf (𝒜sym R (r + 1)) m) q (by omega)

end ProjectiveSpaceSerre

/-! ### 4. Transfer to Proper Schemes with an Ample Invertible Sheaf -/

section ProperAmpleSerre

variable {R : Type u} [CommRing R]

private lemma projectiveSpaceBasicOpen_zero_eq_top :
    projectiveSpaceBasicOpen R 0 0 = ⊤ :=
  le_antisymm le_top (by
    rw [← iSup_projectiveSpaceBasicOpen R 0]
    exact iSup_le fun j ↦ by rw [Fin.eq_zero j])

private def projectiveSpaceZeroChartE2 : Spec (.of (MvPolynomial (Fin 0) R)) ≅ Spec (.of R) where
  hom := Spec.map (CommRingCat.ofHom (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingHom.comp
        (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingHom = RingHom.id _ :=
      RingHom.ext fun x ↦ (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm_apply_apply x
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingHom.comp
        (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun x ↦ (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).apply_symm_apply x
    rw [h, CommRingCat.ofHom_id, Spec.map_id]

private def projectiveSpaceZeroIsoSpec : projectiveSpace R 0 ≅ Spec (.of R) :=
  let e1 : projectiveSpace R 0 ≅ (projectiveSpaceBasicOpen R 0 0 : Scheme.{u}) :=
    (projectiveSpace R 0).topIso.symm ≪≫
      (projectiveSpace R 0).isoOfEq (projectiveSpaceBasicOpen_zero_eq_top (R := R)).symm
  e1 ≪≫ projectiveSpaceChartIsoSpec R 0 0 ≪≫ projectiveSpaceZeroChartE2 (R := R)

private lemma projectiveSpaceZeroIsoSpec_hom_over :
    (projectiveSpaceZeroIsoSpec (R := R)).hom = projectiveSpace R 0 ↘ Spec (.of R) := by
  have he1 : ((projectiveSpace R 0).topIso.symm ≪≫
      (projectiveSpace R 0).isoOfEq (projectiveSpaceBasicOpen_zero_eq_top (R := R)).symm).hom ≫
      (projectiveSpaceBasicOpen R 0 0).ι = 𝟙 (projectiveSpace R 0) := by
    rw [Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι, ← Scheme.topIso_hom,
      Iso.symm_hom, Iso.inv_hom_id]
  have he2 : (projectiveSpaceZeroChartE2 (R := R)).hom =
      Spec (.of (MvPolynomial (Fin 0) R)) ↘ Spec (.of R) := by
    rw [projectiveSpaceZeroChartE2, specOverSpec_over]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.commutes))
  calc (projectiveSpaceZeroIsoSpec (R := R)).hom
      = ((((projectiveSpace R 0).topIso.symm ≪≫
          (projectiveSpace R 0).isoOfEq (projectiveSpaceBasicOpen_zero_eq_top (R := R)).symm).hom ≫
          (projectiveSpaceChartIsoSpec R 0 0).hom)) ≫
          (Spec (.of (MvPolynomial (Fin 0) R)) ↘ Spec (.of R)) := by
            rw [projectiveSpaceZeroIsoSpec, Iso.trans_hom,
              Iso.trans_hom (projectiveSpaceChartIsoSpec R 0 0), ← Category.assoc, he2]
    _ = (((projectiveSpace R 0).topIso.symm ≪≫
          (projectiveSpace R 0).isoOfEq (projectiveSpaceBasicOpen_zero_eq_top (R := R)).symm).hom) ≫
          ((projectiveSpaceBasicOpen R 0 0).ι ≫ (projectiveSpace R 0 ↘ Spec (.of R))) := by
            rw [Category.assoc, comp_over (projectiveSpaceChartIsoSpec R 0 0).hom (Spec (.of R))]
            rfl
    _ = projectiveSpace R 0 ↘ Spec (.of R) := by
            rw [← Category.assoc, he1, Category.id_comp]

private lemma spec_over_spec_self :
    (Spec (.of R) ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) := by
  rw [specOverSpec_over]; exact Spec.map_id (.of R)

private def specGlobalSectionsLinearEquivModuleSpecΓ
    (N : (Spec (.of R)).Modules) : Γ(N, ⊤) ≃ₗ[R] (moduleSpecΓFunctor (R := .of R)).obj N :=
  { toAddEquiv := AddEquiv.refl _
    map_smul' := fun r s ↦ by
      rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
        Scheme.Modules.baseRingToGlobalSections_apply, spec_over_spec_self, Scheme.Hom.id_appTop]
      rfl }

private lemma moduleFinite_cohomology_spec
    (N : (Spec (.of R)).Modules) [N.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology N q) := by
  rcases q with _ | q
  · have hspec : Module.Finite (CommRingCat.of R) (moduleSpecΓFunctor.obj N) :=
      Scheme.Modules.finite_moduleSpecΓ N
    have hΓ : Module.Finite R Γ(N, ⊤) :=
      @Module.Finite.equiv _ _ _ _ _ _ _ _ hspec
        (specGlobalSectionsLinearEquivModuleSpecΓ (R := R) N).symm
    exact Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv R (Spec (.of R)) N).symm
  · have _ : Subsingleton (Cohomology N (q + 1)) :=
      (Scheme.Modules.isCohomologicallyAcyclic_of_isAffine N).subsingleton_cohomology_of_pos
        (Nat.succ_pos q)
    infer_instance

private lemma exists_closedImmersion_to_proj_sym
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) :
    IsClosedImmersion (X ↘ Spec (.of R)) ∨
      ∃ (d : ℕ) (_ : 1 ≤ d) (r : ℕ)
        (j : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (r + 2) → R))),
        IsClosedImmersion j ∧ j.IsOver (Spec (.of R)) ∧
          Nonempty ((L.npow d).obj ≅
            ((InvertibleSheaf.pullback j).obj
              (symTwistingOne R (Fin (r + 2) → R))).obj) := by
  have _ : CompactSpace X := (InvertibleSheaf.isAmple_iff.mp hL).compactSpace
  obtain ⟨d, hd, hva⟩ := (L.isAmple_iff_exists_npow_isVeryAmple R).mp hL
  obtain ⟨n, i, hcl, hio, ⟨eL⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion R).mp hva
  rcases n with _ | r
  · left
    have hcomp : X ↘ Spec (.of R) = i ≫ (projectiveSpaceZeroIsoSpec (R := R)).hom := by
      rw [projectiveSpaceZeroIsoSpec_hom_over, comp_over i (Spec (.of R))]
    rw [hcomp]
    infer_instance
  · right
    let b := Pi.basisFun R (Fin (r + 2))
    let eProj := projSymmetricAlgebraIsoProjectiveSpace b
    let j : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (r + 2) → R)) :=
      i ≫ eProj.inv
    have _ : IsClosedImmersion j := inferInstance
    have _ : j.IsOver (Spec (.of R)) := inferInstance
    have hpb : ((InvertibleSheaf.pullback j).obj (symTwistingOne R (Fin (r + 2) → R))).obj ≅
        ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R (r + 1))).obj := by
      let e1 := (SheafOfModules.isInvertible X).ι.mapIso
        ((InvertibleSheaf.pullbackComp i eProj.inv).app (symTwistingOne R (Fin (r + 2) → R)))
      exact e1.symm
    exact ⟨d, hd, r, j, inferInstance, inferInstance, ⟨eL ≪≫ hpb.symm⟩⟩

/-- **Finite quasi-coherent cohomological dimension for proper schemes with an ample line bundle**:
every proper `R`-scheme carrying an ample invertible sheaf has finite quasi-coherent cohomological
dimension. -/
theorem hasQuasicoherentCohomologicalDim_of_isProper_of_isAmple
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple) :
    ∃ d : ℕ, X.HasQuasicoherentCohomologicalDim d := by
  rcases exists_closedImmersion_to_proj_sym (R := R) L hL with hcl | ⟨_, _, r, j, hcl, _, _⟩
  · have _ : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of R))
    exact ⟨0, Scheme.hasQuasicoherentCohomologicalDim_zero_of_isAffine X⟩
  · refine ⟨r + 1, Scheme.hasQuasicoherentCohomologicalDim_iff.mpr fun M _ ↦ ?_⟩
    have hdim := (Pi.basisFun R (Fin (r + 2))).hasQuasicoherentCohomologicalDim_proj
      (Fintype.card_fin (r + 2))
    rw [← Scheme.Modules.hasCohomologicalAmplitude_pushforward_iff_of_isClosedImmersion j M]
    exact Scheme.hasQuasicoherentCohomologicalDim_iff.mp hdim ((Scheme.Modules.pushforward j).obj M)

/-- **Serre Finiteness Theorem (under standard Lean axioms)**: let `R` be a Noetherian commutative
ring, `X` a proper
`R`-scheme carrying an ample invertible sheaf `L`, and `M` a coherent `𝒪_X`-module. Then
`H^q(X, M)` is a finitely generated `R`-module for every `q : ℕ`. -/
theorem serre_finiteness_of_isAmple [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  rcases exists_closedImmersion_to_proj_sym (R := R) L hL with hcl | ⟨_, _, r, j, hcl, hjo, _⟩
  · have _ : IsNoetherian (Spec (.of R)) := inferInstance
    have _ : IsLocallyNoetherian (Spec (.of R)) := inferInstance
    have _ : (X ↘ Spec (.of R)).IsOver (Spec (.of R)) :=
      ⟨by rw [spec_over_spec_self, Category.comp_id]⟩
    rw [← Scheme.Hom.moduleFinite_cohomology_pushforward_iff (X ↘ Spec (.of R)) R M q]
    exact moduleFinite_cohomology_spec ((Scheme.Modules.pushforward (X ↘ Spec (.of R))).obj M) q
  · have _ : IsLocallyNoetherian (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R
        (Fin (r + 2) → R))) := isLocallyNoetherian_proj_sym (r + 1)
    rw [← Scheme.Hom.moduleFinite_cohomology_pushforward_iff j R M q]
    exact serre_finiteness_projectiveSpace r q ((Scheme.Modules.pushforward j).obj M)

/-- **Serre Vanishing Theorem (under standard Lean axioms)**: let `R` be a Noetherian commutative
ring, `X` a proper
`R`-scheme, `L` an ample invertible sheaf on `X`, and `M` a coherent `𝒪_X`-module. Then there exists
an integer `m₀ : ℤ` such that `H^q(X, M ⊗ L^{⊗ m}) = 0` for every `m ≥ m₀` and every `q > 0`. -/
theorem serre_vanishing_of_isAmple [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (M ⊗ (L.zpow m).obj) q) := by
  rcases exists_closedImmersion_to_proj_sym (R := R) L hL with
      hcl | ⟨d, hd, r, j, hcl, hjo, ⟨eA⟩⟩
  · have _ : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of R))
    refine ⟨0, fun m _ q hq ↦ ?_⟩
    have _ : (L.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObj (L.zpow m)
    exact (Scheme.Modules.isCohomologicallyAcyclic_of_isAffine
      (M ⊗ (L.zpow m).obj)).subsingleton_cohomology_of_pos hq
  · let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (r + 2) → R)
    have _ : IsLocallyNoetherian (Proj 𝒜) := isLocallyNoetherian_proj_sym (r + 1)
    have hstep (N : X.Modules) [N.IsCoherent] :
        ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k → ∀ q : ℕ, 0 < q →
          Subsingleton (Cohomology (N ⊗ ((L.npow d).zpow k).obj) q) := by
      obtain ⟨k₀, hk₀⟩ := serre_vanishing_projectiveSpace (R := R) r
        ((Scheme.Modules.pushforward j).obj N)
      refine ⟨k₀, fun k hk q hq ↦ ?_⟩
      let OkInv : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 k, inferInstance⟩
      let Ok : FiniteLocallyFreeSheaf (Proj 𝒜) :=
        (InvertibleSheaf.toFiniteLocallyFree (Proj 𝒜)).obj OkInv
      have hmk_pb : LineBundleClass.mk ((L.npow d).zpow k) =
          LineBundleClass.mk ((InvertibleSheaf.pullback j).obj OkInv) := by
        obtain ⟨ek⟩ := nonempty_zpow_symTwistingOne_iso (R := R) (r + 1) k
        have hmk_k : LineBundleClass.mk (symTwistingOne R (Fin (r + 2) → R)) ^ k =
            LineBundleClass.mk OkInv := by
          rw [← InvertibleSheaf.mk_zpow]
          exact LineBundleClass.mk_eq_mk_iff.mpr ⟨ek⟩
        rw [InvertibleSheaf.mk_zpow, LineBundleClass.mk_eq_mk_iff.mpr ⟨eA⟩,
          ← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply, ← map_zpow,
          LineBundleClass.pullbackHom_apply, hmk_k, LineBundleClass.pullback_mk]
      obtain ⟨epb⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_pb
      let epb' : ((L.npow d).zpow k).obj ≅ ((FiniteLocallyFreeSheaf.pullback j).obj Ok).obj :=
        epb ≪≫ eqToIso ((InvertibleSheaf.pullback_obj_obj j OkInv).trans
          (FiniteLocallyFreeSheaf.pullback_obj_obj j Ok).symm)
      have hproj : ((Scheme.Modules.pushforward j).obj (N ⊗ ((L.npow d).zpow k).obj)) ≅
          ((Scheme.Modules.pushforward j).obj N) ⊗ Proj.twistingSheaf 𝒜 k :=
        (Scheme.Modules.pushforward j).mapIso
          (whiskerLeftIso N epb' ≪≫ β_ N _) ≪≫
        ((FiniteLocallyFreeSheaf.pushforwardTensorLeftIso j Ok).app N).symm ≪≫
        β_ (Proj.twistingSheaf 𝒜 k) ((Scheme.Modules.pushforward j).obj N)
      have hsub := hk₀ k hk q hq
      have hsub' := (subsingleton_cohomology_congr hproj q).mpr hsub
      exact ((Scheme.Hom.cohomologyPushforwardBaseLinearEquiv j R
        (N ⊗ ((L.npow d).zpow k).obj) q).toEquiv.subsingleton_congr).mp hsub'
    have hrem (b : Fin d) :
        ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k → ∀ q : ℕ, 0 < q →
          Subsingleton (Cohomology ((M ⊗ (L.zpow (b.1 : ℤ)).obj) ⊗ ((L.npow d).zpow k).obj) q) := by
      have _ : (L.zpow (b.1 : ℤ)).obj.IsFinitePresentation :=
        isFinitePresentation_invertibleObj (L.zpow (b.1 : ℤ))
      have _ : (M ⊗ (L.zpow (b.1 : ℤ)).obj).IsCoherent :=
        Scheme.Modules.isCoherent_tensorObj_of_left M (L.zpow (b.1 : ℤ)).obj
      exact hstep (M ⊗ (L.zpow (b.1 : ℤ)).obj)
    choose kf hkf using hrem
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let K : ℤ := Finset.univ.sup' hne kf
    refine ⟨(d : ℤ) * K, fun m hm q hq ↦ ?_⟩
    let qdiv : ℤ := m / (d : ℤ)
    let rmod : ℤ := m % (d : ℤ)
    have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
    have hrmod_nonneg : 0 ≤ rmod := Int.emod_nonneg m hd_pos.ne'
    have hrmod_lt : rmod < (d : ℤ) := Int.emod_lt_of_pos m hd_pos
    have hqdiv_ge : K ≤ qdiv := by
      rw [Int.le_ediv_iff_mul_le hd_pos, mul_comm]
      exact hm
    let b : Fin d := ⟨rmod.toNat, by omega⟩
    have hb_val : (b.1 : ℤ) = rmod := Int.toNat_of_nonneg hrmod_nonneg
    have hdiv_eq : (b.1 : ℤ) + (d : ℤ) * qdiv = m := by
      rw [hb_val]
      exact Int.emod_add_mul_ediv m (d : ℤ)
    have hmk_eq : LineBundleClass.mk (L.zpow m) =
        LineBundleClass.mk ((L.zpow (b.1 : ℤ)).tensorProduct ((L.npow d).zpow qdiv)) := by
      rw [InvertibleSheaf.mk_zpow, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow,
        InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_npow, ← zpow_natCast, ← zpow_mul, ← zpow_add,
        hdiv_eq]
    obtain ⟨em⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_eq
    let eIso : M ⊗ (L.zpow m).obj ≅ (M ⊗ (L.zpow (b.1 : ℤ)).obj) ⊗ ((L.npow d).zpow qdiv).obj :=
      whiskerLeftIso M (em ≪≫ InvertibleSheaf.tensorProductObjIso _ _) ≪≫ (α_ M _ _).symm
    exact (subsingleton_cohomology_congr eIso q).mpr
      (hkf b qdiv ((Finset.le_sup' kf (Finset.mem_univ b)).trans hqdiv_ge) q hq)

/-- **Asymptotic global generation on proper schemes with an ample line bundle**:
for `R` Noetherian, `X` proper over `Spec R`, `L` ample on `X`, and `M` coherent, there exists
`m₀ : ℕ` such that for all `m ≥ m₀`, `M ⊗ L^{⊗ m}` is generated by finitely many global sections. -/
theorem serre_theoremA_of_isAmple [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    [HasFiniteBiproducts X.Modules]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ (N : ℕ) (φ : (⨁ fun _ : Fin N ↦ 𝟙_ X.Modules) ⟶ M ⊗ (L.zpow (m : ℤ)).obj), Epi φ := by
  have _ : CompactSpace X := (InvertibleSheaf.isAmple_iff.mp hL).compactSpace
  have _ : QuasiSeparatedSpace X := (InvertibleSheaf.isAmple_iff.mp hL).quasiSeparatedSpace
  have _ : IsNoetherian (Spec (.of R)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  obtain ⟨d, hd, hva⟩ := (L.isAmple_iff_exists_npow_isVeryAmple R).mp hL
  obtain ⟨r, s, hs, hcl⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace R).mp hva
  have haff (i : Fin (r + 1)) : IsAffineOpen ((L.npow d).obj.nonvanishingLocus (s i)) := by
    rw [← (L.npow d).toProjectiveSpace_preimage_basicOpen (R := R) s hs i]
    exact (isAffineOpen_projectiveSpaceBasicOpen R r i).preimage _
  have hcov : ⨆ i : Fin (r + 1), (L.npow d).obj.nonvanishingLocus (s i) = ⊤ :=
    InvertibleSheaf.isGeneratingSectionFamily_iff.mp hs
  have hrem (b : Fin d) :
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∃ (N : ℕ)
          (φ : (⨁ fun _ : Fin N ↦ 𝟙_ X.Modules) ⟶
            (M ⊗ (L.zpow (b.1 : ℤ)).obj) ⊗ ((L.npow d).zpow (k : ℤ)).obj),
          Epi φ := by
    have _ : (L.zpow (b.1 : ℤ)).obj.IsFinitePresentation :=
      isFinitePresentation_invertibleObj (L.zpow (b.1 : ℤ))
    have hcoh : (M ⊗ (L.zpow (b.1 : ℤ)).obj).IsCoherent :=
      Scheme.Modules.isCoherent_tensorObj_of_left M (L.zpow (b.1 : ℤ)).obj
    have hqf := (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mp hcoh
    have _ : (M ⊗ (L.zpow (b.1 : ℤ)).obj).IsQuasicoherent := hqf.1
    have _ : (M ⊗ (L.zpow (b.1 : ℤ)).obj).IsFiniteType := hqf.2
    exact exists_epi_biproduct_unit_tensor_zpow_of_affine_section_cover
      (L.npow d) s haff hcov (M ⊗ (L.zpow (b.1 : ℤ)).obj)
  choose kf hkf using hrem
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let K : ℕ := Finset.univ.sup' hne kf
  refine ⟨d * K, fun m hm ↦ ?_⟩
  let b : Fin d := ⟨m % d, Nat.mod_lt m (by omega)⟩
  let q : ℕ := m / d
  have hq_ge : K ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm)
  obtain ⟨N, φ, hφ⟩ := hkf b q ((Finset.le_sup' kf (Finset.mem_univ b)).trans hq_ge)
  have hdiv : (b.1 : ℤ) + (d : ℤ) * (q : ℤ) = (m : ℤ) := by
    have hnat : d * q + b.1 = m := Nat.div_add_mod m d
    omega
  have hmk : LineBundleClass.mk ((L.zpow (b.1 : ℤ)).tensorProduct ((L.npow d).zpow (q : ℤ))) =
      LineBundleClass.mk (L.zpow (m : ℤ)) := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
      InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_npow, ← zpow_natCast, ← zpow_mul, ← zpow_add,
      hdiv]
  obtain ⟨em⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let eIso : (M ⊗ (L.zpow (b.1 : ℤ)).obj) ⊗ ((L.npow d).zpow (q : ℤ)).obj ≅
      M ⊗ (L.zpow (m : ℤ)).obj :=
    α_ M _ _ ≪≫ whiskerLeftIso M ((InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ em)
  exact ⟨N, φ ≫ eIso.hom, inferInstance⟩

/-- **Asymptotic surjectivity of global sections along short exact sequences**:
if `0 → M₁ → M₂ → M₃ → 0` is a short exact sequence of coherent sheaves on a proper `R`-scheme
with ample `L`, then `Γ(X, M₂ ⊗ L^{⊗ m}) → Γ(X, M₃ ⊗ L^{⊗ m})` is surjective for all `m ≫ 0`. -/
theorem serre_surjective_sections_of_shortExact [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₁.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      Function.Surjective ((S.g ▷ (L.zpow m).obj).app ⊤) := by
  obtain ⟨m₀, hm₀⟩ := serre_vanishing_of_isAmple (R := R) L hL S.X₁
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have _ : (L.zpow m).obj.IsLocallyFree := isLocallyFree_invertibleObj (L.zpow m)
  have _ : (L.zpow m).obj.IsFiniteType := isFiniteType_invertibleObj (L.zpow m)
  have hSm := Scheme.Modules.shortExact_map_tensorRight (L.zpow m).obj hS
  exact Scheme.Modules.sections_surjective hSm (hm₀ m hm 1 Nat.one_pos)

end ProperAmpleSerre

end AlgebraicGeometry

end
