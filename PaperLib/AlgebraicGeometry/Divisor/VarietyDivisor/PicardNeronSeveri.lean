module

public import PaperLib.AlgebraicGeometry.Divisor.Numerical
public import PaperLib.AlgebraicGeometry.IntersectionNumber.OneCycle
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.Positivity.BaseLocus
public import PaperLib.AlgebraicGeometry.Positivity.Cones
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero

import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurveCohomology
import PaperLib.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Basic
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.RingTheory.UniversallyJapanese
import TauCeti.Topology.KrullDimension.Basic

/-!
# Algebraic and Numerical Equivalence, Néron–Severi Groups, and Positivity Cones

Develops algebraic equivalence $\mathrm{Pic}^0_{\mathrm{alg}}(X)$, the contravariant Néron–Severi
group $\mathrm{NS}(X)$, numerical spaces $N^1(X)_{\mathbb{Z}/\mathbb{Q}/\mathbb{R}}$ and
$N_1(X)_{\mathbb{Z}/\mathbb{R}}$ on `LineBundleClass.oneCycleIntersectionPairing`, the surjection
$\mathrm{NS}(X) \twoheadrightarrow N^1(X)_{\mathbb{Z}}$, positivity cones with Mori duality, and
computations and separating witnesses on $\mathbb{P}^1_k$, under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.NeronSeveri.DirectlyAlgEquiv`, `picAlgZero`, `NeronSeveriGroup`,
  `neronSeveriMk`, and `IsAlgebraicallyEquivalent`.
* `PaperLib.AlgebraicGeometry.NeronSeveri.oneCycleIntersectionBilin`, `numEquivSubgroup`,
  `N1Int`, `N1Rat`, `N1Real`, `N1CurveInt`, `N1CurveReal`, and `IsNumericallyEquivalent`.
* `PaperLib.AlgebraicGeometry.NeronSeveri.moriCone`, `nefCone`, `veryAmpleCone`, `ampleCone`,
  `semiampleCone`, `effectiveCone`, `pseudoeffectiveCone`, and `bigCone`.

## Main results

* `PaperLib.AlgebraicGeometry.NeronSeveri.neronSeveriMk_surjective` and `ker_neronSeveriMk`.
* `PaperLib.AlgebraicGeometry.NeronSeveri.neronSeveriProjectiveLineEquiv`,
  `n1IntProjectiveLineEquiv`, and `n1RealProjectiveLineEquiv`.
* `PaperLib.AlgebraicGeometry.NeronSeveri.projectiveLine_twisting_one_mem_cones`,
  `projectiveLine_twisting_zero_mem_and_notMem_ampleCone`, and
  `projectiveLine_twisting_neg_one_notMem_nef_and_effective`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  doi:10.1007/978-1-4757-3849-0.
* W. Fulton, *Intersection Theory*, Springer, 1998, doi:10.1007/978-1-4612-1700-8.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Springer, 2004,
  doi:10.1007/978-3-642-18808-4.
* S. L. Kleiman, *Toward a Numerical Theory of Ampleness*, Ann. of Math. **84** (1966), 293–344,
  doi:10.2307/1970447.
* J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge University Press,
  1998, doi:10.1017/cbo9780511662560.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme (IdealSheafData)
open AlgebraicGeometry.Scheme.Modules (baseRingToGlobalSections baseRingToGlobalSections_apply
  cohomologyZeroBaseLinearEquiv)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry.NeronSeveri
universe u
noncomputable section

private lemma compactSpace_of_isProper {k : Type u} [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] : CompactSpace X :=
  (quasiCompact_iff_compactSpace (X ↘ Spec (.of k))).mp inferInstance

/-! ### 1. Algebraic Equivalence and the Néron–Severi Group -/
section AlgebraicEquivalence
variable (k : Type u) [Field k]

section FiberSec
variable {X T : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over T (Spec (.of k))]
  (t : Spec (.of k) ⟶ T) (ht : t ≫ (T ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
/-- Constant-fibre section $X \to X \times_k T$ for a $k$-point $t : \mathrm{Spec}\,k \to T$. -/
def fiberSection : X ⟶ pullback (X ↘ Spec (.of k)) (T ↘ Spec (.of k)) :=
  pullback.lift (𝟙 X) ((X ↘ Spec (.of k)) ≫ t)
    (by rw [Category.id_comp, Category.assoc, ht, Category.comp_id])

/-- Definitional unfolding of `fiberSection`. -/
theorem fiberSection_def : fiberSection k t ht = pullback.lift (𝟙 X) ((X ↘ Spec (.of k)) ≫ t)
    (by rw [Category.id_comp, Category.assoc, ht, Category.comp_id]) := by rfl

/-- Composing `fiberSection` with `pullback.fst` recovers `𝟙 X`. -/
@[simp, grind =] theorem fiberSection_fst :
    fiberSection k t ht ≫ pullback.fst (X ↘ Spec (.of k)) (T ↘ Spec (.of k)) = 𝟙 X :=
  pullback.lift_fst _ _ _

/-- Composing `fiberSection` with `pullback.snd` factors through `t`. -/
@[simp, grind =] theorem fiberSection_snd :
    fiberSection k t ht ≫ pullback.snd (X ↘ Spec (.of k)) (T ↘ Spec (.of k)) =
      (X ↘ Spec (.of k)) ≫ t := pullback.lift_snd _ _ _

/-- Naturality of `fiberSection` under $k$-morphisms `f : X ⟶ Y`. -/
theorem fiberSection_comp_pullbackMap {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] (f : X ⟶ Y)
    [hf : Scheme.Hom.IsOver f (Spec (.of k))] :
    fiberSection k t ht ≫ pullback.map (X ↘ Spec (.of k)) (T ↘ Spec (.of k))
      (Y ↘ Spec (.of k)) (T ↘ Spec (.of k)) f (𝟙 T) (𝟙 (Spec (.of k))) (by simp) (by simp) =
      f ≫ fiberSection k t ht := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, fiberSection_fst, Category.id_comp,
      Category.assoc, fiberSection_fst, Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, fiberSection_snd, Category.assoc,
      fiberSection_snd, ← Category.assoc, hf.1]
end FiberSec

section DirectAlg
variable {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
/-- Direct algebraic equivalence over $k$ via a family on $X \times_k T$ for a $k$-variety $T$. -/
def DirectlyAlgEquiv (L₁ L₂ : LineBundleClass X) : Prop :=
  ∃ (T : Scheme.{u}) (_ : Scheme.Over T (Spec (.of k))) (_ : T.IsVarietyOver k)
    (t₀ t₁ : Spec (.of k) ⟶ T) (ht₀ : t₀ ≫ (T ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (ht₁ : t₁ ≫ (T ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (M : LineBundleClass (pullback (X ↘ Spec (.of k)) (T ↘ Spec (.of k)))),
    LineBundleClass.pullback (fiberSection k t₀ ht₀) M = L₁ ∧
      LineBundleClass.pullback (fiberSection k t₁ ht₁) M = L₂

/-- Definitional unfolding of `DirectlyAlgEquiv`. -/
theorem directlyAlgEquiv_def (L₁ L₂ : LineBundleClass X) : DirectlyAlgEquiv k L₁ L₂ =
    ∃ (T : Scheme.{u}) (_ : Scheme.Over T (Spec (.of k))) (_ : T.IsVarietyOver k)
      (t₀ t₁ : Spec (.of k) ⟶ T) (ht₀ : t₀ ≫ (T ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
      (ht₁ : t₁ ≫ (T ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
      (M : LineBundleClass (pullback (X ↘ Spec (.of k)) (T ↘ Spec (.of k)))),
      LineBundleClass.pullback (fiberSection k t₀ ht₀) M = L₁ ∧
        LineBundleClass.pullback (fiberSection k t₁ ht₁) M = L₂ := by rfl

/-- Direct algebraic equivalence is reflexive (witnessed over `Spec k`). -/
theorem DirectlyAlgEquiv.refl (L : LineBundleClass X) : DirectlyAlgEquiv k L L := by
  let _ := (Scheme.instIsSmoothProperVarietyOverSpecSelf (K := k)).toIsVarietyOver
  have hid : 𝟙 (Spec (.of k)) ≫ (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
    rw [Category.id_comp]; exact Spec.map_id (.of k)
  refine ⟨Spec (.of k), inferInstance, inferInstance, 𝟙 _, 𝟙 _, hid, hid,
    LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of k)) (Spec (.of k) ↘ Spec (.of k))) L,
    ?_, ?_⟩ <;> rw [LineBundleClass.pullback_comp, fiberSection_fst, LineBundleClass.pullback_id]

/-- Direct algebraic equivalence is symmetric. -/
theorem DirectlyAlgEquiv.symm {L₁ L₂ : LineBundleClass X} (h : DirectlyAlgEquiv k L₁ L₂) :
    DirectlyAlgEquiv k L₂ L₁ := by
  obtain ⟨T, _, _, t₀, t₁, ht₀, ht₁, M, h₁, h₂⟩ := h
  exact ⟨T, ‹_›, ‹_›, t₁, t₀, ht₁, ht₀, M, h₂, h₁⟩

/-- Direct algebraic equivalence is preserved under inversion. -/
theorem DirectlyAlgEquiv.inv {L₁ L₂ : LineBundleClass X} (h : DirectlyAlgEquiv k L₁ L₂) :
    DirectlyAlgEquiv k L₁⁻¹ L₂⁻¹ := by
  obtain ⟨T, _, _, t₀, t₁, ht₀, ht₁, M, h₁, h₂⟩ := h
  exact ⟨T, ‹_›, ‹_›, t₀, t₁, ht₀, ht₁, M⁻¹, by simp [h₁], by simp [h₂]⟩

/-- Twisting by a fixed class preserves direct algebraic equivalence. -/
theorem DirectlyAlgEquiv.mul_left (A : LineBundleClass X) {L₁ L₂ : LineBundleClass X}
    (h : DirectlyAlgEquiv k L₁ L₂) : DirectlyAlgEquiv k (A * L₁) (A * L₂) := by
  obtain ⟨T, _, _, t₀, t₁, ht₀, ht₁, M, h₁, h₂⟩ := h
  refine ⟨T, ‹_›, ‹_›, t₀, t₁, ht₀, ht₁,
    LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of k)) (T ↘ Spec (.of k))) A * M, ?_, ?_⟩ <;>
    simp [LineBundleClass.pullback_comp, h₁, h₂]

/-- `DirectlyAlgEquiv k L₁ L₂` holds iff `L₁ * L₂⁻¹` is directly algebraically equivalent to `1`. -/
theorem DirectlyAlgEquiv.div_one_iff {L₁ L₂ : LineBundleClass X} :
    DirectlyAlgEquiv k L₁ L₂ ↔ DirectlyAlgEquiv k (L₁ * L₂⁻¹) 1 :=
  ⟨fun h ↦ by simpa [mul_comm, inv_mul_cancel] using h.mul_left k L₂⁻¹,
    fun h ↦ by simpa [mul_comm, mul_inv_cancel_left] using h.mul_left k L₂⟩
end DirectAlg

section ExplicitAlg
variable (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
/-- Subgroup $\mathrm{Pic}^0_{\mathrm{alg}}(X)$ generated by classes directly equivalent to `1`. -/
def picAlgZero : AddSubgroup (Additive (LineBundleClass X)) :=
  AddSubgroup.closure { a : Additive (LineBundleClass X) | DirectlyAlgEquiv k a.toMul 1 }

/-- Definitional unfolding of `picAlgZero`. -/
theorem picAlgZero_def : picAlgZero k X =
    AddSubgroup.closure { a : Additive (LineBundleClass X) | DirectlyAlgEquiv k a.toMul 1 } := by
  rfl

/-- `picAlgZero` equals the subgroup generated by all differences `L₁ * L₂⁻¹`. -/
theorem picAlgZero_eq_closure_diff : picAlgZero k X = AddSubgroup.closure
    { a : Additive (LineBundleClass X) |
      ∃ L₁ L₂, DirectlyAlgEquiv k L₁ L₂ ∧ a = Additive.ofMul (L₁ * L₂⁻¹) } := by
  rw [picAlgZero_def]; congr 1; ext a
  exact ⟨fun ha ↦ ⟨a.toMul, 1, ha, by simp⟩,
    fun ⟨_, _, h, heq⟩ ↦ heq ▸ (DirectlyAlgEquiv.div_one_iff k).mp h⟩

/-- The Néron–Severi group $\mathrm{NS}(X) = \mathrm{Pic}(X)/\mathrm{Pic}^0_{\mathrm{alg}}(X)$. -/
abbrev NeronSeveriGroup : Type (u + 1) := Additive (LineBundleClass X) ⧸ picAlgZero k X

/-- Canonical quotient homomorphism $\mathrm{Pic}(X) \to \mathrm{NS}(X)$. -/
def neronSeveriMk : Additive (LineBundleClass X) →+ NeronSeveriGroup k X :=
  QuotientAddGroup.mk' (picAlgZero k X)

/-- Definitional unfolding of `neronSeveriMk`. -/
theorem neronSeveriMk_def : neronSeveriMk k X = QuotientAddGroup.mk' (picAlgZero k X) := by rfl

/-- `neronSeveriMk` is surjective. -/
theorem neronSeveriMk_surjective : Function.Surjective (neronSeveriMk k X) :=
  QuotientAddGroup.mk'_surjective (picAlgZero k X)

/-- The kernel of `neronSeveriMk` is `picAlgZero`. -/
@[simp, grind =] theorem ker_neronSeveriMk : (neronSeveriMk k X).ker = picAlgZero k X :=
  QuotientAddGroup.ker_mk' (picAlgZero k X)
end ExplicitAlg

section AlgEquivRel
variable {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
/-- Algebraic equivalence: $L_1 \equiv_{\mathrm{alg}} L_2$ iff
$L_1 \otimes L_2^{-1} \in \mathrm{Pic}^0_{\mathrm{alg}}(X)$. -/
def IsAlgebraicallyEquivalent (L₁ L₂ : LineBundleClass X) : Prop :=
  Additive.ofMul (L₁ * L₂⁻¹) ∈ picAlgZero k X

/-- Membership characterization of `IsAlgebraicallyEquivalent`. -/
@[simp, grind =] theorem isAlgebraicallyEquivalent_iff {L₁ L₂ : LineBundleClass X} :
    IsAlgebraicallyEquivalent k L₁ L₂ ↔ Additive.ofMul (L₁ * L₂⁻¹) ∈ picAlgZero k X := Iff.rfl

/-- Direct algebraic equivalence implies algebraic equivalence. -/
theorem IsAlgebraicallyEquivalent.of_directlyAlgEquiv {L₁ L₂ : LineBundleClass X}
    (h : DirectlyAlgEquiv k L₁ L₂) : IsAlgebraicallyEquivalent k L₁ L₂ :=
  AddSubgroup.subset_closure ((DirectlyAlgEquiv.div_one_iff k).mp h)

/-- Algebraic equivalence is compatible with tensor product. -/
theorem IsAlgebraicallyEquivalent.mul {L₁ L₂ M₁ M₂ : LineBundleClass X}
    (hL : IsAlgebraicallyEquivalent k L₁ L₂) (hM : IsAlgebraicallyEquivalent k M₁ M₂) :
    IsAlgebraicallyEquivalent k (L₁ * M₁) (L₂ * M₂) := by
  simpa [IsAlgebraicallyEquivalent, ← ofMul_mul, mul_mul_mul_comm, mul_comm L₂⁻¹ M₂⁻¹] using
    (picAlgZero k X).add_mem hL hM

/-- Algebraic equivalence is compatible with inversion. -/
theorem IsAlgebraicallyEquivalent.inv {L₁ L₂ : LineBundleClass X}
    (h : IsAlgebraicallyEquivalent k L₁ L₂) : IsAlgebraicallyEquivalent k L₁⁻¹ L₂⁻¹ := by
  simpa [IsAlgebraicallyEquivalent, ← ofMul_inv, mul_comm] using (picAlgZero k X).neg_mem h

/-- Algebraic equivalence is compatible with natural powers. -/
theorem IsAlgebraicallyEquivalent.pow {L₁ L₂ : LineBundleClass X}
    (h : IsAlgebraicallyEquivalent k L₁ L₂) (n : ℕ) :
    IsAlgebraicallyEquivalent k (L₁ ^ n) (L₂ ^ n) := by
  simpa [IsAlgebraicallyEquivalent, ← ofMul_pow, mul_pow, inv_pow] using
    (picAlgZero k X).nsmul_mem h n

/-- Algebraic equivalence is compatible with integer powers. -/
theorem IsAlgebraicallyEquivalent.zpow {L₁ L₂ : LineBundleClass X}
    (h : IsAlgebraicallyEquivalent k L₁ L₂) (n : ℤ) :
    IsAlgebraicallyEquivalent k (L₁ ^ n) (L₂ ^ n) := by
  simpa [IsAlgebraicallyEquivalent, ← ofMul_zpow, mul_zpow, inv_zpow] using
    (picAlgZero k X).zsmul_mem h n

/-- A class vanishes in `NeronSeveriGroup k X` iff it lies in `picAlgZero k X`. -/
@[simp, grind =] theorem neronSeveriMk_eq_zero_iff {a : Additive (LineBundleClass X)} :
    neronSeveriMk k X a = 0 ↔ a ∈ picAlgZero k X := QuotientAddGroup.eq_zero_iff a

/-- Two classes agree in `NeronSeveriGroup` iff they are algebraically equivalent. -/
theorem neronSeveriMk_eq_iff {L₁ L₂ : LineBundleClass X} :
    neronSeveriMk k X (Additive.ofMul L₁) = neronSeveriMk k X (Additive.ofMul L₂) ↔
      IsAlgebraicallyEquivalent k L₁ L₂ := by
  rw [← sub_eq_zero, ← map_sub, neronSeveriMk_eq_zero_iff, sub_eq_add_neg, ← ofMul_inv,
    ← ofMul_mul, isAlgebraicallyEquivalent_iff]
end AlgEquivRel

/-- Algebraic equivalence is an equivalence relation on `LineBundleClass X`. -/
theorem equivalence_isAlgebraicallyEquivalent (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] :
    Equivalence (IsAlgebraicallyEquivalent k (X := X)) :=
  ⟨fun _ ↦ by simp,
    fun h ↦ by simpa [IsAlgebraicallyEquivalent, ← ofMul_inv] using (picAlgZero k X).neg_mem h,
    fun h₁ h₂ ↦ by simpa [IsAlgebraicallyEquivalent, ← ofMul_mul, mul_assoc, inv_mul_cancel_left]
      using (picAlgZero k X).add_mem h₁ h₂⟩

section Pullback
variable {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
/-- Pullback along any $k$-morphism preserves direct algebraic equivalence. -/
theorem DirectlyAlgEquiv.pullback {L₁ L₂ : LineBundleClass Y} (h : DirectlyAlgEquiv k L₁ L₂) :
    DirectlyAlgEquiv k (LineBundleClass.pullback f L₁) (LineBundleClass.pullback f L₂) := by
  obtain ⟨T, _, _, t₀, t₁, ht₀, ht₁, M, h₁, h₂⟩ := h
  let fT := pullback.map (X ↘ Spec (.of k)) (T ↘ Spec (.of k))
    (Y ↘ Spec (.of k)) (T ↘ Spec (.of k)) f (𝟙 T) (𝟙 (Spec (.of k))) (by simp) (by simp)
  refine ⟨T, ‹_›, ‹_›, t₀, t₁, ht₀, ht₁, LineBundleClass.pullback fT M, ?_, ?_⟩ <;>
    rw [LineBundleClass.pullback_comp, fiberSection_comp_pullbackMap,
      ← LineBundleClass.pullback_comp] <;> simp [h₁, h₂]

/-- Pullback along any $k$-morphism carries `picAlgZero k Y` into `picAlgZero k X`. -/
theorem picAlgZero_le_comap_pullback :
    picAlgZero k Y ≤ (picAlgZero k X).comap (LineBundleClass.pullbackHom f).toAdditive := by
  rw [picAlgZero_def, AddSubgroup.closure_le]; intro a ha
  have h := ha.pullback k f; rw [LineBundleClass.pullback_one] at h
  change (LineBundleClass.pullbackHom f).toAdditive a ∈ picAlgZero k X
  rw [picAlgZero_def]
  simpa [LineBundleClass.pullbackHom_apply] using AddSubgroup.subset_closure h

/-- Algebraic equivalence is preserved under pullback along any $k$-morphism. -/
theorem IsAlgebraicallyEquivalent.pullback {L₁ L₂ : LineBundleClass Y}
    (h : IsAlgebraicallyEquivalent k L₁ L₂) :
    IsAlgebraicallyEquivalent k (LineBundleClass.pullback f L₁) (LineBundleClass.pullback f L₂) :=
  by simpa [IsAlgebraicallyEquivalent, LineBundleClass.pullbackHom_apply,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_inv] using
    picAlgZero_le_comap_pullback k f h

/-- Contravariant pullback homomorphism $f^* : \mathrm{NS}(Y) \to \mathrm{NS}(X)$. -/
def neronSeveriPullback : NeronSeveriGroup k Y →+ NeronSeveriGroup k X :=
  QuotientAddGroup.map (picAlgZero k Y) (picAlgZero k X)
    (LineBundleClass.pullbackHom f).toAdditive (picAlgZero_le_comap_pullback k f)

/-- Definitional unfolding of `neronSeveriPullback`. -/
theorem neronSeveriPullback_def : neronSeveriPullback k f =
    QuotientAddGroup.map (picAlgZero k Y) (picAlgZero k X)
      (LineBundleClass.pullbackHom f).toAdditive (picAlgZero_le_comap_pullback k f) := by rfl

/-- Action of `neronSeveriPullback` on `neronSeveriMk`. -/
@[simp, grind =] theorem neronSeveriPullback_mk (a : Additive (LineBundleClass Y)) :
    neronSeveriPullback k f (neronSeveriMk k Y a) =
      neronSeveriMk k X (Additive.ofMul (LineBundleClass.pullback f a.toMul)) := by
  rw [neronSeveriPullback_def, neronSeveriMk_def, neronSeveriMk_def, QuotientAddGroup.map_mk']
  exact congrArg (QuotientAddGroup.mk' (picAlgZero k X))
    (congrArg Additive.ofMul (LineBundleClass.pullbackHom_apply f a.toMul))
end Pullback

/-- Functoriality on identities: `(𝟙 X)^* = id` on `NeronSeveriGroup`. -/
@[simp, grind =] theorem neronSeveriPullback_id (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] :
    neronSeveriPullback k (𝟙 X) = AddMonoidHom.id (NeronSeveriGroup k X) := by
  apply AddMonoidHom.ext; intro q; obtain ⟨a, rfl⟩ := neronSeveriMk_surjective k X q; simp

/-- Contravariant functoriality on compositions: `(f ≫ g)^* = f^* ∘ g^*`. -/
@[simp, grind =] theorem neronSeveriPullback_comp {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    (f : X ⟶ Y) (g : Y ⟶ Z) [Scheme.Hom.IsOver f (Spec (.of k))]
    [Scheme.Hom.IsOver g (Spec (.of k))] :
    neronSeveriPullback k (f ≫ g) = (neronSeveriPullback k f).comp (neronSeveriPullback k g) := by
  apply AddMonoidHom.ext; intro q
  obtain ⟨a, rfl⟩ := neronSeveriMk_surjective k Z q; simp [LineBundleClass.pullback_comp]
end AlgebraicEquivalence

/-! ### 2. Concrete Numerical Equivalence and Real Néron–Severi Spaces -/
section NumericalEquivalence
variable (k : Type u) [Field k]
section ExplicitProper
variable (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
/-- Bilinear one-cycle intersection pairing $\mathrm{Pic}(X)\times Z_1(X)\to\mathbb{Z}$. -/
def oneCycleIntersectionBilin :
    Additive (LineBundleClass X) →ₗ[ℤ] Chow.cyclesOfDimension X 1 →ₗ[ℤ] ℤ :=
  let _ : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of k))).mp inferInstance
  LinearMap.mk₂ ℤ (fun a α ↦ LineBundleClass.oneCycleIntersectionPairing k X a α)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [LineBundleClass.oneCycleIntersectionPairing_apply])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [LineBundleClass.oneCycleIntersectionPairing_apply])

/-- Evaluation of `oneCycleIntersectionBilin` on a line-bundle class and a `1`-cycle. -/
@[simp, grind =] theorem oneCycleIntersectionBilin_apply (a : Additive (LineBundleClass X))
    (α : Chow.cyclesOfDimension X 1) : oneCycleIntersectionBilin k X a α =
      let _ : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of k))).mp inferInstance
      LineBundleClass.oneCycleIntersection k X a.toMul α := by
  let _ : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of k))).mp inferInstance
  exact LineBundleClass.oneCycleIntersectionPairing_apply k X a α

/-- Numerically trivial subgroup $\mathrm{Pic}^\tau(X)$ (left radical of the pairing). -/
def numEquivSubgroup : AddSubgroup (Additive (LineBundleClass X)) :=
  (TauCeti.leftRadical (oneCycleIntersectionBilin k X)).toAddSubgroup

/-- Definitional unfolding of `numEquivSubgroup`. -/
theorem numEquivSubgroup_def : numEquivSubgroup k X =
    (TauCeti.leftRadical (oneCycleIntersectionBilin k X)).toAddSubgroup := by rfl

/-- Integral numerical Néron–Severi group $N^1(X)_{\mathbb{Z}}$. -/
abbrev N1Int := TauCeti.LeftNumericalQuotient (oneCycleIntersectionBilin k X)

/-- Rational numerical Néron–Severi space $N^1(X)_{\mathbb{Q}}$. -/
abbrev N1Rat := ℚ ⊗[ℤ] N1Int k X

/-- Real numerical Néron–Severi space $N^1(X)_{\mathbb{R}}$. -/
abbrev N1Real := ℝ ⊗[ℤ] N1Int k X

/-- Integral numerical `1`-cycle group $N_1(X)_{\mathbb{Z}}$. -/
abbrev N1CurveInt := TauCeti.RightNumericalQuotient (oneCycleIntersectionBilin k X)

/-- Real numerical `1`-cycle space $N_1(X)_{\mathbb{R}}$. -/
abbrev N1CurveReal := ℝ ⊗[ℤ] N1CurveInt k X

/-- Canonical quotient map $\mathrm{Pic}(X) \to N^1(X)_{\mathbb{Z}}$. -/
def numClass : Additive (LineBundleClass X) →ₗ[ℤ] N1Int k X :=
  TauCeti.leftNumericalQuotientMk (oneCycleIntersectionBilin k X)

/-- Definitional unfolding of `numClass`. -/
theorem numClass_def :
    numClass k X = TauCeti.leftNumericalQuotientMk (oneCycleIntersectionBilin k X) := by rfl

/-- `numClass` is surjective. -/
theorem numClass_surjective : Function.Surjective (numClass k X) :=
  TauCeti.leftNumericalQuotientMk_surjective (oneCycleIntersectionBilin k X)

/-- Canonical map $\mathrm{Pic}(X) \to N^1(X)_{\mathbb{Q}}$. -/
def qNumClass : Additive (LineBundleClass X) →ₗ[ℤ] N1Rat k X :=
  (TensorProduct.mk ℤ ℚ (N1Int k X) 1).comp (numClass k X)

/-- Evaluation of `qNumClass`. -/
@[simp, grind =] theorem qNumClass_apply (a : Additive (LineBundleClass X)) :
    qNumClass k X a = (1 : ℚ) ⊗ₜ[ℤ] numClass k X a := by rfl

/-- Canonical map $\mathrm{Pic}(X) \to N^1(X)_{\mathbb{R}}$. -/
def rNumClass : Additive (LineBundleClass X) →ₗ[ℤ] N1Real k X :=
  (TensorProduct.mk ℤ ℝ (N1Int k X) 1).comp (numClass k X)

/-- Evaluation of `rNumClass`. -/
@[simp, grind =] theorem rNumClass_apply (a : Additive (LineBundleClass X)) :
    rNumClass k X a = (1 : ℝ) ⊗ₜ[ℤ] numClass k X a := by rfl

/-- Real numerical intersection pairing on $N^1(X)_{\mathbb{R}} \times N_1(X)_{\mathbb{R}}$. -/
def realIntersectionPairing : N1Real k X →ₗ[ℝ] N1CurveReal k X →ₗ[ℝ] ℝ :=
  (TauCeti.numericalPairing (oneCycleIntersectionBilin k X)).baseChangePairing ℝ

/-- Definitional unfolding of `realIntersectionPairing`. -/
theorem realIntersectionPairing_def : realIntersectionPairing k X =
    (TauCeti.numericalPairing (oneCycleIntersectionBilin k X)).baseChangePairing ℝ := by rfl

/-- Evaluation of `realIntersectionPairing` on pure tensors. -/
@[simp, grind =] theorem realIntersectionPairing_tmul_mk (r s : ℝ)
    (a : Additive (LineBundleClass X)) (α : Chow.cyclesOfDimension X 1) :
    realIntersectionPairing k X (r ⊗ₜ[ℤ] numClass k X a)
        (s ⊗ₜ[ℤ] TauCeti.rightNumericalQuotientMk (oneCycleIntersectionBilin k X) α) =
      r * s * (oneCycleIntersectionBilin k X a α : ℝ) := by
  simp [realIntersectionPairing_def, numClass_def, mul_assoc]

/-- The real numerical intersection pairing is unconditionally nondegenerate. -/
theorem realIntersectionPairing_nondegenerate : (realIntersectionPairing k X).Nondegenerate :=
  TauCeti.baseChangePairing_numericalPairing_real_nondegenerate (oneCycleIntersectionBilin k X)
end ExplicitProper

section ImplicitProper
variable {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
/-- Evaluation of `oneCycleIntersectionBilin` on a fundamental `1`-cycle `n • [{x}⁻]`. -/
@[grind =] theorem oneCycleIntersectionBilin_pointCycle
    {x : X} (hx : x ∈ Chow.pointsOfDimension X 1) (n : ℤ) (a : Additive (LineBundleClass X)) :
    oneCycleIntersectionBilin k X a (Chow.pointCycle hx n) =
      n * LineBundleClass.pointClosureIntersection k x a.toMul := by
  let _ := compactSpace_of_isProper (k := k) (X := X)
  rw [oneCycleIntersectionBilin_apply, LineBundleClass.oneCycleIntersection_pointCycle]

/-- Membership in `numEquivSubgroup` via all `1`-cycles. -/
theorem mem_numEquivSubgroup_iff {a : Additive (LineBundleClass X)} : a ∈ numEquivSubgroup k X ↔
    ∀ α : Chow.cyclesOfDimension X 1, oneCycleIntersectionBilin k X a α = 0 :=
  TauCeti.mem_leftRadical_iff (oneCycleIntersectionBilin k X) a

/-- Curve criterion for membership in `numEquivSubgroup`. -/
theorem mem_numEquivSubgroup_iff_forall_pointClosure {a : Additive (LineBundleClass X)} :
    a ∈ numEquivSubgroup k X ↔ ∀ x ∈ Chow.pointsOfDimension X 1,
      LineBundleClass.pointClosureIntersection k x a.toMul = 0 := by
  let _ := compactSpace_of_isProper (k := k) (X := X); rw [mem_numEquivSubgroup_iff]
  refine ⟨fun ha x hx ↦ by simpa using ha (Chow.pointCycle hx 1), fun h α ↦ ?_⟩
  rw [oneCycleIntersectionBilin_apply, LineBundleClass.oneCycleIntersection_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun x ↦ ?_
  by_cases hx : (α : AlgebraicCycle X ℤ) x = 0
  · simp [hx]
  · rw [h x (Chow.mem_cyclesOfDimension_iff.mp α.2 hx), mul_zero]

/-- Numerical equivalence: $L_1 \equiv_{\mathrm{num}} L_2$ iff
$L_1 \otimes L_2^{-1} \in \mathrm{Pic}^\tau(X)$. -/
def IsNumericallyEquivalent (L₁ L₂ : LineBundleClass X) : Prop :=
  Additive.ofMul (L₁ * L₂⁻¹) ∈ numEquivSubgroup k X

/-- Curve criterion for numerical equivalence. -/
theorem isNumericallyEquivalent_iff {L₁ L₂ : LineBundleClass X} :
    IsNumericallyEquivalent k L₁ L₂ ↔ ∀ x ∈ Chow.pointsOfDimension X 1,
      LineBundleClass.pointClosureIntersection k x L₁ =
        LineBundleClass.pointClosureIntersection k x L₂ := by
  rw [IsNumericallyEquivalent, mem_numEquivSubgroup_iff_forall_pointClosure]
  refine forall₂_congr fun x hx ↦ ?_
  rw [toMul_ofMul,
    LineBundleClass.pointClosureIntersection_mul_of_mem_pointsOfDimension_one k hx L₁ L₂⁻¹,
    LineBundleClass.pointClosureIntersection_inv_of_mem_pointsOfDimension_one k hx L₂,
    ← sub_eq_add_neg, sub_eq_zero]

/-- A class vanishes in `N1Int k X` iff it lies in `numEquivSubgroup k X`. -/
@[simp, grind =] theorem numClass_eq_zero_iff {a : Additive (LineBundleClass X)} :
    numClass k X a = 0 ↔ a ∈ numEquivSubgroup k X :=
  TauCeti.leftNumericalQuotientMk_eq_zero_iff (oneCycleIntersectionBilin k X) a

/-- Two classes have equal numerical class iff they are numerically equivalent. -/
theorem numClass_eq_iff {L₁ L₂ : LineBundleClass X} :
    numClass k X (Additive.ofMul L₁) = numClass k X (Additive.ofMul L₂) ↔
      IsNumericallyEquivalent k L₁ L₂ := by
  rw [← sub_eq_zero, ← map_sub, numClass_eq_zero_iff, IsNumericallyEquivalent, sub_eq_add_neg,
    ← ofMul_inv, ← ofMul_mul]
end ImplicitProper

section ProperTorsion
variable (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
/-- Numerical equivalence is an equivalence relation on `LineBundleClass X`. -/
theorem equivalence_isNumericallyEquivalent : Equivalence (IsNumericallyEquivalent k (X := X)) :=
  ⟨fun _ ↦ (isNumericallyEquivalent_iff k).mpr fun _ _ ↦ rfl,
    fun h ↦ (isNumericallyEquivalent_iff k).mpr fun x hx ↦
      ((isNumericallyEquivalent_iff k).mp h x hx).symm,
    fun h₁ h₂ ↦ (isNumericallyEquivalent_iff k).mpr fun x hx ↦
      ((isNumericallyEquivalent_iff k).mp h₁ x hx).trans
        ((isNumericallyEquivalent_iff k).mp h₂ x hx)⟩

/-- Every nonzero torsion subgroup of `Pic(X)` lies inside `numEquivSubgroup k X`. -/
theorem torsionBy_le_numEquivSubgroup {n : ℤ} (hn : n ≠ 0) :
    AddSubgroup.torsionBy (Additive (LineBundleClass X)) n ≤ numEquivSubgroup k X :=
  fun a ha ↦ (mem_numEquivSubgroup_iff k).mpr fun α ↦ (mul_eq_zero.mp (by
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_zsmul, show n • a = 0 from ha]; simp))
    |>.resolve_left hn

/-- If a positive power of a line-bundle class is trivial, then it is numerically trivial. -/
theorem mem_numEquivSubgroup_of_pow_eq_one {L : LineBundleClass X} {n : ℕ} (hn : n ≠ 0)
    (hL : L ^ n = 1) : Additive.ofMul L ∈ numEquivSubgroup k X :=
  torsionBy_le_numEquivSubgroup k X (Int.natCast_ne_zero.mpr hn)
    (show (n : ℤ) • Additive.ofMul L = 0 by rw [natCast_zsmul, ← ofMul_pow, hL, ofMul_one])

/-- `N1Int k X` has no nonzero `ℤ`-torsion. -/
theorem noZeroSMulDivisors_n1Int : NoZeroSMulDivisors ℤ (N1Int k X) where
  eq_zero_or_eq_zero_of_smul_eq_zero {n q} h := by
    by_cases hn : n = 0
    · exact Or.inl hn
    · right; obtain ⟨a, rfl⟩ := numClass_surjective k X q
      rw [← map_zsmul, numClass_eq_zero_iff] at h
      refine (numClass_eq_zero_iff k).mpr ((mem_numEquivSubgroup_iff k).mpr fun α ↦ ?_)
      have hα := (mem_numEquivSubgroup_iff k).mp h α
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hα
      exact (mul_eq_zero.mp hα).resolve_left hn

/-- `N1Int k X` is torsion-free as an additive group. -/
theorem isAddTorsionFree_n1Int : IsAddTorsionFree (N1Int k X) where
  eq_of_nsmul_eq_nsmul_of_addCommute {n} hn {a b} _ h := by
    have _ := noZeroSMulDivisors_n1Int k X
    exact sub_eq_zero.mp ((smul_eq_zero.mp (show (n : ℤ) • (a - b) = 0 by
      rw [smul_sub, natCast_zsmul, natCast_zsmul, h, sub_self])).resolve_left
      (Int.natCast_ne_zero.mpr hn))
end ProperTorsion
end NumericalEquivalence

/-! ### 3. Normalization Invariance and Algebraic-Implies-Numerical Equivalence -/
section AlgebraicImpliesNumerical
variable (k : Type u) [Field k]

private lemma normalization_curve_data {C : Scheme.{u}} [Scheme.Over C (Spec (.of k))]
    [IsIntegral C] [IsProper (C ↘ Spec (.of k))] (hC : topologicalKrullDim C = 1) :
    let gC := C.fromSpecStalk (genericPoint C)
    let _ : Scheme.Over gC.normalization (Spec (.of k)) :=
      ⟨gC.fromNormalization ≫ (C ↘ Spec (.of k))⟩
    IsFinite gC.fromNormalization ∧ IsModification gC.fromNormalization ∧
      IsSchemeTheoreticallyDominant gC.fromNormalization ∧
      gC.normalization.IsCurveOver k ∧ IsRegular gC.normalization := by
  intro gC; have _ := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have _ := compactSpace_of_isProper (k := k) (X := C); have _ : IsNoetherian C := {}
  have hFin : IsFinite gC.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_iff.mpr fun U hU _ ↦ by
      obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = hU.fromSpec ≫ (C ↘ Spec (.of k)) :=
        ⟨_, Spec.map_preimage _⟩
      let _ := φ.hom.toAlgebra
      have : Algebra.FiniteType k Γ(C, U) := (HasRingHomProperty.Spec_iff
        (P := @LocallyOfFiniteType) (φ := φ)).mp (by rw [hφ]; infer_instance)
      have _ := TauCeti.Ring.IsUniversallyJapanese.isJapanese (R := k) Γ(C, U); infer_instance
  let ν := gC.fromNormalization; let W := gC.normalization
  have hMod : IsModification ν := isModification_fromNormalization_fromSpecStalk_genericPoint
  let _ : Scheme.Over W (Spec (.of k)) := ⟨ν ≫ (C ↘ Spec (.of k))⟩
  have _ : IsProper (W ↘ Spec (.of k)) :=
    MorphismProperty.comp_mem _ ν (C ↘ Spec (.of k)) inferInstance inferInstance
  have _ : IrreducibleSpace W := (IsModification.birational ν).irreducibleSpace
  have _ : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  have _ : IsDominant gC := ⟨fun x ↦ (genericPoint_specializes x).mem_closed isClosed_closure
    (subset_closure ⟨IsLocalRing.closedPoint _, C.fromSpecStalk_closedPoint⟩)⟩
  have _ : IsSchemeTheoreticallyDominant gC := .of_isDominant _
  obtain ⟨eBir⟩ := IsModification.birational ν
  have _ : Nonempty eBir.source := ⟨⟨_, eBir.dense_source.nonempty.some_mem⟩⟩
  have _ : Nonempty eBir.target := ⟨⟨_, eBir.dense_target.nonempty.some_mem⟩⟩
  refine ⟨hFin, hMod, Scheme.Hom.isSchemeTheoreticallyDominant_fromNormalization gC, ⟨?_⟩,
    isRegular_normalization_fromSpecStalk_genericPoint hC.le⟩
  rw [← topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (W ↘ Spec (.of k))
      eBir.source.ι.isOpenEmbedding, eBir.iso.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (C ↘ Spec (.of k))
      eBir.target.ι.isOpenEmbedding, hC]

private lemma conductor_subscheme_isFinite_and_isAffine {C W : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
    (hC : topologicalKrullDim C = 1) (ν : W ⟶ C) [IsFinite ν] [IsModification ν] :
    IsFinite (ν.conductor.subscheme ↘ Spec (.of k)) ∧ IsAffine ν.conductor.subscheme := by
  have _ := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have _ := compactSpace_of_isProper (k := k) (X := C); have _ : IsNoetherian C := {}
  obtain ⟨U0, hU0d, -, _⟩ := IsModification.exists_isIso_morphismRestrict (f := ν)
  let C0 := ν.conductor.subscheme; let i0 := ν.conductor.subschemeι
  have hsub : (ν.conductor.support : Set C) ⊆ (U0 : Set C)ᶜ := fun z hz hzU0 ↦ by
    obtain ⟨V, hVa, hzV, hVU0⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := U0) hzU0
    have : IsIso (ν.app V) := (isIso_morphismRestrict_iff_isIso_app ν hVa).mp
      (IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) ‹_› hVU0)
    exact (ν.notMem_support_conductor_iff.mpr
      ⟨⟨V, hVa⟩, hzV, (ConcreteCategory.bijective_of_isIso (ν.app V)).surjective⟩) hz
  have hdim0 : topologicalKrullDim C0 ≤ 0 := by
    rw [← topologicalKrullDim_range_of_isPreimmersion i0, IdealSheafData.range_subschemeι]
    have h3 : topologicalKrullDim ↥(ν.conductor.support : Set C) < 1 :=
      (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans_lt
        (hC ▸ U0.isOpen.topologicalKrullDim_compl_lt hU0d (by rw [hC]; decide))
    cases h : topologicalKrullDim ↥(ν.conductor.support : Set C) with
    | bot => exact bot_le
    | coe d => rw [h] at h3; cases d with
      | top => exact absurd h3 (by decide)
      | coe n => obtain rfl : n = 0 := by have : n < 1 := mod_cast h3; omega
                 rfl
  have _ := LocallyOfFiniteType.isLocallyNoetherian i0
  have _ : IsLocallyArtinian C0 := .of_topologicalKrullDim_le_zero hdim0
  have _ : IsProper (C0 ↘ Spec (.of k)) :=
    MorphismProperty.comp_mem _ i0 (C ↘ Spec (.of k)) inferInstance inferInstance
  have _ : LocallyQuasiFinite (C0 ↘ Spec (.of k)) :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ ↦
      IsDiscrete.univ.mono (Set.subset_univ _)
  have hFin : IsFinite (C0 ↘ Spec (.of k)) :=
    (IsFinite.iff_isProper_and_locallyQuasiFinite (f := C0 ↘ Spec (.of k))).mpr
      ⟨inferInstance, inferInstance⟩
  exact ⟨hFin, isAffine_of_isAffineHom (C0 ↘ Spec (.of k))⟩

private lemma eulerDegree_pullback_fromNormalization_eq {C : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
    (hC : topologicalKrullDim C = 1) (a : LineBundleClass C) :
    let gC := C.fromSpecStalk (genericPoint C)
    let _ : Scheme.Over gC.normalization (Spec (.of k)) :=
      ⟨gC.fromNormalization ≫ (C ↘ Spec (.of k))⟩
    LineBundleClass.eulerDegree k (LineBundleClass.pullback gC.fromNormalization a) =
      LineBundleClass.eulerDegree k a := by
  intro gC _; let ν := gC.fromNormalization; let W := gC.normalization
  obtain ⟨_, _, _, _, hReg⟩ := normalization_curve_data k hC
  obtain ⟨_, _⟩ := conductor_subscheme_isFinite_and_isAffine k hC ν
  have _ := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have _ := compactSpace_of_isProper (k := k) (X := C); have _ : IsNoetherian C := {}
  have _ : Scheme.Hom.IsOver ν (Spec (.of k)) := ⟨rfl⟩
  have _ : C.IsSeparated := ⟨by rw [← terminal.comp_from (C ↘ Spec (.of k))]; infer_instance⟩
  have _ (y : CodimensionOnePoint W) : IsDiscreteValuationRing (W.presheaf.stalk (y : W)) := by
    have := hReg.isRegularLocalRing_stalk y.1; infer_instance
  let C0 := ν.conductor.subscheme; let i0 := ν.conductor.subschemeι
  let OW : W.Modules := SheafOfModules.unit W.ringCatSheaf
  let OC : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let fOW : C.Modules := (Scheme.Modules.pushforward ν).obj OW
  let u : OC ⟶ fOW := SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom
  have _ : Mono u := ν.mono_unitToPushforwardObjUnit; let Q : C.Modules := cokernel u
  have huW : 𝟙_ W.Modules = OW := TauCeti.SheafOfModules.tensorUnit_eq W.sheaf
  have huC : 𝟙_ C.Modules = OC := TauCeti.SheafOfModules.tensorUnit_eq C.sheaf
  have _ : OW.IsQuasicoherent := isQuasicoherent_structureSheaf W
  have _ : OC.IsQuasicoherent := isQuasicoherent_structureSheaf C
  have _ : fOW.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward OW ν
  have hcond (U : C.affineOpens) :
      i0.ker.ideal U ≤ Module.annihilator Γ(C, U) Γ(Q, U) := fun r hr ↦ by
    rw [IdealSheafData.ker_subschemeι] at hr; refine Module.mem_annihilator.mpr fun q ↦ ?_
    obtain ⟨b, rfl⟩ := Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen
      (cokernel.π u : fOW ⟶ Q) U.1 U.2 q
    obtain ⟨c, hc⟩ := (ν.mem_conductor_ideal_iff (U := U) (a := r)).mp hr (b : Γ(W, ν ⁻¹ᵁ U))
    rw [← Scheme.Modules.Hom.app_smul, ← (by rw [pushforward_obj_smul ν OW r b]; exact hc :
      u.app U.1 c = r • b)]
    exact ConcreteCategory.congr_hom (by
      rw [← Scheme.Modules.Hom.comp_app, cokernel.condition, Scheme.Modules.Hom.zero_app] :
        u.app U.1 ≫ (cokernel.π u : fOW ⟶ Q).app U.1 = 0) c
  have _ := Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator i0 Q hcond
  let G0 : C0.Modules := (Scheme.Modules.pullback i0).obj Q
  let eQ : Q ≅ (Scheme.Modules.pushforward i0).obj G0 :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction i0).unit.app Q)
  have _ : G0.IsQuasicoherent := inferInstance; have _ : OW.IsFiniteType := huW ▸ inferInstance
  have hFinQ : FiniteDimensional k (Cohomology Q 0) := by
    have _ := Scheme.Modules.isFiniteType_of_finite_sections Q fun U hU ↦ by
      have := OW.finite_sections_pushforward ν U hU
      let πU : Γ(fOW, U) →ₗ[Γ(C, U)] Γ(Q, U) :=
        { toFun := (cokernel.π u : fOW ⟶ Q).app U, map_add' := map_add _,
          map_smul' r x := Scheme.Modules.Hom.app_smul _ r x }
      exact Module.Finite.of_surjective πU
        (Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen (cokernel.π u : fOW ⟶ Q) U hU)
    have _ := G0.finite_sections_of_isAffineOpen ⊤ (isAffineOpen_top _)
    let _ : Algebra k Γ(C0, ⊤) := (baseRingToGlobalSections k C0).toAlgebra
    have _ : Module.Finite k Γ(C0, ⊤) := (C0 ↘ Spec (.of k)).moduleFinite_appTop
      (RingHom.ext fun r ↦ baseRingToGlobalSections_apply k C0 r)
    have _ : IsScalarTower k Γ(C0, ⊤) Γ(G0, ⊤) := .of_algebraMap_smul fun r x ↦
      (Scheme.Modules.base_smul_globalSections k _ G0 r x).symm
    have _ : Module.Finite k Γ(G0, ⊤) := Module.Finite.trans Γ(C0, ⊤) Γ(G0, ⊤)
    exact (Scheme.Modules.finiteDimensional_cohomology_congr k eQ 0).mpr
      ((Scheme.Hom.moduleFinite_cohomology_pushforward_iff i0 k G0 0).mpr
        (Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k C0 G0).symm))
  have hchi (L : InvertibleSheaf C) :
      Scheme.Modules.eulerCharBelow k W ((InvertibleSheaf.pullback ν).obj L).obj 2 =
        Scheme.Modules.eulerCharBelow k C L.obj 2 + Scheme.Modules.eulerCharBelow k C Q 2 := by
    let E := (InvertibleSheaf.toFixedRankOne C).obj L
    have hEobj : E.obj.obj = L.obj := congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj C L)
    let S := (ShortComplex.cokernelSequence u).map (tensorLeft E.obj.obj)
    have hSL : S.ShortExact :=
      Scheme.Modules.shortExact_map_tensorLeft E.obj.obj (TauCeti.cokernelSequence_shortExact u)
    let e₁ : E.obj.obj ⊗ OC ≅ L.obj :=
      whiskerLeftIso E.obj.obj (eqToIso huC.symm) ≪≫ ρ_ E.obj.obj ≪≫ eqToIso hEobj
    let e₂ : E.obj.obj ⊗ fOW ≅
        (Scheme.Modules.pushforward ν).obj ((InvertibleSheaf.pullback ν).obj L).obj :=
      whiskerLeftIso E.obj.obj ((Scheme.Modules.pushforward ν).mapIso (eqToIso huW.symm)) ≪≫
        FiniteLocallyFreeSheaf.tensorPushforwardUnitIso ν E.obj ≪≫
        (Scheme.Modules.pushforward ν).mapIso (eqToIso (by
          rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hEobj, InvertibleSheaf.pullback_obj_obj]))
    obtain ⟨eTriv⟩ := FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isFinite k
      ((FiniteLocallyFreeSheaf.FixedRank.pullback i0).obj E)
    let ePullTriv : ((FiniteLocallyFreeSheaf.pullback i0).obj E.obj).obj ≅ 𝟙_ C0.Modules :=
      eqToIso (congrArg (·.obj) (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj i0 E).symm) ≪≫
        (Scheme.Modules.isFiniteLocallyFree C0).ι.mapIso
          ((FiniteLocallyFreeSheaf.isConstantRank C0 1).ι.mapIso eTriv) ≪≫
        eqToIso (by rw [ObjectProperty.ι_obj, ObjectProperty.ι_obj,
          FiniteLocallyFreeSheaf.FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj,
          ← SheafOfModules.freeFunctor_obj]) ≪≫
        ((SheafOfModules.freeFunctor (R := C0.ringCatSheaf)).mapIso (Equiv.toIso
          (⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨0⟩, fun ⟨i⟩ ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩ :
            ULift.{u} (Fin 1) ≃ PUnit.{u + 1}))) ≪≫ eqToIso (SheafOfModules.freeFunctor_obj _) ≪≫
        TauCeti.SheafOfModules.freePUnitIsoUnit C0.ringCatSheaf ≪≫
        eqToIso (TauCeti.SheafOfModules.tensorUnit_eq C0.sheaf).symm
    let e₃ : E.obj.obj ⊗ Q ≅ Q := (whiskerLeftIso E.obj.obj eQ) ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i0 E.obj).app G0 ≪≫
      (Scheme.Modules.pushforward i0).mapIso (whiskerRightIso ePullTriv G0 ≪≫ λ_ G0) ≪≫ eQ.symm
    have hFin2 (i : ℕ) : FiniteDimensional k (Cohomology S.X₂ i) :=
      (Scheme.Modules.finiteDimensional_cohomology_congr k e₂ i).mpr
        ((ν.finiteDimensional_cohomology_pushforward_iff_of_isAffineHom k _ i).mpr
          (Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k _ i))
    have hFin1 (i : ℕ) (hi : i < 2) : FiniteDimensional k (Cohomology S.X₁ i) := by
      have _ := hSL.mono_f; have _ := hFin2 i
      have _ : FiniteDimensional k (Cohomology S.X₃ 0) :=
        (Scheme.Modules.finiteDimensional_cohomology_congr k e₃ 0).mpr hFinQ
      match i with
      | 0 => exact Scheme.Modules.finiteDimensional_cohomology_zero_of_mono k C S.f
      | 1 => exact Scheme.Modules.finiteDimensional_cohomology_X₁ k C hSL 0 1 rfl
    have hH1Q : Subsingleton (Cohomology S.X₃ 1) := by
      have _ := Scheme.Modules.subsingleton_cohomology_succ_of_isAffine G0 0
      obtain ⟨e⟩ := i0.nonempty_cohomologyPushforwardLinearEquivOfIsAffineHom k G0 1
      have _ := e.toEquiv.subsingleton
      exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (e₃ ≪≫ eQ) 1).toEquiv.subsingleton
    have hH2W : Subsingleton (Cohomology S.X₂ 2) := by
      have _ := Scheme.Modules.subsingleton_cohomology_of_two_le_of_isCurveOver k
        ((InvertibleSheaf.pullback ν).obj L).obj 2 le_rfl
      obtain ⟨e⟩ := ν.nonempty_cohomologyPushforwardLinearEquivOfIsAffineHom k
        ((InvertibleSheaf.pullback ν).obj L).obj 2
      have _ := e.toEquiv.subsingleton
      exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e₂ 2).toEquiv.subsingleton
    have hadd := Scheme.Modules.eulerCharBelow_eq_add k hSL 2
      (fun i hi _ ↦ hFin1 i hi) (fun i _ ↦ hFin2 i)
      (TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₁ hSL 1 2 rfl hH1Q hH2W)
    change Scheme.Modules.eulerCharBelow k C (E.obj.obj ⊗ fOW) 2 =
      Scheme.Modules.eulerCharBelow k C (E.obj.obj ⊗ OC) 2 +
        Scheme.Modules.eulerCharBelow k C (E.obj.obj ⊗ Q) 2 at hadd
    rw [Scheme.Modules.eulerCharBelow_congr k e₁, Scheme.Modules.eulerCharBelow_congr k e₂,
      Scheme.Modules.eulerCharBelow_congr k e₃,
      ν.eulerCharBelow_pushforward_of_isAffineHom k _ 2] at hadd; exact hadd
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def]
  have h1 := hchi L; have h0 := hchi (InvertibleSheaf.trivial C)
  have eTrivW : ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.trivial C)).obj ≅
      (InvertibleSheaf.trivial W).obj :=
    (Scheme.Modules.pullback ν).mapIso (InvertibleSheaf.trivialObjIsoUnit C) ≪≫
      Scheme.Modules.pullbackObjUnitIso ν ≪≫ (InvertibleSheaf.trivialObjIsoUnit W).symm
  rw [Scheme.Modules.eulerCharBelow_congr k eTrivW] at h0; linarith

private lemma exists_regular_curve_pointClosureIntersection {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {x : X} (hx : x ∈ Chow.pointsOfDimension X 1) :
    ∃ (W : Scheme.{u}) (_ : Scheme.Over W (Spec (.of k))) (_ : W.IsCurveOver k)
      (_ : IsRegular W) (g : W ⟶ X) (_ : Scheme.Hom.IsOver g (Spec (.of k))),
      ∀ a : LineBundleClass X, LineBundleClass.pointClosureIntersection k x a =
        LineBundleClass.eulerDegree k (LineBundleClass.pullback g a) := by
  let ZX := IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  let C := ZX.subscheme; let ι := ZX.subschemeι
  have _ : IsProper (C ↘ Spec (.of k)) :=
    MorphismProperty.comp_mem _ ι (X ↘ Spec (.of k)) inferInstance inferInstance
  have hC : topologicalKrullDim C = 1 := by
    obtain ⟨n, hn, hn1⟩ := Chow.mem_pointsOfDimension.mp hx; obtain rfl : n = 1 := by omega
    rw [← topologicalKrullDim_range_of_isPreimmersion ι, ZX.range_subschemeι,
      IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
      ← TauCeti.height_eq_topologicalKrullDim_closure_singleton, hn]; rfl
  let gC := C.fromSpecStalk (genericPoint C)
  let W := gC.normalization; let ν := gC.fromNormalization
  let _ : Scheme.Over W (Spec (.of k)) := ⟨ν ≫ (C ↘ Spec (.of k))⟩
  obtain ⟨_, _, _, hWcur, hReg⟩ := normalization_curve_data k hC
  refine ⟨W, inferInstance, hWcur, hReg, ν ≫ ι,
    ⟨by change ν ≫ ι ≫ (X ↘ Spec (.of k)) = ν ≫ (C ↘ Spec (.of k))
        rw [(inferInstance : Scheme.Hom.IsOver ι (Spec (.of k))).1]⟩, fun a ↦ ?_⟩
  rw [LineBundleClass.pointClosureIntersection_def, LineBundleClass.intersectionNumber_def,
    ← eulerDegree_pullback_fromNormalization_eq k hC, LineBundleClass.pullback_comp]

private lemma finrank_cohomology_fiberSection_eq_fiberHDim {W T : Scheme.{u}}
    [Scheme.Over W (Spec (.of k))] [Scheme.Over T (Spec (.of k))] [IsProper (W ↘ Spec (.of k))]
    {t : Spec (.of k) ⟶ T} (ht : t ≫ (T ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (N : InvertibleSheaf (pullback (W ↘ Spec (.of k)) (T ↘ Spec (.of k)))) (q : ℕ) :
    Module.finrank k (Cohomology ((InvertibleSheaf.pullback (fiberSection k t ht)).obj N).obj q) =
      AbelianVariety.fiberHDim (pullback.snd (W ↘ Spec (.of k)) (T ↘ Spec (.of k))) N.obj q
        (t (IsLocalRing.closedPoint k)) := by
  let pT := pullback.snd (W ↘ Spec (.of k)) (T ↘ Spec (.of k))
  let s := t (IsLocalRing.closedPoint k); let κ := T.residueField s
  let e_t := Scheme.Spec.mapIso (residueFieldRingEquivOfSection ht).toCommRingCatIso.op
  have he_t : e_t.hom ≫ T.fromSpecResidueField s = t := by
    change Spec.map (residueFieldRingEquivOfSection ht).toCommRingCatIso.hom ≫ _ = t
    rw [show (residueFieldRingEquivOfSection ht).toCommRingCatIso.hom =
      T.descResidueField (Scheme.stalkClosedPointTo t) from
      CommRingCat.hom_ext (RingHom.ext (residueFieldRingEquivOfSection_apply ht))]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k T t
  have hpb1 : IsPullback (fiberSection k (X := W) t ht) (W ↘ Spec (.of k)) pT t :=
    IsPullback.of_right
      (show IsPullback (fiberSection k (X := W) t ht ≫ pullback.fst _ _) (W ↘ Spec (.of k))
          (W ↘ Spec (.of k)) (t ≫ (T ↘ Spec (.of k))) by
        rw [fiberSection_fst, ht]; exact IsPullback.of_horiz_isIso (CommSq.mk (by simp)))
      (fiberSection_snd k t ht)
      (IsPullback.of_hasPullback (W ↘ Spec (.of k)) (T ↘ Spec (.of k)))
  have hpb2 : IsPullback (fiberSection k (X := W) t ht) ((W ↘ Spec (.of k)) ≫ e_t.hom)
      pT (T.fromSpecResidueField s) :=
    hpb1.of_iso (Iso.refl _) (Iso.refl _) e_t (Iso.refl _) (by simp) (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.comp_id, he_t])
  let eW : W ≅ pT.fiber s := hpb2.isoPullback
  let _ : Algebra κ k := (residueFieldRingEquivOfSection ht).toRingHom.toAlgebra
  let _ : Scheme.Over (pT.fiber s) (Spec (.of κ)) := ⟨pT.fiberToSpecResidueField s⟩
  have _ : IsIso (Spec.map (CommRingCat.ofHom (algebraMap κ k))) := inferInstanceAs (IsIso e_t.hom)
  have H : IsPullback eW.hom (W ↘ Spec (.of k)) (pT.fiber s ↘ Spec (.of κ))
      (Spec.map (CommRingCat.ofHom (algebraMap κ k))) :=
    IsPullback.of_horiz_isIso (CommSq.mk (IsPullback.isoPullback_hom_snd hpb2))
  have _ := compactSpace_of_isProper (k := k) (X := W)
  have _ : CompactSpace (pT.fiber s) := eW.hom.homeomorph.compactSpace
  have _ : W.IsSeparated := ⟨by rw [← terminal.comp_from (W ↘ Spec (.of k))]; infer_instance⟩
  have _ : (pT.fiber s).IsSeparated := ⟨by
    rw [show terminal.from (pT.fiber s) = eW.inv ≫ terminal.from W from terminal.hom_ext _ _]
    infer_instance⟩
  have eObj : ((InvertibleSheaf.pullback (fiberSection k t ht)).obj N).obj ≅
      (Scheme.Modules.pullback eW.hom).obj ((Scheme.Modules.pullback (pT.fiberι s)).obj N.obj) :=
    (Scheme.Modules.pullbackCongr (IsPullback.isoPullback_hom_fst hpb2).symm).app N.obj ≪≫
      ((Scheme.Modules.pullbackComp eW.hom (pT.fiberι s)).app N.obj).symm
  rw [Scheme.Modules.finrank_cohomology_congr k eObj q,
    finrank_cohomology_pullback_eq_of_isPullback H _ q, AbelianVariety.fiberHDim_eq]

/-- Directly algebraically equivalent classes have equal intersection with every `1`-dim curve. -/
theorem pointClosureIntersection_eq_of_directlyAlgEquiv {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] {L₁ L₂ : LineBundleClass X}
    (h : DirectlyAlgEquiv k L₁ L₂) {x : X} (hx : x ∈ Chow.pointsOfDimension X 1) :
    LineBundleClass.pointClosureIntersection k x L₁ =
      LineBundleClass.pointClosureIntersection k x L₂ := by
  obtain ⟨T, _, hTvar, t₀, t₁, ht₀, ht₁, M, rfl, rfl⟩ := h
  have : T.IsVarietyOver k := hTvar; have : IsNoetherian T := hTvar.isNoetherian
  have : IsIntegral T := ((Scheme.isVarietyOver_iff k).mp hTvar).1
  obtain ⟨W, _, _, hReg, g, _, hdeg⟩ := exists_regular_curve_pointClosureIntersection k hx
  have : ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) := hReg.isRegularLocalRing_stalk
  rw [hdeg, hdeg]
  let fT := pullback.map (W ↘ Spec (.of k)) (T ↘ Spec (.of k))
    (X ↘ Spec (.of k)) (T ↘ Spec (.of k)) g (𝟙 T) (𝟙 (Spec (.of k))) (by simp) (by simp)
  obtain ⟨N, hN⟩ := LineBundleClass.mk_surjective (LineBundleClass.pullback fT M)
  have hfib (t : Spec (.of k) ⟶ T) (ht : t ≫ (T ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
      LineBundleClass.pullback g (LineBundleClass.pullback (fiberSection k t ht) M) =
        LineBundleClass.mk ((InvertibleSheaf.pullback (fiberSection k t ht)).obj N) := by
    rw [← LineBundleClass.pullback_mk, hN, LineBundleClass.pullback_comp,
      LineBundleClass.pullback_comp, fiberSection_comp_pullbackMap]
  rw [hfib t₀ ht₀, hfib t₁ ht₁, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_eq_finrank_sub, InvertibleSheaf.eulerDegree_eq_finrank_sub,
    finrank_cohomology_fiberSection_eq_fiberHDim k ht₀ N 0,
    finrank_cohomology_fiberSection_eq_fiberHDim k ht₀ N 1,
    finrank_cohomology_fiberSection_eq_fiberHDim k ht₁ N 0,
    finrank_cohomology_fiberSection_eq_fiberHDim k ht₁ N 1]
  have hconst := (AbelianVariety.isConst_chi_and_isOpen_h1_zero_curve_prod N).1
    (t₀ (IsLocalRing.closedPoint k)) (t₁ (IsLocalRing.closedPoint k))
  linarith

section ProperAlgNum
variable (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
/-- Algebraic equivalence implies numerical equivalence:
$\mathrm{Pic}^0_{\mathrm{alg}}(X) \le \mathrm{Pic}^\tau(X)$. -/
theorem picAlgZero_le_numEquivSubgroup : picAlgZero k X ≤ numEquivSubgroup k X := by
  rw [picAlgZero_def, AddSubgroup.closure_le]; intro a ha; change a ∈ numEquivSubgroup k X
  rw [mem_numEquivSubgroup_iff_forall_pointClosure]
  exact fun x hx ↦ by simpa using pointClosureIntersection_eq_of_directlyAlgEquiv k ha hx

/-- Canonical surjection $\mathrm{NS}(X) \twoheadrightarrow N^1(X)_{\mathbb{Z}}$. -/
def neronSeveriToN1Int : NeronSeveriGroup k X →+ N1Int k X :=
  QuotientAddGroup.lift (picAlgZero k X) (numClass k X).toAddMonoidHom fun _ ha ↦
    (numClass_eq_zero_iff k).mpr (picAlgZero_le_numEquivSubgroup k X ha)

/-- Definitional unfolding of `neronSeveriToN1Int`. -/
theorem neronSeveriToN1Int_def : neronSeveriToN1Int k X =
    QuotientAddGroup.lift (picAlgZero k X) (numClass k X).toAddMonoidHom fun _ ha ↦
      (numClass_eq_zero_iff k).mpr (picAlgZero_le_numEquivSubgroup k X ha) := by rfl

/-- The canonical map $\mathrm{NS}(X) \to N^1(X)_{\mathbb{Z}}$ is surjective. -/
theorem neronSeveriToN1Int_surjective : Function.Surjective (neronSeveriToN1Int k X) := fun q ↦ by
  obtain ⟨a, rfl⟩ := numClass_surjective k X q; exact ⟨neronSeveriMk k X a, rfl⟩
end ProperAlgNum
/-- Algebraically equivalent classes on a proper $k$-scheme are numerically equivalent. -/
theorem IsAlgebraicallyEquivalent.isNumericallyEquivalent {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] {L₁ L₂ : LineBundleClass X}
    (h : IsAlgebraicallyEquivalent k L₁ L₂) : IsNumericallyEquivalent k L₁ L₂ :=
  picAlgZero_le_numEquivSubgroup k X h

/-- Evaluation of `neronSeveriToN1Int` on a Néron–Severi class. -/
@[simp, grind =] theorem neronSeveriToN1Int_mk {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (a : Additive (LineBundleClass X)) :
    neronSeveriToN1Int k X (neronSeveriMk k X a) = numClass k X a := by rfl
end AlgebraicImpliesNumerical

/-! ### 4. Positivity Cones and Mori Cone Duality -/
section PositivityCones
variable (k : Type u) [Field k]
/-- The set of effective `1`-cycles on a scheme `X`. -/
def effectiveOneCycles (X : Scheme.{u}) : Set (Chow.cyclesOfDimension X 1) :=
  { α : Chow.cyclesOfDimension X 1 | ∀ x : X, 0 ≤ (α : AlgebraicCycle X ℤ) x }

/-- Membership characterization for `effectiveOneCycles`. -/
@[grind =] theorem mem_effectiveOneCycles_iff {X : Scheme.{u}}
    {α : Chow.cyclesOfDimension X 1} :
    α ∈ effectiveOneCycles X ↔ ∀ x : X, 0 ≤ (α : AlgebraicCycle X ℤ) x := Iff.rfl

/-- Every nonnegative multiple of a fundamental `1`-cycle `[{x}⁻]` is effective. -/
theorem pointCycle_mem_effectiveOneCycles {X : Scheme.{u}} {x : X}
    (hx : x ∈ Chow.pointsOfDimension X 1) {n : ℤ} (hn : 0 ≤ n) :
    Chow.pointCycle hx n ∈ effectiveOneCycles X := fun y ↦ by
  by_cases hy : y = x
  · subst hy; simpa using hn
  · simp [hy]

variable (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
/-- The Mori cone $\mathrm{NE}(X) \subseteq N_1(X)_{\mathbb{R}}$. -/
def moriCone : PointedCone ℝ (N1CurveReal k X) :=
  TauCeti.moriCone (oneCycleIntersectionBilin k X) (effectiveOneCycles X)

/-- Definitional unfolding of `moriCone`. -/
theorem moriCone_def : moriCone k X =
    TauCeti.moriCone (oneCycleIntersectionBilin k X) (effectiveOneCycles X) := by rfl

/-- The nef cone $\mathrm{Nef}(X) \subseteq N^1(X)_{\mathbb{R}}$. -/
def nefCone : PointedCone ℝ (N1Real k X) :=
  TauCeti.nefCone (oneCycleIntersectionBilin k X) (effectiveOneCycles X)

/-- Definitional unfolding of `nefCone`. -/
theorem nefCone_def :
    nefCone k X = TauCeti.nefCone (oneCycleIntersectionBilin k X) (effectiveOneCycles X) := by
  rfl

/-- Membership in `nefCone` via effective `1`-cycles. -/
theorem mem_nefCone_iff {z : N1Real k X} : z ∈ nefCone k X ↔ ∀ α ∈ effectiveOneCycles X,
    0 ≤ TauCeti.realLeftNumericalPairing (oneCycleIntersectionBilin k X) z α :=
  TauCeti.mem_nefCone_iff (oneCycleIntersectionBilin k X)

/-- Membership in `nefCone` is tested on fundamental `1`-cycles `[{x}⁻]`. -/
theorem mem_nefCone_iff_forall_pointClosure {z : N1Real k X} :
    z ∈ nefCone k X ↔ ∀ (x : X) (hx : x ∈ Chow.pointsOfDimension X 1),
      0 ≤ TauCeti.realLeftNumericalPairing (oneCycleIntersectionBilin k X) z
        (Chow.pointCycle hx 1) := by
  classical
  let _ := compactSpace_of_isProper (k := k) (X := X); rw [mem_nefCone_iff]
  refine ⟨fun hz x hx ↦ hz _ (pointCycle_mem_effectiveOneCycles hx zero_le_one), fun hz α hα ↦ ?_⟩
  have hfin := Function.locallyFinsupp.finite_support (α : AlgebraicCycle X ℤ)
  have hmem (x : hfin.toFinset) : x.1 ∈ Chow.pointsOfDimension X 1 :=
    Chow.mem_cyclesOfDimension_iff.mp α.2 (hfin.mem_toFinset.mp x.2)
  have hdecomp : α = ∑ x : hfin.toFinset,
      ((α : AlgebraicCycle X ℤ) x.1) • Chow.pointCycle (hmem x) 1 := by
    apply Subtype.ext; ext y
    rw [← AddSubgroup.subtype_apply (∑ x : hfin.toFinset, _), map_sum,
      Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    simp only [AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul]
    by_cases hy : y ∈ (α : AlgebraicCycle X ℤ).support
    · rw [Finset.sum_eq_single ⟨y, hfin.mem_toFinset.mpr hy⟩]
      · simp
      · rintro ⟨w, _⟩ _ hne; simp [show y ≠ w from fun h ↦ hne (Subtype.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact Function.notMem_support.mp hy
      · rintro ⟨w, hw⟩ _; simp [show y ≠ w from fun h ↦ hy (h ▸ hfin.mem_toFinset.mp hw)]
  rw [hdecomp, map_sum]
  exact Finset.sum_nonneg fun x _ ↦ by
    rw [map_zsmul, zsmul_eq_mul]; exact mul_nonneg (Int.cast_nonneg (hα x.1)) (hz x.1 (hmem x))

/-- An integral line-bundle class is nef iff it pairs nonnegatively with every curve. -/
theorem rNumClass_mem_nefCone_iff {a : Additive (LineBundleClass X)} :
    rNumClass k X a ∈ nefCone k X ↔ ∀ x ∈ Chow.pointsOfDimension X 1,
      0 ≤ LineBundleClass.pointClosureIntersection k x a.toMul := by
  rw [mem_nefCone_iff_forall_pointClosure]; refine forall₂_congr fun x hx ↦ ?_
  rw [rNumClass_apply, numClass_def, TauCeti.realLeftNumericalPairing_tmul_mk, one_mul,
    oneCycleIntersectionBilin_pointCycle, one_mul]; exact Int.cast_nonneg_iff

/-- The very-ample cone $\mathrm{VeryAmp}(X) \subseteq N^1(X)_{\mathbb{R}}$. -/
def veryAmpleCone : ConvexCone ℝ (N1Real k X) := TauCeti.ampleCone (oneCycleIntersectionBilin k X)
  { a : Additive (LineBundleClass X) | a.toMul.IsVeryAmple k }

/-- Definitional unfolding of `veryAmpleCone`. -/
theorem veryAmpleCone_def : veryAmpleCone k X = TauCeti.ampleCone (oneCycleIntersectionBilin k X)
    { a : Additive (LineBundleClass X) | a.toMul.IsVeryAmple k } := by rfl

/-- The numerical class of a very ample line bundle lies in `veryAmpleCone`. -/
theorem rNumClass_mem_veryAmpleCone {L : LineBundleClass X} (hL : L.IsVeryAmple k) :
    rNumClass k X (Additive.ofMul L) ∈ veryAmpleCone k X :=
  TauCeti.tmul_leftNumericalQuotientMk_mem_ampleCone (oneCycleIntersectionBilin k X) hL

/-- The ample cone $\mathrm{Amp}(X) \subseteq N^1(X)_{\mathbb{R}}$. -/
def ampleCone : ConvexCone ℝ (N1Real k X) := TauCeti.ampleCone (oneCycleIntersectionBilin k X)
  { a : Additive (LineBundleClass X) | a.toMul.IsAmple }

/-- Definitional unfolding of `ampleCone`. -/
theorem ampleCone_def : ampleCone k X = TauCeti.ampleCone (oneCycleIntersectionBilin k X)
    { a : Additive (LineBundleClass X) | a.toMul.IsAmple } := by rfl

/-- The numerical class of an ample line bundle lies in `ampleCone`. -/
theorem rNumClass_mem_ampleCone {L : LineBundleClass X} (hL : L.IsAmple) :
    rNumClass k X (Additive.ofMul L) ∈ ampleCone k X :=
  TauCeti.tmul_leftNumericalQuotientMk_mem_ampleCone (oneCycleIntersectionBilin k X) hL

/-- The semiample cone $\mathrm{SemiAmp}(X) \subseteq N^1(X)_{\mathbb{R}}$. -/
def semiampleCone : PointedCone ℝ (N1Real k X) := TauCeti.effectiveCone
  (oneCycleIntersectionBilin k X) { a : Additive (LineBundleClass X) | a.toMul.IsSemiample }

/-- Definitional unfolding of `semiampleCone`. -/
theorem semiampleCone_def : semiampleCone k X = TauCeti.effectiveCone
    (oneCycleIntersectionBilin k X) { a : Additive (LineBundleClass X) | a.toMul.IsSemiample } := by
  rfl

/-- The numerical class of a semiample line bundle lies in `semiampleCone`. -/
theorem rNumClass_mem_semiampleCone {L : LineBundleClass X} (hL : L.IsSemiample) :
    rNumClass k X (Additive.ofMul L) ∈ semiampleCone k X :=
  TauCeti.tmul_leftNumericalQuotientMk_mem_effectiveCone (oneCycleIntersectionBilin k X) hL

/-- The effective cone $\mathrm{Eff}(X) \subseteq N^1(X)_{\mathbb{R}}$. -/
def effectiveCone : PointedCone ℝ (N1Real k X) := TauCeti.effectiveCone
  (oneCycleIntersectionBilin k X) { a : Additive (LineBundleClass X) | a.toMul.HasNonzeroSection }

/-- Definitional unfolding of `effectiveCone`. -/
theorem effectiveCone_def : effectiveCone k X = TauCeti.effectiveCone
    (oneCycleIntersectionBilin k X)
    { a : Additive (LineBundleClass X) | a.toMul.HasNonzeroSection } := by rfl

/-- The numerical class of a class with a nonzero global section lies in `effectiveCone`. -/
theorem rNumClass_mem_effectiveCone {L : LineBundleClass X} (hL : L.HasNonzeroSection) :
    rNumClass k X (Additive.ofMul L) ∈ effectiveCone k X :=
  TauCeti.tmul_leftNumericalQuotientMk_mem_effectiveCone (oneCycleIntersectionBilin k X) hL

section PseudoeffectiveCone
variable [TopologicalSpace (N1Real k X)] [ContinuousAdd (N1Real k X)]
  [ContinuousConstSMul ℝ (N1Real k X)]
/-- The pseudoeffective cone $\overline{\mathrm{Eff}}(X) \subseteq N^1(X)_{\mathbb{R}}$. -/
def pseudoeffectiveCone : PointedCone ℝ (N1Real k X) := TauCeti.pseudoeffectiveCone
  (oneCycleIntersectionBilin k X) { a : Additive (LineBundleClass X) | a.toMul.HasNonzeroSection }

/-- Membership characterization for `pseudoeffectiveCone`. -/
@[simp, grind =] theorem mem_pseudoeffectiveCone_iff {z : N1Real k X} :
    z ∈ pseudoeffectiveCone k X ↔ z ∈ closure (effectiveCone k X : Set (N1Real k X)) :=
  TauCeti.mem_pseudoeffectiveCone_iff (oneCycleIntersectionBilin k X)

/-- $\mathrm{Eff}(X) \le \overline{\mathrm{Eff}}(X)$. -/
theorem effectiveCone_le_pseudoeffectiveCone : effectiveCone k X ≤ pseudoeffectiveCone k X :=
  TauCeti.effectiveCone_le_pseudoeffectiveCone (oneCycleIntersectionBilin k X) _
end PseudoeffectiveCone

section BigCone
variable [TopologicalSpace (N1Real k X)] [IsTopologicalAddGroup (N1Real k X)]
  [ContinuousConstSMul ℝ (N1Real k X)]
/-- The big cone $\mathrm{Big}(X) \subseteq N^1(X)_{\mathbb{R}}$. -/
def bigCone : ConvexCone ℝ (N1Real k X) := TauCeti.bigCone (oneCycleIntersectionBilin k X)
  { a : Additive (LineBundleClass X) | a.toMul.HasNonzeroSection }

/-- Membership characterization for `bigCone`. -/
@[simp, grind =] theorem mem_bigCone_iff {z : N1Real k X} :
    z ∈ bigCone k X ↔ z ∈ interior (effectiveCone k X : Set (N1Real k X)) :=
  TauCeti.mem_bigCone_iff (oneCycleIntersectionBilin k X)

/-- $\mathrm{Big}(X) \subseteq \mathrm{Eff}(X)$. -/
theorem bigCone_subset_effectiveCone : (bigCone k X : Set (N1Real k X)) ⊆ effectiveCone k X :=
  TauCeti.bigCone_subset_effectiveCone (oneCycleIntersectionBilin k X) _

/-- The sum of a big class and a pseudoeffective class is big. -/
theorem add_mem_bigCone_of_mem_pseudoeffectiveCone {x y : N1Real k X} (hx : x ∈ bigCone k X)
    (hy : y ∈ pseudoeffectiveCone k X) : x + y ∈ bigCone k X :=
  TauCeti.add_mem_bigCone_of_mem_pseudoeffectiveCone (oneCycleIntersectionBilin k X) hx hy
end BigCone

/-- **Mori cone duality**: $\mathrm{Nef}(X) = \mathrm{NE}(X)^\vee$. -/
theorem nefCone_eq_dual_moriCone :
    nefCone k X = PointedCone.dual (realIntersectionPairing k X).flip (moriCone k X) :=
  TauCeti.nefCone_eq_dual_moriCone (oneCycleIntersectionBilin k X) (effectiveOneCycles X)

/-- The Mori cone lies in the dual of the nef cone. -/
theorem moriCone_le_dual_nefCone :
    moriCone k X ≤ PointedCone.dual (realIntersectionPairing k X) (nefCone k X) :=
  TauCeti.moriCone_le_dual_nefCone (oneCycleIntersectionBilin k X) (effectiveOneCycles X)

/-- Very ample implies ample: $\mathrm{VeryAmp}(X) \le \mathrm{Amp}(X)$. -/
theorem veryAmpleCone_le_ampleCone : veryAmpleCone k X ≤ ampleCone k X := by
  let _ := compactSpace_of_isProper (k := k) (X := X)
  rw [veryAmpleCone_def, ampleCone_def, TauCeti.ampleCone_def, TauCeti.ampleCone_def,
    ConvexCone.hull_le_iff]
  exact (Set.image_mono (show { a : Additive (LineBundleClass X) | a.toMul.IsVeryAmple k } ⊆
    { a : Additive (LineBundleClass X) | a.toMul.IsAmple } from fun _ h ↦ h.isAmple)).trans
    ConvexCone.subset_hull

/-- Ample implies semiample: $\mathrm{Amp}(X) \subseteq \mathrm{SemiAmp}(X)$. -/
theorem ampleCone_subset_semiampleCone :
    (ampleCone k X : Set (N1Real k X)) ⊆ semiampleCone k X := by
  change ampleCone k X ≤ (semiampleCone k X : ConvexCone ℝ (N1Real k X))
  rw [ampleCone_def, TauCeti.ampleCone_def, ConvexCone.hull_le_iff]
  rintro _ ⟨a, ha, rfl⟩; exact rNumClass_mem_semiampleCone k X ha.isSemiample

/-- Every semiample class has nonnegative intersection with every `1`-dimensional subscheme. -/
theorem pointClosureIntersection_nonneg_of_isSemiample {a : LineBundleClass X}
    (ha : a.IsSemiample) {x : X} (hx : x ∈ Chow.pointsOfDimension X 1) :
    0 ≤ LineBundleClass.pointClosureIntersection k x a := by
  obtain ⟨W, _, _, hReg, g, _, hdeg⟩ := exists_regular_curve_pointClosureIntersection k hx
  have _ (y : CodimensionOnePoint W) : IsDiscreteValuationRing (W.presheaf.stalk (y : W)) := by
    have := hReg.isRegularLocalRing_stalk y.1; infer_instance
  have _ : Fact (∀ y : W, Order.coheight y ≤ 1) :=
    ⟨fun y ↦ Scheme.IsCurveOver.coheight_le_one (k := k) y⟩
  have _ : RelativeDimensionLE 1 (W ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have _ := Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k
    (InvertibleSheaf.trivial W).obj 0
  have _ := Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k
    (InvertibleSheaf.trivial W).obj 1
  obtain ⟨m, hm, hbase⟩ := LineBundleClass.isSemiample_iff.mp (ha.pullback g)
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (LineBundleClass.pullback g a ^ m)
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  obtain ⟨s, hs⟩ := InvertibleSheaf.notMem_baseLocus_iff.mp (show w ∉ L.baseLocus by
    rw [← LineBundleClass.baseLocus_mk L, hL, hbase]; exact Set.notMem_empty w)
  have hnonneg := InvertibleSheaf.eulerDegree_nonneg_of_ne_zero k L s fun h0 ↦ by
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs; exact hs
  have heq : L.eulerDegree k = (m : ℤ) * LineBundleClass.pointClosureIntersection k x a := by
    rw [← LineBundleClass.eulerDegree_mk, hL, hdeg, ← zpow_natCast,
      LineBundleClass.eulerDegree_zpow]
  nlinarith [Int.natCast_pos.mpr hm]

/-- Every semiample class pairs nonnegatively with every effective `1`-cycle. -/
theorem oneCycleIntersectionBilin_nonneg_of_isSemiample {a : Additive (LineBundleClass X)}
    (ha : a.toMul.IsSemiample) {α : Chow.cyclesOfDimension X 1}
    (hα : α ∈ effectiveOneCycles X) : 0 ≤ oneCycleIntersectionBilin k X a α := by
  let _ := compactSpace_of_isProper (k := k) (X := X)
  rw [oneCycleIntersectionBilin_apply, LineBundleClass.oneCycleIntersection_apply]
  refine finsum_nonneg fun x ↦ ?_
  by_cases hx : (α : AlgebraicCycle X ℤ) x = 0
  · simp [hx]
  · exact mul_nonneg (hα x) (pointClosureIntersection_nonneg_of_isSemiample k X ha
      (Chow.mem_cyclesOfDimension_iff.mp α.2 hx))

/-- **Semiample implies nef**: $\mathrm{SemiAmp}(X) \le \mathrm{Nef}(X)$. -/
theorem semiampleCone_le_nefCone : semiampleCone k X ≤ nefCone k X := by
  rw [semiampleCone_def, TauCeti.effectiveCone_def, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩; rw [SetLike.mem_coe, mem_nefCone_iff]; intro α hα
  rw [TauCeti.realLeftNumericalPairing_tmul_mk, one_mul]
  exact Int.cast_nonneg (oneCycleIntersectionBilin_nonneg_of_isSemiample k X ha hα)

/-- **Ample implies nef**: $\mathrm{Amp}(X) \subseteq \mathrm{Nef}(X)$. -/
theorem ampleCone_subset_nefCone : (ampleCone k X : Set (N1Real k X)) ⊆ nefCone k X :=
  (ampleCone_subset_semiampleCone k X).trans (semiampleCone_le_nefCone k X)

/-- **Kleiman boundary inclusion**: $\overline{\mathrm{Amp}(X)} \subseteq \mathrm{Nef}(X)$. -/
theorem closure_ampleCone_subset_nefCone [TopologicalSpace (N1Real k X)]
    (hcont : ∀ α ∈ effectiveOneCycles X, Continuous fun z : N1Real k X ↦
      TauCeti.realLeftNumericalPairing (oneCycleIntersectionBilin k X) z α) :
    closure (ampleCone k X : Set (N1Real k X)) ⊆ nefCone k X :=
  TauCeti.closure_ampleCone_subset_nefCone (oneCycleIntersectionBilin k X)
    (fun _ ha _ hα ↦ oneCycleIntersectionBilin_nonneg_of_isSemiample k X ha.isSemiample hα) hcont

/-- On a nonempty proper $k$-scheme, $\mathrm{SemiAmp}(X) \le \mathrm{Eff}(X)$. -/
theorem semiampleCone_le_effectiveCone [Nonempty X] : semiampleCone k X ≤ effectiveCone k X := by
  rw [semiampleCone_def, TauCeti.effectiveCone_def, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩; obtain ⟨m, hm, hbase⟩ := LineBundleClass.isSemiample_iff.mp ha
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (a.toMul ^ m); obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨s, hs⟩ := InvertibleSheaf.notMem_baseLocus_iff.mp (show x ∉ L.baseLocus by
    rw [← LineBundleClass.baseLocus_mk L, hL, hbase]; exact Set.notMem_empty x)
  have hmem := rNumClass_mem_effectiveCone k X (LineBundleClass.hasNonzeroSection_iff.mpr
    ⟨L, hL, s, fun h0 ↦ by rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs; exact hs⟩)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsmul : (m : ℝ)⁻¹ • rNumClass k X (Additive.ofMul (a.toMul ^ m)) =
      (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk (oneCycleIntersectionBilin k X) a := by
    rw [ofMul_pow, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, inv_mul_cancel₀ hm_pos.ne',
      one_smul, ofMul_toMul, rNumClass_apply, numClass_def]
  change (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk (oneCycleIntersectionBilin k X) a ∈
    effectiveCone k X
  rw [← hsmul]; exact (effectiveCone k X).smul_mem (inv_nonneg.mpr hm_pos.le) hmem
end PositivityCones

/-! ### 5. Concrete Computations and Positivity Witnesses on $\mathbb{P}^1_k$ -/
section ProjectiveLineWitness
variable (k : Type u) [Field k]
/-- The twisting class $\mathcal{O}_{\mathbb{P}^1_k}(d) \in \mathrm{Pic}(\mathbb{P}^1_k)$. -/
def projectiveLineTwisting (d : ℤ) : LineBundleClass (projectiveLine k) := LineBundleClass.mk
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) d,
    inferInstance⟩

/-- The Euler-characteristic degree of $\mathcal{O}_{\mathbb{P}^1_k}(d)$ is $d$. -/
@[simp, grind =] theorem eulerDegree_projectiveLineTwisting (d : ℤ) :
    LineBundleClass.eulerDegree k (projectiveLineTwisting k d) = d := by
  rw [projectiveLineTwisting, LineBundleClass.eulerDegree_mk]
  exact projectiveLine.eulerDegree_twistingSheaf k d

/-- $\mathcal{O}_{\mathbb{P}^1_k}(1)$ is very ample over `k`. -/
theorem isVeryAmple_projectiveLineTwisting_one : (projectiveLineTwisting k 1).IsVeryAmple k := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin 2))
  have heq : projectiveLineTwisting k 1 =
      LineBundleClass.pullback e.hom (LineBundleClass.mk (projectiveSpaceTwistingOne k 1)) := by
    rw [projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, Iso.hom_inv_id, LineBundleClass.pullback_id]; rfl
  rw [heq]; exact LineBundleClass.IsVeryAmple.of_isImmersion e.hom

/-- The generic point of $\mathbb{P}^1_k$ is a `1`-dimensional point. -/
theorem genericPoint_mem_pointsOfDimension_projectiveLine :
    genericPoint (projectiveLine k) ∈ Chow.pointsOfDimension (projectiveLine k) 1 := by
  refine Chow.mem_pointsOfDimension.mpr ⟨1, ?_, rfl⟩
  have h1 : (Order.height (genericPoint (projectiveLine k)) : WithBot ℕ∞) = 1 := by
    rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton,
      genericPoint_spec (projectiveLine k),
      (Homeomorph.Set.univ (projectiveLine k)).isHomeomorph.topologicalKrullDim_eq,
      Scheme.IsCurveOver.topologicalKrullDim_eq_one k]
  exact_mod_cast h1

/-- Intersecting a line-bundle class with $[\mathbb{P}^1_k]$ equals its Euler degree. -/
@[simp, grind =] theorem pointClosureIntersection_genericPoint_projectiveLine
    (a : LineBundleClass (projectiveLine k)) :
    LineBundleClass.pointClosureIntersection k (genericPoint (projectiveLine k)) a =
      LineBundleClass.eulerDegree k a := by
  let Z := IdealSheafData.vanishingIdeal
    ⟨closure {genericPoint (projectiveLine k)}, isClosed_closure⟩
  have _ : Surjective Z.subschemeι := ⟨fun x ↦ by
    have hx : x ∈ (Z.support : Set (projectiveLine k)) := by
      rw [IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
        genericPoint_spec (projectiveLine k)]; exact Set.mem_univ x
    rwa [← Z.range_subschemeι] at hx⟩
  have _ : IsIso Z.subschemeι := isIso_of_isClosedImmersion_of_surjective Z.subschemeι
  have _ := compactSpace_of_isProper (k := k) (X := projectiveLine k)
  have _ : (projectiveLine k).IsSeparated :=
    ⟨by rw [← terminal.comp_from (projectiveLine k ↘ Spec (.of k))]; infer_instance⟩
  rw [LineBundleClass.pointClosureIntersection_def, LineBundleClass.intersectionNumber_def]
  exact LineBundleClass.eulerDegree_pullback_of_isIso Z.subschemeι
    (inferInstance : Scheme.Hom.IsOver Z.subschemeι (Spec (.of k))).1 a

/-- On $\mathbb{P}^1_k$, $\mathrm{Pic}^\tau(\mathbb{P}^1_k) = 0$. -/
@[simp, grind =] theorem numEquivSubgroup_projectiveLine :
    numEquivSubgroup k (projectiveLine k) = ⊥ := by
  rw [eq_bot_iff]; intro a ha; rw [AddSubgroup.mem_bot]
  have hdeg : LineBundleClass.eulerDegree k a.toMul = 0 := by
    have h0 := (mem_numEquivSubgroup_iff_forall_pointClosure k).mp ha
      (genericPoint (projectiveLine k)) (genericPoint_mem_pointsOfDimension_projectiveLine k)
    rwa [pointClosureIntersection_genericPoint_projectiveLine] at h0
  exact (projectiveLine.picardDegreeEquiv k).injective (by
    rw [projectiveLine.picardDegreeEquiv_apply, hdeg, map_zero])

/-- On $\mathbb{P}^1_k$, $\mathrm{Pic}^0_{\mathrm{alg}}(\mathbb{P}^1_k) = 0$. -/
@[simp, grind =] theorem picAlgZero_projectiveLine : picAlgZero k (projectiveLine k) = ⊥ :=
  eq_bot_iff.mpr ((picAlgZero_le_numEquivSubgroup k (projectiveLine k)).trans
    (numEquivSubgroup_projectiveLine k).le)

/-- Explicit isomorphism $\mathrm{NS}(\mathbb{P}^1_k) \simeq_+ \mathbb{Z}$. -/
def neronSeveriProjectiveLineEquiv : NeronSeveriGroup k (projectiveLine k) ≃+ ℤ :=
  ((QuotientAddGroup.quotientAddEquivOfEq (picAlgZero_projectiveLine k)).trans
    QuotientAddGroup.quotientBot).trans (projectiveLine.picardDegreeEquiv k)

/-- Evaluation of `neronSeveriProjectiveLineEquiv` on a Néron–Severi class. -/
@[simp, grind =] theorem neronSeveriProjectiveLineEquiv_mk
    (a : Additive (LineBundleClass (projectiveLine k))) :
    neronSeveriProjectiveLineEquiv k (neronSeveriMk k (projectiveLine k) a) =
      LineBundleClass.eulerDegree k a.toMul := by
  simp only [neronSeveriProjectiveLineEquiv, neronSeveriMk_def, AddEquiv.trans_apply,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  exact projectiveLine.picardDegreeEquiv_apply k a

/-- Action of `(neronSeveriProjectiveLineEquiv k).symm` on `d : ℤ`. -/
@[simp, grind =] theorem neronSeveriProjectiveLineEquiv_symm_apply (d : ℤ) :
    (neronSeveriProjectiveLineEquiv k).symm d =
      neronSeveriMk k (projectiveLine k) (Additive.ofMul (projectiveLineTwisting k d)) := by
  apply (neronSeveriProjectiveLineEquiv k).injective; simp

/-- Explicit isomorphism $N^1(\mathbb{P}^1_k)_{\mathbb{Z}} \simeq_{\mathbb{Z}} \mathbb{Z}$. -/
def n1IntProjectiveLineEquiv : N1Int k (projectiveLine k) ≃ₗ[ℤ] ℤ :=
  (Submodule.quotEquivOfEqBot _ (eq_bot_iff.mpr fun _ ha ↦
    AddSubgroup.mem_bot.mp (numEquivSubgroup_projectiveLine k ▸ ha))).trans
    (projectiveLine.picardDegreeEquiv k).toIntLinearEquiv

/-- Evaluation of `n1IntProjectiveLineEquiv` on a numerical class. -/
@[simp, grind =] theorem n1IntProjectiveLineEquiv_numClass
    (a : Additive (LineBundleClass (projectiveLine k))) :
    n1IntProjectiveLineEquiv k (numClass k (projectiveLine k) a) =
      LineBundleClass.eulerDegree k a.toMul := by
  rw [n1IntProjectiveLineEquiv, LinearEquiv.trans_apply, numClass_def,
    TauCeti.leftNumericalQuotientMk_apply, Submodule.quotEquivOfEqBot_apply_mk]
  exact projectiveLine.picardDegreeEquiv_apply k a

/-- Action of `(n1IntProjectiveLineEquiv k).symm` on `d : ℤ`. -/
@[simp, grind =] theorem n1IntProjectiveLineEquiv_symm_apply (d : ℤ) :
    (n1IntProjectiveLineEquiv k).symm d =
      numClass k (projectiveLine k) (Additive.ofMul (projectiveLineTwisting k d)) := by
  apply (n1IntProjectiveLineEquiv k).injective; simp

/-- Explicit isomorphism $N^1(\mathbb{P}^1_k)_{\mathbb{R}} \simeq_{\mathbb{R}} \mathbb{R}$. -/
def n1RealProjectiveLineEquiv : N1Real k (projectiveLine k) ≃ₗ[ℝ] ℝ :=
  ((n1IntProjectiveLineEquiv k).baseChange ℤ ℝ _ _).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ)

/-- Evaluation of `n1RealProjectiveLineEquiv` on `r ⊗ₜ numClass a`. -/
@[simp, grind =] theorem n1RealProjectiveLineEquiv_tmul_numClass (r : ℝ)
    (a : Additive (LineBundleClass (projectiveLine k))) :
    n1RealProjectiveLineEquiv k (r ⊗ₜ[ℤ] numClass k (projectiveLine k) a) =
      r * (LineBundleClass.eulerDegree k a.toMul : ℝ) := by
  simp [n1RealProjectiveLineEquiv, LinearEquiv.baseChange_tmul, mul_comm]

/-- Evaluation of `n1RealProjectiveLineEquiv` on `rNumClass a`. -/
@[grind =] theorem n1RealProjectiveLineEquiv_rNumClass
    (a : Additive (LineBundleClass (projectiveLine k))) :
    n1RealProjectiveLineEquiv k (rNumClass k (projectiveLine k) a) =
      (LineBundleClass.eulerDegree k a.toMul : ℝ) := by simp [rNumClass_apply]

/-- Action of `(n1RealProjectiveLineEquiv k).symm` on `r : ℝ`. -/
@[simp, grind =] theorem n1RealProjectiveLineEquiv_symm_apply (r : ℝ) :
    (n1RealProjectiveLineEquiv k).symm r =
      r ⊗ₜ[ℤ] numClass k (projectiveLine k) (Additive.ofMul (projectiveLineTwisting k 1)) := by
  apply (n1RealProjectiveLineEquiv k).injective; simp

private lemma n1RealProjectiveLineEquiv_pos_of_mem_ampleCone {z : N1Real k (projectiveLine k)}
    (hz : z ∈ ampleCone k (projectiveLine k)) : 0 < n1RealProjectiveLineEquiv k z := by
  let posCone : ConvexCone ℝ (N1Real k (projectiveLine k)) :=
    { carrier := { w | 0 < n1RealProjectiveLineEquiv k w }
      smul_mem' c hc w hw := by simpa [map_smul, smul_eq_mul] using mul_pos hc hw
      add_mem' w₁ hw₁ w₂ hw₂ := by simpa [map_add] using add_pos hw₁ hw₂ }
  refine (show ampleCone k (projectiveLine k) ≤ posCone by
    rw [ampleCone_def, TauCeti.ampleCone_def, ConvexCone.hull_le_iff]; rintro _ ⟨a, ha, rfl⟩
    change 0 < n1RealProjectiveLineEquiv k (rNumClass k (projectiveLine k) a)
    rw [n1RealProjectiveLineEquiv_rNumClass]
    have ha_eq : a.toMul = projectiveLineTwisting k (LineBundleClass.eulerDegree k a.toMul) := by
      have h := (projectiveLine.picardDegreeEquiv k).symm_apply_apply a
      rw [projectiveLine.picardDegreeEquiv_apply, projectiveLine.picardDegreeEquiv_symm_apply] at h
      exact (Additive.ofMul.injective (by simpa [projectiveLineTwisting] using h)).symm
    change a.toMul.IsAmple at ha; rw [ha_eq, projectiveLineTwisting] at ha
    exact Int.cast_pos.mpr ((projectiveLine.isAmple_twistingSheaf_iff k _).mp ha)) hz

private lemma n1RealProjectiveLineEquiv_nonneg_of_mem_effectiveCone
    {z : N1Real k (projectiveLine k)} (hz : z ∈ effectiveCone k (projectiveLine k)) :
    0 ≤ n1RealProjectiveLineEquiv k z := by
  let nonnegCone : PointedCone ℝ (N1Real k (projectiveLine k)) :=
    Submodule.comap ((n1RealProjectiveLineEquiv k).toLinearMap.restrictScalars {r : ℝ // 0 ≤ r})
      (PointedCone.positive ℝ ℝ)
  refine (show effectiveCone k (projectiveLine k) ≤ nonnegCone by
    rw [effectiveCone_def, TauCeti.effectiveCone_def, Submodule.span_le]; rintro _ ⟨a, ha, rfl⟩
    change 0 ≤ n1RealProjectiveLineEquiv k (rNumClass k (projectiveLine k) a)
    rw [n1RealProjectiveLineEquiv_rNumClass]
    obtain ⟨L, hL, s, hs⟩ := LineBundleClass.hasNonzeroSection_iff.mp ha
    have _ : RelativeDimensionLE 1 (projectiveLine k ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
    have _ := Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k
      (InvertibleSheaf.trivial (projectiveLine k)).obj 0
    have _ := Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k
      (InvertibleSheaf.trivial (projectiveLine k)).obj 1
    exact Int.cast_nonneg (by
      rw [← hL, LineBundleClass.eulerDegree_mk]
      exact InvertibleSheaf.eulerDegree_nonneg_of_ne_zero k L s hs)) hz

/-- On $\mathbb{P}^1_k$, $\mathcal{O}(1)$ lies in all five positivity cones. -/
theorem projectiveLine_twisting_one_mem_cones :
    let z := rNumClass k (projectiveLine k) (Additive.ofMul (projectiveLineTwisting k 1))
    z ∈ veryAmpleCone k (projectiveLine k) ∧ z ∈ ampleCone k (projectiveLine k) ∧
      z ∈ semiampleCone k (projectiveLine k) ∧ z ∈ nefCone k (projectiveLine k) ∧
      z ∈ effectiveCone k (projectiveLine k) := by
  have hva := rNumClass_mem_veryAmpleCone k (projectiveLine k)
    (isVeryAmple_projectiveLineTwisting_one k)
  have hamp := veryAmpleCone_le_ampleCone k (projectiveLine k) hva
  have hsa := ampleCone_subset_semiampleCone k (projectiveLine k) hamp
  exact ⟨hva, hamp, hsa, semiampleCone_le_nefCone k (projectiveLine k) hsa,
    semiampleCone_le_effectiveCone k (projectiveLine k) hsa⟩

/-- On $\mathbb{P}^1_k$, $\mathcal{O}(0)$ is semiample, nef, effective, and not ample. -/
theorem projectiveLine_twisting_zero_mem_and_notMem_ampleCone :
    let z := rNumClass k (projectiveLine k) (Additive.ofMul (projectiveLineTwisting k 0))
    z ∈ semiampleCone k (projectiveLine k) ∧ z ∈ nefCone k (projectiveLine k) ∧
      z ∈ effectiveCone k (projectiveLine k) ∧ z ∉ ampleCone k (projectiveLine k) := by
  have hzero : rNumClass k (projectiveLine k) (Additive.ofMul (projectiveLineTwisting k 0)) = 0 :=
    (n1RealProjectiveLineEquiv k).injective (by simp)
  refine ⟨hzero ▸ (semiampleCone k (projectiveLine k)).zero_mem,
    hzero ▸ (nefCone k (projectiveLine k)).zero_mem,
    hzero ▸ (effectiveCone k (projectiveLine k)).zero_mem, fun hamp ↦ ?_⟩
  have hpos := n1RealProjectiveLineEquiv_pos_of_mem_ampleCone k hamp
  rw [hzero, map_zero] at hpos; exact lt_irrefl 0 hpos

/-- On $\mathbb{P}^1_k$, $\mathcal{O}(-1)$ lies in neither `nefCone` nor `effectiveCone`. -/
theorem projectiveLine_twisting_neg_one_notMem_nef_and_effective :
    let z := rNumClass k (projectiveLine k) (Additive.ofMul (projectiveLineTwisting k (-1)))
    z ∉ nefCone k (projectiveLine k) ∧ z ∉ effectiveCone k (projectiveLine k) := by
  refine ⟨fun hnef ↦ ?_, fun heff ↦ ?_⟩
  · have h0 := (rNumClass_mem_nefCone_iff k (projectiveLine k)).mp hnef
      (genericPoint (projectiveLine k)) (genericPoint_mem_pointsOfDimension_projectiveLine k)
    simp at h0
  · have h0 := n1RealProjectiveLineEquiv_nonneg_of_mem_effectiveCone k heff; simp at h0; linarith
end ProjectiveLineWitness

end
end PaperLib.AlgebraicGeometry.NeronSeveri
