module

public import PaperLib.AlgebraicGeometry.Picard.Ample
public import TauCeti.AlgebraicGeometry.Cohomology.Spec
public import TauCeti.AlgebraicGeometry.Curves.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.HighDegree
public import TauCeti.AlgebraicGeometry.LineBundle.SerreDuality

import Mathlib.Algebra.MvPolynomial.Coeff
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Ample Absorption, Kodaira Twist Vanishing, and Syzygy Cohomology Descent

In Koszul and Leray spectral sequences attached to complete intersections of high multidegree,
tensor products of auxiliary globally generated line bundles appear alongside large powers of a
fixed ample class. This module develops unconditional Serre–Picard ample absorption, Kodaira–Serre
canonical vanishing, uniform globally generated twist vanishing, long-exact cohomology
subadditivity, and syzygy cohomology descent on arbitrary schemes, together with sharp positive and
negative witnesses on spectra of fields, projective lines, and regular proper curves.

## Main declarations

* `LineBundleClass.IsGloballyGenerated`, `LineBundleClass.isGloballyGenerated_mk_iff`,
  `LineBundleClass.isGloballyGenerated_one`, `LineBundleClass.IsGloballyGenerated.mul`,
  `LineBundleClass.IsGloballyGenerated.pow`, `LineBundleClass.IsGloballyGenerated.pullback`,
  `LineBundleClass.IsAmple.mul_isGloballyGenerated`: globally generated Picard classes, permanence,
  and absorption into the ample cone.
* `Scheme.SatisfiesKodairaVanishing`, `Scheme.HasUniformTwistVanishing`,
  `LineBundleClass.IsAmple.exists_forall_ge_mul_isAmple`,
  `LineBundleClass.IsAmple.exists_forall_ge_inv_mul_globallyGenerated_isAmple`,
  `Scheme.SatisfiesKodairaVanishing.hasUniformTwistVanishing`: Serre–Picard ample absorption and
  uniform globally generated twist vanishing from Kodaira vanishing.
* `Scheme.Modules.finrank_cohomology_X₃_le_add`,
  `Scheme.HasUniformTwistVanishing.exists_forall_ge_subsingleton_of_syzygyStep`,
  `Scheme.HasUniformTwistVanishing.exists_forall_ge_finrank_le_of_syzygyStep`: long-exact `finrank`
  subadditivity and uniform syzygy twist descent.
* `Scheme.satisfiesKodairaVanishing_spec_field`,
  `projectiveLine.isGloballyGenerated_twistingSheaf_iff`, `projectiveLine.isGloballyGenerated_iff`,
  `projectiveLine.satisfiesKodairaVanishing`, `projectiveLine.hasUniformTwistVanishing`,
  `projectiveLine.not_satisfiesKodairaVanishing_neg_three`,
  `Scheme.satisfiesKodairaVanishing_of_curve`,
  `Scheme.exists_not_hasUniformTwistVanishing_puncturedPlane_rat`: unconditional instances and
  sharpness witnesses on `Spec K`, `ℙ¹_K`, `𝔸²_ℚ \ {0}`, and regular proper curves.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace MonoidalCategory Order
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### Globally generated invertible sheaves and Picard classes -/

namespace InvertibleSheaf

section GlobalGenerationPermanence

variable {X Y : Scheme.{u}}

/-- The tensor product of two globally generated invertible sheaves is globally generated. -/
theorem IsGloballyGenerated.tensorProduct {L M : InvertibleSheaf X}
    (hL : L.IsGloballyGenerated) (hM : M.IsGloballyGenerated) :
    (InvertibleSheaf.tensorProduct L M).IsGloballyGenerated := by
  rw [isGloballyGenerated_iff] at hL hM ⊢; intro x
  obtain ⟨s, hxs⟩ := hL x; obtain ⟨t, hxt⟩ := hM x
  exact ⟨tmulSection L M ⊤ s t, (nonvanishingLocus_tmulSection L M ⊤ s t).symm ▸ ⟨hxs, hxt⟩⟩

/-- Pulling back a globally generated invertible sheaf along `f : Y ⟶ X` preserves global
generation. -/
theorem IsGloballyGenerated.pullback (f : Y ⟶ X) {L : InvertibleSheaf X}
    (hL : L.IsGloballyGenerated) : ((InvertibleSheaf.pullback f).obj L).IsGloballyGenerated := by
  rw [isGloballyGenerated_iff] at hL ⊢; intro y; obtain ⟨s, hfy⟩ := hL (f.base y)
  let s' : Γ(((InvertibleSheaf.pullback f).obj L).obj, ⊤) := f.pullbackSections L.obj ⊤ s
  have hnv : ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus s' =
      f ⁻¹ᵁ L.obj.nonvanishingLocus s := nonvanishingLocus_pullbackSections f L ⊤ s
  exact ⟨s', hnv.symm ▸ hfy⟩

end GlobalGenerationPermanence

end InvertibleSheaf

namespace LineBundleClass

section GloballyGeneratedPicard

variable {X Y : Scheme.{u}}

/-- A Picard class `g ∈ Pic(X)` is **globally generated** if every invertible `𝒪_X`-module `L`
representing `g` (`mk L = g`) is globally generated. -/
def IsGloballyGenerated (g : LineBundleClass X) : Prop :=
  ∀ L : InvertibleSheaf X, LineBundleClass.mk L = g → L.IsGloballyGenerated

/-- Definitional expansion of `LineBundleClass.IsGloballyGenerated`. -/
theorem isGloballyGenerated_def (g : LineBundleClass X) :
    g.IsGloballyGenerated = ∀ L, LineBundleClass.mk L = g → L.IsGloballyGenerated := by rfl

/-- Unpacking characterization of `LineBundleClass.IsGloballyGenerated`. -/
@[grind =]
theorem isGloballyGenerated_iff {g : LineBundleClass X} :
    g.IsGloballyGenerated ↔ ∀ L, LineBundleClass.mk L = g → L.IsGloballyGenerated := Iff.rfl

/-- For any invertible sheaf `L`, the Picard class `mk L ∈ Pic(X)` is globally generated if and
only if `L` is globally generated. -/
@[simp, grind =]
theorem isGloballyGenerated_mk_iff {L : InvertibleSheaf X} :
    (LineBundleClass.mk L).IsGloballyGenerated ↔ L.IsGloballyGenerated := by
  rw [isGloballyGenerated_iff]
  refine ⟨fun h ↦ h L rfl, fun h M hM ↦ ?_⟩
  obtain ⟨e⟩ := mk_eq_mk_iff.mp hM
  exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mpr h

/-- The trivial Picard class `1 = [𝒪_X] ∈ Pic(X)` is globally generated on every scheme `X`. -/
@[simp]
theorem isGloballyGenerated_one : (1 : LineBundleClass X).IsGloballyGenerated :=
  mk_trivial (X := X) ▸
    isGloballyGenerated_mk_iff.mpr (InvertibleSheaf.isGloballyGenerated_trivial X)

/-- Globally generated Picard classes are closed under multiplication in `Pic(X)`. -/
theorem IsGloballyGenerated.mul {g₁ g₂ : LineBundleClass X}
    (hg₁ : g₁.IsGloballyGenerated) (hg₂ : g₂.IsGloballyGenerated) :
    (g₁ * g₂).IsGloballyGenerated := by
  obtain ⟨L₁, rfl⟩ := mk_surjective g₁; obtain ⟨L₂, rfl⟩ := mk_surjective g₂
  exact (mk_tensorProduct L₁ L₂) ▸ isGloballyGenerated_mk_iff.mpr
    ((isGloballyGenerated_mk_iff.mp hg₁).tensorProduct (isGloballyGenerated_mk_iff.mp hg₂))

/-- Globally generated Picard classes are closed under nonnegative integer powers `g ^ n`. -/
theorem IsGloballyGenerated.pow {g : LineBundleClass X} (hg : g.IsGloballyGenerated) :
    ∀ n : ℕ, (g ^ n).IsGloballyGenerated
  | 0 => pow_zero g ▸ isGloballyGenerated_one
  | _ + 1 => pow_succ g _ ▸ (hg.pow _).mul hg

/-- Finite products of globally generated Picard classes are globally generated. -/
theorem isGloballyGenerated_prod {ι : Type*} (s : Finset ι) {f : ι → LineBundleClass X}
    (hf : ∀ i ∈ s, (f i).IsGloballyGenerated) :
    (∏ i ∈ s, f i).IsGloballyGenerated := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isGloballyGenerated_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pulling back a globally generated Picard class along `f : Y ⟶ X` preserves global generation. -/
theorem IsGloballyGenerated.pullback (f : Y ⟶ X) {g : LineBundleClass X}
    (hg : g.IsGloballyGenerated) : (LineBundleClass.pullback f g).IsGloballyGenerated := by
  obtain ⟨L, rfl⟩ := mk_surjective g
  exact (pullback_mk f L).symm ▸ isGloballyGenerated_mk_iff.mpr
    ((isGloballyGenerated_mk_iff.mp hg).pullback f)

/-- Global generation of Picard classes is invariant under scheme isomorphisms `e : Y ≅ X`. -/
@[grind =]
theorem isGloballyGenerated_pullbackMulEquiv_iff (e : Y ≅ X) {g : LineBundleClass X} :
    (pullbackMulEquiv e g).IsGloballyGenerated ↔ g.IsGloballyGenerated := by
  refine ⟨fun h ↦ ?_, fun h ↦ pullbackMulEquiv_apply e g ▸ h.pullback e.hom⟩
  have h' := h.pullback e.inv
  rwa [pullbackMulEquiv_apply, pullback_comp, e.inv_hom_id, pullback_id] at h'

/-- Multiplying an ample Picard class `a ∈ Pic(X)` on the right by a globally generated class
`g ∈ Pic(X)` yields an ample class `a * g`. -/
theorem IsAmple.mul_isGloballyGenerated {a g : LineBundleClass X}
    (ha : a.IsAmple) (hg : g.IsGloballyGenerated) :
    (a * g).IsAmple := by
  obtain ⟨M, rfl⟩ := mk_surjective g
  exact ha.mul_of_isGloballyGenerated (isGloballyGenerated_mk_iff.mp hg)

/-- Multiplying a globally generated Picard class `g ∈ Pic(X)` on the right by an ample class
`a ∈ Pic(X)` yields an ample class `g * a`. -/
theorem IsAmple.isGloballyGenerated_mul {a g : LineBundleClass X}
    (ha : a.IsAmple) (hg : g.IsGloballyGenerated) :
    (g * a).IsAmple :=
  mul_comm a g ▸ ha.mul_isGloballyGenerated hg

/-- **Unconditional Serre–Picard ample absorption.** For every ample class `a ∈ Pic(X)` on an
arbitrary scheme `X` and every fixed class `d ∈ Pic(X)`, there exists an integer threshold
`n₀ ≥ 1` such that `d * a ^ n` is ample for all `n ≥ n₀`. -/
theorem IsAmple.exists_forall_ge_mul_isAmple {a : LineBundleClass X} (ha : a.IsAmple)
    (d : LineBundleClass X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ ⦃n : ℕ⦄, n₀ ≤ n → (d * a ^ n).IsAmple := by
  obtain ⟨F, rfl⟩ := mk_surjective d
  obtain ⟨N, -, hgen⟩ := ha.exists_forall_ge_isGloballyGenerated F
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), fun n hn ↦ ?_⟩
  obtain ⟨M, hM⟩ := mk_surjective (a ^ (n - 1) * LineBundleClass.mk F)
  have hgg : (a ^ (n - 1) * LineBundleClass.mk F).IsGloballyGenerated :=
    hM ▸ isGloballyGenerated_mk_iff.mpr (hgen (n - 1) (by omega) M hM).1
  have hprod : a * (a ^ (n - 1) * LineBundleClass.mk F) = LineBundleClass.mk F * a ^ n := by
    rw [mul_comm (LineBundleClass.mk F), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact hprod ▸ ha.mul_isGloballyGenerated hgg

/-- **Uniform globally generated Serre–Picard ample absorption.** Given an ample class `a ∈ Pic(X)`
and arbitrary classes `ω, d ∈ Pic(X)` on any scheme `X`, there exists a threshold `n₀ ≥ 1`
(independent of `g`) such that `ω⁻¹ * (d * a ^ n * g)` is ample for every globally generated class
`g ∈ Pic(X)` and every `n ≥ n₀`. -/
theorem IsAmple.exists_forall_ge_inv_mul_globallyGenerated_isAmple {a : LineBundleClass X}
    (ha : a.IsAmple) (ω d : LineBundleClass X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated →
      ∀ ⦃n : ℕ⦄, n₀ ≤ n → (ω⁻¹ * (d * a ^ n * g)).IsAmple := by
  obtain ⟨n₀, hn₀, hamp⟩ := ha.exists_forall_ge_mul_isAmple (ω⁻¹ * d)
  refine ⟨n₀, hn₀, fun {g} hg n hn ↦ ?_⟩
  have heq : ω⁻¹ * (d * a ^ n * g) = (ω⁻¹ * d * a ^ n) * g := by simp only [mul_assoc]
  exact heq ▸ (hamp hn).mul_isGloballyGenerated hg

end GloballyGeneratedPicard

end LineBundleClass

/-! ### Kodaira canonical vanishing and uniform globally generated twist vanishing -/

namespace Scheme

section KodairaAndUniformTwist

/-- Given a scheme `X` and a distinguished Picard class `ω ∈ Pic(X)`, `(X, ω)` **satisfies Kodaira
canonical vanishing** if for every invertible `𝒪_X`-module `L` such that `ω⁻¹ * mk L` is ample and
every degree `i > 0`, the Zariski sheaf cohomology group `Hⁱ(X, L)` is a subsingleton (`0`). -/
def SatisfiesKodairaVanishing (X : Scheme.{u}) (ω : LineBundleClass X) : Prop :=
  ∀ (L : InvertibleSheaf X), (ω⁻¹ * LineBundleClass.mk L).IsAmple →
    ∀ ⦃i : ℕ⦄, 0 < i → Subsingleton (Scheme.Modules.Cohomology L.obj i)

/-- Definitional expansion of `Scheme.SatisfiesKodairaVanishing`. -/
theorem satisfiesKodairaVanishing_def (X : Scheme.{u}) (ω : LineBundleClass X) :
    SatisfiesKodairaVanishing X ω = ∀ L, (ω⁻¹ * LineBundleClass.mk L).IsAmple →
      ∀ ⦃i : ℕ⦄, 0 < i → Subsingleton (Scheme.Modules.Cohomology L.obj i) := by rfl

/-- Unpacking characterization of `Scheme.SatisfiesKodairaVanishing`. -/
@[grind =]
theorem satisfiesKodairaVanishing_iff {X : Scheme.{u}} {ω : LineBundleClass X} :
    SatisfiesKodairaVanishing X ω ↔ ∀ L, (ω⁻¹ * LineBundleClass.mk L).IsAmple →
      ∀ ⦃i : ℕ⦄, 0 < i → Subsingleton (Scheme.Modules.Cohomology L.obj i) := Iff.rfl

/-- Equivalent adjoint formulation of `SatisfiesKodairaVanishing`: `(X, ω)` satisfies Kodaira
canonical vanishing if and only if for every ample class `a ∈ Pic(X)`, every representative `L` of
`ω * a`, and every `i > 0`, `Hⁱ(X, L)` vanishes. -/
theorem satisfiesKodairaVanishing_iff_forall_isAmple {X : Scheme.{u}} {ω : LineBundleClass X} :
    SatisfiesKodairaVanishing X ω ↔
      ∀ {a : LineBundleClass X}, a.IsAmple → ∀ (L : InvertibleSheaf X),
        LineBundleClass.mk L = ω * a → ∀ ⦃i : ℕ⦄, 0 < i →
          Subsingleton (Scheme.Modules.Cohomology L.obj i) := by
  rw [satisfiesKodairaVanishing_iff]
  refine ⟨fun h {a} ha L hL i hi ↦ h L (by rw [hL, inv_mul_cancel_left]; exact ha) hi,
    fun h L hL i hi ↦ h hL L (mul_inv_cancel_left ω (LineBundleClass.mk L)).symm hi⟩

/-- A scheme `X` **has uniform globally generated twist vanishing** if for every ample class
`a ∈ Pic(X)` and every fixed class `d ∈ Pic(X)` there exists a positive threshold `n₀ ≥ 1`
(depending only on `a` and `d`) such that for every globally generated class `g ∈ Pic(X)`, every
`n ≥ n₀`, every invertible sheaf `L` of class `d * a ^ n * g`, and every `i > 0`, `Hⁱ(X, L)` is a
subsingleton. -/
def HasUniformTwistVanishing (X : Scheme.{u}) : Prop :=
  ∀ {a : LineBundleClass X}, a.IsAmple → ∀ (d : LineBundleClass X),
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated →
      ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (L : InvertibleSheaf X),
        LineBundleClass.mk L = d * a ^ n * g →
          ∀ ⦃i : ℕ⦄, 0 < i → Subsingleton (Scheme.Modules.Cohomology L.obj i)

/-- Definitional expansion of `Scheme.HasUniformTwistVanishing`. -/
theorem hasUniformTwistVanishing_def (X : Scheme.{u}) :
    HasUniformTwistVanishing X = ∀ {a : LineBundleClass X}, a.IsAmple → ∀ d,
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated → ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∀ L, LineBundleClass.mk L = d * a ^ n * g →
          ∀ ⦃i : ℕ⦄, 0 < i → Subsingleton (Scheme.Modules.Cohomology L.obj i) := by rfl

/-- Unpacking characterization of `Scheme.HasUniformTwistVanishing`. -/
@[grind =]
theorem hasUniformTwistVanishing_iff {X : Scheme.{u}} :
    HasUniformTwistVanishing X ↔ ∀ {a : LineBundleClass X}, a.IsAmple → ∀ d,
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated → ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∀ L, LineBundleClass.mk L = d * a ^ n * g →
          ∀ ⦃i : ℕ⦄, 0 < i → Subsingleton (Scheme.Modules.Cohomology L.obj i) := Iff.rfl

/-- **Kodaira canonical vanishing unconditionally implies uniform globally generated twist
vanishing** on every scheme `X`. -/
theorem SatisfiesKodairaVanishing.hasUniformTwistVanishing {X : Scheme.{u}}
    {ω : LineBundleClass X} (hK : SatisfiesKodairaVanishing X ω) :
    HasUniformTwistVanishing X := by
  rw [hasUniformTwistVanishing_iff]
  intro a ha d
  obtain ⟨n₀, hn₀, hamp⟩ := ha.exists_forall_ge_inv_mul_globallyGenerated_isAmple ω d
  exact ⟨n₀, hn₀, fun {g} hg n hn L hL i hi ↦
    satisfiesKodairaVanishing_iff.mp hK L (hL ▸ hamp hg hn) hi⟩

/-- Specialization of `HasUniformTwistVanishing` to multidegree twists `∏ r, (g r) ^ (b r)` by a
finite family of globally generated Picard classes with a
single threshold `n₀` independent of `g` and `b`. -/
theorem HasUniformTwistVanishing.exists_forall_ge_subsingleton_prod_pow {X : Scheme.{u}}
    (hU : HasUniformTwistVanishing X) {a : LineBundleClass X} (ha : a.IsAmple)
    (d : LineBundleClass X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {ι : Type*} (s : Finset ι) (g : ι → LineBundleClass X),
      (∀ r ∈ s, (g r).IsGloballyGenerated) → ∀ (b : ι → ℕ),
        ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (L : InvertibleSheaf X),
          LineBundleClass.mk L = d * a ^ n * (∏ r ∈ s, g r ^ b r) →
            ∀ ⦃i : ℕ⦄, 0 < i → Subsingleton (Scheme.Modules.Cohomology L.obj i) := by
  obtain ⟨n₀, hn₀, hvan⟩ := hasUniformTwistVanishing_iff.mp hU ha d
  exact ⟨n₀, hn₀, fun s g hg b n hn L hL i hi ↦
    hvan (LineBundleClass.isGloballyGenerated_prod s fun r hr ↦ (hg r hr).pow (b r)) hn L hL hi⟩

/-- Over any nontrivial commutative base ring `R`, uniform globally generated twist vanishing forces
both `Subsingleton (Hⁱ(X, L))` and `Module.finrank R Hⁱ(X, L) = 0` above `n₀`. -/
theorem HasUniformTwistVanishing.exists_forall_ge_finrank_cohomology_eq_zero
    (R : Type u) [CommRing R] [Nontrivial R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (hU : HasUniformTwistVanishing X) {a : LineBundleClass X} (ha : a.IsAmple)
    (d : LineBundleClass X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated →
      ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (L : InvertibleSheaf X),
        LineBundleClass.mk L = d * a ^ n * g → ∀ ⦃i : ℕ⦄, 0 < i →
          Subsingleton (Scheme.Modules.Cohomology L.obj i) ∧
            finrank R (Scheme.Modules.Cohomology L.obj i) = 0 := by
  obtain ⟨n₀, hn₀, hvan⟩ := hasUniformTwistVanishing_iff.mp hU ha d
  refine ⟨n₀, hn₀, fun {g} hg n hn L hL i hi ↦ ?_⟩
  have hsub : Subsingleton (Scheme.Modules.Cohomology L.obj i) := hvan hg hn L hL hi
  exact ⟨hsub, Module.finrank_zero_of_subsingleton⟩

/-- Over any nontrivial commutative base ring `R`, Kodaira canonical vanishing forces both
`Subsingleton (Hⁱ(X, L))` and `Module.finrank R Hⁱ(X, L) = 0` above `n₀`. -/
theorem SatisfiesKodairaVanishing.exists_forall_ge_finrank_cohomology_eq_zero
    (R : Type u) [CommRing R] [Nontrivial R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {ω a : LineBundleClass X} (hK : SatisfiesKodairaVanishing X ω) (ha : a.IsAmple)
    (d : LineBundleClass X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated → ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ L, LineBundleClass.mk L = d * a ^ n * g → ∀ ⦃i : ℕ⦄, 0 < i →
        Subsingleton (Scheme.Modules.Cohomology L.obj i) ∧
          finrank R (Scheme.Modules.Cohomology L.obj i) = 0 :=
  HasUniformTwistVanishing.exists_forall_ge_finrank_cohomology_eq_zero R
    hK.hasUniformTwistVanishing ha d

end KodairaAndUniformTwist

/-! ### Long-exact cohomology dimension subadditivity and syzygy twist descent -/

namespace Modules

section LongExactSubadditivity

/-- Along `0 → M₁ → M₂ → M₃ → 0`, vanishing of `Hⁱ(M₂)` and `Hⁱ⁺¹(M₁)` implies `Hⁱ(M₃) = 0`. -/
theorem subsingleton_cohomology_X₃_succ {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (i : ℕ) (h₂ : Subsingleton (Cohomology S.X₂ i))
    (h₁ : Subsingleton (Cohomology S.X₁ (i + 1))) : Subsingleton (Cohomology S.X₃ i) :=
  subsingleton_cohomology_X₃ hS i (i + 1) rfl h₂ h₁

/-- **Long-exact dimension subadditivity.** For any short exact sequence `0 → M₁ → M₂ → M₃ → 0` of
`𝒪_X`-modules on a scheme `X` over a field `K` with `Hⁱ(X, M₂)`, `Hⁱ(X, M₃)`, and `Hⁱ⁺¹(X, M₁)`
finite-dimensional over `K`, one has
`dim_K Hⁱ(X, M₃) ≤ dim_K Hⁱ(X, M₂) + dim_K Hⁱ⁺¹(X, M₁)`. -/
theorem finrank_cohomology_X₃_le_add (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {S : ShortComplex X.Modules} (hS : S.ShortExact) (i : ℕ)
    [FiniteDimensional K (Cohomology S.X₂ i)]
    [FiniteDimensional K (Cohomology S.X₃ i)]
    [FiniteDimensional K (Cohomology S.X₁ (i + 1))] :
    finrank K (Cohomology S.X₃ i) ≤
      finrank K (Cohomology S.X₂ i) + finrank K (Cohomology S.X₁ (i + 1)) := by
  let γ := _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear K X S.g i
  let δ := cohomologyδBaseLinear K X hS i (i + 1) rfl
  have hex : Function.Exact γ δ := exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K X hS i
  have hdim₃ : finrank K (Cohomology S.X₃ i) =
      finrank K (LinearMap.range γ) + finrank K (LinearMap.range δ) := by
    have hr := LinearMap.finrank_range_add_finrank_ker δ
    rw [hex.linearMap_ker_eq, add_comm] at hr
    exact hr.symm
  exact hdim₃.trans_le (Nat.add_le_add (LinearMap.finrank_range_le γ) (Submodule.finrank_le _))

/-- Vanishing of `Hⁱ` on every summand of a finite biproduct `⨁ r, E r` implies vanishing of
`Hⁱ(X, ⨁ r, E r)`. -/
theorem subsingleton_cohomology_biproduct {X : Scheme.{u}} {ι : Type*} [Finite ι]
    (E : ι → X.Modules) [HasBiproduct E] (i : ℕ)
    (hE : ∀ r : ι, Subsingleton (Cohomology (E r) i)) :
    Subsingleton (Cohomology (⨁ E) i) where
  allEq x y := by
    classical
    cases nonempty_fintype ι
    have hsum : ∀ s : Finset ι,
        _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear
          (∑ r ∈ s, biproduct.π E r ≫ biproduct.ι E r) i x =
        _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear
          (∑ r ∈ s, biproduct.π E r ≫ biproduct.ι E r) i y := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear_zero,
          LinearMap.zero_apply, LinearMap.zero_apply]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear_add,
          LinearMap.add_apply, LinearMap.add_apply, ih,
          _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear_comp, LinearMap.comp_apply,
          LinearMap.comp_apply,
          (hE a).elim
            (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear (biproduct.π E a) i x)
            (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear (biproduct.π E a) i y)]
    have htot := hsum Finset.univ
    rwa [biproduct.total, _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear_id,
      LinearMap.id_apply, LinearMap.id_apply] at htot

end LongExactSubadditivity

end Modules

section SyzygyDescent

/-- **Coherent syzygy twist descent.** If vanishing of `Hⁱ` on representatives of every `d r * ℓ`
together with `Subsingleton (Hⁱ⁺¹(X, R ℓ))` implies `Subsingleton (Hⁱ(X, M ℓ))`, then uniform
`Hⁱ⁺¹` vanishing on `R (a ^ n * g)` descends to uniform `Hⁱ` vanishing on `M (a ^ n * g)` across
all globally generated `g ∈ Pic(X)` above `n₀ = max (max 1 n₁) (univ.sup m)`. -/
theorem HasUniformTwistVanishing.exists_forall_ge_subsingleton_of_syzygyStep {X : Scheme.{u}}
    (hU : HasUniformTwistVanishing X) {a : LineBundleClass X} (ha : a.IsAmple)
    {i : ℕ} (hi : 0 < i) {s : ℕ} (d : Fin s → LineBundleClass X)
    (M R : LineBundleClass X → X.Modules)
    (hstep : ∀ ℓ : LineBundleClass X,
      (∀ r : Fin s, ∀ E : InvertibleSheaf X, LineBundleClass.mk E = d r * ℓ →
        Subsingleton (Scheme.Modules.Cohomology E.obj i)) →
      Subsingleton (Scheme.Modules.Cohomology (R ℓ) (i + 1)) →
      Subsingleton (Scheme.Modules.Cohomology (M ℓ) i))
    {n₁ : ℕ}
    (hR : ∀ {g : LineBundleClass X}, g.IsGloballyGenerated → ∀ ⦃n : ℕ⦄, n₁ ≤ n →
      Subsingleton (Scheme.Modules.Cohomology (R (a ^ n * g)) (i + 1))) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated →
      ∀ ⦃n : ℕ⦄, n₀ ≤ n → Subsingleton (Scheme.Modules.Cohomology (M (a ^ n * g)) i) := by
  choose m _ hvan using fun r : Fin s ↦ hasUniformTwistVanishing_iff.mp hU ha (d r)
  let n₀ : ℕ := max (max 1 n₁) (Finset.univ.sup m)
  refine ⟨n₀, (le_max_left 1 n₁).trans (le_max_left _ _),
    fun {g} hg n hn ↦ hstep (a ^ n * g) (fun r E hE ↦ ?_) ?_⟩
  · have hmr : m r ≤ n :=
      (Finset.le_sup (f := m) (Finset.mem_univ r)).trans ((le_max_right _ _).trans hn)
    exact hvan r hg hmr E (hE.trans (mul_assoc (d r) (a ^ n) g).symm) hi
  · exact hR hg (((le_max_right 1 n₁).trans (le_max_left _ _)).trans hn)

/-- Dimension-bound counterpart of `exists_forall_ge_subsingleton_of_syzygyStep`: if `dim_K Hⁱ(M ℓ)`
is bounded by `∑ r, dim_K Hⁱ(E ℓ r) + dim_K Hⁱ⁺¹(R ℓ)` for invertible sheaves `E ℓ r` of class
`d r * ℓ`, then above `n₀ ≥ 1` all free-summand contributions vanish and
`dim_K Hⁱ(M (a ^ n * g)) ≤ dim_K Hⁱ⁺¹(R (a ^ n * g))` uniformly in globally generated `g`. -/
theorem HasUniformTwistVanishing.exists_forall_ge_finrank_le_of_syzygyStep
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (hU : HasUniformTwistVanishing X) {a : LineBundleClass X} (ha : a.IsAmple)
    {i : ℕ} (hi : 0 < i) {s : ℕ} (d : Fin s → LineBundleClass X)
    (M R : LineBundleClass X → X.Modules)
    (E : LineBundleClass X → Fin s → InvertibleSheaf X)
    (hE : ∀ (ℓ : LineBundleClass X) (r : Fin s), LineBundleClass.mk (E ℓ r) = d r * ℓ)
    (hstep : ∀ ℓ : LineBundleClass X,
      finrank K (Scheme.Modules.Cohomology (M ℓ) i) ≤
        (∑ r : Fin s, finrank K (Scheme.Modules.Cohomology (E ℓ r).obj i)) +
          finrank K (Scheme.Modules.Cohomology (R ℓ) (i + 1))) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {g : LineBundleClass X}, g.IsGloballyGenerated →
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        finrank K (Scheme.Modules.Cohomology (M (a ^ n * g)) i) ≤
          finrank K (Scheme.Modules.Cohomology (R (a ^ n * g)) (i + 1)) := by
  choose m _ hvan using fun r : Fin s ↦ hasUniformTwistVanishing_iff.mp hU ha (d r)
  let n₀ : ℕ := max 1 (Finset.univ.sup m)
  refine ⟨n₀, le_max_left _ _, fun {g} hg n hn ↦ ?_⟩
  have hsum : ∑ r : Fin s, finrank K (Scheme.Modules.Cohomology (E (a ^ n * g) r).obj i) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hmr : m r ≤ n :=
      (Finset.le_sup (f := m) (Finset.mem_univ r)).trans ((le_max_right 1 _).trans hn)
    have : Subsingleton (Scheme.Modules.Cohomology (E (a ^ n * g) r).obj i) :=
      hvan r hg hmr (E (a ^ n * g) r)
        ((hE (a ^ n * g) r).trans (mul_assoc (d r) (a ^ n) g).symm) hi
    exact Module.finrank_zero_of_subsingleton
  have hle := hstep (a ^ n * g)
  rwa [hsum, zero_add] at hle

end SyzygyDescent

/-! ### Unconditional Kodaira vanishing on affine schemes, spectra, and curves -/

section AffineAndSpec

/-- On any affine scheme `X`, `(X, ω)` satisfies Kodaira canonical vanishing for every `ω`. -/
theorem satisfiesKodairaVanishing_of_isAffine (X : Scheme.{u}) [IsAffine X]
    (ω : LineBundleClass X) : SatisfiesKodairaVanishing X ω := by
  rw [satisfiesKodairaVanishing_iff]; intro L _ i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'; infer_instance

/-- Every affine scheme `X` has uniform globally generated twist vanishing. -/
theorem hasUniformTwistVanishing_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    HasUniformTwistVanishing X :=
  (satisfiesKodairaVanishing_of_isAffine X 1).hasUniformTwistVanishing

/-- For any field `K`, `(Spec K, 1)` satisfies Kodaira canonical vanishing. -/
theorem satisfiesKodairaVanishing_spec_field (K : Type u) [Field K] :
    SatisfiesKodairaVanishing (Spec (.of K)) 1 := satisfiesKodairaVanishing_of_isAffine _ 1

/-- For any field `K`, `Spec K` has uniform globally generated twist vanishing. -/
theorem hasUniformTwistVanishing_spec_field (K : Type u) [Field K] :
    HasUniformTwistVanishing (Spec (.of K)) := hasUniformTwistVanishing_of_isAffine _

/-- Degree-`0` sharpness on `Spec K`: `H⁰(Spec K, 𝒪_{Spec K}) ≅ K` is not a subsingleton, so the
positive-degree hypothesis `0 < i` in Kodaira vanishing cannot be relaxed to `0 ≤ i`. -/
theorem not_subsingleton_cohomology_zero_trivial_spec_field (K : Type u) [Field K] :
    ¬ Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (Spec (.of K))).obj 0) := by
  intro _
  exact not_subsingleton K
    (cohomologyZeroTrivialSpecLinearEquiv K (.of K)).symm.toEquiv.subsingleton

end AffineAndSpec

section RegularProperCurve

variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

/-- **Kodaira canonical vanishing on regular proper curves.** Let `C` be a proper integral curve
over an arbitrary field `K` whose codimension-one local rings are discrete valuation rings, with
`K` integrally closed in the function field `K(C)`. If every ample Picard class on `C` has positive
Euler degree, then `(C, [ω_C])` satisfies Kodaira canonical vanishing, where `ω_C` is the canonical
invertible sheaf of degree `2g - 2`. -/
theorem satisfiesKodairaVanishing_of_curve
    (hk : IsIntegrallyClosedIn K C.functionField)
    (hamp : ∀ {a : LineBundleClass C}, a.IsAmple → 0 < LineBundleClass.eulerDegree K a) :
    have : IsNoetherian C := _root_.AlgebraicGeometry.Scheme.IsCurveOver.isNoetherian K C
    have : C.IsSeparated :=
      _root_.AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated (C ↘ Spec (.of K))
    SatisfiesKodairaVanishing C
      (LineBundleClass.mk (InvertibleSheaf.canonicalBundle
        (_root_.AlgebraicGeometry.Scheme.IsCurveOver.valuativeCriterion_existence K C)
        (_root_.AlgebraicGeometry.Scheme.IsCurveOver.coheight_le_one (k := K))
        (_root_.AlgebraicGeometry.Scheme.IsCurveOver.isFunctionField (k := K)) hk)) := by
  have : IsNoetherian C := _root_.AlgebraicGeometry.Scheme.IsCurveOver.isNoetherian K C
  have : C.IsSeparated :=
    _root_.AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated (C ↘ Spec (.of K))
  have : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    finiteDimensional_cohomology_one_trivial_of_isProper K
      (_root_.AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one K)
  let hex := _root_.AlgebraicGeometry.Scheme.IsCurveOver.valuativeCriterion_existence K C
  let hdim := _root_.AlgebraicGeometry.Scheme.IsCurveOver.coheight_le_one (X := C) (k := K)
  let hF := _root_.AlgebraicGeometry.Scheme.IsCurveOver.isFunctionField (X := C) (k := K)
  rw [satisfiesKodairaVanishing_iff]
  intro L hL i hi
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hi2
  · have hpos := hamp hL
    rw [LineBundleClass.eulerDegree_mul K hdim, LineBundleClass.eulerDegree_inv K hdim,
      LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
      InvertibleSheaf.eulerDegree_canonicalBundle hex hdim hF hk,
      _root_.AlgebraicGeometry.Scheme.genus_def] at hpos
    exact InvertibleSheaf.subsingleton_cohomology_one_of_two_mul_genus_sub_two_lt_eulerDegree
      hdim hF hk L (by omega)
  · exact _root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_isCurveOver
      K L.obj i hi2

/-- Under the hypotheses of `satisfiesKodairaVanishing_of_curve`, `C` has uniform globally
generated twist vanishing. -/
theorem hasUniformTwistVanishing_of_curve
    (hk : IsIntegrallyClosedIn K C.functionField)
    (hamp : ∀ {a : LineBundleClass C}, a.IsAmple → 0 < LineBundleClass.eulerDegree K a) :
    HasUniformTwistVanishing C :=
  (satisfiesKodairaVanishing_of_curve hk hamp).hasUniformTwistVanishing

end RegularProperCurve

/-! ### Non-tautology witness for `HasUniformTwistVanishing` on `𝔸²_ℚ \ {0}` -/

section PuncturedPlaneWitness

private lemma mvPoly_not_exists_clearing (p q : MvPolynomial (Fin 2) ℚ) (a b k : ℕ) :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ k *
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) ≠
    (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k *
      (p * MvPolynomial.X 1 ^ (b + 1) - q * MvPolynomial.X 0 ^ (a + 1)) := by
  intro heq
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (k + a) + Finsupp.single 1 (k + b)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hmul_zero (r : MvPolynomial (Fin 2) ℚ) (c₀ c₁ : ℕ) (i : Fin 2)
      (hi : d i < ((Finsupp.single 0 c₀ + Finsupp.single 1 c₁ : Fin 2 →₀ ℕ) i)) :
      (r * (MvPolynomial.X 0 ^ c₀ * MvPolynomial.X 1 ^ c₁)).coeff d = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, mul_comm r, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · exact absurd (hle i) (not_le_of_gt hi)
    · rfl
  have hlhs : ((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ k *
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)).coeff d = 1 := by
    have hmon : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ k *
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) = MvPolynomial.monomial d 1 := by
      rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hrhs1 : (p * (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (k + b + 1))).coeff d = 0 :=
    hmul_zero p k (k + b + 1) 1 (by
      simp only [d, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h01.symm, zero_add]; omega)
  have hrhs2 : (q * (MvPolynomial.X 0 ^ (k + a + 1) * MvPolynomial.X 1 ^ k)).coeff d = 0 :=
    hmul_zero q (k + a + 1) k 0 (by
      simp only [d, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h01, add_zero]; omega)
  have hexp : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ k *
      (p * MvPolynomial.X 1 ^ (b + 1) - q * MvPolynomial.X 0 ^ (a + 1)) =
    p * (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (k + b + 1)) -
      q * (MvPolynomial.X 0 ^ (k + a + 1) * MvPolynomial.X 1 ^ k) := by ring
  have hrhs := congrArg (fun r ↦ r.coeff d) hexp
  rw [MvPolynomial.coeff_sub, hrhs1, hrhs2, sub_zero] at hrhs
  exact one_ne_zero (hlhs.symm.trans ((congrArg (fun r ↦ r.coeff d) heq).trans hrhs))

private lemma not_subsingleton_cohomologyOn_puncturedPlane :
    let S2 : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
    let f0 : Γ(S2, ⊤) := (_root_.AlgebraicGeometry.Scheme.ΓSpecIso _).inv (MvPolynomial.X 0)
    let f1 : Γ(S2, ⊤) := (_root_.AlgebraicGeometry.Scheme.ΓSpecIso _).inv (MvPolynomial.X 1)
    ¬ Subsingleton (Scheme.Modules.cohomologyOn (SheafOfModules.unit S2.ringCatSheaf) 1
        (S2.basicOpen f0 ⊔ S2.basicOpen f1)) := by
  intro S2 f0 f1 hsub
  let M : S2.Modules := SheafOfModules.unit S2.ringCatSheaf
  have hU0 : Subsingleton (Scheme.Modules.cohomologyOn M 1 (S2.basicOpen f0)) :=
    _root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M
      ((isAffineOpen_top S2).basicOpen f0) 0
  have hU1 : Subsingleton (Scheme.Modules.cohomologyOn M 1 (S2.basicOpen f1)) :=
    _root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M
      ((isAffineOpen_top S2).basicOpen f1) 0
  let F := (SheafOfModules.toSheaf S2.ringCatSheaf).obj M
  let sq := Opens.mayerVietorisSquare (S2.basicOpen f0) (S2.basicOpen f1)
  have : Subsingleton (F.H' 1 sq.X₄) := hsub
  have : Subsingleton (F.obj.obj (op sq.X₁) ⧸
      (TauCeti.CategoryTheory.mayerVietorisSectionsDifference sq F).range) :=
    (TauCeti.CategoryTheory.mayerVietorisSectionsQuotientEquiv sq F hU0 hU1).toEquiv.subsingleton
  have hmul : S2.basicOpen (f0 * f1) = S2.basicOpen f0 ⊓ S2.basicOpen f1 := S2.basicOpen_mul f0 f1
  have : IsLocalization.Away f0 Γ(S2, S2.basicOpen f0) :=
    (isAffineOpen_top S2).isLocalization_basicOpen f0
  have : IsLocalization.Away f1 Γ(S2, S2.basicOpen f1) :=
    (isAffineOpen_top S2).isLocalization_basicOpen f1
  have : IsLocalization.Away (f0 * f1) Γ(S2, S2.basicOpen (f0 * f1)) :=
    (isAffineOpen_top S2).isLocalization_basicOpen (f0 * f1)
  have hu_unit : IsUnit (S2.presheaf.map (S2.basicOpen f0 ⊓ S2.basicOpen f1).leTop.op (f0 * f1)) :=
    hmul ▸ (IsLocalization.Away.algebraMap_isUnit (R := Γ(S2, ⊤)) (x := f0 * f1)
      (S := Γ(S2, S2.basicOpen (f0 * f1))))
  let w0 : Γ(S2, S2.basicOpen f0 ⊓ S2.basicOpen f1) := (hu_unit.unit⁻¹ : _ˣ).1
  let w : F.obj.obj (op sq.X₁) := w0
  have hw0 : QuotientAddGroup.mk w =
      (0 : F.obj.obj (op sq.X₁) ⧸
        (TauCeti.CategoryTheory.mayerVietorisSectionsDifference sq F).range) :=
    Subsingleton.elim _ _
  obtain ⟨⟨s0, s1⟩, hdiff⟩ := (QuotientAddGroup.eq_zero_iff w).mp hw0
  rw [TauCeti.CategoryTheory.mayerVietorisSectionsDifference_apply] at hdiff
  let s0' : Γ(S2, S2.basicOpen f0) := s0
  let s1' : Γ(S2, S2.basicOpen f1) := s1
  obtain ⟨⟨g0, _, a, rfl⟩, hs0⟩ := IsLocalization.surj (Submonoid.powers f0) s0'
  obtain ⟨⟨g1, _, b, rfl⟩, hs1⟩ := IsLocalization.surj (Submonoid.powers f1) s1'
  let U01 : S2.Opens := S2.basicOpen f0 ⊓ S2.basicOpen f1
  let ρ : Γ(S2, ⊤) →+* Γ(S2, U01) := (S2.presheaf.map U01.leTop.op).hom
  let ρ0 : Γ(S2, S2.basicOpen f0) →+* Γ(S2, U01) :=
    (S2.presheaf.map (homOfLE (inf_le_left : U01 ≤ S2.basicOpen f0)).op).hom
  let ρ1 : Γ(S2, S2.basicOpen f1) →+* Γ(S2, U01) :=
    (S2.presheaf.map (homOfLE (inf_le_right : U01 ≤ S2.basicOpen f1)).op).hom
  have hcomp0 (r : Γ(S2, ⊤)) : ρ0 (algebraMap Γ(S2, ⊤) _ r) = ρ r := by
    change (S2.presheaf.map _ ≫ S2.presheaf.map _) r = _; rw [← S2.presheaf.map_comp]; rfl
  have hcomp1 (r : Γ(S2, ⊤)) : ρ1 (algebraMap Γ(S2, ⊤) _ r) = ρ r := by
    change (S2.presheaf.map _ ≫ S2.presheaf.map _) r = _; rw [← S2.presheaf.map_comp]; rfl
  have hs0_eq : ρ0 s0' * ρ f0 ^ a = ρ g0 := by
    simpa only [map_mul, map_pow, hcomp0] using congrArg ρ0 hs0
  have hs1_eq : ρ1 s1' * ρ f1 ^ b = ρ g1 := by
    simpa only [map_mul, map_pow, hcomp1] using congrArg ρ1 hs1
  have halg {A : Type} [CommRing A] (u v x y p q z : A) (m n : ℕ)
      (hz : z * (x * y) = 1) (huv : u - v = z) (hu : u * x ^ m = p) (hv : v * y ^ n = q) :
      x ^ m * y ^ n = p * x * y ^ (n + 1) - q * y * x ^ (m + 1) := by
    calc x ^ m * y ^ n = (z * (x * y)) * (x ^ m * y ^ n) := by rw [hz, one_mul]
      _ = (u - v) * (x * y) * (x ^ m * y ^ n) := by rw [← huv]
      _ = (u * x ^ m) * x * (y ^ n * y) - (v * y ^ n) * y * (x ^ m * x) := by ring
      _ = p * x * y ^ (n + 1) - q * y * x ^ (m + 1) := by rw [hu, hv, ← pow_succ, ← pow_succ]
  have hw_inv : w0 * (ρ f0 * ρ f1) = 1 := by rw [← map_mul]; exact hu_unit.val_inv_mul
  have hclear_U01 : ρ (f0 ^ a * f1 ^ b) =
      ρ ((g0 * f0) * f1 ^ (b + 1) - (g1 * f1) * f0 ^ (a + 1)) := by
    simpa only [map_mul, map_sub, map_pow] using
      halg (ρ0 s0') (ρ1 s1') (ρ f0) (ρ f1) (ρ g0) (ρ g1) w0 a b hw_inv hdiff hs0_eq hs1_eq
  have hclear_bo :
      algebraMap Γ(S2, ⊤) Γ(S2, S2.basicOpen (f0 * f1)) (f0 ^ a * f1 ^ b) =
        algebraMap Γ(S2, ⊤) Γ(S2, S2.basicOpen (f0 * f1))
          ((g0 * f0) * f1 ^ (b + 1) - (g1 * f1) * f0 ^ (a + 1)) := by
    have hres := congrArg (S2.presheaf.map (homOfLE hmul.le).op) hclear_U01
    have hcomp_bo (r : Γ(S2, ⊤)) : S2.presheaf.map (homOfLE hmul.le).op (ρ r) =
        algebraMap Γ(S2, ⊤) Γ(S2, S2.basicOpen (f0 * f1)) r := by
      change (S2.presheaf.map _ ≫ S2.presheaf.map _) r = S2.presheaf.map _ r
      rw [← S2.presheaf.map_comp]; rfl
    rwa [hcomp_bo, hcomp_bo] at hres
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (f0 * f1))
    Γ(S2, S2.basicOpen (f0 * f1))).mp hclear_bo
  let φ : Γ(S2, ⊤) →+* MvPolynomial (Fin 2) ℚ :=
    (_root_.AlgebraicGeometry.Scheme.ΓSpecIso _).hom.hom
  have hf (i : Fin 2) : φ ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) =
      MvPolynomial.X i := (_root_.AlgebraicGeometry.Scheme.ΓSpecIso _).inv_hom_id_apply _
  have hk_poly := congrArg φ hk
  simp only [f0, f1, map_mul, map_pow, map_sub, hf] at hk_poly
  exact mvPoly_not_exists_clearing (φ g0 * MvPolynomial.X 0) (φ g1 * MvPolynomial.X 1) a b k
    hk_poly

/-- **Non-tautology witness for `HasUniformTwistVanishing`:** the punctured affine plane
`X = 𝔸²_ℚ \ {0} = D(X₀) ∪ D(X₁)` is nontrivial and quasi-affine (`1 ∈ Pic(X)` is ample), yet fails
`HasUniformTwistVanishing` because `H¹(X, 𝒪_X) ≠ 0` (the Čech class `[X₀⁻¹ X₁⁻¹]` is non-exact),
showing that properness/completeness in Serre–Kodaira vanishing is indispensable. -/
theorem exists_not_hasUniformTwistVanishing_puncturedPlane_rat :
    ∃ X : Scheme.{0}, Nontrivial X ∧ (1 : LineBundleClass X).IsAmple ∧
      ¬ HasUniformTwistVanishing X := by
  let S2 : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
  let f0 : Γ(S2, ⊤) := (_root_.AlgebraicGeometry.Scheme.ΓSpecIso _).inv (MvPolynomial.X 0)
  let f1 : Γ(S2, ⊤) := (_root_.AlgebraicGeometry.Scheme.ΓSpecIso _).inv (MvPolynomial.X 1)
  let Up : S2.Opens := S2.basicOpen f0 ⊔ S2.basicOpen f1
  have h0 : IsCompact ((S2.basicOpen f0 : S2.Opens) : Set S2) :=
    ((isAffineOpen_top S2).basicOpen f0).isCompact
  have h1 : IsCompact ((S2.basicOpen f1 : S2.Opens) : Set S2) :=
    ((isAffineOpen_top S2).basicOpen f1).isCompact
  have : CompactSpace Up.toScheme :=
    isCompact_univ_iff.mp (isCompact_iff_isCompact_univ.mp (h0.union h1))
  have ha1 : (1 : LineBundleClass Up.toScheme).IsAmple := by
    have haS : (1 : LineBundleClass S2).IsAmple := LineBundleClass.isAmple_one
    simpa only [LineBundleClass.pullback_one] using haS.pullback_of_isOpenImmersion Up.ι
  have hnt : Nontrivial Up.toScheme := by
    have hnot_le (i j : Fin 2) (hij : i ≠ j) :
        ¬ S2.basicOpen ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) ≤
          S2.basicOpen ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso _).inv (MvPolynomial.X j)) := by
      rw [basicOpen_eq_of_affine, basicOpen_eq_of_affine]
      change ¬ PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) ≤
        PrimeSpectrum.basicOpen (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ)
      rw [PrimeSpectrum.basicOpen_le_basicOpen_iff, Ideal.mem_radical_iff]
      rintro ⟨n, hmem⟩
      obtain ⟨q, hpow⟩ := Ideal.mem_span_singleton.mp hmem
      have hev := congrArg (MvPolynomial.eval fun r : Fin 2 ↦ if r = i then (1 : ℚ) else 0) hpow
      have hji : (if j = i then (1 : ℚ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij
      rw [map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hji, one_pow, zero_mul] at hev
      exact one_ne_zero hev
    obtain ⟨p0, hp0, hp0_not1⟩ := Set.not_subset.mp (hnot_le 0 1 (by decide))
    obtain ⟨p1, hp1, _⟩ := Set.not_subset.mp (hnot_le 1 0 (by decide))
    refine ⟨⟨⟨p0, Or.inl hp0⟩, ⟨p1, Or.inr hp1⟩, fun h ↦ hp0_not1 ?_⟩⟩
    have hp : p0 = p1 := congrArg Subtype.val h
    exact hp.symm ▸ hp1
  refine ⟨Up.toScheme, hnt, ha1, fun hU ↦ ?_⟩
  obtain ⟨n₀, -, hvan⟩ := hasUniformTwistVanishing_iff.mp hU ha1 1
  let M₂ : S2.Modules := SheafOfModules.unit S2.ringCatSheaf
  let L₀ : InvertibleSheaf Up.toScheme :=
    ⟨M₂.restrict Up.ι, (SheafOfModules.isInvertible Up.toScheme).prop_of_iso
      (_root_.AlgebraicGeometry.Scheme.Modules.restrictUnitIso Up.ι).symm inferInstance⟩
  have hmkL₀ : LineBundleClass.mk L₀ = 1 * 1 ^ n₀ * 1 := by
    rw [one_pow, mul_one, mul_one, LineBundleClass.mk_eq_one_iff]
    exact ⟨_root_.AlgebraicGeometry.Scheme.Modules.restrictUnitIso Up.ι⟩
  have : Subsingleton (Scheme.Modules.Cohomology L₀.obj 1) :=
    hvan LineBundleClass.isGloballyGenerated_one le_rfl L₀ hmkL₀ Nat.one_pos
  let isoOpen := _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnOpensRangeIso Up.ι M₂ 1
  rw [_root_.AlgebraicGeometry.Scheme.Opens.opensRange_ι] at isoOpen
  exact not_subsingleton_cohomologyOn_puncturedPlane
    isoOpen.addCommGroupIsoToAddEquiv.toEquiv.subsingleton

end PuncturedPlaneWitness

end Scheme

/-! ### Projective-line global generation, Kodaira vanishing, and sharpness witnesses -/

namespace projectiveLine

section ProjectiveLineKodaira

variable (K : Type u) [Field K]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

private lemma mk_twistingSheaf_inv_mul (a b : ℤ) :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 a, inferInstance⟩ : InvertibleSheaf (projectiveLine K)))⁻¹ *
    LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 b, inferInstance⟩ : InvertibleSheaf (projectiveLine K)) =
    LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 (b - a), inferInstance⟩ : InvertibleSheaf (projectiveLine K)) := by
  apply Additive.ofMul.injective
  apply (picardDegreeEquiv K).injective
  rw [ofMul_mul, ofMul_inv, map_add, map_neg, picardDegreeEquiv_apply, picardDegreeEquiv_apply,
    picardDegreeEquiv_apply]
  simp only [toMul_ofMul, LineBundleClass.eulerDegree_mk, eulerDegree_twistingSheaf]
  omega

/-- On `ℙ¹_K` over any field `K`, the twisting-sheaf class `[𝒪(m)]` (`m : ℤ`) is globally generated
if and only if `0 ≤ m`. -/
@[grind =]
theorem isGloballyGenerated_twistingSheaf_iff (m : ℤ) :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩ :
        InvertibleSheaf (projectiveLine K))).IsGloballyGenerated ↔ 0 ≤ m := by
  rw [LineBundleClass.isGloballyGenerated_mk_iff, InvertibleSheaf.isGloballyGenerated_iff]
  constructor
  · intro hgg
    by_contra hm
    push Not at hm
    obtain ⟨s, hs⟩ := hgg (infinity K)
    have hs0 : s = 0 :=
      TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hm (Pi.basisFun K (Fin 2)) s
    rw [hs0, _root_.AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_zero] at hs
    exact hs
  · intro hm
    lift m to ℕ using hm
    exact InvertibleSheaf.isGloballyGenerated_iff.mp
      (Proj.isGloballyGenerated_twistingSheaf
        (fun i : ULift.{u} (Fin 2) ↦ coord K i.down)
        (fun i ↦ coord_mem K i.down)
        (by simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top K) m)

/-- Under `picardDegreeEquiv K : Additive (Pic(ℙ¹_K)) ≃+ ℤ`, a Picard class `g ∈ Pic(ℙ¹_K)` is
globally generated if and only if `0 ≤ deg(g)`. -/
theorem isGloballyGenerated_iff (g : LineBundleClass (projectiveLine K)) :
    g.IsGloballyGenerated ↔ 0 ≤ picardDegreeEquiv K (Additive.ofMul g) := by
  let m : ℤ := picardDegreeEquiv K (Additive.ofMul g)
  have hg : g = LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩ := by
    apply Additive.ofMul.injective
    rw [← picardDegreeEquiv_symm_apply K m]
    exact ((picardDegreeEquiv K).symm_apply_apply (Additive.ofMul g)).symm
  conv_lhs => rw [hg]
  exact isGloballyGenerated_twistingSheaf_iff K m

/-- **Unconditional Kodaira canonical vanishing on `ℙ¹_K`** over any field `K` (including
positive-characteristic and imperfect fields), with canonical class `ω = [𝒪(-2)]`. -/
theorem satisfiesKodairaVanishing :
    Scheme.SatisfiesKodairaVanishing (projectiveLine K)
      (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 (-2), inferInstance⟩) := by
  rw [Scheme.satisfiesKodairaVanishing_iff]
  intro L hL i hi
  let m := L.eulerDegree K
  obtain ⟨eL⟩ := (nonempty_iso_twistingSheaf_iff K L m).mpr rfl
  have hmkL : LineBundleClass.mk L =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩ :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨eL⟩
  rw [hmkL, mk_twistingSheaf_inv_mul K (-2) m, isAmple_twistingSheaf_iff] at hL
  have hm : -(Fintype.card (Fin 2) : ℤ) < m := by simp; omega
  have : Subsingleton (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 m) i) :=
    (Pi.basisFun K (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt hm hi
  exact (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso K
    eL i).toEquiv.subsingleton

/-- **Unconditional uniform globally generated twist vanishing on `ℙ¹_K`** over any field `K`. -/
theorem hasUniformTwistVanishing : Scheme.HasUniformTwistVanishing (projectiveLine K) :=
  (satisfiesKodairaVanishing K).hasUniformTwistVanishing

/-- First cohomology of the canonical twisting sheaf `𝒪(-2)` on `ℙ¹_K` is one-dimensional over `K`,
hence not a subsingleton. -/
theorem not_subsingleton_cohomology_one_twistingSheaf_neg_two :
    ¬ Subsingleton (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 (-2)) 1) := by
  intro hsub
  obtain ⟨φ⟩ := (Pi.basisFun K (Fin 2)).nonempty_linearEquiv_cohomology_top_twistingSheaf (-2)
    (n := 0) (by simp)
  have he : (fun _ : Fin 2 ↦ (-1 : ℤ)) ∈
      TauCeti.SymmetricAlgebra.negativeExponents (Fin 2) (-2) := by
    rw [TauCeti.SymmetricAlgebra.mem_negativeExponents]
    exact ⟨by decide, fun _ ↦ by decide⟩
  let v := Finsupp.single
    (⟨fun _ ↦ -1, he⟩ : TauCeti.SymmetricAlgebra.negativeExponents (Fin 2) (-2)) (1 : K)
  have hv : v ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  exact hv (φ.symm.injective (Subsingleton.elim (φ.symm v) (φ.symm 0)))

/-- **Sharpness of the canonical class in Kodaira vanishing on `ℙ¹_K`:** shifting `ω` from
`[𝒪(-2)]` to `[𝒪(-3)]` fails Kodaira canonical vanishing at `L = 𝒪(-2)` in degree `i = 1`, since
`[𝒪(-3)]⁻¹ * [𝒪(-2)] = [𝒪(1)]` is ample whereas `H¹(ℙ¹_K, 𝒪(-2)) ≅ K ≠ 0`. -/
theorem not_satisfiesKodairaVanishing_neg_three :
    ¬ Scheme.SatisfiesKodairaVanishing (projectiveLine K)
      (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 (-3), inferInstance⟩) := by
  rw [Scheme.satisfiesKodairaVanishing_iff]
  intro hK
  let L : InvertibleSheaf (projectiveLine K) := ⟨Proj.twistingSheaf 𝒜 (-2), inferInstance⟩
  have hamp : ((LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 (-3), inferInstance⟩)⁻¹ *
      LineBundleClass.mk L).IsAmple := by
    rw [mk_twistingSheaf_inv_mul K (-3) (-2), show (-2 : ℤ) - (-3) = 1 by omega]
    exact isAmple_twistingSheaf_one K
  exact not_subsingleton_cohomology_one_twistingSheaf_neg_two K (hK L hamp Nat.one_pos)

/-- **Degree-`0` sharpness on `ℙ¹_K`:** for all `n : ℕ`, `H⁰(ℙ¹_K, 𝒪(n))` is not a subsingleton. -/
theorem not_subsingleton_cohomology_zero_twistingSheaf_nat (n : ℕ) :
    ¬ Subsingleton (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 (n : ℤ)) 0) := fun _ ↦ by
  have hfin := finrank_cohomology_zero_twistingSheaf K (n : ℤ)
  rw [Module.finrank_zero_of_subsingleton] at hfin; omega

/-! ### Explicit non-vacuity and non-tautology witnesses on `ℙ¹_ℚ` -/

/-- Positive non-vacuity witness on `ℙ¹_ℚ`: `[𝒪(1)] ∈ Pic(ℙ¹_ℚ)` is globally generated and `≠ 1`. -/
theorem exists_isGloballyGenerated_projectiveLine_rat :
    ∃ g : LineBundleClass (projectiveLine ℚ), g.IsGloballyGenerated ∧ g ≠ 1 :=
  ⟨LineBundleClass.mk ⟨Proj.twistingSheaf _ 1, inferInstance⟩,
    (isGloballyGenerated_twistingSheaf_iff ℚ 1).mpr (by omega),
    fun h1 ↦ not_isAmple_one ℚ (h1 ▸ isAmple_twistingSheaf_one ℚ)⟩

/-- Negative non-tautology witness on `ℙ¹_ℚ`: `[𝒪(-1)] ∈ Pic(ℙ¹_ℚ)` is not globally generated. -/
theorem exists_not_isGloballyGenerated_projectiveLine_rat :
    ∃ g : LineBundleClass (projectiveLine ℚ), ¬ g.IsGloballyGenerated :=
  ⟨LineBundleClass.mk ⟨Proj.twistingSheaf _ (-1), inferInstance⟩,
    by rw [isGloballyGenerated_twistingSheaf_iff]; omega⟩

/-- Positive non-vacuity witness for `SatisfiesKodairaVanishing` on `ℙ¹_ℚ`. -/
theorem exists_satisfiesKodairaVanishing_projectiveLine_rat :
    ∃ ω : LineBundleClass (projectiveLine ℚ),
      Scheme.SatisfiesKodairaVanishing (projectiveLine ℚ) ω :=
  ⟨LineBundleClass.mk ⟨Proj.twistingSheaf _ (-2), inferInstance⟩, satisfiesKodairaVanishing ℚ⟩

/-- Negative non-tautology witness for `SatisfiesKodairaVanishing` on `ℙ¹_ℚ`. -/
theorem exists_not_satisfiesKodairaVanishing_projectiveLine_rat :
    ∃ ω : LineBundleClass (projectiveLine ℚ),
      ¬ Scheme.SatisfiesKodairaVanishing (projectiveLine ℚ) ω :=
  ⟨LineBundleClass.mk ⟨Proj.twistingSheaf _ (-3), inferInstance⟩,
    not_satisfiesKodairaVanishing_neg_three ℚ⟩

/-- Positive non-vacuity witness for `HasUniformTwistVanishing` on `ℙ¹_ℚ` (which is nontrivial and
carries the ample class `[𝒪(1)]`). -/
theorem exists_hasUniformTwistVanishing_projectiveLine_rat :
    ∃ X : Scheme.{0}, Nontrivial X ∧ (∃ a : LineBundleClass X, a.IsAmple) ∧
      Scheme.HasUniformTwistVanishing X := by
  refine ⟨projectiveLine ℚ, ?_, exists_isAmple_projectiveLine_rat, hasUniformTwistVanishing ℚ⟩
  let p0 : Spec (.of (Polynomial ℚ)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) default
  exact ⟨⟨(polynomialChartι ℚ 0).base p0, infinity ℚ,
    fun h ↦ infinity_notMem_range_polynomialChartι ℚ ⟨p0, h⟩⟩⟩

end ProjectiveLineKodaira

end projectiveLine

end TauCeti.AlgebraicGeometry

end
