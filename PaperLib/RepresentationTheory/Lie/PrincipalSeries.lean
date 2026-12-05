/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.Geometry.Lie.BorelIwasawa.Basic
public import PaperLib.Geometry.Lie.CartanIwasawa
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.RepresentationTheory.Compact.Haar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Parabolic Induction, Compact Picture, Frobenius Reciprocity, and Principal Series

This module develops abstract parabolic induction and real principal series representations
using standard Lean axioms:

1. **Parabolic induction and compact picture** (`Representation.parabolicInd`,
   `Representation.compactPictureInd`, `Representation.parabolicIndRestrictKEquiv`):
   Right-translation induction, comparison with `Representation.smoothParabolicInd`, and
   `K`-restriction equivalence under `G = P * K`.
2. **Frobenius reciprocity** (`Representation.frobeniusReciprocityParabolicInd`,
   `Representation.frobeniusReciprocitySmoothParabolicInd`):
   Evaluation at `1` gives `R`-linear equivalences between `G`- and `P`-intertwiners.
3. **Spherical multiplicity-one** (`Representation.evalOneSphericalEquiv`,
   `Representation.finrank_parabolicIndInvariantsK_eq_one`,
   `Representation.sphericalVector_unique`):
   `K`-invariants match `(P ⊓ K)`-invariants of `twistedParabolicRep` (`dim = 1` if unramified).
4. **Real principal series** (`Matrix.GeneralLinearGroup.principalCharSection`,
   `Matrix.GeneralLinearGroup.glSphericalFunction`):
   Smooth sections on `GL_n(ℝ)`/`SL_n(ℝ)`, Haar spherical functions, functional equations, and
   `GL_2(ℝ)` / `SL_2(ℝ)` non-diagonal and non-constancy witnesses.
-/

public section

open scoped ContDiff

namespace Representation

/-! ### Twisted parabolic representation and full parabolic induction -/

section ParabolicInd

variable {R G M W : Type*} [CommRing R] [Group G] [Group M] [AddCommGroup W] [Module R W]

/-- The `δ`-twisted representation of `P ≤ G` on `W` pulled back along `π : P →* M`. -/
def twistedParabolicRep (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) : Representation R P W where
  toFun p := (δ (π p) : Rˣ) • σ (π p)
  map_one' := by ext w; simp
  map_mul' _ _ := by ext w; simp [mul_apply_eq_comp, smul_smul]

/-- Definitional unfolding of `Representation.twistedParabolicRep`. -/
theorem twistedParabolicRep_def (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) :
    (twistedParabolicRep P π δ σ : P → Module.End R W) =
      fun p ↦ (δ (π p) : Rˣ) • σ (π p) := by rfl

/-- Pointwise evaluation of `Representation.twistedParabolicRep`. -/
@[simp, grind =]
theorem twistedParabolicRep_apply (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (p : P) (w : W) :
    twistedParabolicRep P π δ σ p w = (δ (π p) : Rˣ) • σ (π p) w := by rfl

/-- The one-dimensional representation of `M` on `R` associated to `χ : M →* Rˣ`. -/
def charRep (χ : M →* Rˣ) : Representation R M R where
  toFun m := (χ m : Rˣ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]

/-- Definitional unfolding of `Representation.charRep`. -/
theorem charRep_def (χ : M →* Rˣ) :
    (charRep χ : M → Module.End R R) = fun m ↦ (χ m : Rˣ) • LinearMap.id := by rfl

/-- Pointwise evaluation of `Representation.charRep`. -/
@[simp, grind =]
theorem charRep_apply (χ : M →* Rˣ) (m : M) (x : R) :
    charRep χ m x = (χ m : Rˣ) • x := by rfl

/-- The `R`-submodule of `G → W` of functions satisfying `f (p * g) = δ (π p) • σ (π p) (f g)`. -/
def parabolicIndSubmodule (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) : Submodule R (G → W) where
  carrier := {f : G → W | ∀ (p : P) (g : G), f ((p : G) * g) = (δ (π p) : Rˣ) • σ (π p) (f g)}
  zero_mem' _ _ := by simp
  add_mem' {f₁ f₂} h₁ h₂ p g := by simp only [Pi.add_apply, h₁ p g, h₂ p g, map_add, smul_add]
  smul_mem' c f hf p g := by rw [Pi.smul_apply, Pi.smul_apply, hf p g, map_smul, smul_comm]

/-- Definitional unfolding of the carrier of `Representation.parabolicIndSubmodule`. -/
theorem parabolicIndSubmodule_def (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) :
    (parabolicIndSubmodule P π δ σ : Set (G → W)) =
      {f : G → W | ∀ (p : P) (g : G), f ((p : G) * g) = (δ (π p) : Rˣ) • σ (π p) (f g)} := by rfl

/-- Membership characterization for `Representation.parabolicIndSubmodule`. -/
@[simp, grind =]
theorem mem_parabolicIndSubmodule_iff {P : Subgroup G} {π : P →* M} {δ : M →* Rˣ}
    {σ : Representation R M W} {f : G → W} :
    f ∈ parabolicIndSubmodule P π δ σ ↔
      ∀ (p : P) (g : G), f ((p : G) * g) = (δ (π p) : Rˣ) • σ (π p) (f g) := by rfl

/-- Right translation by any `g₀ : G` preserves `parabolicIndSubmodule P π δ σ`. -/
theorem rightTranslate_mem_parabolicIndSubmodule (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (g₀ : G) {f : G → W} (hf : f ∈ parabolicIndSubmodule P π δ σ) :
    (fun g ↦ f (g * g₀)) ∈ parabolicIndSubmodule P π δ σ := fun p g ↦ by
  simpa [mul_assoc] using hf p (g * g₀)

/-- The full `δ`-normalized parabolically induced representation `Ind_{P, δ}(σ)` of `G` on
`parabolicIndSubmodule P π δ σ` by right translation `(g₀ • f)(g) = f(g * g₀)`. -/
def parabolicInd (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ) (σ : Representation R M W) :
    Representation R G (parabolicIndSubmodule P π δ σ) where
  toFun g₀ :=
    { toFun f := ⟨fun g ↦ (f : G → W) (g * g₀),
        rightTranslate_mem_parabolicIndSubmodule P π δ σ g₀ f.2⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  map_one' := by ext f g; exact congrArg (f : G → W) (mul_one g)
  map_mul' _ _ := by ext f g; exact congrArg (f : G → W) (mul_assoc g _ _).symm

/-- Definitional unfolding of `Representation.parabolicInd` on functions `G → W`. -/
theorem parabolicInd_def (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (g₀ : G) (f : parabolicIndSubmodule P π δ σ) :
    (parabolicInd P π δ σ g₀ f : G → W) = fun g ↦ (f : G → W) (g * g₀) := by rfl

/-- Pointwise evaluation of the right-translation action in `Representation.parabolicInd`. -/
@[simp, grind =]
theorem coe_parabolicInd_apply (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (g₀ : G) (f : parabolicIndSubmodule P π δ σ) (g : G) :
    (parabolicInd P π δ σ g₀ f : G → W) g = (f : G → W) (g * g₀) := by rfl

end ParabolicInd

/-! ### Comparison with smooth parabolic induction -/

section SmoothComparison

variable {R G M W : Type*} [CommRing R] [Group G] [TopologicalSpace G]
  [Group M] [AddCommGroup W] [Module R W]

/-- The smooth parabolically induced submodule sits inside `parabolicIndSubmodule`. -/
theorem smoothParabolicIndSubmodule_le_parabolicIndSubmodule (P : Subgroup G) (π : P →* M)
    (δ : M →* Rˣ) (σ : Representation R M W) :
    smoothParabolicIndSubmodule P π δ σ ≤ parabolicIndSubmodule P π δ σ :=
  fun _ hf ↦ (mem_smoothParabolicIndSubmodule_iff.mp hf).1

/-- `smoothParabolicIndSubmodule` equals the image of `(parabolicInd P π δ σ).smoothSubmodule`
inside `G → W`. -/
theorem smoothParabolicIndSubmodule_eq_map_smoothSubmodule (P : Subgroup G) (π : P →* M)
    (δ : M →* Rˣ) (σ : Representation R M W) :
    smoothParabolicIndSubmodule P π δ σ =
      ((parabolicInd P π δ σ).smoothSubmodule).map (parabolicIndSubmodule P π δ σ).subtype := by
  ext f; simp only [mem_smoothParabolicIndSubmodule_iff, Submodule.mem_map, Submodule.coe_subtype,
    mem_smoothSubmodule_iff]
  exact ⟨fun ⟨hL, K, hR⟩ ↦ ⟨⟨f, hL⟩, ⟨K, fun x hx ↦ Subtype.ext (funext fun g ↦ hR x hx g)⟩, rfl⟩,
    fun ⟨⟨_, hg⟩, ⟨K, hK⟩, rfl⟩ ↦
      ⟨hg, K, fun x hx y ↦ congrFun (congrArg Subtype.val (hK x hx)) y⟩⟩

/-- The canonical `G`-intertwining inclusion from smooth to full parabolic induction. -/
def smoothParabolicIndInclusion [IsTopologicalGroup G] (P : Subgroup G) (π : P →* M)
    (δ : M →* Rˣ) (σ : Representation R M W) :
    IntertwiningMap (smoothParabolicInd P π δ σ) (parabolicInd P π δ σ) where
  toLinearMap :=
    Submodule.inclusion (smoothParabolicIndSubmodule_le_parabolicIndSubmodule P π δ σ)
  isIntertwining' _ := by ext; rfl

/-- Pointwise evaluation of `Representation.smoothParabolicIndInclusion`. -/
@[simp, grind =]
theorem coe_smoothParabolicIndInclusion_apply [IsTopologicalGroup G] (P : Subgroup G)
    (π : P →* M) (δ : M →* Rˣ) (σ : Representation R M W)
    (f : smoothParabolicIndSubmodule P π δ σ) (g : G) :
    (smoothParabolicIndInclusion P π δ σ f : G → W) g = (f : G → W) g := by rfl

/-- The inclusion from smooth parabolic induction into full parabolic induction is injective. -/
theorem smoothParabolicIndInclusion_injective [IsTopologicalGroup G] (P : Subgroup G)
    (π : P →* M) (δ : M →* Rˣ) (σ : Representation R M W) :
    Function.Injective (smoothParabolicIndInclusion P π δ σ) := fun _ _ h ↦
  Subtype.ext (congrArg (fun f : parabolicIndSubmodule P π δ σ ↦ (f : G → W)) h)

end SmoothComparison

/-! ### Frobenius reciprocity for parabolic induction -/

section FrobeniusReciprocity

variable {R G M V W : Type*} [CommRing R] [Group G] [Group M]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Frobenius reciprocity for full parabolic induction: evaluation at `1` induces an `R`-linear
equivalence `Hom_G(ρ, Ind_{P, δ}(σ)) ≃ₗ[R] Hom_P(ρ|_P, twistedParabolicRep P π δ σ)`. -/
def frobeniusReciprocityParabolicInd (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (ρ : Representation R G V) :
    IntertwiningMap ρ (parabolicInd P π δ σ) ≃ₗ[R]
      IntertwiningMap (ρ.comp P.subtype) (twistedParabolicRep P π δ σ) where
  toFun Φ :=
    { toFun v := (Φ v : G → W) 1
      map_add' _ _ := by simp
      map_smul' _ _ := by simp
      isIntertwining' p := by
        ext v; have hΦ := congrFun (congrArg Subtype.val
          (IntertwiningMap.isIntertwining _ _ Φ (p : G) v)) 1
        simp only [coe_parabolicInd_apply, one_mul] at hΦ
        exact hΦ.trans (by simpa [mul_one] using (Φ v).2 p 1) }
  invFun Ψ :=
    { toFun v := ⟨fun g ↦ Ψ (ρ g v), fun p g ↦ by
        change Ψ ((ρ ((p : G) * g)) v) = _
        rw [map_mul, mul_apply_eq_comp]
        exact IntertwiningMap.isIntertwining _ _ Ψ p (ρ g v)⟩
      map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)
      map_smul' _ _ := Subtype.ext (funext fun _ ↦ by simp)
      isIntertwining' g₀ := by ext v g; simp [mul_apply_eq_comp] }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv Φ := by
    ext v g; simpa [coe_parabolicInd_apply] using congrFun
      (congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ Φ g v)) 1
  right_inv Ψ := by ext v; change Ψ (ρ 1 v) = Ψ v; simp

/-- Forward evaluation formula for `Representation.frobeniusReciprocityParabolicInd`. -/
@[simp, grind =]
theorem frobeniusReciprocityParabolicInd_apply (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (ρ : Representation R G V)
    (Φ : IntertwiningMap ρ (parabolicInd P π δ σ)) (v : V) :
    frobeniusReciprocityParabolicInd P π δ σ ρ Φ v = (Φ v : G → W) 1 := by rfl

/-- Inverse evaluation formula for `Representation.frobeniusReciprocityParabolicInd`. -/
@[simp, grind =]
theorem coe_frobeniusReciprocityParabolicInd_symm_apply (P : Subgroup G) (π : P →* M)
    (δ : M →* Rˣ) (σ : Representation R M W) (ρ : Representation R G V)
    (Ψ : IntertwiningMap (ρ.comp P.subtype) (twistedParabolicRep P π δ σ)) (v : V) (g : G) :
    ((frobeniusReciprocityParabolicInd P π δ σ ρ).symm Ψ v : G → W) g = Ψ (ρ g v) := by rfl

/-- Smooth Frobenius reciprocity: when `ρ` is smooth, evaluation at `1` induces an `R`-linear
equivalence `Hom_G(ρ, smoothParabolicInd P π δ σ) ≃ₗ[R] Hom_P(ρ|_P, twistedParabolicRep)`. -/
def frobeniusReciprocitySmoothParabolicInd [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ) (σ : Representation R M W)
    {ρ : Representation R G V} (hρ : ρ.IsSmooth) :
    IntertwiningMap ρ (smoothParabolicInd P π δ σ) ≃ₗ[R]
      IntertwiningMap (ρ.comp P.subtype) (twistedParabolicRep P π δ σ) where
  toFun Φ := frobeniusReciprocityParabolicInd P π δ σ ρ
    ((smoothParabolicIndInclusion P π δ σ).comp Φ)
  invFun Ψ :=
    { toFun v := ⟨fun g ↦ Ψ (ρ g v), (mem_smoothParabolicIndSubmodule_iff).mpr ⟨fun p g ↦ by
        rw [map_mul, mul_apply_eq_comp]; exact IntertwiningMap.isIntertwining _ _ Ψ p (ρ g v), by
        obtain ⟨U, hU⟩ := isSmooth_iff.mp hρ v
        exact ⟨U, fun x hx g ↦ by rw [map_mul, mul_apply_eq_comp, hU x hx]⟩⟩⟩
      map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)
      map_smul' _ _ := Subtype.ext (funext fun _ ↦ by simp)
      isIntertwining' g₀ := by ext v g; simp [mul_apply_eq_comp] }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv Φ := by
    ext v g; simpa [coe_smoothParabolicInd_apply] using congrFun
      (congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ Φ g v)) 1
  right_inv Ψ := by ext v; change Ψ (ρ 1 v) = Ψ v; simp

/-- Forward evaluation formula for `Representation.frobeniusReciprocitySmoothParabolicInd`. -/
@[simp, grind =]
theorem frobeniusReciprocitySmoothParabolicInd_apply [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ) (σ : Representation R M W)
    {ρ : Representation R G V} (hρ : ρ.IsSmooth)
    (Φ : IntertwiningMap ρ (smoothParabolicInd P π δ σ)) (v : V) :
    frobeniusReciprocitySmoothParabolicInd P π δ σ hρ Φ v = (Φ v : G → W) 1 := by rfl

/-- Inverse evaluation formula for `Representation.frobeniusReciprocitySmoothParabolicInd`. -/
@[simp, grind =]
theorem coe_frobeniusReciprocitySmoothParabolicInd_symm_apply [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) {ρ : Representation R G V} (hρ : ρ.IsSmooth)
    (Ψ : IntertwiningMap (ρ.comp P.subtype) (twistedParabolicRep P π δ σ)) (v : V) (g : G) :
    ((frobeniusReciprocitySmoothParabolicInd P π δ σ hρ).symm Ψ v : G → W) g = Ψ (ρ g v) := by rfl

end FrobeniusReciprocity

/-! ### Compact picture under an Iwasawa factorization `G = P * K` -/

section CompactPicture

variable {R G M W : Type*} [CommRing R] [Group G] [Group M] [AddCommGroup W] [Module R W]

/-- The compact-picture submodule of `(P ⊓ K)`-left-equivariant maps `K → W`. -/
def compactPictureIndSubmodule (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) : Submodule R (K → W) where
  carrier :=
    {φ : K → W | ∀ (m : (P ⊓ K : Subgroup G)) (k : K),
      φ (⟨m.1, m.2.2⟩ * k) = (δ (π ⟨m.1, m.2.1⟩) : Rˣ) • σ (π ⟨m.1, m.2.1⟩) (φ k)}
  zero_mem' _ _ := by simp
  add_mem' {φ₁ φ₂} h₁ h₂ m k := by simp only [Pi.add_apply, h₁ m k, h₂ m k, map_add, smul_add]
  smul_mem' c φ hφ m k := by rw [Pi.smul_apply, Pi.smul_apply, hφ m k, map_smul, smul_comm]

/-- Definitional unfolding of the carrier of `Representation.compactPictureIndSubmodule`. -/
theorem compactPictureIndSubmodule_def (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) :
    (compactPictureIndSubmodule P π δ σ K : Set (K → W)) =
      {φ : K → W | ∀ (m : (P ⊓ K : Subgroup G)) (k : K),
        φ (⟨m.1, m.2.2⟩ * k) = (δ (π ⟨m.1, m.2.1⟩) : Rˣ) • σ (π ⟨m.1, m.2.1⟩) (φ k)} := by rfl

/-- Membership characterization for `Representation.compactPictureIndSubmodule`. -/
@[simp, grind =]
theorem mem_compactPictureIndSubmodule_iff {P : Subgroup G} {π : P →* M} {δ : M →* Rˣ}
    {σ : Representation R M W} {K : Subgroup G} {φ : K → W} :
    φ ∈ compactPictureIndSubmodule P π δ σ K ↔
      ∀ (m : (P ⊓ K : Subgroup G)) (k : K),
        φ (⟨m.1, m.2.2⟩ * k) = (δ (π ⟨m.1, m.2.1⟩) : Rˣ) • σ (π ⟨m.1, m.2.1⟩) (φ k) := by rfl

/-- The compact-picture representation of `K` on `compactPictureIndSubmodule P π δ σ K` acting
by right translation `(k₀ • φ)(k) = φ(k * k₀)`. -/
def compactPictureInd (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) :
    Representation R K (compactPictureIndSubmodule P π δ σ K) where
  toFun k₀ :=
    { toFun φ := ⟨fun k ↦ (φ : K → W) (k * k₀), fun m k ↦ by simpa [mul_assoc] using φ.2 m (k * k₀)⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  map_one' := by ext φ k; exact congrArg (φ : K → W) (mul_one k)
  map_mul' _ _ := by ext φ k; exact congrArg (φ : K → W) (mul_assoc k _ _).symm

/-- Definitional unfolding of `Representation.compactPictureInd`. -/
theorem compactPictureInd_def (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) (k₀ : K)
    (φ : compactPictureIndSubmodule P π δ σ K) :
    (compactPictureInd P π δ σ K k₀ φ : K → W) = fun k ↦ (φ : K → W) (k * k₀) := by rfl

/-- Pointwise evaluation of `Representation.compactPictureInd`. -/
@[simp, grind =]
theorem coe_compactPictureInd_apply (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) (k₀ : K)
    (φ : compactPictureIndSubmodule P π δ σ K) (k : K) :
    (compactPictureInd P π δ σ K k₀ φ : K → W) k = (φ : K → W) (k * k₀) := by rfl

private lemma compactPicture_extend_wellDefined {P : Subgroup G} {π : P →* M} {δ : M →* Rˣ}
    {σ : Representation R M W} {K : Subgroup G} (φ : compactPictureIndSubmodule P π δ σ K)
    {p₁ p₂ : P} {k₁ k₂ : K} (h : (p₁ : G) * (k₁ : G) = (p₂ : G) * (k₂ : G)) :
    (δ (π p₁) : Rˣ) • σ (π p₁) ((φ : K → W) k₁) =
      (δ (π p₂) : Rˣ) • σ (π p₂) ((φ : K → W) k₂) := by
  have hm_eq : (p₂ : G)⁻¹ * (p₁ : G) = (k₂ : G) * (k₁ : G)⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr (by rw [mul_assoc, h, inv_mul_cancel_left])
  let m : (P ⊓ K : Subgroup G) := ⟨(p₂ : G)⁻¹ * (p₁ : G), P.mul_mem (P.inv_mem p₂.2) p₁.2,
    by rw [hm_eq]; exact K.mul_mem k₂.2 (K.inv_mem k₁.2)⟩
  have hp₁ : p₁ = p₂ * ⟨m.1, m.2.1⟩ := Subtype.ext (by change (p₁ : G) = _ * (_ * _); group)
  have hk₂ : k₂ = ⟨m.1, m.2.2⟩ * k₁ := Subtype.ext (by
    change (k₂ : G) = (p₂ : G)⁻¹ * (p₁ : G) * (k₁ : G); rw [hm_eq]; group)
  rw [hk₂, φ.2 m k₁, hp₁]
  simp only [map_mul, mul_apply_eq_comp, LinearMap.map_smul_of_tower, smul_smul]

/-- Under `G = P * K`, restriction to `K` gives a `K`-representation equivalence between
`(parabolicInd P π δ σ)|_K` and `compactPictureInd P π δ σ K`. -/
noncomputable def parabolicIndRestrictKEquiv (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) :
    Representation.Equiv ((parabolicInd P π δ σ).comp K.subtype)
      (compactPictureInd P π δ σ K) := by
  let extFun : compactPictureIndSubmodule P π δ σ K → G → W := fun φ g ↦
    let p : P := ⟨Classical.choose (hPK g), (Classical.choose_spec (hPK g)).1⟩
    let k : K := ⟨Classical.choose (Classical.choose_spec (hPK g)).2,
      (Classical.choose_spec (Classical.choose_spec (hPK g)).2).1⟩
    (δ (π p) : Rˣ) • σ (π p) ((φ : K → W) k)
  have hextFun_mul : ∀ (φ : compactPictureIndSubmodule P π δ σ K) (p : P) (k : K),
      extFun φ ((p : G) * (k : G)) = (δ (π p) : Rˣ) • σ (π p) ((φ : K → W) k) := fun φ p k ↦
    compactPicture_extend_wellDefined φ
      ((Classical.choose_spec (Classical.choose_spec (hPK ((p : G) * (k : G)))).2).2).symm
  have hextFun_mem : ∀ φ : compactPictureIndSubmodule P π δ σ K,
      extFun φ ∈ parabolicIndSubmodule P π δ σ := fun φ p g ↦ by
    obtain ⟨p₀, hp₀, k₀, hk₀, rfl⟩ := hPK g
    rw [show (p : G) * (p₀ * k₀) = ((p * ⟨p₀, hp₀⟩ : P) : G) * (⟨k₀, hk₀⟩ : K) by simp [mul_assoc],
      hextFun_mul φ (p * ⟨p₀, hp₀⟩) ⟨k₀, hk₀⟩, hextFun_mul φ ⟨p₀, hp₀⟩ ⟨k₀, hk₀⟩]
    simp only [map_mul, mul_apply_eq_comp, LinearMap.map_smul_of_tower, smul_smul]
  refine
    { toFun f := ⟨fun k ↦ (f : G → W) k, fun m k ↦ f.2 ⟨m.1, m.2.1⟩ k⟩
      invFun φ := ⟨extFun φ, hextFun_mem φ⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl
      left_inv f := Subtype.ext (funext fun g ↦ by
        obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
        exact (hextFun_mul _ ⟨p, hp⟩ ⟨k, hk⟩).trans (f.2 ⟨p, hp⟩ k).symm)
      right_inv φ := Subtype.ext (funext fun k ↦ by simpa using hextFun_mul φ 1 k)
      isIntertwining' _ := by ext; rfl }

/-- Forward evaluation of `Representation.parabolicIndRestrictKEquiv`: restriction to `K`. -/
@[simp, grind =]
theorem coe_parabolicIndRestrictKEquiv_apply (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (f : parabolicIndSubmodule P π δ σ) (k : K) :
    (parabolicIndRestrictKEquiv P π δ σ K hPK f : K → W) k = (f : G → W) k := by rfl

/-- Inverse evaluation of `Representation.parabolicIndRestrictKEquiv` on `p * k`. -/
@[simp, grind =]
theorem coe_parabolicIndRestrictKEquiv_symm_apply_mul (P : Subgroup G) (π : P →* M)
    (δ : M →* Rˣ) (σ : Representation R M W) (K : Subgroup G)
    (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (φ : compactPictureIndSubmodule P π δ σ K) (p : P) (k : K) :
    ((parabolicIndRestrictKEquiv P π δ σ K hPK).symm φ : G → W) ((p : G) * (k : G)) =
      (δ (π p) : Rˣ) • σ (π p) ((φ : K → W) k) := by
  rw [((parabolicIndRestrictKEquiv P π δ σ K hPK).symm φ).2 p k]
  exact congrArg ((δ (π p) : Rˣ) • σ (π p) ·) (congrFun (congrArg Subtype.val
    ((parabolicIndRestrictKEquiv P π δ σ K hPK).apply_symm_apply φ)) k)

end CompactPicture

/-! ### Spherical (`K`-invariant) vectors and multiplicity-one -/

section SphericalVectors

variable {R G M W : Type*} [CommRing R] [Group G] [Group M] [AddCommGroup W] [Module R W]

/-- The `K`-fixed (`K`-spherical) submodule of `parabolicInd P π δ σ`. -/
noncomputable def parabolicIndInvariantsK (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) : Submodule R (parabolicIndSubmodule P π δ σ) :=
  invariants ((parabolicInd P π δ σ).comp K.subtype)

/-- Definitional unfolding of `Representation.parabolicIndInvariantsK`. -/
theorem parabolicIndInvariantsK_def (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) :
    parabolicIndInvariantsK P π δ σ K =
      invariants ((parabolicInd P π δ σ).comp K.subtype) := by rfl

/-- Membership characterization for `Representation.parabolicIndInvariantsK`. -/
@[simp, grind =]
theorem mem_parabolicIndInvariantsK_iff {P : Subgroup G} {π : P →* M} {δ : M →* Rˣ}
    {σ : Representation R M W} {K : Subgroup G} {f : parabolicIndSubmodule P π δ σ} :
    f ∈ parabolicIndInvariantsK P π δ σ K ↔
      ∀ (k : K) (g : G), (f : G → W) (g * (k : G)) = (f : G → W) g := by
  rw [parabolicIndInvariantsK_def, mem_invariants]
  exact ⟨fun hf k g ↦ congrFun (congrArg Subtype.val (hf k)) g,
    fun hf k ↦ Subtype.ext (funext fun g ↦ hf k g)⟩

/-- Under `G = P * K`, evaluation at `1` identifies `K`-invariants of `parabolicInd P π δ σ`
with `(P ⊓ K)`-invariants of `twistedParabolicRep P π δ σ`. -/
noncomputable def evalOneSphericalEquiv (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) :
    parabolicIndInvariantsK P π δ σ K ≃ₗ[R]
      invariants
        ((twistedParabolicRep P π δ σ).comp (Subgroup.inclusion (inf_le_left : P ⊓ K ≤ P))) where
  toFun f :=
    ⟨(f.1 : G → W) 1, (mem_invariants _ _).mpr fun m ↦ by
      change (δ (π ⟨m.1, m.2.1⟩) : Rˣ) • σ (π ⟨m.1, m.2.1⟩) ((f.1 : G → W) 1) = (f.1 : G → W) 1
      rw [← f.1.2 ⟨m.1, m.2.1⟩ 1, mul_one]
      simpa using (mem_parabolicIndInvariantsK_iff.mp f.2) ⟨m.1, m.2.2⟩ 1⟩
  invFun w :=
    let φ : compactPictureIndSubmodule P π δ σ K :=
      ⟨fun _ ↦ (w : W), fun m _ ↦ ((mem_invariants _ _).mp w.2 m).symm⟩
    ⟨(parabolicIndRestrictKEquiv P π δ σ K hPK).symm φ,
      mem_parabolicIndInvariantsK_iff.mpr fun k₀ g ↦ by
        obtain ⟨p, hp, k₁, hk₁, rfl⟩ := hPK g
        rw [show p * k₁ * (k₀ : G) = ((⟨p, hp⟩ : P) : G) * ((⟨k₁, hk₁⟩ * k₀ : K) : G) by
          simp [mul_assoc], coe_parabolicIndRestrictKEquiv_symm_apply_mul,
          coe_parabolicIndRestrictKEquiv_symm_apply_mul P π δ σ K hPK φ ⟨p, hp⟩ ⟨k₁, hk₁⟩]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (Subtype.ext (funext fun g ↦ by
    obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
    change ((parabolicIndRestrictKEquiv P π δ σ K hPK).symm _ : G → W)
      (((⟨p, hp⟩ : P) : G) * ((⟨k, hk⟩ : K) : G)) = (f.1 : G → W) (p * k)
    rw [coe_parabolicIndRestrictKEquiv_symm_apply_mul,
      (mem_parabolicIndInvariantsK_iff.mp f.2) ⟨k, hk⟩ p]
    simpa [mul_one] using (f.1.2 ⟨p, hp⟩ 1).symm))
  right_inv w := Subtype.ext (by
    simpa using coe_parabolicIndRestrictKEquiv_symm_apply_mul P π δ σ K hPK
      ⟨fun _ ↦ (w : W), fun m _ ↦ ((mem_invariants _ _).mp w.2 m).symm⟩ 1 1)

/-- Evaluation formula for `Representation.evalOneSphericalEquiv`. -/
@[simp, grind =]
theorem coe_evalOneSphericalEquiv_apply (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (f : parabolicIndInvariantsK P π δ σ K) :
    (evalOneSphericalEquiv P π δ σ K hPK f : W) = (f.1 : G → W) 1 := by rfl

/-- Evaluation formula for `(Representation.evalOneSphericalEquiv).symm` on `p * k`. -/
@[simp, grind =]
theorem coe_evalOneSphericalEquiv_symm_apply_mul (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (σ : Representation R M W) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (w : invariants
      ((twistedParabolicRep P π δ σ).comp (Subgroup.inclusion (inf_le_left : P ⊓ K ≤ P))))
    (p : P) (k : K) :
    (((evalOneSphericalEquiv P π δ σ K hPK).symm w).1 : G → W) ((p : G) * (k : G)) =
      (δ (π p) : Rˣ) • σ (π p) (w : W) :=
  coe_parabolicIndRestrictKEquiv_symm_apply_mul P π δ σ K hPK
    ⟨fun _ ↦ (w : W), fun m _ ↦ ((mem_invariants _ _).mp w.2 m).symm⟩ p k

/-- For an unramified 1-dimensional character `χ : M →* Rˣ`, evaluation at `1` gives an
`R`-linear equivalence `parabolicIndInvariantsK P π δ (charRep χ) K ≃ₗ[R] R`. -/
noncomputable def evalOneUnramifiedEquiv (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (χ : M →* Rˣ) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (hUnram : ∀ m : (P ⊓ K : Subgroup G), δ (π ⟨m.1, m.2.1⟩) * χ (π ⟨m.1, m.2.1⟩) = 1) :
    parabolicIndInvariantsK P π δ (charRep χ) K ≃ₗ[R] R :=
  (evalOneSphericalEquiv P π δ (charRep χ) K hPK).trans
    { toFun w := (w : R)
      invFun x := ⟨x, (mem_invariants _ _).mpr fun m ↦ by
        change (δ (π ⟨m.1, m.2.1⟩) : Rˣ) • ((χ (π ⟨m.1, m.2.1⟩) : Rˣ) • x) = x
        rw [← mul_smul, hUnram m, one_smul]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := Subtype.ext rfl
      right_inv _ := rfl }

/-- Evaluation formula for `Representation.evalOneUnramifiedEquiv`. -/
@[simp, grind =]
theorem evalOneUnramifiedEquiv_apply (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (χ : M →* Rˣ) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (hUnram : ∀ m : (P ⊓ K : Subgroup G), δ (π ⟨m.1, m.2.1⟩) * χ (π ⟨m.1, m.2.1⟩) = 1)
    (f : parabolicIndInvariantsK P π δ (charRep χ) K) :
    evalOneUnramifiedEquiv P π δ χ K hPK hUnram f = (f.1 : G → R) 1 := by rfl

/-- Multiplicity-one for unramified principal series: `dim_R V^K = 1`. -/
theorem finrank_parabolicIndInvariantsK_eq_one [StrongRankCondition R] (P : Subgroup G)
    (π : P →* M) (δ : M →* Rˣ) (χ : M →* Rˣ) (K : Subgroup G)
    (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (hUnram : ∀ m : (P ⊓ K : Subgroup G), δ (π ⟨m.1, m.2.1⟩) * χ (π ⟨m.1, m.2.1⟩) = 1) :
    Module.finrank R (parabolicIndInvariantsK P π δ (charRep χ) K) = 1 := by
  rw [(evalOneUnramifiedEquiv P π δ χ K hPK hUnram).finrank_eq, Module.finrank_self]

/-- The unique normalized `K`-spherical vector `f₀` in `parabolicInd P π δ (charRep χ)`. -/
noncomputable def normalizedSphericalVector (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (χ : M →* Rˣ) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (hUnram : ∀ m : (P ⊓ K : Subgroup G), δ (π ⟨m.1, m.2.1⟩) * χ (π ⟨m.1, m.2.1⟩) = 1) :
    parabolicIndInvariantsK P π δ (charRep χ) K :=
  (evalOneUnramifiedEquiv P π δ χ K hPK hUnram).symm 1

/-- Value of `Representation.normalizedSphericalVector` at `1`. -/
@[simp, grind =]
theorem normalizedSphericalVector_apply_one (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (χ : M →* Rˣ) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (hUnram : ∀ m : (P ⊓ K : Subgroup G), δ (π ⟨m.1, m.2.1⟩) * χ (π ⟨m.1, m.2.1⟩) = 1) :
    ((normalizedSphericalVector P π δ χ K hPK hUnram).1 : G → R) 1 = 1 := by
  rw [← evalOneUnramifiedEquiv_apply P π δ χ K hPK hUnram]
  exact (evalOneUnramifiedEquiv P π δ χ K hPK hUnram).apply_symm_apply 1

/-- Value of `Representation.normalizedSphericalVector` on an Iwasawa product `p * k`. -/
@[simp, grind =]
theorem normalizedSphericalVector_apply_mul (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ)
    (χ : M →* Rˣ) (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (hUnram : ∀ m : (P ⊓ K : Subgroup G), δ (π ⟨m.1, m.2.1⟩) * χ (π ⟨m.1, m.2.1⟩) = 1)
    (p : P) (k : K) :
    ((normalizedSphericalVector P π δ χ K hPK hUnram).1 : G → R) ((p : G) * (k : G)) =
      ((δ (π p) * χ (π p) : Rˣ) : R) := by
  simp only [normalizedSphericalVector, evalOneUnramifiedEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.coe_symm_mk, coe_evalOneSphericalEquiv_symm_apply_mul,
    charRep_apply, Units.smul_def, smul_eq_mul, mul_one, Units.val_mul]

/-- Every `K`-invariant vector in an unramified induced representation is a scalar multiple of
`normalizedSphericalVector`. -/
theorem sphericalVector_unique (P : Subgroup G) (π : P →* M) (δ : M →* Rˣ) (χ : M →* Rˣ)
    (K : Subgroup G) (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (hUnram : ∀ m : (P ⊓ K : Subgroup G), δ (π ⟨m.1, m.2.1⟩) * χ (π ⟨m.1, m.2.1⟩) = 1)
    (f : parabolicIndInvariantsK P π δ (charRep χ) K) :
    f = ((f.1 : G → R) 1) • normalizedSphericalVector P π δ χ K hPK hUnram := by
  apply (evalOneUnramifiedEquiv P π δ χ K hPK hUnram).injective; simp [normalizedSphericalVector]

end SphericalVectors

end Representation

namespace Matrix.GeneralLinearGroup

open PaperLib.Matrix PaperLib.Matrix.GeneralLinearGroup

/-! ### Unramified characters, Borel factorization, and `GL_n(ℝ)` / `SL_n(ℝ)` principal series -/

section BorelFactorization

/-- The unramified complex character `t ↦ exp (∑ i, ν_i log |t_i|)` of `Fin n → ℝˣ`. -/
noncomputable def diagUnramifiedChar (n : ℕ) (ν : Fin n → ℂ) : (Fin n → ℝˣ) →* ℂˣ where
  toFun t := Units.mk0 (Complex.exp (∑ i : Fin n, ν i * (Real.log |(t i : ℝ)| : ℂ)))
    (Complex.exp_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' t₁ t₂ := Units.ext <| by
    simp only [Units.val_mul, Units.val_mk0, Pi.mul_apply, abs_mul, ← Complex.exp_add,
      ← Finset.sum_add_distrib]
    exact congrArg Complex.exp (Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.log_mul (abs_ne_zero.mpr (t₁ i).ne_zero) (abs_ne_zero.mpr (t₂ i).ne_zero),
        Complex.ofReal_add, mul_add])

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.diagUnramifiedChar`. -/
theorem diagUnramifiedChar_def (n : ℕ) (ν : Fin n → ℂ) (t : Fin n → ℝˣ) :
    (diagUnramifiedChar n ν t : ℂ) =
      Complex.exp (∑ i : Fin n, ν i * (Real.log |(t i : ℝ)| : ℂ)) := by rfl

/-- Pointwise evaluation of `Matrix.GeneralLinearGroup.diagUnramifiedChar`. -/
@[simp, grind =]
theorem coe_diagUnramifiedChar_apply (n : ℕ) (ν : Fin n → ℂ) (t : Fin n → ℝˣ) :
    ((diagUnramifiedChar n ν t : ℂˣ) : ℂ) =
      Complex.exp (∑ i : Fin n, ν i * (Real.log |(t i : ℝ)| : ℂ)) := by rfl

/-- The unramified character at `ν = 0` is trivial. -/
theorem diagUnramifiedChar_zero (n : ℕ) : diagUnramifiedChar n 0 = 1 := by
  ext t; simp [coe_diagUnramifiedChar_apply]

private lemma posDiagonalSubgroup_le_upperTriangularGroup (n : ℕ) :
    TauCeti.posDiagonalSubgroup (Fin n) ℝ ≤ TauCeti.upperTriangularGroup (Fin n) ℝ := by
  intro a ha; rw [TauCeti.UpperTriangularGroup.mem_iff]
  obtain ⟨d, -, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp ha
  intro i j hji; rw [had, Matrix.diagonal_apply_ne d (ne_of_gt (show j < i from hji))]

/-- **Borel-orthogonal factorization of `GL(n, ℝ)`**: every `g : GL (Fin n) ℝ` factors as
`g = b * k` with `b` upper triangular and `k` orthogonal. -/
theorem exists_upperTriangular_mul_unitary {n : ℕ} (g : GL (Fin n) ℝ) :
    ∃ b ∈ TauCeti.upperTriangularGroup (Fin n) ℝ,
      ∃ k ∈ unitarySubgroup (GL (Fin n) ℝ), g = b * k := by
  obtain ⟨⟨u, a, k⟩, hmul⟩ := (existsUnique_rightIwasawa g).exists
  exact ⟨u.1 * a.1, mul_mem
    (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u.2)
    (posDiagonalSubgroup_le_upperTriangularGroup n a.2), k.1, k.2, hmul.symm⟩

private lemma diagonalTorus_conj_upperUnitriangularGroup {n : ℕ} {d u : GL (Fin n) ℝ}
    (hd : d ∈ TauCeti.diagonalTorus ℝ n) (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    d * u * d⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  obtain ⟨t, rfl⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hd
  have hdinv : ((TauCeti.diagGL t)⁻¹ : GL (Fin n) ℝ) = TauCeti.diagGL t⁻¹ := (map_inv _ _).symm
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [Units.val_mul, hdinv, TauCeti.diagGL_coe, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · rw [hu'.isUpperTriangular hji, mul_zero, zero_mul]
  · rw [hu'.apply_diag i, Pi.inv_apply, Units.val_inv_eq_inv_val, mul_one,
      mul_inv_cancel₀ (t i).ne_zero]

/-- Left multiplication by `b ∈ B_n(ℝ)` scales `rightIwasawaDiag g i` by `|b_{i,i}|`. -/
theorem rightIwasawaDiag_mul_left_upperTriangular {n : ℕ} {b : GL (Fin n) ℝ}
    (hb : b ∈ TauCeti.upperTriangularGroup (Fin n) ℝ) (g : GL (Fin n) ℝ) (i : Fin n) :
    rightIwasawaDiag (b * g) i = |(b : Matrix (Fin n) (Fin n) ℝ) i i| * rightIwasawaDiag g i := by
  let d := TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩; let u := b * (TauCeti.diagGL d)⁻¹
  have hu_mem : u ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ :=
    (TauCeti.UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff
      ⟨b, hb⟩ d).mpr rfl
  let aU : Fin n → ℝˣ := fun j ↦ Units.mk0 |(d j : ℝ)| (abs_ne_zero.mpr (d j).ne_zero)
  let sU : Fin n → ℝˣ :=
    fun j ↦ Units.mk0 (if 0 < (d j : ℝ) then 1 else -1) (by split_ifs <;> norm_num)
  let a := TauCeti.diagGL aU; let s := TauCeti.diagGL sU
  have ha_mem : a ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ :=
    TauCeti.diagGL_mem_posDiagonalSubgroup_iff.mpr fun j ↦ abs_pos.mpr (d j).ne_zero
  have hs_diag := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨sU, rfl⟩
  have hs_orth : s ∈ unitarySubgroup (GL (Fin n) ℝ) := by
    rw [TauCeti.mem_unitarySubgroup_GL_iff]; ext p q
    by_cases hpq : p = q
    · simp [s, sU, hpq, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [s, sU, hpq]
  have has_eq : a * s = TauCeti.diagGL d := by
    rw [← map_mul]; congr 1; ext j; by_cases h : 0 < (d j : ℝ)
    · simp [aU, sU, h, abs_of_pos h]
    · simp [aU, sU, h, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) (d j).ne_zero)]
  have hb_eq : b = u * a * s := by dsimp only [u]; rw [mul_assoc, has_eq, inv_mul_cancel_right]
  obtain ⟨⟨ug, ag, kg⟩, hmul_g⟩ := (existsUnique_rightIwasawa g).exists
  obtain ⟨dag, -, hag⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp ag.2
  have hs_canc : s⁻¹ * (ag : GL (Fin n) ℝ) * s = ag := by
    have hc : s * (ag : GL (Fin n) ℝ) = ag.1 * s := Units.ext (by
      simp only [Units.val_mul, hag, s, TauCeti.diagGL_coe, Matrix.diagonal_mul_diagonal]
      congr 1; ext j; exact mul_comm _ _)
    rw [mul_assoc, ← hc, inv_mul_cancel_left]
  have hmul : (u * (a * (s * ug.1 * s⁻¹) * a⁻¹)) * (a * ag.1) * (s * kg.1) = b * g := by
    rw [show (u * (a * (s * ug.1 * s⁻¹) * a⁻¹)) * (a * ag.1) * (s * kg.1) =
      (u * a * s) * (ug.1 * (s⁻¹ * ag.1 * s) * kg.1) by group, hs_canc, ← hb_eq, hmul_g]
  have hu_new := mul_mem hu_mem (posDiagonalSubgroup_conj_upperUnitriangularGroup ha_mem
    (diagonalTorus_conj_upperUnitriangularGroup hs_diag ug.2))
  rw [rightIwasawaDiag_eq_of_mul_mul hu_new (mul_mem ha_mem ag.2) (mul_mem hs_orth kg.2) hmul i,
    rightIwasawaDiag_eq_of_mul_mul ug.2 ag.2 kg.2 hmul_g i, Units.val_mul, hag,
    TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
  simp only [aU, Units.val_mk0, d, TauCeti.UpperTriangularGroup.diag_apply_val]

/-- Every matrix in `B_n(ℝ) ∩ O(n)` has diagonal entries of absolute value `1`. -/
theorem upperTriangular_inter_unitary_abs_diag_eq_one {n : ℕ} {m : GL (Fin n) ℝ}
    (hmB : m ∈ TauCeti.upperTriangularGroup (Fin n) ℝ)
    (hmK : m ∈ unitarySubgroup (GL (Fin n) ℝ)) (i : Fin n) :
    |(m : Matrix (Fin n) (Fin n) ℝ) i i| = 1 := by
  have h1 := rightIwasawaDiag_mul_left_upperTriangular hmB 1 i
  rw [mul_one, rightIwasawaDiag_one, mul_one] at h1
  exact h1.symm.trans (by
    simpa [one_mul, rightIwasawaDiag_one] using rightIwasawaDiag_mul_right_orth 1 hmK i)

/-- Every unramified character `diagUnramifiedChar n ν` is trivial on `B_n(ℝ) ∩ O(n)`. -/
theorem glPrincipalSeries_unramified_diag {n : ℕ} (ν : Fin n → ℂ)
    (m : (TauCeti.upperTriangularGroup (Fin n) ℝ ⊓
      unitarySubgroup (GL (Fin n) ℝ) : Subgroup (GL (Fin n) ℝ))) :
    diagUnramifiedChar n ν (TauCeti.UpperTriangularGroup.diag ⟨m.1, m.2.1⟩) = 1 := by
  apply Units.ext; simp only [coe_diagUnramifiedChar_apply, Units.val_one]
  convert Complex.exp_zero; refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [TauCeti.UpperTriangularGroup.diag_apply_val,
    upperTriangular_inter_unitary_abs_diag_eq_one m.2.1 m.2.2 i]

/-- The product of unramified characters `diagUnramifiedChar n ρ` and `diagUnramifiedChar n ν` is
trivial on `B_n(ℝ) ∩ O(n)`. -/
theorem glPrincipalSeries_unramified {n : ℕ} (ρ ν : Fin n → ℂ)
    (m : (TauCeti.upperTriangularGroup (Fin n) ℝ ⊓
      unitarySubgroup (GL (Fin n) ℝ) : Subgroup (GL (Fin n) ℝ))) :
    diagUnramifiedChar n ρ (TauCeti.UpperTriangularGroup.diag ⟨m.1, m.2.1⟩) *
      diagUnramifiedChar n ν (TauCeti.UpperTriangularGroup.diag ⟨m.1, m.2.1⟩) = 1 := by
  rw [glPrincipalSeries_unramified_diag ρ m, glPrincipalSeries_unramified_diag ν m, one_mul]

/-- **Multiplicity-one for unramified `GL_n(ℝ)` principal series**: `dim_ℂ V^{O(n)} = 1`. -/
theorem finrank_glPrincipalSeriesInvariantsK_eq_one (n : ℕ) (ρ ν : Fin n → ℂ) :
    Module.finrank ℂ (Representation.parabolicIndInvariantsK
      (TauCeti.upperTriangularGroup (Fin n) ℝ) TauCeti.UpperTriangularGroup.diag
      (diagUnramifiedChar n ρ) (Representation.charRep (diagUnramifiedChar n ν))
      (unitarySubgroup (GL (Fin n) ℝ))) = 1 :=
  Representation.finrank_parabolicIndInvariantsK_eq_one _ _ _ _ _
    exists_upperTriangular_mul_unitary (glPrincipalSeries_unramified ρ ν)

/-- The upper-triangular Borel subgroup of `SL(n, ℝ)`. -/
def slBorelSubgroup (n : ℕ) : Subgroup (specialLinearMatrixSubgroup (Fin n) ℝ) :=
  (TauCeti.upperTriangularGroup (Fin n) ℝ).comap (specialLinearMatrixSubgroup (Fin n) ℝ).subtype

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.slBorelSubgroup`. -/
theorem slBorelSubgroup_def (n : ℕ) : slBorelSubgroup n =
    (TauCeti.upperTriangularGroup (Fin n) ℝ).comap
      (specialLinearMatrixSubgroup (Fin n) ℝ).subtype := by rfl

/-- Membership characterization for `Matrix.GeneralLinearGroup.slBorelSubgroup`. -/
@[simp, grind =]
theorem mem_slBorelSubgroup_iff {n : ℕ} {g : specialLinearMatrixSubgroup (Fin n) ℝ} :
    g ∈ slBorelSubgroup n ↔ (g : GL (Fin n) ℝ) ∈ TauCeti.upperTriangularGroup (Fin n) ℝ := by rfl

/-- The special orthogonal subgroup `SO(n)` viewed as a subgroup of `SL(n, ℝ)`. -/
def slSOSubgroup (n : ℕ) : Subgroup (specialLinearMatrixSubgroup (Fin n) ℝ) :=
  (TauCeti.GLSpecialUnitary (Fin n) ℝ).comap (specialLinearMatrixSubgroup (Fin n) ℝ).subtype

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.slSOSubgroup`. -/
theorem slSOSubgroup_def (n : ℕ) : slSOSubgroup n =
    (TauCeti.GLSpecialUnitary (Fin n) ℝ).comap
      (specialLinearMatrixSubgroup (Fin n) ℝ).subtype := by rfl

/-- Membership characterization for `Matrix.GeneralLinearGroup.slSOSubgroup`. -/
@[simp, grind =]
theorem mem_slSOSubgroup_iff {n : ℕ} {g : specialLinearMatrixSubgroup (Fin n) ℝ} :
    g ∈ slSOSubgroup n ↔ (g : GL (Fin n) ℝ) ∈ TauCeti.GLSpecialUnitary (Fin n) ℝ := by rfl

/-- The diagonal projection homomorphism from `slBorelSubgroup n` to `(Fin n → ℝˣ)`. -/
def slBorelDiag (n : ℕ) : slBorelSubgroup n →* (Fin n → ℝˣ) :=
  TauCeti.UpperTriangularGroup.diag.comp
    { toFun := fun b ↦ ⟨b.1.1, mem_slBorelSubgroup_iff.mp b.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.slBorelDiag`. -/
theorem slBorelDiag_def (n : ℕ) (b : slBorelSubgroup n) : slBorelDiag n b =
    TauCeti.UpperTriangularGroup.diag ⟨b.1.1, mem_slBorelSubgroup_iff.mp b.2⟩ := by
  rw [slBorelDiag]; rfl

/-- Entrywise evaluation of `Matrix.GeneralLinearGroup.slBorelDiag`. -/
@[simp, grind =]
theorem slBorelDiag_apply_val (n : ℕ) (b : slBorelSubgroup n) (i : Fin n) :
    ((slBorelDiag n b i : ℝˣ) : ℝ) = ((b.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i i := by
  rw [slBorelDiag_def]
  exact TauCeti.UpperTriangularGroup.diag_apply_val ⟨b.1.1, mem_slBorelSubgroup_iff.mp b.2⟩ i

private lemma mem_specialLinear_of_glSpecialUnitary {n : ℕ} {k : GL (Fin n) ℝ}
    (hk : k ∈ TauCeti.GLSpecialUnitary (Fin n) ℝ) :
    k ∈ specialLinearMatrixSubgroup (Fin n) ℝ := by
  rw [TauCeti.GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det, Subgroup.mem_inf,
    MonoidHom.mem_ker, Units.ext_iff, GeneralLinearGroup.val_det_apply, Units.val_one] at hk
  exact mem_specialLinearMatrixSubgroup_iff.mpr hk.2

private lemma gl_det_unitary_abs_eq_one {n : ℕ} {k : GL (Fin n) ℝ}
    (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ)) : |(k : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  simpa only [Real.norm_eq_abs] using CStarRing.norm_of_mem_unitary
    (Matrix.det_of_mem_unitary (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk))

private lemma sl_rightIwasawa_factors {n : ℕ} (g : specialLinearMatrixSubgroup (Fin n) ℝ) :
    ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ, ∃ a ∈ slPosDiagonalSubgroup n,
      ∃ k ∈ TauCeti.GLSpecialUnitary (Fin n) ℝ, u * a * k = g.1 := by
  obtain ⟨⟨u, a, k⟩, hmul⟩ := (existsUnique_rightIwasawa g.1).exists
  obtain ⟨d, hd, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp a.2
  have hdet_u :=
    mem_specialLinearMatrixSubgroup_iff.mp (upperUnitriangularGroup_le_specialLinear n ℝ u.2)
  have hdet_a : ((a : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = ∏ i, d i := by
    rw [had, Matrix.det_diagonal]
  have hdet_g : (∏ i, d i) * ((k : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have hg := mem_specialLinearMatrixSubgroup_iff.mp g.2
    rw [← hmul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hdet_u, one_mul,
      hdet_a] at hg; exact hg
  have habs := congrArg abs hdet_g
  rw [abs_mul, abs_of_pos (Finset.prod_pos fun i _ ↦ hd i), gl_det_unitary_abs_eq_one k.2,
    mul_one, abs_one] at habs
  refine ⟨u.1, u.2, a.1, mem_slPosDiagonalSubgroup_iff.mpr ⟨a.2, hdet_a.trans habs⟩,
    k.1, ?_, hmul⟩
  rw [TauCeti.GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det, Subgroup.mem_inf,
    MonoidHom.mem_ker, Units.ext_iff, GeneralLinearGroup.val_det_apply, Units.val_one]
  exact ⟨k.2, by simpa only [habs, one_mul] using hdet_g⟩

/-- **Borel-orthogonal factorization of `SL(n, ℝ)`**: every `g ∈ SL(n, ℝ)` factors as `b * k`
with `b ∈ slBorelSubgroup n` and `k ∈ slSOSubgroup n`. -/
theorem exists_slBorel_mul_slSO {n : ℕ} (g : specialLinearMatrixSubgroup (Fin n) ℝ) :
    ∃ b ∈ slBorelSubgroup n, ∃ k ∈ slSOSubgroup n, g = b * k := by
  obtain ⟨u, hu, a, ha, k, hk, hmul⟩ := sl_rightIwasawa_factors g
  exact ⟨⟨u * a, mul_mem (upperUnitriangularGroup_le_specialLinear n ℝ hu)
      (mem_specialLinearMatrixSubgroup_iff.mpr (mem_slPosDiagonalSubgroup_iff.mp ha).2)⟩,
    mem_slBorelSubgroup_iff.mpr (mul_mem
      (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)
      (posDiagonalSubgroup_le_upperTriangularGroup n (mem_slPosDiagonalSubgroup_iff.mp ha).1)),
    ⟨k, mem_specialLinear_of_glSpecialUnitary hk⟩, mem_slSOSubgroup_iff.mpr hk,
    Subtype.ext hmul.symm⟩

/-- Unramified compatibility on `SL(n, ℝ)`: `diagUnramifiedChar` is trivial on
`B_{SL} ∩ SO(n)`. -/
theorem slPrincipalSeries_unramified {n : ℕ} (ρ ν : Fin n → ℂ)
    (m : (slBorelSubgroup n ⊓ slSOSubgroup n :
      Subgroup (specialLinearMatrixSubgroup (Fin n) ℝ))) :
    diagUnramifiedChar n ρ (slBorelDiag n ⟨m.1, m.2.1⟩) *
      diagUnramifiedChar n ν (slBorelDiag n ⟨m.1, m.2.1⟩) = 1 :=
  glPrincipalSeries_unramified ρ ν ⟨(m.1 : GL (Fin n) ℝ), mem_slBorelSubgroup_iff.mp m.2.1,
    TauCeti.GLSpecialUnitary.le_unitarySubgroup (mem_slSOSubgroup_iff.mp m.2.2)⟩

/-- **Multiplicity-one for unramified `SL_n(ℝ)` principal series**: `dim_ℂ V^{SO(n)} = 1`. -/
theorem finrank_slPrincipalSeriesInvariantsK_eq_one (n : ℕ) (ρ ν : Fin n → ℂ) :
    Module.finrank ℂ (Representation.parabolicIndInvariantsK (slBorelSubgroup n) (slBorelDiag n)
      (diagUnramifiedChar n ρ) (Representation.charRep (diagUnramifiedChar n ν))
      (slSOSubgroup n)) = 1 :=
  Representation.finrank_parabolicIndInvariantsK_eq_one _ _ _ _ _
    exists_slBorel_mul_slSO (slPrincipalSeries_unramified ρ ν)

end BorelFactorization

section PrincipalCharSection

/-- The smooth normalized spherical section `φ_ν` on `GL (Fin n) ℝ` given by
`exp (∑ i, ν_i log (rightIwasawaDiag g i))`. -/
noncomputable def principalCharSection (n : ℕ) (ν : Fin n → ℂ) (g : GL (Fin n) ℝ) : ℂ :=
  Complex.exp (∑ i : Fin n, ν i * (Real.log (rightIwasawaDiag g i) : ℂ))

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.principalCharSection`. -/
theorem principalCharSection_def (n : ℕ) (ν : Fin n → ℂ) (g : GL (Fin n) ℝ) :
    principalCharSection n ν g =
      Complex.exp (∑ i : Fin n, ν i * (Real.log (rightIwasawaDiag g i) : ℂ)) := by rfl

/-- Normalization at the identity matrix: `principalCharSection n ν 1 = 1`. -/
@[simp, grind =]
theorem principalCharSection_one (n : ℕ) (ν : Fin n → ℂ) : principalCharSection n ν 1 = 1 := by
  simp [principalCharSection]

/-- `principalCharSection n ν g` is everywhere nonzero. -/
theorem principalCharSection_ne_zero (n : ℕ) (ν : Fin n → ℂ) (g : GL (Fin n) ℝ) :
    principalCharSection n ν g ≠ 0 := Complex.exp_ne_zero _

/-- Right `O(n)`-invariance of `principalCharSection`. -/
theorem principalCharSection_mul_right_orth {n : ℕ} (ν : Fin n → ℂ) (g : GL (Fin n) ℝ)
    {k : GL (Fin n) ℝ} (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ)) :
    principalCharSection n ν (g * k) = principalCharSection n ν g := by
  simp only [principalCharSection, rightIwasawaDiag_mul_right_orth g hk]

private lemma principalCharSection_of_diag_scale {n : ℕ} (ν : Fin n → ℂ)
    {g x : GL (Fin n) ℝ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hd : ∀ i, rightIwasawaDiag x i = c i * rightIwasawaDiag g i) :
    principalCharSection n ν x = (∏ i : Fin n,
      Complex.exp (ν i * (Real.log (c i) : ℂ))) * principalCharSection n ν g := by
  simp only [principalCharSection, ← Complex.exp_sum, ← Complex.exp_add,
    ← Finset.sum_add_distrib]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun i _ ↦ by
    rw [hd i, Real.log_mul (hc i).ne' (rightIwasawaDiag_pos g i).ne',
      Complex.ofReal_add, mul_add])

/-- Left `(U * A_+)` transformation law for `principalCharSection`. -/
theorem principalCharSection_mul_left_unip_diag {n : ℕ} (ν : Fin n → ℂ) {u a : GL (Fin n) ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ)
    (ha : a ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    principalCharSection n ν (u * a * g) = (∏ i : Fin n, Complex.exp
      (ν i * (Real.log ((a : Matrix (Fin n) (Fin n) ℝ) i i) : ℂ))) *
        principalCharSection n ν g :=
  principalCharSection_of_diag_scale ν (TauCeti.apply_diag_pos_of_mem_posDiagonalSubgroup ha)
    (rightIwasawaDiag_mul_left_unip_diag hu ha g)

/-- Multiplicative splitting of `principalCharSection` under left multiplication by `u * a`. -/
theorem principalCharSection_mul_left_unip_diag_eq {n : ℕ} (ν : Fin n → ℂ) {u a : GL (Fin n) ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ)
    (ha : a ∈ TauCeti.posDiagonalSubgroup (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    principalCharSection n ν (u * a * g) =
      principalCharSection n ν (u * a) * principalCharSection n ν g := by
  have h1 := principalCharSection_mul_left_unip_diag ν hu ha 1
  simp only [mul_one, principalCharSection_one] at h1
  rw [principalCharSection_mul_left_unip_diag ν hu ha g, h1]

/-- Left Borel transformation law for `principalCharSection` under any `b ∈ B_n(ℝ)`. -/
theorem principalCharSection_mul_left_upperTriangular {n : ℕ} (ν : Fin n → ℂ) {b : GL (Fin n) ℝ}
    (hb : b ∈ TauCeti.upperTriangularGroup (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    principalCharSection n ν (b * g) = (∏ i : Fin n, Complex.exp
      (ν i * (Real.log |(b : Matrix (Fin n) (Fin n) ℝ) i i| : ℂ))) *
        principalCharSection n ν g :=
  principalCharSection_of_diag_scale ν (fun i ↦ abs_pos.mpr <| by
    rw [← TauCeti.UpperTriangularGroup.diag_apply_val ⟨b, hb⟩ i]
    exact (TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩ i).ne_zero)
    (rightIwasawaDiag_mul_left_upperTriangular hb g)

/-- Multiplicative splitting of `principalCharSection` under left multiplication by
`b ∈ B_n(ℝ)`. -/
theorem principalCharSection_mul_left_upperTriangular_eq {n : ℕ} (ν : Fin n → ℂ)
    {b : GL (Fin n) ℝ} (hb : b ∈ TauCeti.upperTriangularGroup (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    principalCharSection n ν (b * g) =
      principalCharSection n ν b * principalCharSection n ν g := by
  have h1 := principalCharSection_mul_left_upperTriangular ν hb 1
  simp only [mul_one, principalCharSection_one] at h1
  rw [principalCharSection_mul_left_upperTriangular ν hb g, h1]

/-- Scalar scaling law for `principalCharSection` under `scalarGL n c`. -/
theorem principalCharSection_mul_scalar {n : ℕ} (ν : Fin n → ℂ) (g : GL (Fin n) ℝ) (c : ℝˣ) :
    principalCharSection n ν (g * scalarGL n c) = Complex.exp
      ((∑ i : Fin n, ν i) * (Real.log |(c : ℝ)| : ℂ)) * principalCharSection n ν g := by
  simpa only [← Complex.exp_sum, Finset.sum_mul] using principalCharSection_of_diag_scale ν
    (fun _ ↦ abs_pos.mpr c.ne_zero) (rightIwasawaDiag_mul_scalar g c)

/-- The abstract normalized `O(n)`-spherical vector in the unramified `GL_n(ℝ)` principal series
coincides pointwise with `principalCharSection n ν`. -/
theorem coe_normalizedSphericalVector_gl_eq_principalCharSection (n : ℕ) (ν : Fin n → ℂ)
    (g : GL (Fin n) ℝ) :
    ((Representation.normalizedSphericalVector
      (TauCeti.upperTriangularGroup (Fin n) ℝ) TauCeti.UpperTriangularGroup.diag 1
      (diagUnramifiedChar n ν) (unitarySubgroup (GL (Fin n) ℝ))
      exists_upperTriangular_mul_unitary (fun m ↦ by
        rw [MonoidHom.one_apply, one_mul]; exact glPrincipalSeries_unramified_diag ν m)).1 :
        GL (Fin n) ℝ → ℂ) g = principalCharSection n ν g := by
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_upperTriangular_mul_unitary g
  rw [Representation.normalizedSphericalVector_apply_mul _ _ _ _ _ _ _ ⟨b, hb⟩ ⟨k, hk⟩,
    MonoidHom.one_apply, one_mul, coe_diagUnramifiedChar_apply,
    principalCharSection_mul_right_orth ν b hk,
    show principalCharSection n ν b = principalCharSection n ν (b * 1) from by rw [mul_one],
    principalCharSection_mul_left_upperTriangular ν hb 1, principalCharSection_one, mul_one,
    ← Complex.exp_sum]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun i _ ↦ by
    rw [TauCeti.UpperTriangularGroup.diag_apply_val ⟨b, hb⟩ i])

end PrincipalCharSection

section SmoothPrincipalCharSection

open scoped Manifold Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] PaperLib.Matrix.matrixGroupChartedSpace

/-- **Smoothness of `principalCharSection`**: `g ↦ principalCharSection n ν g` is `C^∞` on
`GL (Fin n) ℝ`. -/
theorem contMDiff_principalCharSection (n : ℕ) (ν : Fin n → ℂ) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞ (principalCharSection n ν) := by
  have hsum : ∀ s : Finset (Fin n), ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞
      (fun g : GL (Fin n) ℝ ↦ ∑ i ∈ s, ν i * (Real.log (rightIwasawaDiag g i) : ℂ)) := by
    intro s; induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using contMDiff_const
    | @insert a s ha ih =>
      have ha_sm : ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞
          (fun g : GL (Fin n) ℝ ↦ ν a * (Real.log (rightIwasawaDiag g a) : ℂ)) := fun g ↦
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt.contMDiffAt).comp g
          ((Real.contDiffAt_log.mpr (rightIwasawaDiag_pos g a).ne').contMDiffAt.comp g
            (contMDiff_rightIwasawaDiag a g))
      exact (ha_sm.add ih).congr fun g ↦ Finset.sum_insert ha
  exact ((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp_contMDiff (hsum Finset.univ)).congr
    fun g ↦ (principalCharSection_def n ν g).symm

/-- **Smoothness of `slPrincipalCharSection`**: restriction to `SL(n, ℝ)` is `C^∞`. -/
theorem contMDiff_slPrincipalCharSection (n : ℕ) (ν : Fin n → ℂ) :
    ContMDiff 𝓘(ℝ, matrixLieModel (specialLinearMatrixSubgroup (Fin n) ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun g : specialLinearMatrixSubgroup (Fin n) ℝ ↦ principalCharSection n ν g.1) :=
  (contMDiff_principalCharSection n ν).comp
    (matrixEmbeddedLieData (specialLinearMatrixSubgroup (Fin n) ℝ)).contMDiff_subtypeVal

private lemma continuous_principalCharSection_linfty (n : ℕ) (ν : Fin n → ℂ) :
    Continuous (principalCharSection n ν) := (contMDiff_principalCharSection n ν).continuous

end SmoothPrincipalCharSection

section SLPrincipalCharSection

/-- Continuity of `principalCharSection n ν` on `GL (Fin n) ℝ` (in the entrywise topology). -/
theorem continuous_principalCharSection (n : ℕ) (ν : Fin n → ℂ) :
    Continuous (principalCharSection n ν) := by
  convert continuous_principalCharSection_linfty n ν
  exact (Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ).symm

/-- Normalized spherical section on `SL(n, ℝ)` restricting `principalCharSection n ν`. -/
noncomputable def slPrincipalCharSection (n : ℕ) (ν : Fin n → ℂ)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) : ℂ := principalCharSection n ν g.1

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.slPrincipalCharSection`. -/
theorem slPrincipalCharSection_def (n : ℕ) (ν : Fin n → ℂ)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) :
    slPrincipalCharSection n ν g = principalCharSection n ν g.1 := by rfl

/-- Normalization at the identity matrix in `SL(n, ℝ)`: `slPrincipalCharSection n ν 1 = 1`. -/
@[simp, grind =]
theorem slPrincipalCharSection_one (n : ℕ) (ν : Fin n → ℂ) :
    slPrincipalCharSection n ν 1 = 1 := by simp [slPrincipalCharSection]

/-- `slPrincipalCharSection n ν g` is everywhere nonzero. -/
theorem slPrincipalCharSection_ne_zero (n : ℕ) (ν : Fin n → ℂ)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) : slPrincipalCharSection n ν g ≠ 0 :=
  principalCharSection_ne_zero n ν g.1

/-- Right `SO(n)`-invariance of `slPrincipalCharSection`. -/
theorem slPrincipalCharSection_mul_right_so {n : ℕ} (ν : Fin n → ℂ)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) {k : specialLinearMatrixSubgroup (Fin n) ℝ}
    (hk : k ∈ slSOSubgroup n) :
    slPrincipalCharSection n ν (g * k) = slPrincipalCharSection n ν g :=
  principalCharSection_mul_right_orth ν g.1
    (TauCeti.GLSpecialUnitary.le_unitarySubgroup (mem_slSOSubgroup_iff.mp hk))

/-- Left `(U_n * A_{SL})`-transformation law for `slPrincipalCharSection`. -/
theorem slPrincipalCharSection_mul_left_unip_diag {n : ℕ} (ν : Fin n → ℂ)
    {u a : specialLinearMatrixSubgroup (Fin n) ℝ}
    (hu : (u : GL (Fin n) ℝ) ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ)
    (ha : (a : GL (Fin n) ℝ) ∈ slPosDiagonalSubgroup n)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) : slPrincipalCharSection n ν (u * a * g) =
      (∏ i : Fin n, Complex.exp (ν i * (Real.log ((a.1 : Matrix (Fin n) (Fin n) ℝ) i i) : ℂ))) *
        slPrincipalCharSection n ν g :=
  principalCharSection_mul_left_unip_diag ν hu (mem_slPosDiagonalSubgroup_iff.mp ha).1 g.1

/-- **`SL_n(ℝ)` spectral shift-invariance**: shifting `ν` by a constant leaves
`principalCharSection n ν g.1` unchanged on `SL(n, ℝ)`. -/
theorem principalCharSection_add_const_of_mem_specialLinear {n : ℕ} (ν : Fin n → ℂ) (c : ℂ)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) :
    principalCharSection n (fun i ↦ ν i + c) g.1 = principalCharSection n ν g.1 := by
  simp only [principalCharSection]
  have hlogsum : (∑ i : Fin n, (Real.log (rightIwasawaDiag g.1 i) : ℂ)) = 0 := by
    rw [← Complex.ofReal_sum, ← Real.log_prod fun i _ ↦ (rightIwasawaDiag_pos g.1 i).ne',
      slRightIwasawa_prod_rightIwasawaDiag_eq_one g, Real.log_one, Complex.ofReal_zero]
  exact congrArg Complex.exp (by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hlogsum, mul_zero, add_zero])

/-- Shift-invariance of `slPrincipalCharSection`: `slPrincipalCharSection n (fun i ↦ ν i + c)`
equals `slPrincipalCharSection n ν`. -/
theorem slPrincipalCharSection_add_const {n : ℕ} (ν : Fin n → ℂ) (c : ℂ) :
    slPrincipalCharSection n (fun i ↦ ν i + c) = slPrincipalCharSection n ν :=
  funext fun g ↦ principalCharSection_add_const_of_mem_specialLinear ν c g

/-- Continuity of `slPrincipalCharSection n ν` on `SL(n, ℝ)`. -/
theorem continuous_slPrincipalCharSection (n : ℕ) (ν : Fin n → ℂ) :
    Continuous (slPrincipalCharSection n ν) :=
  (continuous_principalCharSection n ν).comp continuous_subtype_val

end SLPrincipalCharSection

/-! ### Harish-Chandra elementary spherical functions and functional equations -/

section SphericalFunctions

/-- Second-countable topology on `GL (Fin n) ℝ` inherited from entrywise matrices. -/
local instance instSecondCountableGLReal (n : ℕ) : SecondCountableTopology (GL (Fin n) ℝ) := by
  let e : (Fin n → Fin n → ℝ) ≃ₜ Matrix (Fin n) (Fin n) ℝ := ⟨Matrix.of,
    continuous_matrix fun _ _ ↦ continuous_apply_apply _ _,
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j⟩
  let _ : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    e.symm.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- Second-countable topology on `SL (n, ℝ)` as a subgroup of `GL (Fin n) ℝ`. -/
local instance instSecondCountableSLReal (n : ℕ) :
    SecondCountableTopology (specialLinearMatrixSubgroup (Fin n) ℝ) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- Compactness of `O(n) = unitarySubgroup (GL (Fin n) ℝ)`. -/
local instance instCompactSpaceUnitarySubgroupGLReal (n : ℕ) :
    CompactSpace (unitarySubgroup (GL (Fin n) ℝ)) :=
  isCompact_iff_compactSpace.mp isCompact_unitarySubgroup

/-- Borel measurable space on `O(n) = unitarySubgroup (GL (Fin n) ℝ)`. -/
local instance instMeasurableSpaceUnitarySubgroupGLReal (n : ℕ) :
    MeasurableSpace (unitarySubgroup (GL (Fin n) ℝ)) := borel _

/-- Borel space witness for `O(n) = unitarySubgroup (GL (Fin n) ℝ)`. -/
local instance instBorelSpaceUnitarySubgroupGLReal (n : ℕ) :
    BorelSpace (unitarySubgroup (GL (Fin n) ℝ)) := ⟨rfl⟩

/-- Compactness of `SO(n) = slSOSubgroup n`. -/
local instance instCompactSpaceSLSOSubgroup (n : ℕ) : CompactSpace (slSOSubgroup n) :=
  let _ : CompactSpace (TauCeti.GLSpecialUnitary (Fin n) ℝ) := isCompact_iff_compactSpace.mp
    (isCompact_unitarySubgroup.of_isClosed_subset (TauCeti.isClosed_GLSpecialUnitary (Fin n) ℝ)
      fun _ hx ↦ TauCeti.GLSpecialUnitary.le_unitarySubgroup hx)
  (Homeomorph.mk ⟨fun k ↦ ⟨⟨k.1, mem_specialLinear_of_glSpecialUnitary k.2⟩,
      mem_slSOSubgroup_iff.mpr k.2⟩, fun k ↦ ⟨k.1.1, mem_slSOSubgroup_iff.mp k.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ ((continuous_subtype_val.subtype_mk _).subtype_mk _)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) :
    TauCeti.GLSpecialUnitary (Fin n) ℝ ≃ₜ slSOSubgroup n).compactSpace

/-- Borel measurable space on `SO(n) = slSOSubgroup n`. -/
local instance instMeasurableSpaceSLSOSubgroup (n : ℕ) :
    MeasurableSpace (slSOSubgroup n) := borel _

/-- Borel space witness for `SO(n) = slSOSubgroup n`. -/
local instance instBorelSpaceSLSOSubgroup (n : ℕ) : BorelSpace (slSOSubgroup n) := ⟨rfl⟩

private lemma continuous_compact_haar_integral {K G : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [TopologicalSpace G] [FirstCountableTopology G]
    (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    {F : K → G → ℂ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun g ↦ ∫ k : K, F k g ∂μ) := by
  refine continuous_iff_seqContinuous.mpr fun {u g} hu ↦ ?_
  obtain ⟨C, hC⟩ :=
    (isCompact_univ.prod hu.isCompact_insert_range).exists_bound_of_continuousOn hF.continuousOn
  exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun _ ↦ (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (MeasureTheory.integrable_const C) (fun m ↦ Filter.Eventually.of_forall fun k ↦
      hC (k, u m) ⟨Set.mem_univ k, Set.mem_insert_of_mem g (Set.mem_range_self m)⟩)
    (Filter.Eventually.of_forall fun k ↦
      ((hF.comp (continuous_const.prodMk continuous_id)).continuousAt).tendsto.comp hu)

private lemma spherical_functionalEq_of {G K : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (toG : K →* G) (hcont : Continuous toG)
    {φ : G → ℂ} (hφ : Continuous φ)
    (hsplit : ∀ x : G, ∃ k₀ : K, ∀ y : G, φ (x * y) = φ x * φ (toG k₀ * y)) (g₁ g₂ : G) :
    ∫ k : K, (∫ k' : K, φ (toG k' * (g₁ * toG k * g₂)) ∂TauCeti.haarProb K)
        ∂TauCeti.haarProb K = (∫ k' : K, φ (toG k' * g₁) ∂TauCeti.haarProb K) *
      (∫ k : K, φ (toG k * g₂) ∂TauCeti.haarProb K) := by
  let μ := TauCeti.haarProb K; let F : K → K → ℂ := fun k k' ↦ φ (toG k' * (g₁ * toG k * g₂))
  have hF : Continuous F.uncurry := hφ.comp ((hcont.comp continuous_snd).mul
    ((continuous_const.mul (hcont.comp continuous_fst)).mul continuous_const))
  rw [MeasureTheory.integral_integral_swap_of_hasCompactSupport hF
    (HasCompactSupport.of_compactSpace F.uncurry), show (fun k' : K ↦ ∫ k : K, F k k' ∂μ) =
      fun k' ↦ φ (toG k' * g₁) * (∫ k : K, φ (toG k * g₂) ∂μ) from funext fun k' ↦ by
    obtain ⟨k₀, hk₀⟩ := hsplit (toG k' * g₁)
    rw [show (fun k : K ↦ F k k') = fun k ↦ φ (toG k' * g₁) * φ (toG (k₀ * k) * g₂) from
      funext fun k ↦ by
        dsimp only [F]
        rw [show toG k' * (g₁ * toG k * g₂) = (toG k' * g₁) * (toG k * g₂) by group,
          hk₀ (toG k * g₂), map_mul, mul_assoc],
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_mul_left_eq_self (fun x : K ↦ φ (toG x * g₂)) k₀],
    MeasureTheory.integral_mul_const]

/-- The **Harish-Chandra elementary spherical function** on `GL(n, ℝ)` associated to
`ν : Fin n → ℂ`, defined by averaging `principalCharSection n ν (k * g)` over `O(n)`. -/
noncomputable def glSphericalFunction (n : ℕ) (ν : Fin n → ℂ) (g : GL (Fin n) ℝ) : ℂ :=
  ∫ k : unitarySubgroup (GL (Fin n) ℝ), principalCharSection n ν (k.1 * g)
    ∂TauCeti.haarProb (unitarySubgroup (GL (Fin n) ℝ))

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.glSphericalFunction`. -/
theorem glSphericalFunction_def (n : ℕ) (ν : Fin n → ℂ) (g : GL (Fin n) ℝ) :
    glSphericalFunction n ν g = ∫ k : unitarySubgroup (GL (Fin n) ℝ), principalCharSection n ν
      (k.1 * g) ∂TauCeti.haarProb (unitarySubgroup (GL (Fin n) ℝ)) := by rfl

/-- Continuity of `glSphericalFunction n ν` on `GL (Fin n) ℝ`. -/
theorem continuous_glSphericalFunction (n : ℕ) (ν : Fin n → ℂ) :
    Continuous (glSphericalFunction n ν) := continuous_compact_haar_integral _
  ((continuous_principalCharSection n ν).comp
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))

/-- Normalization at the identity: `glSphericalFunction n ν 1 = 1`. -/
@[simp, grind =]
theorem glSphericalFunction_one (n : ℕ) (ν : Fin n → ℂ) : glSphericalFunction n ν 1 = 1 := by
  simp only [glSphericalFunction, mul_one, show (fun k : unitarySubgroup (GL (Fin n) ℝ) ↦
    principalCharSection n ν k.1) = fun _ ↦ (1 : ℂ) from funext fun k ↦ by
      simpa [one_mul] using principalCharSection_mul_right_orth ν (1 : GL (Fin n) ℝ) k.2,
    MeasureTheory.integral_const]; simp [MeasureTheory.measureReal_def]

/-- Right `O(n)`-invariance of `glSphericalFunction`. -/
theorem glSphericalFunction_mul_right_orth {n : ℕ} (ν : Fin n → ℂ) (g : GL (Fin n) ℝ)
    {k : GL (Fin n) ℝ} (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ)) :
    glSphericalFunction n ν (g * k) = glSphericalFunction n ν g :=
  MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k' ↦ by
    dsimp only; rw [← mul_assoc, principalCharSection_mul_right_orth ν (k'.1 * g) hk])

/-- Left `O(n)`-invariance of `glSphericalFunction`. -/
theorem glSphericalFunction_mul_left_orth {n : ℕ} (ν : Fin n → ℂ) {k : GL (Fin n) ℝ}
    (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ)) (g : GL (Fin n) ℝ) :
    glSphericalFunction n ν (k * g) = glSphericalFunction n ν g := by
  simpa only [glSphericalFunction, Subgroup.coe_mul, mul_assoc] using
    MeasureTheory.integral_mul_right_eq_self
      (μ := TauCeti.haarProb (unitarySubgroup (GL (Fin n) ℝ)))
      (fun x : unitarySubgroup (GL (Fin n) ℝ) ↦ principalCharSection n ν (x.1 * g)) ⟨k, hk⟩

/-- `O(n)`-bi-invariance of `glSphericalFunction`. -/
theorem glSphericalFunction_mul_orth {n : ℕ} (ν : Fin n → ℂ) {k₁ k₂ : GL (Fin n) ℝ}
    (hk₁ : k₁ ∈ unitarySubgroup (GL (Fin n) ℝ)) (hk₂ : k₂ ∈ unitarySubgroup (GL (Fin n) ℝ))
    (g : GL (Fin n) ℝ) :
    glSphericalFunction n ν (k₁ * g * k₂) = glSphericalFunction n ν g := by
  rw [glSphericalFunction_mul_right_orth ν (k₁ * g) hk₂,
    glSphericalFunction_mul_left_orth ν hk₁ g]

/-- Scalar scaling law for `glSphericalFunction` under `scalarGL n c`. -/
theorem glSphericalFunction_mul_scalar {n : ℕ} (ν : Fin n → ℂ) (g : GL (Fin n) ℝ) (c : ℝˣ) :
    glSphericalFunction n ν (g * scalarGL n c) =
      Complex.exp ((∑ i : Fin n, ν i) * (Real.log |(c : ℝ)| : ℂ)) *
        glSphericalFunction n ν g := by
  simp only [glSphericalFunction, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by
    dsimp only; rw [← mul_assoc, principalCharSection_mul_scalar])

/-- **Harish-Chandra spherical functional equation on `GL(n, ℝ)`**:
`∫ k ∈ O(n), φ_ν(g₁ * k * g₂) dk = φ_ν(g₁) * φ_ν(g₂)`. -/
theorem glSphericalFunction_functionalEq {n : ℕ} (ν : Fin n → ℂ) (g₁ g₂ : GL (Fin n) ℝ) :
    ∫ k : unitarySubgroup (GL (Fin n) ℝ), glSphericalFunction n ν (g₁ * k.1 * g₂)
        ∂TauCeti.haarProb (unitarySubgroup (GL (Fin n) ℝ)) =
      glSphericalFunction n ν g₁ * glSphericalFunction n ν g₂ := by
  refine spherical_functionalEq_of (unitarySubgroup (GL (Fin n) ℝ)).subtype
    continuous_subtype_val (continuous_principalCharSection n ν) (fun x ↦ ?_) g₁ g₂
  obtain ⟨⟨u, a, k₀⟩, hmul⟩ := (existsUnique_rightIwasawa x).exists; refine ⟨k₀, fun y ↦ ?_⟩
  rw [show x * y = u.1 * a.1 * (k₀.1 * y) by rw [← hmul]; group,
    principalCharSection_mul_left_unip_diag_eq ν u.2 a.2, ← hmul,
    principalCharSection_mul_right_orth ν (u.1 * a.1) k₀.2]; rfl

/-- The **Harish-Chandra elementary spherical function** on `SL(n, ℝ)` associated to
`ν : Fin n → ℂ`, defined by averaging `slPrincipalCharSection n ν (k * g)` over `SO(n)`. -/
noncomputable def slSphericalFunction (n : ℕ) (ν : Fin n → ℂ)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) : ℂ :=
  ∫ k : slSOSubgroup n, slPrincipalCharSection n ν (k.1 * g) ∂TauCeti.haarProb (slSOSubgroup n)

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.slSphericalFunction`. -/
theorem slSphericalFunction_def (n : ℕ) (ν : Fin n → ℂ)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) :
    slSphericalFunction n ν g = ∫ k : slSOSubgroup n, slPrincipalCharSection n ν (k.1 * g)
      ∂TauCeti.haarProb (slSOSubgroup n) := by rfl

/-- Continuity of `slSphericalFunction n ν` on `SL(n, ℝ)`. -/
theorem continuous_slSphericalFunction (n : ℕ) (ν : Fin n → ℂ) :
    Continuous (slSphericalFunction n ν) := continuous_compact_haar_integral _
  ((continuous_slPrincipalCharSection n ν).comp
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))

/-- Normalization at the identity in `SL(n, ℝ)`: `slSphericalFunction n ν 1 = 1`. -/
@[simp, grind =]
theorem slSphericalFunction_one (n : ℕ) (ν : Fin n → ℂ) : slSphericalFunction n ν 1 = 1 := by
  simp only [slSphericalFunction, mul_one, show (fun k : slSOSubgroup n ↦
    slPrincipalCharSection n ν k.1) = fun _ ↦ (1 : ℂ) from funext fun k ↦ by
      simpa [one_mul] using slPrincipalCharSection_mul_right_so ν (1 : _) k.2,
    MeasureTheory.integral_const]; simp [MeasureTheory.measureReal_def]

/-- Right `SO(n)`-invariance of `slSphericalFunction`. -/
theorem slSphericalFunction_mul_right_so {n : ℕ} (ν : Fin n → ℂ)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) {k : specialLinearMatrixSubgroup (Fin n) ℝ}
    (hk : k ∈ slSOSubgroup n) : slSphericalFunction n ν (g * k) = slSphericalFunction n ν g :=
  MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k' ↦ by
    dsimp only; rw [← mul_assoc, slPrincipalCharSection_mul_right_so ν (k'.1 * g) hk])

/-- Left `SO(n)`-invariance of `slSphericalFunction`. -/
theorem slSphericalFunction_mul_left_so {n : ℕ} (ν : Fin n → ℂ)
    {k : specialLinearMatrixSubgroup (Fin n) ℝ} (hk : k ∈ slSOSubgroup n)
    (g : specialLinearMatrixSubgroup (Fin n) ℝ) :
    slSphericalFunction n ν (k * g) = slSphericalFunction n ν g := by
  simpa only [slSphericalFunction, Subgroup.coe_mul, mul_assoc] using
    MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb (slSOSubgroup n))
      (fun x : slSOSubgroup n ↦ slPrincipalCharSection n ν (x.1 * g)) ⟨k, hk⟩

/-- `SO(n)`-bi-invariance of `slSphericalFunction`. -/
theorem slSphericalFunction_mul_so {n : ℕ} (ν : Fin n → ℂ)
    {k₁ k₂ : specialLinearMatrixSubgroup (Fin n) ℝ} (hk₁ : k₁ ∈ slSOSubgroup n)
    (hk₂ : k₂ ∈ slSOSubgroup n) (g : specialLinearMatrixSubgroup (Fin n) ℝ) :
    slSphericalFunction n ν (k₁ * g * k₂) = slSphericalFunction n ν g := by
  rw [slSphericalFunction_mul_right_so ν (k₁ * g) hk₂, slSphericalFunction_mul_left_so ν hk₁ g]

/-- Shift-invariance of `slSphericalFunction` under `ν ↦ fun i ↦ ν i + c`. -/
theorem slSphericalFunction_add_const {n : ℕ} (ν : Fin n → ℂ) (c : ℂ) :
    slSphericalFunction n (fun i ↦ ν i + c) = slSphericalFunction n ν := by
  funext g; simp [slSphericalFunction, slPrincipalCharSection_add_const]

/-- **Harish-Chandra spherical functional equation on `SL(n, ℝ)`**:
`∫ k ∈ SO(n), φ_ν(g₁ * k * g₂) dk = φ_ν(g₁) * φ_ν(g₂)`. -/
theorem slSphericalFunction_functionalEq {n : ℕ} (ν : Fin n → ℂ)
    (g₁ g₂ : specialLinearMatrixSubgroup (Fin n) ℝ) :
    ∫ k : slSOSubgroup n, slSphericalFunction n ν (g₁ * k.1 * g₂)
        ∂TauCeti.haarProb (slSOSubgroup n) =
      slSphericalFunction n ν g₁ * slSphericalFunction n ν g₂ := by
  refine spherical_functionalEq_of (slSOSubgroup n).subtype continuous_subtype_val
    (continuous_slPrincipalCharSection n ν) (fun x ↦ ?_) g₁ g₂
  obtain ⟨u, hu, a, ha, k'', hk'', hmul⟩ := sl_rightIwasawa_factors x
  refine ⟨⟨⟨k'', mem_specialLinear_of_glSpecialUnitary hk''⟩, mem_slSOSubgroup_iff.mpr hk''⟩,
    fun y ↦ ?_⟩
  rw [slPrincipalCharSection_def, Subgroup.coe_mul,
    show x.1 * y.1 = u * a * (k'' * y.1) by rw [← hmul]; group,
    principalCharSection_mul_left_unip_diag_eq ν hu (mem_slPosDiagonalSubgroup_iff.mp ha).1,
    slPrincipalCharSection_def, ← hmul, principalCharSection_mul_right_orth ν (u * a)
      (TauCeti.GLSpecialUnitary.le_unitarySubgroup hk'')]; rfl

section FinTwoWitnesses

/-- Multiplicity-one for the unramified `GL_2(ℝ)` principal series. -/
theorem finrank_gl2PrincipalSeriesInvariantsK_eq_one (ρ ν : Fin 2 → ℂ) :
    Module.finrank ℂ (Representation.parabolicIndInvariantsK
      (TauCeti.upperTriangularGroup (Fin 2) ℝ) TauCeti.UpperTriangularGroup.diag
      (diagUnramifiedChar 2 ρ) (Representation.charRep (diagUnramifiedChar 2 ν))
      (unitarySubgroup (GL (Fin 2) ℝ))) = 1 := finrank_glPrincipalSeriesInvariantsK_eq_one 2 ρ ν

/-- Multiplicity-one for the unramified `SL_2(ℝ)` principal series. -/
theorem finrank_sl2PrincipalSeriesInvariantsK_eq_one (ρ ν : Fin 2 → ℂ) :
    Module.finrank ℂ (Representation.parabolicIndInvariantsK (slBorelSubgroup 2) (slBorelDiag 2)
      (diagUnramifiedChar 2 ρ) (Representation.charRep (diagUnramifiedChar 2 ν))
      (slSOSubgroup 2)) = 1 := finrank_slPrincipalSeriesInvariantsK_eq_one 2 ρ ν

/-- Explicit non-diagonal evaluation of `principalCharSection 2 ν` on `GL_2(ℝ)`. -/
theorem principalCharSection_nonDiag_finTwo (ν : Fin 2 → ℂ) :
    ∃ g : GL (Fin 2) ℝ, ¬ (g : Matrix (Fin 2) (Fin 2) ℝ).IsDiag ∧ principalCharSection 2 ν g =
      Complex.exp (ν 0 * (Real.log 2 : ℂ) + ν 1 * (Real.log 3 : ℂ)) := by
  obtain ⟨g, hgM, hnotDiag, h0, h1⟩ := rightIwasawaDiag_nonDiag_finTwo
  exact ⟨g, fun hd ↦ hnotDiag (hgM ▸ hd),
    by simp only [principalCharSection_def, Fin.sum_univ_two, h0, h1]⟩

/-- Explicit non-diagonal evaluation of `slPrincipalCharSection 2 ν` on `SL_2(ℝ)`. -/
theorem slPrincipalCharSection_nonDiag_finTwo (ν : Fin 2 → ℂ) :
    ∃ g : specialLinearMatrixSubgroup (Fin 2) ℝ, ¬ (g.1 : Matrix (Fin 2) (Fin 2) ℝ).IsDiag ∧
      slPrincipalCharSection 2 ν g = Complex.exp ((ν 0 - ν 1) * (Real.log 2 : ℂ)) := by
  obtain ⟨g, hgM, hnotDiag, h0, h1, -⟩ := slRightIwasawa_finTwo_witness
  refine ⟨g, fun hd ↦ hnotDiag (hgM ▸ hd), ?_⟩
  rw [slPrincipalCharSection_def, principalCharSection_def, Fin.sum_univ_two, h0, h1, one_div,
    Real.log_inv, Complex.ofReal_neg]; ring_nf

private lemma complex_exp_mul_inv_norm_ne_one {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (z * ((‖z‖⁻¹ : ℝ) : ℂ)) ≠ 1 := by
  intro hexp; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have hnorm := congrArg norm hm; have hz_pos := norm_pos_iff.mpr hz
  simp only [norm_mul, Complex.norm_real, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
    Real.norm_of_nonneg Real.pi_pos.le, mul_inv_cancel₀ hz_pos.ne'] at hnorm
  rcases eq_or_ne m 0 with rfl | hm0
  · norm_num at hnorm
  · have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    nlinarith [Real.pi_gt_three]

/-- Whenever `∑ i, ν i ≠ 0`, `glSphericalFunction n ν` is non-constant on `GL_n(ℝ)`. -/
theorem glSphericalFunction_nonConst_of_sum_ne_zero {n : ℕ} {ν : Fin n → ℂ}
    (hsum : ∑ i : Fin n, ν i ≠ 0) :
    ∃ g : GL (Fin n) ℝ, glSphericalFunction n ν g ≠ glSphericalFunction n ν 1 := by
  let r := ‖∑ i : Fin n, ν i‖⁻¹; let c : ℝˣ := Units.mk0 (Real.exp r) (Real.exp_pos r).ne'
  have hs := glSphericalFunction_mul_scalar ν 1 c
  rw [one_mul, glSphericalFunction_one, mul_one] at hs
  exact ⟨scalarGL n c, by simpa [c, r, abs_of_pos (Real.exp_pos r), Real.log_exp, hs] using
    complex_exp_mul_inv_norm_ne_one hsum⟩

/-- Any two spectral parameters `ν₁, ν₂ : Fin n → ℂ` with `∑ ν₁ ≠ ∑ ν₂` induce distinct
spherical functions on `GL_n(ℝ)`. -/
theorem glSphericalFunction_ne_of_sum_ne {n : ℕ} {ν₁ ν₂ : Fin n → ℂ}
    (hsum : ∑ i : Fin n, ν₁ i ≠ ∑ i : Fin n, ν₂ i) :
    glSphericalFunction n ν₁ ≠ glSphericalFunction n ν₂ := by
  let z := ∑ i : Fin n, ν₁ i - ∑ i : Fin n, ν₂ i; have hz : z ≠ 0 := sub_ne_zero.mpr hsum
  let c : ℝˣ := Units.mk0 (Real.exp ‖z‖⁻¹) (Real.exp_pos ‖z‖⁻¹).ne'
  intro heq; have hs1 := glSphericalFunction_mul_scalar ν₁ 1 c
  have hs2 := glSphericalFunction_mul_scalar ν₂ 1 c
  rw [one_mul, glSphericalFunction_one, mul_one] at hs1 hs2
  have hdiv := Complex.exp_sub ((∑ i, ν₁ i) * (Real.log |(c : ℝ)| : ℂ))
    ((∑ i, ν₂ i) * (Real.log |(c : ℝ)| : ℂ))
  rw [← hs1, ← hs2, congrFun heq (scalarGL n c),
    div_self (hs2.symm ▸ Complex.exp_ne_zero _)] at hdiv
  have hdiv' : Complex.exp (z * ↑‖z‖⁻¹) = 1 := by
    simpa [z, c, abs_of_pos (Real.exp_pos _), Real.log_exp, sub_mul] using hdiv
  exact complex_exp_mul_inv_norm_ne_one hz hdiv'

private noncomputable def finTwoDiagWitness : GL (Fin 2) ℝ := TauCeti.diagGL fun i : Fin 2 ↦
  Units.mk0 (if i = 0 then (2 : ℝ) else 1 / 2) (by split_ifs <;> norm_num)

private lemma finTwoDiagWitness_coe :
    (finTwoDiagWitness : Matrix (Fin 2) (Fin 2) ℝ) = !![(2 : ℝ), 0; 0, (1 / 2 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoDiagWitness]

private lemma finTwoDiagWitness_mem_sl :
    finTwoDiagWitness ∈ specialLinearMatrixSubgroup (Fin 2) ℝ := by
  rw [mem_specialLinearMatrixSubgroup_iff, finTwoDiagWitness_coe, Matrix.det_fin_two]; norm_num

private noncomputable def finTwoJ : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(0 : ℝ), -1; 1, 0] (by rw [Matrix.det_fin_two]; norm_num)

private lemma finTwoJ_sl : finTwoJ ∈ specialLinearMatrixSubgroup (Fin 2) ℝ := by
  rw [mem_specialLinearMatrixSubgroup_iff]; simp [finTwoJ, Matrix.det_fin_two]

private lemma finTwoJ_so : ⟨finTwoJ, finTwoJ_sl⟩ ∈ slSOSubgroup 2 := by
  rw [mem_slSOSubgroup_iff, TauCeti.GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det,
    Subgroup.mem_inf, MonoidHom.mem_ker, Units.ext_iff, GeneralLinearGroup.val_det_apply,
    Units.val_one, TauCeti.mem_unitarySubgroup_GL_iff]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoJ, Matrix.mul_apply,
    Fin.sum_univ_two], mem_specialLinearMatrixSubgroup_iff.mp finTwoJ_sl⟩

private lemma rightIwasawaDiag_sq_one_of_finTwo (h : GL (Fin 2) ℝ) :
    (rightIwasawaDiag h 1) ^ 2 =
      ((h : Matrix (Fin 2) (Fin 2) ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) 1 1 := by
  obtain ⟨⟨u, a, k⟩, hmul⟩ := (existsUnique_rightIwasawa h).exists
  obtain ⟨d, -, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp a.2
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
  have hkT := TauCeti.mem_unitarySubgroup_GL_iff.mp k.2
  have hkk : (k.1 : Matrix (Fin 2) (Fin 2) ℝ) * ((k.1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      ((a.1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (u.1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) =
      (a.1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (u.1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [← Matrix.mul_assoc, hkT, Matrix.one_mul]
  rw [rightIwasawaDiag_eq_of_mul_mul u.2 a.2 k.2 hmul 1, ← hmul]
  simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc, hkk]
  rw [had, Matrix.diagonal_apply_eq, Matrix.diagonal_transpose]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    hu'.apply_diag, hu'.isUpperTriangular (show (0 : Fin 2) < 1 by decide), ite_true,
    Fin.reduceEq, ite_false, mul_zero, zero_add, pow_two]; ring

private lemma principalCharSection_finTwo_negOne_one_of_abs_det_eq_one {h : GL (Fin 2) ℝ}
    (hdet : |(h : Matrix (Fin 2) (Fin 2) ℝ).det| = 1) :
    principalCharSection 2 ![-1, 1] h =
      (((h : Matrix (Fin 2) (Fin 2) ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) 1 1 : ℂ) := by
  obtain ⟨⟨u, a, k⟩, hmul⟩ := (existsUnique_rightIwasawa h).exists
  obtain ⟨d, hd, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp a.2
  have hdet_u :=
    mem_specialLinearMatrixSubgroup_iff.mp (upperUnitriangularGroup_le_specialLinear 2 ℝ u.2)
  have hprod : rightIwasawaDiag h 0 * rightIwasawaDiag h 1 = 1 := by
    rw [rightIwasawaDiag_eq_of_mul_mul u.2 a.2 k.2 hmul 0,
      rightIwasawaDiag_eq_of_mul_mul u.2 a.2 k.2 hmul 1, had, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq]
    simpa [← hmul, hdet_u, had, Matrix.det_diagonal, Fin.prod_univ_two, abs_mul,
      gl_det_unitary_abs_eq_one k.2, abs_of_pos (mul_pos (hd 0) (hd 1))] using hdet
  rw [principalCharSection_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_one_mul,
    one_mul, eq_inv_of_mul_eq_one_left hprod, Real.log_inv, Complex.ofReal_neg, neg_neg,
    ← two_mul, show (2 : ℂ) * (Real.log (rightIwasawaDiag h 1) : ℂ) =
      ((Real.log ((rightIwasawaDiag h 1) ^ 2) : ℝ) : ℂ) by rw [Real.log_pow]; push_cast; ring,
    ← Complex.ofReal_exp, rightIwasawaDiag_sq_one_of_finTwo h]
  rw [Real.exp_log (rightIwasawaDiag_sq_one_of_finTwo h ▸ pow_pos (rightIwasawaDiag_pos h 1) 2)]

private lemma finTwo_haarProb_diagWitness_integral {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (toGL : K →* GL (Fin 2) ℝ) (hcont : Continuous toGL)
    (horth : ∀ k : K, toGL k ∈ unitarySubgroup (GL (Fin 2) ℝ))
    (J : K) (hJ : (toGL J : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; 1, 0]) :
    ∫ k : K, principalCharSection 2 ![-1, 1] (toGL k * finTwoDiagWitness) ∂TauCeti.haarProb K =
      17 / 8 := by
  let f₀ : K → ℝ := fun k ↦ ((toGL k : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2
  let f₁ : K → ℝ := fun k ↦ ((toGL k : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2
  have hc₀ : Continuous f₀ := ((Units.continuous_val.comp hcont).matrix_elem 1 0).pow 2
  have hc₁ : Continuous f₁ := ((Units.continuous_val.comp hcont).matrix_elem 1 1).pow 2
  have hci : ∀ {f : K → ℝ}, Continuous f → MeasureTheory.Integrable f (TauCeti.haarProb K) :=
    fun hf ↦ hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : ∫ k : K, f₀ k ∂TauCeti.haarProb K = ∫ k : K, f₁ k ∂TauCeti.haarProb K := by
    rw [← MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb K) f₀ J]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [f₀, f₁, map_mul, Units.val_mul, hJ, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hadd : ∫ k : K, f₀ k ∂TauCeti.haarProb K + ∫ k : K, f₁ k ∂TauCeti.haarProb K = 1 := by
    rw [← MeasureTheory.integral_add (hci hc₀) (hci hc₁),
      show (fun k : K ↦ f₀ k + f₁ k) = fun _ ↦ (1 : ℝ) from funext fun k ↦ by
        simpa [f₀, f₁, Matrix.mul_apply, Fin.sum_univ_two, pow_two] using congrArg
          (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1)
          (TauCeti.mem_unitarySubgroup_GL_iff.mp (horth k)),
      MeasureTheory.integral_const]; simp [MeasureTheory.measureReal_def]
  have hf0 : ∫ k : K, f₀ k ∂TauCeti.haarProb K = 1 / 2 := by linarith
  have hpt : (fun k : K ↦ principalCharSection 2 ![-1, 1] (toGL k * finTwoDiagWitness)) =
      fun k ↦ ((4 * f₀ k + (1 / 4 : ℝ) * f₁ k : ℝ) : ℂ) := funext fun k ↦ by
    have hdet : |((toGL k * finTwoDiagWitness : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| =
        1 := by
      rw [Units.val_mul, Matrix.det_mul, abs_mul, gl_det_unitary_abs_eq_one (horth k),
        mem_specialLinearMatrixSubgroup_iff.mp finTwoDiagWitness_mem_sl, abs_one, mul_one]
    rw [principalCharSection_finTwo_negOne_one_of_abs_det_eq_one hdet]; congr 1
    simp only [f₀, f₁, Units.val_mul, finTwoDiagWitness_coe, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]; norm_num; ring
  have hint0 : MeasureTheory.Integrable (fun k : K ↦ 4 * f₀ k) (TauCeti.haarProb K) :=
    hci (continuous_const.mul hc₀)
  have hint1 : MeasureTheory.Integrable (fun k : K ↦ (1 / 4 : ℝ) * f₁ k) (TauCeti.haarProb K) :=
    hci (continuous_const.mul hc₁)
  rw [hpt, integral_complex_ofReal (f := fun k ↦ 4 * f₀ k + (1 / 4 : ℝ) * f₁ k),
    MeasureTheory.integral_add hint0 hint1,
    MeasureTheory.integral_const_mul (μ := TauCeti.haarProb K) (4 : ℝ) f₀,
    MeasureTheory.integral_const_mul (μ := TauCeti.haarProb K) (1 / 4 : ℝ) f₁,
    hf0, ← heq, hf0]; norm_num

/-- Explicit evaluation of `glSphericalFunction 2 ![-1, 1]` at `diag(2, 1/2)`: `17 / 8`. -/
theorem glSphericalFunction_finTwo_negOne_one_diag :
    ∃ g : GL (Fin 2) ℝ, (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(2 : ℝ), 0; 0, (1 / 2 : ℝ)] ∧
      glSphericalFunction 2 ![-1, 1] g = 17 / 8 :=
  ⟨finTwoDiagWitness, finTwoDiagWitness_coe, finTwo_haarProb_diagWitness_integral
    (unitarySubgroup (GL (Fin 2) ℝ)).subtype continuous_subtype_val (fun k ↦ k.2)
    ⟨finTwoJ, TauCeti.GLSpecialUnitary.le_unitarySubgroup (mem_slSOSubgroup_iff.mp finTwoJ_so)⟩
    (by simp [finTwoJ])⟩

/-- Explicit evaluation of `slSphericalFunction 2 ![-1, 1]` at `diag(2, 1/2) ∈ SL_2(ℝ)`:
`17 / 8`. -/
theorem slSphericalFunction_finTwo_negOne_one_diag :
    ∃ g : specialLinearMatrixSubgroup (Fin 2) ℝ,
      (g.1 : Matrix (Fin 2) (Fin 2) ℝ) = !![(2 : ℝ), 0; 0, (1 / 2 : ℝ)] ∧
      slSphericalFunction 2 ![-1, 1] g = 17 / 8 :=
  ⟨⟨finTwoDiagWitness, finTwoDiagWitness_mem_sl⟩, finTwoDiagWitness_coe,
    finTwo_haarProb_diagWitness_integral
      ((specialLinearMatrixSubgroup (Fin 2) ℝ).subtype.comp (slSOSubgroup 2).subtype)
      (continuous_subtype_val.comp continuous_subtype_val)
      (fun k ↦ TauCeti.GLSpecialUnitary.le_unitarySubgroup (mem_slSOSubgroup_iff.mp k.2))
      ⟨⟨finTwoJ, finTwoJ_sl⟩, finTwoJ_so⟩ (by simp [finTwoJ])⟩

/-- Non-constancy and parameter separation on `GL_2(ℝ)`. -/
theorem glSphericalFunction_finTwo_nonConst_and_separating :
    (∃ g : GL (Fin 2) ℝ,
      glSphericalFunction 2 ![-1, 1] g ≠ glSphericalFunction 2 ![-1, 1] 1) ∧
    glSphericalFunction 2 ![-1, 1] ≠ glSphericalFunction 2 0 := by
  obtain ⟨g, -, hg⟩ := glSphericalFunction_finTwo_negOne_one_diag
  refine ⟨⟨g, by rw [hg, glSphericalFunction_one]; norm_num⟩, fun heq ↦ ?_⟩
  have h0 : glSphericalFunction 2 0 g = 1 :=
    by simp [glSphericalFunction, principalCharSection, MeasureTheory.measureReal_def]
  have hval := congrFun heq g; rw [hg, h0] at hval; norm_num at hval

/-- Non-constancy and parameter separation on `SL_2(ℝ)`. -/
theorem slSphericalFunction_finTwo_nonConst_and_separating :
    (∃ g : specialLinearMatrixSubgroup (Fin 2) ℝ,
      slSphericalFunction 2 ![-1, 1] g ≠ slSphericalFunction 2 ![-1, 1] 1) ∧
    slSphericalFunction 2 ![-1, 1] ≠ slSphericalFunction 2 0 := by
  obtain ⟨g, -, hg⟩ := slSphericalFunction_finTwo_negOne_one_diag
  refine ⟨⟨g, by rw [hg, slSphericalFunction_one]; norm_num⟩, fun heq ↦ ?_⟩
  have h0 : slSphericalFunction 2 0 g = 1 :=
    by simp [slSphericalFunction, slPrincipalCharSection, principalCharSection,
      MeasureTheory.measureReal_def]
  have hval := congrFun heq g; rw [hg, h0] at hval; norm_num at hval

end FinTwoWitnesses
end SphericalFunctions
end Matrix.GeneralLinearGroup
