/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.IwasawaFiberCounts
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.SphericalHeckeConvolution
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.Spherical
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.NumberTheory.HeckeRing.Multiplicity.Support
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Smooth Hecke Algebra, Spherical Idempotent Corner, and Representation Action for `GL_n(F)`

Extending `SphericalHeckeConvolution`, this module constructs the non-unital smooth compactly
supported Haar-convolution algebra `SmoothHeckeConv F n = 𝒞_c^∞(GL_n(F))`, connects its unitized
spherical corner `e_{K₀} (ℂ ⊕ 𝒞_c^∞(GL_n(F))) e_{K₀}` to `𝕋 ⊤ K₀ ℂ`, defines the smooth
representation action `smoothConvAction` / `unitizationConvAction` compatible with
`Representation.smoothAverage`, and verifies an explicit witness over `GL_2(ℚ_[2])`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* P. Cartier, *Representations of $\mathfrak{p}$-adic groups: a survey*, Automorphic Forms,
  Representations and $L$-Functions, Proc. Sympos. Pure Math. 33 (1979), part 1, 111–155.
* J. Bernstein and A. V. Zelevinsky, *Representations of the group $GL(n, F)$, where $F$ is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), 1–68.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField MeasureTheory Matrix.GeneralLinearGroup
open scoped Pointwise ENNReal Topology HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Smooth Compactly Supported Hecke Algebra `SmoothHeckeConv` and Spherical Corner -/

section SmoothHeckeConvSection

private lemma rinv {G : Type*} [Group G] [TopologicalSpace G] {K : OpenSubgroup G}
    {f : G → ℂ} (hf : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) :
    ∀ g : G, ∀ k ∈ K, f (g * k) = f g := fun g k hk ↦ by
  simpa using hf 1 K.one_mem k hk g

private lemma exists_compact_open_le_and_normal {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {U₀ : OpenSubgroup (GL (Fin n) F)} (hU₀ : IsCompact (U₀ : Set (GL (Fin n) F)))
    {s : Set (GL (Fin n) F)} (hs : s ∈ 𝓝 (1 : GL (Fin n) F)) :
    ∃ V : OpenSubgroup (GL (Fin n) F), IsCompact (V : Set (GL (Fin n) F)) ∧ V ≤ U₀ ∧
      (V.toSubgroup.subgroupOf U₀.toSubgroup).Normal ∧ (V : Set (GL (Fin n) F)) ⊆ s :=
  let _ : TotallyDisconnectedSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.2.1
  OpenSubgroup.exists_isCompact_le_normal_of_mem_nhds_one hU₀ hs

/-- The smooth compactly supported Haar-convolution algebra `𝒞_c^∞(GL_n(F))` of compactly
supported `ℂ`-valued functions on `GL_n(F)` that are biinvariant under some compact open
subgroup. -/
structure SmoothHeckeConv (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) where
  /-- Underlying `ℂ`-valued function on `GL_n(F)`. -/
  toFun : GL (Fin n) F → ℂ
  /-- Existence of a compact open subgroup under which `toFun` is biinvariant. -/
  exists_compact_open_biinvariant' : ∃ K : OpenSubgroup (GL (Fin n) F),
    IsCompact (K : Set (GL (Fin n) F)) ∧
      ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : GL (Fin n) F, toFun (k₁ * g * k₂) = toFun g
  /-- Compact support in `GL_n(F)`. -/
  hasCompactSupport' : HasCompactSupport toFun

namespace SmoothHeckeConv

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- `DFunLike` coercion from `SmoothHeckeConv F n` to functions `GL (Fin n) F → ℂ`. -/
instance instFunLike : DFunLike (SmoothHeckeConv F n) (GL (Fin n) F) (fun _ ↦ ℂ) where
  coe := SmoothHeckeConv.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SmoothHeckeConv`. -/
@[ext] theorem ext {f g : SmoothHeckeConv F n} (h : ∀ x : GL (Fin n) F, f x = g x) :
    f = g := DFunLike.ext f g h

/-- Evaluation of a `SmoothHeckeConv` constructed via `mk`. -/
@[simp] theorem coe_mk (f : GL (Fin n) F → ℂ)
    (hinv : ∃ K : OpenSubgroup (GL (Fin n) F), IsCompact (K : Set (GL (Fin n) F)) ∧
      ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : GL (Fin n) F, f (k₁ * g * k₂) = f g)
    (hsupp : HasCompactSupport f) :
    ((⟨f, hinv, hsupp⟩ : SmoothHeckeConv F n) : GL (Fin n) F → ℂ) = f := by rfl

/-- Witness of compact open biinvariance for `f : SmoothHeckeConv F n`. -/
theorem exists_compact_open_biinvariant (f : SmoothHeckeConv F n) :
    ∃ K : OpenSubgroup (GL (Fin n) F), IsCompact (K : Set (GL (Fin n) F)) ∧
      ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : GL (Fin n) F, f (k₁ * g * k₂) = f g :=
  f.exists_compact_open_biinvariant'

/-- Compact support of `f : SmoothHeckeConv F n`. -/
theorem hasCompactSupport (f : SmoothHeckeConv F n) :
    HasCompactSupport (f : GL (Fin n) F → ℂ) := f.hasCompactSupport'

/-- Continuity of `f : SmoothHeckeConv F n`. -/
theorem continuous (f : SmoothHeckeConv F n) : Continuous (f : GL (Fin n) F → ℂ) :=
  let ⟨_, _, hK⟩ := f.exists_compact_open_biinvariant
  continuous_of_right_openSubgroup_invariant (rinv hK)

private lemma comp_biinv {f : SmoothHeckeConv F n} (φ : ℂ → ℂ) :
    ∃ K : OpenSubgroup (GL (Fin n) F), IsCompact (K : Set (GL (Fin n) F)) ∧
      ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : GL (Fin n) F, φ (f (k₁ * g * k₂)) = φ (f g) :=
  let ⟨K, hK, h⟩ := f.exists_compact_open_biinvariant
  ⟨K, hK, fun k₁ hk₁ k₂ hk₂ g ↦ congrArg φ (h k₁ hk₁ k₂ hk₂ g)⟩

private lemma add_biinv {f₁ f₂ : SmoothHeckeConv F n} (op : ℂ → ℂ → ℂ) :
    ∃ K : OpenSubgroup (GL (Fin n) F), IsCompact (K : Set (GL (Fin n) F)) ∧
      ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : GL (Fin n) F,
        op (f₁ (k₁ * g * k₂)) (f₂ (k₁ * g * k₂)) = op (f₁ g) (f₂ g) := by
  obtain ⟨K₁, hK₁, h₁⟩ := f₁.exists_compact_open_biinvariant
  obtain ⟨K₂, _, h₂⟩ := f₂.exists_compact_open_biinvariant
  obtain ⟨K, hK, hle₁, _, hsub₂⟩ :=
    exists_compact_open_le_and_normal hK₁ (K₂.isOpen.mem_nhds K₂.one_mem)
  exact ⟨K, hK, fun k₁ hk₁ k₂ hk₂ g ↦ by
    rw [h₁ k₁ (hle₁ hk₁) k₂ (hle₁ hk₂) g, h₂ k₁ (hsub₂ hk₁) k₂ (hsub₂ hk₂) g]⟩

/-- Non-unital associative ring structure on `SmoothHeckeConv F n` under Haar convolution. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (SmoothHeckeConv F n) :=
  let _ : Zero (SmoothHeckeConv F n) := ⟨⟨0, by exact ⟨integralOpenSubgroup F n,
    isCompact_integralOpenSubgroup F n, fun _ _ _ _ _ ↦ rfl⟩, HasCompactSupport.zero⟩⟩
  let _ : Add (SmoothHeckeConv F n) := ⟨fun f₁ f₂ ↦
    ⟨f₁ + f₂, by exact add_biinv (· + ·), f₁.hasCompactSupport'.add f₂.hasCompactSupport'⟩⟩
  let _ : Neg (SmoothHeckeConv F n) :=
    ⟨fun f ↦ ⟨-f, by exact comp_biinv (- ·), f.hasCompactSupport'.neg⟩⟩
  let _ : Sub (SmoothHeckeConv F n) := ⟨fun f₁ f₂ ↦
    ⟨f₁ - f₂, by exact add_biinv (· - ·), f₁.hasCompactSupport'.sub f₂.hasCompactSupport'⟩⟩
  let _ : SMul ℕ (SmoothHeckeConv F n) := ⟨fun m f ↦
    ⟨fun g ↦ m • f g, by exact comp_biinv (m • ·), f.hasCompactSupport'.comp_left (smul_zero m)⟩⟩
  let _ : SMul ℤ (SmoothHeckeConv F n) := ⟨fun m f ↦
    ⟨fun g ↦ m • f g, by exact comp_biinv (m • ·), f.hasCompactSupport'.comp_left (smul_zero m)⟩⟩
  let _ : AddCommGroup (SmoothHeckeConv F n) := DFunLike.coe_injective.addCommGroup _ rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { __ := ‹AddCommGroup (SmoothHeckeConv F n)›
    mul f₁ f₂ := ⟨glConvolution (F := F) n f₁ f₂, by
        obtain ⟨K₁, hK₁, h₁⟩ := f₁.exists_compact_open_biinvariant
        obtain ⟨K₂, _, h₂⟩ := f₂.exists_compact_open_biinvariant
        obtain ⟨K, hK, hle₁, _, hsub₂⟩ :=
          exists_compact_open_le_and_normal hK₁ (K₂.isOpen.mem_nhds K₂.one_mem)
        exact ⟨K, hK, fun k₁ hk₁ k₂ hk₂ g ↦ glConvolution_biinv
          (fun y ↦ by simpa using h₁ k₁ (hle₁ hk₁) 1 K₁.one_mem y)
          (fun y ↦ by simpa using h₂ 1 K₂.one_mem k₂ (hsub₂ hk₂) y) g⟩,
      by exact hasCompactSupport_glConvolution f₁.hasCompactSupport' f₂.hasCompactSupport'⟩
    left_distrib f g h := ext fun x ↦ by
      exact glConvolution_add_right f.continuous f.hasCompactSupport g.continuous h.continuous x
    right_distrib f g h := ext fun x ↦ by
      exact glConvolution_add_left f.continuous f.hasCompactSupport g.continuous
        g.hasCompactSupport h.continuous x
    zero_mul f := ext fun x ↦ by
      change glConvolution (F := F) n (0 : GL (Fin n) F → ℂ) f x = 0
      rw [glConvolution_def]; simp
    mul_zero f := ext fun x ↦ by
      change glConvolution (F := F) n f (0 : GL (Fin n) F → ℂ) x = 0
      rw [glConvolution_def]; simp
    mul_assoc f g h := ext fun x ↦ by
      exact glConvolution_assoc f.continuous f.hasCompactSupport g.continuous h.continuous
        h.hasCompactSupport x }

/-- Coercion of `0 : SmoothHeckeConv F n`. -/
theorem coe_zero : ((0 : SmoothHeckeConv F n) : GL (Fin n) F → ℂ) = 0 := by rfl

/-- Evaluation of `0 : SmoothHeckeConv F n`. -/
@[simp] theorem zero_apply (x : GL (Fin n) F) : (0 : SmoothHeckeConv F n) x = 0 := by rfl

/-- Coercion of addition on `SmoothHeckeConv F n`. -/
theorem coe_add (f₁ f₂ : SmoothHeckeConv F n) :
    ((f₁ + f₂ : SmoothHeckeConv F n) : GL (Fin n) F → ℂ) = f₁ + f₂ := by rfl

/-- Evaluation of addition on `SmoothHeckeConv F n`. -/
@[simp] theorem add_apply (f₁ f₂ : SmoothHeckeConv F n) (x : GL (Fin n) F) :
    (f₁ + f₂) x = f₁ x + f₂ x := by rfl

/-- Coercion of negation on `SmoothHeckeConv F n`. -/
theorem coe_neg (f : SmoothHeckeConv F n) :
    ((-f : SmoothHeckeConv F n) : GL (Fin n) F → ℂ) = -f := by rfl

/-- Evaluation of negation on `SmoothHeckeConv F n`. -/
@[simp] theorem neg_apply (f : SmoothHeckeConv F n) (x : GL (Fin n) F) : (-f) x = -f x := by rfl

/-- Coercion of subtraction on `SmoothHeckeConv F n`. -/
theorem coe_sub (f₁ f₂ : SmoothHeckeConv F n) :
    ((f₁ - f₂ : SmoothHeckeConv F n) : GL (Fin n) F → ℂ) = f₁ - f₂ := by rfl

/-- Evaluation of subtraction on `SmoothHeckeConv F n`. -/
@[simp] theorem sub_apply (f₁ f₂ : SmoothHeckeConv F n) (x : GL (Fin n) F) :
    (f₁ - f₂) x = f₁ x - f₂ x := by rfl

/-- Haar-integral formula for multiplication in `SmoothHeckeConv F n`. -/
@[simp] theorem mul_apply (f₁ f₂ : SmoothHeckeConv F n) (x : GL (Fin n) F) : (f₁ * f₂) x =
    @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n) (fun y ↦ f₁ y * f₂ (y⁻¹ * x)) :=
  by change glConvolution (F := F) n f₁ f₂ x = _; exact glConvolution_def _ _ _

/-- Pointwise complex scalar multiplication on `SmoothHeckeConv F n`. -/
instance instSMulComplex : SMul ℂ (SmoothHeckeConv F n) where
  smul c f := ⟨fun g ↦ c * f g, by exact comp_biinv (c * ·),
    f.hasCompactSupport'.comp_left (mul_zero c)⟩

/-- Coercion of scalar multiplication on `SmoothHeckeConv F n`. -/
theorem coe_smul (c : ℂ) (f : SmoothHeckeConv F n) :
    ((c • f : SmoothHeckeConv F n) : GL (Fin n) F → ℂ) = fun g ↦ c * f g := by rfl

/-- Evaluation of scalar multiplication on `SmoothHeckeConv F n`. -/
@[simp] theorem smul_apply (c : ℂ) (f : SmoothHeckeConv F n) (x : GL (Fin n) F) :
    (c • f) x = c * f x := by rfl

/-- Complex module structure on `SmoothHeckeConv F n`. -/
instance instModuleComplex : Module ℂ (SmoothHeckeConv F n) :=
  { one_smul _ := ext fun _ ↦ (by simp), mul_smul _ _ _ := ext fun _ ↦ (by simp [mul_assoc]),
    smul_zero _ := ext fun _ ↦ (by simp), smul_add _ _ _ := ext fun _ ↦ (by simp [mul_add]),
    add_smul _ _ _ := ext fun _ ↦ (by simp [add_mul]), zero_smul _ := ext fun _ ↦ (by simp) }

/-- Scalar compatibility between `ℂ` and left convolution in `SmoothHeckeConv F n`. -/
instance instIsScalarTowerComplex :
    IsScalarTower ℂ (SmoothHeckeConv F n) (SmoothHeckeConv F n) :=
  ⟨fun c f₁ f₂ ↦ ext fun x ↦ by exact glConvolution_smul_left c f₁ f₂ x⟩

/-- Scalar compatibility between `ℂ` and right convolution in `SmoothHeckeConv F n`. -/
instance instSMulCommClassComplex :
    SMulCommClass ℂ (SmoothHeckeConv F n) (SmoothHeckeConv F n) :=
  ⟨fun c f₁ f₂ ↦ ext fun x ↦ by exact (glConvolution_smul_right c f₁ f₂ x).symm⟩

end SmoothHeckeConv

section SmoothToCorner

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- Canonical non-unital `ℂ`-algebra embedding
`SphericalHeckeConv F n →ₙₐ[ℂ] SmoothHeckeConv F n`. -/
noncomputable def sphericalToSmoothHom : SphericalHeckeConv F n →ₙₐ[ℂ] SmoothHeckeConv F n :=
  { toFun f := ⟨f, by exact ⟨integralOpenSubgroup F n, isCompact_integralOpenSubgroup F n,
      fun k₁ hk₁ k₂ hk₂ g ↦ f.biinvariant ((mem_integralOpenSubgroup_iff n k₁).mp hk₁)
        ((mem_integralOpenSubgroup_iff n k₂).mp hk₂) g⟩, f.hasCompactSupport⟩,
    map_zero' := (by ext x; simp), map_add' _ _ := (by ext x; simp),
    map_mul' _ _ := (by ext x; simp), map_smul' _ _ := (by ext x; simp) }

/-- The spherical idempotent `1_{K₀}` in the unitized smooth Hecke algebra
`Unitization ℂ (SmoothHeckeConv F n)`. -/
noncomputable def sphericalIdempotent : Unitization ℂ (SmoothHeckeConv F n) :=
  Unitization.inr (sphericalToSmoothHom F n 1)

variable {F n}

/-- Pointwise evaluation of `sphericalToSmoothHom`. -/
@[simp] theorem sphericalToSmoothHom_apply (f : SphericalHeckeConv F n) (x : GL (Fin n) F) :
    sphericalToSmoothHom F n f x = f x := by dsimp only [sphericalToSmoothHom]; rfl

/-- Injectivity of `sphericalToSmoothHom`. -/
theorem sphericalToSmoothHom_injective : Function.Injective (sphericalToSmoothHom F n) :=
  fun _ _ h ↦ SphericalHeckeConv.ext fun x ↦ DFunLike.congr_fun h x

/-- Definitional unfolding of `sphericalIdempotent`. -/
theorem sphericalIdempotent_def :
    sphericalIdempotent F n = Unitization.inr (sphericalToSmoothHom F n 1) := by
  dsimp only [sphericalIdempotent]

/-- `1_{K₀}` is an idempotent in `Unitization ℂ (SmoothHeckeConv F n)`. -/
theorem isIdempotentElem_sphericalIdempotent : IsIdempotentElem (sphericalIdempotent F n) := by
  rw [sphericalIdempotent_def, Unitization.isIdempotentElem_inr_iff ℂ, IsIdempotentElem,
    ← map_mul, _root_.one_mul]

private lemma sphericalConvToCorner_val (f : SphericalHeckeConv F n) :
    (isIdempotentElem_sphericalIdempotent.compress
      (Unitization.inr (sphericalToSmoothHom F n f))).1 =
      Unitization.inr (sphericalToSmoothHom F n f) := by
  rw [IsIdempotentElem.val_compress, sphericalIdempotent_def, ← Unitization.inr_mul,
    ← Unitization.inr_mul, ← map_mul, ← map_mul, _root_.one_mul, _root_.mul_one]

private noncomputable def sphericalConvToCornerHom :
    SphericalHeckeConv F n →ₐ[ℂ] (isIdempotentElem_sphericalIdempotent (F := F) (n := n)).Corner
    where
  toFun f := isIdempotentElem_sphericalIdempotent.compress
    (Unitization.inr (sphericalToSmoothHom F n f))
  map_one' := Subtype.val_injective (by
    rw [sphericalConvToCorner_val, IsIdempotentElem.Corner.val_one, sphericalIdempotent_def])
  map_mul' _ _ := Subtype.val_injective (by
    rw [sphericalConvToCorner_val, IsIdempotentElem.Corner.val_mul,
      sphericalConvToCorner_val, sphericalConvToCorner_val, ← Unitization.inr_mul, ← map_mul])
  map_zero' := Subtype.val_injective (by
    rw [sphericalConvToCorner_val, IsIdempotentElem.Corner.val_zero, map_zero,
      Unitization.inr_zero])
  map_add' _ _ := Subtype.val_injective (by
    rw [sphericalConvToCorner_val, IsIdempotentElem.Corner.val_add,
      sphericalConvToCorner_val, sphericalConvToCorner_val, map_add, Unitization.inr_add])
  commutes' _ := Subtype.val_injective (by
    rw [IsIdempotentElem.Corner.val_algebraMap, sphericalConvToCorner_val,
      Algebra.algebraMap_eq_smul_one, map_smul, Unitization.inr_smul, sphericalIdempotent_def])

private lemma sphericalConvToCornerHom_bijective :
    Function.Bijective (sphericalConvToCornerHom (F := F) (n := n)) := by
  refine ⟨fun f₁ f₂ h ↦ ?_, fun b ↦ ?_⟩
  · exact sphericalToSmoothHom_injective (Unitization.inr_injective (R := ℂ)
      ((sphericalConvToCorner_val f₁).symm.trans
        ((congrArg Subtype.val h).trans (sphericalConvToCorner_val f₂))))
  · have hmul : sphericalIdempotent F n * b.1 * sphericalIdempotent F n = b.1 := by
      rw [IsIdempotentElem.mul_corner_val, IsIdempotentElem.corner_val_mul]
    have hfst : b.1.fst = 0 := by
      have he₀ : (sphericalIdempotent F n).fst = 0 := by
        rw [sphericalIdempotent_def, Unitization.fst_inr]
      have h := congrArg (fun x : Unitization ℂ (SmoothHeckeConv F n) ↦ x.fst) hmul
      rw [Unitization.fst_mul, Unitization.fst_mul, he₀, zero_mul, zero_mul] at h; exact h.symm
    have hval : b.1 = Unitization.inr b.1.snd := by
      simpa [hfst] using (Unitization.inl_fst_add_inr_snd_eq b.1).symm
    let e₀ := sphericalToSmoothHom F n 1
    have hege : e₀ * b.1.snd * e₀ = b.1.snd := Unitization.inr_injective (R := ℂ)
      (by rw [Unitization.inr_mul, Unitization.inr_mul, ← hval]; exact hmul)
    let f₀ : SphericalHeckeConv F n := ⟨b.1.snd, fun k₁ hk₁ k₂ hk₂ x ↦ by
      rw [← hege, SmoothHeckeConv.mul_apply, SmoothHeckeConv.mul_apply, ← glConvolution_def,
        ← glConvolution_def]
      refine glConvolution_biinv (fun y ↦ ?_) (fun y ↦ by
        simp [e₀, (1 : SphericalHeckeConv F n).right_invariant hk₂ y]) x
      rw [SmoothHeckeConv.mul_apply, SmoothHeckeConv.mul_apply, ← glConvolution_def,
        ← glConvolution_def]
      simpa [mul_one] using glConvolution_biinv (F := F) (n := n)
        (f₁ := (e₀ : GL (Fin n) F → ℂ)) (f₂ := (b.1.snd : GL (Fin n) F → ℂ)) (k₁ := k₁)
        (k₂ := 1) (fun z ↦ by simp [e₀, (1 : SphericalHeckeConv F n).left_invariant hk₁ z])
        (fun _ ↦ by rw [mul_one]) y, b.1.snd.hasCompactSupport⟩
    exact ⟨f₀, Subtype.val_injective <| (sphericalConvToCorner_val f₀).trans <| by
      rw [show sphericalToSmoothHom F n f₀ = b.1.snd from SmoothHeckeConv.ext fun _ ↦ rfl,
        ← hval]⟩

variable (F n) in
/-- Canonical `ℂ`-algebra isomorphism from the spherical corner `1_{K₀} ℋ(GL_n(F)) 1_{K₀}` in
`Unitization ℂ (SmoothHeckeConv F n)` to the combinatorial spherical Hecke algebra
`𝕋 (⊤ : Submonoid (GL (Fin n) F)) K₀ ℂ`. -/
noncomputable def sphericalCornerAlgEquiv :
    (isIdempotentElem_sphericalIdempotent (F := F) (n := n)).Corner ≃ₐ[ℂ]
      𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ :=
  (AlgEquiv.ofBijective (sphericalConvToCornerHom (F := F) (n := n))
    sphericalConvToCornerHom_bijective).symm.trans (sphericalHeckeConvAlgEquiv F n).symm

/-- Inverse evaluation of `sphericalCornerAlgEquiv` on a combinatorial Hecke element. -/
theorem sphericalCornerAlgEquiv_symm_apply
    (t : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    ((sphericalCornerAlgEquiv F n).symm t).1 =
      Unitization.inr (sphericalToSmoothHom F n (sphericalHeckeConvAlgEquiv F n t)) := by
  change (sphericalConvToCornerHom (F := F) (n := n)
    (sphericalHeckeConvAlgEquiv F n t)).1 = _
  exact sphericalConvToCorner_val _

/-- Pointwise double-coset evaluation of `sphericalCornerAlgEquiv`. -/
theorem sphericalCornerAlgEquiv_apply
    (b : (isIdempotentElem_sphericalIdempotent (F := F) (n := n)).Corner)
    (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F])
      (integralSubgroup (Fin n) 𝒪[F])) :
    sphericalCornerAlgEquiv F n b D = b.1.snd (D.rep : GL (Fin n) F) := by
  classical
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  let t := sphericalCornerAlgEquiv F n b
  have hb : b.1 = Unitization.inr (sphericalToSmoothHom F n (sphericalHeckeConvAlgEquiv F n t)) :=
    by
      rw [← (sphericalCornerAlgEquiv F n).symm_apply_apply b]
      exact sphericalCornerAlgEquiv_symm_apply _
  rw [hb, Unitization.snd_inr, sphericalToSmoothHom_apply]
  change t D = (sphericalHeckeConvAlgEquiv F n t) (D.rep : GL (Fin n) F)
  symm
  induction t using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd t₁ t₂ h₁ h₂ =>
    simp only [map_add, SphericalHeckeConv.add_apply, HeckeCosetModule.add_apply, h₁, h₂]
  | hsingle D' c =>
    rw [sphericalHeckeConvAlgEquiv_single, SphericalHeckeConv.smul_apply,
      SphericalHeckeConv.doubleCosetIndicator_apply, ← HeckeCoset.toSet_eq_doubleCoset_rep,
      HeckeCosetModule.single_apply]
    have hmem : (D.rep : GL (Fin n) F) ∈ D'.toSet ↔ D' = D := by
      rw [HeckeCoset.mem_toSet_iff (D := D') (g := ⟨(D.rep : GL (Fin n) F), Submonoid.mem_top _⟩),
        HeckeCoset.mk_rep D, eq_comm]
    split_ifs with hD <;> [rw [Set.indicator_of_mem (hmem.mpr hD), mul_one];
      rw [Set.indicator_of_notMem (mt hmem.mp hD), mul_zero]]

/-- Inverse evaluation of `sphericalCornerAlgEquiv` on a double-coset basis element. -/
@[simp] theorem sphericalCornerAlgEquiv_symm_single
    (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F])
      (integralSubgroup (Fin n) 𝒪[F])) (c : ℂ) :
    ((sphericalCornerAlgEquiv F n).symm (HeckeCosetModule.single ℂ D c)).1 =
      Unitization.inr
        (sphericalToSmoothHom F n (c • SphericalHeckeConv.doubleCosetIndicator F n D)) := by
  rw [sphericalCornerAlgEquiv_symm_apply, sphericalHeckeConvAlgEquiv_single]

end SmoothToCorner

end SmoothHeckeConvSection

/-! ### 2. Smooth Representation Action and Spherical Projection Bridge -/

section SmoothRepAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

omit [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma out_inv_mul_mem {G : Type*} [Group G] (K : Subgroup G) (g : G) :
    (QuotientGroup.mk g : G ⧸ K).out⁻¹ * g ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)

omit [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma inv_mul_out_mem {G : Type*} [Group G] (K : Subgroup G) (g : G) :
    g⁻¹ * (QuotientGroup.mk g : G ⧸ K).out ∈ K :=
  QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm

private def cosetLeftMul {G : Type*} [Group G] (K : Subgroup G) (a : G) : (G ⧸ K) ≃ (G ⧸ K) where
  toFun := Quotient.map' (a * ·) fun x y h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢; rwa [show (a * x)⁻¹ * (a * y) = x⁻¹ * y by group]
  invFun := Quotient.map' (a⁻¹ * ·) fun x y h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢; rwa [show (a⁻¹ * x)⁻¹ * (a⁻¹ * y) = x⁻¹ * y by group]
  left_inv q := by induction q using Quotient.inductionOn' with | h _ => simp
  right_inv q := by induction q using Quotient.inductionOn' with | h _ => simp

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private lemma biinv_out_mk (K : OpenSubgroup (GL (Fin n) F)) {f : GL (Fin n) F → ℂ}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (g : GL (Fin n) F) :
    f (QuotientGroup.mk g : GL (Fin n) F ⧸ K.toSubgroup).out = f g := by
  rw [show (QuotientGroup.mk g : GL (Fin n) F ⧸ K.toSubgroup).out =
      g * (g⁻¹ * (QuotientGroup.mk g : GL (Fin n) F ⧸ K.toSubgroup).out) by group,
    hf _ _ (inv_mul_out_mem K.toSubgroup g)]

private lemma finite_coset_support (K : OpenSubgroup (GL (Fin n) F))
    {f : GL (Fin n) F → ℂ} (hf : HasCompactSupport f) :
    {q : GL (Fin n) F ⧸ K.toSubgroup | f q.out ≠ 0}.Finite := by
  obtain ⟨t₀, _, ht₀_fin, ht₀_cov⟩ := hf.isCompact.elim_finite_subcover_image
    (fun g _ ↦ (Homeomorph.mulLeft g).isOpenMap _ K.isOpen)
    fun g hg ↦ Set.mem_biUnion hg ⟨1, K.one_mem, by simp⟩
  refine (ht₀_fin.image (QuotientGroup.mk : GL (Fin n) F → _)).subset fun q hq ↦ ?_
  obtain ⟨g, hg, k, hk, hkq⟩ := Set.mem_iUnion₂.mp (ht₀_cov (subset_tsupport _ hq))
  exact ⟨g, hg,
    by rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr (by simpa [← hkq] using hk)⟩

private noncomputable def cosetSupp (K : OpenSubgroup (GL (Fin n) F))
    {f : GL (Fin n) F → ℂ} (hf : HasCompactSupport f) : Finset (GL (Fin n) F ⧸ K.toSubgroup) :=
  (finite_coset_support K hf).toFinset

private lemma mem_cosetSupp (K : OpenSubgroup (GL (Fin n) F)) {f : GL (Fin n) F → ℂ}
    (hf : HasCompactSupport f) (q : GL (Fin n) F ⧸ K.toSubgroup) (hq : f q.out ≠ 0) :
    q ∈ cosetSupp K hf := (finite_coset_support K hf).mem_toFinset.mpr hq

private noncomputable def smoothCosetSum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (K : OpenSubgroup (GL (Fin n) F))
    (f : GL (Fin n) F → ℂ) (S : Finset (GL (Fin n) F ⧸ K.toSubgroup)) (v : V) : V :=
  ∑ q ∈ S, ((glHaarMeasure F n (K : Set (GL (Fin n) F))).toReal : ℂ) • (f q.out • ρ q.out v)

private lemma smoothCosetSum_eq_of_subset {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (K : OpenSubgroup (GL (Fin n) F))
    (f : GL (Fin n) F → ℂ) {S₁ S₂ : Finset (GL (Fin n) F ⧸ K.toSubgroup)} (hsub : S₁ ⊆ S₂)
    (hcov : ∀ q : GL (Fin n) F ⧸ K.toSubgroup, f q.out ≠ 0 → q ∈ S₁) (v : V) :
    smoothCosetSum ρ K f S₁ v = smoothCosetSum ρ K f S₂ v :=
  Finset.sum_subset hsub fun q _ hq ↦ by simp [by_contra fun h ↦ hq (hcov q h)]

private lemma smoothCosetSum_refine {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) {K₁ K₃ : OpenSubgroup (GL (Fin n) F)}
    (hK₁ : IsCompact (K₁ : Set (GL (Fin n) F))) (hle : K₃ ≤ K₁) (f : GL (Fin n) F → ℂ)
    (hf : ∀ g : GL (Fin n) F, ∀ k ∈ K₁, f (g * k) = f g) (v : V) (hv : ∀ k ∈ K₁, ρ k v = v)
    (S₁ : Finset (GL (Fin n) F ⧸ K₁.toSubgroup))
    (hS₁ : ∀ q : GL (Fin n) F ⧸ K₁.toSubgroup, f q.out ≠ 0 → q ∈ S₁)
    (S₃ : Finset (GL (Fin n) F ⧸ K₃.toSubgroup))
    (hS₃ : ∀ q : GL (Fin n) F ⧸ K₃.toSubgroup, f q.out ≠ 0 → q ∈ S₃) :
    smoothCosetSum ρ K₃ f S₃ v = smoothCosetSum ρ K₁ f S₁ v := by
  classical
  let N := K₃.toSubgroup.subgroupOf K₁.toSubgroup
  have : N.FiniteIndex := Representation.finiteIndex_of_isOpen_subgroup hK₁ N
    (K₃.isOpen.preimage continuous_subtype_val)
  let _ : Fintype (K₁.toSubgroup ⧸ N) := Subgroup.fintypeQuotientOfFiniteIndex
  let φ (q₁ : GL (Fin n) F ⧸ K₁.toSubgroup) (c : K₁.toSubgroup ⧸ N) :
      GL (Fin n) F ⧸ K₃.toSubgroup := QuotientGroup.mk (q₁.out * (c.out : GL (Fin n) F))
  have hT₃_cov : ∀ q₃ : GL (Fin n) F ⧸ K₃.toSubgroup, f q₃.out ≠ 0 →
      q₃ ∈ S₁.biUnion fun q₁ ↦ Finset.univ.image (φ q₁) := fun q₃ hq₃ ↦ by
    let q₁ : GL (Fin n) F ⧸ K₁.toSubgroup := QuotientGroup.mk q₃.out
    have hk := out_inv_mul_mem K₁.toSubgroup q₃.out
    let c : K₁.toSubgroup ⧸ N := QuotientGroup.mk ⟨q₁.out⁻¹ * q₃.out, hk⟩
    refine Finset.mem_biUnion.mpr ⟨q₁, hS₁ q₁ (by
      rwa [← hf q₁.out _ hk, show q₁.out * (q₁.out⁻¹ * q₃.out) = q₃.out by group]),
      Finset.mem_image.mpr ⟨c, Finset.mem_univ _, by
        rw [← QuotientGroup.out_eq' q₃, QuotientGroup.eq,
          show (q₁.out * (c.out : GL (Fin n) F))⁻¹ * q₃.out =
            ((q₁.out⁻¹ * q₃.out)⁻¹ * (c.out : GL (Fin n) F))⁻¹ by group]
        exact K₃.inv_mem (by simpa [c, Subgroup.coe_mul, Subgroup.coe_inv] using
          Subgroup.mem_subgroupOf.mp (inv_mul_out_mem N ⟨q₁.out⁻¹ * q₃.out, hk⟩))⟩⟩
  rw [smoothCosetSum_eq_of_subset ρ K₃ f Finset.subset_union_left hS₃,
    ← smoothCosetSum_eq_of_subset ρ K₃ f Finset.subset_union_right hT₃_cov]
  have hdisj : Set.PairwiseDisjoint (S₁ : Set (GL (Fin n) F ⧸ K₁.toSubgroup))
      fun q₁ ↦ Finset.univ.image (φ q₁) := fun q₁ _ q₁' _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| by
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨c₂, _, h₂eq⟩ := Finset.mem_image.mp h₂
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₁', QuotientGroup.eq,
        show q₁.out⁻¹ * q₁'.out = (c₁.out : GL (Fin n) F) *
          ((q₁.out * c₁.out)⁻¹ * (q₁'.out * c₂.out)) * (c₂.out : GL (Fin n) F)⁻¹ by group]
      exact K₁.mul_mem (K₁.mul_mem c₁.out.2 (hle (QuotientGroup.eq.mp h₂eq.symm)))
        (K₁.inv_mem c₂.out.2)
  have hinj (q₁ : GL (Fin n) F ⧸ K₁.toSubgroup) : Function.Injective (φ q₁) := fun c₁ c₂ h ↦ by
    rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, QuotientGroup.eq]
    change ((c₁.out⁻¹ * c₂.out : K₁.toSubgroup) : GL (Fin n) F) ∈ K₃
    rw [Subgroup.coe_mul, Subgroup.coe_inv]; simpa [mul_assoc] using QuotientGroup.eq.mp h
  dsimp only [smoothCosetSum]; rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_; rw [Finset.sum_image fun _ _ _ _ h ↦ hinj q₁ h]
  have hterm (c : K₁.toSubgroup ⧸ N) :
      f (φ q₁ c).out • ρ (φ q₁ c).out v = f q₁.out • ρ q₁.out v := by
    have hk₁ : q₁.out⁻¹ * (φ q₁ c).out ∈ K₁ := by
      rw [show q₁.out⁻¹ * (φ q₁ c).out =
        (c.out : GL (Fin n) F) * ((q₁.out * c.out)⁻¹ * (φ q₁ c).out) by group]
      exact K₁.mul_mem c.out.2 (hle (inv_mul_out_mem K₃.toSubgroup _))
    rw [show (φ q₁ c).out = q₁.out * (q₁.out⁻¹ * (φ q₁ c).out) by group, hf _ _ hk₁,
      map_mul, mul_apply_eq_comp, hv _ hk₁]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hidx := congrArg ENNReal.toReal (glHaarMeasure_compact_open_index F hle)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hidx
  congr 1; dsimp only [N]; rw [hidx]; push_cast; ring

private lemma exists_common_coset_data {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (f₁ f₂ : SmoothHeckeConv F n)
    (v₁ v₂ : V) : ∃ K : OpenSubgroup (GL (Fin n) F), IsCompact (K : Set (GL (Fin n) F)) ∧
      (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : GL (Fin n) F, f₁ (k₁ * g * k₂) = f₁ g) ∧
      (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : GL (Fin n) F, f₂ (k₁ * g * k₂) = f₂ g) ∧
      (∀ k ∈ K, ρ k v₁ = v₁) ∧ (∀ k ∈ K, ρ k v₂ = v₂) := by
  obtain ⟨K₁, hK₁, h₁⟩ := f₁.exists_compact_open_biinvariant
  obtain ⟨K₂, _, h₂⟩ := f₂.exists_compact_open_biinvariant
  obtain ⟨U₁, hU₁⟩ := (Representation.isSmooth_iff.mp hρ) v₁
  obtain ⟨U₂, hU₂⟩ := (Representation.isSmooth_iff.mp hρ) v₂
  obtain ⟨K, hK, hle, _, hsub⟩ := exists_compact_open_le_and_normal hK₁
    (((K₂.isOpen.inter U₁.isOpen).inter U₂.isOpen).mem_nhds
      ⟨⟨K₂.one_mem, U₁.one_mem⟩, U₂.one_mem⟩)
  exact ⟨K, hK, fun k₁ hk₁ k₂ hk₂ g ↦ h₁ k₁ (hle hk₁) k₂ (hle hk₂) g,
    fun k₁ hk₁ k₂ hk₂ g ↦ h₂ k₁ (hsub hk₁).1.1 k₂ (hsub hk₂).1.1 g,
    fun k hk ↦ hU₁ k (hsub hk).1.2, fun k hk ↦ hU₂ k (hsub hk).2⟩

private noncomputable def smoothConvActionFun {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (f : SmoothHeckeConv F n)
    (v : V) : V :=
  let K := (exists_common_coset_data ρ hρ f f v v).choose
  smoothCosetSum ρ K f (cosetSupp K f.hasCompactSupport) v

private lemma smoothConvActionFun_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (f : SmoothHeckeConv F n)
    (v : V) (K : OpenSubgroup (GL (Fin n) F)) (hK : IsCompact (K : Set (GL (Fin n) F)))
    (hf : ∀ g : GL (Fin n) F, ∀ k ∈ K, f (g * k) = f g) (hv : ∀ k ∈ K, ρ k v = v)
    (S : Finset (GL (Fin n) F ⧸ K.toSubgroup))
    (hS : ∀ q : GL (Fin n) F ⧸ K.toSubgroup, f q.out ≠ 0 → q ∈ S) :
    smoothConvActionFun ρ hρ f v = smoothCosetSum ρ K f S v := by
  let K₀ := (exists_common_coset_data ρ hρ f f v v).choose
  have h₀ := (exists_common_coset_data ρ hρ f f v v).choose_spec
  obtain ⟨K₃, _, hle₀, _, hsub⟩ :=
    exists_compact_open_le_and_normal h₀.1 (K.isOpen.mem_nhds K.one_mem)
  exact (smoothCosetSum_refine ρ h₀.1 hle₀ f (rinv h₀.2.1) v h₀.2.2.2.1
      (cosetSupp K₀ f.hasCompactSupport) (mem_cosetSupp K₀ _)
      (cosetSupp K₃ f.hasCompactSupport) (mem_cosetSupp K₃ _)).symm.trans
    (smoothCosetSum_refine ρ hK hsub f hf v hv S hS
      (cosetSupp K₃ f.hasCompactSupport) (mem_cosetSupp K₃ _))

private lemma smoothCosetSum_eq_action {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (f : SmoothHeckeConv F n) (v : V)
    {K : OpenSubgroup (GL (Fin n) F)} (hK : IsCompact (K : Set (GL (Fin n) F)))
    (hf : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : GL (Fin n) F, f (k₁ * g * k₂) = f g)
    (hv : ∀ k ∈ K, ρ k v = v) :
    smoothConvActionFun ρ hρ f v = smoothCosetSum ρ K f (cosetSupp K f.hasCompactSupport) v :=
  smoothConvActionFun_eq ρ hρ f v K hK (rinv hf) hv _ (mem_cosetSupp K _)

private lemma smoothConvActionFun_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (f₁ f₂ : SmoothHeckeConv F n)
    (v : V) :
    smoothConvActionFun ρ hρ (f₁ * f₂) v =
      smoothConvActionFun ρ hρ f₁ (smoothConvActionFun ρ hρ f₂ v) := by
  classical
  let w := smoothConvActionFun ρ hρ f₂ v
  obtain ⟨K, hK, hK₁', hK₂', hvK, hwK⟩ := exists_common_coset_data ρ hρ f₁ f₂ v w
  have h₁R := rinv hK₁'; have h₂R := rinv hK₂'
  let S₁ := cosetSupp K f₁.hasCompactSupport; let S₂ := cosetSupp K f₂.hasCompactSupport
  let T := cosetSupp K (f₁ * f₂).hasCompactSupport ∪
    S₁.biUnion fun q₁ ↦ S₂.image (cosetLeftMul K.toSubgroup q₁.out)
  have hmul_inv : ∀ g, ∀ k ∈ K, (f₁ * f₂) (g * k) = (f₁ * f₂) g := fun g k hk ↦ by
    rw [SmoothHeckeConv.mul_apply, SmoothHeckeConv.mul_apply]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [show y⁻¹ * (g * k) = (y⁻¹ * g) * k by group, h₂R _ k hk])
  rw [smoothConvActionFun_eq ρ hρ (f₁ * f₂) v K hK hmul_inv hvK T
      (fun q hq ↦ Finset.mem_union_left _ (mem_cosetSupp K _ q hq)),
    smoothCosetSum_eq_action ρ hρ f₁ w hK hK₁' hwK]
  have hw_eq : w = smoothCosetSum ρ K f₂ S₂ v := smoothCosetSum_eq_action ρ hρ f₂ v hK hK₂' hvK
  dsimp only [smoothCosetSum]
  have hconv (x : GL (Fin n) F) : (f₁ * f₂) x =
      ∑ q₁ ∈ S₁, ((glHaarMeasure F n (K : Set (GL (Fin n) F))).toReal : ℂ) *
        (f₁ q₁.out * f₂ (q₁.out⁻¹ * x)) := by
    rw [SmoothHeckeConv.mul_apply]
    exact integral_glHaarMeasure_of_right_coset_finset F K hK Quotient.out QuotientGroup.mk
      (fun q g ↦ by
        rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, eq_comm]
        exact ⟨fun h ↦ (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr h),
          fun h ↦ QuotientGroup.eq.mp ((QuotientGroup.out_eq' q).trans h)⟩)
      (fun y ↦ f₁ y * f₂ (y⁻¹ * x)) (fun y k hk ↦ by
        rw [h₁R y k hk, show (y * k)⁻¹ * x = k⁻¹ * (y⁻¹ * x) * 1 by group,
          hK₂' k⁻¹ (K.inv_mem hk) 1 K.one_mem _])
      S₁ (fun y hy ↦ mem_cosetSupp K _ (QuotientGroup.mk y)
        (by rw [biinv_out_mk K h₁R y]; exact fun h ↦ hy (mul_eq_zero_of_left h _)))
  simp_rw [hconv, Finset.sum_smul, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
  let ψ := cosetLeftMul K.toSubgroup q₁.out
  have hzero : ∀ q ∈ T, q ∉ S₂.image ψ →
      ((glHaarMeasure F n (K : Set (GL (Fin n) F))).toReal : ℂ) •
        ((((glHaarMeasure F n (K : Set (GL (Fin n) F))).toReal : ℂ) *
          (f₁ q₁.out * f₂ (q₁.out⁻¹ * q.out))) • ρ q.out v) = 0 := fun q _ hnq ↦ by
    suffices h0 : f₂ (q₁.out⁻¹ * q.out) = 0 by simp [h0]
    by_contra hne
    have hq₂ : ψ.symm q = QuotientGroup.mk (q₁.out⁻¹ * q.out) := by
      dsimp only [ψ, cosetLeftMul]; conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [Equiv.coe_fn_symm_mk]; exact Quotient.map'_mk _ _ _
    exact hnq (Finset.mem_image.mpr ⟨ψ.symm q,
      mem_cosetSupp K _ _ (by rw [hq₂, biinv_out_mk K h₂R]; exact hne), ψ.apply_symm_apply q⟩)
  rw [← Finset.sum_subset (Finset.Subset.trans (Finset.subset_biUnion_of_mem _ hq₁)
      Finset.subset_union_right) hzero, Finset.sum_image (fun _ _ _ _ h ↦ ψ.injective h), hw_eq]
  dsimp only [smoothCosetSum]; rw [map_sum]; simp_rw [map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  have hk : (q₁.out * q₂.out)⁻¹ * (ψ q₂).out ∈ K := by
    rw [show ψ q₂ = QuotientGroup.mk (q₁.out * q₂.out) from by
      dsimp only [ψ, cosetLeftMul]; conv_lhs => rw [← QuotientGroup.out_eq' q₂]
      rw [Equiv.coe_fn_mk]; exact Quotient.map'_mk _ _ _]
    exact inv_mul_out_mem K.toSubgroup (q₁.out * q₂.out)
  rw [show f₂ (q₁.out⁻¹ * (ψ q₂).out) = f₂ q₂.out from by
        rw [show q₁.out⁻¹ * (ψ q₂).out = q₂.out * ((q₁.out * q₂.out)⁻¹ * (ψ q₂).out) by group,
          h₂R _ _ hk],
    show ρ (ψ q₂).out v = ρ q₁.out (ρ q₂.out v) from by
      rw [show (ψ q₂).out = q₁.out * q₂.out * ((q₁.out * q₂.out)⁻¹ * (ψ q₂).out) by group,
        map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hvK _ hk]]
  simp only [smul_smul]; congr 1; ring

variable (F n) in
/-- Smooth representation action `SmoothHeckeConv F n →ₙₐ[ℂ] Module.End ℂ V` on any smooth
complex representation `(ρ, V)` of `GL_n(F)`. -/
noncomputable def smoothConvAction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) :
    SmoothHeckeConv F n →ₙₐ[ℂ] Module.End ℂ V where
  toFun f :=
    { toFun := smoothConvActionFun ρ hρ f
      map_add' v₁ v₂ := by
        obtain ⟨K, hK, hfK, _, hU₁, hU₂⟩ := exists_common_coset_data ρ hρ f f v₁ v₂
        rw [smoothCosetSum_eq_action ρ hρ f (v₁ + v₂) hK hfK
              (fun k hk ↦ by rw [map_add, hU₁ k hk, hU₂ k hk]),
            smoothCosetSum_eq_action ρ hρ f v₁ hK hfK hU₁,
            smoothCosetSum_eq_action ρ hρ f v₂ hK hfK hU₂]
        simp only [smoothCosetSum, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' c v := by
        obtain ⟨K, hK, hinv, _, hv, _⟩ := exists_common_coset_data ρ hρ f f v v
        rw [smoothCosetSum_eq_action ρ hρ f (c • v) hK hinv
              (fun k hk ↦ by rw [map_smul, hv k hk]),
            smoothCosetSum_eq_action ρ hρ f v hK hinv hv]
        simp only [smoothCosetSum, map_smul, smul_comm c, Finset.smul_sum, RingHom.id_apply] }
  map_zero' := LinearMap.ext fun v ↦ by
    obtain ⟨K, hK, _, _, hv, _⟩ := exists_common_coset_data ρ hρ 0 0 v v
    change smoothConvActionFun ρ hρ 0 v = 0
    rw [smoothConvActionFun_eq ρ hρ 0 v K hK (fun _ _ _ ↦ rfl) hv ∅
      fun _ h ↦ absurd (SmoothHeckeConv.zero_apply _) h]; rfl
  map_add' f₁ f₂ := LinearMap.ext fun v ↦ by
    classical
    obtain ⟨K, hK, h₁, h₂, hU, _⟩ := exists_common_coset_data ρ hρ f₁ f₂ v v
    let S := cosetSupp K f₁.hasCompactSupport ∪ cosetSupp K f₂.hasCompactSupport
    have h₁K := rinv h₁; have h₂K := rinv h₂
    change smoothConvActionFun ρ hρ (f₁ + f₂) v =
      smoothConvActionFun ρ hρ f₁ v + smoothConvActionFun ρ hρ f₂ v
    rw [smoothConvActionFun_eq ρ hρ (f₁ + f₂) v K hK
          (fun g k hk ↦ by simp [h₁K g k hk, h₂K g k hk]) hU S (fun q hq ↦ by
            by_cases h1 : f₁ q.out = 0
            · exact Finset.mem_union_right _ (mem_cosetSupp K _ q fun h2 ↦ hq (by simp [h1, h2]))
            · exact Finset.mem_union_left _ (mem_cosetSupp K _ q h1)),
        smoothConvActionFun_eq ρ hρ f₁ v K hK h₁K hU S
          (fun q hq ↦ Finset.mem_union_left _ (mem_cosetSupp K _ q hq)),
        smoothConvActionFun_eq ρ hρ f₂ v K hK h₂K hU S
          (fun q hq ↦ Finset.mem_union_right _ (mem_cosetSupp K _ q hq))]
    simp only [smoothCosetSum, SmoothHeckeConv.add_apply, add_smul, smul_add,
      Finset.sum_add_distrib]
  map_mul' f₁ f₂ := LinearMap.ext fun v ↦ smoothConvActionFun_mul ρ hρ f₁ f₂ v
  map_smul' c f := LinearMap.ext fun v ↦ by
    obtain ⟨K, hK, hinv, _, hv, _⟩ := exists_common_coset_data ρ hρ f f v v
    let S := cosetSupp K f.hasCompactSupport; have hfK := rinv hinv
    change smoothConvActionFun ρ hρ (c • f) v = c • smoothConvActionFun ρ hρ f v
    rw [smoothConvActionFun_eq ρ hρ (c • f) v K hK (fun g k hk ↦ by simp [hfK g k hk]) hv S
        (fun q hq ↦ mem_cosetSupp K _ q fun h0 ↦ hq (by simp [h0])),
      smoothConvActionFun_eq ρ hρ f v K hK hfK hv S (mem_cosetSupp K _)]
    simp only [smoothCosetSum, SmoothHeckeConv.smul_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring

/-- Explicit finite left-coset sum formula for `smoothConvAction F n ρ hρ f v` over any compact
open subgroup `K` fixing `v` and right-stabilizing `f`. -/
theorem smoothConvAction_eq_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (f : SmoothHeckeConv F n)
    (v : V) (K : OpenSubgroup (GL (Fin n) F)) (hK : IsCompact (K : Set (GL (Fin n) F)))
    (hf : ∀ g : GL (Fin n) F, ∀ k ∈ K, f (g * k) = f g) (hv : ∀ k ∈ K, ρ k v = v)
    (S : Finset (GL (Fin n) F ⧸ K.toSubgroup))
    (hS : ∀ q : GL (Fin n) F ⧸ K.toSubgroup, f q.out ≠ 0 → q ∈ S) :
    smoothConvAction F n ρ hρ f v =
      ∑ q ∈ S,
        ((glHaarMeasure F n (K : Set (GL (Fin n) F))).toReal : ℂ) • (f q.out • ρ q.out v) :=
  smoothConvActionFun_eq ρ hρ f v K hK hf hv S hS

variable (F n) in
/-- Unital `ℂ`-algebra representation `Unitization ℂ (SmoothHeckeConv F n) →ₐ[ℂ] Module.End ℂ V`
induced by `smoothConvAction`. -/
noncomputable def unitizationConvAction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) :
    Unitization ℂ (SmoothHeckeConv F n) →ₐ[ℂ] Module.End ℂ V :=
  (smoothConvAction F n ρ hρ).toAlgHom

/-- Definitional unfolding of `unitizationConvAction`. -/
theorem unitizationConvAction_def {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) :
    unitizationConvAction F n ρ hρ = (smoothConvAction F n ρ hρ).toAlgHom := by
  dsimp only [unitizationConvAction]

/-- Action of a smooth function `f : SmoothHeckeConv F n` inside `Unitization` via
`unitizationConvAction`. -/
@[simp] theorem unitizationConvAction_inr {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (f : SmoothHeckeConv F n) :
    unitizationConvAction F n ρ hρ (Unitization.inr f) = smoothConvAction F n ρ hρ f := by
  rw [unitizationConvAction_def, NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr,
    Unitization.snd_inr, map_zero, zero_add]

/-- Action of a scalar `c : ℂ` inside `Unitization` via `unitizationConvAction`. -/
@[simp] theorem unitizationConvAction_inl {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) (c : ℂ) :
    unitizationConvAction F n ρ hρ (Unitization.inl c) = c • (1 : Module.End ℂ V) := by
  rw [unitizationConvAction_def, NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inl,
    Unitization.snd_inl, map_zero, add_zero, Algebra.algebraMap_eq_smul_one]

/-- The spherical idempotent `1_{K₀}` acts on any smooth representation `(ρ, V)` as the
canonical averaging projection `Representation.smoothAverage ρ hρ (integralOpenSubgroup F n)`. -/
theorem unitizationConvAction_sphericalIdempotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (hρ : ρ.IsSmooth) :
    unitizationConvAction F n ρ hρ (sphericalIdempotent F n) =
      Representation.smoothAverage ρ hρ (integralOpenSubgroup F n) (by
        change IsCompact ((integralOpenSubgroup F n).toSubgroup : Set (GL (Fin n) F))
        rw [integralOpenSubgroup_toSubgroup]; exact isCompact_integralSubgroup (F := F) n) := by
  classical
  let K₀ := integralOpenSubgroup F n; have hK₀ := isCompact_integralOpenSubgroup F n
  rw [sphericalIdempotent_def, unitizationConvAction_inr]
  refine LinearMap.ext fun v ↦ ?_
  change smoothConvActionFun ρ hρ (sphericalToSmoothHom F n 1) v =
    Representation.smoothAverage ρ hρ K₀ hK₀ v
  obtain ⟨U, hU⟩ := (Representation.isSmooth_iff.mp hρ) v
  obtain ⟨K, hK, hle, hN, hsub⟩ :=
    exists_compact_open_le_and_normal hK₀ (U.isOpen.mem_nhds U.one_mem)
  let N := K.toSubgroup.subgroupOf K₀.toSubgroup; have : N.Normal := hN
  have : N.FiniteIndex := Representation.finiteIndex_of_isOpen_subgroup hK₀ N
    (K.isOpen.preimage continuous_subtype_val)
  let _ : Fintype (K₀.toSubgroup ⧸ N) := Subgroup.fintypeQuotientOfFiniteIndex
  let ι (c : K₀.toSubgroup ⧸ N) : GL (Fin n) F ⧸ K.toSubgroup := QuotientGroup.mk (c.out : _)
  have hι : Function.Injective ι := fun c₁ c₂ heq ↦ by
    rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, QuotientGroup.eq]
    exact Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp heq)
  have he₀K : ∀ g, ∀ k ∈ K, sphericalToSmoothHom F n 1 (g * k) = sphericalToSmoothHom F n 1 g :=
    fun g k hk ↦ (1 : SphericalHeckeConv F n).right_invariant
      ((mem_integralOpenSubgroup_iff n _).mp (hle hk)) g
  have hS : ∀ q, sphericalToSmoothHom F n 1 q.out ≠ 0 → q ∈ Finset.univ.image ι := fun q hq ↦ by
    have hmem₀ : q.out ∈ (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) := by_contra fun h ↦
      hq <| by rw [sphericalToSmoothHom_apply, SphericalHeckeConv.one_apply]
               exact Set.indicator_of_notMem h _
    let c : K₀.toSubgroup ⧸ N :=
      QuotientGroup.mk ⟨q.out, (mem_integralOpenSubgroup_iff n q.out).mpr hmem₀⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
    rw [← QuotientGroup.out_eq' q, QuotientGroup.eq,
      show (c.out : GL (Fin n) F)⁻¹ * q.out = (q.out⁻¹ * (c.out : GL (Fin n) F))⁻¹ by group]
    have hmemN := Subgroup.mem_subgroupOf.mp
      (inv_mul_out_mem N ⟨q.out, (mem_integralOpenSubgroup_iff n q.out).mpr hmem₀⟩)
    exact K.inv_mem (by simpa [c, Subgroup.coe_mul, Subgroup.coe_inv] using hmemN)
  rw [smoothConvActionFun_eq ρ hρ _ v K hK he₀K (fun k hk ↦ hU k (hsub hk)) _ hS]
  dsimp only [smoothCosetSum]; rw [Finset.sum_image fun _ _ _ _ h ↦ hι h]
  have hvN : v ∈ Representation.invariants ((ρ.comp K₀.toSubgroup.subtype).comp N.subtype) :=
    fun k ↦ hU k.1 (hsub k.2)
  rw [Representation.smoothAverage_eq_of_fintype_quotient ρ hρ K₀ hK₀ N hvN]
  have hidx := congrArg ENNReal.toReal (glHaarMeasure_compact_open_index F hle)
  have hK₀1 : glHaarMeasure F n (K₀ : Set (GL (Fin n) F)) = 1 := by
    change glHaarMeasure F n (K₀.toSubgroup : Set (GL (Fin n) F)) = 1
    rw [integralOpenSubgroup_toSubgroup]; exact glHaarMeasure_integralSubgroup F n
  rw [hK₀1, ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hidx
  have hmeas : ((glHaarMeasure F n (K : Set (GL (Fin n) F))).toReal : ℂ) =
      (Fintype.card (K₀.toSubgroup ⧸ N) : ℂ)⁻¹ := by
    dsimp only [K₀, N]; rw [eq_inv_of_mul_eq_one_right hidx.symm]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  simp_rw [hmeas, ← Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hk := inv_mul_out_mem K.toSubgroup (c.out : GL (Fin n) F)
  have hrev : (ι c).out = (c.out : GL (Fin n) F) * ((c.out : GL (Fin n) F)⁻¹ * (ι c).out) :=
    by group
  have h1 : sphericalToSmoothHom F n 1 (ι c).out = 1 := by
    rw [sphericalToSmoothHom_apply, SphericalHeckeConv.one_apply]
    exact Set.indicator_of_mem ((mem_integralOpenSubgroup_iff n _).mp
      (by rw [hrev]; exact K₀.mul_mem c.out.2 (hle hk))) _
  rw [h1, one_smul, show ρ (ι c).out v = ((Representation.quotientToInvariants
        (ρ.comp K₀.toSubgroup.subtype) N c ⟨v, hvN⟩ : Representation.invariants
        ((ρ.comp K₀.toSubgroup.subtype).comp N.subtype)) : V) from by
        rw [hrev, map_mul, mul_apply_eq_comp, hU _ (hsub hk)]
        (conv_rhs => rw [← QuotientGroup.out_eq' c]); rfl]

end SmoothRepAction

/-! ### 3. Non-Degenerate Witness over `ℚ_[2]` -/

section SphericalConvolutionWitness

private lemma padic_doubleCoset_orbit_cases (π₂ : ℚ_[2]ˣ)
    (hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂)
    (z : HeckeCoset (⊤ : Submonoid (GL (Fin 2) ℚ_[2])) ⊥ (integralSubgroup (Fin 2) 𝒪[ℚ_[2]]))
    (hz : z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[ℚ_[2]])
      (minusculeDoubleCoset (F := ℚ_[2]) (n := 2) π₂ 1).rep 1) :
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2) (coweightHom ℚ_[2] 2) z =
        (minusculeDominantCoweight 2 1).val ∨
      z = HeckeCoset.mk ⊥ (integralSubgroup (Fin 2) 𝒪[ℚ_[2]])
        ⟨cartanDiag π₂ (Multiplicative.ofAdd ![0, 1]), Submonoid.mem_top _⟩ := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]; let G := GL (Fin 2) ℚ_[2]
  let M₂ := Matrix (Fin 2) (Fin 2) ℚ_[2]; let ω₁ := minusculeDominantCoweight 2 1
  let w := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2) (coweightHom ℚ_[2] 2)
  let ν₂ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![0, 1]
  rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one,
    one_mul, ← HeckeCoset.toSet_eq_doubleCoset_rep, minusculeDoubleCoset_def π₂ 1,
    HeckeCoset.toSet_mk] at hz
  obtain ⟨u, hu⟩ :=
    (NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep hπ₂ z _).mp
      rfl
  let g : G := (cartanDiag π₂ (w z) : G) * (u : G)
  have h1 : HeckeCoset.mk ⊥ (integralSubgroup (Fin 2) 𝒪[ℚ_[2]]) z.rep = z := HeckeCoset.mk_rep z
  have hzg : (z.rep : G)⁻¹ * g ∈ K₀ := HeckeCoset.mk_bot_eq_mk_bot.mp (h1.trans hu)
  have hg_dc : g ∈ cartanDoubleCosetSet π₂ ω₁ := by
    rw [cartanDoubleCosetSet_def]
    obtain ⟨k₁, hk₁, k₂, hk₂, hzrep⟩ := DoubleCoset.mem_doubleCoset.mp hz
    exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * ((z.rep : G)⁻¹ * g), K₀.mul_mem hk₂ hzg,
      by rw [← mul_inv_cancel_left (z.rep : G) g, hzrep]; dsimp only [ω₁]; group⟩
  have hg_int : (g : M₂) ∈ integralMatrixSubring ℚ_[2] 2 :=
    (mem_integralMatrixSubring_doubleCoset_iff hπ₂ hg_dc).1.mpr fun i ↦ by
      fin_cases i <;> simp [ω₁]
  have hdiag (i : Fin 2) : 0 ≤ Multiplicative.toAdd (w z) i := by
    have hval : (g : M₂) i i = ((π₂ ^ Multiplicative.toAdd (w z) i : ℚ_[2]ˣ) : ℚ_[2]) := by
      change ((cartanDiag π₂ (w z) : M₂) * ((u : G) : M₂)) i i = _
      rw [coe_cartanDiag, Matrix.diagonal_mul, TauCeti.UpperUnitriangularGroup.apply_diag u i,
        mul_one, Units.val_zpow_eq_zpow_val]
    have hmem := hval ▸ (mem_integralMatrixSubring_iff.mp hg_int) i i
    rwa [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def π₂).mp hπ₂),
      toAdd_ofAdd] at hmem
  have hsum : ∑ i : Fin 2, Multiplicative.toAdd (w z) i = 1 := by
    obtain ⟨k₁, hk₁, k₂, hk₂, hgeq⟩ :=
      DoubleCoset.mem_doubleCoset.mp ((cartanDoubleCosetSet_def π₂ ω₁).symm ▸ hg_dc)
    have hdet_u : ((u : G) : M₂).det = 1 := by
      have h := (Matrix.isUpperUnitriangular_def _).mp
        (TauCeti.UpperUnitriangularGroup.isUpperUnitriangular u)
      rw [Matrix.det_fin_two, h.2 0, h.2 1, h.1 (by decide : (0 : Fin 2) < 1)]; ring
    have hdet_g : det g = det (cartanDiag π₂ (w z)) := Units.ext <| by
      change ((cartanDiag π₂ (w z) : M₂) * ((u : G) : M₂)).det = (cartanDiag π₂ (w z) : M₂).det
      rw [Matrix.det_mul, hdet_u, mul_one]
    have hval_eq : TauCeti.normalizedValuation ℚ_[2] (det (cartanDiag π₂ (w z))) =
        TauCeti.normalizedValuation ℚ_[2] (det (cartanDiag π₂ ω₁.val)) := by
      rw [← hdet_g, hgeq]; simp only [map_mul, normalizedValuation_det_integral_eq_one hk₁,
        normalizedValuation_det_integral_eq_one hk₂, one_mul, mul_one]
    rw [normalizedValuation_det_cartanDiag hπ₂, normalizedValuation_det_cartanDiag hπ₂,
      sum_minusculeDominantCoweight (by decide : 1 ≤ 2)] at hval_eq
    exact Multiplicative.ofAdd.injective hval_eq
  have ha0 := hdiag 0; have ha1 := hdiag 1; rw [Fin.sum_univ_two] at hsum
  rcases (by omega : (Multiplicative.toAdd (w z) 0 = 1 ∧ Multiplicative.toAdd (w z) 1 = 0) ∨
      (Multiplicative.toAdd (w z) 0 = 0 ∧ Multiplicative.toAdd (w z) 1 = 1)) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; apply Multiplicative.toAdd.injective; ext i; dsimp only [w] at h0 h1
    fin_cases i <;> [simpa [minusculeDominantCoweight_apply] using h0;
      simpa [minusculeDominantCoweight_apply] using h1]
  · right
    have hu_int : (u : G) ∈ K₀ := by
      rw [← mem_integralUpperUnitriangularSubgroup_iff,
        mem_integralUpperUnitriangularSubgroup_iff_entries]
      intro i j hij; fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      exact (show (g : M₂) 0 1 = ((u : G) : M₂) 0 1 by
        change ((cartanDiag π₂ (w z) : M₂) * ((u : G) : M₂)) 0 1 = _
        rw [coe_cartanDiag, Matrix.diagonal_mul, h0, zpow_zero, one_mul]) ▸
          (mem_integralMatrixSubring_iff.mp hg_int) 0 1
    have hw_eq : w z = ν₂ := Multiplicative.toAdd.injective <| funext fun i ↦ by
      fin_cases i <;> [simpa [ν₂] using h0; simpa [ν₂] using h1]
    rw [hu, show HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2)
      (coweightHom ℚ_[2] 2) z = ν₂ from hw_eq]
    exact HeckeCoset.mk_bot_eq_mk_bot.mpr (by
      rw [show ((⟨cartanDiag π₂ ν₂ * (u : G), Submonoid.mem_top _⟩ : ↥(⊤ : Submonoid G)) : G)⁻¹ *
          (⟨cartanDiag π₂ ν₂, Submonoid.mem_top _⟩ : ↥(⊤ : Submonoid G)) = (u : G)⁻¹ by group]
      exact K₀.inv_mem hu_int)

private lemma padic_doubleCoset_card_three (π₂ : ℚ_[2]ˣ)
    (hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂) :
    let K₀ := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]
    glHaarMeasure ℚ_[2] 2 (DoubleCoset.doubleCoset
      (cartanDiag π₂ (minusculeDominantCoweight 2 1).val : GL (Fin 2) ℚ_[2])
      (K₀ : Set (GL (Fin 2) ℚ_[2])) (K₀ : Set (GL (Fin 2) ℚ_[2]))) = 3 := by
  classical
  dsimp only
  let K₀ := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]; let G := GL (Fin 2) ℚ_[2]
  let ω₁ := minusculeDominantCoweight 2 1
  let D₁ := minusculeDoubleCoset (F := ℚ_[2]) (n := 2) π₂ 1
  have hD₁ : D₁ = HeckeCoset.mk K₀ K₀ ⟨cartanDiag π₂ ω₁.val, Submonoid.mem_top _⟩ :=
    minusculeDoubleCoset_def (F := ℚ_[2]) (n := 2) π₂ 1
  rw [show DoubleCoset.doubleCoset (cartanDiag π₂ (minusculeDominantCoweight 2 1).val : G)
      (K₀ : Set _) K₀ = DoubleCoset.doubleCoset (D₁.rep : G) (K₀ : Set _) K₀ by
        rw [← HeckeCoset.toSet_eq_doubleCoset_rep, hD₁, HeckeCoset.toSet_mk],
    glHaarMeasure_doubleCoset_eq_card]
  let S := HeckeCoset.smulOrbit K₀ D₁.rep 1
  let w := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2) (coweightHom ℚ_[2] 2)
  let ν₁ := ω₁.val; let ν₂ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![0, 1]
  have hS₁ : (S.filter fun z ↦ w z = ν₁).card = 2 := by
    have hcongr := HeckeCoset.smulOrbit_congr_left (H := K₀) 1 ((HeckeCoset.mk_rep D₁).trans hD₁)
    change ((HeckeCoset.smulOrbit K₀ D₁.rep 1).filter fun z ↦ w z = ν₁).card = 2
    rw [hcongr]; dsimp only [w, ν₁, ω₁]
    simpa [Padic.natCard_residueField] using card_iwasawa_fiber_minuscule hπ₂ (by decide : 1 ≤ 2)
  let z₂ : HeckeCoset (⊤ : Submonoid G) ⊥ K₀ :=
    HeckeCoset.mk ⊥ K₀ ⟨cartanDiag π₂ ν₂, Submonoid.mem_top _⟩
  have hz₂_mem : z₂ ∈ S := by
    rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul,
      ← HeckeCoset.toSet_eq_doubleCoset_rep, hD₁, HeckeCoset.toSet_mk]
    let σ := Equiv.swap (0 : Fin 2) 1
    let t : Fin 2 → ℚ_[2]ˣ := fun i ↦ π₂ ^ Multiplicative.toAdd ω₁.val i
    have hcd₁ : cartanDiag π₂ ω₁.val = TauCeti.diagGL t :=
      Units.ext <| by ext i j; simp [t, coe_cartanDiag, Matrix.diagonal_apply]
    have hcd₂ : cartanDiag π₂ ν₂ = TauCeti.diagGL (fun i ↦ t (σ⁻¹ i)) := Units.ext <| by
      ext i j; simp only [t, coe_cartanDiag, TauCeti.diagGL_coe, Matrix.diagonal_apply]
      split_ifs with hij <;> [subst hij; rfl]
      fin_cases i <;> simp [ν₂, ω₁, σ]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨(TauCeti.permutationGL (k := ℚ_[2]) σ : G),
      permutationGL_mem_integralSubgroup σ, (TauCeti.permutationGL (k := ℚ_[2]) σ : G)⁻¹,
      K₀.inv_mem (permutationGL_mem_integralSubgroup σ),
      by rw [hcd₁, hcd₂]; exact (TauCeti.permutationGL_mul_diagGL_mul_inv σ t).symm⟩
  have hz₂_w : w z₂ ≠ ν₁ := by
    let b := TauCeti.UpperTriangularGroup.diagonalHom (R := ℚ_[2])
      fun i : Fin 2 ↦ π₂ ^ Multiplicative.toAdd ν₂ i
    have hb : (b : G) = cartanDiag π₂ ν₂ := Units.ext <| by
      ext i j; simp [b, TauCeti.UpperTriangularGroup.coe_diagonalHom, coe_cartanDiag,
        Matrix.diagonal_apply]
    have hw₂ : w z₂ = ν₂ := by
      have hz₂' : z₂ = HeckeCoset.mk ⊥ K₀ ⟨(b : G) * ((1 : K₀) : G), Submonoid.mem_top _⟩ := by
        simp [z₂, hb]
      dsimp only [w]; rw [hz₂', HeckeCosetModule.iwasawaWeight_mk_mul
        (exists_iwasawa_upper ℚ_[2] 2) (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 2) b 1]
      apply Multiplicative.toAdd.injective; ext i
      rw [coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom, map_zpow,
        (TauCeti.isUniformizer_def π₂).mp hπ₂, ← ofAdd_zsmul, toAdd_ofAdd, zsmul_one, Int.cast_id]
    intro h; rw [hw₂] at h; simpa [ν₂, ν₁, ω₁, minusculeDominantCoweight_apply] using
      congrFun (congrArg Multiplicative.toAdd h) 0
  have hS_split : S = insert z₂ (S.filter fun z ↦ w z = ν₁) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_filter]
    exact ⟨fun hz ↦ (padic_doubleCoset_orbit_cases π₂ hπ₂ z hz).elim (fun h ↦ Or.inr ⟨hz, h⟩)
      Or.inl, fun h ↦ h.elim (fun h ↦ h ▸ hz₂_mem) fun ⟨hz, _⟩ ↦ hz⟩
  change (S.card : ℝ≥0∞) = 3
  rw [hS_split, Finset.card_insert_of_notMem (a := z₂) fun h ↦ hz₂_w (Finset.mem_filter.mp h).2,
    hS₁]; norm_num

/-- Non-degenerate witness over `GL_2(ℚ_[2])` verifying idempotence `1_{K₀} * 1_{K₀} = 1_{K₀}`,
exact double-coset Haar volume `μ(K₀ diag(2, 1) K₀) = 3`, nontrivial convolution
`1_{D₁} * 1_{D₁} ≠ 0` matching the combinatorial Hecke ring `𝕋`, and idempotence of
`sphericalIdempotent`. -/
private theorem exists_sphericalHeckeConv_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let K₀ := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]
    let D₁ := minusculeDoubleCoset (F := ℚ_[2]) (n := 2) π₂ 1
    (1 : SphericalHeckeConv ℚ_[2] 2) * 1 = 1 ∧ glHaarMeasure ℚ_[2] 2 (DoubleCoset.doubleCoset
      (cartanDiag π₂ (minusculeDominantCoweight 2 1).val : GL (Fin 2) ℚ_[2])
      (K₀ : Set (GL (Fin 2) ℚ_[2])) (K₀ : Set (GL (Fin 2) ℚ_[2]))) = 3 ∧
      SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 2 D₁ *
        SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 2 D₁ ≠ 0 ∧
      sphericalHeckeConvAlgEquiv ℚ_[2] 2
        (HeckeCosetModule.single ℂ D₁ 1 * HeckeCosetModule.single ℂ D₁ 1) =
        SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 2 D₁ *
          SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 2 D₁ ∧
      IsIdempotentElem (sphericalIdempotent ℚ_[2] 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let K₀ := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]; let G := GL (Fin 2) ℚ_[2]
  let D₁ := minusculeDoubleCoset (F := ℚ_[2]) (n := 2) π₂ 1
  refine ⟨_root_.one_mul 1, padic_doubleCoset_card_three π₂ hπ₂, ?_,
    by rw [map_mul, sphericalHeckeConvAlgEquiv_single, one_smul],
    isIdempotentElem_sphericalIdempotent⟩
  rw [← (sphericalHeckeConvAlgEquiv_single (F := ℚ_[2]) (n := 2) D₁ 1).trans (one_smul _ _),
    ← map_mul]; intro h0
  have h_alg : HeckeCosetModule.single ℂ D₁ (1 : ℂ) * HeckeCosetModule.single ℂ D₁ 1 = 0 :=
    (sphericalHeckeConvAlgEquiv ℚ_[2] 2).injective (by simpa using h0)
  have hcoeff := DFunLike.congr_fun h_alg
    (HeckeCoset.mk K₀ K₀ ⟨(D₁.rep : G) * D₁.rep, Submonoid.mem_top _⟩)
  rw [HeckeCosetModule.single_mul_single, one_smul, one_smul,
    HeckeCosetModule.structureConstants_apply, HeckeCosetModule.zero_apply,
    ← DoubleCoset.multiplicity_doubleCoset_congr (D₁.rep : G) (D₁.rep : G)
      (HeckeCoset.mem_doubleCoset_rep_mk ⟨(D₁.rep : G) * D₁.rep, Submonoid.mem_top _⟩)]
    at hcoeff
  have hmult : DoubleCoset.multiplicity K₀ K₀ K₀ (D₁.rep : G) (D₁.rep : G)
      (⟨(D₁.rep : G) * D₁.rep, Submonoid.mem_top _⟩ : ↥(⊤ : Submonoid G)) ≠ 0 :=
    DoubleCoset.multiplicity_ne_zero_iff.mpr <| DoubleCoset.mem_doubleCoset.mpr
      ⟨(D₁.rep : G), DoubleCoset.mem_doubleCoset.mpr ⟨1, K₀.one_mem, 1, K₀.one_mem, by simp⟩,
        1, K₀.one_mem, by simp⟩
  exact hmult (Nat.cast_eq_zero.mp hcoeff)

end SphericalConvolutionWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
