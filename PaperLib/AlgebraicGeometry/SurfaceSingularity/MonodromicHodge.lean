/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.Defs
public import PaperLib.Geometry.Hodge.MixedNumber
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Geometry.Hodge.Mixed.Category
public import TauCeti.Geometry.Hodge.Mixed.Strictness

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Monodromic Mixed Hodge Structures and Steenbrink's Hodge Spectrum

This module develops **monodromic mixed Hodge structures** (`TauCeti.Hodge.MonodromicMHS`) — mixed
Hodge structures (`TauCeti.Hodge.MixedHodgeStructure`) equipped with a finite-order rational
automorphism $T_s$ preserving both the weight and Hodge filtrations — and **Steenbrink's Hodge
spectrum** $\mathrm{Sp}(H, T_s; t) \in \mathbb{Z}[\mathbb{Q}] = \mathrm{AddMonoidAlgebra}\;
\mathbb{Z}\;\mathbb{Q}$ in the normalization of Steenbrink (1977), Saito (1990), and
Némethi–Steenbrink (1995):
$$\mathrm{Sp}(H, T_s; t) := \sum_{\alpha \in \mathbb{Q}} \dim_{\mathbb{C}}
  \left(\mathrm{gr}_F^{\lfloor \alpha \rfloor} V_{\mathbb{C}}\right)_{e^{2\pi i \alpha}}\,
  t^\alpha \in \mathbb{Z}[\mathbb{Q}].$$

## Main declarations

- `restrictSpectrum`, `shiftSpectrum`, `reflectSpectrum`, `spectrumAugmentationHom`,
  `spectrumAugmentation`: fractional-exponent Laurent operations on `AddMonoidAlgebra ℤ ℚ`.
- `MonodromicMHS`, `MonodromicMHSCat`, `hodgeGradedAut`, `deligneSplittingAut`, `gradedPieceAut`,
  `trivial`, `neg`, `tateTwist`: finite-order monodromic mixed Hodge structures.
- `spectralEigenvalue`, `spectralMult`, `bidegreeSpectralMult`, `spectralSupport`,
  `hodgeSpectrum`, `eulerHodgeSpectrum`, `reducedMilnorSpectrum`: Steenbrink Hodge spectra.
- `spectrumAugmentation_hodgeSpectrum`, `trivial_hodgeSpectrum`, `tateTwist_hodgeSpectrum`,
  `pure_spectralMult_symm`: spectrum laws and conjugation symmetry.
-/

public section

open scoped ComplexOrder DirectSum TensorProduct

namespace TauCeti.Hodge

universe u v w

/-! ### 1. Fractional-exponent Laurent polynomials `ℤ[ℚ]` -/

section FractionalLaurent

/-- Truncate a fractional-exponent Laurent polynomial `P : AddMonoidAlgebra ℤ ℚ` to exponents in
`S : Set ℚ`. -/
noncomputable def restrictSpectrum (S : Set ℚ) [DecidablePred (· ∈ S)]
    (P : AddMonoidAlgebra ℤ ℚ) : AddMonoidAlgebra ℤ ℚ :=
  AddMonoidAlgebra.ofCoeff (P.coeff.filter (· ∈ S))

/-- `restrictSpectrum S` as an additive monoid homomorphism. -/
noncomputable def restrictSpectrumAddHom (S : Set ℚ) [DecidablePred (· ∈ S)] :
    AddMonoidAlgebra ℤ ℚ →+ AddMonoidAlgebra ℤ ℚ where
  toFun := restrictSpectrum S
  map_zero' := by simp [restrictSpectrum, Finsupp.filter_zero]
  map_add' P Q := by ext α; simp [restrictSpectrum, Finsupp.filter_add]

@[simp, grind =] theorem restrictSpectrum_apply (S : Set ℚ) [DecidablePred (· ∈ S)]
    (P : AddMonoidAlgebra ℤ ℚ) (α : ℚ) :
    (restrictSpectrum S P).coeff α = if α ∈ S then P.coeff α else 0 := by
  rw [restrictSpectrum, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

@[simp, grind =] theorem restrictSpectrum_zero (S : Set ℚ) [DecidablePred (· ∈ S)] :
    restrictSpectrum S 0 = 0 := (restrictSpectrumAddHom S).map_zero

@[simp, grind =] theorem restrictSpectrum_add (S : Set ℚ) [DecidablePred (· ∈ S)]
    (P Q : AddMonoidAlgebra ℤ ℚ) :
    restrictSpectrum S (P + Q) = restrictSpectrum S P + restrictSpectrum S Q :=
  (restrictSpectrumAddHom S).map_add P Q

@[simp, grind =] theorem restrictSpectrum_neg (S : Set ℚ) [DecidablePred (· ∈ S)]
    (P : AddMonoidAlgebra ℤ ℚ) :
    restrictSpectrum S (-P) = -restrictSpectrum S P := (restrictSpectrumAddHom S).map_neg P

@[simp, grind =] theorem restrictSpectrum_sub (S : Set ℚ) [DecidablePred (· ∈ S)]
    (P Q : AddMonoidAlgebra ℤ ℚ) :
    restrictSpectrum S (P - Q) = restrictSpectrum S P - restrictSpectrum S Q :=
  (restrictSpectrumAddHom S).map_sub P Q

theorem restrictSpectrum_sum {ι : Type*} (S : Set ℚ) [DecidablePred (· ∈ S)]
    (s : Finset ι) (f : ι → AddMonoidAlgebra ℤ ℚ) :
    restrictSpectrum S (∑ i ∈ s, f i) = ∑ i ∈ s, restrictSpectrum S (f i) :=
  map_sum (restrictSpectrumAddHom S) f s

@[simp, grind =] theorem restrictSpectrum_single (S : Set ℚ) [DecidablePred (· ∈ S)] (α : ℚ)
    (c : ℤ) : restrictSpectrum S (AddMonoidAlgebra.single α c) =
      if α ∈ S then AddMonoidAlgebra.single α c else 0 := by
  by_cases h : α ∈ S
  · simp [h, restrictSpectrum, Finsupp.filter_single_of_pos]
  · simp [h, restrictSpectrum, Finsupp.filter_single_of_neg]

/-- Truncation to `[0, 1]` equals truncation to `[0, 1)` plus the coefficient at `1`. -/
theorem restrictSpectrum_Icc_eq_Ico_add_one (P : AddMonoidAlgebra ℤ ℚ) :
    restrictSpectrum (Set.Icc (0 : ℚ) 1) P =
      restrictSpectrum (Set.Ico (0 : ℚ) 1) P + AddMonoidAlgebra.single 1 (P.coeff 1) := by
  ext α
  simp only [restrictSpectrum_apply, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Set.mem_Icc, Set.mem_Ico]
  by_cases h1 : α = 1
  · subst h1; simp
  · simp only [Finsupp.single_apply, ite_eq_right (Ne.symm h1), add_zero]
    by_cases h0 : (0 : ℚ) ≤ α
    · by_cases hlt : α < 1
      · simp [h0, hlt, hlt.le]
      · simp [h0, hlt, show ¬ α ≤ 1 from fun hle ↦ h1 (le_antisymm hle (not_lt.mp hlt))]
    · simp [h0]

/-- Degree-shift operator multiplying a fractional-exponent Laurent polynomial by $t^\delta$. -/
noncomputable def shiftSpectrum (δ : ℚ) : AddMonoidAlgebra ℤ ℚ →+ AddMonoidAlgebra ℤ ℚ :=
  AddMonoidHom.mulLeft (AddMonoidAlgebra.single δ (1 : ℤ))

@[simp, grind =] theorem shiftSpectrum_apply (δ : ℚ) (P : AddMonoidAlgebra ℤ ℚ) (α : ℚ) :
    (shiftSpectrum δ P).coeff α = P.coeff (α - δ) := by
  change (AddMonoidAlgebra.single δ (1 : ℤ) * P).coeff α = P.coeff (α - δ)
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

@[simp, grind =] theorem shiftSpectrum_single (δ α : ℚ) (c : ℤ) :
    shiftSpectrum δ (AddMonoidAlgebra.single α c) = AddMonoidAlgebra.single (α + δ) c := by
  change AddMonoidAlgebra.single δ (1 : ℤ) * AddMonoidAlgebra.single α c = _
  rw [AddMonoidAlgebra.single_mul_single, one_mul, add_comm]

@[simp] theorem shiftSpectrum_comp (δ₁ δ₂ : ℚ) :
    (shiftSpectrum δ₁).comp (shiftSpectrum δ₂) = shiftSpectrum (δ₁ + δ₂) :=
  AddMonoidHom.ext fun P ↦ by ext α; simp [sub_sub]

theorem shiftSpectrum_shiftSpectrum (δ₁ δ₂ : ℚ) (P : AddMonoidAlgebra ℤ ℚ) :
    shiftSpectrum δ₁ (shiftSpectrum δ₂ P) = shiftSpectrum (δ₁ + δ₂) P :=
  DFunLike.congr_fun (shiftSpectrum_comp δ₁ δ₂) P

@[simp] theorem shiftSpectrum_zero : shiftSpectrum 0 = AddMonoidHom.id (AddMonoidAlgebra ℤ ℚ) :=
  AddMonoidHom.ext fun P ↦ by ext α; simp

/-- Reflection operator sending $t^\alpha \mapsto t^{w - \alpha}$ in `AddMonoidAlgebra ℤ ℚ`. -/
noncomputable def reflectSpectrum (w : ℚ) : AddMonoidAlgebra ℤ ℚ →+ AddMonoidAlgebra ℤ ℚ where
  toFun P := AddMonoidAlgebra.ofCoeff (P.coeff.embDomain (Equiv.subLeft w).toEmbedding)
  map_zero' := by ext α; simp
  map_add' P Q := by ext α; simp [Finsupp.embDomain_add]

@[simp, grind =] theorem reflectSpectrum_apply (w : ℚ) (P : AddMonoidAlgebra ℤ ℚ) (α : ℚ) :
    (reflectSpectrum w P).coeff α = P.coeff (w - α) := by
  change (P.coeff.embDomain (Equiv.subLeft w).toEmbedding) α = _
  conv_lhs => rw [show α = (Equiv.subLeft w) (w - α) by simp]
  exact Finsupp.embDomain_apply_self (Equiv.subLeft w).toEmbedding P.coeff (w - α)

@[simp, grind =] theorem reflectSpectrum_single (w α : ℚ) (c : ℤ) :
    reflectSpectrum w (AddMonoidAlgebra.single α c) = AddMonoidAlgebra.single (w - α) c := by
  ext β; simp only [reflectSpectrum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[simp] theorem reflectSpectrum_involutive (w : ℚ) (P : AddMonoidAlgebra ℤ ℚ) :
    reflectSpectrum w (reflectSpectrum w P) = P := by ext α; simp

/-- Augmentation ring homomorphism $\mathbb{Z}[\mathbb{Q}] \to \mathbb{Z}$ sending
$t^\alpha \mapsto 1$. -/
noncomputable def spectrumAugmentationHom : AddMonoidAlgebra ℤ ℚ →+* ℤ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) 1 fun _ _ ↦ Commute.all _ _

/-- Total coefficient sum (augmentation at $t = 1$) of a fractional-exponent Laurent
polynomial. -/
noncomputable def spectrumAugmentation (P : AddMonoidAlgebra ℤ ℚ) : ℤ :=
  spectrumAugmentationHom P

/-- `spectrumAugmentation` equals the coefficient sum `P.coeff.sum fun _ c ↦ c`. -/
theorem spectrumAugmentation_eq_sum (P : AddMonoidAlgebra ℤ ℚ) :
    spectrumAugmentation P = P.coeff.sum fun _ c ↦ c := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [spectrumAugmentation]
  | add P Q hP hQ =>
    rw [spectrumAugmentation, map_add, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)]
    exact congrArg₂ (· + ·) hP hQ
  | single α c =>
    rw [spectrumAugmentation, spectrumAugmentationHom, AddMonoidAlgebra.liftNCRingHom_single,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]; simp

@[simp, grind =] theorem spectrumAugmentation_single (α : ℚ) (c : ℤ) :
    spectrumAugmentation (AddMonoidAlgebra.single α c) = c := by
  rw [spectrumAugmentation, spectrumAugmentationHom, AddMonoidAlgebra.liftNCRingHom_single]; simp

@[simp, grind =] theorem spectrumAugmentation_zero : spectrumAugmentation 0 = 0 :=
  map_zero _

@[simp, grind =] theorem spectrumAugmentation_one : spectrumAugmentation 1 = 1 := map_one _

@[simp, grind =] theorem spectrumAugmentation_add (P Q : AddMonoidAlgebra ℤ ℚ) :
    spectrumAugmentation (P + Q) = spectrumAugmentation P + spectrumAugmentation Q :=
  map_add _ P Q

@[simp, grind =] theorem spectrumAugmentation_neg (P : AddMonoidAlgebra ℤ ℚ) :
    spectrumAugmentation (-P) = -spectrumAugmentation P := map_neg _ P

@[simp, grind =] theorem spectrumAugmentation_sub (P Q : AddMonoidAlgebra ℤ ℚ) :
    spectrumAugmentation (P - Q) = spectrumAugmentation P - spectrumAugmentation Q :=
  map_sub _ P Q

@[simp, grind =] theorem spectrumAugmentation_mul (P Q : AddMonoidAlgebra ℤ ℚ) :
    spectrumAugmentation (P * Q) = spectrumAugmentation P * spectrumAugmentation Q :=
  map_mul _ P Q

theorem spectrumAugmentation_sum {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra ℤ ℚ) :
    spectrumAugmentation (∑ i ∈ s, f i) = ∑ i ∈ s, spectrumAugmentation (f i) :=
  map_sum spectrumAugmentationHom f s

@[simp] theorem spectrumAugmentation_shiftSpectrum (δ : ℚ) (P : AddMonoidAlgebra ℤ ℚ) :
    spectrumAugmentation (shiftSpectrum δ P) = spectrumAugmentation P := by
  change spectrumAugmentation (AddMonoidAlgebra.single δ (1 : ℤ) * P) = _
  rw [spectrumAugmentation_mul, spectrumAugmentation_single, one_mul]

@[simp] theorem spectrumAugmentation_reflectSpectrum (w : ℚ) (P : AddMonoidAlgebra ℤ ℚ) :
    spectrumAugmentation (reflectSpectrum w P) = spectrumAugmentation P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => rw [map_add, spectrumAugmentation_add, spectrumAugmentation_add, hP, hQ]
  | single α c =>
    rw [reflectSpectrum_single, spectrumAugmentation_single, spectrumAugmentation_single]

end FractionalLaurent

/-! ### 2. Monodromic Mixed Hodge Structures -/

section MonodromicMHS

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- A **monodromic mixed Hodge structure**: a mixed Hodge structure together with a finite-order
rational mixed Hodge endomorphism $T_s$ ($T_s^d = 1$ with $d > 0$). -/
@[ext]
structure MonodromicMHS (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) where
  /-- The underlying mixed Hodge structure. -/
  mhs : MixedHodgeStructure hℚ hℂ
  /-- The semisimple monodromy operator $T_s$ as an endomorphism of `mhs`. -/
  monodromy : MixedHodgeStructure.Hom mhs mhs
  /-- A positive finite order $d$ annihilating $T_s^d - 1$. -/
  order : ℕ
  /-- Positivity of `order`. -/
  order_pos : 0 < order
  /-- Finite-order identity $T_s^d = 1$ on $V_{\mathbb{Q}}$. -/
  monodromy_pow_eq_one : monodromy.toRatLinearMap ^ order = 1

namespace MonodromicMHS

variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ} (M : MonodromicMHS hℚ hℂ)

private theorem rationalMapToComplex_pow_self (f : Module.End ℚ Vℚ) (n : ℕ) :
    rationalMapToComplex hℚ hℂ hℚ hℂ (f ^ n) =
      (rationalMapToComplex hℚ hℂ hℚ hℂ f : Module.End ℂ Vℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id,
      rationalMapToComplex_id]
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ f (f ^ n), ih]

private theorem bijective_of_pow_eq_one {R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    (f : Module.End R W) {d : ℕ} (hd : 0 < d) (hf : f ^ d = 1) : Function.Bijective f := by
  have hpow : f ^ (d - 1 + 1) = 1 := by rwa [Nat.sub_add_cancel hd]
  exact ⟨fun x y hxy ↦ by
    have hx := DFunLike.congr_fun hpow x; have hy := DFunLike.congr_fun hpow y
    simp only [pow_succ, mul_apply_eq_comp, one_apply_eq_self] at hx hy; rw [← hx, ← hy, hxy],
    fun y ↦ ⟨(f ^ (d - 1)) y, by
      simpa only [pow_succ', mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun hpow y⟩⟩

/-- Finite order makes `M.monodromy.toRatLinearMap` bijective. -/
theorem bijective_monodromy : Function.Bijective M.monodromy.toRatLinearMap :=
  bijective_of_pow_eq_one M.monodromy.toRatLinearMap M.order_pos M.monodromy_pow_eq_one

/-- The rational monodromy operator as a `ℚ`-linear equivalence. -/
noncomputable def monodromyRatEquiv : Vℚ ≃ₗ[ℚ] Vℚ :=
  LinearEquiv.ofBijective M.monodromy.toRatLinearMap M.bijective_monodromy

@[simp] theorem coe_monodromyRatEquiv :
    (M.monodromyRatEquiv : Vℚ →ₗ[ℚ] Vℚ) = M.monodromy.toRatLinearMap := by rfl

/-- Inverse mixed Hodge morphism $T_s^{-1} = T_s^{d - 1}$. -/
noncomputable def monodromyInv : MixedHodgeStructure.Hom M.mhs M.mhs :=
  M.monodromy.invOfBijective M.bijective_monodromy

/-- The complexified monodromy operator satisfies $T_{s,\mathbb{C}}^d = 1$. -/
theorem monodromy_toLinearMap_pow_eq_one :
    (M.monodromy.toLinearMap : Module.End ℂ Vℂ) ^ M.order = 1 := by
  rw [MixedHodgeStructure.Hom.toLinearMap_def, ← rationalMapToComplex_pow_self,
    M.monodromy_pow_eq_one, Module.End.one_eq_id, rationalMapToComplex_id]; rfl

/-- Bijectivity of the complexified monodromy operator. -/
theorem bijective_monodromyComplex : Function.Bijective M.monodromy.toLinearMap :=
  bijective_of_pow_eq_one M.monodromy.toLinearMap M.order_pos M.monodromy_toLinearMap_pow_eq_one

/-- The complexified monodromy operator as a `ℂ`-linear equivalence. -/
noncomputable def monodromyComplex : Vℂ ≃ₗ[ℂ] Vℂ :=
  LinearEquiv.ofBijective M.monodromy.toLinearMap M.bijective_monodromyComplex

@[simp] theorem coe_monodromyComplex :
    (M.monodromyComplex : Vℂ →ₗ[ℂ] Vℂ) = M.monodromy.toLinearMap := by rfl

theorem monodromyComplex_pow_eq_one :
    (M.monodromyComplex : Module.End ℂ Vℂ) ^ M.order = 1 := M.monodromy_toLinearMap_pow_eq_one

/-- `M.monodromyComplex` commutes with lattice-induced complex conjugation. -/
@[simp] theorem commutes_conj (x : Vℂ) :
    M.monodromyComplex (latticeConj hℂ x) = latticeConj hℂ (M.monodromyComplex x) :=
  M.monodromy.commutes_conj x

/-- `M.monodromy` maps every rational weight filtration step onto itself. -/
@[simp] theorem map_WQ (w : ℤ) : (M.mhs.WQ w).map M.monodromy.toRatLinearMap = M.mhs.WQ w := by
  refine le_antisymm (M.monodromy.map_WQ_le w) fun y hy ↦
    ⟨M.monodromyInv.toRatLinearMap y, M.monodromyInv.map_WQ_le w ⟨y, hy, rfl⟩, ?_⟩
  rw [← LinearMap.comp_apply, ← MixedHodgeStructure.Hom.comp_toRatLinearMap, monodromyInv,
    M.monodromy.comp_invOfBijective M.bijective_monodromy,
    MixedHodgeStructure.Hom.id_toRatLinearMap, LinearMap.id_apply]

/-- `M.monodromyComplex` maps every complexified weight filtration step onto itself. -/
@[simp] theorem map_WC (w : ℤ) : (M.mhs.WC w).map M.monodromy.toLinearMap = M.mhs.WC w := by
  rw [MixedHodgeStructure.WC_def, MixedHodgeStructure.Hom.toLinearMap_def,
    map_rationalToComplexSubmodule, M.map_WQ w]

private theorem map_submodule_eq_of_inv {S : Submodule ℂ Vℂ}
    (h1 : S.map M.monodromy.toLinearMap ≤ S) (h2 : ∀ y ∈ S, M.monodromyInv y ∈ S) :
    S.map M.monodromy.toLinearMap = S := by
  refine le_antisymm h1 fun y hy ↦ ⟨M.monodromyInv y, h2 y hy, ?_⟩
  rw [← MixedHodgeStructure.Hom.comp_apply, monodromyInv,
    M.monodromy.comp_invOfBijective M.bijective_monodromy, MixedHodgeStructure.Hom.id_apply]

/-- `M.monodromyComplex` maps every Hodge filtration step onto itself. -/
@[simp] theorem map_F (p : ℤ) : (M.mhs.F p).map M.monodromy.toLinearMap = M.mhs.F p :=
  M.map_submodule_eq_of_inv (M.monodromy.map_F_le p) fun _ h ↦ M.monodromyInv.map_F_le p ⟨_, h, rfl⟩

/-- `M.monodromyComplex` maps every conjugate Hodge filtration step onto itself. -/
@[simp] theorem map_conjF (p : ℤ) : (M.mhs.conjF p).map M.monodromy.toLinearMap = M.mhs.conjF p :=
  M.map_submodule_eq_of_inv (M.monodromy.map_conjF_le p)
    fun _ h ↦ M.monodromyInv.map_conjF_le p ⟨_, h, rfl⟩

/-- `M.monodromyComplex` maps every Deligne bigrading piece onto itself. -/
@[simp] theorem map_deligneSplitting (p q : ℤ) :
    (M.mhs.deligneSplitting p q).map M.monodromy.toLinearMap = M.mhs.deligneSplitting p q :=
  M.map_submodule_eq_of_inv (M.monodromy.map_deligneSplitting_le p q)
    fun _ hy ↦ M.monodromyInv.map_mem_deligneSplitting p q hy

end MonodromicMHS

/-! ### Induced automorphisms on Hodge gradeds, Deligne pieces, and weight-graded pieces -/

section InducedAutomorphisms
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-- The `ℂ`-linear endomorphism induced on $\mathrm{gr}_F^p V_{\mathbb{C}} = F^p / F^{p+1}$ by
an endomorphism `f` of a mixed Hodge structure. -/
noncomputable def MixedHodgeStructure.Hom.hodgeGradedMap {mhs : MixedHodgeStructure hℚ hℂ}
    (f : MixedHodgeStructure.Hom mhs mhs) (p : ℤ) :
    (mhs.F p ⧸ (mhs.F (p + 1)).submoduleOf (mhs.F p)) →ₗ[ℂ]
      (mhs.F p ⧸ (mhs.F (p + 1)).submoduleOf (mhs.F p)) :=
  Submodule.mapQ ((mhs.F (p + 1)).submoduleOf (mhs.F p))
    ((mhs.F (p + 1)).submoduleOf (mhs.F p))
    (f.toLinearMap.restrict fun _ hx ↦ f.map_F_le p ⟨_, hx, rfl⟩)
    fun _ hx ↦ by
      rw [Submodule.mem_comap, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype]
      rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype] at hx
      exact f.map_F_le (p + 1) ⟨_, hx, rfl⟩

@[simp] theorem MixedHodgeStructure.Hom.hodgeGradedMap_mk {mhs : MixedHodgeStructure hℚ hℂ}
    (f : MixedHodgeStructure.Hom mhs mhs) (p : ℤ) (x : mhs.F p) :
    f.hodgeGradedMap p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f.toLinearMap x.1, f.map_F_le p ⟨_, x.2, rfl⟩⟩ := by rfl

@[simp] theorem MixedHodgeStructure.Hom.hodgeGradedMap_id (mhs : MixedHodgeStructure hℚ hℂ)
    (p : ℤ) : (MixedHodgeStructure.Hom.id mhs).hodgeGradedMap p = LinearMap.id :=
  LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ by simp

@[simp] theorem MixedHodgeStructure.Hom.hodgeGradedMap_comp {mhs : MixedHodgeStructure hℚ hℂ}
    (g f : MixedHodgeStructure.Hom mhs mhs) (p : ℤ) :
    (g.comp f).hodgeGradedMap p = g.hodgeGradedMap p ∘ₗ f.hodgeGradedMap p :=
  LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ by simp

namespace MonodromicMHS
variable (M : MonodromicMHS hℚ hℂ)

/-- The `ℂ`-linear automorphism induced by monodromy on $\mathrm{gr}_F^p V_{\mathbb{C}} =
F^p / F^{p+1}$. -/
noncomputable def hodgeGradedAut (p : ℤ) :
    (M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) ≃ₗ[ℂ]
      (M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) :=
  LinearEquiv.ofLinearMap (M.monodromy.hodgeGradedMap p) (M.monodromyInv.hodgeGradedMap p)
    (by rw [← MixedHodgeStructure.Hom.hodgeGradedMap_comp, monodromyInv,
      M.monodromy.comp_invOfBijective M.bijective_monodromy,
      MixedHodgeStructure.Hom.hodgeGradedMap_id])
    (by rw [← MixedHodgeStructure.Hom.hodgeGradedMap_comp, monodromyInv,
      M.monodromy.invOfBijective_comp M.bijective_monodromy,
      MixedHodgeStructure.Hom.hodgeGradedMap_id])

@[simp] theorem coe_hodgeGradedAut (p : ℤ) :
    (M.hodgeGradedAut p : _ →ₗ[ℂ] _) = M.monodromy.hodgeGradedMap p := by rfl

@[simp] theorem hodgeGradedAut_mk (p : ℤ) (x : M.mhs.F p) :
    M.hodgeGradedAut p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨M.monodromy.toLinearMap x.1, M.monodromy.map_F_le p ⟨_, x.2, rfl⟩⟩ :=
  by rfl

private theorem hodgeGradedMap_pow (f : MixedHodgeStructure.Hom M.mhs M.mhs) (p : ℤ) (n : ℕ)
    (x : M.mhs.F p) :
    ((f.hodgeGradedMap p : Module.End ℂ _) ^ n) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨((f.toLinearMap : Module.End ℂ _) ^ n) x.1, by
        induction n with
        | zero => simp [x.2]
        | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact f.map_F_le p ⟨_, ih, rfl⟩⟩ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, f.hodgeGradedMap_mk]; simp [pow_succ']

/-- The induced monodromy on $\mathrm{gr}_F^p V_{\mathbb{C}}$ has order dividing `M.order`. -/
theorem hodgeGradedAut_pow_eq_one (p : ℤ) :
    (M.hodgeGradedAut p).toLinearMap ^ M.order = 1 := by
  refine LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ ?_
  change ((M.monodromy.hodgeGradedMap p : Module.End ℂ _) ^ M.order) (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk x
  rw [M.hodgeGradedMap_pow M.monodromy p M.order x]; congr 1
  exact Subtype.ext (by simpa using DFunLike.congr_fun M.monodromy_toLinearMap_pow_eq_one x.1)

/-- The `ℂ`-linear automorphism induced by monodromy on Deligne's bigrading piece $I^{p, q}$. -/
noncomputable def deligneSplittingAut (p q : ℤ) :
    M.mhs.deligneSplitting p q ≃ₗ[ℂ] M.mhs.deligneSplitting p q :=
  LinearEquiv.ofLinearMap
    (M.monodromy.toLinearMap.restrict fun _ hx ↦ M.monodromy.map_mem_deligneSplitting p q hx)
    (M.monodromyInv.toLinearMap.restrict fun _ hx ↦ M.monodromyInv.map_mem_deligneSplitting p q hx)
    (by ext x; change M.monodromy (M.monodromyInv x.1) = x.1
        rw [← MixedHodgeStructure.Hom.comp_apply, monodromyInv,
          M.monodromy.comp_invOfBijective M.bijective_monodromy, MixedHodgeStructure.Hom.id_apply])
    (by ext x; change M.monodromyInv (M.monodromy x.1) = x.1
        rw [← MixedHodgeStructure.Hom.comp_apply, monodromyInv,
          M.monodromy.invOfBijective_comp M.bijective_monodromy, MixedHodgeStructure.Hom.id_apply])

@[simp, grind =] theorem coe_deligneSplittingAut_apply (p q : ℤ)
    (x : M.mhs.deligneSplitting p q) :
    (M.deligneSplittingAut p q x : Vℂ) = M.monodromy x.1 := by rfl

private theorem deligneSplittingAut_pow_apply (p q : ℤ) (n : ℕ)
    (x : M.mhs.deligneSplitting p q) :
    (((M.deligneSplittingAut p q).toLinearMap ^ n) x : Vℂ) =
      ((M.monodromy.toLinearMap : Module.End ℂ _) ^ n) x.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, coe_deligneSplittingAut_apply,
      ih, pow_succ', mul_apply_eq_comp]

/-- The induced monodromy on $I^{p, q}$ has order dividing `M.order`. -/
theorem deligneSplittingAut_pow_eq_one (p q : ℤ) :
    (M.deligneSplittingAut p q).toLinearMap ^ M.order = 1 := by
  ext x; change (((M.deligneSplittingAut p q).toLinearMap ^ M.order) x : Vℂ) = x.1
  rw [M.deligneSplittingAut_pow_apply]
  exact DFunLike.congr_fun M.monodromy_toLinearMap_pow_eq_one x.1

private noncomputable def gradedPieceCongr (mhs : MixedHodgeStructure hℚ hℂ) {k₁ k₂ : ℤ}
    (h : k₁ = k₂) (p : ℤ) :
    (mhs.gradedHodgeStructure k₁).piece p ≃ₗ[ℂ] (mhs.gradedHodgeStructure k₂).piece p := by
  subst h; exact LinearEquiv.refl ℂ _

/-- The `ℂ`-linear automorphism induced by monodromy on the `(p, k - p)` Hodge component of
$\mathrm{gr}^W_k$, transported via `deligneSplittingGradedEquiv`. -/
noncomputable def gradedPieceAut (k p : ℤ) :
    (M.mhs.gradedHodgeStructure k).piece p ≃ₗ[ℂ] (M.mhs.gradedHodgeStructure k).piece p :=
  let e := gradedPieceCongr M.mhs (add_sub_cancel p k).symm p
  e.trans ((M.mhs.deligneSplittingGradedEquiv p (k - p)).symm.trans
    ((M.deligneSplittingAut p (k - p)).trans
      ((M.mhs.deligneSplittingGradedEquiv p (k - p)).trans e.symm)))

private theorem gradedPieceAut_add (p q : ℤ) :
    M.gradedPieceAut (p + q) p =
      (M.mhs.deligneSplittingGradedEquiv p q).symm.trans
        ((M.deligneSplittingAut p q).trans (M.mhs.deligneSplittingGradedEquiv p q)) := by
  have aux : ∀ (q' : ℤ) (h : q' = q) (heq : p + q = p + q'),
      (gradedPieceCongr M.mhs heq p).trans
        ((M.mhs.deligneSplittingGradedEquiv p q').symm.trans
          ((M.deligneSplittingAut p q').trans
            ((M.mhs.deligneSplittingGradedEquiv p q').trans (gradedPieceCongr M.mhs heq p).symm))) =
        (M.mhs.deligneSplittingGradedEquiv p q).symm.trans
          ((M.deligneSplittingAut p q).trans (M.mhs.deligneSplittingGradedEquiv p q)) := by
    rintro q' rfl heq; obtain rfl : heq = rfl := Subsingleton.elim _ _
    ext x; simp [gradedPieceCongr]
  exact aux (p + q - p) (by ring) (add_sub_cancel p (p + q)).symm

/-- `deligneSplittingGradedEquiv` intertwines `deligneSplittingAut` with `gradedPieceAut`. -/
@[simp] theorem deligneSplittingGradedEquiv_deligneSplittingAut (p q : ℤ)
    (x : M.mhs.deligneSplitting p q) :
    M.mhs.deligneSplittingGradedEquiv p q (M.deligneSplittingAut p q x) =
      M.gradedPieceAut (p + q) p (M.mhs.deligneSplittingGradedEquiv p q x) := by
  rw [gradedPieceAut_add]; simp

/-- The induced monodromy on `(M.mhs.gradedHodgeStructure k).piece p` has order dividing
`M.order`. -/
theorem gradedPieceAut_pow_eq_one (k p : ℤ) :
    (M.gradedPieceAut k p).toLinearMap ^ M.order = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, k = p + q := ⟨k - p, by ring⟩
  let e := M.mhs.deligneSplittingGradedEquiv p q
  have hconj : (M.gradedPieceAut (p + q) p).toLinearMap =
      e.toLinearMap ∘ₗ (M.deligneSplittingAut p q).toLinearMap ∘ₗ e.symm.toLinearMap := by
    ext x; dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, e]
    rw [gradedPieceAut_add]; simp
  have hpow : ∀ n : ℕ, (M.gradedPieceAut (p + q) p).toLinearMap ^ n =
      e.toLinearMap ∘ₗ ((M.deligneSplittingAut p q).toLinearMap ^ n) ∘ₗ e.symm.toLinearMap :=
    fun n ↦ by
      induction n with
      | zero => ext x; simp
      | succ n ih => rw [pow_succ', ih, hconj]; ext x; simp [pow_succ']
  rw [hpow M.order, M.deligneSplittingAut_pow_eq_one p q]; ext x; simp

/-- Trivial monodromy ($T_s = \mathrm{id}$, order $1$) on any mixed Hodge structure. -/
@[expose] noncomputable def trivial (mhs : MixedHodgeStructure hℚ hℂ) : MonodromicMHS hℚ hℂ where
  mhs := mhs; monodromy := MixedHodgeStructure.Hom.id mhs; order := 1; order_pos := Nat.one_pos
  monodromy_pow_eq_one := by rw [MixedHodgeStructure.Hom.id_toRatLinearMap, pow_one]; rfl

@[simp] theorem trivial_mhs (mhs : MixedHodgeStructure hℚ hℂ) : (trivial mhs).mhs = mhs := rfl

@[simp] theorem trivial_monodromy (mhs : MixedHodgeStructure hℚ hℂ) :
    (trivial mhs).monodromy = MixedHodgeStructure.Hom.id mhs := rfl

@[simp] theorem trivial_order (mhs : MixedHodgeStructure hℚ hℂ) : (trivial mhs).order = 1 := rfl

/-- Negated monodromy $-T_s$ of order $2 d$. -/
@[expose] noncomputable def neg (M : MonodromicMHS hℚ hℂ) : MonodromicMHS hℚ hℂ where
  mhs := M.mhs; monodromy := -M.monodromy; order := 2 * M.order
  order_pos := Nat.mul_pos (by norm_num) M.order_pos
  monodromy_pow_eq_one := by
    rw [MixedHodgeStructure.Hom.neg_toRatLinearMap, pow_mul, neg_sq, ← pow_mul,
      mul_comm 2 M.order, pow_mul, M.monodromy_pow_eq_one, one_pow]

@[simp] theorem neg_mhs (M : MonodromicMHS hℚ hℂ) : M.neg.mhs = M.mhs := rfl

@[simp] theorem neg_monodromy (M : MonodromicMHS hℚ hℂ) : M.neg.monodromy = -M.monodromy := rfl

/-- Tate twist $M(m)$ of a monodromic mixed Hodge structure, keeping the underlying rational map
and shifting $W$ by $2m$ and $F$ by $m$. -/
@[expose] noncomputable def tateTwist (M : MonodromicMHS hℚ hℂ) (m : ℤ) :
    MonodromicMHS hℚ hℂ where
  mhs := M.mhs.tateTwist m
  monodromy :=
    { toRatLinearMap := M.monodromy.toRatLinearMap
      map_mem_WQ := fun k x hx ↦ by
        rw [MixedHodgeStructure.tateTwist_WQ] at hx ⊢
        exact M.monodromy.map_mem_WQ (k + 2 * m) x hx
      map_mem_F := fun p x hx ↦ by
        rw [MixedHodgeStructure.tateTwist_F] at hx ⊢
        exact M.monodromy.map_mem_F (p + m) x hx }
  order := M.order; order_pos := M.order_pos; monodromy_pow_eq_one := M.monodromy_pow_eq_one

@[simp] theorem tateTwist_mhs (M : MonodromicMHS hℚ hℂ) (m : ℤ) :
    (M.tateTwist m).mhs = M.mhs.tateTwist m := rfl

@[simp] theorem tateTwist_toRatLinearMap (M : MonodromicMHS hℚ hℂ) (m : ℤ) :
    (M.tateTwist m).monodromy.toRatLinearMap = M.monodromy.toRatLinearMap := rfl

@[simp] theorem tateTwist_toLinearMap (M : MonodromicMHS hℚ hℂ) (m : ℤ) :
    (M.tateTwist m).monodromy.toLinearMap = M.monodromy.toLinearMap := by
  rw [MixedHodgeStructure.Hom.toLinearMap_def, MixedHodgeStructure.Hom.toLinearMap_def,
    tateTwist_toRatLinearMap]

@[simp] theorem tateTwist_order (M : MonodromicMHS hℚ hℂ) (m : ℤ) :
    (M.tateTwist m).order = M.order := rfl

end MonodromicMHS
end InducedAutomorphisms
end MonodromicMHS

/-- Bundled monodromic mixed Hodge structure with carriers in `Type u`, built over
`TauCeti.Hodge.MixedHodgeStructureCat`. -/
structure MonodromicMHSCat where
  /-- The underlying bundled mixed Hodge structure. -/
  obj : MixedHodgeStructureCat.{u}
  /-- The monodromy endomorphism $T_s$ of `obj`. -/
  monodromy : obj ⟶ obj
  /-- A positive finite order $d$ annihilating $T_s^d - 1$. -/
  order : ℕ
  /-- Positivity of `order`. -/
  order_pos : 0 < order
  /-- Finite-order identity $T_s^d = 1$. -/
  monodromy_pow_eq_one : monodromy.toRatLinearMap ^ order = 1

namespace MonodromicMHSCat
/-- Unbundle a `MonodromicMHSCat` object to `MonodromicMHS`. -/
noncomputable def toMonodromicMHS (M : MonodromicMHSCat.{u}) :
    MonodromicMHS M.obj.isBaseChangeRat M.obj.isBaseChangeComplex where
  mhs := M.obj.hs; monodromy := M.monodromy; order := M.order
  order_pos := M.order_pos; monodromy_pow_eq_one := M.monodromy_pow_eq_one

/-- Bundle a `MonodromicMHS` with carriers in `Type u` as a `MonodromicMHSCat`. -/
noncomputable def of {Vℤ Vℚ Vℂ : Type u} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
    [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ} (M : MonodromicMHS hℚ hℂ) :
    MonodromicMHSCat.{u} where
  obj := MixedHodgeStructureCat.of hℚ hℂ M.mhs; monodromy := M.monodromy; order := M.order
  order_pos := M.order_pos; monodromy_pow_eq_one := M.monodromy_pow_eq_one
end MonodromicMHSCat

/-! ### 3. Spectral Eigenvalues, Semisimplicity, and Deligne–Graded Equivalence -/

section SpectralTheory

/-- The unit-modulus eigenvalue $e^{2\pi i \alpha} \in \mathbb{C}$ attached to $\alpha \in
\mathbb{Q}$ in Steenbrink–Némethi spectrum conventions. -/
noncomputable def spectralEigenvalue (α : ℚ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))

@[simp] theorem spectralEigenvalue_zero : spectralEigenvalue 0 = 1 := by simp [spectralEigenvalue]

theorem spectralEigenvalue_add (α β : ℚ) :
    spectralEigenvalue (α + β) = spectralEigenvalue α * spectralEigenvalue β := by
  simp only [spectralEigenvalue, Rat.cast_add, mul_add, Complex.exp_add]

@[simp] theorem spectralEigenvalue_add_int (α : ℚ) (k : ℤ) :
    spectralEigenvalue (α + k) = spectralEigenvalue α := by
  rw [spectralEigenvalue_add]; simp only [spectralEigenvalue, Rat.cast_intCast]
  rw [show 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp] theorem spectralEigenvalue_int (k : ℤ) : spectralEigenvalue k = 1 := by
  simpa using spectralEigenvalue_add_int 0 k

theorem spectralEigenvalue_neg (α : ℚ) :
    spectralEigenvalue (-α) = (spectralEigenvalue α)⁻¹ := by
  simp only [spectralEigenvalue, Rat.cast_neg, mul_neg, Complex.exp_neg]

theorem spectralEigenvalue_conj (α : ℚ) :
    starRingEnd ℂ (spectralEigenvalue α) = spectralEigenvalue (-α) := by
  rw [spectralEigenvalue, spectralEigenvalue, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_ratCast, Rat.cast_neg,
    mul_neg]
  ring

theorem spectralEigenvalue_pow_nat (α : ℚ) (n : ℕ) :
    spectralEigenvalue α ^ n = spectralEigenvalue ((n : ℚ) * α) := by
  rw [spectralEigenvalue, spectralEigenvalue, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `spectralEigenvalue α` is a `d`-th root of unity if and only if `(d : ℚ) * α` is an
integer. -/
theorem spectralEigenvalue_pow_eq_one_iff {d : ℕ} (_hd : 0 < d) (α : ℚ) :
    spectralEigenvalue α ^ d = 1 ↔ ∃ k : ℤ, (d : ℚ) * α = k := by
  rw [spectralEigenvalue_pow_nat, spectralEigenvalue, ← Complex.exp_zero,
    Complex.exp_eq_exp_iff_exists_int]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, Rat.cast_injective (α := ℂ) (mul_left_cancel₀ h2pi ?_)⟩
    calc 2 * Real.pi * Complex.I * (((d : ℚ) * α : ℚ) : ℂ) = 0 + k * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) := by ring
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    rw [show (((d : ℚ) * α : ℚ) : ℂ) = (k : ℂ) by rw [hk, Rat.cast_intCast]]; ring

/-- Two rational exponents give the same `spectralEigenvalue` iff they differ by an integer. -/
theorem spectralEigenvalue_eq_iff (α β : ℚ) :
    spectralEigenvalue α = spectralEigenvalue β ↔ ∃ k : ℤ, α = β + k := by
  have hne : spectralEigenvalue β ≠ 0 := Complex.exp_ne_zero _
  have h1 : spectralEigenvalue α = spectralEigenvalue β ↔ spectralEigenvalue (α - β) = 1 := by
    rw [sub_eq_add_neg, spectralEigenvalue_add, spectralEigenvalue_neg, ← div_eq_mul_inv,
      div_eq_one_iff_eq hne]
  rw [h1]
  have hpow := spectralEigenvalue_pow_eq_one_iff (d := 1) Nat.one_pos (α - β)
  simp only [pow_one, Nat.cast_one, one_mul] at hpow
  rw [hpow]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- On each unit half-open interval `[p, p + 1)`, `spectralEigenvalue` is injective. -/
theorem spectralEigenvalue_injOn_Ico (p : ℤ) :
    Set.InjOn spectralEigenvalue (Set.Ico (p : ℚ) (p + 1)) := by
  intro α hα β hβ heq; obtain ⟨k, hk⟩ := (spectralEigenvalue_eq_iff α β).mp heq
  have hk1 : k < 1 := by exact_mod_cast (by linarith [hα.1, hα.2, hβ.1, hβ.2] : (k : ℚ) < 1)
  have hk2 : -1 < k := by exact_mod_cast (by linarith [hα.1, hα.2, hβ.1, hβ.2] : (-1 : ℚ) < k)
  rw [hk, show k = 0 by omega, Int.cast_zero, add_zero]

/-- Every complex `d`-th root of unity (`0 < d`) is `spectralEigenvalue ((k : ℚ) / d)` for a
`k < d`. -/
theorem exists_nat_lt_spectralEigenvalue_eq_of_pow_eq_one {d : ℕ} (hd : 0 < d) {μ : ℂ}
    (hμ : μ ^ d = 1) : ∃ k : ℕ, k < d ∧ μ = spectralEigenvalue ((k : ℚ) / d) := by
  have hne : μ ≠ 0 := by rintro rfl; rw [zero_pow hd.ne'] at hμ; exact zero_ne_one hμ
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (by rw [Complex.exp_nat_mul, Complex.exp_log hne, hμ, Complex.exp_zero] :
      Complex.exp ((d : ℂ) * Complex.log μ) = Complex.exp 0)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hμeq : μ = spectralEigenvalue ((m : ℚ) / d) := by
    rw [spectralEigenvalue, ← Complex.exp_log hne]; congr 1; apply mul_left_cancel₀ hdC; push_cast
    calc (d : ℂ) * Complex.log μ = 0 + (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      _ = (d : ℂ) * (2 * Real.pi * Complex.I * ((m : ℂ) / (d : ℂ))) := by field_simp [hdC]; ring
  have hdZ : (0 : ℤ) < d := Int.natCast_pos.mpr hd
  have hmod_nonneg : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m hdZ.ne'
  have hmod_lt : m % (d : ℤ) < d := Int.emod_lt_of_pos m hdZ
  refine ⟨(m % (d : ℤ)).toNat, by omega, ?_⟩; rw [hμeq]
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hid : (m : ℚ) = (d : ℚ) * (m / (d : ℤ) : ℤ) + ((m % (d : ℤ)).toNat : ℚ) := by
    exact_mod_cast show m = (d : ℤ) * (m / (d : ℤ)) + ((m % (d : ℤ)).toNat : ℤ) by
      rw [Int.toNat_of_nonneg hmod_nonneg]; exact (Int.mul_ediv_add_emod m d).symm
  rw [show (m : ℚ) / d = ((m % (d : ℤ)).toNat : ℚ) / d + (m / (d : ℤ) : ℤ) by
      rw [hid]; field_simp [hdQ]; ring, spectralEigenvalue_add_int]

private theorem isSemisimple_of_pow_eq_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Module.End ℂ W) {d : ℕ} (hd : 0 < d) (hT : T ^ d = 1) : T.IsSemisimple := by
  have hsep : (Polynomial.X ^ d - 1 : Polynomial ℂ).Separable := by
    simpa using Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hd.ne') one_ne_zero
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree (by simp [hT])

private theorem pow_eq_one_of_eigenspace_ne_bot {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Module.End ℂ W) {d : ℕ} (hT : T ^ d = 1) {μ : ℂ} (hμ : T.eigenspace μ ≠ ⊥) :
    μ ^ d = 1 := by
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff.mpr hμ).exists_hasEigenvector
  have hpow : (T ^ d) v = μ ^ d • v := hv.pow_apply d
  rw [hT, one_apply_eq_self] at hpow
  have hzero : (1 - μ ^ d) • v = 0 := by rw [sub_smul, one_smul, ← hpow, sub_self]
  exact (smul_eq_zero.mp hzero).elim (fun h1 ↦ (sub_eq_zero.mp h1).symm) (fun h ↦ absurd h hv.2)

private theorem sum_finrank_eigenspace_eq_finrank {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (T : Module.End ℂ W) {d : ℕ} (hd : 0 < d) (hT : T ^ d = 1) (p : ℤ) :
    ∑ k ∈ Finset.range d,
        Module.finrank ℂ (T.eigenspace (spectralEigenvalue (p + (k : ℚ) / d))) =
      Module.finrank ℂ W := by
  have hint : DirectSum.IsInternal T.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.eigenspaces_iSupIndep
      (isSemisimple_of_pow_eq_one T hd hT).iSup_eigenspace_eq_top
  let roots : Finset ℂ := (Finset.range d).image fun k : ℕ ↦ spectralEigenvalue (p + (k : ℚ) / d)
  have hmem : ∀ μ : ℂ, T.eigenspace μ ≠ ⊥ → μ ∈ roots := fun μ hμ ↦ by
    obtain ⟨k, hk, rfl⟩ :=
      exists_nat_lt_spectralEigenvalue_eq_of_pow_eq_one hd (pow_eq_one_of_eigenspace_ne_bot T hT hμ)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk,
      by rw [add_comm (p : ℚ), spectralEigenvalue_add_int]⟩
  have hfin : {μ : ℂ | T.eigenspace μ ≠ ⊥}.Finite :=
    (Finset.finite_toSet roots).subset fun μ hμ ↦ Finset.mem_coe.mpr (hmem μ hμ)
  have hsum := finsum_finrank_eq_finrank_of_isInternal hint hfin
  have hsupp : Function.support (fun μ : ℂ ↦ Module.finrank ℂ (T.eigenspace μ)) ⊆ roots :=
    fun μ hμ ↦ Finset.mem_coe.mpr (hmem μ fun hbot ↦ hμ (by simp [hbot]))
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hsum
  have hinj : Set.InjOn (fun k : ℕ ↦ spectralEigenvalue (p + (k : ℚ) / d)) (Finset.range d) := by
    intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd
    have h1 : (p : ℚ) + (k₁ : ℚ) / d ∈ Set.Ico (p : ℚ) (p + 1) :=
      ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg k₁) hdQ.le),
        by gcongr; exact (div_lt_one hdQ).mpr (Nat.cast_lt.mpr hk₁)⟩
    have h2 : (p : ℚ) + (k₂ : ℚ) / d ∈ Set.Ico (p : ℚ) (p + 1) :=
      ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg k₂) hdQ.le),
        by gcongr; exact (div_lt_one hdQ).mpr (Nat.cast_lt.mpr hk₂)⟩
    exact Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hdQ.ne')
      (add_left_cancel (spectralEigenvalue_injOn_Ico p h1 h2 heq)))
  rw [← hsum, Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ hinj hk₁ hk₂ heq)]

private noncomputable def eigenspaceEquivOfConj {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (e : W₁ ≃ₗ[ℂ] W₂) (T₁ : Module.End ℂ W₁) (T₂ : Module.End ℂ W₂)
    (hcomm : ∀ x, e (T₁ x) = T₂ (e x)) (μ : ℂ) :
    Module.End.eigenspace T₁ μ ≃ₗ[ℂ] Module.End.eigenspace T₂ μ where
  toFun x := ⟨e x.1, by
    rw [Module.End.mem_eigenspace_iff, ← hcomm, Module.End.mem_eigenspace_iff.mp x.2, map_smul]⟩
  invFun y := ⟨e.symm y.1, by
    rw [Module.End.mem_eigenspace_iff]; apply e.injective
    rw [hcomm, e.apply_symm_apply, map_smul, e.apply_symm_apply]
    exact Module.End.mem_eigenspace_iff.mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (e.map_add x₁.1 x₂.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)

end SpectralTheory

/-! ### 4. Equivalence between $\mathrm{gr}_F^p V_{\mathbb{C}}$ and $\bigoplus_q I^{p,q}$ -/

section GradedDeligneBridge

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

private noncomputable def hodgeGradedFromDirectSum (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    (⨁ q : ℤ, mhs.deligneSplitting p q) →ₗ[ℂ]
      (mhs.F p ⧸ (mhs.F (p + 1)).submoduleOf (mhs.F p)) :=
  DirectSum.toModule ℂ ℤ _ fun q ↦
    ((mhs.F (p + 1)).submoduleOf (mhs.F p)).mkQ ∘ₗ
      Submodule.inclusion (mhs.deligneSplitting_le_F p q)

private theorem hodgeGradedFromDirectSum_of (mhs : MixedHodgeStructure hℚ hℂ) (p q : ℤ)
    (x : mhs.deligneSplitting p q) :
    hodgeGradedFromDirectSum mhs p (DirectSum.of (fun s ↦ ↥(mhs.deligneSplitting p s)) q x) =
      Submodule.Quotient.mk ⟨x.1, mhs.deligneSplitting_le_F p q x.2⟩ := by
  change hodgeGradedFromDirectSum mhs p
      (DirectSum.lof ℂ ℤ (fun s ↦ ↥(mhs.deligneSplitting p s)) q x) = _
  rw [hodgeGradedFromDirectSum, DirectSum.toModule_lof]; rfl

/-- Canonical `ℂ`-linear isomorphism $\bigoplus_{q \in \mathbb{Z}} I^{p, q}(H) \xrightarrow{\sim}
\mathrm{gr}_F^p V_{\mathbb{C}} = F^p / F^{p+1}$. -/
noncomputable def hodgeGradedDirectSumEquiv (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    (⨁ q : ℤ, mhs.deligneSplitting p q) ≃ₗ[ℂ]
      (mhs.F p ⧸ (mhs.F (p + 1)).submoduleOf (mhs.F p)) := by
  refine LinearEquiv.ofBijective (hodgeGradedFromDirectSum mhs p) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    let liftMap : (⨁ q : ℤ, mhs.deligneSplitting p q) →ₗ[ℂ] Vℂ :=
      DFinsupp.lsum ℂ fun q ↦ (mhs.deligneSplitting p q).subtype
    have hlsum : ∀ (q : ℤ) (x : mhs.deligneSplitting p q),
        liftMap (DirectSum.of (fun s ↦ ↥(mhs.deligneSplitting p s)) q x) = x.1 := fun q x ↦ by
      change DFinsupp.lsum ℂ (fun s ↦ (mhs.deligneSplitting p s).subtype)
        (DFinsupp.single q x) = x.1
      rw [DFinsupp.lsum_single]; rfl
    have hu_in_slice : liftMap u ∈ ⨆ q : ℤ, mhs.deligneSplitting p q := by
      clear hu; induction u using DirectSum.induction_on with
      | zero => simp
      | of q x => rw [hlsum]; exact Submodule.mem_iSup_of_mem q x.2
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    have hu_in_Fsucc : liftMap u ∈ mhs.F (p + 1) := by
      have hcomm : ∀ v : ⨁ q : ℤ, mhs.deligneSplitting p q,
          ∃ w : mhs.F p, (w : Vℂ) = liftMap v ∧
            Submodule.Quotient.mk w = hodgeGradedFromDirectSum mhs p v := fun v ↦ by
        induction v using DirectSum.induction_on with
        | zero => exact ⟨0, by simp, by simp⟩
        | of q x => exact ⟨⟨x.1, mhs.deligneSplitting_le_F p q x.2⟩,
            (hlsum q x).symm, (hodgeGradedFromDirectSum_of mhs p q x).symm⟩
        | add v₁ v₂ h₁ h₂ =>
          obtain ⟨w₁, hw₁, hq₁⟩ := h₁; obtain ⟨w₂, hw₂, hq₂⟩ := h₂
          exact ⟨w₁ + w₂, by simp [hw₁, hw₂], by simp [hq₁, hq₂]⟩
      obtain ⟨w, hw_coe, hw_mk⟩ := hcomm u
      have hw_mem := (Submodule.Quotient.mk_eq_zero _).mp (hw_mk.trans hu)
      rwa [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, hw_coe] at hw_mem
    have hdisj : Disjoint (⨆ q : ℤ, mhs.deligneSplitting p q) (mhs.F (p + 1)) := by
      let S₁ : Set (ℤ × ℤ) := {rs | rs.1 = p}; let S₂ : Set (ℤ × ℤ) := {rs | p + 1 ≤ rs.1}
      have hdisj_set : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun rs h1 h2 ↦ by
        simp only [S₁, S₂, Set.mem_ofPred_eq] at h1 h2; omega
      exact Disjoint.mono (iSup_le fun q ↦ le_iSup₂_of_le (p, q) rfl (by simp))
        (by rw [mhs.F_eq_iSup_deligneSplitting (p + 1)]
            exact iSup₂_le fun rs hrs ↦ le_iSup₂_of_le rs hrs (by simp))
        (mhs.iSupIndep_deligneSplittingFamily.disjoint_biSup_biSup hdisj_set)
    have hindep : iSupIndep (fun q : ℤ ↦ mhs.deligneSplitting p q) := by
      have hcomp := mhs.iSupIndep_deligneSplittingFamily.comp (f := fun q : ℤ ↦ (p, q))
        fun _ _ h ↦ (Prod.mk.inj h).2
      simpa only [Function.comp_def, MixedHodgeStructure.deligneSplittingFamily_apply] using hcomp
    exact hindep.dfinsupp_lsum_injective (hdisj.le_bot ⟨hu_in_slice, hu_in_Fsucc⟩)
  · intro z; induction z using Submodule.Quotient.induction_on with
    | H y =>
      have hy : (y : Vℂ) ∈ ⨆ (rs : ℤ × ℤ) (_ : p ≤ rs.1), mhs.deligneSplitting rs.1 rs.2 := by
        rw [← mhs.F_eq_iSup_deligneSplitting p]; exact y.2
      have hdecomp : ⨆ (rs : ℤ × ℤ) (_ : p ≤ rs.1), mhs.deligneSplitting rs.1 rs.2 =
          (⨆ q : ℤ, mhs.deligneSplitting p q) ⊔ mhs.F (p + 1) := by
        rw [mhs.F_eq_iSup_deligneSplitting (p + 1)]
        refine le_antisymm (iSup₂_le fun rs hrs ↦ ?_)
          (sup_le (iSup_le fun q ↦ le_iSup₂_of_le (p, q) le_rfl le_rfl)
            (iSup₂_le fun rs hrs ↦ le_iSup₂_of_le rs (by omega) le_rfl))
        rcases eq_or_lt_of_le hrs with heq | hlt
        · exact le_sup_of_le_left (le_iSup_of_le rs.2 (by rw [← heq]))
        · exact le_sup_of_le_right (le_iSup₂_of_le rs (by omega) le_rfl)
      rw [hdecomp, Submodule.mem_sup] at hy
      obtain ⟨a, ha, b, hb, hab⟩ := hy
      have ha_range : ∀ v ∈ ⨆ q : ℤ, mhs.deligneSplitting p q,
          ∃ u : ⨁ q : ℤ, mhs.deligneSplitting p q, ∃ hv : v ∈ mhs.F p,
            hodgeGradedFromDirectSum mhs p u = Submodule.Quotient.mk ⟨v, hv⟩ := fun v hv ↦ by
        refine Submodule.iSup_induction (p := fun q ↦ mhs.deligneSplitting p q)
          (motive := fun v ↦ ∃ u, ∃ hv : v ∈ mhs.F p,
            hodgeGradedFromDirectSum mhs p u = Submodule.Quotient.mk ⟨v, hv⟩)
          hv ?_ ?_ ?_
        · intro q x hx
          exact ⟨DirectSum.of (fun s ↦ ↥(mhs.deligneSplitting p s)) q ⟨x, hx⟩,
            mhs.deligneSplitting_le_F p q hx, hodgeGradedFromDirectSum_of mhs p q ⟨x, hx⟩⟩
        · exact ⟨0, (mhs.F p).zero_mem, rfl⟩
        · rintro v₁ v₂ ⟨u₁, hv₁, hq₁⟩ ⟨u₂, hv₂, hq₂⟩
          exact ⟨u₁ + u₂, (mhs.F p).add_mem hv₁ hv₂,
            by rw [map_add, hq₁, hq₂, ← Submodule.Quotient.mk_add]; rfl⟩
      obtain ⟨u, haF, hu⟩ := ha_range a ha
      refine ⟨u, ?_⟩; rw [hu, Submodule.Quotient.eq]
      have hdiff : (⟨a, haF⟩ : mhs.F p) - y =
          ⟨-b, (mhs.F p).neg_mem (mhs.F_antitone (by omega) hb)⟩ := by ext; simp [← hab]
      rw [hdiff, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype]
      exact (mhs.F (p + 1)).neg_mem hb

@[simp] theorem hodgeGradedDirectSumEquiv_lof (mhs : MixedHodgeStructure hℚ hℂ) (p q : ℤ)
    (x : mhs.deligneSplitting p q) :
    hodgeGradedDirectSumEquiv mhs p
        (DirectSum.lof ℂ ℤ (fun s ↦ mhs.deligneSplitting p s) q x) =
      Submodule.Quotient.mk ⟨x.1, mhs.deligneSplitting_le_F p q x.2⟩ := by
  change hodgeGradedFromDirectSum mhs p (DirectSum.of _ q x) = _
  exact hodgeGradedFromDirectSum_of mhs p q x

/-- `hodgeGradedDirectSumEquiv` intertwines `DirectSum.lmap (deligneSplittingAut p)` with
`hodgeGradedAut p`. -/
theorem hodgeGradedDirectSumEquiv_lmap (M : MonodromicMHS hℚ hℂ) (p : ℤ)
    (u : ⨁ q : ℤ, M.mhs.deligneSplitting p q) :
    hodgeGradedDirectSumEquiv M.mhs p
        (DirectSum.lmap (fun q ↦ (M.deligneSplittingAut p q).toLinearMap) u) =
      M.hodgeGradedAut p (hodgeGradedDirectSumEquiv M.mhs p u) := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | of q x =>
    have hof : DirectSum.of (fun s ↦ ↥(M.mhs.deligneSplitting p s)) q x =
        DirectSum.lof ℂ ℤ (fun s ↦ M.mhs.deligneSplitting p s) q x := rfl
    rw [hof, DirectSum.lmap_lof, hodgeGradedDirectSumEquiv_lof, hodgeGradedDirectSumEquiv_lof,
      MonodromicMHS.hodgeGradedAut_mk]
    congr 1
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]

end GradedDeligneBridge

/-! ### 5. Spectral Multiplicities, Finite Support, and Steenbrink's Hodge Spectrum -/

namespace MonodromicMHS
section Spectrum

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable (M : MonodromicMHS hℚ hℂ)

/-- The **spectral multiplicity** $m_\alpha(H, T_s) := \dim_{\mathbb{C}}
\bigl(\mathrm{gr}_F^{\lfloor \alpha \rfloor} V_{\mathbb{C}}\bigr)_{e^{2\pi i \alpha}}$ at
exponent $\alpha \in \mathbb{Q}$. -/
noncomputable def spectralMult (α : ℚ) : ℕ :=
  Module.finrank ℂ
    (Module.End.eigenspace (M.hodgeGradedAut ⌊α⌋).toLinearMap (spectralEigenvalue α))

/-- The **bidegree spectral multiplicity** $h^{p, q}_\lambda(H, T_s) := \dim_{\mathbb{C}}
(I^{p, q})_{\lambda}$ at bidegree `(p, q)` and eigenvalue `λ : ℂ`. -/
noncomputable def bidegreeSpectralMult (p q : ℤ) (μ : ℂ) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (M.deligneSplittingAut p q).toLinearMap μ)

/-- Equivalence between `M.bidegreeSpectralMult p q μ` and the `μ`-eigenspace dimension on the
`(p, q)` Hodge component of `gr^W_{p+q}`. -/
theorem bidegreeSpectralMult_eq_gradedPiece (p q : ℤ) (μ : ℂ) :
    M.bidegreeSpectralMult p q μ =
      Module.finrank ℂ (Module.End.eigenspace (M.gradedPieceAut (p + q) p).toLinearMap μ) :=
  (eigenspaceEquivOfConj (M.mhs.deligneSplittingGradedEquiv p q)
    (M.deligneSplittingAut p q).toLinearMap (M.gradedPieceAut (p + q) p).toLinearMap
    (M.deligneSplittingGradedEquiv_deligneSplittingAut p q) μ).finrank_eq

private theorem finiteDimensional_complex_of_rat (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    [FiniteDimensional ℚ Vℚ] : FiniteDimensional ℂ Vℂ :=
  Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)

/-- On `[FiniteDimensional ℚ Vℚ]`, the `μ`-eigenspace dimension on $\mathrm{gr}_F^p V_{\mathbb{C}}$
equals $\sum_{q \in \mathbb{Z}} h^{p, q}_\mu$. -/
theorem finrank_eigenspace_hodgeGradedAut_eq_finsum [FiniteDimensional ℚ Vℚ] (p : ℤ) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (M.hodgeGradedAut p).toLinearMap μ) =
      ∑ᶠ q : ℤ, M.bidegreeSpectralMult p q μ := by
  classical
  have := finiteDimensional_complex_of_rat hℚ hℂ
  let T : ∀ q : ℤ, Module.End ℂ (M.mhs.deligneSplitting p q) :=
    fun q ↦ (M.deligneSplittingAut p q).toLinearMap
  have hE1 := eigenspaceEquivOfConj (hodgeGradedDirectSumEquiv M.mhs p) (DirectSum.lmap T)
    (M.hodgeGradedAut p).toLinearMap (hodgeGradedDirectSumEquiv_lmap M p) μ
  have hfin_eig : {q : ℤ | Module.End.eigenspace (T q) μ ≠ ⊥}.Finite := by
    refine (M.mhs.finite_setOf_hodgeNumber_ne_zero.preimage (f := fun q : ℤ ↦ (p, q))
      (fun q₁ _ q₂ _ h ↦ (Prod.mk.inj h).2)).subset fun q hq ↦ ?_
    rw [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, M.mhs.hodgeNumber_eq_zero_iff]
    intro hbot; apply hq; rw [eq_bot_iff]; intro x _
    have : Subsingleton (M.mhs.deligneSplitting p q) := Submodule.subsingleton_iff_eq_bot.mpr hbot
    exact Subsingleton.elim _ _
  let incl : (⨁ q : hfin_eig.toFinset, Module.End.eigenspace (T q.1) μ) →ₗ[ℂ]
      Module.End.eigenspace (DirectSum.lmap T) μ :=
    DirectSum.toModule ℂ hfin_eig.toFinset _ fun q ↦
      { toFun := fun x ↦ ⟨DirectSum.lof ℂ ℤ (fun i ↦ ↥(M.mhs.deligneSplitting p i)) q.1 x.1, by
          rw [Module.End.mem_eigenspace_iff, DirectSum.lmap_lof,
            Module.End.mem_eigenspace_iff.mp x.2, map_smul]⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hincl_lof : ∀ (q : hfin_eig.toFinset) (y : Module.End.eigenspace (T q.1) μ),
      (incl (DirectSum.lof ℂ hfin_eig.toFinset _ q y)).1 =
        DirectSum.lof ℂ ℤ (fun i ↦ ↥(M.mhs.deligneSplitting p i)) q.1 y.1 :=
    fun q y ↦ by simp [incl]
  have hincl_bij : Function.Bijective incl := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
      have hincl_q : ∀ v : ⨁ q : hfin_eig.toFinset, Module.End.eigenspace (T q.1) μ,
          ∀ q : hfin_eig.toFinset, ((incl v).1 q.1 : M.mhs.deligneSplitting p q.1) = (v q).1 := by
        intro v q; induction v using DirectSum.induction_on with
        | zero => simp
        | of s y =>
          change ((incl (DirectSum.lof ℂ hfin_eig.toFinset _ s y)).1 q.1 : _) =
            ((DirectSum.lof ℂ hfin_eig.toFinset (fun r ↦ ↥(Module.End.eigenspace (T r.1) μ)) s y)
              q).1
          rw [hincl_lof, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
          by_cases hsq : s = q
          · subst hsq; simp
          · have hne : s.1 ≠ q.1 := fun h ↦ hsq (Subtype.ext h)
            rw [DirectSum.of_eq_of_ne (β := fun i ↦ ↥(M.mhs.deligneSplitting p i)) s.1 q.1 y.1
              (Ne.symm hne), DirectSum.of_eq_of_ne
              (β := fun r : hfin_eig.toFinset ↦ ↥(Module.End.eigenspace (T r.1) μ)) s q y
              (Ne.symm hsq)]; rfl
        | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
      rw [Submodule.mem_bot, DFinsupp.ext_iff]
      intro q; exact Subtype.ext (by simpa [hincl_q u q] using congrArg (fun z ↦ z.1 q.1) hu)
    · intro x
      have hx_eig : ∀ r : ℤ, x.1 r ∈ Module.End.eigenspace (T r) μ := fun r ↦ by
        rw [Module.End.mem_eigenspace_iff]
        have h := DFunLike.congr_fun (Module.End.mem_eigenspace_iff.mp x.2) r
        rwa [DirectSum.lmap_apply, DirectSum.smul_apply] at h
      refine ⟨∑ q : hfin_eig.toFinset,
          DirectSum.lof ℂ hfin_eig.toFinset _ q ⟨x.1 q.1, hx_eig q.1⟩, Subtype.ext ?_⟩
      rw [map_sum, Submodule.coe_sum]; ext r; rw [DirectSum.sum_apply]
      by_cases hr : r ∈ hfin_eig.toFinset
      · rw [Finset.sum_eq_single ⟨r, hr⟩ _ (by simp)]
        · rw [hincl_lof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · intro q _ hq; have hne : q.1 ≠ r := fun h ↦ hq (Subtype.ext h)
          rw [hincl_lof, DirectSum.lof_eq_of]
          exact DirectSum.of_eq_of_ne (β := fun i ↦ ↥(M.mhs.deligneSplitting p i)) q.1 r
            (x.1 q.1) (Ne.symm hne)
      · have hbot : Module.End.eigenspace (T r) μ = ⊥ := by
          by_contra hne; exact hr (hfin_eig.mem_toFinset.mpr hne)
        have hxr : x.1 r = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hx_eig r)
        rw [hxr, Finset.sum_eq_zero]
        intro q _; have hne : q.1 ≠ r := fun h ↦ hr (h ▸ q.2)
        rw [hincl_lof, DirectSum.lof_eq_of]
        exact DirectSum.of_eq_of_ne (β := fun i ↦ ↥(M.mhs.deligneSplitting p i)) q.1 r
          (x.1 q.1) (Ne.symm hne)
  have hE2 := (LinearEquiv.ofBijective incl hincl_bij).symm
  rw [← hE1.finrank_eq, hE2.finrank_eq, Module.finrank_directSum]
  trans ∑ q ∈ hfin_eig.toFinset, Module.finrank ℂ ↥((T q).eigenspace μ)
  · exact Finset.sum_coe_sort hfin_eig.toFinset (fun q ↦ Module.finrank ℂ ↥((T q).eigenspace μ))
  · symm; refine finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_
    rw [Function.mem_support, bidegreeSpectralMult] at hq
    rw [Finset.mem_coe, hfin_eig.mem_toFinset]; exact fun hbot ↦ hq (by rw [hbot, finrank_bot])

/-- `M.spectralMult α` equals the sum over `q : ℤ` of the `exp(2πiα)`-eigenspace dimensions on
Deligne's bigrading pieces `I^{⌊α⌋, q}`. -/
theorem spectralMult_eq_finsum_bidegreeSpectralMult [FiniteDimensional ℚ Vℚ] (α : ℚ) :
    M.spectralMult α = ∑ᶠ q : ℤ, M.bidegreeSpectralMult ⌊α⌋ q (spectralEigenvalue α) :=
  M.finrank_eigenspace_hodgeGradedAut_eq_finsum ⌊α⌋ (spectralEigenvalue α)

private theorem subsingleton_hodgeGraded_of_F_eq_top {a p : ℤ} (ha : M.mhs.F a = ⊤)
    (hpa : p < a) : Subsingleton (M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr ?_)
  have h1 : M.mhs.F (p + 1) = ⊤ := top_unique (ha ▸ M.mhs.F_antitone (by omega))
  rw [h1]; exact le_top

private theorem subsingleton_hodgeGraded_of_F_eq_bot {b p : ℤ} (hb : M.mhs.F b = ⊥)
    (hbp : b ≤ p) : Subsingleton (M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr ?_)
  have hp : M.mhs.F p = ⊥ := bot_unique (hb ▸ M.mhs.F_antitone hbp)
  rw [hp]; exact bot_le

/-- Only finitely many rational exponents $\alpha \in \mathbb{Q}$ have nonzero spectral
multiplicity. -/
theorem finite_setOf_spectralMult_ne_zero : {α : ℚ | M.spectralMult α ≠ 0}.Finite := by
  obtain ⟨a, ha⟩ := M.mhs.F_top; obtain ⟨b, hb⟩ := M.mhs.F_bot
  let S : Finset ℤ := Finset.Ico (a * M.order) (b * M.order)
  refine ((S.image fun k : ℤ ↦ (k : ℚ) / M.order).finite_toSet).subset fun α hα ↦ ?_
  rw [Set.mem_ofPred_eq, ne_eq, spectralMult] at hα
  have hne_eig :
      Module.End.eigenspace (M.hodgeGradedAut ⌊α⌋).toLinearMap (spectralEigenvalue α) ≠ ⊥ :=
    fun hbot ↦ hα (by rw [hbot, finrank_bot])
  obtain ⟨k, hk⟩ := (spectralEigenvalue_pow_eq_one_iff M.order_pos α).mp
    (pow_eq_one_of_eigenspace_ne_bot _ (M.hodgeGradedAut_pow_eq_one ⌊α⌋) hne_eig)
  have ha_le : a ≤ ⌊α⌋ := by
    by_contra hlt; have := M.subsingleton_hodgeGraded_of_F_eq_top ha (not_le.mp hlt)
    exact hα Module.finrank_zero_of_subsingleton
  have hlt_b : ⌊α⌋ < b := by
    by_contra hle; have := M.subsingleton_hodgeGraded_of_F_eq_bot hb (not_lt.mp hle)
    exact hα Module.finrank_zero_of_subsingleton
  have hα_ge : (a : ℚ) ≤ α := (Int.cast_le.mpr ha_le).trans (Int.floor_le α)
  have hα_lt : α < (b : ℚ) :=
    (Int.lt_floor_add_one α).trans_le (by exact_mod_cast (by omega : ⌊α⌋ + 1 ≤ b))
  have hdQ : (0 : ℚ) < M.order := Nat.cast_pos.mpr M.order_pos
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨
    by exact_mod_cast (show (a : ℚ) * M.order ≤ k by rw [← hk]; nlinarith),
    by exact_mod_cast (show (k : ℚ) < b * M.order by rw [← hk]; nlinarith)⟩,
    by field_simp [hdQ.ne']; linarith⟩)

/-- Finite active spectral support $\{\alpha \in \mathbb{Q} \mid m_\alpha(H, T_s) \neq 0\}$. -/
noncomputable def spectralSupport : Finset ℚ := M.finite_setOf_spectralMult_ne_zero.toFinset

@[simp, grind =] theorem mem_spectralSupport_iff {α : ℚ} :
    α ∈ M.spectralSupport ↔ M.spectralMult α ≠ 0 := by simp [spectralSupport]

theorem notMem_spectralSupport_iff {α : ℚ} : α ∉ M.spectralSupport ↔ M.spectralMult α = 0 := by
  rw [mem_spectralSupport_iff, not_ne_iff]

/-- **Steenbrink's Hodge spectrum** $\mathrm{Sp}(H, T_s; t) = \sum_{\alpha \in \mathbb{Q}}
m_\alpha(H, T_s)\, t^\alpha \in \mathbb{Z}[\mathbb{Q}]$. -/
noncomputable def hodgeSpectrum : AddMonoidAlgebra ℤ ℚ :=
  ∑ α ∈ M.spectralSupport, AddMonoidAlgebra.single α (M.spectralMult α : ℤ)

@[simp, grind =]
theorem hodgeSpectrum_coeff (α : ℚ) : M.hodgeSpectrum.coeff α = (M.spectralMult α : ℤ) := by
  rw [hodgeSpectrum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hα : α ∈ M.spectralSupport
  · rw [Finset.sum_eq_single α _ (fun hnot ↦ absurd hα hnot)]
    · simp
    · intro β _ hβ; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hβ)]
  · rw [Finset.sum_eq_zero]
    · rw [M.notMem_spectralSupport_iff.mp hα, Nat.cast_zero]
    · intro β hβ; simp [show β ≠ α from fun heq ↦ hα (heq ▸ hβ)]

@[simp] theorem support_coeff_hodgeSpectrum :
    M.hodgeSpectrum.coeff.support = M.spectralSupport := by ext α; simp [Finsupp.mem_support_iff]

end Spectrum
end MonodromicMHS

/-! ### 6. Alternating Euler Spectrum and Milnor Pair Spectrum -/

section EulerSpectrum

/-- Alternating Euler-characteristic Hodge spectrum $\sum_{k \in s} (-1)^k \mathrm{Sp}(M_k; t)
\in \mathbb{Z}[\mathbb{Q}]$ of a finitely indexed family of monodromic mixed Hodge structures. -/
noncomputable def eulerHodgeSpectrum (s : Finset ℤ) (M : ℤ → MonodromicMHSCat.{u}) :
    AddMonoidAlgebra ℤ ℚ :=
  ∑ k ∈ s, (k.negOnePow : ℤ) • (M k).toMonodromicMHS.hodgeSpectrum

section ReducedMilnor
variable {Vℤ₀ Vℚ₀ Vℂ₀ : Type u} {Vℤ₁ Vℚ₁ Vℂ₁ : Type v}
variable [AddCommGroup Vℤ₀] [AddCommGroup Vℚ₀] [Module ℚ Vℚ₀] [AddCommGroup Vℂ₀] [Module ℂ Vℂ₀]
variable [AddCommGroup Vℤ₁] [AddCommGroup Vℚ₁] [Module ℚ Vℚ₁] [AddCommGroup Vℂ₁] [Module ℂ Vℂ₁]
variable {ιℚ₀ : Vℤ₀ →ₗ[ℤ] Vℚ₀} {ιℂ₀ : Vℤ₀ →ₗ[ℤ] Vℂ₀} {ιℚ₁ : Vℤ₁ →ₗ[ℤ] Vℚ₁} {ιℂ₁ : Vℤ₁ →ₗ[ℤ] Vℂ₁}
variable {hℚ₀ : IsBaseChange ℚ ιℚ₀} {hℂ₀ : IsBaseChange ℂ ιℂ₀} {hℚ₁ : IsBaseChange ℚ ιℚ₁}
variable {hℂ₁ : IsBaseChange ℂ ιℂ₁}

/-- Reduced Milnor-fiber Hodge spectrum $\mathrm{Sp}(M_1) - \mathrm{Sp}(M_0)$ (matching
$\mathrm{Sp}(f, t) = \mathrm{Sp}(H^1) - \mathrm{Sp}(H^0)$ for isolated surface singularities). -/
noncomputable def reducedMilnorSpectrum
    (M₀ : MonodromicMHS hℚ₀ hℂ₀) (M₁ : MonodromicMHS hℚ₁ hℂ₁) : AddMonoidAlgebra ℤ ℚ :=
  M₁.hodgeSpectrum - M₀.hodgeSpectrum
end ReducedMilnor

/-- For a two-term family supported on `{0, 1}`, `eulerHodgeSpectrum {0, 1} M` equals
$\mathrm{Sp}(M_0) - \mathrm{Sp}(M_1) = -\mathrm{Sp}_{\mathrm{red}}(M_0, M_1)$. -/
theorem eulerHodgeSpectrum_zero_one (M : ℤ → MonodromicMHSCat.{u}) :
    eulerHodgeSpectrum {0, 1} M =
      -reducedMilnorSpectrum (M 0).toMonodromicMHS (M 1).toMonodromicMHS := by
  rw [eulerHodgeSpectrum, Finset.sum_pair (by omega : (0 : ℤ) ≠ 1), Int.negOnePow_zero,
    Int.negOnePow_one, Units.val_one, Units.val_neg, Units.val_one, one_smul, neg_one_smul,
    reducedMilnorSpectrum]
  abel

end EulerSpectrum

/-! ### 7. standard Lean axioms Spectrum Theorems and Concrete Non-Vacuity Witnesses -/

namespace MonodromicMHS
section Theorems

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable (M : MonodromicMHS hℚ hℂ)

/-- Summing spectral multiplicities over $\alpha$ with $\lfloor \alpha \rfloor = p$ recovers the
complex dimension of $\mathrm{gr}_F^p V_{\mathbb{C}}$. -/
theorem sum_spectralSupport_floor_eq_finrank [FiniteDimensional ℚ Vℚ] (p : ℤ) :
    ∑ α ∈ M.spectralSupport with ⌊α⌋ = p, M.spectralMult α =
      Module.finrank ℂ (M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) := by
  have := finiteDimensional_complex_of_rat hℚ hℂ
  rw [← sum_finrank_eigenspace_eq_finrank (M.hodgeGradedAut p).toLinearMap
    M.order_pos (M.hodgeGradedAut_pow_eq_one p) p]
  let f : ℕ → ℚ := fun k ↦ (p : ℚ) + (k : ℚ) / M.order
  let S_p : Finset ℚ := (Finset.range M.order).image f
  have hdQ : (0 : ℚ) < M.order := Nat.cast_pos.mpr M.order_pos
  have hf_floor : ∀ k ∈ Finset.range M.order, ⌊f k⌋ = p := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    exact Int.floor_eq_iff.mpr ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg k) hdQ.le),
      by have hlt : (k : ℚ) / M.order < 1 := (div_lt_one hdQ).mpr (Nat.cast_lt.mpr hk); linarith⟩
  have hf_inj : Set.InjOn f (Finset.range M.order) := fun k₁ _ k₂ _ heq ↦
    Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hdQ.ne') (add_left_cancel heq))
  have hsub : M.spectralSupport.filter (⌊·⌋ = p) ⊆ S_p := by
    intro α hα; rw [Finset.mem_filter, M.mem_spectralSupport_iff, spectralMult] at hα
    have hne : Module.End.eigenspace (M.hodgeGradedAut ⌊α⌋).toLinearMap
        (spectralEigenvalue α) ≠ ⊥ := fun hbot ↦ hα.1 (by rw [hbot, finrank_bot])
    obtain ⟨m, hm⟩ := (spectralEigenvalue_pow_eq_one_iff M.order_pos α).mp
      (pow_eq_one_of_eigenspace_ne_bot _ (M.hodgeGradedAut_pow_eq_one ⌊α⌋) hne)
    have hfloor_le : (p : ℚ) ≤ α := by rw [← hα.2]; exact Int.floor_le α
    have hlt_succ : α < (p : ℚ) + 1 := by
      have := Int.lt_floor_add_one α; rw [hα.2] at this; exact this
    have hk_eq : (α - (p : ℚ)) * M.order = ((m - p * (M.order : ℤ) : ℤ) : ℚ) := by
      push_cast; linarith
    have hk_nonneg : 0 ≤ m - p * (M.order : ℤ) := by
      exact_mod_cast (show (0 : ℚ) ≤ ((m - p * (M.order : ℤ) : ℤ) : ℚ) by
        rw [← hk_eq]; exact mul_nonneg (sub_nonneg.mpr hfloor_le) hdQ.le)
    have hk_lt : m - p * (M.order : ℤ) < M.order := by
      exact_mod_cast (show ((m - p * (M.order : ℤ) : ℤ) : ℚ) < M.order by
        rw [← hk_eq]; exact mul_lt_of_lt_one_left hdQ (by linarith))
    refine Finset.mem_image.mpr ⟨(m - p * (M.order : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    have hcast : ((m - p * (M.order : ℤ)).toNat : ℚ) = ((m - p * (M.order : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hk_nonneg
    dsimp only [f]; rw [hcast, ← hk_eq]; field_simp [hdQ.ne']; ring
  have hzero : ∀ α ∈ S_p, α ∉ M.spectralSupport.filter (⌊·⌋ = p) → M.spectralMult α = 0 := by
    intro α hα hnot; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hα
    rw [Finset.mem_filter, M.mem_spectralSupport_iff, not_and] at hnot
    exact not_not.mp (fun hne ↦ hnot hne (hf_floor k hk))
  rw [Finset.sum_subset hsub hzero, Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ hf_inj hk₁ hk₂ heq)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [spectralMult, hf_floor k hk]

/-- The dimension of $\mathrm{gr}_F^p V_{\mathbb{C}}$ equals $\sum_{q \in \mathbb{Z}}
h^{p, q}(H)$. -/
theorem finrank_hodgeGraded_eq_finsum_hodgeNumber [FiniteDimensional ℚ Vℚ]
    (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    Module.finrank ℂ (mhs.F p ⧸ (mhs.F (p + 1)).submoduleOf (mhs.F p)) =
      ∑ᶠ q : ℤ, mhs.hodgeNumber p q := by
  have htriv := (trivial mhs).finrank_eigenspace_hodgeGradedAut_eq_finsum p 1
  have htop : Module.End.eigenspace ((trivial mhs).hodgeGradedAut p).toLinearMap 1 = ⊤ := by
    rw [eq_top_iff]; rintro z _; refine Submodule.Quotient.induction_on _ z fun x ↦ ?_
    rw [Module.End.mem_eigenspace_iff, one_smul]
    simp only [LinearEquiv.coe_toLinearMap, hodgeGradedAut_mk]; congr 1; exact Subtype.ext (by simp)
  rw [htop, finrank_top] at htriv
  change Module.finrank ℂ (mhs.F p ⧸ (mhs.F (p + 1)).submoduleOf (mhs.F p)) = _ at htriv
  rw [htriv]; refine finsum_congr fun q ↦ ?_
  have htop_q :
      Module.End.eigenspace ((trivial mhs).deligneSplittingAut p q).toLinearMap 1 = ⊤ := by
    rw [eq_top_iff]; rintro x _; rw [Module.End.mem_eigenspace_iff, one_smul]
    exact Subtype.ext (MixedHodgeStructure.Hom.id_apply x.1)
  rw [bidegreeSpectralMult, htop_q, finrank_top, trivial_mhs, mhs.finrank_deligneSplitting p q]

/-- **Total rank theorem**: the augmentation of Steenbrink's Hodge spectrum equals
`Module.finrank ℚ Vℚ`. -/
@[simp] theorem spectrumAugmentation_hodgeSpectrum [FiniteDimensional ℚ Vℚ] :
    spectrumAugmentation M.hodgeSpectrum = Module.finrank ℚ Vℚ := by
  classical
  rw [hodgeSpectrum, spectrumAugmentation_sum]; simp only [spectrumAugmentation_single]
  let Pset : Finset ℤ := M.spectralSupport.image Int.floor ∪ M.mhs.hodgeSupport.image Prod.fst
  have hpart : ∑ α ∈ M.spectralSupport, (M.spectralMult α : ℤ) =
      ∑ p ∈ Pset, ∑ α ∈ M.spectralSupport with ⌊α⌋ = p, (M.spectralMult α : ℤ) :=
    (Finset.sum_fiberwise_of_maps_to (fun α hα ↦ Finset.mem_union_left _
      (Finset.mem_image_of_mem Int.floor hα)) _).symm
  have hterm : ∀ p ∈ Pset,
      ∑ α ∈ M.spectralSupport with ⌊α⌋ = p, (M.spectralMult α : ℤ) =
        ∑ q ∈ M.mhs.hodgeSupport.image Prod.snd, (M.mhs.hodgeNumber p q : ℤ) := by
    intro p _; norm_cast
    rw [M.sum_spectralSupport_floor_eq_finrank p, finrank_hodgeGraded_eq_finsum_hodgeNumber M.mhs p]
    refine finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_
    rw [Function.mem_support, ne_eq] at hq
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), M.mhs.mem_hodgeSupport_iff.mpr hq, rfl⟩)
  rw [hpart, Finset.sum_congr rfl hterm]; simp_rw [← Nat.cast_sum]; congr 1
  let Qset : Finset ℤ := M.mhs.hodgeSupport.image Prod.snd
  rw [← M.mhs.sum_hodgeSupport_hodgeNumber_eq_finrank_rat]
  have hprod : ∑ pq ∈ M.mhs.hodgeSupport, M.mhs.hodgeNumber pq.1 pq.2 =
      ∑ pq ∈ Pset ×ˢ Qset, M.mhs.hodgeNumber pq.1 pq.2 :=
    Finset.sum_subset (fun pq hpq ↦ Finset.mem_product.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst hpq),
        Finset.mem_image_of_mem Prod.snd hpq⟩)
      fun pq _ hpq ↦ M.mhs.notMem_hodgeSupport_iff.mp hpq
  rw [hprod, Finset.sum_product]

/-- Spectral multiplicity for trivial monodromy (`T_s = id`): supported on integers with value
$\dim_{\mathbb{C}} \mathrm{gr}_F^p V_{\mathbb{C}}$. -/
theorem trivial_spectralMult (mhs : MixedHodgeStructure hℚ hℂ) (α : ℚ) :
    (trivial mhs).spectralMult α =
      if α = (⌊α⌋ : ℚ) then
        Module.finrank ℂ (mhs.F ⌊α⌋ ⧸ (mhs.F (⌊α⌋ + 1)).submoduleOf (mhs.F ⌊α⌋))
      else 0 := by
  rw [spectralMult]
  let Q := (trivial mhs).mhs.F ⌊α⌋ ⧸
    ((trivial mhs).mhs.F (⌊α⌋ + 1)).submoduleOf ((trivial mhs).mhs.F ⌊α⌋)
  have hid : ((trivial mhs).hodgeGradedAut ⌊α⌋).toLinearMap = (1 : Module.End ℂ Q) := by
    refine LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ ?_
    change Submodule.Quotient.mk ⟨(trivial mhs).monodromy.toLinearMap x.1, _⟩ =
      Submodule.Quotient.mk x
    congr 1; exact Subtype.ext (MixedHodgeStructure.Hom.id_apply x.1)
  rw [hid]
  by_cases hint : α = (⌊α⌋ : ℚ)
  · have htop : Module.End.eigenspace (1 : Module.End ℂ Q) 1 = ⊤ := by ext x; simp
    have hsp : spectralEigenvalue α = 1 := by rw [hint, spectralEigenvalue_int]
    rw [hsp, htop, finrank_top, ite_eq_left hint]; rfl
  · have hne : spectralEigenvalue α ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := (spectralEigenvalue_eq_iff α 0).mp (by simpa using h1)
      exact hint (by rw [show α = (k : ℚ) by linarith, Int.floor_intCast])
    have hbot : Module.End.eigenspace (1 : Module.End ℂ Q) (spectralEigenvalue α) = ⊥ := by
      ext x; simp only [Module.End.mem_eigenspace_iff, one_apply_eq_self, Submodule.mem_bot]
      exact ⟨fun hx ↦ (smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hx, sub_self])).resolve_left
        (sub_ne_zero.mpr (Ne.symm hne)), fun h ↦ by subst h; simp⟩
    rw [hbot, finrank_bot, ite_eq_right hint]

/-- Hodge spectrum for trivial monodromy (`T_s = id`): supported on integers `p` with coefficient
`∑ᶠ q, mhs.hodgeNumber p q`. -/
theorem trivial_hodgeSpectrum [FiniteDimensional ℚ Vℚ] (mhs : MixedHodgeStructure hℚ hℂ) (α : ℚ) :
    (trivial mhs).hodgeSpectrum.coeff α =
      if α = (⌊α⌋ : ℚ) then ((∑ᶠ q : ℤ, mhs.hodgeNumber ⌊α⌋ q : ℕ) : ℤ) else 0 := by
  rw [hodgeSpectrum_coeff, trivial_spectralMult, finrank_hodgeGraded_eq_finsum_hodgeNumber]
  split_ifs <;> simp

/-- **Tate-twist spectral shift**: `(M.tateTwist m).spectralMult α = M.spectralMult (α + m)`. -/
theorem tateTwist_spectralMult (m : ℤ) (α : ℚ) :
    (M.tateTwist m).spectralMult α = M.spectralMult (α + m) := by
  rw [spectralMult, spectralMult, Int.floor_add_intCast, spectralEigenvalue_add_int]
  have hF : ∀ p : ℤ, (M.tateTwist m).mhs.F p = M.mhs.F (p + m) :=
    fun p ↦ by rw [tateTwist_mhs, M.mhs.tateTwist_F]
  let eF : (M.tateTwist m).mhs.F ⌊α⌋ ≃ₗ[ℂ] M.mhs.F (⌊α⌋ + m) := LinearEquiv.ofEq _ _ (hF ⌊α⌋)
  let e : ((M.tateTwist m).mhs.F ⌊α⌋ ⧸
        ((M.tateTwist m).mhs.F (⌊α⌋ + 1)).submoduleOf ((M.tateTwist m).mhs.F ⌊α⌋)) ≃ₗ[ℂ]
      (M.mhs.F (⌊α⌋ + m) ⧸ (M.mhs.F (⌊α⌋ + m + 1)).submoduleOf (M.mhs.F (⌊α⌋ + m))) :=
    Submodule.Quotient.equiv _ _ eF (by
      ext y; simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩; rwa [hF (⌊α⌋ + 1), show ⌊α⌋ + 1 + m = ⌊α⌋ + m + 1 by omega] at hx
      · intro hy; refine ⟨⟨y.1, (hF ⌊α⌋).symm ▸ y.2⟩, ?_, rfl⟩
        rwa [hF (⌊α⌋ + 1), show ⌊α⌋ + 1 + m = ⌊α⌋ + m + 1 by omega])
  refine (eigenspaceEquivOfConj e ((M.tateTwist m).hodgeGradedAut ⌊α⌋).toLinearMap
    (M.hodgeGradedAut (⌊α⌋ + m)).toLinearMap (fun z ↦ ?_) (spectralEigenvalue α)).finrank_eq
  refine Submodule.Quotient.induction_on _ z fun x ↦ ?_
  have hxmap : (M.tateTwist m).monodromy.toLinearMap x.1 = M.monodromy.toLinearMap x.1 :=
    DFunLike.congr_fun (M.tateTwist_toLinearMap m) x.1
  change Submodule.Quotient.mk (eF ⟨(M.tateTwist m).monodromy.toLinearMap x.1,
    (M.tateTwist m).monodromy.map_F_le ⌊α⌋ ⟨_, x.2, rfl⟩⟩) =
    M.hodgeGradedAut (⌊α⌋ + m) (Submodule.Quotient.mk (eF x))
  rw [hodgeGradedAut_mk]; congr 1; exact Subtype.ext hxmap

/-- **Tate-twist Hodge spectrum shift**: `Sp(M(m); t) = t^{-m} Sp(M; t)`. -/
@[simp] theorem tateTwist_hodgeSpectrum (m : ℤ) :
    (M.tateTwist m).hodgeSpectrum = shiftSpectrum (-m : ℚ) M.hodgeSpectrum := by
  ext α; rw [hodgeSpectrum_coeff, tateTwist_spectralMult, shiftSpectrum_apply, hodgeSpectrum_coeff,
    sub_neg_eq_add]

/-- Negation `-T_s` shifts fractional parts by `1 / 2 (mod 1)` within each floor interval. -/
theorem neg_spectralMult (α : ℚ) :
    M.neg.spectralMult α =
      M.spectralMult (if α - (⌊α⌋ : ℚ) < 1 / 2 then α + 1 / 2 else α - 1 / 2) := by
  let β : ℚ := if α - (⌊α⌋ : ℚ) < 1 / 2 then α + 1 / 2 else α - 1 / 2
  have hfloor : ⌊β⌋ = ⌊α⌋ := by
    have h1 : (⌊α⌋ : ℚ) ≤ α := Int.floor_le α
    have h2 : α < (⌊α⌋ : ℚ) + 1 := Int.lt_floor_add_one α
    dsimp only [β]; split_ifs <;> exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have heig : spectralEigenvalue β = -spectralEigenvalue α := by
    have hexp_half : spectralEigenvalue (1 / 2 : ℚ) = -1 := by
      rw [spectralEigenvalue, show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℚ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    dsimp only [β]; split_ifs
    · rw [spectralEigenvalue_add, hexp_half, mul_neg_one]
    · rw [sub_eq_add_neg, spectralEigenvalue_add, spectralEigenvalue_neg, hexp_half, inv_neg,
        inv_one, mul_neg_one]
  rw [spectralMult, spectralMult, hfloor, heig]
  let Q₁ := M.neg.mhs.F ⌊α⌋ ⧸ (M.neg.mhs.F (⌊α⌋ + 1)).submoduleOf (M.neg.mhs.F ⌊α⌋)
  let Q₂ := M.mhs.F ⌊α⌋ ⧸ (M.mhs.F (⌊α⌋ + 1)).submoduleOf (M.mhs.F ⌊α⌋)
  let e : Q₁ ≃ₗ[ℂ] Q₂ := LinearEquiv.refl ℂ Q₂
  have hneg : ∀ z : Q₁, e ((M.neg.hodgeGradedAut ⌊α⌋).toLinearMap z) =
      (-(M.hodgeGradedAut ⌊α⌋).toLinearMap) (e z) := fun z ↦ by
    refine Submodule.Quotient.induction_on _ z fun x ↦ ?_
    let x' : M.mhs.F ⌊α⌋ := ⟨x.1, x.2⟩
    have hL : e ((M.neg.hodgeGradedAut ⌊α⌋).toLinearMap (Submodule.Quotient.mk x)) =
        Submodule.Quotient.mk ⟨M.neg.monodromy.toLinearMap x.1,
          M.neg.monodromy.map_F_le ⌊α⌋ ⟨_, x.2, rfl⟩⟩ := rfl
    have hR : (-(M.hodgeGradedAut ⌊α⌋).toLinearMap) (e (Submodule.Quotient.mk x)) =
        -(Submodule.Quotient.mk ⟨M.monodromy.toLinearMap x'.1,
          M.monodromy.map_F_le ⌊α⌋ ⟨_, x'.2, rfl⟩⟩) := rfl
    rw [hL, hR, ← Submodule.Quotient.mk_neg]; congr 1
    exact Subtype.ext (MixedHodgeStructure.Hom.neg_apply M.monodromy x.1)
  have hfin := (eigenspaceEquivOfConj e (M.neg.hodgeGradedAut ⌊α⌋).toLinearMap
    (-(M.hodgeGradedAut ⌊α⌋).toLinearMap) hneg (spectralEigenvalue α)).finrank_eq
  have heq_sub :
      Module.End.eigenspace (-(M.hodgeGradedAut ⌊α⌋).toLinearMap) (spectralEigenvalue α) =
        Module.End.eigenspace (M.hodgeGradedAut ⌊α⌋).toLinearMap (-spectralEigenvalue α) := by
    ext x
    simp only [Module.End.mem_eigenspace_iff, LinearMap.neg_apply, neg_smul, neg_eq_iff_eq_neg]
  rw [hfin, heq_sub]

/-- **Pure conjugation symmetry on bidegrees**: for a pure weight-`w` monodromic Hodge structure,
$h^{p, w - p}_\mu = h^{w - p, p}_{\overline{\mu}}$. -/
theorem pure_bidegreeSpectralMult_symm {w : ℤ} (hs : HodgeStructure hℂ w)
    (hmhs : M.mhs = MixedHodgeStructure.ofPure hℚ hℂ hs) (p : ℤ) (μ : ℂ) :
    M.bidegreeSpectralMult p (w - p) μ =
      M.bidegreeSpectralMult (w - p) p (starRingEnd ℂ μ) := by
  have hsub1 : M.mhs.deligneSplitting p (w - p) = hs.piece p :=
    hmhs ▸ MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hℚ hℂ hs (by ring)
  have hsub2 : M.mhs.deligneSplitting (w - p) p = hs.piece (w - p) :=
    hmhs ▸ MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hℚ hℂ hs (by ring)
  let E₁ := Module.End.eigenspace (M.deligneSplittingAut p (w - p)).toLinearMap μ
  let E₂ := Module.End.eigenspace (M.deligneSplittingAut (w - p) p).toLinearMap (starRingEnd ℂ μ)
  have hconj_mem : ∀ x ∈ M.mhs.deligneSplitting p (w - p),
      latticeConj hℂ x ∈ M.mhs.deligneSplitting (w - p) p := fun x hx ↦ by
    rw [hsub1] at hx; rw [hsub2]
    simpa only [latticeConjugation_toEquiv_apply] using hs.conj_mem_piece hx
  have hconj_mem_rev : ∀ y ∈ M.mhs.deligneSplitting (w - p) p,
      latticeConj hℂ y ∈ M.mhs.deligneSplitting p (w - p) := fun y hy ↦ by
    rw [hsub2] at hy; rw [hsub1]
    exact (show w - (w - p) = p by ring) ▸
      (by simpa only [latticeConjugation_toEquiv_apply] using hs.conj_mem_piece hy)
  let eReal : E₁ ≃ₗ[ℝ] E₂ :=
    { toFun := fun x ↦ ⟨⟨latticeConj hℂ x.1.1, hconj_mem x.1.1 x.1.2⟩, by
        rw [Module.End.mem_eigenspace_iff]; ext
        change M.monodromy (latticeConj hℂ x.1.1) = (starRingEnd ℂ μ) • latticeConj hℂ x.1.1
        have hx := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp x.2)
        change M.monodromy x.1.1 = μ • x.1.1 at hx
        rw [M.monodromy.commutes_conj, hx, map_smulₛₗ]⟩
      invFun := fun y ↦ ⟨⟨latticeConj hℂ y.1.1, hconj_mem_rev y.1.1 y.1.2⟩, by
        rw [Module.End.mem_eigenspace_iff]; ext
        change M.monodromy (latticeConj hℂ y.1.1) = μ • latticeConj hℂ y.1.1
        have hy := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp y.2)
        change M.monodromy y.1.1 = (starRingEnd ℂ μ) • y.1.1 at hy
        rw [M.monodromy.commutes_conj, hy, map_smulₛₗ]; simp⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun r x ↦ by
        ext; change latticeConj hℂ ((r : ℂ) • x.1.1) = (r : ℂ) • latticeConj hℂ x.1.1
        rw [map_smulₛₗ, Complex.conj_ofReal] }
  have hfin := eReal.finrank_eq
  rw [finrank_real_of_complex, finrank_real_of_complex] at hfin
  dsimp only [E₁, E₂] at hfin; rw [bidegreeSpectralMult, bidegreeSpectralMult]; omega

private theorem bidegreeSpectralMult_eq_zero_of_pure_ne {w : ℤ} (hs : HodgeStructure hℂ w)
    (hmhs : M.mhs = MixedHodgeStructure.ofPure hℚ hℂ hs) {p q : ℤ} (hpq : p + q ≠ w) (μ : ℂ) :
    M.bidegreeSpectralMult p q μ = 0 := by
  have hbot := hmhs ▸ MixedHodgeStructure.ofPure_deligneSplitting_eq_bot_of_add_ne hℚ hℂ hs hpq
  have : Subsingleton (M.mhs.deligneSplitting p q) := Submodule.subsingleton_iff_eq_bot.mpr hbot
  rw [bidegreeSpectralMult]; exact Module.finrank_zero_of_subsingleton

/-- **Pure Hodge spectrum conjugation symmetry** (non-integral exponents): for a pure weight-`w`
monodromic Hodge structure and any non-integer $\alpha \in \mathbb{Q}$,
$m_{w + 1 - \alpha}(H, T_s) = m_\alpha(H, T_s)$ (for weight $1$, $\sigma(2 - \alpha) =
\sigma(\alpha)$). -/
theorem pure_spectralMult_symm [FiniteDimensional ℚ Vℚ] {w : ℤ} (hs : HodgeStructure hℂ w)
    (hmhs : M.mhs = MixedHodgeStructure.ofPure hℚ hℂ hs) {α : ℚ} (hα : α ≠ (⌊α⌋ : ℚ)) :
    M.spectralMult (w + 1 - α) = M.spectralMult α := by
  have hfloor : ⌊(w : ℚ) + 1 - α⌋ = w - ⌊α⌋ := by
    have h1 : (⌊α⌋ : ℚ) < α := lt_of_le_of_ne (Int.floor_le α) (Ne.symm hα)
    have h2 : α < (⌊α⌋ : ℚ) + 1 := Int.lt_floor_add_one α
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have heig : spectralEigenvalue ((w : ℚ) + 1 - α) = starRingEnd ℂ (spectralEigenvalue α) := by
    rw [spectralEigenvalue_conj, show (w : ℚ) + 1 - α = -α + ((w + 1 : ℤ) : ℚ) by
      push_cast; ring, spectralEigenvalue_add_int]
  rw [M.spectralMult_eq_finsum_bidegreeSpectralMult ((w : ℚ) + 1 - α),
    M.spectralMult_eq_finsum_bidegreeSpectralMult α, hfloor, heig,
    finsum_eq_single _ ⌊α⌋ fun _ _ ↦ M.bidegreeSpectralMult_eq_zero_of_pure_ne hs hmhs (by omega) _,
    finsum_eq_single _ (w - ⌊α⌋) fun _ _ ↦
      M.bidegreeSpectralMult_eq_zero_of_pure_ne hs hmhs (by omega) _,
    M.pure_bidegreeSpectralMult_symm hs hmhs ⌊α⌋ (spectralEigenvalue α)]

/-- **Pure Hodge spectrum conjugation symmetry** (integral exponents): $m_{w - p}(H, T_s) =
m_p(H, T_s)$ for $p \in \mathbb{Z}$. -/
theorem pure_spectralMult_int_symm [FiniteDimensional ℚ Vℚ] {w : ℤ} (hs : HodgeStructure hℂ w)
    (hmhs : M.mhs = MixedHodgeStructure.ofPure hℚ hℂ hs) (p : ℤ) :
    M.spectralMult (w - p : ℤ) = M.spectralMult (p : ℤ) := by
  rw [M.spectralMult_eq_finsum_bidegreeSpectralMult, M.spectralMult_eq_finsum_bidegreeSpectralMult,
    Int.floor_intCast, Int.floor_intCast, spectralEigenvalue_int, spectralEigenvalue_int,
    finsum_eq_single _ p fun _ _ ↦ M.bidegreeSpectralMult_eq_zero_of_pure_ne hs hmhs (by omega) _,
    finsum_eq_single _ (w - p) fun _ _ ↦
      M.bidegreeSpectralMult_eq_zero_of_pure_ne hs hmhs (by omega) _]
  conv_lhs => rw [show (1 : ℂ) = starRingEnd ℂ 1 by simp]
  exact (M.pure_bidegreeSpectralMult_symm hs hmhs p 1).symm

end Theorems

section Witnesses

/-- **Tate non-vacuity witness**: trivial monodromy on $\mathbb{Z}(m)$ has Hodge spectrum
$t^{-m}$ (at $m = 0$, $\mathrm{Sp}(\mathbb{Z}(0), \mathrm{id}) = t^0$). -/
@[simp] theorem trivial_tateMixed_hodgeSpectrum (m : ℤ) :
    (trivial (tateMixed m)).hodgeSpectrum = AddMonoidAlgebra.single (-m : ℚ) 1 := by
  ext α; rw [trivial_hodgeSpectrum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hα : α = (-m : ℚ)
  · subst hα
    have hsum : ∑ᶠ q : ℤ, (tateMixed m).hodgeNumber (-m) q = 1 := by
      rw [finsum_eq_single _ (-m) fun q hq ↦ by simp [tateMixed_hodgeNumber, hq]]
      simp [tateMixed_hodgeNumber]
    rw [show (-m : ℚ) = ((-m : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast, hsum]; simp
  · simp only [ite_eq_right (Ne.symm hα)]
    split_ifs with hint
    · have hne : ⌊α⌋ ≠ -m := fun heq ↦ hα (by rw [hint, heq]; push_cast; rfl)
      have hsum : ∑ᶠ q : ℤ, (tateMixed m).hodgeNumber ⌊α⌋ q = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun q ↦ by simp [tateMixed_hodgeNumber, hne]
      rw [hsum, Nat.cast_zero]
    · rfl

/-- **Order-2 monodromy witness on $\mathbb{Z}(m)$**: negating monodromy ($T_s = -\mathrm{id}$,
order $2$) on $\mathbb{Z}(m)$ yields Hodge spectrum $t^{1/2 - m}$. -/
@[simp] theorem neg_trivial_tateMixed_hodgeSpectrum (m : ℤ) :
    (trivial (tateMixed m)).neg.hodgeSpectrum = AddMonoidAlgebra.single (1 / 2 - m : ℚ) 1 := by
  ext α
  rw [hodgeSpectrum_coeff, neg_spectralMult, ← hodgeSpectrum_coeff, trivial_tateMixed_hodgeSpectrum,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases hlt : α - (⌊α⌋ : ℚ) < 1 / 2
  · have h1 : ¬ (-m : ℚ) = α + 1 / 2 := fun heq ↦ by
      have hα : α = -m - 1 / 2 := by linarith
      have hfl : ⌊α⌋ = -m - 1 := by
        rw [hα]; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl] at hlt; rw [hα] at hlt; push_cast at hlt; linarith
    have h2 : ¬ (1 / 2 - (m : ℚ)) = α := fun heq ↦ by
      have hfl : ⌊α⌋ = -m := by
        rw [← heq]; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl] at hlt; rw [← heq] at hlt; push_cast at hlt; linarith
    simp only [hlt, ↓reduceIte, ite_eq_right h1, ite_eq_right h2]
  · simp only [hlt, ↓reduceIte]; congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Order-2 monodromy ($T_s = -\mathrm{id}$) on $\mathbb{Z}(0)$ yields Hodge spectrum
$t^{1/2}$. -/
theorem neg_trivial_tateMixed_zero_hodgeSpectrum :
    (trivial (tateMixed 0)).neg.hodgeSpectrum = AddMonoidAlgebra.single (1 / 2 : ℚ) 1 := by simp

/-- **Signed fractional-exponent pair witness**: `reducedMilnorSpectrum` of trivial monodromy on
$\mathbb{Z}(0)$ and order-2 `-id` monodromy on $\mathbb{Z}(-1)$ equals $t^{3/2} - t^0$. -/
theorem reducedMilnorSpectrum_tate_witness :
    reducedMilnorSpectrum (trivial (tateMixed 0)) (trivial (tateMixed (-1))).neg =
      AddMonoidAlgebra.single (3 / 2 : ℚ) 1 - AddMonoidAlgebra.single (0 : ℚ) 1 := by
  rw [reducedMilnorSpectrum, trivial_tateMixed_hodgeSpectrum, neg_trivial_tateMixed_hodgeSpectrum]
  norm_num

end Witnesses
end MonodromicMHS
end TauCeti.Hodge
