module

/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.ClassFieldTheory.ShafarevichTower
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.RepresentationTheory.Character.Twist

import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent

/-!
# Archimedean and Global Weil Groups and Local Weil–Deligne Modules

Under standard Lean axioms, this module develops:

1. **Archimedean Weil groups (`ComplexWeilGroup`, `RealWeilGroup`)**: the non-split extension
   `1 → ℂˣ → W_ℝ → Gal(ℂ/ℝ) → 1`, commutator `⁅W_ℝ, W_ℝ⁆ = U(1)`, and reciprocity isomorphism
   `W_ℝᵃᵇ ≃* ℝˣ`.
2. **Global relative Weil groups (`GlobalRelativeWeilGroup`, `globalRelativeWeilExtension`)**:
   realization via `globalClassFormation K`, Shafarevich tower compatibility, global Weil transfer
   and reciprocity isomorphism `W_{L/K}ᵃᵇ ≃* C_K` lifting `globalArtinMap`, commutator–norm-kernel
   theorem, splitting criterion (`[L : K] = 1`), and character correspondence with
   `HeckeCharacter K` (including Galois-factoring iff trivial on `N_{L/K}(C_L)`).
3. **Arithmetic local Weil–Deligne representations (`LocalWeilDeligneRep`, `localWeilNormChar`)**:
   the `E`-valued Weil norm character `w ↦ (q_F : E) ^ deg_F(w)` on `W_F`, unramified complex
   character `unramifiedWeilChar` matching `|x|_F^{-s}` on `weilArtinMap F x`, monodromy-kernel
   `W_F`-invariance, and the canonical local Weil–Deligne inverse Euler polynomial
   `LocalWeilDeligneRep.invEulerPoly` independent of geometric Frobenius lift and multiplicative on
   direct sums, with a `ℚ_[p]` Steinberg witness.

## Main declarations

* `NumberTheory.WeilGroup.ComplexWeilGroup`, `NumberTheory.WeilGroup.RealWeilGroup`,
  `NumberTheory.WeilGroup.realWeilExtension`, `NumberTheory.WeilGroup.realWeilReciprocityEquiv`.
* `NumberTheory.WeilGroup.GlobalRelativeWeilGroup`,
  `NumberTheory.WeilGroup.globalRelativeWeilExtension`,
  `NumberTheory.WeilGroup.globalWeilTransferEquiv`,
  `NumberTheory.WeilGroup.globalWeilReciprocityEquiv`,
  `NumberTheory.WeilGroup.globalWeilCharEquiv`,
  `NumberTheory.WeilGroup.shafarevich_globalTowerClass`.
* `NumberTheory.WeilGroup.localWeilNormChar`, `NumberTheory.WeilGroup.unramifiedWeilChar`,
  `NumberTheory.WeilGroup.LocalWeilDeligneRep`,
  `NumberTheory.WeilGroup.LocalWeilDeligneRep.invEulerPoly`,
  `NumberTheory.WeilGroup.steinbergLocalWeilDeligneRep`.
-/

public noncomputable section

open Complex IsDedekindDomain _root_.NumberField Polynomial Set ValuativeRel
open scoped ComplexConjugate NumberField

namespace NumberTheory.WeilGroup

open TauCeti TauCeti.ClassFieldTheory

/-! ### 1. Archimedean Weil Groups and Reciprocity -/

section ArchimedeanWeil

/-- The **complex Weil group** `W_ℂ := ℂˣ`. -/
abbrev ComplexWeilGroup : Type := ℂˣ

/-- The **real Weil group** `W_ℝ = ℂˣ ⊔ ℂˣ · j` with `j² = -1` and `j z j⁻¹ = conj z`. -/
@[ext]
structure RealWeilGroup where
  /-- Complex unit coordinate in `z · j^parity`. -/
  z : ℂˣ
  /-- Mod-`2` exponent of `j` (`0` on `ℂˣ`, `1` on `ℂˣ · j`). -/
  parity : ZMod 2

/-- Complex conjugation as an automorphism of `ℂˣ`. -/
def conjComplexUnit : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom

@[simp, grind =]
theorem coe_conjComplexUnit (u : ℂˣ) : (conjComplexUnit u : ℂ) = conj (u : ℂ) := (rfl)

@[simp]
theorem conjComplexUnit_conjComplexUnit (u : ℂˣ) : conjComplexUnit (conjComplexUnit u) = u :=
  Units.ext (Complex.conj_conj (u : ℂ))

@[simp]
theorem conjComplexUnit_neg_one : conjComplexUnit (-1) = -1 := Units.ext (by simp)

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with | 0 => Or.inl rfl | 1 => Or.inr rfl

/-- Unit element `(1, 0)` of `RealWeilGroup`. -/
instance instOneRealWeilGroup : One RealWeilGroup := ⟨⟨1, 0⟩⟩

/-- Multiplication on `RealWeilGroup` obeying `j² = -1` and `j z j⁻¹ = conj z`. -/
instance instMulRealWeilGroup : Mul RealWeilGroup :=
  ⟨fun x y ↦ ⟨(if x.parity = 1 ∧ y.parity = 1 then -1 else 1) * x.z *
    (if x.parity = 0 then y.z else conjComplexUnit y.z), x.parity + y.parity⟩⟩

/-- Inversion on `RealWeilGroup`. -/
instance instInvRealWeilGroup : Inv RealWeilGroup :=
  ⟨fun x ↦ ⟨if x.parity = 0 then x.z⁻¹ else -(conjComplexUnit x.z)⁻¹, -x.parity⟩⟩

namespace RealWeilGroup
@[simp, grind =] theorem one_z : (1 : RealWeilGroup).z = 1 := (rfl)

@[simp, grind =] theorem one_parity : (1 : RealWeilGroup).parity = 0 := (rfl)

@[simp, grind =] theorem mul_z (x y : RealWeilGroup) : (x * y).z =
    (if x.parity = 1 ∧ y.parity = 1 then -1 else 1) * x.z *
      (if x.parity = 0 then y.z else conjComplexUnit y.z) := (rfl)

@[simp, grind =] theorem mul_parity (x y : RealWeilGroup) :
    (x * y).parity = x.parity + y.parity := (rfl)

@[simp, grind =] theorem inv_z (x : RealWeilGroup) :
    x⁻¹.z = if x.parity = 0 then x.z⁻¹ else -(conjComplexUnit x.z)⁻¹ := (rfl)

@[simp, grind =] theorem inv_parity (x : RealWeilGroup) : x⁻¹.parity = -x.parity := (rfl)
end RealWeilGroup

/-- Group structure on `RealWeilGroup`. -/
instance instGroupRealWeilGroup : Group RealWeilGroup where
  mul_assoc a b c := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    ext
    · rcases zmod2_eq_zero_or_one a.parity with ha | ha <;>
        rcases zmod2_eq_zero_or_one b.parity with hb | hb <;>
        rcases zmod2_eq_zero_or_one c.parity with hc | hc <;>
        simp [ha, hb, hc, h11, map_mul, map_neg, mul_assoc]
    · exact add_assoc _ _ _
  one_mul a := by ext <;> simp
  mul_one a := by
    ext
    · rcases zmod2_eq_zero_or_one a.parity with ha | ha <;> simp [ha]
    · exact add_zero _
  inv_mul_cancel a := by
    have hn1 : (-1 : ZMod 2) = 1 := by decide
    ext
    · rcases zmod2_eq_zero_or_one a.parity with ha | ha <;> simp [ha, hn1]
    · exact neg_add_cancel _

namespace RealWeilGroup

/-- Canonical inclusion `ℂˣ →* RealWeilGroup` onto the index-`2` subgroup of parity `0`. -/
def inl : ℂˣ →* RealWeilGroup where
  toFun u := ⟨u, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

@[simp, grind =] theorem inl_z (u : ℂˣ) : (inl u).z = u := (rfl)

@[simp, grind =] theorem inl_parity (u : ℂˣ) : (inl u).parity = 0 := (rfl)

theorem inl_injective : Function.Injective inl := fun _ _ h ↦ congrArg RealWeilGroup.z h

/-- Canonical order-`4` element `j = (1, 1) ∈ W_ℝ` lifting complex conjugation. -/
def j : RealWeilGroup := ⟨1, 1⟩

@[simp, grind =] theorem j_z : j.z = 1 := (rfl)

@[simp, grind =] theorem j_parity : j.parity = 1 := (rfl)

/-- Fundamental relation `j ^ 2 = inl (-1)` in `W_ℝ`. -/
@[simp, grind =] theorem j_sq : j ^ 2 = inl (-1) := by
  rw [sq]; ext <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- Conjugation relation `j * inl u * j⁻¹ = inl (conj u)` in `W_ℝ`. -/
@[simp, grind =] theorem j_mul_inl_mul_inv (u : ℂˣ) :
    j * inl u * j⁻¹ = inl (conjComplexUnit u) := by
  ext <;> simp [show (-1 : ZMod 2) = 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Every `ℝ`-algebra automorphism of `ℂ` is either `1` or `Complex.conjAe`. -/
theorem complex_algEquiv_eq_one_or_conjAe (σ : ℂ ≃ₐ[ℝ] ℂ) :
    σ = 1 ∨ σ = Complex.conjAe := by
  have hsq : σ Complex.I ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hI | hI
  · refine Or.inl (AlgEquiv.ext fun z ↦ ?_)
    have hre : σ (z.re : ℂ) = (z.re : ℂ) := σ.commutes z.re
    have him : σ (z.im : ℂ) = (z.im : ℂ) := σ.commutes z.im
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hre, him, hI, Complex.re_add_im, AlgEquiv.one_apply]
  · refine Or.inr (AlgEquiv.ext fun z ↦ ?_)
    have hre : σ (z.re : ℂ) = (z.re : ℂ) := σ.commutes z.re
    have him : σ (z.im : ℂ) = (z.im : ℂ) := σ.commutes z.im
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hre, him, hI, Complex.conjAe_coe]
    apply Complex.ext <;> simp

private theorem conjAe_mul_conjAe : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = 1 :=
  AlgEquiv.ext Complex.conj_conj

private theorem conjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h ↦ by
  have hI := AlgEquiv.congr_fun h Complex.I; norm_num [Complex.ext_iff] at hI

/-- Projection `W_ℝ →* Gal(ℂ/ℝ)` sending `ℂˣ` to `1` and `ℂˣ · j` to `Complex.conjAe`. -/
def proj : RealWeilGroup →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun w := if w.parity = 0 then 1 else Complex.conjAe
  map_one' := rfl
  map_mul' x y := by
    rcases zmod2_eq_zero_or_one x.parity with hx | hx <;>
      rcases zmod2_eq_zero_or_one y.parity with hy | hy <;>
      simp [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide, conjAe_mul_conjAe]

@[simp, grind =] theorem proj_apply (w : RealWeilGroup) :
    proj w = if w.parity = 0 then 1 else Complex.conjAe := (rfl)

theorem proj_surjective : Function.Surjective proj := fun σ ↦ by
  rcases complex_algEquiv_eq_one_or_conjAe σ with rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨j, rfl⟩

theorem range_inl_eq_ker_proj : inl.range = proj.ker := by
  ext w; rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  refine ⟨fun ⟨_, hu⟩ ↦ by simp [← hu], fun hw ↦ ?_⟩
  rcases zmod2_eq_zero_or_one w.parity with h0 | h1
  · exact ⟨w.z, RealWeilGroup.ext rfl h0.symm⟩
  · simp [h1, conjAe_ne_one] at hw

end RealWeilGroup

/-- The canonical non-split **real Weil group extension** `1 → ℂˣ → W_ℝ → Gal(ℂ/ℝ) → 1`. -/
def realWeilExtension : GroupExtension ℂˣ RealWeilGroup (ℂ ≃ₐ[ℝ] ℂ) where
  inl := RealWeilGroup.inl
  rightHom := RealWeilGroup.proj
  inl_injective := RealWeilGroup.inl_injective
  range_inl_eq_ker_rightHom := RealWeilGroup.range_inl_eq_ker_proj
  rightHom_surjective := RealWeilGroup.proj_surjective

@[simp] theorem realWeilExtension_inl : realWeilExtension.inl = RealWeilGroup.inl := (rfl)

@[simp] theorem realWeilExtension_rightHom : realWeilExtension.rightHom = RealWeilGroup.proj :=
  (rfl)

/-- **Non-splitting of the real Weil extension** `1 → ℂˣ → W_ℝ → Gal(ℂ/ℝ) → 1`. -/
theorem not_nonempty_splitting_realWeilExtension : ¬ Nonempty realWeilExtension.Splitting := by
  rintro ⟨s⟩
  set x : RealWeilGroup := s Complex.conjAe
  have hx_proj : RealWeilGroup.proj x = Complex.conjAe := s.rightInverse_rightHom Complex.conjAe
  have hx_par : x.parity = 1 := by
    rcases zmod2_eq_zero_or_one x.parity with h0 | h1
    · simp [h0, RealWeilGroup.conjAe_ne_one.symm] at hx_proj
    · exact h1
  have hx_sq : x * x = 1 := by
    change s Complex.conjAe * s Complex.conjAe = 1
    rw [← map_mul, RealWeilGroup.conjAe_mul_conjAe, map_one]
  have h1 : (((x * x).z : ℂˣ) : ℂ).re = 1 := by rw [hx_sq]; simp
  have h2 : (((x * x).z : ℂˣ) : ℂ) = -(Complex.normSq (x.z : ℂ) : ℂ) := by
    rw [RealWeilGroup.mul_z]
    simp only [hx_par, and_self, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, Units.val_mul,
      Units.val_neg, coe_conjComplexUnit, neg_mul, one_mul, Complex.mul_conj]
  rw [h2, Complex.neg_re, Complex.ofReal_re] at h1
  linarith [Complex.normSq_pos.mpr x.z.ne_zero]

/-- The unit circle subgroup `U(1) = {u ∈ ℂˣ | ‖(u : ℂ)‖ = 1}` of `ℂˣ`. -/
def complexUnitCircle : Subgroup ℂˣ where
  carrier := {u : ℂˣ | ‖(u : ℂ)‖ = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, Units.val_mul, norm_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by rw [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, norm_inv, ha, inv_one]

@[simp, grind =]
theorem mem_complexUnitCircle {u : ℂˣ} : u ∈ complexUnitCircle ↔ ‖(u : ℂ)‖ = 1 := Iff.rfl

/-- Real Weil norm homomorphism `ν_ℝ : W_ℝ →* ℝˣ` sending `inl u ↦ |u|²` and `j ↦ -1`. -/
def realWeilNorm : RealWeilGroup →* ℝˣ where
  toFun w := (if w.parity = 0 then 1 else -1) *
    Units.mk0 (Complex.normSq (w.z : ℂ)) (Complex.normSq_pos.mpr w.z.ne_zero).ne'
  map_one' := by ext; simp
  map_mul' x y := by
    apply Units.ext
    rcases zmod2_eq_zero_or_one x.parity with hx | hx <;>
      rcases zmod2_eq_zero_or_one y.parity with hy | hy <;>
      simp [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide, Complex.normSq_conj]

@[simp, grind =]
theorem coe_realWeilNorm (w : RealWeilGroup) :
    (realWeilNorm w : ℝ) = (if w.parity = 0 then 1 else -1) * Complex.normSq (w.z : ℂ) := by
  rcases zmod2_eq_zero_or_one w.parity with h0 | h1
  · simp [realWeilNorm, h0]
  · simp [realWeilNorm, h1]

theorem surjective_realWeilNorm : Function.Surjective realWeilNorm := fun r ↦ by
  have habs : 0 < |(r : ℝ)| := abs_pos.mpr r.ne_zero
  let u : ℂˣ := Units.mk0 (Real.sqrt |(r : ℝ)| : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr habs).ne')
  have hnorm : Complex.normSq (u : ℂ) = |(r : ℝ)| := by
    simp [u, Complex.normSq_ofReal, ← sq, Real.sq_sqrt habs.le]
  rcases lt_or_gt_of_ne r.ne_zero with hneg | hpos
  · exact ⟨⟨u, 1⟩, Units.ext (by simp [hnorm, abs_of_neg hneg])⟩
  · exact ⟨⟨u, 0⟩, Units.ext (by simp [hnorm, abs_of_pos hpos])⟩

theorem ker_realWeilNorm : realWeilNorm.ker = complexUnitCircle.map RealWeilGroup.inl := by
  ext w; rw [MonoidHom.mem_ker, Units.ext_iff, coe_realWeilNorm, Units.val_one, Subgroup.mem_map]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · rcases zmod2_eq_zero_or_one w.parity with h0 | h1
    · simp only [h0, ↓reduceIte, one_mul, Complex.normSq_eq_norm_sq] at hw
      have hn : ‖(w.z : ℂ)‖ = 1 :=
        (sq_eq_one_iff.mp hw).resolve_right (by linarith [norm_nonneg (w.z : ℂ)])
      exact ⟨w.z, hn, RealWeilGroup.ext rfl h0.symm⟩
    · simp only [h1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, neg_one_mul] at hw
      linarith [Complex.normSq_pos.mpr w.z.ne_zero]
  · rintro ⟨u, hu, rfl⟩; simp [Complex.normSq_eq_norm_sq, mem_complexUnitCircle.mp hu]

/-- **Derived subgroup of `W_ℝ`**: `⁅W_ℝ, W_ℝ⁆ = ker realWeilNorm = inl(U(1))`. -/
theorem commutator_realWeilGroup : commutator RealWeilGroup = realWeilNorm.ker := by
  refine le_antisymm (Group.Abelianization.commutator_le_ker realWeilNorm) fun x hx ↦ ?_
  rw [ker_realWeilNorm, Subgroup.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx
  rw [mem_complexUnitCircle] at hu
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq ((u⁻¹ : ℂˣ) : ℂ) (by norm_num : 0 < 2)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by norm_num)] at hw₀; exact (u⁻¹).ne_zero hw₀.symm
  let w : ℂˣ := Units.mk0 w₀ hw₀_ne
  have hw_sq : w ^ 2 = u⁻¹ := Units.ext (by simpa [w] using hw₀)
  have hw_norm : ‖(w : ℂ)‖ = 1 := by
    have h2 : ‖(w : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hw_sq, Units.val_inv_eq_inv_val, norm_inv, hu,
        inv_one]
    exact (sq_eq_one_iff.mp h2).resolve_right (by linarith [norm_nonneg (w : ℂ)])
  have hconj_w : conjComplexUnit w = w⁻¹ := Units.ext <| by
    have hmul : (w : ℂ) * conj (w : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm, one_pow, Complex.ofReal_one]
    exact mul_left_cancel₀ w.ne_zero (hmul.trans (mul_inv_cancel₀ w.ne_zero).symm)
  have hcomm : RealWeilGroup.j * RealWeilGroup.inl w * RealWeilGroup.j⁻¹ *
      (RealWeilGroup.inl w)⁻¹ = RealWeilGroup.inl u := by
    rw [RealWeilGroup.j_mul_inl_mul_inv, hconj_w, ← map_inv, ← map_mul,
      ← mul_inv_rev, ← sq, hw_sq, inv_inv]
  rw [← hcomm, ← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- **Real archimedean Weil reciprocity**: `Abelianization RealWeilGroup ≃* ℝˣ`. -/
def realWeilReciprocityEquiv : Group.Abelianization RealWeilGroup ≃* ℝˣ :=
  MulEquiv.ofBijective (Group.Abelianization.lift realWeilNorm)
    ⟨(injective_iff_map_eq_one _).mpr fun q hq ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change Group.Abelianization.lift realWeilNorm (Group.Abelianization.of x) = 1 at hq
        rw [Group.Abelianization.lift_apply_of] at hq
        exact Group.Abelianization.of_eq_one_iff.mpr (commutator_realWeilGroup.symm ▸ hq),
      fun r ↦ by
        obtain ⟨x, rfl⟩ := surjective_realWeilNorm r
        exact ⟨Group.Abelianization.of x, Group.Abelianization.lift_apply_of realWeilNorm x⟩⟩

@[simp, grind =]
theorem realWeilReciprocityEquiv_of (w : RealWeilGroup) :
    realWeilReciprocityEquiv (Group.Abelianization.of w) = realWeilNorm w :=
  Group.Abelianization.lift_apply_of realWeilNorm w

end ArchimedeanWeil

/-! ### 2. Global Relative Weil Groups, Shafarevich Tower, and Hecke Characters -/

section GlobalRelativeWeil

variable (K : Type) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]

/-- The open normal layer `V_L ◁ G_K` of a finite extension `L / K` of number fields. -/
abbrev globalNormalLayer : NormalLayer (AbsoluteGaloisGroup K) :=
  NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)

/-- The **global relative Weil group** `W_{L/K}`, realized via `globalClassFormation K`. -/
abbrev GlobalRelativeWeilGroup : Type :=
  (globalClassFormation K).FundamentalWeilGroup (globalNormalLayer K L)

private def mulEquivMultiplicativeOfAdditive {G : Type*} [Group G] {A : Type*} [AddGroup A]
    (e : Additive G ≃+ A) : G ≃* Multiplicative A where
  toFun g := Multiplicative.ofAdd (e (Additive.ofMul g))
  invFun a := Additive.toMul (e.symm (Multiplicative.toAdd a))
  left_inv g := by simp
  right_inv a := by simp
  map_mul' _ _ := by simp [ofMul_mul, map_add, ofAdd_add]

/-- Identification of `C_K` with the multiplicative ground level of `globalNormalLayer K L`. -/
def globalGroundIdeleClassEquiv :
    IdeleClassGroup (𝓞 K) K ≃*
      Multiplicative ((globalFormation K).level (globalNormalLayer K L).ground) :=
  mulEquivMultiplicativeOfAdditive <|
    (globalGroundEquiv K).trans
      (NormalLayer.groundEquivOfOpenNormal (globalFormation K) (fixingOpenNormalSubgroup K L))

/-- **Global Weil transfer isomorphism** `W_{L/K}ᵃᵇ ≃* C_K`. -/
def globalWeilTransferEquiv :
    Group.Abelianization (GlobalRelativeWeilGroup K L) ≃* IdeleClassGroup (𝓞 K) K :=
  ((globalClassFormation K).isWeilExtension_fundamentalWeilExtension
    (globalNormalLayer K L)).weilTransferEquiv.trans (globalGroundIdeleClassEquiv K L).symm

/-- **Global Weil reciprocity isomorphism** `C_K ≃* W_{L/K}ᵃᵇ`. -/
def globalWeilReciprocityEquiv :
    IdeleClassGroup (𝓞 K) K ≃* Group.Abelianization (GlobalRelativeWeilGroup K L) :=
  (globalWeilTransferEquiv K L).symm

@[simp, grind =] theorem globalWeilTransferEquiv_symm :
    (globalWeilTransferEquiv K L).symm = globalWeilReciprocityEquiv K L := (rfl)

@[simp, grind =] theorem globalWeilReciprocityEquiv_symm :
    (globalWeilReciprocityEquiv K L).symm = globalWeilTransferEquiv K L := (rfl)

/-- The **global Weil transfer homomorphism** `W_{L/K} →* C_K`. -/
def globalWeilTransferHom : GlobalRelativeWeilGroup K L →* IdeleClassGroup (𝓞 K) K :=
  (globalWeilTransferEquiv K L).toMonoidHom.comp Group.Abelianization.of

@[simp, grind =]
theorem globalWeilTransferHom_apply (w : GlobalRelativeWeilGroup K L) :
    globalWeilTransferHom K L w = globalWeilTransferEquiv K L (Group.Abelianization.of w) := (rfl)

theorem surjective_globalWeilTransferHom : Function.Surjective (globalWeilTransferHom K L) :=
  (globalWeilTransferEquiv K L).surjective.comp QuotientGroup.mk_surjective

/-- **One-dimensional `W_{L/K}` character equivalence**: precomposition with
`globalWeilTransferHom K L` identifies characters of `C_K` with homomorphisms `W_{L/K} →* ℂˣ`. -/
def globalWeilCharEquiv :
    (IdeleClassGroup (𝓞 K) K →* ℂˣ) ≃* (GlobalRelativeWeilGroup K L →* ℂˣ) where
  toFun ψ := ψ.comp (globalWeilTransferHom K L)
  invFun ω := (Group.Abelianization.lift ω).comp (globalWeilReciprocityEquiv K L).toMonoidHom
  left_inv ψ := MonoidHom.ext fun c ↦ by
    obtain ⟨w, rfl⟩ := surjective_globalWeilTransferHom K L c
    change Group.Abelianization.lift (ψ.comp (globalWeilTransferHom K L))
      ((globalWeilTransferEquiv K L).symm
        (globalWeilTransferEquiv K L (Group.Abelianization.of w))) = _
    rw [MulEquiv.symm_apply_apply, Group.Abelianization.lift_apply_of]
    rfl
  right_inv ω := MonoidHom.ext fun w ↦ by
    change Group.Abelianization.lift ω
      ((globalWeilTransferEquiv K L).symm
        (globalWeilTransferEquiv K L (Group.Abelianization.of w))) = ω w
    rw [MulEquiv.symm_apply_apply, Group.Abelianization.lift_apply_of]
  map_mul' _ _ := rfl

@[simp, grind =]
theorem globalWeilCharEquiv_apply (ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ)
    (w : GlobalRelativeWeilGroup K L) :
    globalWeilCharEquiv K L ψ w = ψ (globalWeilTransferHom K L w) := by
  rfl

/-- **Shafarevich tower refinement** attached to a Galois tower `K ⊆ E ⊆ L` of number fields. -/
theorem globalTowerRefinement (E : Type*) [Field E] [NumberField E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] [IsGalois K E] [IsGalois K L] :
    LayerRefinement (globalNormalLayer K E) (globalNormalLayer K L) :=
  { top_le := fun g hg ↦ by
      let ιL : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
      let ιE : E →ₐ[K] SeparableClosure K := ιL.comp (IsScalarTower.toAlgHom K E L)
      rw [NormalLayer.top_ofOpenNormal] at hg ⊢
      change g ∈ (fixingOpenNormalSubgroup K L).toSubgroup at hg
      change g ∈ (fixingOpenNormalSubgroup K E).toSubgroup
      rw [fixingOpenNormalSubgroup_toSubgroup ιL] at hg
      rw [fixingOpenNormalSubgroup_toSubgroup ιE]
      intro y; rcases y with ⟨_, ⟨x, rfl⟩⟩
      exact hg ⟨_, ⟨algebraMap E L x, rfl⟩⟩
    same_ground := by rw [NormalLayer.ground_ofOpenNormal, NormalLayer.ground_ofOpenNormal] }

/-- **Shafarevich's global tower theorem**: pushing `(globalClassFormation K).fundamentalClass`
from `E / K` along `(globalTowerRefinement K L E).upperArtinRepHom` recovers the abelianized
Galois tower class of `1 → Gal(L/E)ᵃᵇ → Gal(L/K) ⧸ ⁅Gal(L/E), Gal(L/E)⁆ → Gal(E/K) → 1`. -/
theorem shafarevich_globalTowerClass (E : Type*) [Field E] [NumberField E] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] [IsGalois K E] [IsGalois K L] :
    groupCohomology.map (MonoidHom.id (globalNormalLayer K E).Gal)
        ((globalTowerRefinement K L E).upperArtinRepHom (globalClassFormation K)) 2
        ((globalClassFormation K).fundamentalClass (globalNormalLayer K E)) =
      (globalTowerRefinement K L E).abelianizedTowerClass :=
  (globalClassFormation K).map_upperArtinRepHom_fundamentalClass (globalTowerRefinement K L E)

section IsGalois

variable [IsGalois K L]

/-- Identification of `C_L` with the multiplicative top level of `globalNormalLayer K L`. -/
def globalTopIdeleClassEquiv (ι : L →ₐ[K] SeparableClosure K) :
    IdeleClassGroup (𝓞 L) L ≃*
      Multiplicative ((globalFormation K).level (globalNormalLayer K L).top) :=
  let _ : Algebra L ι.fieldRange := ι.equivFieldRange.toRingHom.toAlgebra
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : NumberField ι.fieldRange := .of_module_finite K _
  (MulEquiv.ofBijective (GlobalNumberFields.ideleClassExtension L ι.fieldRange)
    (GlobalNumberFields.ideleClassExtension_bijective L ι.fieldRange
      ι.equivFieldRange.surjective)).trans <|
    mulEquivMultiplicativeOfAdditive
      (ideleClassLevelEquiv (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι))

/-- The canonical **global relative Weil extension** `1 → C_L → W_{L/K} → Gal(L/K) → 1`. -/
def globalRelativeWeilExtension (ι : L →ₐ[K] SeparableClosure K) :
    GroupExtension (IdeleClassGroup (𝓞 L) L) (GlobalRelativeWeilGroup K L) Gal(L/K) :=
  ((globalClassFormation K).fundamentalWeilExtension (globalNormalLayer K L)).relabel
    (globalTopIdeleClassEquiv K L ι) (layerGalEquiv ι)

theorem globalRelativeWeilExtension_def (ι : L →ₐ[K] SeparableClosure K) :
    globalRelativeWeilExtension K L ι =
      ((globalClassFormation K).fundamentalWeilExtension (globalNormalLayer K L)).relabel
        (globalTopIdeleClassEquiv K L ι) (layerGalEquiv ι) := (rfl)

/-- **Global Weil reciprocity lifts the global Artin map** along `W_{L/K}ᵃᵇ →* Gal(L/K)ᵃᵇ`. -/
theorem map_rightHom_globalWeilReciprocityEquiv (ι : L →ₐ[K] SeparableClosure K)
    (c : IdeleClassGroup (𝓞 K) K) :
    Group.Abelianization.map (globalRelativeWeilExtension K L ι).rightHom
        (globalWeilReciprocityEquiv K L c) =
      Additive.toMul (globalArtinMap K L ι (.ofMul c)) := by
  let hW :=
    (globalClassFormation K).isWeilExtension_fundamentalWeilExtension (globalNormalLayer K L)
  have hcomp : Group.Abelianization.map (globalRelativeWeilExtension K L ι).rightHom =
      (layerGalEquiv ι).abelianizationCongr.toMonoidHom.comp
        (Group.Abelianization.map ((globalClassFormation K).fundamentalWeilExtension
          (globalNormalLayer K L)).rightHom) :=
    Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun w ↦ by
      simp [globalRelativeWeilExtension, GroupExtension.relabel_rightHom])
  rw [hcomp, MonoidHom.comp_apply, globalWeilReciprocityEquiv, globalWeilTransferEquiv,
    MulEquiv.symm_trans_apply, MulEquiv.symm_symm, ← hW.weilReciprocityEquiv_def,
    MulEquiv.coe_toMonoidHom, hW.map_rightHom_weilReciprocityEquiv,
    globalArtinMap_apply, globalArtinEquiv_mk]
  rfl

/-- **Global Weil transfer on `C_L` equals `ideleClassNormMap K L`**. -/
@[simp, grind =]
theorem globalWeilTransferEquiv_inl (ι : L →ₐ[K] SeparableClosure K)
    (x : IdeleClassGroup (𝓞 L) L) :
    globalWeilTransferEquiv K L
        (Group.Abelianization.of ((globalRelativeWeilExtension K L ι).inl x)) =
      GlobalNumberFields.ideleClassNormMap K L x := by
  let hW :=
    (globalClassFormation K).isWeilExtension_fundamentalWeilExtension (globalNormalLayer K L)
  let _ : Algebra L ι.fieldRange := ι.equivFieldRange.toRingHom.toAlgebra
  have : IsScalarTower K L ι.fieldRange :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ι.equivFieldRange.commutes a).symm
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : NumberField ι.fieldRange := .of_module_finite K _
  have : IsGalois K ι.fieldRange := IsGalois.of_algEquiv ι.equivFieldRange
  let E : FiniteGaloisIntermediateField K (SeparableClosure K) := ⟨ι.fieldRange⟩
  have hV : IntermediateField.fixedField (globalNormalLayer K L).top.toSubgroup = E :=
    fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι
  let eL : L ≃ₗ[L] ι.fieldRange :=
    { toFun := algebraMap L ι.fieldRange
      invFun := ι.equivFieldRange.symm
      left_inv := ι.equivFieldRange.symm_apply_apply
      right_inv := ι.equivFieldRange.apply_symm_apply
      map_add' := map_add _
      map_smul' := fun r y ↦ by
        change algebraMap L ι.fieldRange (r * y) = algebraMap L ι.fieldRange r * _
        exact map_mul _ r y }
  have hrank : Module.finrank L ι.fieldRange = 1 :=
    LinearEquiv.finrank_eq eL ▸ Module.finrank_self L
  rw [globalWeilTransferEquiv, MulEquiv.trans_apply, globalRelativeWeilExtension,
    GroupExtension.relabel_inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    hW.weilTransferEquiv_of, hW.weilTransferHom_inl]
  set y := GlobalNumberFields.ideleClassExtension L ι.fieldRange x
  have htop : (globalTopIdeleClassEquiv K L ι x).toAdd = ideleClassLevelEquiv hV (.ofMul y) := rfl
  rw [htop, norm_ideleClassLevelEquiv E hV y]
  change (globalGroundIdeleClassEquiv K L).symm
      (globalGroundIdeleClassEquiv K L (GlobalNumberFields.ideleClassNormMap K ι.fieldRange y)) = _
  rw [MulEquiv.symm_apply_apply]
  have hcomp := DFunLike.congr_fun (GlobalNumberFields.ideleClassNormMap_comp K L ι.fieldRange) y
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, y,
    GlobalNumberFields.ideleClassNormMap_ideleClassExtension, hrank, pow_one] at hcomp
  exact hcomp.symm

/-- **Global Weil reciprocity sends norms `N_{L/K}(x)` to `inl x` in `W_{L/K}ᵃᵇ`**. -/
theorem globalWeilReciprocityEquiv_norm (ι : L →ₐ[K] SeparableClosure K)
    (x : IdeleClassGroup (𝓞 L) L) :
    globalWeilReciprocityEquiv K L (GlobalNumberFields.ideleClassNormMap K L x) =
      Group.Abelianization.of ((globalRelativeWeilExtension K L ι).inl x) := by
  rw [globalWeilReciprocityEquiv, MulEquiv.symm_apply_eq, globalWeilTransferEquiv_inl]

/-- **Global commutator–norm-kernel theorem**: `C_L ∩ ⁅W_{L/K}, W_{L/K}⁆ = ker N_{L/K}`. -/
theorem inl_mem_commutator_globalRelativeWeilGroup_iff (ι : L →ₐ[K] SeparableClosure K)
    (x : IdeleClassGroup (𝓞 L) L) :
    (globalRelativeWeilExtension K L ι).inl x ∈ commutator (GlobalRelativeWeilGroup K L) ↔
      GlobalNumberFields.ideleClassNormMap K L x = 1 := by
  rw [← Group.Abelianization.of_eq_one_iff,
    ← EmbeddingLike.map_eq_one_iff (f := globalWeilTransferEquiv K L),
    globalWeilTransferEquiv_inl]

/-- Induced injection `C_L ⧸ ker(N_{L/K}) →* W_{L/K}ᵃᵇ`. -/
def globalQuotientKerNormToAbelianization (ι : L →ₐ[K] SeparableClosure K) :
    (IdeleClassGroup (𝓞 L) L ⧸
        (GlobalNumberFields.ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).ker) →*
      Group.Abelianization (GlobalRelativeWeilGroup K L) :=
  QuotientGroup.lift _ (Group.Abelianization.of.comp (globalRelativeWeilExtension K L ι).inl)
    fun x hx ↦ Group.Abelianization.of_eq_one_iff.mpr <|
      (inl_mem_commutator_globalRelativeWeilGroup_iff K L ι x).mpr hx

@[simp, grind =]
theorem globalQuotientKerNormToAbelianization_mk (ι : L →ₐ[K] SeparableClosure K)
    (x : IdeleClassGroup (𝓞 L) L) :
    globalQuotientKerNormToAbelianization K L ι (QuotientGroup.mk x) =
      Group.Abelianization.of ((globalRelativeWeilExtension K L ι).inl x) := (rfl)

theorem injective_globalQuotientKerNormToAbelianization (ι : L →ₐ[K] SeparableClosure K) :
    Function.Injective (globalQuotientKerNormToAbelianization K L ι) := by
  rw [injective_iff_map_eq_one]; intro q hq; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change Group.Abelianization.of ((globalRelativeWeilExtension K L ι).inl x) = 1 at hq
  rw [QuotientGroup.eq_one_iff]; change GlobalNumberFields.ideleClassNormMap K L x = 1
  rwa [← inl_mem_commutator_globalRelativeWeilGroup_iff K L ι, ← Group.Abelianization.of_eq_one_iff]

/-- Exactness at `W_{L/K}ᵃᵇ` of `1 → C_L / ker N_{L/K} → W_{L/K}ᵃᵇ → Gal(L/K)ᵃᵇ → 1`. -/
theorem exact_globalQuotientKerNorm_abelianization (ι : L →ₐ[K] SeparableClosure K) :
    Function.MulExact (globalQuotientKerNormToAbelianization K L ι)
      (Group.Abelianization.map (globalRelativeWeilExtension K L ι).rightHom) := by
  intro z; rw [Set.mem_range]
  obtain ⟨c, rfl⟩ := (globalWeilReciprocityEquiv K L).surjective z
  rw [map_rightHom_globalWeilReciprocityEquiv, toMul_eq_one, globalArtinMap_eq_zero_iff,
    MonoidHom.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨QuotientGroup.mk x, ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  · change Group.Abelianization.of ((globalRelativeWeilExtension K L ι).inl x) = _
    change GlobalNumberFields.ideleClassNormMap K L x = c at hx
    rw [← hx, globalWeilReciprocityEquiv_norm K L ι]
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have htr := congrArg (globalWeilTransferEquiv K L) hq
    change globalWeilTransferEquiv K L
        (Group.Abelianization.of ((globalRelativeWeilExtension K L ι).inl x)) =
      globalWeilTransferEquiv K L (globalWeilReciprocityEquiv K L c) at htr
    rw [globalWeilTransferEquiv_inl, globalWeilReciprocityEquiv,
      MulEquiv.apply_symm_apply] at htr
    exact ⟨x, htr⟩

/-- **Global Weil splitting criterion**: `W_{L/K}` splits over `Gal(L/K)` iff `[L : K] = 1`. -/
theorem nonempty_splitting_globalRelativeWeilExtension_iff (ι : L →ₐ[K] SeparableClosure K) :
    Nonempty (globalRelativeWeilExtension K L ι).Splitting ↔ Module.finrank K L = 1 := by
  let S₀ := (globalClassFormation K).fundamentalWeilExtension (globalNormalLayer K L)
  let hW :=
    (globalClassFormation K).isWeilExtension_fundamentalWeilExtension (globalNormalLayer K L)
  have hright (w : GlobalRelativeWeilGroup K L) :
      (globalRelativeWeilExtension K L ι).rightHom w = layerGalEquiv ι (S₀.rightHom w) := by
    rw [globalRelativeWeilExtension_def, GroupExtension.relabel_rightHom, MonoidHom.comp_apply]
    rfl
  have hrel : Nonempty (globalRelativeWeilExtension K L ι).Splitting ↔ Nonempty S₀.Splitting :=
    ⟨fun ⟨s⟩ ↦ ⟨{ toMonoidHom := s.toMonoidHom.comp (layerGalEquiv ι).toMonoidHom
                  rightInverse_rightHom g := (layerGalEquiv ι).injective <| by
                    change layerGalEquiv ι (S₀.rightHom (s (layerGalEquiv ι g))) = _
                    rw [← hright, s.rightHom_splitting] }⟩,
     fun ⟨s⟩ ↦ ⟨{ toMonoidHom := s.toMonoidHom.comp (layerGalEquiv ι).symm.toMonoidHom
                  rightInverse_rightHom σ := by
                    change (globalRelativeWeilExtension K L ι).rightHom
                      (s ((layerGalEquiv ι).symm σ)) = σ
                    rw [hright, s.rightHom_splitting, MulEquiv.apply_symm_apply] }⟩⟩
  have hdeg : (globalNormalLayer K L).degree = Module.finrank K L := by
    rw [NormalLayer.degree_eq_natCard_gal, Nat.card_congr (layerGalEquiv ι).toEquiv,
      IsGalois.card_aut_eq_finrank]
  rw [hrel, hW.nonempty_splitting_iff_degree_eq_one, hdeg]

/-- Restricting the `W_{L/K}`-character of `ψ` to `C_L` recovers `baseChange L ψ`. -/
@[simp, grind =]
theorem globalWeilCharEquiv_comp_inl_hecke (ι : L →ₐ[K] SeparableClosure K)
    (ψ : GlobalNumberFields.HeckeCharacter K) :
    (globalWeilCharEquiv K L (ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ)).comp
        (globalRelativeWeilExtension K L ι).inl =
      (GlobalNumberFields.HeckeCharacter.baseChange L ψ : IdeleClassGroup (𝓞 L) L →* ℂˣ) := by
  ext x
  simp [globalWeilTransferHom, globalWeilTransferEquiv_inl,
    GlobalNumberFields.HeckeCharacter.baseChange_apply]

/-- **Hecke character Galois-factoring criterion**: a Hecke character `ψ : HeckeCharacter K`
vanishes on `N_{L/K}(C_L)` (`baseChange L ψ = 1`) iff `globalWeilCharEquiv K L ψ` factors through
`rightHom : W_{L/K} →* Gal(L/K)`. -/
theorem exists_comp_rightHom_eq_globalWeilCharEquiv_iff (ι : L →ₐ[K] SeparableClosure K)
    (ψ : GlobalNumberFields.HeckeCharacter K) :
    (∃ χ : Gal(L/K) →* ℂˣ,
        χ.comp (globalRelativeWeilExtension K L ι).rightHom =
          globalWeilCharEquiv K L (ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ)) ↔
      GlobalNumberFields.HeckeCharacter.baseChange L ψ = 1 := by
  set S := globalRelativeWeilExtension K L ι
  set ω := globalWeilCharEquiv K L (ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ)
  have hker : S.rightHom.ker ≤ ω.ker ↔ GlobalNumberFields.HeckeCharacter.baseChange L ψ = 1 := by
    rw [← S.range_inl_eq_ker_rightHom]
    refine ⟨fun h ↦ ContinuousMonoidHom.ext fun x ↦ ?_, fun h _ hw ↦ ?_⟩
    · have hx : ω (S.inl x) = 1 := h (MonoidHom.mem_range.mpr ⟨x, rfl⟩)
      exact (DFunLike.congr_fun (globalWeilCharEquiv_comp_inl_hecke K L ι ψ) x).symm.trans hx
    · obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hw
      exact (DFunLike.congr_fun (globalWeilCharEquiv_comp_inl_hecke K L ι ψ) x).trans
        (DFunLike.congr_fun h x)
  rw [← hker]
  refine ⟨fun ⟨χ, hχ⟩ w hw ↦ ?_, fun hle ↦ ?_⟩
  · rw [MonoidHom.mem_ker, ← hχ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one]
  · exact ⟨S.rightHom.liftOfSurjective S.rightHom_surjective ⟨ω, hle⟩,
      MonoidHom.liftOfRightInverse_comp _ _ _ _⟩

end IsGalois

/-- Non-splitting witness for `globalRelativeWeilExtension` on `ℚ(ζ₄) / ℚ`. -/
theorem not_nonempty_splitting_globalRelativeWeilExtension_cyclotomicFour
    (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [IsCyclotomicExtension {4} ℚ E]
    (ι : E →ₐ[ℚ] SeparableClosure ℚ) :
    let _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {4} ℚ E
    ¬ Nonempty (globalRelativeWeilExtension ℚ E ι).Splitting := by
  let _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {4} ℚ E
  change ¬ Nonempty (globalRelativeWeilExtension ℚ E ι).Splitting
  rw [nonempty_splitting_globalRelativeWeilExtension_iff]
  have hdeg : Module.finrank ℚ E = 2 :=
    (IsCyclotomicExtension.finrank E
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by norm_num))).trans (by decide)
  omega

end GlobalRelativeWeil

/-! ### 3. Local Weil–Deligne Representations and Inverse Euler Polynomials -/

section LocalWeilGroup

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The open normal inertia subgroup `I_F = ker(weilDegree F)` inside `WeilGroup F`. -/
def localWeilInertiaSubgroup : Subgroup (WeilGroup F) := (weilDegree F).ker

/-- Definitional expansion of `localWeilInertiaSubgroup`. -/
theorem localWeilInertiaSubgroup_def : localWeilInertiaSubgroup F = (weilDegree F).ker := (rfl)

@[simp, grind =]
theorem mem_localWeilInertiaSubgroup_iff (w : WeilGroup F) :
    w ∈ localWeilInertiaSubgroup F ↔ weilDegree F w = 1 := Iff.rfl

/-- Normality of `localWeilInertiaSubgroup F` in `WeilGroup F`. -/
instance instNormalLocalWeilInertiaSubgroup : (localWeilInertiaSubgroup F).Normal :=
  MonoidHom.normal_ker (weilDegree F)

theorem range_inertiaToWeil_eq_localWeilInertiaSubgroup :
    (inertiaToWeil F).range = localWeilInertiaSubgroup F := by
  rw [range_inertiaToWeil, localWeilInertiaSubgroup, ker_weilDegree]

theorem isOpen_localWeilInertiaSubgroup :
    IsOpen (localWeilInertiaSubgroup F : Set (WeilGroup F)) := by
  rw [← range_inertiaToWeil_eq_localWeilInertiaSubgroup, Subgroup.coe_set_mk, range_inertiaToWeil]
  exact isOpen_inertia_weil F

private theorem residueCard_cast_ne_zero (E : Type*) [Field E] [CharZero E] :
    (Nat.card 𝓀[F] : E) ≠ 0 :=
  Nat.cast_ne_zero.mpr (lt_trans zero_lt_one (Finite.one_lt_card (α := 𝓀[F]))).ne'

/-- **Arithmetic `E`-valued norm character** `‖w‖_F = (q_F : E) ^ deg_F(w)` on `WeilGroup F`
(`‖Φ_geom‖_F = q_F⁻¹`, `‖σ_arith‖_F = q_F`, and `1` on inertia). -/
def localWeilNormChar (E : Type*) [Field E] [CharZero E] : WeilGroup F →* Eˣ where
  toFun w := Units.mk0 ((Nat.card 𝓀[F] : E) ^ (weilDegree F w).toAdd)
    (zpow_ne_zero _ (residueCard_cast_ne_zero F E))
  map_one' := by ext; simp
  map_mul' _ _ := Units.ext <| by
    simp only [Units.val_mk0, Units.val_mul, map_mul, toAdd_mul]
    exact zpow_add₀ (residueCard_cast_ne_zero F E) _ _

@[simp, grind =]
theorem coe_localWeilNormChar {E : Type*} [Field E] [CharZero E] (w : WeilGroup F) :
    (localWeilNormChar F E w : E) = (Nat.card 𝓀[F] : E) ^ (weilDegree F w).toAdd := (rfl)

@[simp, grind =]
theorem localWeilNormChar_inertiaToWeil {E : Type*} [Field E] [CharZero E]
    (u : inertiaSubgroup F) : localWeilNormChar F E (inertiaToWeil F u) = 1 := by
  ext; simp

theorem localWeilNormChar_of_weilDegree_neg_one {E : Type*} [Field E] [CharZero E]
    {Φ : WeilGroup F} (hΦ : (weilDegree F Φ).toAdd = -1) :
    (localWeilNormChar F E Φ : E) = ((Nat.card 𝓀[F] : E))⁻¹ := by simp [hΦ]

theorem localWeilNormChar_of_weilDegree_one {E : Type*} [Field E] [CharZero E]
    {σ : WeilGroup F} (hσ : (weilDegree F σ).toAdd = 1) :
    (localWeilNormChar F E σ : E) = (Nat.card 𝓀[F] : E) := by simp [hσ]

/-- **Unramified complex character** `ω_s : W_F →* ℂˣ` (`w ↦ q_F ^ (s · deg_F(w))`). -/
def unramifiedWeilChar (s : ℂ) : WeilGroup F →* ℂˣ where
  toFun w := Units.mk0 ((Nat.card 𝓀[F] : ℂ) ^ (s * ((weilDegree F w).toAdd : ℂ)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (residueCard_cast_ne_zero F ℂ)))
  map_one' := by ext; simp
  map_mul' _ _ := Units.ext <| by
    simp only [Units.val_mk0, Units.val_mul, map_mul, toAdd_mul, Int.cast_add, mul_add]
    exact Complex.cpow_add _ _ (residueCard_cast_ne_zero F ℂ)

@[simp, grind =]
theorem coe_unramifiedWeilChar (s : ℂ) (w : WeilGroup F) :
    (unramifiedWeilChar F s w : ℂ) =
      (Nat.card 𝓀[F] : ℂ) ^ (s * ((weilDegree F w).toAdd : ℂ)) := (rfl)

@[simp, grind =]
theorem unramifiedWeilChar_inertiaToWeil (s : ℂ) (u : inertiaSubgroup F) :
    unramifiedWeilChar F s (inertiaToWeil F u) = 1 := by ext; simp

/-- Descent of `unramifiedWeilChar F s` to `W_Fᵃᵇ`, matching `|x|_F^{-s}` on `weilArtinMap F x`. -/
def unramifiedWeilCharAbelianization (s : ℂ) :
    TopologicalAbelianization (WeilGroup F) →* ℂˣ :=
  (TopologicalAbelianization.lift
    ⟨unramifiedWeilChar F s, MonoidHom.continuous_of_isOpen_ker _
      (Subgroup.isOpen_mono (H₁ := localWeilInertiaSubgroup F)
        (fun w hw ↦ by
          obtain ⟨u, rfl⟩ := (range_inertiaToWeil_eq_localWeilInertiaSubgroup F).symm ▸ hw
          exact unramifiedWeilChar_inertiaToWeil F s u)
        (isOpen_localWeilInertiaSubgroup F))⟩).toMonoidHom

@[simp, grind =]
theorem unramifiedWeilCharAbelianization_mk (s : ℂ) (w : WeilGroup F) :
    unramifiedWeilCharAbelianization F s (QuotientGroup.mk w) =
      unramifiedWeilChar F s w := by
  exact TopologicalAbelianization.lift_mk _ w

end LocalWeilGroup

section LocalWeilArtinMap

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- `unramifiedWeilCharAbelianization F s` evaluates to `|x|_F^{-s}` on `weilArtinMap F x`. -/
theorem unramifiedWeilCharAbelianization_weilArtinMap (s : ℂ) (x : Fˣ) :
    (unramifiedWeilCharAbelianization F s (weilArtinMap F x) : ℂ) =
      ((normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ (-s) := by
  let f : WeilGroup F →ₜ* ℂˣ :=
    ⟨unramifiedWeilChar F s, MonoidHom.continuous_of_isOpen_ker _
      (Subgroup.isOpen_mono (H₁ := localWeilInertiaSubgroup F)
        (fun w hw ↦ by
          obtain ⟨u, rfl⟩ := (range_inertiaToWeil_eq_localWeilInertiaSubgroup F).symm ▸ hw
          exact unramifiedWeilChar_inertiaToWeil F s u)
        (isOpen_localWeilInertiaSubgroup F))⟩
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap F x)
  have hdeg : weilDegree F w = normalizedValuation F x := by
    have h1 := weilDegreeAbelianization_weilArtinMap F x
    rwa [← hw, weilDegreeAbelianization_mk] at h1
  have hmk : unramifiedWeilCharAbelianization F s (weilArtinMap F x) = f w := by
    change TopologicalAbelianization.lift f (weilArtinMap F x) = f w
    rw [← hw]; exact TopologicalAbelianization.lift_mk f w
  have hval : (unramifiedWeilCharAbelianization F s (weilArtinMap F x) : ℂ) =
      (Nat.card 𝓀[F] : ℂ) ^ (s * ((normalizedValuation F x).toAdd : ℂ)) := by
    rw [hmk]; change (unramifiedWeilChar F s w : ℂ) = _; rw [coe_unramifiedWeilChar, hdeg]
  rw [hval]
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) :=
    Nat.cast_pos.mpr (lt_trans zero_lt_one (Finite.one_lt_card (α := 𝓀[F])))
  set m : ℤ := -(normalizedValuation F x).toAdd
  have habs : (normalizedAbsoluteValue F (x : F) : ℝ) = (Nat.card 𝓀[F] : ℝ) ^ m := by
    rw [normalizedAbsoluteValue_coe]; push_cast; rfl
  have hpow_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) ^ m := zpow_pos hq_pos m
  rw [show (Nat.card 𝓀[F] : ℂ) = ((Nat.card 𝓀[F] : ℝ) : ℂ) by simp,
    habs, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpow_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
    ← Complex.ofReal_log hpow_pos.le, Real.log_zpow, Complex.ofReal_mul, Complex.ofReal_intCast,
    ← Complex.ofReal_log hq_pos.le]
  congr 1; simp [m]; ring

end LocalWeilArtinMap

section LocalWeilDeligne

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Canonical choice of geometric Frobenius lift `Φ_geom ∈ W_F` (`deg_F(Φ_geom) = -1`). -/
def chosenGeomFrob : WeilGroup F :=
  (surjective_weilDegree F (Multiplicative.ofAdd (-1))).choose

@[simp]
theorem toAdd_weilDegree_chosenGeomFrob :
    (weilDegree F (chosenGeomFrob F)).toAdd = -1 :=
  congrArg Multiplicative.toAdd
    (surjective_weilDegree F (Multiplicative.ofAdd (-1))).choose_spec

/-- **Arithmetic Weil–Deligne representation** `(r, N)` of `WeilGroup F` on an `E`-vector space
`V` (`CharZero E`): `r|_{I_F}` has open kernel, `N` is nilpotent, and
`r(w) ∘ N ∘ r(w)⁻¹ = (q_F : E) ^ deg_F(w) • N` for all `w ∈ W_F`. -/
@[ext]
structure LocalWeilDeligneRep (E V : Type*) [Field E] [CharZero E]
    [AddCommGroup V] [Module E V] where
  /-- Underlying `W_F`-representation on `V`. -/
  r : Representation E (WeilGroup F) V
  /-- Open-kernel continuity of `r` on `inertiaSubgroup F`. -/
  open_inertia_ker :
    ∃ J : Subgroup (inertiaSubgroup F), IsOpen (J : Set (inertiaSubgroup F)) ∧
      ∀ u ∈ J, r (inertiaToWeil F u) = 1
  /-- Monodromy endomorphism `N ∈ End_E(V)`. -/
  N : Module.End E V
  /-- Nilpotence of `N`. -/
  nilpotent_N : IsNilpotent N
  /-- Monodromy commutation `r(w) ∘ N ∘ r(w)⁻¹ = ‖w‖_F • N`. -/
  comm : ∀ w : WeilGroup F, r w ∘ₗ N ∘ₗ r w⁻¹ = (localWeilNormChar F E w : E) • N

namespace LocalWeilDeligneRep

variable {F} {E V : Type*} [Field E] [CharZero E] [AddCommGroup V] [Module E V]

/-- Applied form `r(w)(N v) = ‖w‖_F • N(r(w) v)` of monodromy commutation. -/
theorem apply_N_eq (wd : LocalWeilDeligneRep F E V) (w : WeilGroup F) (v : V) :
    wd.r w (wd.N v) = (localWeilNormChar F E w : E) • wd.N (wd.r w v) := by
  simpa only [LinearMap.comp_apply, Representation.inv_self_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun (wd.comm w) (wd.r w v)

/-- The inertia-invariant monodromy kernel `(ker N)^{I_F} = V^{I_F} ⊓ ker N`. -/
def monodromyInvariants (wd : LocalWeilDeligneRep F E V) : Submodule E V :=
  Representation.invariants (wd.r.comp (localWeilInertiaSubgroup F).subtype) ⊓ LinearMap.ker wd.N

@[simp, grind =]
theorem mem_monodromyInvariants (wd : LocalWeilDeligneRep F E V) (v : V) :
    v ∈ wd.monodromyInvariants ↔
      (∀ σ ∈ localWeilInertiaSubgroup F, wd.r σ v = v) ∧ wd.N v = 0 := by
  rw [monodromyInvariants, Submodule.mem_inf, Representation.mem_invariants, LinearMap.mem_ker]
  exact and_congr_left' ⟨fun h σ hσ ↦ h ⟨σ, hσ⟩, fun h σ ↦ h σ.1 σ.2⟩

/-- Both `ker N` and `(ker N)^{I_F}` are `r(W_F)`-stable subspaces of `V`. -/
theorem ker_and_monodromyInvariants_stable (wd : LocalWeilDeligneRep F E V) (w : WeilGroup F) :
    LinearMap.ker wd.N ≤ (LinearMap.ker wd.N).comap (wd.r w) ∧
    wd.monodromyInvariants ≤ wd.monodromyInvariants.comap (wd.r w) := by
  have hker {v : V} (hv : wd.N v = 0) : wd.N (wd.r w v) = 0 := by
    have h := wd.apply_N_eq w v
    rw [hv, map_zero, eq_comm, smul_eq_zero] at h
    exact h.resolve_left (Units.ne_zero _)
  refine ⟨fun _ hv ↦ hker hv, fun v hv ↦ ?_⟩
  rw [Submodule.mem_comap]; rw [mem_monodromyInvariants] at hv ⊢
  refine ⟨fun σ hσ ↦ ?_, hker hv.2⟩
  have hconj : w⁻¹ * σ * w ∈ localWeilInertiaSubgroup F :=
    Subgroup.Normal.conj_mem' inferInstance σ hσ w
  calc wd.r σ (wd.r w v) = wd.r (σ * w) v := by simp
    _ = wd.r (w * (w⁻¹ * σ * w)) v := by group
    _ = wd.r w (wd.r (w⁻¹ * σ * w) v) := by simp
    _ = wd.r w v := by rw [hv.1 _ hconj]

/-- Restricted Frobenius endomorphism on `(ker N)^{I_F}` for any `Φ ∈ W_F`. -/
def frobEnd (wd : LocalWeilDeligneRep F E V) (Φ : WeilGroup F) :
    Module.End E wd.monodromyInvariants :=
  (wd.r Φ).restrict fun _ hv ↦ (wd.ker_and_monodromyInvariants_stable Φ).2 hv

@[simp, grind =]
theorem coe_frobEnd_apply (wd : LocalWeilDeligneRep F E V) (Φ : WeilGroup F)
    (v : wd.monodromyInvariants) : (wd.frobEnd Φ v : V) = wd.r Φ v := (rfl)

/-- Any `Φ₁, Φ₂ ∈ W_F` of degree `-1` induce the same endomorphism on `(ker N)^{I_F}`. -/
theorem frobEnd_eq_of_weilDegree_eq_neg_one (wd : LocalWeilDeligneRep F E V)
    {Φ₁ Φ₂ : WeilGroup F} (h₁ : (weilDegree F Φ₁).toAdd = -1)
    (h₂ : (weilDegree F Φ₂).toAdd = -1) : wd.frobEnd Φ₁ = wd.frobEnd Φ₂ := by
  have hmem : Φ₁⁻¹ * Φ₂ ∈ localWeilInertiaSubgroup F := by
    rw [localWeilInertiaSubgroup, MonoidHom.mem_ker, map_mul, map_inv]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, h₁, h₂, neg_neg, add_neg_cancel, toAdd_one]
  ext v
  calc (wd.frobEnd Φ₁ v : V) = wd.r Φ₁ v.1 := rfl
    _ = wd.r Φ₁ (wd.r (Φ₁⁻¹ * Φ₂) v.1) := by
        rw [((wd.mem_monodromyInvariants v.1).mp v.2).1 _ hmem]
    _ = wd.r (Φ₁ * (Φ₁⁻¹ * Φ₂)) v.1 := by simp
    _ = wd.r Φ₂ v.1 := by group

/-- When `N = 0`, `(ker N)^{I_F} = V^{I_F}` (`ker 0 = ⊤`). -/
theorem monodromyInvariants_of_N_eq_zero (wd : LocalWeilDeligneRep F E V) (hN : wd.N = 0) :
    wd.monodromyInvariants =
      Representation.invariants (wd.r.comp (localWeilInertiaSubgroup F).subtype) := by
  rw [monodromyInvariants, hN, LinearMap.ker_zero, inf_top_eq]

/-- Direct sum `wd₁ ⊕ wd₂` of two arithmetic Weil–Deligne representations. -/
def prod {V₂ : Type*} [AddCommGroup V₂] [Module E V₂]
    (wd₁ : LocalWeilDeligneRep F E V) (wd₂ : LocalWeilDeligneRep F E V₂) :
    LocalWeilDeligneRep F E (V × V₂) where
  r := wd₁.r.prod wd₂.r
  open_inertia_ker := by
    obtain ⟨J₁, hJ₁o, hJ₁⟩ := wd₁.open_inertia_ker
    obtain ⟨J₂, hJ₂o, hJ₂⟩ := wd₂.open_inertia_ker
    refine ⟨J₁ ⊓ J₂, hJ₁o.inter hJ₂o, fun u hu ↦ LinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_⟩
    change (wd₁.r (inertiaToWeil F u) v₁, wd₂.r (inertiaToWeil F u) v₂) = (v₁, v₂)
    simp [hJ₁ u hu.1, hJ₂ u hu.2]
  N := wd₁.N.prodMap wd₂.N
  nilpotent_N := by
    obtain ⟨n₁, hn₁⟩ := wd₁.nilpotent_N; obtain ⟨n₂, hn₂⟩ := wd₂.nilpotent_N
    have hpow (k : ℕ) : (wd₁.N.prodMap wd₂.N) ^ k = (wd₁.N ^ k).prodMap (wd₂.N ^ k) := by
      induction k with
      | zero => exact LinearMap.ext fun _ ↦ rfl
      | succ k ih =>
        rw [pow_succ, pow_succ, pow_succ, ih]; exact LinearMap.ext fun _ ↦ rfl
    refine ⟨n₁ + n₂, ?_⟩
    rw [hpow, pow_add, hn₁, zero_mul, add_comm n₁ n₂, pow_add, hn₂, zero_mul]
    exact LinearMap.ext fun _ ↦ rfl
  comm w := LinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext
    (LinearMap.congr_fun (wd₁.comm w) v₁) (LinearMap.congr_fun (wd₂.comm w) v₂)

@[simp, grind =]
theorem prod_r {V₂ : Type*} [AddCommGroup V₂] [Module E V₂]
    (wd₁ : LocalWeilDeligneRep F E V) (wd₂ : LocalWeilDeligneRep F E V₂) :
    (wd₁.prod wd₂).r = wd₁.r.prod wd₂.r := (rfl)

@[simp, grind =]
theorem prod_N {V₂ : Type*} [AddCommGroup V₂] [Module E V₂]
    (wd₁ : LocalWeilDeligneRep F E V) (wd₂ : LocalWeilDeligneRep F E V₂) :
    (wd₁.prod wd₂).N = wd₁.N.prodMap wd₂.N := (rfl)

section FiniteDimensional

variable [FiniteDimensional E V]

/-- **Canonical local Weil–Deligne inverse Euler polynomial**
`P_{F, (r, N)}(T) = det(1 - T · r(Φ_geom) | (ker N)^{I_F}) ∈ E[T]`. -/
def invEulerPoly (wd : LocalWeilDeligneRep F E V) : E[X] :=
  LinearMap.projectiveCharpolyRev (wd.frobEnd (chosenGeomFrob F))

/-- `wd.invEulerPoly` equals `det(1 - T · r(Φ) | (ker N)^{I_F})` for **every** geometric Frobenius
lift `Φ ∈ W_F` (`(weilDegree F Φ).toAdd = -1`). -/
theorem invEulerPoly_eq_of_weilDegree_neg_one (wd : LocalWeilDeligneRep F E V)
    {Φ : WeilGroup F} (hΦ : (weilDegree F Φ).toAdd = -1) :
    wd.invEulerPoly = LinearMap.projectiveCharpolyRev (wd.frobEnd Φ) := by
  rw [invEulerPoly, wd.frobEnd_eq_of_weilDegree_eq_neg_one (toAdd_weilDegree_chosenGeomFrob F) hΦ]

@[simp]
theorem invEulerPoly_of_subsingleton (wd : LocalWeilDeligneRep F E V) [Subsingleton V] :
    wd.invEulerPoly = 1 := by
  rw [invEulerPoly]
  let b : Module.Basis Empty E wd.monodromyInvariants := Module.Basis.empty _
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b]; simp [Matrix.charpolyRev]

/-- **Direct-sum multiplicativity of local Weil–Deligne inverse Euler polynomials**. -/
@[simp, grind =]
theorem invEulerPoly_prod {V₂ : Type*} [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    (wd₁ : LocalWeilDeligneRep F E V) (wd₂ : LocalWeilDeligneRep F E V₂) :
    (wd₁.prod wd₂).invEulerPoly = wd₁.invEulerPoly * wd₂.invEulerPoly := by
  let e : (wd₁.prod wd₂).monodromyInvariants ≃ₗ[E]
      wd₁.monodromyInvariants × wd₂.monodromyInvariants :=
    { toFun := fun x ↦
        (⟨x.1.1, (wd₁.mem_monodromyInvariants _).mpr
          ⟨fun σ hσ ↦ congrArg Prod.fst
            ((((wd₁.prod wd₂).mem_monodromyInvariants _).mp x.2).1 σ hσ),
           congrArg Prod.fst (((wd₁.prod wd₂).mem_monodromyInvariants _).mp x.2).2⟩⟩,
         ⟨x.1.2, (wd₂.mem_monodromyInvariants _).mpr
          ⟨fun σ hσ ↦ congrArg Prod.snd
            ((((wd₁.prod wd₂).mem_monodromyInvariants _).mp x.2).1 σ hσ),
           congrArg Prod.snd (((wd₁.prod wd₂).mem_monodromyInvariants _).mp x.2).2⟩⟩)
      invFun := fun y ↦
        ⟨(y.1.1, y.2.1), ((wd₁.prod wd₂).mem_monodromyInvariants _).mpr
          ⟨fun σ hσ ↦ Prod.ext (((wd₁.mem_monodromyInvariants _).mp y.1.2).1 σ hσ)
              (((wd₂.mem_monodromyInvariants _).mp y.2.2).1 σ hσ),
           Prod.ext ((wd₁.mem_monodromyInvariants _).mp y.1.2).2
            ((wd₂.mem_monodromyInvariants _).mp y.2.2).2⟩⟩
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  let Φ := chosenGeomFrob F
  have hcomp : ∀ x : (wd₁.prod wd₂).monodromyInvariants,
      ((wd₁.frobEnd Φ).prodMap (wd₂.frobEnd Φ)) (e x) =
        e ((wd₁.prod wd₂).frobEnd Φ x) := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  have hmap := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
    (θ := RingHom.id E) (θ' := RingHom.id E) e
    (f := (wd₁.prod wd₂).frobEnd Φ) (g := (wd₁.frobEnd Φ).prodMap (wd₂.frobEnd Φ)) hcomp
  rw [Polynomial.map_id] at hmap
  classical
  let b₁ := Module.Free.chooseBasis E wd₁.monodromyInvariants
  let b₂ := Module.Free.chooseBasis E wd₂.monodromyInvariants
  rw [invEulerPoly, ← hmap, LinearMap.projectiveCharpolyRev_eq_charpolyRev (b₁.prod b₂),
    LinearMap.toMatrix_prodMap, Matrix.charpolyRev_fromBlocks_zero₂₁,
    ← LinearMap.projectiveCharpolyRev_eq_charpolyRev b₁,
    ← LinearMap.projectiveCharpolyRev_eq_charpolyRev b₂, ← invEulerPoly, ← invEulerPoly]

end FiniteDimensional

end LocalWeilDeligneRep

/-- **Rank-`2` Steinberg / special `Sp(2)` Weil–Deligne representation** on `E × E` over `W_F`:
`r(w)(x, y) = (‖w‖_F x, y)` and `N(x, y) = (y, 0)` (`N ≠ 0`, `N² = 0`). -/
def steinbergLocalWeilDeligneRep (E : Type*) [Field E] [CharZero E] :
    LocalWeilDeligneRep F E (E × E) where
  r := (Representation.ofLinearCharacter (localWeilNormChar F E)).prod
    (Representation.trivial E (WeilGroup F) E)
  open_inertia_ker := ⟨⊤, isOpen_univ, fun u _ ↦ LinearMap.ext fun ⟨x, y⟩ ↦ by
    change ((Representation.ofLinearCharacter (localWeilNormChar F E) (inertiaToWeil F u)) x,
      (Representation.trivial E (WeilGroup F) E (inertiaToWeil F u)) y) = (x, y)
    simp⟩
  N := LinearMap.inl E E E ∘ₗ LinearMap.snd E E E
  nilpotent_N := ⟨2, LinearMap.ext fun ⟨x, y⟩ ↦ by simp [sq]⟩
  comm w := LinearMap.ext fun ⟨x, y⟩ ↦ by
    change (((Representation.ofLinearCharacter (localWeilNormChar F E) w) y), (0 : E)) =
      ((localWeilNormChar F E w : E) • y, (localWeilNormChar F E w : E) • (0 : E))
    simp

@[simp, grind =]
theorem steinbergLocalWeilDeligneRep_r (E : Type*) [Field E] [CharZero E] :
    (steinbergLocalWeilDeligneRep F E).r =
      (Representation.ofLinearCharacter (localWeilNormChar F E)).prod
        (Representation.trivial E (WeilGroup F) E) := (rfl)

@[simp, grind =]
theorem steinbergLocalWeilDeligneRep_N (E : Type*) [Field E] [CharZero E] :
    (steinbergLocalWeilDeligneRep F E).N =
      LinearMap.inl E E E ∘ₗ LinearMap.snd E E E := (rfl)

/-- Concrete `ℚ_[p]` Steinberg witness: `N ≠ 0` and the local inverse Euler polynomial has degree
`1` (namely `1 - p⁻¹ X`), strictly smaller than `dim(E × E) = 2`. -/
theorem steinbergLocalWeilDeligneRep_padic_invEulerPoly (p : ℕ) [Fact p.Prime]
    (E : Type*) [Field E] [CharZero E] :
    (steinbergLocalWeilDeligneRep ℚ_[p] E).N ≠ 0 ∧
    (steinbergLocalWeilDeligneRep ℚ_[p] E).invEulerPoly =
      1 - Polynomial.C ((p : E)⁻¹) * Polynomial.X := by
  let wd := steinbergLocalWeilDeligneRep ℚ_[p] E
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h := congrArg Prod.fst (LinearMap.congr_fun h0 (0, 1))
    simp [steinbergLocalWeilDeligneRep] at h
  · let e : E ≃ₗ[E] wd.monodromyInvariants :=
      { toFun := fun c ↦ ⟨(c, 0), (wd.mem_monodromyInvariants _).mpr
          ⟨fun σ hσ ↦ by
            obtain ⟨u, rfl⟩ :=
              (range_inertiaToWeil_eq_localWeilInertiaSubgroup ℚ_[p]).symm ▸ hσ
            simp [wd, steinbergLocalWeilDeligneRep],
           by simp [wd, steinbergLocalWeilDeligneRep]⟩⟩
        invFun := fun v ↦ v.1.1
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm)
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ Subtype.ext <| Prod.ext rfl <| by
          have hv := ((wd.mem_monodromyInvariants _).mp v.2).2
          exact (congrArg Prod.fst hv).symm }
    let b : Module.Basis Unit E wd.monodromyInvariants :=
      (Module.Basis.singleton Unit E).map e
    rw [LocalWeilDeligneRep.invEulerPoly, LinearMap.projectiveCharpolyRev_eq_charpolyRev b]
    have hΦ : (localWeilNormChar ℚ_[p] E (chosenGeomFrob ℚ_[p]) : E) = (p : E)⁻¹ := by
      rw [localWeilNormChar_of_weilDegree_neg_one ℚ_[p] (toAdd_weilDegree_chosenGeomFrob ℚ_[p]),
        Padic.natCard_residueField p]
    have hmat : LinearMap.toMatrix b b (wd.frobEnd (chosenGeomFrob ℚ_[p])) () () = (p : E)⁻¹ := by
      rw [LinearMap.toMatrix_apply, Module.Basis.map_repr, Module.Basis.map_apply,
        LinearEquiv.trans_apply, Module.Basis.singleton_apply, Module.Basis.singleton_repr]
      change e.symm (wd.frobEnd (chosenGeomFrob ℚ_[p]) (e 1)) = (p : E)⁻¹
      have hfrob : (wd.frobEnd (chosenGeomFrob ℚ_[p]) (e 1)).1 =
          ((localWeilNormChar ℚ_[p] E (chosenGeomFrob ℚ_[p]) : E), (0 : E)) := by
        change (((Representation.ofLinearCharacter (localWeilNormChar ℚ_[p] E)
          (chosenGeomFrob ℚ_[p])) (1 : E)), (0 : E)) = _
        simp
      change (wd.frobEnd (chosenGeomFrob ℚ_[p]) (e 1)).1.1 = (p : E)⁻¹
      rw [hfrob]
      exact hΦ
    rw [Matrix.charpolyRev, Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, Matrix.map_apply, hmat, smul_eq_mul, mul_comm]

end LocalWeilDeligne

end NumberTheory.WeilGroup
