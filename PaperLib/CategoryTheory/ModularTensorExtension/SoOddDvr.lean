/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddBridge
public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddTwist
public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Discrete Valuation Ring Toolkit for `RatFunc ℂ`

Develops the rational-function conjugation and discrete valuation ring infrastructure used for
both the generic $s \to 1$ deformation (`SoOddGeneric`) and the root-of-unity specialization
$s \to s_0$ (`SoOddSpecialization`):

1. Complex conjugation `soOddRatFuncConj : RatFunc ℂ →+* RatFunc ℂ` fixing `RatFunc.X`.
2. The local subalgebra `SoOddRegAt c` of rational functions regular at `c : ℂ`, its evaluation
   `soOddEvAt c : SoOddRegAt c →ₐ[ℂ] ℂ`, and its 1-jet `soOddJetAt c : SoOddRegAt c →ₐ[ℂ] ℂ[ε]`.
3. The valuation `soOddOrdAt c : RatFunc ℂ → ℤ`, pole-clearing for vectors and matrices, and
   dimension-preserving reduction `soOddReduce c` of submodules of `SoOddQMod.spinorPow`.
-/

@[expose] public section

namespace CategoryTheory

open Polynomial DualNumber
open scoped Matrix

/-! ### 1. Complex Conjugation on `RatFunc ℂ` -/

section RatFuncConj

/-- Complex conjugation on `ℂ[X]` acting on coefficients and fixing `X`. -/
noncomputable def soOddPolyConj : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.mapRingHom (starRingEnd ℂ)

lemma soOddPolyConj_involutive (p : Polynomial ℂ) : soOddPolyConj (soOddPolyConj p) = p := by
  simp [soOddPolyConj, Polynomial.map_map]

lemma soOddPolyConj_injective : Function.Injective soOddPolyConj :=
  Function.LeftInverse.injective soOddPolyConj_involutive

@[simp]
lemma soOddPolyConj_X : soOddPolyConj Polynomial.X = Polynomial.X := by
  simp [soOddPolyConj]

@[simp]
lemma soOddPolyConj_C (z : ℂ) : soOddPolyConj (Polynomial.C z) = Polynomial.C (star z) := by
  simp [soOddPolyConj]

lemma soOddPolyConj_eval_real (p : Polynomial ℂ) (t : ℝ) :
    (soOddPolyConj p).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
  rw [soOddPolyConj, Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_eq_eval_map]
  have h1 : (p.map (starRingEnd ℂ)).eval (t : ℂ) = star (p.eval (star (t : ℂ))) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a => simp
  simpa using h1

/-- Complex conjugation on `RatFunc ℂ` acting on polynomial coefficients and fixing `RatFunc.X`. -/
noncomputable def soOddRatFuncConj : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.mapRingHom soOddPolyConj (by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp
    intro h0
    exact hp (soOddPolyConj_injective (by simpa using h0)))

@[simp]
lemma soOddRatFuncConj_algebraMap (p : Polynomial ℂ) :
    soOddRatFuncConj (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (soOddPolyConj p) := by
  have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) p =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
    rw [map_one, div_one]
  rw [h1, soOddRatFuncConj, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div,
    map_one, map_one, div_one]

@[simp]
lemma soOddRatFuncConj_X : soOddRatFuncConj RatFunc.X = RatFunc.X := by
  rw [show (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X from rfl,
    soOddRatFuncConj_algebraMap, soOddPolyConj_X]

lemma soOddRatFuncConj_C (z : ℂ) :
    soOddRatFuncConj (algebraMap ℂ (RatFunc ℂ) z) = algebraMap ℂ (RatFunc ℂ) (star z) := by
  have h : algebraMap ℂ (RatFunc ℂ) z =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C z) := rfl
  rw [h, soOddRatFuncConj_algebraMap, soOddPolyConj_C]
  rfl

@[simp]
lemma soOddRatFuncConj_involutive (f : RatFunc ℂ) :
    soOddRatFuncConj (soOddRatFuncConj f) = f := by
  rw [← RatFunc.num_div_denom f, map_div₀, map_div₀]
  simp only [soOddRatFuncConj_algebraMap, soOddPolyConj_involutive]

/-- The indeterminate `RatFunc.X` as a unit in `(RatFunc ℂ)ˣ`. -/
noncomputable def soOddRatFuncXUnit : (RatFunc ℂ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

@[simp]
lemma soOddRatFuncXUnit_val : (soOddRatFuncXUnit : RatFunc ℂ) = RatFunc.X := rfl

lemma soOddRatFuncConj_XUnit_zpow (k : ℤ) :
    soOddRatFuncConj ((soOddRatFuncXUnit ^ k : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
      ((soOddRatFuncXUnit ^ k : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
  have h1 : soOddRatFuncConj (soOddRatFuncXUnit : RatFunc ℂ) = (soOddRatFuncXUnit : RatFunc ℂ) :=
    soOddRatFuncConj_X
  have hunit : Units.map soOddRatFuncConj.toMonoidHom soOddRatFuncXUnit = soOddRatFuncXUnit :=
    Units.ext h1
  change ((Units.map soOddRatFuncConj.toMonoidHom (soOddRatFuncXUnit ^ k) : (RatFunc ℂ)ˣ) :
    RatFunc ℂ) = _
  rw [map_zpow, hunit]

end RatFuncConj

/-! ### 2. Local Ring `SoOddRegAt c`, Evaluation, and 1-Jet -/

section LocalRing

private lemma ratFunc_algebraMap_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p ≠ 0 :=
  fun h ↦ hp (RatFunc.algebraMap_injective ℂ (h.trans (map_zero _).symm))

/-- Subalgebra of `RatFunc ℂ` consisting of rational functions regular (pole-free) at `c : ℂ`. -/
noncomputable def SoOddRegAt (c : ℂ) : Subalgebra ℂ (RatFunc ℂ) where
  carrier := {f : RatFunc ℂ |
    ∃ p q : Polynomial ℂ, q.eval c ≠ 0 ∧
      f = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q}
  mul_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
    have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ ≠ 0 :=
      ratFunc_algebraMap_ne_zero fun h0 ↦ hq₁ (by simp [h0])
    have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂ ≠ 0 :=
      ratFunc_algebraMap_ne_zero fun h0 ↦ hq₂ (by simp [h0])
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2,
      mul_comm (algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁)]
  algebraMap_mem' z := ⟨Polynomial.C z, 1, by simp, by simp⟩

lemma mem_soOddRegAt_iff_denom_eval_ne_zero (c : ℂ) (f : RatFunc ℂ) :
    f ∈ SoOddRegAt c ↔ f.denom.eval c ≠ 0 := by
  constructor
  · rintro ⟨p, q, hq, hf⟩ hden
    have hq0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
      ratFunc_algebraMap_ne_zero fun h0 ↦ hq (by simp [h0])
    have hd0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom ≠ 0 :=
      ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero f)
    have heq : algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.num * q) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (p * f.denom) := by
      have hdiv : algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
        rw [RatFunc.num_div_denom, hf]
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hd0 hq0).mp hdiv
    have hpoly : f.num * q = p * f.denom := RatFunc.algebraMap_injective ℂ heq
    have heval := congrArg (Polynomial.eval c) hpoly
    simp only [Polynomial.eval_mul, hden, mul_zero] at heval
    have hnum0 : f.num.eval c = 0 := (mul_eq_zero.mp heval).resolve_right hq
    obtain ⟨a, b, hab⟩ := f.isCoprime_num_denom
    have h1 := congrArg (Polynomial.eval c) hab
    simp [hnum0, hden] at h1
  · intro hden
    exact ⟨f.num, f.denom, hden, (RatFunc.num_div_denom f).symm⟩

lemma poly_mem_soOddRegAt (c : ℂ) (p : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p ∈ SoOddRegAt c :=
  ⟨p, 1, by simp, by simp⟩

lemma X_mem_soOddRegAt (c : ℂ) : (RatFunc.X : RatFunc ℂ) ∈ SoOddRegAt c :=
  poly_mem_soOddRegAt c Polynomial.X

/-- Uniformizer $X - c$ inside `SoOddRegAt c`. -/
noncomputable def soOddUnif (c : ℂ) : SoOddRegAt c :=
  ⟨RatFunc.X - algebraMap ℂ (RatFunc ℂ) c,
    ⟨Polynomial.X - Polynomial.C c, 1, by simp, by simp⟩⟩

@[simp]
lemma soOddUnif_val (c : ℂ) :
    (soOddUnif c : RatFunc ℂ) = RatFunc.X - algebraMap ℂ (RatFunc ℂ) c := rfl

lemma soOddUnif_ne_zero (c : ℂ) : (soOddUnif c : RatFunc ℂ) ≠ 0 := by
  have h : (soOddUnif c : RatFunc ℂ) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C c) := by
    rw [soOddUnif_val, map_sub]; rfl
  rw [h]
  exact ratFunc_algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)

/-- Evaluation `ℂ`-algebra homomorphism `soOddEvAt c : SoOddRegAt c →ₐ[ℂ] ℂ`. -/
noncomputable def soOddEvAt (c : ℂ) : SoOddRegAt c →ₐ[ℂ] ℂ where
  toFun f := f.1.num.eval c / f.1.denom.eval c
  map_one' := by
    have hden : (1 : RatFunc ℂ).denom.eval c ≠ 0 :=
      (mem_soOddRegAt_iff_denom_eval_ne_zero c 1).mp (SoOddRegAt c).one_mem
    have hpoly : (1 : RatFunc ℂ).num = (1 : RatFunc ℂ).denom := by
      have hd0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (1 : RatFunc ℂ).denom ≠ 0 :=
        ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero (1 : RatFunc ℂ))
      have heq := RatFunc.num_div_denom (1 : RatFunc ℂ)
      exact RatFunc.algebraMap_injective ℂ ((div_eq_one_iff_eq hd0).mp heq)
    change (1 : RatFunc ℂ).num.eval c / (1 : RatFunc ℂ).denom.eval c = 1
    rw [hpoly, div_self hden]
  map_mul' f g := by
    have hf : f.1.denom.eval c ≠ 0 := (mem_soOddRegAt_iff_denom_eval_ne_zero c f.1).mp f.2
    have hg : g.1.denom.eval c ≠ 0 := (mem_soOddRegAt_iff_denom_eval_ne_zero c g.1).mp g.2
    have hfg : (f.1 * g.1).denom.eval c ≠ 0 :=
      (mem_soOddRegAt_iff_denom_eval_ne_zero c (f.1 * g.1)).mp ((SoOddRegAt c).mul_mem f.2 g.2)
    have heval := congrArg (Polynomial.eval c) (RatFunc.num_denom_mul f.1 g.1)
    simp only [Polynomial.eval_mul] at heval
    change (f.1 * g.1).num.eval c / (f.1 * g.1).denom.eval c =
      (f.1.num.eval c / f.1.denom.eval c) * (g.1.num.eval c / g.1.denom.eval c)
    field_simp [hf, hg, hfg]
    linear_combination heval
  map_zero' := by
    change (0 : RatFunc ℂ).num.eval c / (0 : RatFunc ℂ).denom.eval c = 0
    have hnum : (0 : RatFunc ℂ).num = 0 := by
      have hd0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (0 : RatFunc ℂ).denom ≠ 0 :=
        ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero (0 : RatFunc ℂ))
      have h0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (0 : RatFunc ℂ).num = 0 :=
        (div_eq_zero_iff.mp (RatFunc.num_div_denom (0 : RatFunc ℂ))).resolve_right hd0
      exact RatFunc.algebraMap_injective ℂ (h0.trans (map_zero _).symm)
    rw [hnum, Polynomial.eval_zero, zero_div]
  map_add' f g := by
    have hf : f.1.denom.eval c ≠ 0 := (mem_soOddRegAt_iff_denom_eval_ne_zero c f.1).mp f.2
    have hg : g.1.denom.eval c ≠ 0 := (mem_soOddRegAt_iff_denom_eval_ne_zero c g.1).mp g.2
    have hfg : (f.1 + g.1).denom.eval c ≠ 0 :=
      (mem_soOddRegAt_iff_denom_eval_ne_zero c (f.1 + g.1)).mp ((SoOddRegAt c).add_mem f.2 g.2)
    have heval := congrArg (Polynomial.eval c) (RatFunc.num_denom_add f.1 g.1)
    simp only [Polynomial.eval_mul, Polynomial.eval_add] at heval
    change (f.1 + g.1).num.eval c / (f.1 + g.1).denom.eval c =
      f.1.num.eval c / f.1.denom.eval c + g.1.num.eval c / g.1.denom.eval c
    field_simp [hf, hg, hfg]
    linear_combination heval
  commutes' z := by
    have hz : (algebraMap ℂ (RatFunc ℂ) z).denom.eval c ≠ 0 :=
      (mem_soOddRegAt_iff_denom_eval_ne_zero c _).mp ((SoOddRegAt c).algebraMap_mem z)
    have hd0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (algebraMap ℂ (RatFunc ℂ) z).denom ≠ 0 :=
      ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have hpoly : (algebraMap ℂ (RatFunc ℂ) z).num =
        Polynomial.C z * (algebraMap ℂ (RatFunc ℂ) z).denom := by
      apply RatFunc.algebraMap_injective ℂ
      rw [map_mul]
      have heq := RatFunc.num_div_denom (algebraMap ℂ (RatFunc ℂ) z)
      exact (div_eq_iff hd0).mp heq
    change (algebraMap ℂ (RatFunc ℂ) z).num.eval c / (algebraMap ℂ (RatFunc ℂ) z).denom.eval c = z
    rw [hpoly, Polynomial.eval_mul, Polynomial.eval_C, mul_div_cancel_right₀ z hz]

private lemma soOddEvAt_apply (c : ℂ) (f : SoOddRegAt c) :
    soOddEvAt c f = f.1.num.eval c / f.1.denom.eval c := rfl

lemma soOddEvAt_div (c : ℂ) (p q : Polynomial ℂ) (hq : q.eval c ≠ 0) :
    soOddEvAt c ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q, ⟨p, q, hq, rfl⟩⟩ = p.eval c / q.eval c := by
  set f : RatFunc ℂ :=
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q
  have hf : f.denom.eval c ≠ 0 := (mem_soOddRegAt_iff_denom_eval_ne_zero c f).mp ⟨p, q, hq, rfl⟩
  have hq0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
    ratFunc_algebraMap_ne_zero fun h0 ↦ hq (by simp [h0])
  have hd0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom ≠ 0 :=
    ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hpoly : f.num * q = p * f.denom := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hd0 hq0).mp (RatFunc.num_div_denom f)
  have heval := congrArg (Polynomial.eval c) hpoly
  simp only [Polynomial.eval_mul] at heval
  rw [soOddEvAt_apply]
  change f.num.eval c / f.denom.eval c = p.eval c / q.eval c
  rw [div_eq_div_iff hf hq]
  exact heval

@[simp]
lemma soOddEvAt_poly (c : ℂ) (p : Polynomial ℂ) :
    soOddEvAt c ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p, poly_mem_soOddRegAt c p⟩ = p.eval c := by
  have h := soOddEvAt_div c p 1 (by simp)
  simpa using h

@[simp]
lemma soOddEvAt_X (c : ℂ) : soOddEvAt c ⟨RatFunc.X, X_mem_soOddRegAt c⟩ = c := by
  simpa using soOddEvAt_poly c Polynomial.X

@[simp]
lemma soOddEvAt_unif (c : ℂ) : soOddEvAt c (soOddUnif c) = 0 := by
  have h : soOddUnif c = ⟨RatFunc.X, X_mem_soOddRegAt c⟩ - algebraMap ℂ (SoOddRegAt c) c := by
    ext; rfl
  rw [h, map_sub, soOddEvAt_X, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

lemma soOddEvAt_conj_real (t : ℝ) (f : SoOddRegAt (t : ℂ)) :
    ∃ hconj : soOddRatFuncConj f.1 ∈ SoOddRegAt (t : ℂ),
      soOddEvAt (t : ℂ) ⟨soOddRatFuncConj f.1, hconj⟩ = star (soOddEvAt (t : ℂ) f) := by
  obtain ⟨p, q, hq, hf⟩ := f.2
  have hqc : (soOddPolyConj q).eval (t : ℂ) ≠ 0 := by
    rw [soOddPolyConj_eval_real]; exact star_ne_zero.mpr hq
  have hcf : soOddRatFuncConj f.1 =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (soOddPolyConj p) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (soOddPolyConj q) := by
    rw [hf, map_div₀, soOddRatFuncConj_algebraMap, soOddRatFuncConj_algebraMap]
  refine ⟨⟨soOddPolyConj p, soOddPolyConj q, hqc, hcf⟩, ?_⟩
  have h1 : (⟨soOddRatFuncConj f.1, ⟨soOddPolyConj p, soOddPolyConj q, hqc, hcf⟩⟩ :
      SoOddRegAt (t : ℂ)) =
      ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (soOddPolyConj p) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (soOddPolyConj q),
        ⟨soOddPolyConj p, soOddPolyConj q, hqc, rfl⟩⟩ := Subtype.ext hcf
  have h2 : f = ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q, ⟨p, q, hq, rfl⟩⟩ := Subtype.ext hf
  rw [h1, soOddEvAt_div (t : ℂ) (soOddPolyConj p) (soOddPolyConj q) hqc, h2,
    soOddEvAt_div (t : ℂ) p q hq, soOddPolyConj_eval_real, soOddPolyConj_eval_real, star_div₀]

/-- `RatFunc.X` as a unit in `(SoOddRegAt c)ˣ` whenever `c ≠ 0`. -/
noncomputable def soOddRegXUnit (c : ℂ) (hc : c ≠ 0) : (SoOddRegAt c)ˣ where
  val := ⟨RatFunc.X, X_mem_soOddRegAt c⟩
  inv := ⟨(RatFunc.X : RatFunc ℂ)⁻¹, ⟨1, Polynomial.X, by simpa using hc, by simp⟩⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ RatFunc.X_ne_zero)
  inv_val := Subtype.ext (inv_mul_cancel₀ RatFunc.X_ne_zero)

@[simp]
lemma soOddRegXUnit_val (c : ℂ) (hc : c ≠ 0) :
    ((soOddRegXUnit c hc : SoOddRegAt c) : RatFunc ℂ) = RatFunc.X := rfl

lemma soOddRegXUnit_map_subtype (c : ℂ) (hc : c ≠ 0) :
    Units.map (SoOddRegAt c).val.toRingHom.toMonoidHom (soOddRegXUnit c hc) =
      soOddRatFuncXUnit := Units.ext rfl

lemma soOddRegXUnit_map_evAt (c : ℂ) (hc : c ≠ 0) :
    Units.map (soOddEvAt c).toRingHom.toMonoidHom (soOddRegXUnit c hc) = Units.mk0 c hc :=
  Units.ext (soOddEvAt_X c)

/-- Polynomial 1-jet at `c : ℂ`, evaluating at `c + ε ∈ ℂ[ε]`. -/
noncomputable def soOddPolyJet (c : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ[ε] :=
  Polynomial.aeval (TrivSqZeroExt.inl c + ε)

@[simp]
lemma soOddPolyJet_fst (c : ℂ) (p : Polynomial ℂ) :
    TrivSqZeroExt.fst (soOddPolyJet c p) = p.eval c := by
  have h : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (soOddPolyJet c) = Polynomial.aeval c := by
    apply Polynomial.algHom_ext
    simp [soOddPolyJet]
  exact congrArg (fun f : Polynomial ℂ →ₐ[ℂ] ℂ ↦ f p) h

lemma soOddDual_isUnit_of_fst_ne_zero {x : ℂ[ε]} (hx : TrivSqZeroExt.fst x ≠ 0) :
    IsUnit x := by
  refine ⟨⟨x, TrivSqZeroExt.inl (TrivSqZeroExt.fst x)⁻¹ -
      TrivSqZeroExt.inr (TrivSqZeroExt.snd x / (TrivSqZeroExt.fst x ^ 2)), ?_, ?_⟩, rfl⟩
  · apply TrivSqZeroExt.ext
    · simp [mul_inv_cancel₀ hx]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_sub, TrivSqZeroExt.snd_one]
      field_simp [hx]; ring
  · apply TrivSqZeroExt.ext
    · simp [inv_mul_cancel₀ hx]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_sub, TrivSqZeroExt.snd_one]
      field_simp [hx]; ring

/-- Unit `1 + ε` in `ℂ[ε]ˣ`. -/
noncomputable def soOddDualUnit : ℂ[ε]ˣ :=
  (soOddDual_isUnit_of_fst_ne_zero (x := TrivSqZeroExt.inl (1 : ℂ) + ε) (by simp)).unit

@[simp]
lemma soOddDualUnit_val : (soOddDualUnit : ℂ[ε]) = TrivSqZeroExt.inl (1 : ℂ) + ε := rfl

@[simp]
lemma soOddDualUnit_zpow_fst (k : ℤ) :
    TrivSqZeroExt.fst ((soOddDualUnit ^ k : ℂ[ε]ˣ) : ℂ[ε]) = 1 := by
  have h1 : Units.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.toMonoidHom soOddDualUnit = 1 :=
    Units.ext (by simp [soOddDualUnit])
  change ((Units.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.toMonoidHom
    (soOddDualUnit ^ k) : ℂˣ) : ℂ) = 1
  rw [map_zpow, h1, one_zpow, Units.val_one]

@[simp]
lemma soOddDualUnit_zpow_snd (k : ℤ) :
    TrivSqZeroExt.snd ((soOddDualUnit ^ k : ℂ[ε]ˣ) : ℂ[ε]) = (k : ℂ) := by
  have hnat : ∀ n : ℕ, TrivSqZeroExt.snd ((soOddDualUnit ^ n : ℂ[ε]ˣ) : ℂ[ε]) = (n : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, DualNumber.snd_mul]
      have hfst : TrivSqZeroExt.fst ((soOddDualUnit ^ n : ℂ[ε]ˣ) : ℂ[ε]) = 1 := by
        rw [← zpow_natCast]; exact soOddDualUnit_zpow_fst (n : ℤ)
      rw [hfst, ih]
      simp [soOddDualUnit, add_comm]
  rcases k with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]; exact hnat n
  · have hmul : ((soOddDualUnit ^ (Int.negSucc n) : ℂ[ε]ˣ) : ℂ[ε]) *
        ((soOddDualUnit ^ (n + 1) : ℂ[ε]ˣ) : ℂ[ε]) = 1 := by
      rw [← Units.val_mul, ← zpow_natCast, ← zpow_add]
      have h0 : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
      rw [h0, zpow_zero, Units.val_one]
    have hsnd := congrArg TrivSqZeroExt.snd hmul
    rw [DualNumber.snd_mul, soOddDualUnit_zpow_fst,
      show TrivSqZeroExt.fst ((soOddDualUnit ^ (n + 1) : ℂ[ε]ˣ) : ℂ[ε]) = 1 from by
        rw [← zpow_natCast]; exact soOddDualUnit_zpow_fst ((n + 1 : ℕ) : ℤ),
      hnat (n + 1), TrivSqZeroExt.snd_one] at hsnd
    push_cast at hsnd ⊢
    linear_combination hsnd

/-- 1-jet homomorphism `soOddJetAt c : SoOddRegAt c →ₐ[ℂ] ℂ[ε]` sending `X ↦ c + ε`. -/
noncomputable def soOddJetAt (c : ℂ) : SoOddRegAt c →ₐ[ℂ] ℂ[ε] where
  toFun f :=
    soOddPolyJet c f.1.num *
      (((soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c f.1.denom) (by
        rw [soOddPolyJet_fst]
        exact (mem_soOddRegAt_iff_denom_eval_ne_zero c f.1).mp f.2)).unit⁻¹ : ℂ[ε]ˣ) : ℂ[ε])
  map_one' := by
    have hpoly : (1 : RatFunc ℂ).num = (1 : RatFunc ℂ).denom := by
      have hd0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (1 : RatFunc ℂ).denom ≠ 0 :=
        ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero (1 : RatFunc ℂ))
      exact RatFunc.algebraMap_injective ℂ ((div_eq_one_iff_eq hd0).mp (RatFunc.num_div_denom 1))
    set h1 := soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c (1 : RatFunc ℂ).denom) (by
      rw [soOddPolyJet_fst]
      exact (mem_soOddRegAt_iff_denom_eval_ne_zero c 1).mp (SoOddRegAt c).one_mem)
    set u := h1.unit
    have hu : (u : ℂ[ε]) = soOddPolyJet c (1 : RatFunc ℂ).denom := h1.unit_spec
    change soOddPolyJet c (1 : RatFunc ℂ).num * ((u⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) = 1
    rw [hpoly, ← hu]
    exact u.mul_inv
  map_mul' f g := by
    set hfU := soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c f.1.denom) (by
      rw [soOddPolyJet_fst]; exact (mem_soOddRegAt_iff_denom_eval_ne_zero c f.1).mp f.2)
    set hgU := soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c g.1.denom) (by
      rw [soOddPolyJet_fst]; exact (mem_soOddRegAt_iff_denom_eval_ne_zero c g.1).mp g.2)
    set hfgU := soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c (f.1 * g.1).denom) (by
      rw [soOddPolyJet_fst]
      exact (mem_soOddRegAt_iff_denom_eval_ne_zero c _).mp ((SoOddRegAt c).mul_mem f.2 g.2))
    set uf := hfU.unit
    set ug := hgU.unit
    set ufg := hfgU.unit
    have huf : (uf : ℂ[ε]) = soOddPolyJet c f.1.denom := hfU.unit_spec
    have hug : (ug : ℂ[ε]) = soOddPolyJet c g.1.denom := hgU.unit_spec
    have hufg : (ufg : ℂ[ε]) = soOddPolyJet c (f.1 * g.1).denom := hfgU.unit_spec
    have hrel : soOddPolyJet c (f.1 * g.1).num * ((uf : ℂ[ε]) * (ug : ℂ[ε])) =
        soOddPolyJet c f.1.num * soOddPolyJet c g.1.num * (ufg : ℂ[ε]) := by
      have h := congrArg (soOddPolyJet c) (RatFunc.num_denom_mul f.1 g.1)
      simpa only [map_mul, ← huf, ← hug, ← hufg] using h
    have h1 : (ufg : ℂ[ε]) * (uf : ℂ[ε]) * (ug : ℂ[ε]) *
        (soOddPolyJet c (f.1 * g.1).num * (ufg⁻¹ : ℂ[ε]ˣ)) =
      (ufg : ℂ[ε]) * (uf : ℂ[ε]) * (ug : ℂ[ε]) *
        ((soOddPolyJet c f.1.num * (uf⁻¹ : ℂ[ε]ˣ)) *
          (soOddPolyJet c g.1.num * (ug⁻¹ : ℂ[ε]ˣ))) := by
      have hc1 : (ufg : ℂ[ε]) * (ufg⁻¹ : ℂ[ε]ˣ) = 1 := ufg.mul_inv
      have hc2 : (uf : ℂ[ε]) * (uf⁻¹ : ℂ[ε]ˣ) = 1 := uf.mul_inv
      have hc3 : (ug : ℂ[ε]) * (ug⁻¹ : ℂ[ε]ˣ) = 1 := ug.mul_inv
      calc (ufg : ℂ[ε]) * (uf : ℂ[ε]) * (ug : ℂ[ε]) *
            (soOddPolyJet c (f.1 * g.1).num * (ufg⁻¹ : ℂ[ε]ˣ))
          = ((ufg : ℂ[ε]) * (ufg⁻¹ : ℂ[ε]ˣ)) *
            (soOddPolyJet c (f.1 * g.1).num * ((uf : ℂ[ε]) * (ug : ℂ[ε]))) := by ring
        _ = soOddPolyJet c f.1.num * soOddPolyJet c g.1.num * (ufg : ℂ[ε]) := by
            rw [hc1, one_mul, hrel]
        _ = (ufg : ℂ[ε]) * (uf : ℂ[ε]) * (ug : ℂ[ε]) *
            ((soOddPolyJet c f.1.num * (uf⁻¹ : ℂ[ε]ˣ)) *
              (soOddPolyJet c g.1.num * (ug⁻¹ : ℂ[ε]ˣ))) := by
            calc soOddPolyJet c f.1.num * soOddPolyJet c g.1.num * (ufg : ℂ[ε])
                = soOddPolyJet c f.1.num * soOddPolyJet c g.1.num * (ufg : ℂ[ε]) *
                  ((uf : ℂ[ε]) * (uf⁻¹ : ℂ[ε]ˣ)) * ((ug : ℂ[ε]) * (ug⁻¹ : ℂ[ε]ˣ)) := by
                    rw [hc2, hc3, mul_one, mul_one]
              _ = _ := by ring
    have h2 := congrArg ((((ufg * uf * ug)⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) * ·) h1
    have hinv : (((ufg * uf * ug)⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) *
        ((ufg : ℂ[ε]) * (uf : ℂ[ε]) * (ug : ℂ[ε])) = 1 := by
      have := congrArg Units.val (inv_mul_cancel (ufg * uf * ug))
      simpa only [Units.val_mul, Units.val_one, mul_assoc] using this
    change soOddPolyJet c (f.1 * g.1).num * (ufg⁻¹ : ℂ[ε]ˣ) =
      (soOddPolyJet c f.1.num * (uf⁻¹ : ℂ[ε]ˣ)) * (soOddPolyJet c g.1.num * (ug⁻¹ : ℂ[ε]ˣ))
    simpa only [← mul_assoc, hinv, one_mul] using h2
  map_zero' := by
    have hnum : (0 : RatFunc ℂ).num = 0 := by
      have hd0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (0 : RatFunc ℂ).denom ≠ 0 :=
        ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero (0 : RatFunc ℂ))
      have h0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (0 : RatFunc ℂ).num = 0 :=
        (div_eq_zero_iff.mp (RatFunc.num_div_denom 0)).resolve_right hd0
      exact RatFunc.algebraMap_injective ℂ (h0.trans (map_zero _).symm)
    change soOddPolyJet c (0 : RatFunc ℂ).num * _ = 0
    rw [hnum, map_zero, zero_mul]
  map_add' f g := by
    set hfU := soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c f.1.denom) (by
      rw [soOddPolyJet_fst]; exact (mem_soOddRegAt_iff_denom_eval_ne_zero c f.1).mp f.2)
    set hgU := soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c g.1.denom) (by
      rw [soOddPolyJet_fst]; exact (mem_soOddRegAt_iff_denom_eval_ne_zero c g.1).mp g.2)
    set hfgU := soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c (f.1 + g.1).denom) (by
      rw [soOddPolyJet_fst]
      exact (mem_soOddRegAt_iff_denom_eval_ne_zero c _).mp ((SoOddRegAt c).add_mem f.2 g.2))
    set uf := hfU.unit
    set ug := hgU.unit
    set ufg := hfgU.unit
    have huf : (uf : ℂ[ε]) = soOddPolyJet c f.1.denom := hfU.unit_spec
    have hug : (ug : ℂ[ε]) = soOddPolyJet c g.1.denom := hgU.unit_spec
    have hufg : (ufg : ℂ[ε]) = soOddPolyJet c (f.1 + g.1).denom := hfgU.unit_spec
    have hrel : soOddPolyJet c (f.1 + g.1).num * ((uf : ℂ[ε]) * (ug : ℂ[ε])) =
        (soOddPolyJet c f.1.num * (ug : ℂ[ε]) + (uf : ℂ[ε]) * soOddPolyJet c g.1.num) *
          (ufg : ℂ[ε]) := by
      have h := congrArg (soOddPolyJet c) (RatFunc.num_denom_add f.1 g.1)
      simpa only [map_mul, map_add, ← huf, ← hug, ← hufg] using h
    have h1 : (ufg : ℂ[ε]) * (uf : ℂ[ε]) * (ug : ℂ[ε]) *
        (soOddPolyJet c (f.1 + g.1).num * (ufg⁻¹ : ℂ[ε]ˣ)) =
      (ufg : ℂ[ε]) * (uf : ℂ[ε]) * (ug : ℂ[ε]) *
        (soOddPolyJet c f.1.num * (uf⁻¹ : ℂ[ε]ˣ) + soOddPolyJet c g.1.num * (ug⁻¹ : ℂ[ε]ˣ)) := by
      have hc1 : (ufg : ℂ[ε]) * (ufg⁻¹ : ℂ[ε]ˣ) = 1 := ufg.mul_inv
      have hc2 : (uf : ℂ[ε]) * (uf⁻¹ : ℂ[ε]ˣ) = 1 := uf.mul_inv
      have hc3 : (ug : ℂ[ε]) * (ug⁻¹ : ℂ[ε]ˣ) = 1 := ug.mul_inv
      calc (ufg : ℂ[ε]) * (uf : ℂ[ε]) * (ug : ℂ[ε]) *
            (soOddPolyJet c (f.1 + g.1).num * (ufg⁻¹ : ℂ[ε]ˣ))
          = ((ufg : ℂ[ε]) * (ufg⁻¹ : ℂ[ε]ˣ)) *
            (soOddPolyJet c (f.1 + g.1).num * ((uf : ℂ[ε]) * (ug : ℂ[ε]))) := by ring
        _ = (soOddPolyJet c f.1.num * (ug : ℂ[ε]) + (uf : ℂ[ε]) * soOddPolyJet c g.1.num) *
            (ufg : ℂ[ε]) := by rw [hc1, one_mul, hrel]
        _ = (ufg : ℂ[ε]) * (ug : ℂ[ε]) * soOddPolyJet c f.1.num * ((uf : ℂ[ε]) * (uf⁻¹ : ℂ[ε]ˣ)) +
            (ufg : ℂ[ε]) * (uf : ℂ[ε]) * soOddPolyJet c g.1.num *
              ((ug : ℂ[ε]) * (ug⁻¹ : ℂ[ε]ˣ)) := by
            rw [hc2, hc3]; ring
        _ = _ := by ring
    have h2 := congrArg ((((ufg * uf * ug)⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) * ·) h1
    have hinv : (((ufg * uf * ug)⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) *
        ((ufg : ℂ[ε]) * (uf : ℂ[ε]) * (ug : ℂ[ε])) = 1 := by
      have := congrArg Units.val (inv_mul_cancel (ufg * uf * ug))
      simpa only [Units.val_mul, Units.val_one, mul_assoc] using this
    change soOddPolyJet c (f.1 + g.1).num * (ufg⁻¹ : ℂ[ε]ˣ) =
      soOddPolyJet c f.1.num * (uf⁻¹ : ℂ[ε]ˣ) + soOddPolyJet c g.1.num * (ug⁻¹ : ℂ[ε]ˣ)
    simpa only [← mul_assoc, hinv, one_mul] using h2
  commutes' z := by
    have hd0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (algebraMap ℂ (RatFunc ℂ) z).denom ≠ 0 :=
      ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have hpoly : (algebraMap ℂ (RatFunc ℂ) z).num =
        Polynomial.C z * (algebraMap ℂ (RatFunc ℂ) z).denom := by
      apply RatFunc.algebraMap_injective ℂ
      rw [map_mul]
      exact (div_eq_iff hd0).mp (RatFunc.num_div_denom (algebraMap ℂ (RatFunc ℂ) z))
    set hzU := soOddDual_isUnit_of_fst_ne_zero
      (x := soOddPolyJet c (algebraMap ℂ (RatFunc ℂ) z).denom) (by
        rw [soOddPolyJet_fst]
        exact (mem_soOddRegAt_iff_denom_eval_ne_zero c _).mp ((SoOddRegAt c).algebraMap_mem z))
    set uz := hzU.unit
    have huz : (uz : ℂ[ε]) = soOddPolyJet c (algebraMap ℂ (RatFunc ℂ) z).denom := hzU.unit_spec
    change soOddPolyJet c (algebraMap ℂ (RatFunc ℂ) z).num * ((uz⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) = _
    rw [hpoly, map_mul, mul_assoc, ← huz, uz.mul_inv, mul_one]
    simp [soOddPolyJet]

private lemma soOddJetAt_apply (c : ℂ) (f : SoOddRegAt c) :
    soOddJetAt c f = soOddPolyJet c f.1.num *
      (((soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c f.1.denom) (by
        rw [soOddPolyJet_fst]
        exact (mem_soOddRegAt_iff_denom_eval_ne_zero c f.1).mp f.2)).unit⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) := rfl

lemma soOddJetAt_fst (c : ℂ) (f : SoOddRegAt c) :
    TrivSqZeroExt.fst (soOddJetAt c f) = soOddEvAt c f := by
  set hU := soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c f.1.denom) (by
    rw [soOddPolyJet_fst]
    exact (mem_soOddRegAt_iff_denom_eval_ne_zero c f.1).mp f.2)
  set u := hU.unit
  have hfst_u : TrivSqZeroExt.fst (u : ℂ[ε]) = f.1.denom.eval c := by
    rw [hU.unit_spec, soOddPolyJet_fst]
  have hmul : TrivSqZeroExt.fst (u : ℂ[ε]) * TrivSqZeroExt.fst ((u⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) = 1 := by
    have := congrArg TrivSqZeroExt.fst u.mul_inv
    rwa [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one] at this
  have hinv : TrivSqZeroExt.fst ((u⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) = (f.1.denom.eval c)⁻¹ := by
    rw [hfst_u] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rw [soOddJetAt_apply, soOddEvAt_apply, TrivSqZeroExt.fst_mul, soOddPolyJet_fst, hinv,
    div_eq_mul_inv]

lemma soOddJetAt_poly (c : ℂ) (p : Polynomial ℂ) :
    soOddJetAt c ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p, poly_mem_soOddRegAt c p⟩ =
      soOddPolyJet c p := by
  set f : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) p
  set hU := soOddDual_isUnit_of_fst_ne_zero (x := soOddPolyJet c f.denom) (by
    rw [soOddPolyJet_fst]
    exact (mem_soOddRegAt_iff_denom_eval_ne_zero c f).mp (poly_mem_soOddRegAt c p))
  set u := hU.unit
  have hu : (u : ℂ[ε]) = soOddPolyJet c f.denom := hU.unit_spec
  have hd0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom ≠ 0 :=
    ratFunc_algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hpoly : f.num = p * f.denom := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul]
    exact (div_eq_iff hd0).mp (RatFunc.num_div_denom f)
  rw [soOddJetAt_apply]
  change soOddPolyJet c f.num * ((u⁻¹ : ℂ[ε]ˣ) : ℂ[ε]) = soOddPolyJet c p
  rw [hpoly, map_mul, mul_assoc, ← hu, u.mul_inv, mul_one]

lemma soOddRegXUnit_map_jetAt_one :
    Units.map (soOddJetAt 1).toRingHom.toMonoidHom (soOddRegXUnit 1 one_ne_zero) =
      soOddDualUnit := by
  apply Units.ext
  change soOddJetAt 1 ⟨RatFunc.X, X_mem_soOddRegAt 1⟩ = TrivSqZeroExt.inl 1 + ε
  have h := soOddJetAt_poly 1 Polynomial.X
  simpa [soOddPolyJet] using h

end LocalRing

/-! ### 3. Valuation, Pole-Clearing, and Dimension-Preserving Reduction -/

section DvrAndReduction

/-- Order of vanishing (or negative pole order) of `f : RatFunc ℂ` at `c : ℂ`. -/
noncomputable def soOddOrdAt (c : ℂ) (f : RatFunc ℂ) : ℤ :=
  (f.num.rootMultiplicity c : ℤ) - (f.denom.rootMultiplicity c : ℤ)

lemma soOddRegAt_isUnit_of_evAt_ne_zero {c : ℂ} {x : SoOddRegAt c} (hx : soOddEvAt c x ≠ 0) :
    IsUnit x := by
  have hden : x.1.denom.eval c ≠ 0 := (mem_soOddRegAt_iff_denom_eval_ne_zero c x.1).mp x.2
  have hnum : x.1.num.eval c ≠ 0 := by
    intro h0; apply hx
    rw [soOddEvAt_apply, h0, zero_div]
  have hx0 : x.1 ≠ 0 := by
    intro h0; apply hx; rw [show x = 0 from Subtype.ext h0, map_zero]
  have hinv_eq : x.1⁻¹ = algebraMap (Polynomial ℂ) (RatFunc ℂ) x.1.denom /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.1.num := by
    conv_lhs => rw [← RatFunc.num_div_denom x.1]
    rw [inv_div]
  refine ⟨⟨x, ⟨x.1⁻¹, ⟨x.1.denom, x.1.num, hnum, hinv_eq⟩⟩,
    Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

lemma soOddRegAt_dvd_unif_of_evAt_eq_zero {c : ℂ} {x : SoOddRegAt c} (hx : soOddEvAt c x = 0) :
    ∃ y : SoOddRegAt c, x = soOddUnif c * y := by
  have hden : x.1.denom.eval c ≠ 0 := (mem_soOddRegAt_iff_denom_eval_ne_zero c x.1).mp x.2
  have hnum : x.1.num.eval c = 0 := by
    rw [soOddEvAt_apply] at hx
    exact (div_eq_zero_iff.mp hx).resolve_right hden
  obtain ⟨p, hp⟩ := Polynomial.dvd_iff_isRoot.mpr hnum
  refine ⟨⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.1.denom, ⟨p, x.1.denom, hden, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change x.1 = (RatFunc.X - algebraMap ℂ (RatFunc ℂ) c) *
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) x.1.denom)
  have hu : RatFunc.X - algebraMap ℂ (RatFunc ℂ) c =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C c) := by
    rw [map_sub]; rfl
  rw [hu, ← mul_div_assoc, ← map_mul, ← hp, RatFunc.num_div_denom]

lemma soOddRatFunc_eq_unif_zpow_mul_unit (c : ℂ) {f : RatFunc ℂ} (hf : f ≠ 0) :
    ∃ u : (SoOddRegAt c)ˣ,
      f = (soOddUnif c : RatFunc ℂ) ^ (soOddOrdAt c f) * ((u : SoOddRegAt c) : RatFunc ℂ) := by
  have hnum0 : f.num ≠ 0 := by
    intro h0; apply hf; rw [← RatFunc.num_div_denom f, h0, map_zero, zero_div]
  have hden0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  obtain ⟨p₀, hp₀, hpndvd⟩ := f.num.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hnum0 c
  obtain ⟨q₀, hq₀, hqndvd⟩ := f.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hden0 c
  have hp0 : p₀.eval c ≠ 0 := fun h ↦ hpndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hq0 : q₀.eval c ≠ 0 := fun h ↦ hqndvd (Polynomial.dvd_iff_isRoot.mpr h)
  let uval : SoOddRegAt c :=
    ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p₀ / algebraMap (Polynomial ℂ) (RatFunc ℂ) q₀,
      ⟨p₀, q₀, hq0, rfl⟩⟩
  have hu_ne : soOddEvAt c uval ≠ 0 := by
    rw [soOddEvAt_div c p₀ q₀ hq0]
    exact div_ne_zero hp0 hq0
  obtain ⟨u, hu⟩ := soOddRegAt_isUnit_of_evAt_ne_zero hu_ne
  refine ⟨u, ?_⟩
  rw [hu]
  have hunif : (soOddUnif c : RatFunc ℂ) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C c) := by
    rw [soOddUnif_val, map_sub]; rfl
  have hunif0 : (soOddUnif c : RatFunc ℂ) ≠ 0 := soOddUnif_ne_zero c
  calc f = algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num /
            algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom := (RatFunc.num_div_denom f).symm
    _ = (algebraMap (Polynomial ℂ) (RatFunc ℂ) ((Polynomial.X - Polynomial.C c) ^
            f.num.rootMultiplicity c) * algebraMap (Polynomial ℂ) (RatFunc ℂ) p₀) /
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) ((Polynomial.X - Polynomial.C c) ^
            f.denom.rootMultiplicity c) * algebraMap (Polynomial ℂ) (RatFunc ℂ) q₀) := by
          conv_lhs => rw [hp₀, hq₀]
          rw [map_mul, map_mul]
    _ = ((soOddUnif c : RatFunc ℂ) ^ f.num.rootMultiplicity c /
          (soOddUnif c : RatFunc ℂ) ^ f.denom.rootMultiplicity c) * (uval : RatFunc ℂ) := by
          rw [map_pow, map_pow, ← hunif, div_mul_div_comm]
    _ = (soOddUnif c : RatFunc ℂ) ^ (soOddOrdAt c f) * (uval : RatFunc ℂ) := by
          rw [soOddOrdAt, zpow_sub₀ hunif0, zpow_natCast, zpow_natCast]

lemma soOddOrdAt_nonneg_of_mem_regAt {c : ℂ} {f : RatFunc ℂ} (hf : f ∈ SoOddRegAt c) :
    0 ≤ soOddOrdAt c f := by
  have hden : f.denom.eval c ≠ 0 := (mem_soOddRegAt_iff_denom_eval_ne_zero c f).mp hf
  have hm : f.denom.rootMultiplicity c = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h ↦ (hden h).elim
  simp [soOddOrdAt, hm]

lemma mem_soOddRegAt_of_ordAt_nonneg {c : ℂ} {f : RatFunc ℂ} (hf : f ≠ 0)
    (hord : 0 ≤ soOddOrdAt c f) : f ∈ SoOddRegAt c := by
  obtain ⟨u, hu⟩ := soOddRatFunc_eq_unif_zpow_mul_unit c hf
  obtain ⟨k, hk⟩ : ∃ k : ℕ, soOddOrdAt c f = (k : ℤ) := ⟨(soOddOrdAt c f).toNat, by omega⟩
  rw [hu, hk, zpow_natCast]
  exact (SoOddRegAt c).mul_mem ((SoOddRegAt c).pow_mem (soOddUnif c).2 k) (u : SoOddRegAt c).2

lemma soOddOrdAt_unif_zpow_mul {c : ℂ} {f : RatFunc ℂ} (hf : f ≠ 0) (k : ℤ) :
    soOddOrdAt c ((soOddUnif c : RatFunc ℂ) ^ k * f) = k + soOddOrdAt c f := by
  obtain ⟨u, hu⟩ := soOddRatFunc_eq_unif_zpow_mul_unit c hf
  set g : RatFunc ℂ := (soOddUnif c : RatFunc ℂ) ^ k * f
  have hg0 : g ≠ 0 := mul_ne_zero (zpow_ne_zero k (soOddUnif_ne_zero c)) hf
  obtain ⟨v, hv⟩ := soOddRatFunc_eq_unif_zpow_mul_unit c hg0
  have hrel : (soOddUnif c : RatFunc ℂ) ^ (k + soOddOrdAt c f) * ((u : SoOddRegAt c) : RatFunc ℂ) =
      (soOddUnif c : RatFunc ℂ) ^ (soOddOrdAt c g) * ((v : SoOddRegAt c) : RatFunc ℂ) := by
    rw [zpow_add₀ (soOddUnif_ne_zero c), mul_assoc, ← hu]
    exact hv
  have hdiff : (soOddUnif c : RatFunc ℂ) ^ (soOddOrdAt c g - (k + soOddOrdAt c f)) =
      ((u * v⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c).1 := by
    have heq : (soOddUnif c : RatFunc ℂ) ^ (soOddOrdAt c g - (k + soOddOrdAt c f)) *
        ((v : SoOddRegAt c) : RatFunc ℂ) = ((u : SoOddRegAt c) : RatFunc ℂ) := by
      rw [zpow_sub₀ (soOddUnif_ne_zero c), div_mul_eq_mul_div, ← hrel]
      exact mul_div_cancel_left₀ _ (zpow_ne_zero _ (soOddUnif_ne_zero c))
    have hmul := congrArg (· * ((v⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c).1) heq
    have hvv : ((v : SoOddRegAt c) : RatFunc ℂ) * ((v⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c).1 = 1 :=
      congrArg Subtype.val v.mul_inv
    rw [mul_assoc, hvv, mul_one] at hmul
    exact hmul
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < k + soOddOrdAt c f - soOddOrdAt c g := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k + soOddOrdAt c f - soOddOrdAt c g = (m + 1 : ℕ) :=
      ⟨(k + soOddOrdAt c f - soOddOrdAt c g - 1).toNat, by omega⟩
    have hinv : (soOddUnif c : RatFunc ℂ) ^ (m + 1) =
        ((v * u⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c).1 := by
      have := congrArg Inv.inv hdiff
      rw [← zpow_neg, show -(soOddOrdAt c g - (k + soOddOrdAt c f)) =
          k + soOddOrdAt c f - soOddOrdAt c g by ring, hm, zpow_natCast] at this
      have huv : (((u * v⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) : RatFunc ℂ)⁻¹ =
          ((v * u⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c).1 := by
        apply inv_eq_of_mul_eq_one_right
        have := congrArg Subtype.val ((u * v⁻¹).mul_inv)
        simpa [mul_inv_rev] using this
      exact this.trans huv
    have hsub : (soOddUnif c) ^ (m + 1) = ((v * u⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) :=
      Subtype.ext (by simpa using hinv)
    have hev := congrArg (soOddEvAt c) hsub
    rw [map_pow, soOddEvAt_unif, zero_pow (Nat.succ_ne_zero m)] at hev
    have hunit := (Units.map (soOddEvAt c).toRingHom.toMonoidHom (v * u⁻¹)).ne_zero
    exact hunit hev.symm
  · have hpos : 0 < soOddOrdAt c g - (k + soOddOrdAt c f) := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, soOddOrdAt c g - (k + soOddOrdAt c f) = (m + 1 : ℕ) :=
      ⟨(soOddOrdAt c g - (k + soOddOrdAt c f) - 1).toNat, by omega⟩
    rw [hm, zpow_natCast] at hdiff
    have hsub : (soOddUnif c) ^ (m + 1) = ((u * v⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) :=
      Subtype.ext (by simpa using hdiff)
    have hev := congrArg (soOddEvAt c) hsub
    rw [map_pow, soOddEvAt_unif, zero_pow (Nat.succ_ne_zero m)] at hev
    have hunit := (Units.map (soOddEvAt c).toRingHom.toMonoidHom (u * v⁻¹)).ne_zero
    exact hunit hev.symm

/-- Pole-clearing for any nonzero finite family `v : ι → RatFunc ℂ`: scales `v` by a power of
`X - c` into `ι → SoOddRegAt c` with nonzero evaluation at `c`. -/
lemma exists_soOddClearPoles {ι : Type*} [Finite ι] (c : ℂ) {v : ι → RatFunc ℂ} (hv : v ≠ 0) :
    ∃ (m : ℤ) (u : ι → SoOddRegAt c),
      (∀ x, v x = (soOddUnif c : RatFunc ℂ) ^ m * (u x : RatFunc ℂ)) ∧
      ∃ x₀, soOddEvAt c (u x₀) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter (fun x ↦ v x ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, v x₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  let m : ℤ := S.inf' hS (fun x ↦ soOddOrdAt c (v x))
  obtain ⟨x₀, hx₀S, hx₀m⟩ := Finset.exists_mem_eq_inf' hS (fun x ↦ soOddOrdAt c (v x))
  have hx₀0 : v x₀ ≠ 0 := (Finset.mem_filter.mp hx₀S).2
  have hmem : ∀ x, (soOddUnif c : RatFunc ℂ) ^ (-m) * v x ∈ SoOddRegAt c := fun x ↦ by
    by_cases hvx : v x = 0
    · rw [hvx, mul_zero]; exact (SoOddRegAt c).zero_mem
    · refine mem_soOddRegAt_of_ordAt_nonneg
        (mul_ne_zero (zpow_ne_zero _ (soOddUnif_ne_zero c)) hvx) ?_
      rw [soOddOrdAt_unif_zpow_mul hvx (-m)]
      have hle : m ≤ soOddOrdAt c (v x) :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx⟩)
      omega
  refine ⟨m, fun x ↦ ⟨(soOddUnif c : RatFunc ℂ) ^ (-m) * v x, hmem x⟩, fun x ↦ ?_, x₀, ?_⟩
  · dsimp only
    rw [← mul_assoc, ← zpow_add₀ (soOddUnif_ne_zero c), add_neg_cancel, zpow_zero, one_mul]
  · intro hev0
    obtain ⟨y, hy⟩ := soOddRegAt_dvd_unif_of_evAt_eq_zero hev0
    have hy0 : (y : RatFunc ℂ) ≠ 0 := by
      intro h0
      have h1 := congrArg Subtype.val hy
      simp only [Subalgebra.coe_mul, h0, mul_zero] at h1
      exact mul_ne_zero (zpow_ne_zero _ (soOddUnif_ne_zero c)) hx₀0 h1
    have hord1 : soOddOrdAt c ((soOddUnif c : RatFunc ℂ) ^ (-m) * v x₀) = 0 := by
      rw [soOddOrdAt_unif_zpow_mul hx₀0 (-m), ← hx₀m]; ring
    have hord2 : soOddOrdAt c ((soOddUnif c : RatFunc ℂ) ^ (-m) * v x₀) =
        1 + soOddOrdAt c (y : RatFunc ℂ) := by
      have h1 : (soOddUnif c : RatFunc ℂ) ^ (-m) * v x₀ =
          (soOddUnif c : RatFunc ℂ) ^ (1 : ℤ) * (y : RatFunc ℂ) := by
        simpa using congrArg Subtype.val hy
      rw [h1, soOddOrdAt_unif_zpow_mul hy0 1]
    have hynonneg : 0 ≤ soOddOrdAt c (y : RatFunc ℂ) := soOddOrdAt_nonneg_of_mem_regAt y.2
    omega

/-- Pole-clearing for any nonzero matrix `A : Matrix ι κ (RatFunc ℂ)`. -/
lemma exists_soOddClearPoles_matrix {ι κ : Type*} [Finite ι] [Finite κ] (c : ℂ)
    {A : Matrix ι κ (RatFunc ℂ)} (hA : A ≠ 0) :
    ∃ (m : ℤ) (B : Matrix ι κ (SoOddRegAt c)),
      A = (soOddUnif c : RatFunc ℂ) ^ m • B.map Subtype.val ∧
      B.map (soOddEvAt c) ≠ 0 := by
  have hne : (fun p : ι × κ ↦ A p.1 p.2) ≠ 0 := by
    intro h0; apply hA; ext i j; exact congrFun h0 (i, j)
  obtain ⟨m, u, hu, ⟨i₀, j₀⟩, hij₀⟩ := exists_soOddClearPoles c hne
  refine ⟨m, Matrix.of fun i j ↦ u (i, j), ?_, ?_⟩
  · ext i j; exact hu (i, j)
  · intro h0
    have := congrArg (fun M : Matrix ι κ ℂ ↦ M i₀ j₀) h0
    exact hij₀ (by simpa using this)

/-- Saturated `SoOddRegAt c`-lattice of a `RatFunc ℂ`-subspace `V ≤ ι → RatFunc ℂ`. -/
noncomputable def soOddSaturate {ι : Type*} (c : ℂ)
    (V : Submodule (RatFunc ℂ) (ι → RatFunc ℂ)) :
    Submodule (SoOddRegAt c) (ι → SoOddRegAt c) where
  carrier := {v | (fun x ↦ (v x : RatFunc ℂ)) ∈ V}
  add_mem' {_ _} hu hv := V.add_mem hu hv
  zero_mem' := V.zero_mem
  smul_mem' a {_} hv := V.smul_mem (a : RatFunc ℂ) hv

/-- Reduction modulo `(X - c)` of a `RatFunc ℂ`-subspace `V ≤ ι → RatFunc ℂ`. -/
noncomputable def soOddReduce {ι : Type*} (c : ℂ)
    (V : Submodule (RatFunc ℂ) (ι → RatFunc ℂ)) :
    Submodule ℂ (ι → ℂ) where
  carrier := {v₀ | ∃ v ∈ soOddSaturate c V, ∀ x, soOddEvAt c (v x) = v₀ x}
  add_mem' := by
    rintro _ _ ⟨u, hu, hu0⟩ ⟨v, hv, hv0⟩
    exact ⟨u + v, (soOddSaturate c V).add_mem hu hv, fun x ↦ by simp [hu0 x, hv0 x]⟩
  zero_mem' := ⟨0, (soOddSaturate c V).zero_mem, fun _ ↦ map_zero _⟩
  smul_mem' a := by
    rintro _ ⟨v, hv, hv0⟩
    refine ⟨algebraMap ℂ (SoOddRegAt c) a • v, (soOddSaturate c V).smul_mem _ hv, fun x ↦ ?_⟩
    simp [hv0 x]

lemma mem_soOddReduce {ι : Type*} (c : ℂ) (V : Submodule (RatFunc ℂ) (ι → RatFunc ℂ))
    (v₀ : ι → ℂ) :
    v₀ ∈ soOddReduce c V ↔ ∃ v ∈ soOddSaturate c V, ∀ x, soOddEvAt c (v x) = v₀ x := Iff.rfl

/-- Reduction modulo `(X - c)` preserves vector-space dimension (`finrank`). -/
theorem finrank_soOddReduce {ι : Type*} [Finite ι] (c : ℂ)
    (V : Submodule (RatFunc ℂ) (ι → RatFunc ℂ)) :
    Module.finrank ℂ (soOddReduce c V) = Module.finrank (RatFunc ℂ) V := by
  let _ := Fintype.ofFinite ι
  suffices h : ∀ d : ℕ, ∀ W : Submodule (RatFunc ℂ) (ι → RatFunc ℂ),
      Module.finrank (RatFunc ℂ) W = d → Module.finrank ℂ (soOddReduce c W) = d from
    h (Module.finrank (RatFunc ℂ) V) V rfl
  intro d
  induction d with
  | zero =>
    intro W hW
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    have hred : soOddReduce c W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro v₀ ⟨v, hv, hv0⟩
      have hv' : (fun x ↦ (v x : RatFunc ℂ)) = 0 := by rw [hbot] at hv; exact hv
      ext x
      have hvx : v x = 0 := Subtype.ext (congrFun hv' x)
      rw [← hv0 x, hvx, map_zero]; rfl
    rw [hred, finrank_bot]
  | succ m ih =>
    intro W hW
    have hne : W ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hW; omega
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨k, u, hu_eq, x₀, hx₀⟩ := exists_soOddClearPoles c hw0
    have huW : (fun x ↦ (u x : RatFunc ℂ)) ∈ W := by
      have hscale : (fun x ↦ (u x : RatFunc ℂ)) = ((soOddUnif c : RatFunc ℂ) ^ (-k)) • w := by
        ext x
        rw [Pi.smul_apply, smul_eq_mul, hu_eq x, ← mul_assoc,
          ← zpow_add₀ (soOddUnif_ne_zero c), neg_add_cancel, zpow_zero, one_mul]
      rw [hscale]
      exact W.smul_mem _ hwW
    obtain ⟨ux₀, hux₀⟩ := soOddRegAt_isUnit_of_evAt_ne_zero hx₀
    let evK : W →ₗ[RatFunc ℂ] RatFunc ℂ := (LinearMap.proj x₀).comp W.subtype
    have hevK_surj : LinearMap.range evK = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have hux0 : (u x₀ : RatFunc ℂ) ≠ 0 := by
        intro h0; exact hx₀ (by rw [show u x₀ = 0 from Subtype.ext h0, map_zero])
      refine ⟨(a / (u x₀ : RatFunc ℂ)) • ⟨fun x ↦ (u x : RatFunc ℂ), huW⟩, ?_⟩
      change (a / (u x₀ : RatFunc ℂ)) * (u x₀ : RatFunc ℂ) = a
      exact div_mul_cancel₀ a hux0
    let W' : Submodule (RatFunc ℂ) (ι → RatFunc ℂ) := (LinearMap.ker evK).map W.subtype
    have hfinW' : Module.finrank (RatFunc ℂ) W' = m := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evK
      rw [hevK_surj, finrank_top, Module.finrank_self, hW] at hrn
      rw [Submodule.finrank_map_subtype_eq]
      omega
    have hih := ih W' hfinW'
    let evC : soOddReduce c W →ₗ[ℂ] ℂ := (LinearMap.proj x₀).comp (soOddReduce c W).subtype
    have hevC_surj : LinearMap.range evC = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have huR : (fun x ↦ soOddEvAt c (u x)) ∈ soOddReduce c W := ⟨u, huW, fun _ ↦ rfl⟩
      refine ⟨(a / soOddEvAt c (u x₀)) • ⟨fun x ↦ soOddEvAt c (u x), huR⟩, ?_⟩
      change (a / soOddEvAt c (u x₀)) * soOddEvAt c (u x₀) = a
      exact div_mul_cancel₀ a hx₀
    have hker_eq : (LinearMap.ker evC).map (soOddReduce c W).subtype = soOddReduce c W' := by
      ext v₀
      constructor
      · rintro ⟨⟨v₁, ⟨v, hvW, hv1⟩⟩, hvker, rfl⟩
        have hv1x0 : v₁ x₀ = 0 := hvker
        have hvx0 : soOddEvAt c (v x₀) = 0 := by rw [hv1 x₀, hv1x0]
        let v' : ι → SoOddRegAt c := v - (v x₀ * (ux₀⁻¹ : (SoOddRegAt c)ˣ).1) • u
        have hv'W : (fun x ↦ (v' x : RatFunc ℂ)) ∈ W := by
          have h1 : (fun x ↦ (v' x : RatFunc ℂ)) =
              (fun x ↦ (v x : RatFunc ℂ)) -
                ((v x₀ * (ux₀⁻¹ : (SoOddRegAt c)ˣ).1 : SoOddRegAt c) : RatFunc ℂ) •
                  (fun x ↦ (u x : RatFunc ℂ)) := by
            ext x; simp [v']
          rw [h1]
          exact W.sub_mem hvW (W.smul_mem _ huW)
        have hv'x0 : (v' x₀ : RatFunc ℂ) = 0 := by
          have hmul : ((u x₀ : SoOddRegAt c) * (ux₀⁻¹ : (SoOddRegAt c)ˣ).1) = 1 := by
            rw [← hux₀]; exact ux₀.mul_inv
          have h0 : v' x₀ = 0 := by
            simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [mul_assoc, mul_comm (ux₀⁻¹ : (SoOddRegAt c)ˣ).1, hmul, mul_one, sub_self]
          exact congrArg Subtype.val h0
        refine ⟨v', ⟨⟨fun x ↦ (v' x : RatFunc ℂ), hv'W⟩, hv'x0, rfl⟩, fun x ↦ ?_⟩
        simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hvx0, zero_mul,
          sub_zero, hv1 x]
        rfl
      · rintro ⟨v, ⟨⟨vW, hvW⟩, hvx0, hv_eq⟩, hv0⟩
        subst hv_eq
        have hv0W : v₀ ∈ soOddReduce c W := ⟨v, hvW, hv0⟩
        refine ⟨⟨v₀, hv0W⟩, ?_, rfl⟩
        change v₀ x₀ = 0
        have hvx0' : v x₀ = 0 := Subtype.ext hvx0
        rw [← hv0 x₀, hvx0', map_zero]
    have hrnC := LinearMap.finrank_range_add_finrank_ker evC
    rw [hevC_surj, finrank_top, Module.finrank_self] at hrnC
    have hker_fin : Module.finrank ℂ (LinearMap.ker evC) = m := by
      rw [← Submodule.finrank_map_subtype_eq (soOddReduce c W) (LinearMap.ker evC), hker_eq, hih]
    omega

private lemma dvr_spinorPow_eOp_map {r n : ℕ} {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ} {s' : R'ˣ} (hs : Units.map φ.toMonoidHom s = s') (i : Fin r) :
    ((SoOddQMod.spinorPow r R s n).eOp i).map φ = (SoOddQMod.spinorPow r R' s' n).eOp i := by
  subst hs
  exact congrArg (fun M : SoOddQMod r R' _ _ ↦ M.eOp i) (spinorPow_baseChange_eq r φ s n)

private lemma dvr_spinorPow_fOp_map {r n : ℕ} {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ} {s' : R'ˣ} (hs : Units.map φ.toMonoidHom s = s') (i : Fin r) :
    ((SoOddQMod.spinorPow r R s n).fOp i).map φ = (SoOddQMod.spinorPow r R' s' n).fOp i := by
  subst hs
  exact congrArg (fun M : SoOddQMod r R' _ _ ↦ M.fOp i) (spinorPow_baseChange_eq r φ s n)

lemma soOddReduce_isSoOddSubmod {r n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (V : Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ))
    (hV : IsSoOddSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V) :
    IsSoOddSubmod (SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) n) (soOddReduce c V) := by
  let M_reg := SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) n
  let M_K := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n
  let M_C := SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) n
  have he_K : ∀ i, (M_reg.eOp i).map (SoOddRegAt c).val.toRingHom = M_K.eOp i :=
    dvr_spinorPow_eOp_map (SoOddRegAt c).val.toRingHom (soOddRegXUnit_map_subtype c hc)
  have hf_K : ∀ i, (M_reg.fOp i).map (SoOddRegAt c).val.toRingHom = M_K.fOp i :=
    dvr_spinorPow_fOp_map (SoOddRegAt c).val.toRingHom (soOddRegXUnit_map_subtype c hc)
  have he_C : ∀ i, (M_reg.eOp i).map (soOddEvAt c).toRingHom = M_C.eOp i :=
    dvr_spinorPow_eOp_map (soOddEvAt c).toRingHom (soOddRegXUnit_map_evAt c hc)
  have hf_C : ∀ i, (M_reg.fOp i).map (soOddEvAt c).toRingHom = M_C.fOp i :=
    dvr_spinorPow_fOp_map (soOddEvAt c).toRingHom (soOddRegXUnit_map_evAt c hc)
  refine ⟨?_, ?_, ?_⟩
  · rintro v₀ ⟨v, hv, hv0⟩ w
    refine ⟨fun x ↦ if M_C.wt x = w then v x else 0, ?_, fun x ↦ ?_⟩
    · have hproj : (fun x ↦ ((if M_C.wt x = w then v x else 0 : SoOddRegAt c) : RatFunc ℂ)) =
          soOddWeightProj M_K w (fun x ↦ (v x : RatFunc ℂ)) := by
        ext x
        have hwt : M_C.wt x = M_K.wt x := by simp [M_C, M_K, SoOddQMod.spinorPow_wt]
        rw [hwt, soOddWeightProj_apply]
        split_ifs <;> rfl
      change (fun x ↦ ((if M_C.wt x = w then v x else 0 : SoOddRegAt c) : RatFunc ℂ)) ∈ V
      rw [hproj]
      exact hV.1 _ hv w
    · change soOddEvAt c (if M_C.wt x = w then v x else 0) = soOddWeightProj M_C w v₀ x
      rw [soOddWeightProj_apply]
      split_ifs <;> simp [hv0 x]
  · rintro i v₀ ⟨v, hv, hv0⟩
    refine ⟨M_reg.eOp i *ᵥ v, ?_, fun x ↦ ?_⟩
    · change (fun x ↦ ((M_reg.eOp i *ᵥ v) x : RatFunc ℂ)) ∈ V
      have hmul : (fun x ↦ ((M_reg.eOp i *ᵥ v) x : RatFunc ℂ)) =
          M_K.eOp i *ᵥ (fun x ↦ (v x : RatFunc ℂ)) := by
        ext y
        simp only [Matrix.mulVec, dotProduct]
        change (SoOddRegAt c).val (∑ x, M_reg.eOp i y x * v x) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_mul]
        have h1 := congrArg (fun M : Matrix _ _ (RatFunc ℂ) ↦ M y x) (he_K i)
        simpa [Matrix.map_apply] using congrArg (· * (v x : RatFunc ℂ)) h1
      rw [hmul]
      exact hV.2.1 i _ hv
    · simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 := congrArg (fun M : Matrix _ _ ℂ ↦ M x y) (he_C i)
      rw [← hv0 y]
      simpa [Matrix.map_apply] using congrArg (· * soOddEvAt c (v y)) h1
  · rintro i v₀ ⟨v, hv, hv0⟩
    refine ⟨M_reg.fOp i *ᵥ v, ?_, fun x ↦ ?_⟩
    · change (fun x ↦ ((M_reg.fOp i *ᵥ v) x : RatFunc ℂ)) ∈ V
      have hmul : (fun x ↦ ((M_reg.fOp i *ᵥ v) x : RatFunc ℂ)) =
          M_K.fOp i *ᵥ (fun x ↦ (v x : RatFunc ℂ)) := by
        ext y
        simp only [Matrix.mulVec, dotProduct]
        change (SoOddRegAt c).val (∑ x, M_reg.fOp i y x * v x) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_mul]
        have h1 := congrArg (fun M : Matrix _ _ (RatFunc ℂ) ↦ M y x) (hf_K i)
        simpa [Matrix.map_apply] using congrArg (· * (v x : RatFunc ℂ)) h1
      rw [hmul]
      exact hV.2.2 i _ hv
    · simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 := congrArg (fun M : Matrix _ _ ℂ ↦ M x y) (hf_C i)
      rw [← hv0 y]
      simpa [Matrix.map_apply] using congrArg (· * soOddEvAt c (v y)) h1

/-- Reduction modulo `(X - c)` preserves every weight subspace and the formal character of any
`SoOddQMod.spinorPow`-submodule. -/
theorem soOddSubmodChar_soOddReduce {r n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (V : Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ))
    (hV : IsSoOddSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V) :
    soOddSubmodChar (SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) n) (soOddReduce c V) =
      soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V := by
  let M_K := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n
  let M_C := SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) n
  ext w
  rw [coeff_soOddSubmodChar, coeff_soOddSubmodChar]
  congr 1
  have hws : soOddWeightSubspace M_C (soOddReduce c V) w =
      soOddReduce c (soOddWeightSubspace M_K V w) := by
    ext v₀
    constructor
    · rintro ⟨⟨v, hv, hv0⟩, hwt⟩
      refine ⟨fun x ↦ if M_K.wt x = w then v x else 0, ?_, fun x ↦ ?_⟩
      · refine ⟨?_, fun x hwx ↦ by simp [hwx]⟩
        have hproj : (fun x ↦ ((if M_K.wt x = w then v x else 0 : SoOddRegAt c) : RatFunc ℂ)) =
            soOddWeightProj M_K w (fun x ↦ (v x : RatFunc ℂ)) := by
          ext x; rw [soOddWeightProj_apply]; split_ifs <;> rfl
        rw [hproj]; exact hV.1 _ hv w
      · have hwt_eq : M_K.wt x = M_C.wt x := by simp [M_K, M_C, SoOddQMod.spinorPow_wt]
        by_cases hwx : M_K.wt x = w
        · simp [hwx, hv0 x]
        · simp only [hwx, ↓reduceIte, map_zero]
          exact (hwt x (hwt_eq ▸ hwx)).symm
    · rintro ⟨v, ⟨hvV, hvwt⟩, hv0⟩
      refine ⟨⟨v, hvV, hv0⟩, fun x hwx ↦ ?_⟩
      have hwt_eq : M_K.wt x = M_C.wt x := by simp [M_K, M_C, SoOddQMod.spinorPow_wt]
      have hvx : v x = 0 := Subtype.ext (hvwt x (hwt_eq.symm ▸ hwx))
      rw [← hv0 x, hvx, map_zero]
  rw [hws, finrank_soOddReduce]

/-- Evaluation of a pole-free `SoOddQHom` between spinor tensor powers at `c ≠ 0`. -/
noncomputable def soOddEvHom {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    SoOddQHom (SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) a)
      (SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) b) where
  toMatrix := f.toMatrix.map (soOddEvAt c)
  wt_eq y x h := by
    have h0 : f.toMatrix y x ≠ 0 := fun hz ↦ h (by simp [Matrix.map_apply, hz])
    simpa [SoOddQMod.spinorPow_wt] using f.wt_eq y x h0
  comm_e i := by
    have h1 := congrArg (Matrix.map · (soOddEvAt c).toRingHom) (f.comm_e i)
    simp only [Matrix.map_mul] at h1
    have ha := dvr_spinorPow_eOp_map (r := r) (n := a) (soOddEvAt c).toRingHom
      (soOddRegXUnit_map_evAt c hc) i
    have hb := dvr_spinorPow_eOp_map (r := r) (n := b) (soOddEvAt c).toRingHom
      (soOddRegXUnit_map_evAt c hc) i
    rw [ha, hb] at h1
    exact h1
  comm_f i := by
    have h1 := congrArg (Matrix.map · (soOddEvAt c).toRingHom) (f.comm_f i)
    simp only [Matrix.map_mul] at h1
    have ha := dvr_spinorPow_fOp_map (r := r) (n := a) (soOddEvAt c).toRingHom
      (soOddRegXUnit_map_evAt c hc) i
    have hb := dvr_spinorPow_fOp_map (r := r) (n := b) (soOddEvAt c).toRingHom
      (soOddRegXUnit_map_evAt c hc) i
    rw [ha, hb] at h1
    exact h1

/-- Base change of a pole-free `SoOddQHom` to `RatFunc ℂ`. -/
noncomputable def soOddLiftHom {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b) where
  toMatrix := f.toMatrix.map (SoOddRegAt c).val.toRingHom
  wt_eq y x h := by
    have h0 : f.toMatrix y x ≠ 0 := fun hz ↦ h (by simp [Matrix.map_apply, hz])
    simpa [SoOddQMod.spinorPow_wt] using f.wt_eq y x h0
  comm_e i := by
    have h1 := congrArg (Matrix.map · (SoOddRegAt c).val.toRingHom) (f.comm_e i)
    simp only [Matrix.map_mul] at h1
    have ha := dvr_spinorPow_eOp_map (r := r) (n := a) (SoOddRegAt c).val.toRingHom
      (soOddRegXUnit_map_subtype c hc) i
    have hb := dvr_spinorPow_eOp_map (r := r) (n := b) (SoOddRegAt c).val.toRingHom
      (soOddRegXUnit_map_subtype c hc) i
    rw [ha, hb] at h1
    exact h1
  comm_f i := by
    have h1 := congrArg (Matrix.map · (SoOddRegAt c).val.toRingHom) (f.comm_f i)
    simp only [Matrix.map_mul] at h1
    have ha := dvr_spinorPow_fOp_map (r := r) (n := a) (SoOddRegAt c).val.toRingHom
      (soOddRegXUnit_map_subtype c hc) i
    have hb := dvr_spinorPow_fOp_map (r := r) (n := b) (SoOddRegAt c).val.toRingHom
      (soOddRegXUnit_map_subtype c hc) i
    rw [ha, hb] at h1
    exact h1

end DvrAndReduction

end CategoryTheory
