/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Intrinsic Weighted $\ell^2$ Fractional Hilbert Scales

Given an index type `ι`, a strictly positive spectral weight function `weight : ι → ℝ`, and an
arbitrary real scale exponent `p : ℝ`, this module constructs the intrinsic weighted $\ell^2$
fractional Hilbert scale space `InnerProductSpace.WeightedHilbertScale weight hpos p` of real
sequences `coeff : ι → ℝ` satisfying $\sum_i w_i^{2p} u_i^2 < \infty$, endowed with the weighted
inner product $\langle u, v \rangle_p = \sum_i w_i^{2p} u_i v_i$.

Unlike subspace constructions inside a fixed ambient Hilbert space, `WeightedHilbertScale` is a
complete real Hilbert space isometrically isomorphic to $\ell^2(\iota, \mathbb{R})$ (`toLpEquiv`)
and carries a canonical Hilbert basis (`basis`) and fractional spectral power isometries
(`powerEquiv`) for all real orders $p \in \mathbb{R}$, including negative orders $p < 0$. When
$p \ge 0$ and the weights are uniformly bounded below by $c > 0$, it identifies isometrically with
`HilbertBasis.HilbertScale` (`equivHilbertScale`), embeds injectively and densely into any
ambient Hilbert space `H` with Hilbert basis `b` (`toAmbientCLM`), and forms a Gelfand triple
whose `gelfandDual` embedding matches the canonical duality isomorphism `dualityEquiv`
(`gelfandDual_toAmbientCLM_eq`).

## Main declarations

* `InnerProductSpace.WeightedHilbertScale`: bundled weighted $\ell^2$ space with `AddCommGroup`,
  `Module ℝ`, `NormedAddCommGroup`, `InnerProductSpace ℝ`, `MeasurableSpace`, `BorelSpace`,
  `CompleteSpace`, and (for `[Countable ι]`) `SeparableSpace` and `SecondCountableTopology`.
* `InnerProductSpace.WeightedHilbertScale.toLpEquiv`: linear isometric equivalence with
  `lp (fun _ : ι ↦ ℝ) 2` for all `p : ℝ` and all positive weights.
* `InnerProductSpace.WeightedHilbertScale.coordCLM`,
  `InnerProductSpace.WeightedHilbertScale.mode`,
  `InnerProductSpace.WeightedHilbertScale.basis`: continuous coordinate functionals, elementary
  spectral modes, and canonical Hilbert basis.
* `InnerProductSpace.WeightedHilbertScale.zeroEquiv`,
  `InnerProductSpace.WeightedHilbertScale.equivHilbertScale`,
  `InnerProductSpace.WeightedHilbertScale.toAmbientCLM`: canonical bridges for `p ≥ 0` to an
  ambient Hilbert space `H` and `HilbertBasis.HilbertScale`.
* `InnerProductSpace.WeightedHilbertScale.inclusionCLM`,
  `InnerProductSpace.WeightedHilbertScale.diagMap`,
  `InnerProductSpace.WeightedHilbertScale.diagCLM`,
  `InnerProductSpace.WeightedHilbertScale.projFinset`,
  `InnerProductSpace.WeightedHilbertScale.powerEquiv`: continuous scale embeddings, diagonal
  operators, finite-set orthogonal projections, and fractional power isometries.
* `InnerProductSpace.WeightedHilbertScale.dualityPairing`,
  `InnerProductSpace.WeightedHilbertScale.dualityEquiv`,
  `InnerProductSpace.WeightedHilbertScale.gelfandDual_toAmbientCLM_eq`: dual pairing, Riesz
  duality identification `StrongDual ℝ H^p ≃ₗᵢ[ℝ] H^{-p}`, and Gelfand-triple compatibility.
* Concrete witnesses on `ℕ` with `weight n = n + 1`: `nontrivial_nat`,
  `invSqrtNegOne`, and `invSqrtNegOne_notMem_range_inclusionCLM`.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal RealInnerProductSpace lp

namespace InnerProductSpace

/-! ### 1. Definition and Hilbert Space Structure -/

/-- Intrinsic weighted $\ell^2$ fractional Hilbert scale space $H^p(\iota; w)$ of real sequences
`coeff : ι → ℝ` whose weighted squares `(weight i) ^ (2 * p) * (coeff i) ^ 2` are summable. -/
@[ext]
structure WeightedHilbertScale {ι : Type*} (weight : ι → ℝ) (hpos : ∀ i, 0 < weight i)
    (p : ℝ) where
  /-- The underlying coordinate sequence in `ι → ℝ`. -/
  coeff : ι → ℝ
  /-- Square-summability of the weighted coordinates `(weight i) ^ (2 * p) * (coeff i) ^ 2`. -/
  summable_sq : Summable fun i ↦ (weight i) ^ (2 * p) * (coeff i) ^ 2

namespace WeightedHilbertScale

section

variable {ι : Type*} {weight : ι → ℝ} {hpos : ∀ i, 0 < weight i} {p : ℝ}

/-- Zero element of `WeightedHilbertScale weight hpos p`. -/
instance instZero : Zero (WeightedHilbertScale weight hpos p) where
  zero := ⟨0, by simp⟩

/-- Pointwise addition on `WeightedHilbertScale weight hpos p`. -/
instance instAdd : Add (WeightedHilbertScale weight hpos p) where
  add u v :=
    { coeff := fun i ↦ u.coeff i + v.coeff i
      summable_sq := by
        refine Summable.of_nonneg_of_le
          (fun i ↦ mul_nonneg (Real.rpow_nonneg (hpos i).le _) (sq_nonneg _))
          (fun i ↦ ?_) ((u.summable_sq.mul_left 2).add (v.summable_sq.mul_left 2))
        have hsq : (u.coeff i + v.coeff i) ^ 2 ≤ 2 * (u.coeff i) ^ 2 + 2 * (v.coeff i) ^ 2 := by
          nlinarith [sq_nonneg (u.coeff i - v.coeff i)]
        calc
          (weight i) ^ (2 * p) * (u.coeff i + v.coeff i) ^ 2
              ≤ (weight i) ^ (2 * p) * (2 * (u.coeff i) ^ 2 + 2 * (v.coeff i) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (hpos i).le _)
          _ = 2 * ((weight i) ^ (2 * p) * (u.coeff i) ^ 2) +
              2 * ((weight i) ^ (2 * p) * (v.coeff i) ^ 2) := by ring }

/-- Pointwise negation on `WeightedHilbertScale weight hpos p`. -/
instance instNeg : Neg (WeightedHilbertScale weight hpos p) where
  neg u :=
    { coeff := fun i ↦ -u.coeff i
      summable_sq := by simpa only [neg_sq] using u.summable_sq }

/-- Pointwise subtraction on `WeightedHilbertScale weight hpos p`. -/
instance instSub : Sub (WeightedHilbertScale weight hpos p) where
  sub u v :=
    { coeff := fun i ↦ u.coeff i - v.coeff i
      summable_sq := by
        refine Summable.of_nonneg_of_le
          (fun i ↦ mul_nonneg (Real.rpow_nonneg (hpos i).le _) (sq_nonneg _))
          (fun i ↦ ?_) ((u.summable_sq.mul_left 2).add (v.summable_sq.mul_left 2))
        have hsq : (u.coeff i - v.coeff i) ^ 2 ≤ 2 * (u.coeff i) ^ 2 + 2 * (v.coeff i) ^ 2 := by
          nlinarith [sq_nonneg (u.coeff i + v.coeff i)]
        calc
          (weight i) ^ (2 * p) * (u.coeff i - v.coeff i) ^ 2
              ≤ (weight i) ^ (2 * p) * (2 * (u.coeff i) ^ 2 + 2 * (v.coeff i) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (hpos i).le _)
          _ = 2 * ((weight i) ^ (2 * p) * (u.coeff i) ^ 2) +
              2 * ((weight i) ^ (2 * p) * (v.coeff i) ^ 2) := by ring }

/-- Pointwise real scalar multiplication on `WeightedHilbertScale weight hpos p`. -/
instance instSMul : SMul ℝ (WeightedHilbertScale weight hpos p) where
  smul a u :=
    { coeff := fun i ↦ a * u.coeff i
      summable_sq := by
        have hterm :
            (fun i ↦ (weight i) ^ (2 * p) * (a * u.coeff i) ^ 2) =
              fun i ↦ a ^ 2 * ((weight i) ^ (2 * p) * (u.coeff i) ^ 2) := by
          ext i; ring
        rw [hterm]
        exact u.summable_sq.mul_left (a ^ 2) }

@[simp]
theorem coeff_zero (i : ι) : (0 : WeightedHilbertScale weight hpos p).coeff i = 0 :=
  (rfl)

@[simp]
theorem coeff_add (u v : WeightedHilbertScale weight hpos p) (i : ι) :
    (u + v).coeff i = u.coeff i + v.coeff i :=
  (rfl)

@[simp]
theorem coeff_neg (u : WeightedHilbertScale weight hpos p) (i : ι) :
    (-u).coeff i = -u.coeff i :=
  (rfl)

@[simp]
theorem coeff_sub (u v : WeightedHilbertScale weight hpos p) (i : ι) :
    (u - v).coeff i = u.coeff i - v.coeff i :=
  (rfl)

@[simp]
theorem coeff_smul (a : ℝ) (u : WeightedHilbertScale weight hpos p) (i : ι) :
    (a • u).coeff i = a * u.coeff i :=
  (rfl)

/-- Additive commutative group structure on `WeightedHilbertScale weight hpos p`. -/
instance instAddCommGroup : AddCommGroup (WeightedHilbertScale weight hpos p) where
  add_assoc u v w := by ext i; simp [add_assoc]
  zero_add u := by ext i; simp
  add_zero u := by ext i; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext i; simp
  add_comm u v := by ext i; simp [add_comm]
  sub_eq_add_neg u v := by ext i; simp [sub_eq_add_neg]

/-- Real vector space structure on `WeightedHilbertScale weight hpos p`. -/
instance instModule : Module ℝ (WeightedHilbertScale weight hpos p) where
  one_smul u := by ext i; simp
  mul_smul a b u := by ext i; simp [mul_assoc]
  smul_zero a := by ext i; simp
  smul_add a u v := by ext i; simp [mul_add]
  add_smul a b u := by ext i; simp [add_mul]
  zero_smul u := by ext i; simp

@[simp]
theorem coeff_sum {κ : Type*} (s : Finset κ) (f : κ → WeightedHilbertScale weight hpos p)
    (i : ι) : (∑ k ∈ s, f k).coeff i = ∑ k ∈ s, (f k).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [hk, ih]

/-- The terms `(weight i) ^ (2 * p) * u.coeff i * v.coeff i` defining the inner product on
`WeightedHilbertScale weight hpos p` are summable. -/
theorem summable_inner_terms (u v : WeightedHilbertScale weight hpos p) :
    Summable fun i ↦ (weight i) ^ (2 * p) * u.coeff i * v.coeff i := by
  refine Summable.of_norm_bounded (u.summable_sq.add v.summable_sq) fun i ↦ ?_
  have hw : 0 ≤ (weight i) ^ (2 * p) := Real.rpow_nonneg (hpos i).le _
  have hxy : |u.coeff i| * |v.coeff i| ≤ (u.coeff i) ^ 2 + (v.coeff i) ^ 2 := by
    nlinarith [sq_nonneg (|u.coeff i| - |v.coeff i|), sq_abs (u.coeff i), sq_abs (v.coeff i)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw, mul_assoc]
  calc
    (weight i) ^ (2 * p) * (|u.coeff i| * |v.coeff i|)
        ≤ (weight i) ^ (2 * p) * ((u.coeff i) ^ 2 + (v.coeff i) ^ 2) :=
      mul_le_mul_of_nonneg_left hxy hw
    _ = (weight i) ^ (2 * p) * (u.coeff i) ^ 2 + (weight i) ^ (2 * p) * (v.coeff i) ^ 2 := by
      ring

/-- The `InnerProductSpace.Core` structure underlying `WeightedHilbertScale weight hpos p`. -/
@[instance_reducible, expose]
def innerProductCore : InnerProductSpace.Core ℝ (WeightedHilbertScale weight hpos p) where
  inner u v := ∑' i, (weight i) ^ (2 * p) * u.coeff i * v.coeff i
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    congr 1; ext i; ring
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    refine tsum_nonneg fun i ↦ ?_
    have hsq : (weight i) ^ (2 * p) * u.coeff i * u.coeff i =
        (weight i) ^ (2 * p) * (u.coeff i) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (Real.rpow_nonneg (hpos i).le _) (sq_nonneg _)
  add_left u₁ u₂ v := by
    have hterm :
        (fun i ↦ (weight i) ^ (2 * p) * (u₁ + u₂).coeff i * v.coeff i) =
          fun i ↦ (weight i) ^ (2 * p) * u₁.coeff i * v.coeff i +
            (weight i) ^ (2 * p) * u₂.coeff i * v.coeff i := by
      ext i; simp only [coeff_add]; ring
    rw [hterm]
    exact (summable_inner_terms u₁ v).tsum_add (summable_inner_terms u₂ v)
  smul_left u v r := by
    simp only [starRingEnd_apply, star_trivial]
    have hterm :
        (fun i ↦ (weight i) ^ (2 * p) * (r • u).coeff i * v.coeff i) =
          fun i ↦ r * ((weight i) ^ (2 * p) * u.coeff i * v.coeff i) := by
      ext i; simp only [coeff_smul]; ring
    rw [hterm, tsum_mul_left]
  definite u hu := by
    have hsq : ∑' i, (weight i) ^ (2 * p) * (u.coeff i) ^ 2 = 0 := by
      simpa only [mul_assoc, ← sq] using hu
    have hzero : ∀ i, (weight i) ^ (2 * p) * (u.coeff i) ^ 2 = 0 := fun i ↦
      le_antisymm
        (hsq ▸ u.summable_sq.le_tsum i fun j _ ↦
          mul_nonneg (Real.rpow_nonneg (hpos j).le _) (sq_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (hpos i).le _) (sq_nonneg _))
    ext i
    rw [coeff_zero]
    have hwpos : (weight i) ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos (hpos i) _).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero i)).resolve_left hwpos)

/-- Normed additive commutative group structure on `WeightedHilbertScale weight hpos p`, induced
by the weighted $\ell^2$ inner product. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedHilbertScale weight hpos p) :=
  (innerProductCore (weight := weight) (hpos := hpos) (p := p)).toNormedAddCommGroup

/-- Real inner product space structure on `WeightedHilbertScale weight hpos p`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (WeightedHilbertScale weight hpos p) where
  __ := instModule (weight := weight) (hpos := hpos) (p := p)
  inner := (innerProductCore (weight := weight) (hpos := hpos) (p := p)).inner
  norm_smul_le r u := by
    change Real.sqrt (∑' i, (weight i) ^ (2 * p) * (r • u).coeff i * (r • u).coeff i) ≤
      ‖r‖ * Real.sqrt (∑' i, (weight i) ^ (2 * p) * u.coeff i * u.coeff i)
    have hterm :
        (fun i ↦ (weight i) ^ (2 * p) * (r • u).coeff i * (r • u).coeff i) =
          fun i ↦ r ^ 2 * ((weight i) ^ (2 * p) * u.coeff i * u.coeff i) := by
      ext i; simp only [coeff_smul]; ring
    rw [hterm, tsum_mul_left, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  norm_sq_eq_re_inner u := by
    change (Real.sqrt (∑' i, (weight i) ^ (2 * p) * u.coeff i * u.coeff i)) ^ 2 =
      RCLike.re (∑' i, (weight i) ^ (2 * p) * u.coeff i * u.coeff i)
    rw [RCLike.re_to_real, Real.sq_sqrt]
    refine tsum_nonneg fun i ↦ ?_
    have hsq : (weight i) ^ (2 * p) * u.coeff i * u.coeff i =
        (weight i) ^ (2 * p) * (u.coeff i) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (Real.rpow_nonneg (hpos i).le _) (sq_nonneg _)
  conj_inner_symm :=
    (innerProductCore (weight := weight) (hpos := hpos) (p := p)).conj_inner_symm
  add_left := (innerProductCore (weight := weight) (hpos := hpos) (p := p)).add_left
  smul_left := (innerProductCore (weight := weight) (hpos := hpos) (p := p)).smul_left

/-- Explicit series formula for the inner product on `WeightedHilbertScale`. -/
theorem inner_def (u v : WeightedHilbertScale weight hpos p) :
    ⟪u, v⟫ = ∑' i, (weight i) ^ (2 * p) * u.coeff i * v.coeff i :=
  (rfl)

/-- Unconditional series convergence for the inner product on `WeightedHilbertScale`. -/
theorem hasSum_inner (u v : WeightedHilbertScale weight hpos p) :
    HasSum (fun i ↦ (weight i) ^ (2 * p) * u.coeff i * v.coeff i) ⟪u, v⟫ :=
  (summable_inner_terms u v).hasSum

/-- Squared norm formula `‖u‖ ^ 2 = ∑' i, (weight i) ^ (2 * p) * (u.coeff i) ^ 2`. -/
theorem norm_sq_eq_tsum (u : WeightedHilbertScale weight hpos p) :
    ‖u‖ ^ 2 = ∑' i, (weight i) ^ (2 * p) * (u.coeff i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  congr 1; ext i; ring

/-- Unconditional series convergence of the squared norm on `WeightedHilbertScale`. -/
theorem hasSum_norm_sq (u : WeightedHilbertScale weight hpos p) :
    HasSum (fun i ↦ (weight i) ^ (2 * p) * (u.coeff i) ^ 2) (‖u‖ ^ 2) := by
  rw [norm_sq_eq_tsum]
  exact u.summable_sq.hasSum

/-- Canonical Borel measurable space on `WeightedHilbertScale weight hpos p`. -/
instance instMeasurableSpace :
    MeasurableSpace (WeightedHilbertScale weight hpos p) := borel _

/-- `WeightedHilbertScale weight hpos p` carries its Borel measurable structure. -/
instance instBorelSpace :
    BorelSpace (WeightedHilbertScale weight hpos p) := ⟨rfl⟩

end

/-! ### 2. Isometric Identification with `ℓ²`, Completeness, Separability, and Coordinates -/

section

variable {ι : Type*} {weight : ι → ℝ} {hpos : ∀ i, 0 < weight i} {p : ℝ}

/-- The weighted coordinate family `i ↦ (weight i) ^ p * u.coeff i` belongs to `ℓ²(ι, ℝ)`. -/
theorem memℓp_toLp (u : WeightedHilbertScale weight hpos p) :
    Memℓp (fun i ↦ (weight i) ^ p * u.coeff i) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine u.summable_sq.congr fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Real.rpow_two ((weight i) ^ p), ← Real.rpow_mul (hpos i).le, mul_comm p 2]

/-- Canonical linear isometric equivalence between `WeightedHilbertScale weight hpos p` and
`lp (fun _ : ι ↦ ℝ) 2`, valid for every real exponent `p` and every strictly positive weight
function `weight`. -/
def toLpEquiv : WeightedHilbertScale weight hpos p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2 := by
  have hfrom :
      ∀ f : lp (fun _ : ι ↦ ℝ) 2,
        Summable fun i ↦ (weight i) ^ (2 * p) * ((weight i) ^ (-p) * f i) ^ 2 := by
    intro f
    have hf : Summable fun i ↦ (f i) ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    refine hf.congr fun i ↦ ?_
    rw [mul_pow, ← mul_assoc, ← Real.rpow_two ((weight i) ^ (-p)),
      ← Real.rpow_mul (hpos i).le, ← Real.rpow_add (hpos i)]
    have hexp : 2 * p + -p * 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
  exact
    { toFun := fun u ↦ ⟨fun i ↦ (weight i) ^ p * u.coeff i, memℓp_toLp u⟩
      map_add' := fun u v ↦ by
        ext i
        change (weight i) ^ p * (u + v).coeff i =
          (weight i) ^ p * u.coeff i + (weight i) ^ p * v.coeff i
        simp [mul_add]
      map_smul' := fun a u ↦ by
        ext i
        change (weight i) ^ p * (a • u).coeff i = a * ((weight i) ^ p * u.coeff i)
        simp [mul_left_comm]
      invFun := fun f ↦ ⟨fun i ↦ (weight i) ^ (-p) * f i, hfrom f⟩
      left_inv := fun u ↦ by
        ext i
        change (weight i) ^ (-p) * ((weight i) ^ p * u.coeff i) = u.coeff i
        rw [← mul_assoc, ← Real.rpow_add (hpos i), neg_add_cancel, Real.rpow_zero, one_mul]
      right_inv := fun f ↦ by
        ext i
        change (weight i) ^ p * ((weight i) ^ (-p) * f i) = f i
        rw [← mul_assoc, ← Real.rpow_add (hpos i), add_neg_cancel, Real.rpow_zero, one_mul]
      norm_map' := fun u ↦ by
        set y : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ (weight i) ^ p * u.coeff i, memℓp_toLp u⟩
        change ‖y‖ = ‖u‖
        have hnorm : ‖y‖ ^ 2 = ‖u‖ ^ 2 := by
          have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
          have hterm :
              (fun i ↦ ‖y i‖ ^ (2 : ENNReal).toReal) =
                fun i ↦ (weight i) ^ (2 * p) * (u.coeff i) ^ 2 := by
            ext i
            simp only [y, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
            rw [← Real.rpow_two ((weight i) ^ p), ← Real.rpow_mul (hpos i).le, mul_comm p 2]
          rw [hterm] at hlp
          rw [norm_sq_eq_tsum]
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp
        nlinarith [norm_nonneg u, norm_nonneg y] }

@[simp]
theorem toLpEquiv_apply (u : WeightedHilbertScale weight hpos p) (i : ι) :
    toLpEquiv u i = (weight i) ^ p * u.coeff i :=
  (rfl)

@[simp]
theorem coeff_toLpEquiv_symm (f : lp (fun _ : ι ↦ ℝ) 2) (i : ι) :
    ((toLpEquiv (weight := weight) (hpos := hpos) (p := p)).symm f).coeff i =
      (weight i) ^ (-p) * f i := by
  have h := congrArg (fun g : lp (fun _ : ι ↦ ℝ) 2 ↦ g i)
    ((toLpEquiv (weight := weight) (hpos := hpos) (p := p)).apply_symm_apply f)
  rw [toLpEquiv_apply] at h
  calc
    ((toLpEquiv (weight := weight) (hpos := hpos) (p := p)).symm f).coeff i
        = (weight i) ^ (-p) * ((weight i) ^ p *
            ((toLpEquiv (weight := weight) (hpos := hpos) (p := p)).symm f).coeff i) := by
          rw [← mul_assoc, ← Real.rpow_add (hpos i), neg_add_cancel, Real.rpow_zero, one_mul]
    _ = (weight i) ^ (-p) * f i := by rw [h]

/-- `WeightedHilbertScale weight hpos p` is a complete Hilbert space for every `p : ℝ`. -/
instance instCompleteSpace : CompleteSpace (WeightedHilbertScale weight hpos p) := by
  let e := toLpEquiv (weight := weight) (hpos := hpos) (p := p)
  exact (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance

/-- When `ι` is countable, `WeightedHilbertScale weight hpos p` is separable. -/
instance instSeparableSpace [Countable ι] :
    TopologicalSpace.SeparableSpace (WeightedHilbertScale weight hpos p) := by
  have hfact : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hlp : TopologicalSpace.SeparableSpace (lp (fun _ : ι ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  let e := toLpEquiv (weight := weight) (hpos := hpos) (p := p)
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

/-- When `ι` is countable, `WeightedHilbertScale weight hpos p` is second countable. -/
instance instSecondCountableTopology [Countable ι] :
    SecondCountableTopology (WeightedHilbertScale weight hpos p) :=
  UniformSpace.secondCountable_of_separable _

/-- Pointwise bound on a single coordinate: `|u.coeff i| ≤ (weight i) ^ (-p) * ‖u‖`. -/
theorem abs_coeff_le_mul_norm (i : ι) (u : WeightedHilbertScale weight hpos p) :
    |u.coeff i| ≤ (weight i) ^ (-p) * ‖u‖ := by
  have hlp : |toLpEquiv u i| ≤ ‖toLpEquiv u‖ := by
    simpa only [Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (toLpEquiv u) i
  rw [toLpEquiv.norm_map, toLpEquiv_apply, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hpos i) _)] at hlp
  calc
    |u.coeff i| = (weight i) ^ (-p) * ((weight i) ^ p * |u.coeff i|) := by
      rw [← mul_assoc, ← Real.rpow_add (hpos i), neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (weight i) ^ (-p) * ‖u‖ :=
      mul_le_mul_of_nonneg_left hlp (Real.rpow_nonneg (hpos i).le _)

/-- Continuous linear functional extracting the `i`-th coordinate `u ↦ u.coeff i`. -/
def coordCLM (i : ι) : WeightedHilbertScale weight hpos p →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.coeff i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((weight i) ^ (-p))
    fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
        abs_coeff_le_mul_norm i u

@[simp]
theorem coordCLM_apply (i : ι) (u : WeightedHilbertScale weight hpos p) :
    coordCLM i u = u.coeff i :=
  (rfl)

/-- Operator norm bound on the `i`-th coordinate functional: `‖coordCLM i‖ ≤ (weight i) ^ (-p)`. -/
theorem norm_coordCLM_le (i : ι) :
    ‖coordCLM (weight := weight) (hpos := hpos) (p := p) i‖ ≤ (weight i) ^ (-p) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (hpos i).le _) _

end

/-! ### 3. Elementary Spectral Modes and Canonical Hilbert Basis -/

section

variable {ι : Type*} {weight : ι → ℝ} {hpos : ∀ i, 0 < weight i} {p : ℝ}

/-- The `i`-th unit coordinate mode in `WeightedHilbertScale weight hpos p`, with `1` in
coordinate `i` and `0` elsewhere. -/
def mode (i : ι) : WeightedHilbertScale weight hpos p where
  coeff j := by classical exact if j = i then 1 else 0
  summable_sq := by
    classical
    refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
    have hne : j ≠ i := Finset.mem_singleton.not.mp hj
    simp [hne]

/-- The `i`-th coordinate of `mode i` is `1`. -/
theorem coeff_mode_self (i : ι) :
    (mode (weight := weight) (hpos := hpos) (p := p) i).coeff i = 1 := by
  classical
  change (if i = i then (1 : ℝ) else 0) = 1
  simp

/-- The `j`-th coordinate of `mode i` vanishes for `j ≠ i`. -/
theorem coeff_mode_of_ne {i j : ι} (h : j ≠ i) :
    (mode (weight := weight) (hpos := hpos) (p := p) i).coeff j = 0 := by
  classical
  change (if j = i then (1 : ℝ) else 0) = 0
  simp [h]

@[simp]
theorem coeff_mode [DecidableEq ι] (i j : ι) :
    (mode (weight := weight) (hpos := hpos) (p := p) i).coeff j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp [coeff_mode_self]
  · simp [h, coeff_mode_of_ne h]

/-- Norm of the `i`-th coordinate mode: `‖mode i‖ = (weight i) ^ p`. -/
theorem norm_mode (i : ι) :
    ‖mode (weight := weight) (hpos := hpos) (p := p) i‖ = (weight i) ^ p := by
  have hsq : ‖mode (weight := weight) (hpos := hpos) (p := p) i‖ ^ 2 =
      ((weight i) ^ p) ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_eq_single i]
    · rw [coeff_mode_self, one_pow, mul_one, ← Real.rpow_two, ← Real.rpow_mul (hpos i).le,
        mul_comm p 2]
    · intro j hj
      rw [coeff_mode_of_ne hj, sq_eq_zero_iff.mpr rfl, mul_zero]
  have hnonneg : 0 ≤ (weight i) ^ p := Real.rpow_nonneg (hpos i).le _
  nlinarith [norm_nonneg (mode (weight := weight) (hpos := hpos) (p := p) i), hnonneg]

/-- Inner product with `mode i` on the left extracts the weighted `i`-th coordinate. -/
theorem inner_mode_left (i : ι) (u : WeightedHilbertScale weight hpos p) :
    ⟪mode i, u⟫ = (weight i) ^ (2 * p) * u.coeff i := by
  rw [inner_def, tsum_eq_single i]
  · rw [coeff_mode_self, mul_one]
  · intro j hj
    rw [coeff_mode_of_ne hj, mul_zero, zero_mul]

/-- Inner product with `mode i` on the right extracts the weighted `i`-th coordinate. -/
theorem inner_mode_right (u : WeightedHilbertScale weight hpos p) (i : ι) :
    ⟪u, mode i⟫ = (weight i) ^ (2 * p) * u.coeff i := by
  rw [real_inner_comm, inner_mode_left]

/-- Canonical orthonormal Hilbert basis of `WeightedHilbertScale weight hpos p`, obtained by
transporting the standard basis of `lp (fun _ : ι ↦ ℝ) 2` along `toLpEquiv`. -/
def basis : HilbertBasis ι ℝ (WeightedHilbertScale weight hpos p) :=
  HilbertBasis.ofRepr toLpEquiv

/-- The `i`-th orthonormal basis vector equals `(weight i) ^ (-p) • mode i`. -/
theorem basis_apply_eq_smul_mode (i : ι) :
    basis (weight := weight) (hpos := hpos) (p := p) i = (weight i) ^ (-p) • mode i := by
  classical
  ext j
  change ((toLpEquiv (weight := weight) (hpos := hpos) (p := p)).symm
    (lp.single 2 i (1 : ℝ))).coeff j = ((weight i) ^ (-p) • mode i).coeff j
  rw [coeff_toLpEquiv_symm, coeff_smul, lp.single_apply, Pi.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp]
theorem coeff_basis [DecidableEq ι] (i j : ι) :
    (basis (weight := weight) (hpos := hpos) (p := p) i).coeff j =
      if j = i then (weight i) ^ (-p) else 0 := by
  rw [basis_apply_eq_smul_mode, coeff_smul, coeff_mode]
  split_ifs <;> simp

@[simp]
theorem repr_basis_apply (u : WeightedHilbertScale weight hpos p) (i : ι) :
    basis.repr u i = (weight i) ^ p * u.coeff i :=
  (rfl)

/-- Unconditional Hilbert-basis expansion of `u : WeightedHilbertScale weight hpos p`. -/
theorem hasSum_repr_basis (u : WeightedHilbertScale weight hpos p) :
    HasSum (fun i ↦ ((weight i) ^ p * u.coeff i) • basis i) u := by
  simpa only [repr_basis_apply] using basis.hasSum_repr u

/-- Unconditional expansion `u = ∑' i, u.coeff i • mode i` in `WeightedHilbertScale`. -/
theorem hasSum_coeff_smul_mode (u : WeightedHilbertScale weight hpos p) :
    HasSum (fun i ↦ u.coeff i • mode i) u := by
  refine (hasSum_repr_basis u).congr_fun fun i ↦ ?_
  rw [basis_apply_eq_smul_mode, smul_smul, mul_right_comm ((weight i) ^ p) (u.coeff i),
    ← Real.rpow_add (hpos i), add_neg_cancel, Real.rpow_zero, one_mul]

/-- Series identity `∑' i, u.coeff i • mode i = u` in `WeightedHilbertScale`. -/
theorem tsum_coeff_smul_mode (u : WeightedHilbertScale weight hpos p) :
    ∑' i, u.coeff i • mode i = u :=
  (hasSum_coeff_smul_mode u).tsum_eq

end

/-! ### 4. Canonical Bridges to Ambient Hilbert Spaces (`p ≥ 0`) -/

section

variable {ι H : Type*} {weight : ι → ℝ} {hpos : ∀ i, 0 < weight i}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Canonical linear isometric equivalence `WeightedHilbertScale weight hpos 0 ≃ₗᵢ[ℝ] H`
associated to a Hilbert basis `b : HilbertBasis ι ℝ H`. -/
def zeroEquiv (b : HilbertBasis ι ℝ H) : WeightedHilbertScale weight hpos 0 ≃ₗᵢ[ℝ] H :=
  (toLpEquiv (weight := weight) (hpos := hpos) (p := 0)).trans b.repr.symm

/-- Definitional formula for `zeroEquiv b` via `toLpEquiv` and `b.repr.symm`. -/
theorem zeroEquiv_apply (b : HilbertBasis ι ℝ H) (u : WeightedHilbertScale weight hpos 0) :
    zeroEquiv b u = b.repr.symm (toLpEquiv u) :=
  (rfl)

@[simp]
theorem repr_zeroEquiv (b : HilbertBasis ι ℝ H) (u : WeightedHilbertScale weight hpos 0)
    (i : ι) : b.repr (zeroEquiv b u) i = u.coeff i := by
  rw [zeroEquiv_apply, b.repr.apply_symm_apply, toLpEquiv_apply, Real.rpow_zero, one_mul]

@[simp]
theorem zeroEquiv_symm_coeff (b : HilbertBasis ι ℝ H) (x : H) (i : ι) :
    ((zeroEquiv (weight := weight) (hpos := hpos) b).symm x).coeff i = b.repr x i := by
  have h : (zeroEquiv (weight := weight) (hpos := hpos) b).symm x =
      (toLpEquiv (weight := weight) (hpos := hpos) (p := 0)).symm (b.repr x) :=
    (rfl)
  rw [h, coeff_toLpEquiv_symm, neg_zero, Real.rpow_zero, one_mul]

@[simp]
theorem zeroEquiv_mode (b : HilbertBasis ι ℝ H) (i : ι) :
    zeroEquiv (weight := weight) (hpos := hpos) b (mode i) = b i := by
  classical
  apply b.repr.injective
  ext j
  rw [repr_zeroEquiv, coeff_mode, b.repr_self, lp.single_apply, Pi.single_apply]

/-- Canonical linear isometric equivalence identifying `WeightedHilbertScale weight hpos p`
with `b.HilbertScale weight hpos p` when `p ≥ 0` and `c ≤ weight i` for some `c > 0`. -/
def equivHilbertScale (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) :
    WeightedHilbertScale weight hpos p ≃ₗᵢ[ℝ] b.HilbertScale weight hpos p :=
  (toLpEquiv (weight := weight) (hpos := hpos) (p := p)).trans
    (HilbertBasis.HilbertScale.toLpEquiv b weight hpos hc hlow hp).symm

@[simp]
theorem repr_val_equivHilbertScale (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) (u : WeightedHilbertScale weight hpos p) (i : ι) :
    b.repr (equivHilbertScale b hc hlow hp u).val i = u.coeff i := by
  rw [equivHilbertScale, LinearIsometryEquiv.trans_apply,
    HilbertBasis.HilbertScale.repr_toLpEquiv_symm, toLpEquiv_apply, ← mul_assoc,
    ← Real.rpow_add (hpos i), neg_add_cancel, Real.rpow_zero, one_mul]

/-- The underlying vector in `H` of `equivHilbertScale b hc hlow hp u` is the Hilbert-basis
series `∑' i, u.coeff i • b i`. -/
theorem val_equivHilbertScale (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) (u : WeightedHilbertScale weight hpos p) :
    (equivHilbertScale b hc hlow hp u).val = ∑' i, u.coeff i • b i := by
  have hsum := b.hasSum_repr (equivHilbertScale b hc hlow hp u).val
  simp_rw [repr_val_equivHilbertScale] at hsum
  exact hsum.tsum_eq.symm

@[simp]
theorem repr_equivHilbertScale_symm (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) (v : b.HilbertScale weight hpos p) (i : ι) :
    ((equivHilbertScale b hc hlow hp).symm v).coeff i = b.repr v.val i := by
  have hsymm :
      (equivHilbertScale b hc hlow hp).symm v =
        (toLpEquiv (weight := weight) (hpos := hpos) (p := p)).symm
          (HilbertBasis.HilbertScale.toLpEquiv b weight hpos hc hlow hp v) :=
    (rfl)
  rw [hsymm, coeff_toLpEquiv_symm, HilbertBasis.HilbertScale.toLpEquiv_apply, ← mul_assoc,
    ← Real.rpow_add (hpos i), neg_add_cancel, Real.rpow_zero, one_mul]

/-- Continuous linear embedding `WeightedHilbertScale weight hpos p →L[ℝ] H` into an ambient
Hilbert space with Hilbert basis `b`, when `p ≥ 0` and `c ≤ weight i` for some `c > 0`. -/
def toAmbientCLM (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) : WeightedHilbertScale weight hpos p →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (equivHilbertScale b hc hlow hp u).val
      map_add' := fun u v ↦ by simp
      map_smul' := fun r u ↦ by simp }
    (c ^ (-p))
    fun u ↦ by
      have h := b.norm_le_mul_hilbertScaleNorm hc hlow hp (equivHilbertScale b hc hlow hp u).mem
      rwa [← HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
        LinearIsometryEquiv.norm_map] at h

/-- Definitional formula for `toAmbientCLM`. -/
theorem toAmbientCLM_apply (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) (u : WeightedHilbertScale weight hpos p) :
    toAmbientCLM b hc hlow hp u = (equivHilbertScale b hc hlow hp u).val :=
  (rfl)

/-- Operator norm bound `‖toAmbientCLM b hc hlow hp‖ ≤ c ^ (-p)`. -/
theorem norm_toAmbientCLM_le (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) :
    ‖toAmbientCLM (weight := weight) (hpos := hpos) b hc hlow hp‖ ≤ c ^ (-p) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hc.le _) _

@[simp]
theorem repr_toAmbientCLM (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) (u : WeightedHilbertScale weight hpos p) (i : ι) :
    b.repr (toAmbientCLM b hc hlow hp u) i = u.coeff i := by
  rw [toAmbientCLM_apply, repr_val_equivHilbertScale]

/-- The ambient Hilbert-space embedding `toAmbientCLM` is injective. -/
theorem toAmbientCLM_injective (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) :
    Function.Injective (toAmbientCLM (weight := weight) (hpos := hpos) b hc hlow hp) := by
  intro u v huv
  ext i
  have := congrArg (fun x : H ↦ b.repr x i) huv
  simpa only [repr_toAmbientCLM] using this

@[simp]
theorem toAmbientCLM_mode (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) (i : ι) :
    toAmbientCLM (weight := weight) (hpos := hpos) b hc hlow hp (mode i) = b i := by
  classical
  apply b.repr.injective
  ext j
  rw [repr_toAmbientCLM, coeff_mode, b.repr_self, lp.single_apply, Pi.single_apply]

/-- The ambient Hilbert-space embedding `toAmbientCLM` has dense range in `H`. -/
theorem denseRange_toAmbientCLM (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) :
    DenseRange (toAmbientCLM (weight := weight) (hpos := hpos) b hc hlow hp) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro x
  let R : Submodule ℝ H :=
    LinearMap.range (toAmbientCLM (weight := weight) (hpos := hpos) b hc hlow hp).toLinearMap
  have hle : Submodule.span ℝ (Set.range b) ≤ R := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨mode i, toAmbientCLM_mode b hc hlow hp i⟩
  have htop : R.topologicalClosure = ⊤ :=
    eq_top_iff.mpr (b.dense_span.ge.trans (Submodule.topologicalClosure_mono hle))
  have hx : x ∈ (R.topologicalClosure : Set H) := htop ▸ Submodule.mem_top
  rw [Submodule.topologicalClosure_coe] at hx
  simpa only [R, LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hx

end

/-! ### 5. Scale Inclusions, Diagonal Operators, Finite Projections, and Power Isometries -/

section

variable {ι : Type*} {weight : ι → ℝ} {hpos : ∀ i, 0 < weight i}

private lemma norm_le_mul_of_term_le {p q C : ℝ} (hC : 0 ≤ C)
    (u : WeightedHilbertScale weight hpos p) (v : WeightedHilbertScale weight hpos q)
    (hle : ∀ i, (weight i) ^ (2 * q) * (v.coeff i) ^ 2 ≤
      C ^ 2 * ((weight i) ^ (2 * p) * (u.coeff i) ^ 2)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hsum :
      ∑' i, (weight i) ^ (2 * q) * (v.coeff i) ^ 2 ≤
        C ^ 2 * ∑' i, (weight i) ^ (2 * p) * (u.coeff i) ^ 2 := by
    rw [← tsum_mul_left]
    exact v.summable_sq.tsum_le_tsum hle (u.summable_sq.mul_left (C ^ 2))
  have hsq : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum]
    exact hsum
  nlinarith [norm_nonneg v, mul_nonneg hC (norm_nonneg u)]

private theorem rpow_two_mul_le_of_le {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i)
    (hpq : p ≤ q) (i : ι) :
    (weight i) ^ (2 * p) ≤ c ^ (2 * (p - q)) * (weight i) ^ (2 * q) := by
  have hi : 0 < weight i := hc.trans_le (hlow i)
  have hsplit : (weight i) ^ (2 * p) = (weight i) ^ (2 * (p - q)) * (weight i) ^ (2 * q) := by
    rw [← Real.rpow_add hi]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hc (hlow i) (by linarith))
    (Real.rpow_nonneg hi.le _)

/-- Monotonicity of weighted $\ell^2$ summability in the scale exponent when `c ≤ weight i` for
some `c > 0`. -/
theorem summable_sq_of_le {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i) (hpq : p ≤ q)
    (u : WeightedHilbertScale weight hpos q) :
    Summable fun i ↦ (weight i) ^ (2 * p) * (u.coeff i) ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.rpow_nonneg (hpos i).le _) (sq_nonneg _)) (fun i ↦ ?_)
    (u.summable_sq.mul_left (c ^ (2 * (p - q))))
  calc
    (weight i) ^ (2 * p) * (u.coeff i) ^ 2
        ≤ (c ^ (2 * (p - q)) * (weight i) ^ (2 * q)) * (u.coeff i) ^ 2 :=
      mul_le_mul_of_nonneg_right (rpow_two_mul_le_of_le hc hlow hpq i) (sq_nonneg _)
    _ = c ^ (2 * (p - q)) * ((weight i) ^ (2 * q) * (u.coeff i) ^ 2) := by ring

/-- Continuous linear scale inclusion `H^q →L[ℝ] H^p` for exponents `p ≤ q` when
`c ≤ weight i` for some `c > 0`. -/
def inclusionCLM {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i) (hpq : p ≤ q) :
    WeightedHilbertScale weight hpos q →L[ℝ] WeightedHilbertScale weight hpos p :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff, summable_sq_of_le hc hlow hpq u⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (c ^ (p - q))
    fun u ↦ norm_le_mul_of_term_le (Real.rpow_nonneg hc.le _) u
      ⟨u.coeff, summable_sq_of_le hc hlow hpq u⟩ fun i ↦ by
        calc
          (weight i) ^ (2 * p) * (u.coeff i) ^ 2
              ≤ (c ^ (2 * (p - q)) * (weight i) ^ (2 * q)) * (u.coeff i) ^ 2 :=
            mul_le_mul_of_nonneg_right (rpow_two_mul_le_of_le hc hlow hpq i) (sq_nonneg _)
          _ = (c ^ (p - q)) ^ 2 * ((weight i) ^ (2 * q) * (u.coeff i) ^ 2) := by
            have hpow : (c ^ (p - q)) ^ 2 = c ^ (2 * (p - q)) := by
              rw [← Real.rpow_two, ← Real.rpow_mul hc.le, mul_comm]
            rw [hpow, mul_assoc]

@[simp]
theorem coeff_inclusionCLM {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i) (hpq : p ≤ q)
    (u : WeightedHilbertScale weight hpos q) (i : ι) :
    (inclusionCLM hc hlow hpq u).coeff i = u.coeff i :=
  (rfl)

/-- Operator norm bound `‖inclusionCLM hc hlow hpq‖ ≤ c ^ (p - q)` for `p ≤ q`. -/
theorem norm_inclusionCLM_le {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i) (hpq : p ≤ q) :
    ‖inclusionCLM (weight := weight) (hpos := hpos) hc hlow hpq‖ ≤ c ^ (p - q) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hc.le _) _

/-- Every scale inclusion `inclusionCLM` is injective. -/
theorem inclusionCLM_injective {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i)
    (hpq : p ≤ q) :
    Function.Injective (inclusionCLM (weight := weight) (hpos := hpos) hc hlow hpq) := by
  intro u v huv
  ext i
  have h := congrArg (fun w : WeightedHilbertScale weight hpos p ↦ w.coeff i) huv
  simpa only [coeff_inclusionCLM] using h

@[simp]
theorem inclusionCLM_mode {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i) (hpq : p ≤ q)
    (i : ι) :
    inclusionCLM (weight := weight) (hpos := hpos) hc hlow hpq (mode i) = mode i := by
  classical
  ext j
  simp [coeff_inclusionCLM, coeff_mode]

/-- Every scale inclusion `inclusionCLM` has dense range. -/
theorem denseRange_inclusionCLM {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i)
    (hpq : p ≤ q) :
    DenseRange (inclusionCLM (weight := weight) (hpos := hpos) hc hlow hpq) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro u
  refine mem_closure_of_tendsto (hasSum_coeff_smul_mode u) (Eventually.of_forall fun S ↦ ?_)
  refine ⟨∑ i ∈ S, u.coeff i • mode i, ?_⟩
  simp only [map_sum, map_smul, inclusionCLM_mode]

/-- Functorial composition law for scale inclusions. -/
theorem inclusionCLM_comp {c p q r : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i) (hpq : p ≤ q)
    (hqr : q ≤ r) :
    (inclusionCLM (weight := weight) (hpos := hpos) hc hlow hpq).comp
        (inclusionCLM hc hlow hqr) =
      inclusionCLM hc hlow (hpq.trans hqr) := by
  ext u i
  simp

@[simp]
theorem inclusionCLM_refl {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i) :
    inclusionCLM (weight := weight) (hpos := hpos) hc hlow (le_refl p) =
      ContinuousLinearMap.id ℝ (WeightedHilbertScale weight hpos p) := by
  ext u i
  simp

private lemma diagMap_term_le {p q : ℝ} (m : ι → ℝ) {C : ℝ}
    (hm : ∀ i, |m i| * (weight i) ^ (q - p) ≤ C) (u : WeightedHilbertScale weight hpos p)
    (i : ι) :
    (weight i) ^ (2 * q) * (m i * u.coeff i) ^ 2 ≤
      C ^ 2 * ((weight i) ^ (2 * p) * (u.coeff i) ^ 2) := by
  have hsq_le : (|m i| * (weight i) ^ (q - p)) ^ 2 ≤ C ^ 2 := by
    have ha : 0 ≤ |m i| * (weight i) ^ (q - p) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hpos i).le _)
    nlinarith [hm i]
  have heq :
      (weight i) ^ (2 * q) * (m i * u.coeff i) ^ 2 =
        (|m i| * (weight i) ^ (q - p)) ^ 2 * ((weight i) ^ (2 * p) * (u.coeff i) ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs, ← Real.rpow_two ((weight i) ^ (q - p)),
      ← Real.rpow_mul (hpos i).le]
    calc
      (weight i) ^ (2 * q) * ((m i) ^ 2 * (u.coeff i) ^ 2)
          = (m i) ^ 2 * (((weight i) ^ ((q - p) * 2) * (weight i) ^ (2 * p)) *
            (u.coeff i) ^ 2) := by
          rw [← Real.rpow_add (hpos i)]
          have hexp : (q - p) * 2 + 2 * p = 2 * q := by ring
          rw [hexp]; ring
      _ = ((m i) ^ 2 * (weight i) ^ ((q - p) * 2)) *
            ((weight i) ^ (2 * p) * (u.coeff i) ^ 2) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hsq_le
    (mul_nonneg (Real.rpow_nonneg (hpos i).le _) (sq_nonneg _))

private lemma summable_diagMap {p q : ℝ} (m : ι → ℝ) {C : ℝ}
    (hm : ∀ i, |m i| * (weight i) ^ (q - p) ≤ C) (u : WeightedHilbertScale weight hpos p) :
    Summable fun i ↦ (weight i) ^ (2 * q) * (m i * u.coeff i) ^ 2 :=
  Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.rpow_nonneg (hpos i).le _) (sq_nonneg _))
    (diagMap_term_le m hm u) (u.summable_sq.mul_left (C ^ 2))

/-- Bounded diagonal operator `diagMap m : H^p →L[ℝ] H^q` acting coordinatewise by `m i`,
under the uniform weighted bound `|m i| * (weight i) ^ (q - p) ≤ C`. -/
def diagMap {p q : ℝ} (m : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| * (weight i) ^ (q - p) ≤ C) :
    WeightedHilbertScale weight hpos p →L[ℝ] WeightedHilbertScale weight hpos q :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ m i * u.coeff i, summable_diagMap m hm u⟩
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun a u ↦ by ext i; simp [mul_left_comm] }
    C
    fun u ↦ norm_le_mul_of_term_le hC u ⟨fun i ↦ m i * u.coeff i, summable_diagMap m hm u⟩
      (diagMap_term_le m hm u)

@[simp]
theorem coeff_diagMap {p q : ℝ} (m : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| * (weight i) ^ (q - p) ≤ C) (u : WeightedHilbertScale weight hpos p)
    (i : ι) : (diagMap m hC hm u).coeff i = m i * u.coeff i :=
  (rfl)

/-- Operator norm bound `‖diagMap m hC hm‖ ≤ C`. -/
theorem norm_diagMap_le {p q : ℝ} (m : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| * (weight i) ^ (q - p) ≤ C) :
    ‖diagMap (weight := weight) (hpos := hpos) (p := p) (q := q) m hC hm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

@[simp]
theorem diagMap_mode {p q : ℝ} (m : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| * (weight i) ^ (q - p) ≤ C) (i : ι) :
    diagMap (weight := weight) (hpos := hpos) (p := p) (q := q) m hC hm (mode i) =
      m i • mode i := by
  classical
  ext j
  simp_rw [coeff_diagMap, coeff_smul, coeff_mode]
  by_cases h : j = i <;> simp [h]

/-- Bounded diagonal operator `diagCLM m : H^p →L[ℝ] H^p` associated to a bounded multiplier
`m : ι → ℝ` (`|m i| ≤ C`). -/
def diagCLM {p : ℝ} (m : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C) :
    WeightedHilbertScale weight hpos p →L[ℝ] WeightedHilbertScale weight hpos p :=
  diagMap m hC fun i ↦ by simpa only [sub_self, Real.rpow_zero, mul_one] using hm i

@[simp]
theorem coeff_diagCLM {p : ℝ} (m : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C)
    (u : WeightedHilbertScale weight hpos p) (i : ι) :
    (diagCLM m hC hm u).coeff i = m i * u.coeff i :=
  (rfl)

/-- Operator norm bound `‖diagCLM m hC hm‖ ≤ C`. -/
theorem norm_diagCLM_le {p : ℝ} (m : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C) :
    ‖diagCLM (weight := weight) (hpos := hpos) (p := p) m hC hm‖ ≤ C :=
  norm_diagMap_le m hC _

@[simp]
theorem diagCLM_mode {p : ℝ} (m : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C) (i : ι) :
    diagCLM (weight := weight) (hpos := hpos) (p := p) m hC hm (mode i) = m i • mode i :=
  diagMap_mode m hC _ i

/-- Orthogonal projection `projFinset S` onto the coordinates indexed by a finite set
`S : Finset ι`. -/
def projFinset {p : ℝ} (S : Finset ι) :
    WeightedHilbertScale weight hpos p →L[ℝ] WeightedHilbertScale weight hpos p :=
  diagCLM (fun i ↦ by classical exact if i ∈ S then 1 else 0) zero_le_one fun i ↦ by
    classical
    split_ifs <;> norm_num

/-- On `i ∈ S`, `projFinset S u` preserves the `i`-th coordinate of `u`. -/
theorem coeff_projFinset_of_mem {p : ℝ} {S : Finset ι} (u : WeightedHilbertScale weight hpos p)
    {i : ι} (hi : i ∈ S) : (projFinset S u).coeff i = u.coeff i := by
  classical
  rw [projFinset, coeff_diagCLM]
  simp [hi]

/-- On `i ∉ S`, `projFinset S u` has vanishing `i`-th coordinate. -/
theorem coeff_projFinset_of_notMem {p : ℝ} {S : Finset ι} (u : WeightedHilbertScale weight hpos p)
    {i : ι} (hi : i ∉ S) : (projFinset S u).coeff i = 0 := by
  classical
  rw [projFinset, coeff_diagCLM]
  simp [hi]

@[simp]
theorem coeff_projFinset [DecidableEq ι] {p : ℝ} (S : Finset ι)
    (u : WeightedHilbertScale weight hpos p) (i : ι) :
    (projFinset S u).coeff i = if i ∈ S then u.coeff i else 0 := by
  by_cases hi : i ∈ S
  · simp [hi, coeff_projFinset_of_mem u hi]
  · simp [hi, coeff_projFinset_of_notMem u hi]

/-- Explicit finite-sum representation `projFinset S u = ∑ i ∈ S, u.coeff i • mode i`. -/
theorem projFinset_eq_sum {p : ℝ} (S : Finset ι) (u : WeightedHilbertScale weight hpos p) :
    projFinset S u = ∑ i ∈ S, u.coeff i • mode i := by
  classical
  ext j
  rw [coeff_sum, coeff_projFinset]
  simp only [coeff_smul, coeff_mode, mul_ite, mul_one, mul_zero, eq_comm (a := j),
    Finset.sum_ite_eq']

/-- The finite-coordinate projection `projFinset S` is contractive (`‖projFinset S‖ ≤ 1`). -/
theorem norm_projFinset_le {p : ℝ} (S : Finset ι) :
    ‖projFinset (weight := weight) (hpos := hpos) (p := p) S‖ ≤ 1 :=
  norm_diagCLM_le _ zero_le_one _

/-- Squared norm of the finite-coordinate projection `projFinset S u`. -/
theorem norm_projFinset_sq {p : ℝ} (S : Finset ι) (u : WeightedHilbertScale weight hpos p) :
    ‖projFinset S u‖ ^ 2 = ∑ i ∈ S, (weight i) ^ (2 * p) * (u.coeff i) ^ 2 := by
  classical
  rw [norm_sq_eq_tsum, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [coeff_projFinset_of_mem u hi]
  · intro i hi
    simp [coeff_projFinset_of_notMem u hi]

/-- Orthogonality of `projFinset S u` and the tail `u - projFinset S u`. -/
theorem inner_projFinset_sub {p : ℝ} (S : Finset ι) (u : WeightedHilbertScale weight hpos p) :
    ⟪projFinset S u, u - projFinset S u⟫ = 0 := by
  classical
  rw [inner_def]
  have hzero :
      (fun i ↦ (weight i) ^ (2 * p) * (projFinset S u).coeff i * (u - projFinset S u).coeff i) =
        fun _ ↦ (0 : ℝ) := by
    ext i
    by_cases hi : i ∈ S
    · simp [coeff_projFinset_of_mem u hi]
    · simp [coeff_projFinset_of_notMem u hi]
  rw [hzero, tsum_zero]

/-- Pythagorean decomposition `‖projFinset S u‖ ^ 2 + ‖u - projFinset S u‖ ^ 2 = ‖u‖ ^ 2`. -/
theorem norm_projFinset_sq_add_norm_sub_sq {p : ℝ} (S : Finset ι)
    (u : WeightedHilbertScale weight hpos p) :
    ‖projFinset S u‖ ^ 2 + ‖u - projFinset S u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hsplit : u = projFinset S u + (u - projFinset S u) := by abel
  conv_rhs => rw [hsplit]
  rw [norm_add_sq_real, inner_projFinset_sub S u]
  ring

/-- Tail squared-norm identity `‖u - projFinset S u‖ ^ 2 = ‖u‖ ^ 2 - ∑ i ∈ S, ...`. -/
theorem norm_sub_projFinset_sq {p : ℝ} (S : Finset ι) (u : WeightedHilbertScale weight hpos p) :
    ‖u - projFinset S u‖ ^ 2 = ‖u‖ ^ 2 - ∑ i ∈ S, (weight i) ^ (2 * p) * (u.coeff i) ^ 2 := by
  rw [← norm_projFinset_sq S u]
  linarith [norm_projFinset_sq_add_norm_sub_sq S u]

/-- Fractional spectral power isometric equivalence `H^(p + r) ≃ₗᵢ[ℝ] H^p`, valid for all
real orders `p, r : ℝ` (including negative orders) and multiplying the `i`-th coordinate by
`(weight i) ^ r`. -/
def powerEquiv (p r : ℝ) :
    WeightedHilbertScale weight hpos (p + r) ≃ₗᵢ[ℝ] WeightedHilbertScale weight hpos p :=
  (toLpEquiv (weight := weight) (hpos := hpos) (p := p + r)).trans
    (toLpEquiv (weight := weight) (hpos := hpos) (p := p)).symm

@[simp]
theorem coeff_powerEquiv (p r : ℝ) (u : WeightedHilbertScale weight hpos (p + r)) (i : ι) :
    (powerEquiv p r u).coeff i = (weight i) ^ r * u.coeff i := by
  rw [powerEquiv, LinearIsometryEquiv.trans_apply, coeff_toLpEquiv_symm, toLpEquiv_apply,
    ← mul_assoc, ← Real.rpow_add (hpos i)]
  congr 2
  ring

@[simp]
theorem coeff_powerEquiv_symm (p r : ℝ) (v : WeightedHilbertScale weight hpos p) (i : ι) :
    ((powerEquiv (weight := weight) (hpos := hpos) p r).symm v).coeff i =
      (weight i) ^ (-r) * v.coeff i := by
  have hsymm :
      (powerEquiv (weight := weight) (hpos := hpos) p r).symm v =
        (toLpEquiv (weight := weight) (hpos := hpos) (p := p + r)).symm (toLpEquiv v) :=
    (rfl)
  rw [hsymm, coeff_toLpEquiv_symm, toLpEquiv_apply, ← mul_assoc, ← Real.rpow_add (hpos i)]
  congr 2
  ring

@[simp]
theorem powerEquiv_mode (p r : ℝ) (i : ι) :
    powerEquiv (weight := weight) (hpos := hpos) p r (mode i) = (weight i) ^ r • mode i := by
  classical
  ext j
  simp_rw [coeff_powerEquiv, coeff_smul, coeff_mode]
  by_cases h : j = i <;> simp [h]

/-- Isometric inner-product preservation under `powerEquiv`. -/
theorem inner_powerEquiv (p r : ℝ) (u v : WeightedHilbertScale weight hpos (p + r)) :
    ⟪powerEquiv p r u, powerEquiv p r v⟫ = ⟪u, v⟫ :=
  (powerEquiv p r).inner_map_map u v

end

/-! ### 6. Dual Pairing, Riesz Identification, and Gelfand-Triple Compatibility -/

section

variable {ι : Type*} {weight : ι → ℝ} {hpos : ∀ i, 0 < weight i}

/-- Canonical bilinear duality pairing between `H^p` and `H^(-p)` given by
`∑' i, u.coeff i * v.coeff i`. -/
def dualityPairing (p : ℝ) (u : WeightedHilbertScale weight hpos p)
    (v : WeightedHilbertScale weight hpos (-p)) : ℝ :=
  ∑' i, u.coeff i * v.coeff i

private lemma coeff_mul_coeff_eq_inner_toLp (p : ℝ) (u : WeightedHilbertScale weight hpos p)
    (v : WeightedHilbertScale weight hpos (-p)) (i : ι) :
    u.coeff i * v.coeff i = ⟪toLpEquiv u i, toLpEquiv v i⟫_ℝ := by
  rw [toLpEquiv_apply, toLpEquiv_apply, RCLike.inner_apply, conj_trivial]
  calc
    u.coeff i * v.coeff i
        = ((weight i) ^ p * (weight i) ^ (-p)) * (u.coeff i * v.coeff i) := by
          rw [← Real.rpow_add (hpos i), add_neg_cancel, Real.rpow_zero, one_mul]
    _ = (weight i) ^ (-p) * v.coeff i * ((weight i) ^ p * u.coeff i) := by ring

/-- The coordinatewise products `u.coeff i * v.coeff i` defining `dualityPairing` are summable. -/
theorem summable_dualityPairing (p : ℝ) (u : WeightedHilbertScale weight hpos p)
    (v : WeightedHilbertScale weight hpos (-p)) :
    Summable fun i ↦ u.coeff i * v.coeff i := by
  have hterm : (fun i ↦ u.coeff i * v.coeff i) = fun i ↦ ⟪toLpEquiv u i, toLpEquiv v i⟫_ℝ :=
    funext (coeff_mul_coeff_eq_inner_toLp p u v)
  rw [hterm]
  exact lp.summable_inner (toLpEquiv u) (toLpEquiv v)

/-- Identity expressing `dualityPairing p u v` as the $\ell^2$ inner product of `toLpEquiv u`
and `toLpEquiv v`. -/
theorem dualityPairing_eq_inner_toLpEquiv (p : ℝ) (u : WeightedHilbertScale weight hpos p)
    (v : WeightedHilbertScale weight hpos (-p)) :
    dualityPairing p u v = ⟪toLpEquiv u, toLpEquiv v⟫ := by
  rw [dualityPairing, lp.inner_eq_tsum]
  congr 1
  exact funext (coeff_mul_coeff_eq_inner_toLp p u v)

/-- Cauchy–Schwarz bound for the duality pairing: `|dualityPairing p u v| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_dualityPairing_le (p : ℝ) (u : WeightedHilbertScale weight hpos p)
    (v : WeightedHilbertScale weight hpos (-p)) :
    |dualityPairing p u v| ≤ ‖u‖ * ‖v‖ := by
  rw [dualityPairing_eq_inner_toLpEquiv, ← toLpEquiv.norm_map u, ← toLpEquiv.norm_map v]
  exact abs_real_inner_le_norm (toLpEquiv u) (toLpEquiv v)

@[simp]
theorem dualityPairing_zero_left (p : ℝ) (v : WeightedHilbertScale weight hpos (-p)) :
    dualityPairing p 0 v = 0 := by
  simp [dualityPairing]

@[simp]
theorem dualityPairing_zero_right (p : ℝ) (u : WeightedHilbertScale weight hpos p) :
    dualityPairing p u 0 = 0 := by
  simp [dualityPairing]

/-- Additivity in the first argument of `dualityPairing`. -/
theorem dualityPairing_add_left (p : ℝ) (u₁ u₂ : WeightedHilbertScale weight hpos p)
    (v : WeightedHilbertScale weight hpos (-p)) :
    dualityPairing p (u₁ + u₂) v = dualityPairing p u₁ v + dualityPairing p u₂ v := by
  simp [dualityPairing_eq_inner_toLpEquiv, inner_add_left]

/-- Additivity in the second argument of `dualityPairing`. -/
theorem dualityPairing_add_right (p : ℝ) (u : WeightedHilbertScale weight hpos p)
    (v₁ v₂ : WeightedHilbertScale weight hpos (-p)) :
    dualityPairing p u (v₁ + v₂) = dualityPairing p u v₁ + dualityPairing p u v₂ := by
  simp [dualityPairing_eq_inner_toLpEquiv, inner_add_right]

/-- Scalar homogeneity in the first argument of `dualityPairing`. -/
theorem dualityPairing_smul_left (p : ℝ) (a : ℝ) (u : WeightedHilbertScale weight hpos p)
    (v : WeightedHilbertScale weight hpos (-p)) :
    dualityPairing p (a • u) v = a * dualityPairing p u v := by
  simp [dualityPairing_eq_inner_toLpEquiv, inner_smul_left]

/-- Scalar homogeneity in the second argument of `dualityPairing`. -/
theorem dualityPairing_smul_right (p : ℝ) (a : ℝ) (u : WeightedHilbertScale weight hpos p)
    (v : WeightedHilbertScale weight hpos (-p)) :
    dualityPairing p u (a • v) = a * dualityPairing p u v := by
  simp [dualityPairing_eq_inner_toLpEquiv, inner_smul_right]

@[simp]
theorem dualityPairing_mode_left (p : ℝ) (i : ι) (v : WeightedHilbertScale weight hpos (-p)) :
    dualityPairing p (mode i) v = v.coeff i := by
  rw [dualityPairing, tsum_eq_single i]
  · rw [coeff_mode_self, one_mul]
  · intro j hj
    rw [coeff_mode_of_ne hj, zero_mul]

@[simp]
theorem dualityPairing_mode_right (p : ℝ) (u : WeightedHilbertScale weight hpos p) (i : ι) :
    dualityPairing p u (mode i) = u.coeff i := by
  rw [dualityPairing, tsum_eq_single i]
  · rw [coeff_mode_self, mul_one]
  · intro j hj
    rw [coeff_mode_of_ne hj, mul_zero]

/-- Symmetry of the duality pairing between `H^p` and `H^(-p)`. -/
theorem dualityPairing_symm (p : ℝ) (u : WeightedHilbertScale weight hpos p)
    (v : WeightedHilbertScale weight hpos (-p)) :
    dualityPairing (-p) v ⟨u.coeff, by simpa only [neg_neg] using u.summable_sq⟩ =
      dualityPairing p u v := by
  rw [dualityPairing, dualityPairing]
  congr 1; ext i; ring

/-- At order zero, `dualityPairing` reduces to the `H^0` inner product. -/
theorem dualityPairing_eq_inner_zero (u v : WeightedHilbertScale weight hpos 0) :
    dualityPairing 0 u ⟨v.coeff, by simpa only [neg_zero] using v.summable_sq⟩ = ⟪u, v⟫ := by
  rw [dualityPairing, inner_def]
  congr 1; ext i
  simp

/-- Compatibility of `dualityPairing` with scale inclusions `inclusionCLM`: for `p ≤ q`,
pairing in `(p, -p)` after embedding `H^q ↪ H^p` equals pairing in `(q, -q)` after embedding
`H^(-p) ↪ H^(-q)`. -/
theorem dualityPairing_inclusion {c p q : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i)
    (hpq : p ≤ q) (u : WeightedHilbertScale weight hpos q)
    (v : WeightedHilbertScale weight hpos (-p)) :
    dualityPairing p (inclusionCLM hc hlow hpq u) v =
      dualityPairing q u (inclusionCLM hc hlow (neg_le_neg hpq) v) := by
  simp [dualityPairing]

/-- Pivot compatibility of `dualityPairing` with `H^0` when `0 ≤ p`: pairing `u ∈ H^p` with
`w ∈ H^0` viewed in `H^(-p)` equals the `H^0` inner product of `u` and `w`. -/
theorem dualityPairing_inclusion_zero {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ weight i)
    (hp : 0 ≤ p) (u : WeightedHilbertScale weight hpos p)
    (w : WeightedHilbertScale weight hpos 0) :
    dualityPairing p u (inclusionCLM hc hlow (neg_nonpos.mpr hp) w) =
      ⟪inclusionCLM hc hlow hp u, w⟫ := by
  rw [dualityPairing, inner_def]
  congr 1; ext i
  simp

/-- Canonical linear isometric equivalence `StrongDual ℝ H^p ≃ₗᵢ[ℝ] H^(-p)` identifying the
strong dual of `WeightedHilbertScale weight hpos p` with `WeightedHilbertScale weight hpos (-p)`
via `dualityPairing`. -/
def dualityEquiv (p : ℝ) :
    StrongDual ℝ (WeightedHilbertScale weight hpos p) ≃ₗᵢ[ℝ]
      WeightedHilbertScale weight hpos (-p) :=
  let riesz :
      StrongDual ℝ (WeightedHilbertScale weight hpos p) ≃ₗᵢ[ℝ]
        WeightedHilbertScale weight hpos p :=
    { (InnerProductSpace.toDual ℝ (WeightedHilbertScale weight hpos p)).symm with
      map_smul' := fun r ℓ ↦ by simp }
  (riesz.trans (toLpEquiv (weight := weight) (hpos := hpos) (p := p))).trans
    (toLpEquiv (weight := weight) (hpos := hpos) (p := -p)).symm

@[simp]
theorem coeff_dualityEquiv (p : ℝ)
    (ℓ : StrongDual ℝ (WeightedHilbertScale weight hpos p)) (i : ι) :
    (dualityEquiv p ℓ).coeff i = ℓ (mode i) := by
  have h1 :
      (dualityEquiv p ℓ).coeff i =
        (weight i) ^ (2 * p) *
          ((InnerProductSpace.toDual ℝ (WeightedHilbertScale weight hpos p)).symm ℓ).coeff i := by
    change ((toLpEquiv (weight := weight) (hpos := hpos) (p := -p)).symm
      (toLpEquiv ((InnerProductSpace.toDual ℝ
        (WeightedHilbertScale weight hpos p)).symm ℓ))).coeff i = _
    rw [coeff_toLpEquiv_symm, toLpEquiv_apply, neg_neg, ← mul_assoc, ← Real.rpow_add (hpos i),
      two_mul]
  rw [h1, ← inner_mode_right _ i, InnerProductSpace.toDual_symm_apply]

@[simp]
theorem dualityEquiv_symm_apply_apply (p : ℝ) (v : WeightedHilbertScale weight hpos (-p))
    (u : WeightedHilbertScale weight hpos p) :
    (dualityEquiv (weight := weight) (hpos := hpos) p).symm v u = dualityPairing p u v := by
  have hsymm :
      (dualityEquiv (weight := weight) (hpos := hpos) p).symm v =
        InnerProductSpace.toDual ℝ (WeightedHilbertScale weight hpos p)
          ((toLpEquiv (weight := weight) (hpos := hpos) (p := p)).symm (toLpEquiv v)) :=
    (rfl)
  rw [hsymm, InnerProductSpace.toDual_apply_apply, inner_def, dualityPairing]
  congr 1; ext i
  rw [coeff_toLpEquiv_symm, toLpEquiv_apply]
  calc
    (weight i) ^ (2 * p) * ((weight i) ^ (-p) * ((weight i) ^ (-p) * v.coeff i)) * u.coeff i
        = ((weight i) ^ (2 * p) * ((weight i) ^ (-p) * (weight i) ^ (-p))) *
            (u.coeff i * v.coeff i) := by ring
    _ = ((weight i) ^ (2 * p) * (weight i) ^ (-p + -p)) * (u.coeff i * v.coeff i) := by
          rw [← Real.rpow_add (hpos i)]
    _ = (weight i) ^ (2 * p + (-p + -p)) * (u.coeff i * v.coeff i) := by
          rw [← Real.rpow_add (hpos i)]
    _ = u.coeff i * v.coeff i := by
          have hexp : 2 * p + (-p + -p) = 0 := by ring
          rw [hexp, Real.rpow_zero, one_mul]

/-- Gelfand-triple compatibility: for `0 ≤ p` and `c ≤ weight i`, applying `dualityEquiv p`
to the Gelfand-triple dual embedding `(toAmbientCLM b hc hlow hp).gelfandDual h` yields the
canonical scale inclusion of `(zeroEquiv b).symm h` into `H^(-p)`. -/
theorem gelfandDual_toAmbientCLM_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) (h : H) :
    dualityEquiv p ((toAmbientCLM (weight := weight) (hpos := hpos) b hc hlow hp).gelfandDual h) =
      inclusionCLM hc hlow (neg_nonpos.mpr hp) ((zeroEquiv b).symm h) := by
  ext i
  rw [coeff_dualityEquiv, ContinuousLinearMap.gelfandDual_apply, toAmbientCLM_mode,
    real_inner_comm, ← b.repr_apply_apply, coeff_inclusionCLM, zeroEquiv_symm_coeff]

/-- Dual-side Gelfand-triple compatibility identity expressing
`(toAmbientCLM b hc hlow hp).gelfandDual h` in `StrongDual ℝ H^p` via `(dualityEquiv p).symm`. -/
theorem gelfandDual_toAmbientCLM_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {c p : ℝ} (hc : 0 < c)
    (hlow : ∀ i, c ≤ weight i) (hp : 0 ≤ p) (h : H) :
    (toAmbientCLM (weight := weight) (hpos := hpos) b hc hlow hp).gelfandDual h =
      (dualityEquiv p).symm
        (inclusionCLM hc hlow (neg_nonpos.mpr hp) ((zeroEquiv b).symm h)) :=
  (dualityEquiv p).eq_symm_apply.mpr (gelfandDual_toAmbientCLM_eq b hc hlow hp h)

end

/-! ### 7. Concrete Non-Vacuity and Separation Witnesses -/

section

/-- Non-vacuity witness: for every `p : ℝ`, the intrinsic weighted Hilbert scale on `ℕ` with
linear weights `n ↦ n + 1` is nontrivial. -/
theorem nontrivial_nat (p : ℝ) :
    Nontrivial
      (WeightedHilbertScale (fun n : ℕ ↦ (n : ℝ) + 1)
        (Nat.cast_add_one_pos (α := ℝ)) p) := by
  refine ⟨⟨0, mode 0, fun h ↦ ?_⟩⟩
  have hnorm :
      ‖(mode (weight := fun n : ℕ ↦ (n : ℝ) + 1)
        (hpos := Nat.cast_add_one_pos (α := ℝ)) (p := p) 0)‖ = 1 := by
    rw [norm_mode]
    simp
  rw [← h, norm_zero] at hnorm
  norm_num at hnorm

/-- Convergence witness for `H^(-1)`: the sequence `n ↦ (n + 1) ^ (-1 / 2)` is square-summable
with weight `(n + 1) ^ (-2)` by comparison with the convergent `p`-series `p = 3 > 1`. -/
theorem summable_invSqrt_neg_one :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * (-1 : ℝ)) * (((n : ℝ) + 1) ^ (-1 / 2 : ℝ)) ^ 2 := by
  have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hshift : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹ :=
    (summable_nat_add_iff 1).mpr hbase
  refine hshift.congr fun n ↦ ?_
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [← Real.rpow_two (((n : ℝ) + 1) ^ (-1 / 2 : ℝ)), ← Real.rpow_mul hpos.le,
    ← Real.rpow_add hpos]
  have hexp : 2 * (-1 : ℝ) + (-1 / 2 : ℝ) * 2 = -(3 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg hpos.le]
  simp

/-- Explicit separating element `n ↦ (n + 1) ^ (-1 / 2)` in `H^(-1)(ℕ; n + 1)`. -/
def invSqrtNegOne :
    WeightedHilbertScale (fun n : ℕ ↦ (n : ℝ) + 1)
      (Nat.cast_add_one_pos (α := ℝ)) (-1) :=
  ⟨fun n ↦ ((n : ℝ) + 1) ^ (-1 / 2 : ℝ), summable_invSqrt_neg_one⟩

@[simp]
theorem coeff_invSqrtNegOne (n : ℕ) :
    invSqrtNegOne.coeff n = ((n : ℝ) + 1) ^ (-1 / 2 : ℝ) :=
  (rfl)

/-- Divergence witness for `H^0`: the sequence `n ↦ (n + 1) ^ (-1 / 2)` fails `H^0`
square-summability because its squared coordinates form the harmonic series `∑ (n + 1)⁻¹`. -/
theorem not_summable_invSqrt_zero :
    ¬ Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * (0 : ℝ)) * (((n : ℝ) + 1) ^ (-1 / 2 : ℝ)) ^ 2 := by
  have hterm :
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * (0 : ℝ)) * (((n : ℝ) + 1) ^ (-1 / 2 : ℝ)) ^ 2) =
        fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹ := by
    ext n
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [mul_zero, Real.rpow_zero, one_mul, ← Real.rpow_two, ← Real.rpow_mul hpos.le]
    have hexp : (-1 / 2 : ℝ) * 2 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
    push_cast
    rfl
  rw [hterm]
  intro h
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1).mp h)

/-- Strict inclusion witness `H^0 ⊊ H^(-1)`: `invSqrtNegOne` does not lie in the image of the
canonical scale inclusion `H^0 ↪ H^(-1)`. -/
theorem invSqrtNegOne_notMem_range_inclusionCLM :
    invSqrtNegOne ∉
      Set.range (⇑(inclusionCLM (weight := fun n : ℕ ↦ (n : ℝ) + 1)
        (hpos := Nat.cast_add_one_pos (α := ℝ)) (c := 1) zero_lt_one
        (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num : (-1 : ℝ) ≤ 0))) := by
  rintro ⟨u, hu⟩
  apply not_summable_invSqrt_zero
  refine u.summable_sq.congr fun n ↦ ?_
  have hcoeff := congrArg (fun w : WeightedHilbertScale (fun n : ℕ ↦ (n : ℝ) + 1)
    (Nat.cast_add_one_pos (α := ℝ)) (-1) ↦ w.coeff n) hu
  simp only [coeff_inclusionCLM, coeff_invSqrtNegOne] at hcoeff
  rw [hcoeff]

end

end WeightedHilbertScale

end InnerProductSpace
