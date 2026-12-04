/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import TauCeti.Algebra.Module.ZLattice.Summable

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Schwartz Space of Rapidly Decreasing Functions on $\mathbb{Z}^d$

This module formalizes the Schwartz space $\mathcal{S}(\mathbb{Z}^d, \mathbb{C})$ of rapidly
decreasing complex-valued functions on the lattice $d \to \mathbb{Z}$ for a finite index type `d`
(`[Fintype d]`), equipped with the standard sup norm on $d \to \mathbb{Z}$.

## Main declarations

- `RapidDecayLattice.IsRapidDecay`: rapid polynomial decay predicate
  $\forall k \in \mathbb{N},\, \exists C,\, \forall n,\, (1 + \|n\|)^k \|f(n)\| \le C$.
- `RapidDecayLattice`: bundled carrier for $\mathcal{S}(\mathbb{Z}^d, \mathbb{C})$ with
  `AddCommGroup`, `Module ℂ`, `Module ℝ`, `UniformSpace`, `IsUniformAddGroup`, `ContinuousSMul ℂ`,
  `LocallyConvexSpace ℝ`, `T2Space`, and `CompleteSpace` instances.
- `RapidDecayLattice.isRapidDecay_iff_summable_rpow`: equivalence between rapid decay and
  summability of $((1 + \|n\|)^k \|f(n)\|)^p$ for all $k \in \mathbb{N}$ and any $1 \le p < \infty$.
- `RapidDecayLattice.supSeminorm`, `RapidDecayLattice.normPowSeminorm`,
  `RapidDecayLattice.lpSeminorm`: the weighted supremum, $\|n\|^k$-weighted supremum, and
  weighted $\ell^p$ seminorm families on $\mathcal{S}(\mathbb{Z}^d, \mathbb{C})$.
- `RapidDecayLattice.withSeminorms_supSeminorm`, `RapidDecayLattice.withSeminorms_normPowSeminorm`,
  `RapidDecayLattice.withSeminorms_lpSeminorm`: topological equivalence of the three seminorm
  families, with explicit comparison constants `RapidDecayLattice.supSeminorm_le_lpSeminorm` and
  `RapidDecayLattice.exists_lpSeminorm_le_supSeminorm`.
- `RapidDecayLattice.isVonNBounded_iff_supSeminorm_bddAbove`,
  `RapidDecayLattice.isVonNBounded_iff_lpSeminorm_bddAbove`: characterization of von Neumann
  bounded sets via the supremum and $\ell^p$ seminorm families.
- `RapidDecayLattice.delta`, `RapidDecayLattice.hasSum_smul_delta`: canonical point-mass basis
  elements and unconditional expansion $f = \sum_{n \in \mathbb{Z}^d} f(n)\, \delta_n$ in the
  Fréchet topology.

## Source correspondence

- Example D.1.10.5 (Schwartz–Bruhat spaces on $\mathbb{Z}^d$): rapid decay characterization,
  equivalence of weighted sup and $\ell^p$ seminorm families, completeness, and canonical basis
  expansion.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Rapid decay predicate and carrier -/

namespace RapidDecayLattice

section Predicate

variable {d : Type*} [Fintype d]

/-- A function `f : (d → ℤ) → ℂ` has **rapid decay** if for every `k : ℕ`, the weighted values
`(1 + ‖n‖) ^ k * ‖f n‖` are uniformly bounded over `n : d → ℤ` (with the standard `Pi` sup norm
on `d → ℤ`). -/
def IsRapidDecay (f : (d → ℤ) → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ n : d → ℤ, (1 + ‖n‖) ^ k * ‖f n‖ ≤ C

/-- Definitional unfolding of `RapidDecayLattice.IsRapidDecay`. -/
theorem isRapidDecay_def (f : (d → ℤ) → ℂ) :
    IsRapidDecay f = ∀ k : ℕ, ∃ C : ℝ, ∀ n : d → ℤ, (1 + ‖n‖) ^ k * ‖f n‖ ≤ C := rfl

@[simp, grind =]
theorem isRapidDecay_iff {f : (d → ℤ) → ℂ} :
    IsRapidDecay f ↔ ∀ k : ℕ, ∃ C : ℝ, ∀ n : d → ℤ, (1 + ‖n‖) ^ k * ‖f n‖ ≤ C := Iff.rfl

private lemma one_le_one_add_norm (n : d → ℤ) : 1 ≤ 1 + ‖n‖ :=
  le_add_of_nonneg_right (norm_nonneg n)

private lemma norm_weighted_eq (k : ℕ) (n : d → ℤ) (z : ℂ) :
    ‖(((1 + ‖n‖) ^ k : ℝ) : ℂ) * z‖ = (1 + ‖n‖) ^ k * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma inv_one_add_norm_rpow_le (m : ℕ) {p : ℝ} (hp : 1 ≤ p) (n : d → ℤ) :
    (((1 + ‖n‖) ^ m)⁻¹) ^ p ≤ ((1 + ‖n‖) ^ m)⁻¹ := by
  have hle1 : ((1 + ‖n‖) ^ m)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_one_add_norm n))
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge (by positivity) hle1 hp

/-- The zero function has rapid decay. -/
theorem isRapidDecay_zero : IsRapidDecay (0 : (d → ℤ) → ℂ) := fun _ ↦
  ⟨0, fun _ ↦ by simp⟩

/-- Rapid decay is closed under pointwise addition. -/
theorem IsRapidDecay.add {f g : (d → ℤ) → ℂ} (hf : IsRapidDecay f) (hg : IsRapidDecay g) :
    IsRapidDecay (f + g) := fun k ↦ by
  obtain ⟨Cf, hCf⟩ := hf k
  obtain ⟨Cg, hCg⟩ := hg k
  refine ⟨Cf + Cg, fun n ↦ ?_⟩
  calc (1 + ‖n‖) ^ k * ‖(f + g) n‖
      ≤ (1 + ‖n‖) ^ k * (‖f n‖ + ‖g n‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le (f n) (g n)) (by positivity)
    _ = (1 + ‖n‖) ^ k * ‖f n‖ + (1 + ‖n‖) ^ k * ‖g n‖ := mul_add _ _ _
    _ ≤ Cf + Cg := add_le_add (hCf n) (hCg n)

/-- Rapid decay is closed under pointwise negation. -/
theorem IsRapidDecay.neg {f : (d → ℤ) → ℂ} (hf : IsRapidDecay f) : IsRapidDecay (-f) := fun k ↦ by
  obtain ⟨C, hC⟩ := hf k
  exact ⟨C, fun n ↦ by simpa using hC n⟩

/-- Rapid decay is closed under pointwise subtraction. -/
theorem IsRapidDecay.sub {f g : (d → ℤ) → ℂ} (hf : IsRapidDecay f) (hg : IsRapidDecay g) :
    IsRapidDecay (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Rapid decay is closed under scalar multiplication by any semiring `R` acting compatibly
on `ℂ`. -/
theorem IsRapidDecay.smul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    {f : (d → ℤ) → ℂ} (r : R) (hf : IsRapidDecay f) :
    IsRapidDecay (fun n ↦ r • f n) := fun k ↦ by
  obtain ⟨C, hC⟩ := hf k
  refine ⟨‖r • (1 : ℂ)‖ * C, fun n ↦ ?_⟩
  have hsmul : r • f n = (r • (1 : ℂ)) * f n := by rw [smul_mul_assoc, one_mul]
  calc (1 + ‖n‖) ^ k * ‖r • f n‖
      = ‖r • (1 : ℂ)‖ * ((1 + ‖n‖) ^ k * ‖f n‖) := by rw [hsmul, norm_mul]; ring
    _ ≤ ‖r • (1 : ℂ)‖ * C := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

/-- **Weighted $\ell^p$ characterization of rapid decay**: for any `p : ℝ` with `1 ≤ p`, a function
`f : (d → ℤ) → ℂ` has rapid decay if and only if `((1 + ‖n‖) ^ k * ‖f n‖) ^ p` is summable over
`n : d → ℤ` for every `k : ℕ`. -/
theorem isRapidDecay_iff_summable_rpow {f : (d → ℤ) → ℂ} {p : ℝ} (hp : 1 ≤ p) :
    IsRapidDecay f ↔ ∀ k : ℕ, Summable fun n : d → ℤ ↦ ((1 + ‖n‖) ^ k * ‖f n‖) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  constructor
  · intro hf k
    set m : ℕ := Fintype.card d + 1
    obtain ⟨C, hC⟩ := hf (k + m)
    have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
    have hinv : Summable fun n : d → ℤ ↦ ((1 + ‖n‖) ^ m)⁻¹ :=
      TauCeti.summable_pi_int_inv_one_add_norm_pow
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hinv.mul_left (C ^ p))
    have h1 : (1 + ‖n‖) ^ k * ‖f n‖ ≤ C * ((1 + ‖n‖) ^ m)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using hC n
    calc ((1 + ‖n‖) ^ k * ‖f n‖) ^ p
        ≤ (C * ((1 + ‖n‖) ^ m)⁻¹) ^ p :=
          Real.rpow_le_rpow (by positivity) h1 hp0.le
      _ = C ^ p * (((1 + ‖n‖) ^ m)⁻¹) ^ p :=
          Real.mul_rpow hC0 (by positivity)
      _ ≤ C ^ p * ((1 + ‖n‖) ^ m)⁻¹ := by
          gcongr
          exact inv_one_add_norm_rpow_le m hp n
  · intro hsum k
    have hs := hsum k
    refine ⟨(∑' n : d → ℤ, ((1 + ‖n‖) ^ k * ‖f n‖) ^ p) ^ p⁻¹, fun n ↦ ?_⟩
    have hle : ((1 + ‖n‖) ^ k * ‖f n‖) ^ p ≤ ∑' m : d → ℤ, ((1 + ‖m‖) ^ k * ‖f m‖) ^ p :=
      hs.le_tsum n (fun _ _ ↦ by positivity)
    calc (1 + ‖n‖) ^ k * ‖f n‖
        = (((1 + ‖n‖) ^ k * ‖f n‖) ^ p) ^ p⁻¹ :=
          (Real.rpow_rpow_inv (by positivity) hp0.ne').symm
      _ ≤ (∑' m : d → ℤ, ((1 + ‖m‖) ^ k * ‖f m‖) ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow (by positivity) hle (inv_nonneg.mpr hp0.le)

end Predicate

end RapidDecayLattice

/-- The **Schwartz space** $\mathcal{S}(\mathbb{Z}^d, \mathbb{C})$ of rapidly decreasing
complex-valued functions on `d → ℤ` (for `[Fintype d]`). -/
@[ext]
structure RapidDecayLattice (d : Type*) [Fintype d] where
  /-- The underlying complex-valued function on `d → ℤ`. -/
  toFun : (d → ℤ) → ℂ
  /-- Proof of rapid polynomial decay along `d → ℤ`. -/
  rapidDecay : RapidDecayLattice.IsRapidDecay toFun

namespace RapidDecayLattice

section Algebraic

variable {d : Type*} [Fintype d]

/-- Coercion from `RapidDecayLattice d` to `(d → ℤ) → ℂ`. -/
instance instCoeFun : CoeFun (RapidDecayLattice d) (fun _ ↦ (d → ℤ) → ℂ) :=
  ⟨RapidDecayLattice.toFun⟩

@[simp]
theorem coe_mk (f : (d → ℤ) → ℂ) (hf : IsRapidDecay f) :
    ⇑(RapidDecayLattice.mk f hf : RapidDecayLattice d) = f := rfl

/-- Pointwise extensionality for `RapidDecayLattice d`. -/
theorem ext_of_forall {f g : RapidDecayLattice d} (h : ∀ n : d → ℤ, f n = g n) : f = g :=
  RapidDecayLattice.ext (funext h)

/-- Zero element of `RapidDecayLattice d`. -/
instance instZero : Zero (RapidDecayLattice d) := ⟨⟨0, isRapidDecay_zero⟩⟩

/-- Inhabited instance for `RapidDecayLattice d`. -/
instance instInhabited : Inhabited (RapidDecayLattice d) := ⟨0⟩

@[simp, grind =]
theorem coe_zero (n : d → ℤ) : (0 : RapidDecayLattice d) n = 0 := rfl

/-- Pointwise addition on `RapidDecayLattice d`. -/
instance instAdd : Add (RapidDecayLattice d) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, f.rapidDecay.add g.rapidDecay⟩⟩

@[simp, grind =]
theorem coe_add (f g : RapidDecayLattice d) (n : d → ℤ) : (f + g) n = f n + g n := rfl

/-- Pointwise negation on `RapidDecayLattice d`. -/
instance instNeg : Neg (RapidDecayLattice d) :=
  ⟨fun f ↦ ⟨-f.toFun, f.rapidDecay.neg⟩⟩

@[simp, grind =]
theorem coe_neg (f : RapidDecayLattice d) (n : d → ℤ) : (-f) n = -f n := rfl

/-- Pointwise subtraction on `RapidDecayLattice d`. -/
instance instSub : Sub (RapidDecayLattice d) :=
  ⟨fun f g ↦ ⟨f.toFun - g.toFun, f.rapidDecay.sub g.rapidDecay⟩⟩

@[simp, grind =]
theorem coe_sub (f g : RapidDecayLattice d) (n : d → ℤ) : (f - g) n = f n - g n := rfl

/-- Pointwise scalar multiplication on `RapidDecayLattice d` by any semiring `R` acting compatibly
on `ℂ` (including `ℕ`, `ℤ`, `ℝ`, and `ℂ`). -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (RapidDecayLattice d) where
  smul r f := ⟨fun n ↦ r • f.toFun n, f.rapidDecay.smul r⟩

@[simp, grind =]
theorem coe_smul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (f : RapidDecayLattice d) (n : d → ℤ) : (r • f) n = r • f n := rfl

/-- Additive commutative group structure on `RapidDecayLattice d`. -/
instance instAddCommGroup : AddCommGroup (RapidDecayLattice d) :=
  Function.Injective.addCommGroup (fun f : RapidDecayLattice d ↦ (f : (d → ℤ) → ℂ))
    (fun _ _ h ↦ RapidDecayLattice.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → RapidDecayLattice d) (n : d → ℤ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coe_zero]
  | insert i s his ih => simp [his, coe_add, ih]

/-- Module structure on `RapidDecayLattice d` over any semiring `R` acting compatibly on `ℂ`
(in particular `ℂ` and `ℝ`). -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (RapidDecayLattice d) :=
  Function.Injective.module R
    { toFun := fun f : RapidDecayLattice d ↦ (f : (d → ℤ) → ℂ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ RapidDecayLattice.ext h) (fun _ _ ↦ rfl)

/-- Scalar tower compatibility on `RapidDecayLattice d`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] :
    IsScalarTower R₁ R₂ (RapidDecayLattice d) where
  smul_assoc r₁ r₂ f := ext_of_forall fun n ↦ by simp [smul_assoc]

end Algebraic

/-! ### Weighted supremum, power-weighted supremum, and $\ell^p$ seminorms -/

section Seminorms

variable (d : Type*) [Fintype d]

private lemma bddAbove_weighted (k : ℕ) (f : RapidDecayLattice d) :
    BddAbove (Set.range fun n : d → ℤ ↦ (1 + ‖n‖) ^ k * ‖f n‖) := by
  obtain ⟨C, hC⟩ := f.rapidDecay k
  exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩

private lemma bddAbove_normPow (k : ℕ) (f : RapidDecayLattice d) :
    BddAbove (Set.range fun n : d → ℤ ↦ ‖n‖ ^ k * ‖f n‖) := by
  obtain ⟨C, hC⟩ := f.rapidDecay k
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg n) (le_add_of_nonneg_left zero_le_one) k) (norm_nonneg _)) (hC n)

/-- The `k`-th weighted supremum seminorm
`f ↦ ⨆ n : d → ℤ, (1 + ‖n‖) ^ k * ‖f n‖` on `RapidDecayLattice d`. -/
noncomputable def supSeminorm (k : ℕ) : Seminorm ℂ (RapidDecayLattice d) where
  toFun f := ⨆ n : d → ℤ, (1 + ‖n‖) ^ k * ‖f n‖
  map_zero' := by simp
  add_le' f g := by
    refine ciSup_le fun n ↦ ?_
    calc (1 + ‖n‖) ^ k * ‖(f + g) n‖
        ≤ (1 + ‖n‖) ^ k * (‖f n‖ + ‖g n‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le (f n) (g n)) (by positivity)
      _ = (1 + ‖n‖) ^ k * ‖f n‖ + (1 + ‖n‖) ^ k * ‖g n‖ := mul_add _ _ _
      _ ≤ (⨆ m : d → ℤ, (1 + ‖m‖) ^ k * ‖f m‖) + ⨆ m : d → ℤ, (1 + ‖m‖) ^ k * ‖g m‖ :=
          add_le_add (le_ciSup (bddAbove_weighted d k f) n) (le_ciSup (bddAbove_weighted d k g) n)
  neg' f := by simp
  smul' c f := by
    have h : (fun n : d → ℤ ↦ (1 + ‖n‖) ^ k * ‖(c • f) n‖) =
        fun n ↦ ‖c‖ * ((1 + ‖n‖) ^ k * ‖f n‖) := funext fun n ↦ by
      simp only [coe_smul, smul_eq_mul, norm_mul]; ring
    rw [h, ← Real.mul_iSup_of_nonneg (norm_nonneg c)]

/-- Evaluation formula for `supSeminorm`. -/
theorem supSeminorm_apply (k : ℕ) (f : RapidDecayLattice d) :
    supSeminorm d k f = ⨆ n : d → ℤ, (1 + ‖n‖) ^ k * ‖f n‖ := rfl

/-- Pointwise domination by `supSeminorm`. -/
theorem le_supSeminorm (k : ℕ) (f : RapidDecayLattice d) (n : d → ℤ) :
    (1 + ‖n‖) ^ k * ‖f n‖ ≤ supSeminorm d k f :=
  le_ciSup (bddAbove_weighted d k f) n

/-- Upper-bound characterization of `supSeminorm`. -/
theorem supSeminorm_le_iff {k : ℕ} {f : RapidDecayLattice d} {C : ℝ} :
    supSeminorm d k f ≤ C ↔ ∀ n : d → ℤ, (1 + ‖n‖) ^ k * ‖f n‖ ≤ C :=
  ⟨fun h n ↦ (le_supSeminorm d k f n).trans h, fun h ↦ ciSup_le h⟩

/-- Monotonicity of `supSeminorm d` in the weight degree `k : ℕ`. -/
theorem monotone_supSeminorm : Monotone (supSeminorm d) := fun k m hkm f ↦ by
  refine (supSeminorm_le_iff d).mpr fun n ↦ ?_
  calc (1 + ‖n‖) ^ k * ‖f n‖
      ≤ (1 + ‖n‖) ^ m * ‖f n‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_one_add_norm n) hkm) (norm_nonneg _)
    _ ≤ supSeminorm d m f := le_supSeminorm d m f n

/-- Pointwise norm bound `‖f n‖ ≤ supSeminorm d 0 f`. -/
theorem norm_apply_le_supSeminorm_zero (f : RapidDecayLattice d) (n : d → ℤ) :
    ‖f n‖ ≤ supSeminorm d 0 f := by
  simpa using le_supSeminorm d 0 f n

/-- The `k`-th monomial-weighted supremum seminorm `f ↦ ⨆ n : d → ℤ, ‖n‖ ^ k * ‖f n‖` on
`RapidDecayLattice d`. -/
noncomputable def normPowSeminorm (k : ℕ) : Seminorm ℂ (RapidDecayLattice d) where
  toFun f := ⨆ n : d → ℤ, ‖n‖ ^ k * ‖f n‖
  map_zero' := by simp
  add_le' f g := by
    refine ciSup_le fun n ↦ ?_
    calc ‖n‖ ^ k * ‖(f + g) n‖
        ≤ ‖n‖ ^ k * (‖f n‖ + ‖g n‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le (f n) (g n)) (by positivity)
      _ = ‖n‖ ^ k * ‖f n‖ + ‖n‖ ^ k * ‖g n‖ := mul_add _ _ _
      _ ≤ (⨆ m : d → ℤ, ‖m‖ ^ k * ‖f m‖) + ⨆ m : d → ℤ, ‖m‖ ^ k * ‖g m‖ :=
          add_le_add (le_ciSup (bddAbove_normPow d k f) n) (le_ciSup (bddAbove_normPow d k g) n)
  neg' f := by simp
  smul' c f := by
    have h : (fun n : d → ℤ ↦ ‖n‖ ^ k * ‖(c • f) n‖) =
        fun n ↦ ‖c‖ * (‖n‖ ^ k * ‖f n‖) := funext fun n ↦ by
      simp only [coe_smul, smul_eq_mul, norm_mul]; ring
    rw [h, ← Real.mul_iSup_of_nonneg (norm_nonneg c)]

/-- Evaluation formula for `normPowSeminorm`. -/
theorem normPowSeminorm_apply (k : ℕ) (f : RapidDecayLattice d) :
    normPowSeminorm d k f = ⨆ n : d → ℤ, ‖n‖ ^ k * ‖f n‖ := rfl

/-- Pointwise domination by `normPowSeminorm`. -/
theorem le_normPowSeminorm (k : ℕ) (f : RapidDecayLattice d) (n : d → ℤ) :
    ‖n‖ ^ k * ‖f n‖ ≤ normPowSeminorm d k f :=
  le_ciSup (bddAbove_normPow d k f) n

/-- Upper-bound characterization of `normPowSeminorm`. -/
theorem normPowSeminorm_le_iff {k : ℕ} {f : RapidDecayLattice d} {C : ℝ} :
    normPowSeminorm d k f ≤ C ↔ ∀ n : d → ℤ, ‖n‖ ^ k * ‖f n‖ ≤ C :=
  ⟨fun h n ↦ (le_normPowSeminorm d k f n).trans h, fun h ↦ ciSup_le h⟩

/-- The monomial-weighted supremum seminorm is bounded above by `supSeminorm`. -/
theorem normPowSeminorm_le_supSeminorm (k : ℕ) (f : RapidDecayLattice d) :
    normPowSeminorm d k f ≤ supSeminorm d k f := by
  refine (normPowSeminorm_le_iff d).mpr fun n ↦ ?_
  calc ‖n‖ ^ k * ‖f n‖
      ≤ (1 + ‖n‖) ^ k * ‖f n‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg n) (le_add_of_nonneg_left zero_le_one) k) (norm_nonneg _)
    _ ≤ supSeminorm d k f := le_supSeminorm d k f n

/-- Comparison `(1 + ‖n‖) ^ k ≤ 2 ^ k * (1 + ‖n‖ ^ k)` yields
`supSeminorm d k f ≤ 2 ^ k * (normPowSeminorm d 0 f + normPowSeminorm d k f)`. -/
theorem supSeminorm_le_two_pow_mul_normPowSeminorm (k : ℕ) (f : RapidDecayLattice d) :
    supSeminorm d k f ≤ 2 ^ k * (normPowSeminorm d 0 f + normPowSeminorm d k f) := by
  refine (supSeminorm_le_iff d).mpr fun n ↦ ?_
  have hpow : (1 + ‖n‖) ^ k ≤ 2 ^ k * (1 + ‖n‖ ^ k) := by
    by_cases h1 : ‖n‖ ≤ 1
    · calc (1 + ‖n‖) ^ k
          ≤ (1 + 1 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * 1 := by norm_num
        _ ≤ 2 ^ k * (1 + ‖n‖ ^ k) := by gcongr; exact le_add_of_nonneg_right (by positivity)
    · push Not at h1
      calc (1 + ‖n‖) ^ k
          ≤ (‖n‖ + ‖n‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = (2 * ‖n‖) ^ k := by ring
        _ = 2 ^ k * ‖n‖ ^ k := mul_pow 2 ‖n‖ k
        _ ≤ 2 ^ k * (1 + ‖n‖ ^ k) := by gcongr; exact le_add_of_nonneg_left zero_le_one
  calc (1 + ‖n‖) ^ k * ‖f n‖
      ≤ (2 ^ k * (1 + ‖n‖ ^ k)) * ‖f n‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ k * (‖n‖ ^ 0 * ‖f n‖ + ‖n‖ ^ k * ‖f n‖) := by simp [mul_add, add_mul, mul_assoc]
    _ ≤ 2 ^ k * (normPowSeminorm d 0 f + normPowSeminorm d k f) := by
        gcongr
        · exact le_normPowSeminorm d 0 f n
        · exact le_normPowSeminorm d k f n

/-- For any `p : ℝ≥0∞` with `1 ≤ p` and `p ≠ ⊤`, every weighted function
`n ↦ (((1 + ‖n‖) ^ k : ℝ) : ℂ) * f n` belongs to `ℓ^p(d → ℤ, ℂ)`. -/
theorem memℓp_weighted (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ)
    (f : RapidDecayLattice d) :
    Memℓp (fun n : d → ℤ ↦ (((1 + ‖n‖) ^ k : ℝ) : ℂ) * f n) p := by
  have h1p : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp hp1.out
    simpa using h1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le h1p
  rw [memℓp_gen_iff hp_pos]
  have hsum := (isRapidDecay_iff_summable_rpow h1p).mp f.rapidDecay k
  refine hsum.congr fun n ↦ ?_
  rw [norm_weighted_eq]

/-- Linear embedding of `RapidDecayLattice d` into `ℓ^p(d → ℤ, ℂ)` via the weight `(1 + ‖n‖) ^ k`,
for `1 ≤ p < ∞`. -/
noncomputable def toLpLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) :
    RapidDecayLattice d →ₗ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) p where
  toFun f := ⟨fun n ↦ (((1 + ‖n‖) ^ k : ℝ) : ℂ) * f n, memℓp_weighted d p hp k f⟩
  map_add' f g := by
    ext n
    simp only [coe_add, mul_add, lp.coeFn_add, Pi.add_apply]
  map_smul' c f := by
    ext n
    simp only [coe_smul, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

@[simp]
theorem toLpLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ)
    (f : RapidDecayLattice d) (n : d → ℤ) :
    toLpLM d p hp k f n = (((1 + ‖n‖) ^ k : ℝ) : ℂ) * f n := rfl

/-- The `k`-th weighted $\ell^p$ seminorm on `RapidDecayLattice d` for `1 ≤ p < ∞`, defined as the
pullback of the `lp (fun _ : d → ℤ ↦ ℂ) p` norm along `toLpLM d p hp k`. -/
noncomputable def lpSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) :
    Seminorm ℂ (RapidDecayLattice d) :=
  (normSeminorm ℂ (lp (fun _ : d → ℤ ↦ ℂ) p)).comp (toLpLM d p hp k)

/-- Relation `lpSeminorm d p hp k f = ‖toLpLM d p hp k f‖`. -/
theorem lpSeminorm_eq_norm_toLpLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ)
    (f : RapidDecayLattice d) :
    lpSeminorm d p hp k f = ‖toLpLM d p hp k f‖ := rfl

/-- Explicit series formula for `lpSeminorm`:
`lpSeminorm d p hp k f = (∑' n : d → ℤ, ((1 + ‖n‖) ^ k * ‖f n‖) ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem lpSeminorm_eq_tsum_rpow (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ)
    (f : RapidDecayLattice d) :
    lpSeminorm d p hp k f =
      (∑' n : d → ℤ, ((1 + ‖n‖) ^ k * ‖f n‖) ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp
  rw [lpSeminorm_eq_norm_toLpLM, lp.norm_eq_tsum_rpow hp_pos]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [toLpLM_apply, norm_weighted_eq]

/-- Lower comparison: the weighted sup seminorm is bounded above by the weighted $\ell^p$ seminorm
for every `1 ≤ p < ∞`. -/
theorem supSeminorm_le_lpSeminorm (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ)
    (f : RapidDecayLattice d) :
    supSeminorm d k f ≤ lpSeminorm d p hp k f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  refine (supSeminorm_le_iff d).mpr fun n ↦ ?_
  rw [lpSeminorm_eq_norm_toLpLM]
  simpa only [toLpLM_apply, norm_weighted_eq] using
    lp.norm_apply_le_norm hp0 (toLpLM d p hp k f) n

/-- Upper comparison: for any `1 ≤ p < ∞` and `k : ℕ`, there is a constant `C > 0` (independent of
`f`) such that `lpSeminorm d p hp k f ≤ C * supSeminorm d (k + Fintype.card d + 1) f`. -/
theorem exists_lpSeminorm_le_supSeminorm (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) :
    ∃ C > 0, ∀ f : RapidDecayLattice d,
      lpSeminorm d p hp k f ≤ C * supSeminorm d (k + Fintype.card d + 1) f := by
  set m : ℕ := Fintype.card d + 1
  have h1p : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp hp1.out
    simpa using h1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le h1p
  have hinv : Summable fun n : d → ℤ ↦ ((1 + ‖n‖) ^ m)⁻¹ :=
    TauCeti.summable_pi_int_inv_one_add_norm_pow
  set S : ℝ := ∑' n : d → ℤ, ((1 + ‖n‖) ^ m)⁻¹
  have hS_pos : 0 < S := by
    have h0 : 0 < ((1 + ‖(0 : d → ℤ)‖) ^ m)⁻¹ := by simp
    exact lt_of_lt_of_le h0 (hinv.le_tsum 0 fun _ _ ↦ by positivity)
  refine ⟨S ^ (1 / p.toReal), Real.rpow_pos_of_pos hS_pos _, fun f ↦ ?_⟩
  set M : ℝ := supSeminorm d (k + Fintype.card d + 1) f
  have hM : 0 ≤ M := apply_nonneg _ _
  have hsum_f : Summable fun n : d → ℤ ↦ ((1 + ‖n‖) ^ k * ‖f n‖) ^ p.toReal :=
    (isRapidDecay_iff_summable_rpow h1p).mp f.rapidDecay k
  have hle_sum :
      ∑' n : d → ℤ, ((1 + ‖n‖) ^ k * ‖f n‖) ^ p.toReal ≤ M ^ p.toReal * S := by
    rw [← tsum_mul_left]
    refine hsum_f.tsum_le_tsum (fun n ↦ ?_) (hinv.mul_left (M ^ p.toReal))
    have hpt : (1 + ‖n‖) ^ k * ‖f n‖ ≤ M * ((1 + ‖n‖) ^ m)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hle : (1 + ‖n‖) ^ (k + Fintype.card d + 1) * ‖f n‖ ≤ M :=
        le_supSeminorm d (k + Fintype.card d + 1) f n
      have hpow : (1 + ‖n‖) ^ k * ‖f n‖ * (1 + ‖n‖) ^ m =
          (1 + ‖n‖) ^ (k + Fintype.card d + 1) * ‖f n‖ := by
        have hexp : k + Fintype.card d + 1 = k + m := by omega
        rw [hexp, pow_add]; ring
      exact hpow.le.trans hle
    calc ((1 + ‖n‖) ^ k * ‖f n‖) ^ p.toReal
        ≤ (M * ((1 + ‖n‖) ^ m)⁻¹) ^ p.toReal :=
          Real.rpow_le_rpow (by positivity) hpt hp_pos.le
      _ = M ^ p.toReal * (((1 + ‖n‖) ^ m)⁻¹) ^ p.toReal :=
          Real.mul_rpow hM (by positivity)
      _ ≤ M ^ p.toReal * ((1 + ‖n‖) ^ m)⁻¹ := by
          gcongr
          exact inv_one_add_norm_rpow_le m h1p n
  rw [lpSeminorm_eq_tsum_rpow]
  calc (∑' n : d → ℤ, ((1 + ‖n‖) ^ k * ‖f n‖) ^ p.toReal) ^ (1 / p.toReal)
      ≤ (M ^ p.toReal * S) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hle_sum (by positivity)
    _ = (M ^ p.toReal) ^ (1 / p.toReal) * S ^ (1 / p.toReal) :=
        Real.mul_rpow (by positivity) hS_pos.le
    _ = M * S ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul hM, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = S ^ (1 / p.toReal) * M := mul_comm _ _

end Seminorms

/-! ### Locally convex topology, equivalence of seminorm families, and completeness -/

section Topology

section TopologyExplicit

variable (d : Type*) [Fintype d]

/-- Uniform structure on `RapidDecayLattice d` induced by the weighted sup seminorms
`supSeminorm d`. -/
noncomputable instance instUniformSpace : UniformSpace (RapidDecayLattice d) :=
  (SeminormFamily.moduleFilterBasis (supSeminorm d)).toAddGroupFilterBasis.uniformSpace

/-- `RapidDecayLattice d` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (RapidDecayLattice d) :=
  (SeminormFamily.moduleFilterBasis (supSeminorm d)).toAddGroupFilterBasis.isUniformAddGroup

/-- The topology on `RapidDecayLattice d` is generated by `supSeminorm d`. -/
theorem withSeminorms_supSeminorm : WithSeminorms (supSeminorm d) := ⟨rfl⟩

/-- Scalar multiplication by `ℂ` is continuous on `RapidDecayLattice d`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (RapidDecayLattice d) :=
  (withSeminorms_supSeminorm d).continuousSMul

/-- Scalar multiplication by `ℝ` is continuous on `RapidDecayLattice d`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (RapidDecayLattice d) :=
  IsScalarTower.continuousSMul ℂ

/-- `RapidDecayLattice d` is a locally convex topological vector space over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (RapidDecayLattice d) :=
  (withSeminorms_supSeminorm d).toLocallyConvexSpace

/-- `RapidDecayLattice d` is first countable (metrizable). -/
instance instFirstCountableTopology : FirstCountableTopology (RapidDecayLattice d) :=
  (withSeminorms_supSeminorm d).firstCountableTopology

/-- `RapidDecayLattice d` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (RapidDecayLattice d) := by
  have _ : T1Space (RapidDecayLattice d) :=
    (withSeminorms_supSeminorm d).T1_of_separating fun f hf ↦ by
      by_contra! hzero
      refine hf (ext_of_forall fun n ↦ ?_)
      have hle := norm_apply_le_supSeminorm_zero d f n
      rw [hzero 0] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  infer_instance

/-- Equivalence of seminorm families: the topology of `RapidDecayLattice d` is also generated by
the monomial-weighted supremum seminorms `normPowSeminorm d`. -/
theorem withSeminorms_normPowSeminorm : WithSeminorms (normPowSeminorm d) := by
  refine (withSeminorms_supSeminorm d).congr ?_ ?_
  · refine Seminorm.IsBounded.of_real fun k ↦ ⟨{k}, 1, fun f ↦ ?_⟩
    simpa only [LinearMap.id_apply, Finset.sup_singleton, one_mul] using
      normPowSeminorm_le_supSeminorm d k f
  · refine Seminorm.IsBounded.of_real fun k ↦ ⟨{0, k}, 2 * 2 ^ k, fun f ↦ ?_⟩
    simp only [LinearMap.id_apply]
    have h0 : normPowSeminorm d 0 f ≤ ({0, k} : Finset ℕ).sup (normPowSeminorm d) f :=
      Finset.le_sup (f := normPowSeminorm d) (by simp) f
    have hk : normPowSeminorm d k f ≤ ({0, k} : Finset ℕ).sup (normPowSeminorm d) f :=
      Finset.le_sup (f := normPowSeminorm d) (by simp) f
    calc supSeminorm d k f
        ≤ 2 ^ k * (normPowSeminorm d 0 f + normPowSeminorm d k f) :=
          supSeminorm_le_two_pow_mul_normPowSeminorm d k f
      _ ≤ 2 ^ k * (({0, k} : Finset ℕ).sup (normPowSeminorm d) f +
            ({0, k} : Finset ℕ).sup (normPowSeminorm d) f) := by gcongr
      _ = 2 * 2 ^ k * ({0, k} : Finset ℕ).sup (normPowSeminorm d) f := by ring

/-- Equivalence of seminorm families: for every `1 ≤ p < ∞`, the topology of `RapidDecayLattice d`
is also generated by the weighted $\ell^p$ seminorms `lpSeminorm d p hp`. -/
theorem withSeminorms_lpSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    WithSeminorms (lpSeminorm d p hp) := by
  refine (withSeminorms_supSeminorm d).congr ?_ ?_
  · refine Seminorm.IsBounded.of_real fun k ↦ ?_
    obtain ⟨C, _, hC⟩ := exists_lpSeminorm_le_supSeminorm d p hp k
    refine ⟨{k + Fintype.card d + 1}, C, fun f ↦ ?_⟩
    simpa only [LinearMap.id_apply, Finset.sup_singleton] using hC f
  · refine Seminorm.IsBounded.of_real fun k ↦ ⟨{k}, 1, fun f ↦ ?_⟩
    simpa only [LinearMap.id_apply, Finset.sup_singleton, one_mul] using
      supSeminorm_le_lpSeminorm d p hp k f

end TopologyExplicit

section BoundedAndComplete

variable {d : Type*} [Fintype d]

/-- Characterization of von Neumann bounded subsets of `RapidDecayLattice d` via `supSeminorm`. -/
theorem isVonNBounded_iff_supSeminorm_bddAbove {s : Set (RapidDecayLattice d)} :
    Bornology.IsVonNBounded ℂ s ↔ ∀ k : ℕ, BddAbove (supSeminorm d k '' s) :=
  (withSeminorms_supSeminorm d).isVonNBounded_iff_seminorm_bddAbove

/-- Characterization of von Neumann bounded subsets of `RapidDecayLattice d` via `lpSeminorm` for
any `1 ≤ p < ∞`. -/
theorem isVonNBounded_iff_lpSeminorm_bddAbove (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : Set (RapidDecayLattice d)} :
    Bornology.IsVonNBounded ℂ s ↔ ∀ k : ℕ, BddAbove (lpSeminorm d p hp k '' s) :=
  (withSeminorms_lpSeminorm d p hp).isVonNBounded_iff_seminorm_bddAbove

private lemma isUniformInducing_of_lpOne
    (Φ : RapidDecayLattice d →ₗ[ℂ] (ℕ → lp (fun _ : d → ℤ ↦ ℂ) 1))
    (hnorm : ∀ k f, ‖Φ f k‖ = lpSeminorm d 1 ENNReal.one_ne_top k f) :
    IsUniformInducing Φ := by
  have hpi := withSeminorms_pi (𝕜 := ℂ) (E := fun _ : ℕ ↦ lp (fun _ : d → ℤ ↦ ℂ) 1)
    fun _ ↦ norm_withSeminorms ℂ (lp (fun _ : d → ℤ ↦ ℂ) 1)
  have hind := Φ.withSeminorms_induced (hpi.congr_equiv (Equiv.sigmaPUnit ℕ).symm)
  have hfam :
      SeminormFamily.comp
        ((SeminormFamily.sigma
            fun i : ℕ ↦ SeminormFamily.comp
              (fun _ : PUnit ↦ normSeminorm ℂ (lp (fun _ : d → ℤ ↦ ℂ) 1)) (LinearMap.proj i))
          ∘ ⇑(Equiv.sigmaPUnit ℕ).symm) Φ = lpSeminorm d 1 ENNReal.one_ne_top := by
    ext k f; exact hnorm k f
  have htop : (inferInstance : TopologicalSpace (RapidDecayLattice d)) =
      TopologicalSpace.induced Φ inferInstance := by
    rw [(withSeminorms_lpSeminorm d 1 ENNReal.one_ne_top).topology_eq_withSeminorms]
    let _ : TopologicalSpace (RapidDecayLattice d) := TopologicalSpace.induced Φ inferInstance
    rw [hind.topology_eq_withSeminorms, hfam]
  exact AddMonoidHom.isUniformInducing_of_isInducing (f := Φ.toAddMonoidHom) ⟨htop⟩

/-- `RapidDecayLattice d` is complete (`CompleteSpace`), hence a complex Fréchet space. -/
instance instCompleteSpace : CompleteSpace (RapidDecayLattice d) := by
  let Φ : RapidDecayLattice d →ₗ[ℂ] (ℕ → lp (fun _ : d → ℤ ↦ ℂ) 1) :=
    { toFun := fun f k ↦ toLpLM d 1 ENNReal.one_ne_top k f
      map_add' := fun f g ↦ funext fun k ↦ map_add (toLpLM d 1 ENNReal.one_ne_top k) f g
      map_smul' := fun c f ↦ funext fun k ↦ map_smul (toLpLM d 1 ENNReal.one_ne_top k) c f }
  have hΦ_ind : IsUniformInducing Φ :=
    isUniformInducing_of_lpOne Φ fun k f ↦
      (lpSeminorm_eq_norm_toLpLM d 1 ENNReal.one_ne_top k f).symm
  have hrange : Set.range Φ =
      ⋂ (n : d → ℤ) (k : ℕ),
        { y : ℕ → lp (fun _ : d → ℤ ↦ ℂ) 1 |
            y k n = (((1 + ‖n‖) ^ k : ℝ) : ℂ) * y 0 n } := by
    ext y
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, rfl⟩ n k
      change toLpLM d 1 ENNReal.one_ne_top k f n =
        (((1 + ‖n‖) ^ k : ℝ) : ℂ) * toLpLM d 1 ENNReal.one_ne_top 0 f n
      simp [toLpLM_apply]
    · intro hy
      let f0 : (d → ℤ) → ℂ := fun n ↦ y 0 n
      have hf0 : IsRapidDecay f0 := by
        rw [isRapidDecay_iff_summable_rpow le_rfl]
        intro k
        have hsum : Summable fun n : d → ℤ ↦ ‖y k n‖ ^ (1 : ℝ≥0∞).toReal :=
          (lp.memℓp (y k)).summable (by simp)
        refine hsum.congr fun n ↦ ?_
        simp only [ENNReal.toReal_one, Real.rpow_one]
        rw [hy n k, norm_weighted_eq]
      refine ⟨⟨f0, hf0⟩, funext fun k ↦ lp.ext <| funext fun n ↦ ?_⟩
      change toLpLM d 1 ENNReal.one_ne_top k ⟨f0, hf0⟩ n = y k n
      rw [toLpLM_apply, coe_mk]
      exact (hy n k).symm
  have hclosed : IsClosed (Set.range Φ) := by
    rw [hrange]
    refine isClosed_iInter fun n ↦ isClosed_iInter fun k ↦ ?_
    have heval (m : ℕ) : Continuous fun y : ℕ → lp (fun _ : d → ℤ ↦ ℂ) 1 ↦ y m n :=
      (lp.evalCLM ℂ (fun _ : d → ℤ ↦ ℂ) 1 n).continuous.comp (continuous_apply m)
    exact isClosed_eq (heval k) (continuous_const.mul (heval 0))
  exact (completeSpace_iff_isComplete_range hΦ_ind).mpr hclosed.isComplete

end BoundedAndComplete

end Topology

/-! ### Canonical point-mass basis and unconditional expansion -/

section Basis

variable {d : Type*} [Fintype d]

/-- The canonical point-mass element `delta n : RapidDecayLattice d`, equal to `1` at `n` and `0`
elsewhere. -/
noncomputable def delta (n : d → ℤ) : RapidDecayLattice d where
  toFun m := by classical exact if m = n then 1 else 0
  rapidDecay k := by
    classical
    refine ⟨(1 + ‖n‖) ^ k, fun m ↦ ?_⟩
    by_cases h : m = n
    · subst h; simp
    · dsimp only; rw [ite_eq_right h, norm_zero, mul_zero]; positivity

@[simp, grind =]
theorem delta_apply_self (n : d → ℤ) : delta n n = 1 := by
  classical simp [delta]

/-- Off-diagonal evaluation of `delta n` vanishes. -/
theorem delta_apply_ne {n m : d → ℤ} (h : m ≠ n) : delta n m = 0 := by
  classical simp [delta, h]

/-- Evaluation of `delta n` at `m` with a `Decidable (m = n)` instance. -/
@[simp]
theorem delta_apply (n m : d → ℤ) [Decidable (m = n)] :
    delta n m = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h; exact delta_apply_self m
  · exact delta_apply_ne h

/-- Exact formula for `supSeminorm d k (delta n)`: it equals `(1 + ‖n‖) ^ k`. -/
@[simp, grind =]
theorem supSeminorm_delta (k : ℕ) (n : d → ℤ) :
    supSeminorm d k (delta n) = (1 + ‖n‖) ^ k := by
  refine le_antisymm ?_ ?_
  · refine (supSeminorm_le_iff d).mpr fun m ↦ ?_
    by_cases h : m = n
    · subst h; simp
    · rw [delta_apply_ne h, norm_zero, mul_zero]; positivity
  · simpa only [delta_apply_self, norm_one, mul_one] using le_supSeminorm d k (delta n) n

/-- Exact formula for `lpSeminorm d p hp k (delta n)`: it equals `(1 + ‖n‖) ^ k`. -/
@[simp, grind =]
theorem lpSeminorm_delta (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) (n : d → ℤ) :
    lpSeminorm d p hp k (delta n) = (1 + ‖n‖) ^ k := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp
  rw [lpSeminorm_eq_tsum_rpow, tsum_eq_single n]
  · rw [delta_apply_self, norm_one, mul_one, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  · intro m hm
    rw [delta_apply_ne hm, norm_zero, mul_zero, Real.zero_rpow hp_pos.ne']

/-- Every point mass `delta n` is nonzero (non-vacuity of `RapidDecayLattice d`). -/
theorem delta_ne_zero (n : d → ℤ) : delta n ≠ 0 := by
  intro h
  have h1 : delta n n = (0 : RapidDecayLattice d) n := congrArg (fun f ↦ f n) h
  simp at h1

/-- `RapidDecayLattice d` is nontrivial for every `[Fintype d]`. -/
instance instNontrivial : Nontrivial (RapidDecayLattice d) :=
  ⟨⟨delta 0, 0, delta_ne_zero 0⟩⟩

/-- **Unconditional basis expansion**: every `f : RapidDecayLattice d` equals the unconditional sum
`∑' n : d → ℤ, f n • delta n` in the Fréchet topology of `RapidDecayLattice d`. -/
theorem hasSum_smul_delta (f : RapidDecayLattice d) :
    HasSum (fun n : d → ℤ ↦ f n • delta n) f := by
  classical
  rw [HasSum, (withSeminorms_lpSeminorm d 1 ENNReal.one_ne_top).tendsto_nhds _ f]
  intro k ε hε
  have hsum1 := lp.hasSum_single (p := 1) ENNReal.one_ne_top (toLpLM d 1 ENNReal.one_ne_top k f)
  rw [HasSum, Metric.tendsto_nhds] at hsum1
  filter_upwards [hsum1 ε hε] with s hs
  rw [dist_eq_norm] at hs
  rw [lpSeminorm_eq_norm_toLpLM]
  have hEq :
      toLpLM d 1 ENNReal.one_ne_top k ((∑ n ∈ s, f n • delta n) - f) =
        (∑ n ∈ s, lp.single 1 n (toLpLM d 1 ENNReal.one_ne_top k f n)) -
          toLpLM d 1 ENNReal.one_ne_top k f := by
    ext m
    simp only [toLpLM_apply, coe_sub, coe_sum, coe_smul, smul_eq_mul, lp.coeFn_sub, lp.coeFn_sum,
      lp.coeFn_single, Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single]
    have hsum_m : (∑ n ∈ s, f n * delta n m) = if m ∈ s then f m else 0 := by
      rw [← Finset.sum_ite_eq' s m f]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [delta_apply]
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn, Ne.symm hmn]
    rw [hsum_m]
    by_cases hm : m ∈ s <;> simp [hm]
  rwa [hEq]

/-- Corollary: `∑' n : d → ℤ, f n • delta n = f` for every `f : RapidDecayLattice d`. -/
theorem tsum_smul_delta (f : RapidDecayLattice d) :
    ∑' n : d → ℤ, f n • delta n = f :=
  (hasSum_smul_delta f).tsum_eq

end Basis

end RapidDecayLattice
