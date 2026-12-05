/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.WeightedLpOne
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Weighted Discrete Group and Linearization-Kernel Convolution Banach Algebras

This module constructs Banach convolution algebras on weighted $\ell^1$ sequence spaces under
standard Lean axioms:

1. **Discrete additive-group convolution algebras** (`BanachAlgebra.SubmultAddWeight` and
   `BanachAlgebra.WeightedAddConv`): for any additive commutative group `G`, submultiplicative
   positive weight `w : G → ℝ`, and Banach ring/algebra `A`, discrete convolution
   `(u * v) k = ∑' l : G, u l * v (k - l)` equips `WeightedAddConv w A` with `NormedRing`,
   `NormOneClass`, `NormedCommRing`, and `NormedAlgebra` instances, together with the isometric
   scalar-embedding `BanachAlgebra.WeightedAddConv.ofScalar` and bilateral geometric witnesses.
2. **Generalized linearization-kernel convolution algebras** (`BanachAlgebra.LinearizationKernel`
   and `BanachAlgebra.WeightedKernelConv`): for any symmetric, associative, finitely supported,
   $w$-submultiplicative linearization kernel `K` on `ι` (including finite-support constructors,
   tensor products `K₁.prod K₂`, and additive-monoid kernels `ofAddCommMonoid`), the product
   `(x * y) k = ∑' m, ∑' n, K.coeff m n k • (x m * y n)` makes `WeightedKernelConv K A` a Banach
   algebra with isometric embedding `ofScalar` and contractive evaluation functionals / algebra
   homomorphisms `evalCLM` and `evalAlgHom`.

## Main declarations

* `BanachAlgebra.SubmultAddWeight`, `BanachAlgebra.WeightedAddConv`,
  `BanachAlgebra.WeightedAddConv.single`, `BanachAlgebra.WeightedAddConv.ofScalar`,
  `BanachAlgebra.not_submultAddWeight_half_bilateral`.
* `BanachAlgebra.LinearizationKernel`, `BanachAlgebra.LinearizationKernel.ofFinset`,
  `BanachAlgebra.LinearizationKernel.prod`, `BanachAlgebra.LinearizationKernel.ofAddCommMonoid`.
* `BanachAlgebra.WeightedKernelConv`, `BanachAlgebra.WeightedKernelConv.single`,
  `BanachAlgebra.WeightedKernelConv.ofScalar`, `BanachAlgebra.WeightedKernelConv.evalCLM`,
  `BanachAlgebra.WeightedKernelConv.evalCLM_one`, `BanachAlgebra.WeightedKernelConv.evalCLM_mul`,
  `BanachAlgebra.WeightedKernelConv.evalAlgHom`,
  `BanachAlgebra.not_summable_eval_unbounded_geometric`.
-/

public section

noncomputable section

open Filter Function Set Topology

namespace BanachAlgebra

/-! ### 1. Submultiplicative Group Weights and Discrete Group Convolution Algebras -/

/-- A strictly positive weight `w : G → ℝ` on an additive monoid `G` is submultiplicative if
`w 0 = 1` and `w (g + h) ≤ w g * w h` for all `g, h : G`. -/
class SubmultAddWeight {G : Type*} [AddMonoid G] (w : G → ℝ) : Prop extends PositiveWeight w where
  /-- Normalization `w 0 = 1` at the additive identity. -/
  map_zero : w 0 = 1
  /-- Submultiplicativity `w (g + h) ≤ w g * w h`. -/
  map_add_le : ∀ g h : G, w (g + h) ≤ w g * w h

namespace SubmultAddWeight

theorem map_zero_eq {G : Type*} [AddMonoid G] (w : G → ℝ) [SubmultAddWeight w] :
    w 0 = 1 := SubmultAddWeight.map_zero

theorem map_add_le_mul {G : Type*} [AddMonoid G] {w : G → ℝ} [SubmultAddWeight w] (g h : G) :
    w (g + h) ≤ w g * w h := SubmultAddWeight.map_add_le g h

instance instConstOne {G : Type*} [AddMonoid G] : SubmultAddWeight (fun _ : G ↦ (1 : ℝ)) where
  map_zero := rfl
  map_add_le _ _ := by simp

instance instOne {G : Type*} [AddMonoid G] : SubmultAddWeight (1 : G → ℝ) where
  map_zero := rfl
  map_add_le _ _ := by simp

theorem of_geometric {η : ℝ} (hη : 1 ≤ η) : SubmultAddWeight (fun n : ℕ ↦ η ^ n) where
  pos n := pow_pos (zero_lt_one.trans_le hη) n
  map_zero := pow_zero η
  map_add_le m n := (pow_add η m n).le

instance instGeometricNat {η : ℝ} [hη : Fact (1 ≤ η)] : SubmultAddWeight (fun n : ℕ ↦ η ^ n) :=
  of_geometric hη.out

theorem of_bilateralGeometric {ν : ℝ} (hν : 1 ≤ ν) :
    SubmultAddWeight (fun k : ℤ ↦ ν ^ k.natAbs) where
  pos k := pow_pos (zero_lt_one.trans_le hν) k.natAbs
  map_zero := by simp
  map_add_le g h := (pow_le_pow_right₀ hν (Int.natAbs_add_le g h)).trans_eq (pow_add _ _ _)

instance instBilateralGeometricInt {ν : ℝ} [hν : Fact (1 ≤ ν)] :
    SubmultAddWeight (fun k : ℤ ↦ ν ^ k.natAbs) := of_bilateralGeometric hν.out

instance instProd {G₁ G₂ : Type*} [AddMonoid G₁] [AddMonoid G₂] {w₁ : G₁ → ℝ} {w₂ : G₂ → ℝ}
    [SubmultAddWeight w₁] [SubmultAddWeight w₂] :
    SubmultAddWeight (fun p : G₁ × G₂ ↦ w₁ p.1 * w₂ p.2) where
  map_zero := by simp [map_zero_eq w₁, map_zero_eq w₂]
  map_add_le p q := (mul_le_mul (map_add_le_mul p.1 q.1) (map_add_le_mul p.2 q.2)
    (PositiveWeight.nonneg_apply _) (mul_nonneg (PositiveWeight.nonneg_apply _)
      (PositiveWeight.nonneg_apply _))).trans_eq (by ring)

end SubmultAddWeight

/-- Discrete additive-group Banach convolution algebra $\ell^1_w(G; A)$ with multiplication
`(u * v) k = ∑' l : G, u l * v (k - l)`. -/
structure WeightedAddConv {G : Type*} (w : G → ℝ) (A : Type*) [NormedAddCommGroup A] where
  /-- Underlying weighted $\ell^1$ sequence. -/
  toLp : WeightedLpOne w A

namespace WeightedAddConv

section NormedModule

variable {G : Type*} {w : G → ℝ} {A : Type*} [NormedAddCommGroup A]

instance instCoeFun : CoeFun (WeightedAddConv w A) (fun _ ↦ G → A) := ⟨fun u ↦ ⇑u.toLp⟩

@[simp] theorem coe_mk (u : WeightedLpOne w A) :
    ((⟨u⟩ : WeightedAddConv w A) : G → A) = ⇑u := by rfl

@[ext] theorem ext {u v : WeightedAddConv w A} (h : ∀ g : G, u g = v g) : u = v := by
  cases u; cases v; congr 1; exact WeightedLpOne.ext h

variable [PositiveWeight w]

instance instAddCommGroup : AddCommGroup (WeightedAddConv w A) where
  zero := ⟨0⟩
  neg u := ⟨-u.toLp⟩
  add u v := ⟨u.toLp + v.toLp⟩
  sub u v := ⟨u.toLp - v.toLp⟩
  nsmul n u := ⟨n • u.toLp⟩
  zsmul z u := ⟨z • u.toLp⟩
  add_assoc _ _ _ := congrArg mk (add_assoc _ _ _)
  zero_add _ := congrArg mk (zero_add _)
  add_zero _ := congrArg mk (add_zero _)
  nsmul_zero _ := congrArg mk (zero_smul ℕ _)
  nsmul_succ n u := congrArg mk (succ_nsmul u.toLp n)
  sub_eq_add_neg _ _ := congrArg mk (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg mk (zero_smul ℤ _)
  zsmul_succ' n u := congrArg mk (SubNegMonoid.zsmul_succ' n u.toLp)
  zsmul_neg' n u := congrArg mk (SubNegMonoid.zsmul_neg' n u.toLp)
  neg_add_cancel _ := congrArg mk (neg_add_cancel _)
  add_comm _ _ := congrArg mk (add_comm _ _)

@[simp, grind =] theorem coe_zero : ⇑(0 : WeightedAddConv w A) = 0 := by rfl

@[simp, grind =] theorem coe_add (u v : WeightedAddConv w A) : ⇑(u + v) = ⇑u + ⇑v := by rfl

@[simp, grind =] theorem coe_neg (u : WeightedAddConv w A) : ⇑(-u) = -⇑u := by rfl

@[simp, grind =] theorem coe_sub (u v : WeightedAddConv w A) : ⇑(u - v) = ⇑u - ⇑v := by rfl

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedAddConv w A) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ ‖u.toLp‖
      map_zero' := norm_zero
      add_le' := fun u v ↦ norm_add_le u.toLp v.toLp
      neg' := fun u ↦ norm_neg u.toLp
      eq_zero_of_map_eq_zero' := fun _ hu ↦ congrArg mk (norm_eq_zero.mp hu) }

@[simp] theorem norm_toLp (u : WeightedAddConv w A) : ‖u.toLp‖ = ‖u‖ := by rfl

theorem norm_eq_tsum (u : WeightedAddConv w A) : ‖u‖ = ∑' g : G, ‖u g‖ * w g := by rfl

instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A] :
    NormedSpace 𝕜 (WeightedAddConv w A) where
  smul c u := ⟨c • u.toLp⟩
  one_smul u := congrArg mk (one_smul 𝕜 u.toLp)
  mul_smul c₁ c₂ u := congrArg mk (mul_smul c₁ c₂ u.toLp)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c u v := congrArg mk (smul_add c u.toLp v.toLp)
  add_smul c₁ c₂ u := congrArg mk (add_smul c₁ c₂ u.toLp)
  zero_smul u := congrArg mk (zero_smul 𝕜 u.toLp)
  norm_smul_le c u := norm_smul_le c u.toLp

@[simp, grind =] theorem coe_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A] (c : 𝕜)
    (u : WeightedAddConv w A) : ⇑(c • u) = c • ⇑u := by rfl

instance instSMulCommClass {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ A] [NormedSpace 𝕜₂ A] [SMulCommClass 𝕜₁ 𝕜₂ A] :
    SMulCommClass 𝕜₁ 𝕜₂ (WeightedAddConv w A) :=
  ⟨fun c₁ c₂ u ↦ congrArg mk (smul_comm c₁ c₂ u.toLp)⟩

instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] [SMul 𝕜₁ 𝕜₂]
    [NormedSpace 𝕜₁ A] [NormedSpace 𝕜₂ A] [IsScalarTower 𝕜₁ 𝕜₂ A] :
    IsScalarTower 𝕜₁ 𝕜₂ (WeightedAddConv w A) :=
  ⟨fun c₁ c₂ u ↦ congrArg mk (smul_assoc c₁ c₂ u.toLp)⟩

instance instCompleteSpace [CompleteSpace A] : CompleteSpace (WeightedAddConv w A) :=
  (IsometryEquiv.mk ⟨mk, toLp, fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ _ ↦ rfl).symm.completeSpace

end NormedModule

section Single

variable {G : Type*} (w : G → ℝ) {A : Type*} [NormedAddCommGroup A]

/-- Point mass `single w g a` in `WeightedAddConv w A`. -/
def single (g : G) (a : A) : WeightedAddConv w A :=
  ⟨WeightedLpOne.single w g a⟩

@[simp, grind =] theorem single_apply_self (g : G) (a : A) :
    single w g a g = a := WeightedLpOne.single_apply_self w g a

@[simp, grind =] theorem single_apply_of_ne {g h : G} (a : A)
    (hne : h ≠ g) : single w g a h = 0 := WeightedLpOne.single_apply_of_ne w a hne

variable [PositiveWeight w]

@[simp, grind =] theorem norm_single (g : G) (a : A) :
    ‖single w g a‖ = ‖a‖ * w g := WeightedLpOne.norm_single w g a

end Single

section ConvolutionAlgebra

variable {G : Type*} [AddCommGroup G] {w : G → ℝ} [SubmultAddWeight w]
  {A : Type*} [NormedRing A]

private def shearEquiv : G × G ≃ G × G where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by simp
  right_inv q := by simp

private lemma conv_prod_summable (u v : WeightedAddConv w A) :
    Summable (fun p : G × G ↦ ‖u p.2 * v (p.1 - p.2)‖ * w p.1) := by
  have hprod : Summable (fun q : G × G ↦ (‖u q.1‖ * w q.1) * (‖v q.2‖ * w q.2)) :=
    u.toLp.summable'.mul_of_nonneg v.toLp.summable'
      (fun g ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply g))
      (fun g ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply g))
  have hshear := (shearEquiv (G := G)).summable_iff.mpr hprod
  refine Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply p.1)) (fun p ↦ ?_) hshear
  have hw : w p.1 ≤ w p.2 * w (p.1 - p.2) := by
    simpa [add_sub_cancel] using SubmultAddWeight.map_add_le_mul (w := w) p.2 (p.1 - p.2)
  calc ‖u p.2 * v (p.1 - p.2)‖ * w p.1
      ≤ (‖u p.2‖ * ‖v (p.1 - p.2)‖) * (w p.2 * w (p.1 - p.2)) :=
        mul_le_mul (norm_mul_le _ _) hw (PositiveWeight.nonneg_apply _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖u p.2‖ * w p.2) * (‖v (p.1 - p.2)‖ * w (p.1 - p.2)) := by ring

private lemma conv_row_summable (u v : WeightedAddConv w A) (k : G) :
    Summable (fun l : G ↦ ‖u l * v (k - l)‖) := by
  have hk := (conv_prod_summable u v).prod_factor k
  exact (hk.mul_right (w k)⁻¹).congr fun l ↦ by
    dsimp only; rw [mul_assoc, mul_inv_cancel₀ (PositiveWeight.ne_zero_apply k), mul_one]

private lemma conv_outer_summable (u v : WeightedAddConv w A) :
    Summable (fun k : G ↦ ‖∑' l : G, u l * v (k - l)‖ * w k) ∧
      (∑' k : G, ‖∑' l : G, u l * v (k - l)‖ * w k) ≤ ‖u‖ * ‖v‖ := by
  have hjoint := conv_prod_summable u v
  have hprod : Summable (fun q : G × G ↦ (‖u q.1‖ * w q.1) * (‖v q.2‖ * w q.2)) :=
    u.toLp.summable'.mul_of_nonneg v.toLp.summable'
      (fun g ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply g))
      (fun g ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply g))
  have hsum : Summable (fun k : G ↦ ‖∑' l : G, u l * v (k - l)‖ * w k) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply k))
      (fun k ↦ (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (conv_row_summable u v k))
        (PositiveWeight.nonneg_apply k)).trans_eq tsum_mul_right.symm) hjoint.prod
  refine ⟨hsum, ?_⟩
  calc (∑' k : G, ‖∑' l : G, u l * v (k - l)‖ * w k)
      ≤ ∑' k : G, ∑' l : G, ‖u l * v (k - l)‖ * w k :=
        hsum.tsum_le_tsum (fun k ↦ (mul_le_mul_of_nonneg_right
          (norm_tsum_le_tsum_norm (conv_row_summable u v k))
          (PositiveWeight.nonneg_apply k)).trans_eq tsum_mul_right.symm) hjoint.prod
    _ = ∑' p : G × G, ‖u p.2 * v (p.1 - p.2)‖ * w p.1 := hjoint.tsum_prod.symm
    _ ≤ ∑' p : G × G, (‖u p.2‖ * w p.2) * (‖v (p.1 - p.2)‖ * w (p.1 - p.2)) := by
        refine hjoint.tsum_le_tsum (fun p ↦ ?_) ((shearEquiv (G := G)).summable_iff.mpr hprod)
        have hw : w p.1 ≤ w p.2 * w (p.1 - p.2) := by
          simpa [add_sub_cancel] using SubmultAddWeight.map_add_le_mul (w := w) p.2 (p.1 - p.2)
        exact (mul_le_mul (norm_mul_le _ _) hw (PositiveWeight.nonneg_apply _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ = ∑' q : G × G, (‖u q.1‖ * w q.1) * (‖v q.2‖ * w q.2) :=
        (shearEquiv (G := G)).tsum_eq (fun q ↦ (‖u q.1‖ * w q.1) * (‖v q.2‖ * w q.2))
    _ = ‖u‖ * ‖v‖ :=
        (u.toLp.summable'.tsum_mul_tsum v.toLp.summable' hprod).symm

variable [CompleteSpace A]

private lemma conv_assoc (u v z : WeightedAddConv w A) (k : G) :
    (∑' m : G, (∑' l : G, u l * v (m - l)) * z (k - m)) =
       ∑' l : G, u l * ∑' n : G, v n * z (k - l - n) := by
  have hqn : Summable (fun q : G × G ↦ ‖(u q.1 * v q.2) * z (k - (q.1 + q.2))‖) := by
    have hprod := u.toLp.summable'.mul_of_nonneg v.toLp.summable'
      (fun g ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply g))
      (fun g ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply g))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      (hprod.mul_left ((w k)⁻¹ * ‖z‖))
    rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (PositiveWeight.pos_apply k)]
    have hw : w k ≤ (w q.1 * w q.2) * w (k - (q.1 + q.2)) := by
      have h1 := SubmultAddWeight.map_add_le_mul (w := w) (q.1 + q.2) (k - (q.1 + q.2))
      rw [add_sub_cancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (SubmultAddWeight.map_add_le_mul q.1 q.2)
        (PositiveWeight.nonneg_apply _))
    calc ‖(u q.1 * v q.2) * z (k - (q.1 + q.2))‖ * w k
        ≤ (‖u q.1‖ * ‖v q.2‖ * ‖z (k - (q.1 + q.2))‖) *
            ((w q.1 * w q.2) * w (k - (q.1 + q.2))) :=
          mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))) hw (PositiveWeight.nonneg_apply _)
            (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      _ = (‖z (k - (q.1 + q.2))‖ * w (k - (q.1 + q.2))) *
            ((‖u q.1‖ * w q.1) * (‖v q.2‖ * w q.2)) := by ring
      _ ≤ ‖z‖ * ((‖u q.1‖ * w q.1) * (‖v q.2‖ * w q.2)) :=
          mul_le_mul_of_nonneg_right (WeightedLpOne.norm_apply_mul_le_norm z.toLp _)
            (mul_nonneg (mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply _))
              (mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply _)))
  have hq : Summable (fun q : G × G ↦ (u q.1 * v q.2) * z (k - (q.1 + q.2))) := hqn.of_norm
  have hp : Summable (fun p : G × G ↦ (u p.2 * v (p.1 - p.2)) * z (k - p.1)) := by
    refine ((shearEquiv (G := G)).summable_iff.mpr hq).congr fun p ↦ ?_
    simp [shearEquiv]
  calc (∑' m : G, (∑' l : G, u l * v (m - l)) * z (k - m))
      = ∑' m : G, ∑' l : G, (u l * v (m - l)) * z (k - m) :=
        tsum_congr fun m ↦ ((conv_row_summable u v m).of_norm.tsum_mul_right _).symm
    _ = ∑' p : G × G, (u p.2 * v (p.1 - p.2)) * z (k - p.1) := hp.tsum_prod.symm
    _ = ∑' p : G × G, ((fun q : G × G ↦ (u q.1 * v q.2) * z (k - (q.1 + q.2)))
          (shearEquiv p)) := tsum_congr fun p ↦ by simp [shearEquiv]
    _ = ∑' q : G × G, (u q.1 * v q.2) * z (k - (q.1 + q.2)) :=
        (shearEquiv (G := G)).tsum_eq (fun q ↦ (u q.1 * v q.2) * z (k - (q.1 + q.2)))
    _ = ∑' l : G, ∑' n : G, u l * (v n * z (k - l - n)) := by
        rw [hq.tsum_prod]
        exact tsum_congr fun l ↦ tsum_congr fun n ↦ by rw [mul_assoc, sub_add_eq_sub_sub]
    _ = ∑' l : G, u l * ∑' n : G, v n * z (k - l - n) :=
        tsum_congr fun l ↦ (conv_row_summable v z (k - l)).of_norm.tsum_mul_left _

instance instNormedRing : NormedRing (WeightedAddConv w A) where
  mul u v := ⟨⟨fun k ↦ ∑' l : G, u l * v (k - l), by exact (conv_outer_summable u v).1⟩⟩
  one := single w 0 1
  mul_assoc u v z := by exact ext fun k ↦ conv_assoc u v z k
  one_mul u := ext fun k ↦ by
    change (∑' l : G, single w 0 (1 : A) l * u (k - l)) = u k
    rw [tsum_eq_single 0]
    · simp
    · intro l hl; simp [hl]
  mul_one u := ext fun k ↦ by
    change (∑' l : G, u l * single w 0 (1 : A) (k - l)) = u k
    rw [tsum_eq_single k]
    · simp
    · intro l hl; simp [sub_eq_zero, Ne.symm hl]
  left_distrib u v z := ext fun k ↦ by
    change (∑' l : G, u l * (v (k - l) + z (k - l))) =
      (∑' l : G, u l * v (k - l)) + ∑' l : G, u l * z (k - l)
    simp_rw [mul_add]
    exact (conv_row_summable u v k).of_norm.tsum_add (conv_row_summable u z k).of_norm
  right_distrib u v z := ext fun k ↦ by
    change (∑' l : G, (u l + v l) * z (k - l)) =
      (∑' l : G, u l * z (k - l)) + ∑' l : G, v l * z (k - l)
    simp_rw [add_mul]
    exact (conv_row_summable u z k).of_norm.tsum_add (conv_row_summable v z k).of_norm
  zero_mul u := ext fun k ↦ by change (∑' l : G, (0 : A) * u (k - l)) = 0; simp
  mul_zero u := ext fun k ↦ by change (∑' l : G, u l * (0 : A)) = 0; simp
  dist_eq _ _ := rfl
  norm_mul_le u v := by exact (conv_outer_summable u v).2

@[simp, grind =] theorem mul_apply (u v : WeightedAddConv w A) (k : G) :
    (u * v) k = ∑' l : G, u l * v (k - l) := by rfl

theorem one_def : (1 : WeightedAddConv w A) = single w 0 1 := by rfl

@[simp, grind =] theorem one_apply_zero : (1 : WeightedAddConv w A) 0 = 1 :=
  single_apply_self w 0 1

@[simp, grind =] theorem one_apply_of_ne {g : G} (hg : g ≠ 0) : (1 : WeightedAddConv w A) g = 0 :=
  single_apply_of_ne w 1 hg

@[simp, grind =] theorem single_mul_single (g h : G) (a b : A) :
    single w g a * single w h b = single w (g + h) (a * b) := by
  ext k
  rw [mul_apply, tsum_eq_single g]
  · by_cases hk : k = g + h
    · subst hk; simp
    · have hkh : k - g ≠ h := fun heq ↦ hk (by rw [← heq, add_sub_cancel])
      simp [hk, hkh]
  · intro l hl; simp [hl]

instance instNormOneClass [NormOneClass A] : NormOneClass (WeightedAddConv w A) where
  norm_one := by rw [one_def, norm_single, norm_one, SubmultAddWeight.map_zero_eq w, mul_one]

instance instNormedCommRing {B : Type*} [NormedCommRing B] [CompleteSpace B] :
    NormedCommRing (WeightedAddConv w B) where
  mul_comm u v := ext fun k ↦ by
    rw [mul_apply, mul_apply, ← (Equiv.subLeft k).tsum_eq]
    exact tsum_congr fun l ↦ by simp [Equiv.subLeft_apply, mul_comm]

instance instNormedAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] :
    NormedAlgebra 𝕜 (WeightedAddConv w A) :=
  { Algebra.ofModule
      (fun c u v ↦ ext fun k ↦ by
        simp only [mul_apply, coe_smul, Pi.smul_apply, smul_mul_assoc]
        exact (conv_row_summable u v k).of_norm.tsum_const_smul c)
      (fun c u v ↦ ext fun k ↦ by
        simp only [mul_apply, coe_smul, Pi.smul_apply, mul_smul_comm]
        exact (conv_row_summable u v k).of_norm.tsum_const_smul c) with
    norm_smul_le := norm_smul_le }

/-- Isometric `𝕜`-algebra embedding `a ↦ single w 0 a` of constants into `WeightedAddConv w A`. -/
def ofScalar {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] :
    A →ₐ[𝕜] WeightedAddConv w A where
  toFun a := single w 0 a
  map_one' := rfl
  map_mul' a b := by simp
  map_zero' := ext fun g ↦ by by_cases h : g = 0 <;> simp [single, h]
  map_add' a b := ext fun g ↦ by by_cases h : g = 0 <;> simp [single, h]
  commutes' r := ext fun g ↦ by
    change single w 0 (algebraMap 𝕜 A r) g = (r • (1 : WeightedAddConv w A)) g
    rw [Algebra.algebraMap_eq_smul_one, one_def]
    by_cases h : g = 0 <;> simp [single, h]

@[simp, grind =] theorem ofScalar_apply {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] (a : A) :
    (ofScalar (𝕜 := 𝕜) a : WeightedAddConv w A) = single w 0 a := by rfl

@[grind =] theorem norm_ofScalar {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] (a : A) :
    ‖(ofScalar (𝕜 := 𝕜) a : WeightedAddConv w A)‖ = ‖a‖ := by
  rw [ofScalar_apply, norm_single, SubmultAddWeight.map_zero_eq w, mul_one]

/-- Non-vacuity witness in the bilateral Wiener algebra on `ℤ`: for `1 < ν`, convolution of the
unit modes at `1` and `-1` has strict submultiplicativity `‖e₁ * e₋₁‖ = 1 < ν * ν = ‖e₁‖ * ‖e₋₁‖`.
-/
theorem norm_single_mul_single_bilateral_lt {ν : ℝ} (hν : 1 < ν) :
    let w : ℤ → ℝ := fun k ↦ ν ^ k.natAbs
    let _ : SubmultAddWeight w := SubmultAddWeight.of_bilateralGeometric hν.le
    ‖single w (1 : ℤ) (1 : ℝ) * single w (-1 : ℤ) (1 : ℝ)‖ = 1 ∧
      ‖single w (1 : ℤ) (1 : ℝ) * single w (-1 : ℤ) (1 : ℝ)‖ <
        ‖single w (1 : ℤ) (1 : ℝ)‖ * ‖single w (-1 : ℤ) (1 : ℝ)‖ := by
  let w : ℤ → ℝ := fun k ↦ ν ^ k.natAbs
  let _ : SubmultAddWeight w := SubmultAddWeight.of_bilateralGeometric hν.le
  have h1 : ‖single w (1 : ℤ) (1 : ℝ) * single w (-1 : ℤ) (1 : ℝ)‖ = 1 := by
    rw [single_mul_single]; dsimp [w]; simp
  refine ⟨h1, ?_⟩
  rw [h1, norm_single, norm_single]
  dsimp [w]
  norm_num
  nlinarith

end ConvolutionAlgebra

end WeightedAddConv

/-- Sharpness witness: the decaying bilateral geometric weight `k ↦ (1 / 2) ^ k.natAbs` on `ℤ`
is not submultiplicative, and discrete convolution of `single w 1 1` and `single w (-1) 1`
violates `‖u * v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem not_submultAddWeight_half_bilateral :
    let w : ℤ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k.natAbs
    have _ : PositiveWeight w := PositiveWeight.of_bilateralGeometric (by norm_num)
    ¬ SubmultAddWeight w ∧
      ‖WeightedLpOne.single w (1 : ℤ) (1 : ℝ)‖ * ‖WeightedLpOne.single w (-1 : ℤ) (1 : ℝ)‖ <
        ‖WeightedLpOne.single w (0 : ℤ) (1 : ℝ)‖ := by
  let w : ℤ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k.natAbs
  have _ : PositiveWeight w := PositiveWeight.of_bilateralGeometric (by norm_num)
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle := h.map_add_le 1 (-1)
    dsimp [w] at hle
    norm_num at hle
  · simp; norm_num

/-! ### 2. Generalized Linearization-Kernel Convolution Banach Algebras -/

/-- Symmetric, associative, finitely supported linearization kernel `K` on index type `ι` that is
submultiplicative with respect to the weight `w : ι → ℝ`. -/
structure LinearizationKernel (ι : Type*) (w : ι → ℝ) where
  /-- Linearization coefficients `coeff m n k` expanding the product of modes `m` and `n`. -/
  coeff : ι → ι → ι → ℝ
  /-- Distinguished unit mode index corresponding to the constant element `1`. -/
  zeroIdx : ι
  /-- Weight normalization `w zeroIdx = 1` at the unit mode. -/
  weight_zero : w zeroIdx = 1
  /-- Symmetry `coeff m n k = coeff n m k` of the linearization coefficients. -/
  coeff_symm : ∀ m n k : ι, coeff m n k = coeff n m k
  /-- Diagonal unit identity `coeff zeroIdx n n = 1`. -/
  coeff_zero_left_self : ∀ n : ι, coeff zeroIdx n n = 1
  /-- Off-diagonal unit vanishing `coeff zeroIdx n k = 0` for `n ≠ k`. -/
  coeff_zero_left_of_ne : ∀ {n k : ι}, n ≠ k → coeff zeroIdx n k = 0
  /-- Finite support of `k ↦ coeff m n k` for each pair `(m, n)`. -/
  support_finite : ∀ m n : ι, (support (coeff m n)).Finite
  /-- Weighted $\ell^1$ submultiplicativity `∑' k, |coeff m n k| * w k ≤ w m * w n`. -/
  tsum_abs_mul_weight_le : ∀ m n : ι, (∑' k : ι, |coeff m n k| * w k) ≤ w m * w n
  /-- Finite-sum associativity of the linearization coefficients. -/
  coeff_assoc : ∀ m n p l : ι,
    (∑ᶠ k : ι, coeff m n k * coeff k p l) = ∑ᶠ j : ι, coeff m j l * coeff n p j

namespace LinearizationKernel

section BasicAPI

variable {ι : Type*} {w : ι → ℝ} (K : LinearizationKernel ι w)

@[simp, grind =] theorem coeff_zero_right_self (m : ι) : K.coeff m K.zeroIdx m = 1 := by
  rw [K.coeff_symm, K.coeff_zero_left_self]

theorem coeff_zero_right_of_ne {m k : ι} (h : m ≠ k) : K.coeff m K.zeroIdx k = 0 := by
  rw [K.coeff_symm]; exact K.coeff_zero_left_of_ne h

theorem coeff_zero_left [DecidableEq ι] (n k : ι) :
    K.coeff K.zeroIdx n k = if n = k then 1 else 0 := by
  by_cases h : n = k
  · subst h; simp [K.coeff_zero_left_self]
  · simp [h, K.coeff_zero_left_of_ne h]

theorem summable_abs_mul_weight (m n : ι) : Summable (fun k : ι ↦ |K.coeff m n k| * w k) :=
  summable_of_ne_finset_zero (s := (K.support_finite m n).toFinset) fun k hk ↦ by
    have h0 : K.coeff m n k = 0 := by
      by_contra hne; exact hk ((K.support_finite m n).mem_toFinset.mpr hne)
    simp [h0]

theorem abs_coeff_mul_weight_le [PositiveWeight w] (m n k : ι) :
    |K.coeff m n k| * w k ≤ w m * w n :=
  ((K.summable_abs_mul_weight m n).le_tsum k fun j _ ↦
    mul_nonneg (abs_nonneg _) (PositiveWeight.nonneg_apply j)).trans
    (K.tsum_abs_mul_weight_le m n)

/-- Constructor for `LinearizationKernel` from explicit `Finset` support bounds `supp m n`. -/
def ofFinset (coeff : ι → ι → ι → ℝ) (zeroIdx : ι) (supp : ι → ι → Finset ι)
    (hzero : w zeroIdx = 1) (hsym : ∀ m n k, coeff m n k = coeff n m k)
    (hunit_eq : ∀ n, coeff zeroIdx n n = 1)
    (hunit_ne : ∀ {n k}, n ≠ k → coeff zeroIdx n k = 0)
    (hsupp : ∀ m n k, k ∉ supp m n → coeff m n k = 0)
    (hsum_le : ∀ m n, (∑ k ∈ supp m n, |coeff m n k| * w k) ≤ w m * w n)
    (hassoc : ∀ m n p l, (∑ k ∈ supp m n, coeff m n k * coeff k p l) =
      ∑ j ∈ supp n p, coeff m j l * coeff n p j) : LinearizationKernel ι w where
  coeff := coeff
  zeroIdx := zeroIdx
  weight_zero := hzero
  coeff_symm := hsym
  coeff_zero_left_self := hunit_eq
  coeff_zero_left_of_ne := hunit_ne
  support_finite m n := (supp m n).finite_toSet.subset fun k hk ↦ by
    by_contra hnot; exact hk (hsupp m n k hnot)
  tsum_abs_mul_weight_le m n := by
    rw [tsum_eq_sum (s := supp m n) fun k hk ↦ by simp [hsupp m n k hk]]
    exact hsum_le m n
  coeff_assoc m n p l := by
    rw [finsum_eq_sum_of_support_subset _ (s := supp m n) (fun k hk ↦ by
        by_contra hnot; exact hk (by simp [hsupp m n k hnot])),
      finsum_eq_sum_of_support_subset _ (s := supp n p) (fun j hj ↦ by
        by_contra hnot; exact hj (by simp [hsupp n p j hnot]))]
    exact hassoc m n p l

end BasicAPI

private lemma finsum_prod_mul {ι₁ ι₂ : Type*} {f₁ : ι₁ → ℝ} {f₂ : ι₂ → ℝ}
    (hf₁ : (support f₁).Finite) (hf₂ : (support f₂).Finite) :
    (∑ᶠ r : ι₁ × ι₂, f₁ r.1 * f₂ r.2) = (∑ᶠ r₁ : ι₁, f₁ r₁) * ∑ᶠ r₂ : ι₂, f₂ r₂ := by
  rw [finsum_eq_sum f₁ hf₁, finsum_eq_sum f₂ hf₂, Finset.sum_mul_sum, ← Finset.sum_product',
    finsum_eq_sum_of_support_subset _ (s := hf₁.toFinset ×ˢ hf₂.toFinset)]
  intro r hr
  rw [Finset.mem_coe, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  exact ⟨left_ne_zero_of_mul hr, right_ne_zero_of_mul hr⟩

/-- Tensor-product linearization kernel on `ι₁ × ι₂` with product weight
`(i, j) ↦ w₁ i * w₂ j`. -/
def prod {ι₁ ι₂ : Type*} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} [PositiveWeight w₁] [PositiveWeight w₂]
    (K₁ : LinearizationKernel ι₁ w₁) (K₂ : LinearizationKernel ι₂ w₂) :
    LinearizationKernel (ι₁ × ι₂) (fun p ↦ w₁ p.1 * w₂ p.2) where
  coeff p q r := K₁.coeff p.1 q.1 r.1 * K₂.coeff p.2 q.2 r.2
  zeroIdx := (K₁.zeroIdx, K₂.zeroIdx)
  weight_zero := by simp [K₁.weight_zero, K₂.weight_zero]
  coeff_symm p q r := by rw [K₁.coeff_symm, K₂.coeff_symm]
  coeff_zero_left_self n := by simp [K₁.coeff_zero_left_self, K₂.coeff_zero_left_self]
  coeff_zero_left_of_ne {n k} hne := by
    by_cases h1 : n.1 = k.1
    · have h2 : n.2 ≠ k.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      simp [K₂.coeff_zero_left_of_ne h2]
    · simp [K₁.coeff_zero_left_of_ne h1]
  support_finite p q := ((K₁.support_finite p.1 q.1).prod (K₂.support_finite p.2 q.2)).subset
    fun r hr ↦ ⟨left_ne_zero_of_mul hr, right_ne_zero_of_mul hr⟩
  tsum_abs_mul_weight_le p q := by
    have h1 := K₁.summable_abs_mul_weight p.1 q.1
    have h2 := K₂.summable_abs_mul_weight p.2 q.2
    have hmul := h1.mul_of_nonneg h2
      (fun i ↦ mul_nonneg (abs_nonneg _) (PositiveWeight.nonneg_apply i))
      (fun j ↦ mul_nonneg (abs_nonneg _) (PositiveWeight.nonneg_apply j))
    have heq : (∑' r : ι₁ × ι₂, |K₁.coeff p.1 q.1 r.1 * K₂.coeff p.2 q.2 r.2| *
        (w₁ r.1 * w₂ r.2)) =
        (∑' r₁ : ι₁, |K₁.coeff p.1 q.1 r₁| * w₁ r₁) *
          ∑' r₂ : ι₂, |K₂.coeff p.2 q.2 r₂| * w₂ r₂ := by
      rw [h1.tsum_mul_tsum h2 hmul]
      exact tsum_congr fun r ↦ by rw [abs_mul]; ring
    rw [heq]
    exact (mul_le_mul (K₁.tsum_abs_mul_weight_le p.1 q.1) (K₂.tsum_abs_mul_weight_le p.2 q.2)
      (tsum_nonneg fun j ↦ mul_nonneg (abs_nonneg _) (PositiveWeight.nonneg_apply j))
      (mul_nonneg (PositiveWeight.nonneg_apply _) (PositiveWeight.nonneg_apply _))).trans_eq
      (by ring)
  coeff_assoc p q s l := by
    have hL1 : (support fun k₁ ↦ K₁.coeff p.1 q.1 k₁ * K₁.coeff k₁ s.1 l.1).Finite :=
      (K₁.support_finite p.1 q.1).subset fun _ hk ↦ left_ne_zero_of_mul hk
    have hL2 : (support fun k₂ ↦ K₂.coeff p.2 q.2 k₂ * K₂.coeff k₂ s.2 l.2).Finite :=
      (K₂.support_finite p.2 q.2).subset fun _ hk ↦ left_ne_zero_of_mul hk
    have hR1 : (support fun j₁ ↦ K₁.coeff p.1 j₁ l.1 * K₁.coeff q.1 s.1 j₁).Finite :=
      (K₁.support_finite q.1 s.1).subset fun _ hj ↦ right_ne_zero_of_mul hj
    have hR2 : (support fun j₂ ↦ K₂.coeff p.2 j₂ l.2 * K₂.coeff q.2 s.2 j₂).Finite :=
      (K₂.support_finite q.2 s.2).subset fun _ hj ↦ right_ne_zero_of_mul hj
    calc (∑ᶠ k : ι₁ × ι₂, (K₁.coeff p.1 q.1 k.1 * K₂.coeff p.2 q.2 k.2) *
            (K₁.coeff k.1 s.1 l.1 * K₂.coeff k.2 s.2 l.2))
        = ∑ᶠ k : ι₁ × ι₂, (K₁.coeff p.1 q.1 k.1 * K₁.coeff k.1 s.1 l.1) *
            (K₂.coeff p.2 q.2 k.2 * K₂.coeff k.2 s.2 l.2) :=
          finsum_congr fun _ ↦ by ring
      _ = (∑ᶠ k₁ : ι₁, K₁.coeff p.1 q.1 k₁ * K₁.coeff k₁ s.1 l.1) *
            ∑ᶠ k₂ : ι₂, K₂.coeff p.2 q.2 k₂ * K₂.coeff k₂ s.2 l.2 := finsum_prod_mul hL1 hL2
      _ = (∑ᶠ j₁ : ι₁, K₁.coeff p.1 j₁ l.1 * K₁.coeff q.1 s.1 j₁) *
            ∑ᶠ j₂ : ι₂, K₂.coeff p.2 j₂ l.2 * K₂.coeff q.2 s.2 j₂ := by
          rw [K₁.coeff_assoc, K₂.coeff_assoc]
      _ = ∑ᶠ j : ι₁ × ι₂, (K₁.coeff p.1 j.1 l.1 * K₁.coeff q.1 s.1 j.1) *
            (K₂.coeff p.2 j.2 l.2 * K₂.coeff q.2 s.2 j.2) := (finsum_prod_mul hR1 hR2).symm
      _ = ∑ᶠ j : ι₁ × ι₂, (K₁.coeff p.1 j.1 l.1 * K₂.coeff p.2 j.2 l.2) *
            (K₁.coeff q.1 s.1 j.1 * K₂.coeff q.2 s.2 j.2) := finsum_congr fun _ ↦ by ring

@[simp, grind =] theorem coeff_prod {ι₁ ι₂ : Type*} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
    [PositiveWeight w₁] [PositiveWeight w₂]
    (K₁ : LinearizationKernel ι₁ w₁) (K₂ : LinearizationKernel ι₂ w₂)
    (p q r : ι₁ × ι₂) :
    (K₁.prod K₂).coeff p q r = K₁.coeff p.1 q.1 r.1 * K₂.coeff p.2 q.2 r.2 := by rfl

@[simp, grind =] theorem zeroIdx_prod {ι₁ ι₂ : Type*} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
    [PositiveWeight w₁] [PositiveWeight w₂]
    (K₁ : LinearizationKernel ι₁ w₁) (K₂ : LinearizationKernel ι₂ w₂) :
    (K₁.prod K₂).zeroIdx = (K₁.zeroIdx, K₂.zeroIdx) := by rfl

/-- Canonical Cauchy-convolution linearization kernel `coeff m n k = if m + n = k then 1 else 0`
on any commutative additive monoid `M` equipped with a submultiplicative weight `w : M → ℝ`. -/
def ofAddCommMonoid {M : Type*} [AddCommMonoid M] (w : M → ℝ) [SubmultAddWeight w] :
    LinearizationKernel M w :=
  ofFinset (fun m n k ↦ by classical exact if m + n = k then (1 : ℝ) else 0) 0
    (fun m n ↦ {m + n})
    (SubmultAddWeight.map_zero_eq w)
    (fun m n k ↦ by classical simp [add_comm])
    (fun n ↦ by classical simp)
    (fun {n k} hne ↦ by classical simp [hne])
    (fun m n k hk ↦ by
      classical
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h.symm) hk)
    (fun m n ↦ by classical simpa using SubmultAddWeight.map_add_le_mul (w := w) m n)
    (fun m n p l ↦ by classical simp [add_assoc])

@[simp] theorem zeroIdx_ofAddCommMonoid {M : Type*} [AddCommMonoid M] (w : M → ℝ)
    [SubmultAddWeight w] : (ofAddCommMonoid w).zeroIdx = 0 := by rfl

theorem coeff_ofAddCommMonoid {M : Type*} [AddCommMonoid M] [DecidableEq M] (w : M → ℝ)
    [SubmultAddWeight w] (m n k : M) :
    (ofAddCommMonoid w).coeff m n k = if m + n = k then (1 : ℝ) else 0 := by
  simp only [ofAddCommMonoid, ofFinset]
  by_cases h : m + n = k <;> simp [h]

end LinearizationKernel

/-- Generalized linearization-kernel Banach convolution algebra on `WeightedLpOne w A` with
product `(x * y) k = ∑' m, ∑' n, K.coeff m n k • (x m * y n)`. -/
structure WeightedKernelConv {ι : Type*} {w : ι → ℝ} (K : LinearizationKernel ι w) (A : Type*)
    [NormedAddCommGroup A] where
  /-- Underlying weighted $\ell^1$ sequence. -/
  toLp : WeightedLpOne w A

namespace WeightedKernelConv

section NormedModule

variable {ι : Type*} {w : ι → ℝ} {K : LinearizationKernel ι w} {A : Type*} [NormedAddCommGroup A]

instance instCoeFun : CoeFun (WeightedKernelConv K A) (fun _ ↦ ι → A) := ⟨fun x ↦ ⇑x.toLp⟩

@[simp] theorem coe_mk (u : WeightedLpOne w A) :
    ((⟨u⟩ : WeightedKernelConv K A) : ι → A) = ⇑u := by rfl

@[ext] theorem ext {x y : WeightedKernelConv K A} (h : ∀ i : ι, x i = y i) : x = y := by
  cases x; cases y; congr 1; exact WeightedLpOne.ext h

variable [PositiveWeight w]

instance instAddCommGroup : AddCommGroup (WeightedKernelConv K A) where
  zero := ⟨0⟩
  neg x := ⟨-x.toLp⟩
  add x y := ⟨x.toLp + y.toLp⟩
  sub x y := ⟨x.toLp - y.toLp⟩
  nsmul n x := ⟨n • x.toLp⟩
  zsmul z x := ⟨z • x.toLp⟩
  add_assoc _ _ _ := congrArg mk (add_assoc _ _ _)
  zero_add _ := congrArg mk (zero_add _)
  add_zero _ := congrArg mk (add_zero _)
  nsmul_zero _ := congrArg mk (zero_smul ℕ _)
  nsmul_succ n x := congrArg mk (succ_nsmul x.toLp n)
  sub_eq_add_neg _ _ := congrArg mk (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg mk (zero_smul ℤ _)
  zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.toLp)
  neg_add_cancel _ := congrArg mk (neg_add_cancel _)
  add_comm _ _ := congrArg mk (add_comm _ _)

@[simp, grind =] theorem coe_zero : ⇑(0 : WeightedKernelConv K A) = 0 := by rfl

@[simp, grind =] theorem coe_add (x y : WeightedKernelConv K A) : ⇑(x + y) = ⇑x + ⇑y := by rfl

@[simp, grind =] theorem coe_neg (x : WeightedKernelConv K A) : ⇑(-x) = -⇑x := by rfl

@[simp, grind =] theorem coe_sub (x y : WeightedKernelConv K A) : ⇑(x - y) = ⇑x - ⇑y := by rfl

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedKernelConv K A) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖x.toLp‖
      map_zero' := norm_zero
      add_le' := fun x y ↦ norm_add_le x.toLp y.toLp
      neg' := fun x ↦ norm_neg x.toLp
      eq_zero_of_map_eq_zero' := fun _ hx ↦ congrArg mk (norm_eq_zero.mp hx) }

@[simp] theorem norm_toLp (x : WeightedKernelConv K A) : ‖x.toLp‖ = ‖x‖ := by rfl

theorem norm_eq_tsum (x : WeightedKernelConv K A) : ‖x‖ = ∑' i : ι, ‖x i‖ * w i := by rfl

instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A] :
    NormedSpace 𝕜 (WeightedKernelConv K A) where
  smul c x := ⟨c • x.toLp⟩
  one_smul x := congrArg mk (one_smul 𝕜 x.toLp)
  mul_smul c₁ c₂ x := congrArg mk (mul_smul c₁ c₂ x.toLp)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c x y := congrArg mk (smul_add c x.toLp y.toLp)
  add_smul c₁ c₂ x := congrArg mk (add_smul c₁ c₂ x.toLp)
  zero_smul x := congrArg mk (zero_smul 𝕜 x.toLp)
  norm_smul_le c x := norm_smul_le c x.toLp

@[simp, grind =] theorem coe_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A] (c : 𝕜)
    (x : WeightedKernelConv K A) : ⇑(c • x) = c • ⇑x := by rfl

instance instSMulCommClass {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ A] [NormedSpace 𝕜₂ A] [SMulCommClass 𝕜₁ 𝕜₂ A] :
    SMulCommClass 𝕜₁ 𝕜₂ (WeightedKernelConv K A) :=
  ⟨fun c₁ c₂ x ↦ congrArg mk (smul_comm c₁ c₂ x.toLp)⟩

instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] [SMul 𝕜₁ 𝕜₂]
    [NormedSpace 𝕜₁ A] [NormedSpace 𝕜₂ A] [IsScalarTower 𝕜₁ 𝕜₂ A] :
    IsScalarTower 𝕜₁ 𝕜₂ (WeightedKernelConv K A) :=
  ⟨fun c₁ c₂ x ↦ congrArg mk (smul_assoc c₁ c₂ x.toLp)⟩

instance instCompleteSpace [CompleteSpace A] : CompleteSpace (WeightedKernelConv K A) :=
  (IsometryEquiv.mk ⟨mk, toLp, fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ _ ↦ rfl).symm.completeSpace

end NormedModule

section Single

variable {ι : Type*} {w : ι → ℝ} (K : LinearizationKernel ι w) {A : Type*} [NormedAddCommGroup A]

/-- Point mass `single K i a` in `WeightedKernelConv K A`. -/
def single (i : ι) (a : A) : WeightedKernelConv K A :=
  ⟨WeightedLpOne.single w i a⟩

@[simp, grind =] theorem single_apply_self (i : ι) (a : A) :
    single K i a i = a := WeightedLpOne.single_apply_self w i a

@[simp, grind =] theorem single_apply_of_ne {i j : ι} (a : A) (hne : j ≠ i) :
    single K i a j = 0 := WeightedLpOne.single_apply_of_ne w a hne

variable [PositiveWeight w]

@[simp, grind =] theorem norm_single (i : ι) (a : A) :
    ‖single K i a‖ = ‖a‖ * w i := WeightedLpOne.norm_single w i a

end Single

section KernelAlgebra

private lemma tsum_smul_eq_finsum_smul {ι : Type*} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {c : ι → ℝ} (hc : (support c).Finite) (v : V) :
    (∑' k : ι, c k • v) = (∑ᶠ k : ι, c k) • v := by
  rw [finsum_eq_sum c hc, Finset.sum_smul, tsum_eq_sum (s := hc.toFinset)]
  intro k hk
  have hck : c k = 0 := by
    by_contra hne; exact hk (hc.mem_toFinset.mpr hne)
  rw [hck, zero_smul]

variable {ι : Type*} {w : ι → ℝ} [PositiveWeight w] {K : LinearizationKernel ι w}
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private lemma kconv_pair_norm_summable (x y : WeightedKernelConv K A) (k : ι) :
    Summable (fun p : ι × ι ↦ ‖K.coeff p.1 p.2 k • (x p.1 * y p.2)‖) := by
  have hprod := x.toLp.summable'.mul_of_nonneg y.toLp.summable'
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) i))
    (fun j ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) j))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (hprod.mul_left (w k)⁻¹)
  rw [inv_mul_eq_div, le_div_iff₀ (PositiveWeight.pos_apply (w := w) k), norm_smul,
    Real.norm_eq_abs]
  calc |K.coeff p.1 p.2 k| * ‖x p.1 * y p.2‖ * w k
      ≤ (|K.coeff p.1 p.2 k| * w k) * (‖x p.1‖ * ‖y p.2‖) := by
        simpa [mul_right_comm] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _))
          (PositiveWeight.nonneg_apply (w := w) k)
    _ ≤ (w p.1 * w p.2) * (‖x p.1‖ * ‖y p.2‖) :=
        mul_le_mul_of_nonneg_right (K.abs_coeff_mul_weight_le p.1 p.2 k)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖x p.1‖ * w p.1) * (‖y p.2‖ * w p.2) := by ring

variable [CompleteSpace A]

private lemma kconv_outer_summable (x y : WeightedKernelConv K A) :
    Summable (fun k : ι ↦ ‖∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)‖ * w k) ∧
      (∑' k : ι, ‖∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)‖ * w k) ≤ ‖x‖ * ‖y‖ := by
  have hprod := x.toLp.summable'.mul_of_nonneg y.toLp.summable'
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) i))
    (fun j ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) j))
  have hs_le : ∀ s : Finset ι,
      ∑ k ∈ s, ‖∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)‖ * w k ≤ ‖x‖ * ‖y‖ := fun s ↦ by
    have hp_Dom : ∀ k : ι, Summable (fun p : ι × ι ↦
        (|K.coeff p.1 p.2 k| * w k) * (‖x p.1‖ * ‖y p.2‖)) := fun k ↦
      Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (PositiveWeight.nonneg_apply (w := w) k))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (fun p ↦ (mul_le_mul_of_nonneg_right (K.abs_coeff_mul_weight_le p.1 p.2 k)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)) hprod
    have hterm : ∀ k ∈ s, ‖∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)‖ * w k ≤
        ∑' p : ι × ι, (|K.coeff p.1 p.2 k| * w k) * (‖x p.1‖ * ‖y p.2‖) := fun k _ ↦ by
      have hp := (kconv_pair_norm_summable x y k).of_norm
      rw [← hp.tsum_prod]
      have h1 := (mul_le_mul_of_nonneg_right
        (norm_tsum_le_tsum_norm (kconv_pair_norm_summable x y k))
        (PositiveWeight.nonneg_apply (w := w) k)).trans_eq tsum_mul_right.symm
      refine h1.trans (((kconv_pair_norm_summable x y k).mul_right (w k)).tsum_le_tsum
        (fun p ↦ ?_) (hp_Dom k))
      rw [norm_smul, Real.norm_eq_abs]
      simpa [mul_right_comm] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _))
        (PositiveWeight.nonneg_apply (w := w) k)
    calc ∑ k ∈ s, ‖∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)‖ * w k
        ≤ ∑ k ∈ s, ∑' p : ι × ι, (|K.coeff p.1 p.2 k| * w k) * (‖x p.1‖ * ‖y p.2‖) :=
          Finset.sum_le_sum hterm
      _ = ∑' p : ι × ι, ∑ k ∈ s, (|K.coeff p.1 p.2 k| * w k) * (‖x p.1‖ * ‖y p.2‖) :=
          (Summable.tsum_finsetSum fun k _ ↦ hp_Dom k).symm
      _ ≤ ∑' p : ι × ι, (‖x p.1‖ * w p.1) * (‖y p.2‖ * w p.2) := by
          refine (summable_sum fun k _ ↦ hp_Dom k).tsum_le_tsum (fun p ↦ ?_) hprod
          rw [← Finset.sum_mul]
          have hsk := ((K.summable_abs_mul_weight p.1 p.2).sum_le_tsum s fun k _ ↦
            mul_nonneg (abs_nonneg _) (PositiveWeight.nonneg_apply (w := w) k)).trans
            (K.tsum_abs_mul_weight_le p.1 p.2)
          exact (mul_le_mul_of_nonneg_right hsk
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
      _ = ‖x‖ * ‖y‖ := (x.toLp.summable'.tsum_mul_tsum y.toLp.summable' hprod).symm
  have hsum := summable_of_sum_le
    (fun k ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) k)) hs_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hs_le⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private lemma kconv_triple_norm_summable (x y z : WeightedKernelConv K A) :
    Summable (fun t : (ι × ι) × ι ↦
      ((‖x t.1.1‖ * w t.1.1) * (‖y t.1.2‖ * w t.1.2)) * (‖z t.2‖ * w t.2)) :=
  (x.toLp.summable'.mul_of_nonneg y.toLp.summable'
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) i))
    (fun j ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) j))).mul_of_nonneg
    z.toLp.summable'
    (fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) _))
      (mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) _)))
    (fun p ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) p))

private lemma kconv_lhs_summable (x y z : WeightedKernelConv K A) (l : ι) :
    Summable (fun q : ι × ((ι × ι) × ι) ↦
      (K.coeff q.2.1.1 q.2.1.2 q.1 * K.coeff q.1 q.2.2 l) •
        ((x q.2.1.1 * y q.2.1.2) * z q.2.2)) := by
  have hL_swap : Summable (fun r : ((ι × ι) × ι) × ι ↦
      ‖(K.coeff r.1.1.1 r.1.1.2 r.2 * K.coeff r.2 r.1.2 l) •
        ((x r.1.1.1 * y r.1.1.2) * z r.1.2)‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun t ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := (K.support_finite t.1.1 t.1.2).toFinset) fun k hk ↦
        ?_
      have h0 : K.coeff t.1.1 t.1.2 k = 0 := by
        by_contra hne; exact hk ((K.support_finite t.1.1 t.1.2).mem_toFinset.mpr hne)
      simp [h0]
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        ((kconv_triple_norm_summable x y z).mul_left (w l)⁻¹)
      rw [inv_mul_eq_div, le_div_iff₀ (PositiveWeight.pos_apply (w := w) l), ← tsum_mul_right]
      have hfin : Summable (fun k : ι ↦
          (|K.coeff t.1.1 t.1.2 k| * w k) * (w t.2 * (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖))) :=
        (K.summable_abs_mul_weight t.1.1 t.1.2).mul_right _
      have hstep : (∑' k : ι, ‖(K.coeff t.1.1 t.1.2 k * K.coeff k t.2 l) •
            ((x t.1.1 * y t.1.2) * z t.2)‖ * w l) ≤
          ∑' k : ι, (|K.coeff t.1.1 t.1.2 k| * w k) *
            (w t.2 * (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖)) := by
        refine (summable_of_ne_finset_zero (s := (K.support_finite t.1.1 t.1.2).toFinset)
          fun k hk ↦ by
            have h0 : K.coeff t.1.1 t.1.2 k = 0 := by
              by_contra hne; exact hk ((K.support_finite t.1.1 t.1.2).mem_toFinset.mpr hne)
            simp [h0]).tsum_le_tsum (fun k ↦ ?_) hfin
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hxyz_le : ‖(x t.1.1 * y t.1.2) * z t.2‖ ≤ ‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        calc |K.coeff t.1.1 t.1.2 k| * |K.coeff k t.2 l| * ‖(x t.1.1 * y t.1.2) * z t.2‖ * w l
            ≤ |K.coeff t.1.1 t.1.2 k| * (|K.coeff k t.2 l| * w l) *
                (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖) := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hxyz_le
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
                (PositiveWeight.nonneg_apply (w := w) l)
          _ ≤ |K.coeff t.1.1 t.1.2 k| * (w k * w t.2) *
                (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (K.abs_coeff_mul_weight_le k t.2 l) (abs_nonneg _))
                (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
          _ = (|K.coeff t.1.1 t.1.2 k| * w k) *
                (w t.2 * (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖)) := by ring
      refine hstep.trans ?_
      rw [tsum_mul_right]
      exact (mul_le_mul_of_nonneg_right (K.tsum_abs_mul_weight_le t.1.1 t.1.2)
        (mul_nonneg (PositiveWeight.nonneg_apply (w := w) _)
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))).trans_eq
        (by ring)
  exact ((Equiv.prodComm ι ((ι × ι) × ι)).summable_iff.mpr hL_swap).of_norm

private lemma kconv_rhs_summable (x y z : WeightedKernelConv K A) (l : ι) :
    Summable (fun q : ι × ((ι × ι) × ι) ↦
      (K.coeff q.2.1.1 q.1 l * K.coeff q.2.1.2 q.2.2 q.1) •
        (x q.2.1.1 * (y q.2.1.2 * z q.2.2))) := by
  have hR_swap : Summable (fun r : ((ι × ι) × ι) × ι ↦
      ‖(K.coeff r.1.1.1 r.2 l * K.coeff r.1.1.2 r.1.2 r.2) •
        (x r.1.1.1 * (y r.1.1.2 * z r.1.2))‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun t ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := (K.support_finite t.1.2 t.2).toFinset) fun j hj ↦ ?_
      have h0 : K.coeff t.1.2 t.2 j = 0 := by
        by_contra hne; exact hj ((K.support_finite t.1.2 t.2).mem_toFinset.mpr hne)
      simp [h0]
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        ((kconv_triple_norm_summable x y z).mul_left (w l)⁻¹)
      rw [inv_mul_eq_div, le_div_iff₀ (PositiveWeight.pos_apply (w := w) l), ← tsum_mul_right]
      have hfin : Summable (fun j : ι ↦
          (|K.coeff t.1.2 t.2 j| * w j) * (w t.1.1 * (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖))) :=
        (K.summable_abs_mul_weight t.1.2 t.2).mul_right _
      have hstep : (∑' j : ι, ‖(K.coeff t.1.1 j l * K.coeff t.1.2 t.2 j) •
            (x t.1.1 * (y t.1.2 * z t.2))‖ * w l) ≤
          ∑' j : ι, (|K.coeff t.1.2 t.2 j| * w j) *
            (w t.1.1 * (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖)) := by
        refine (summable_of_ne_finset_zero (s := (K.support_finite t.1.2 t.2).toFinset)
          fun j hj ↦ by
            have h0 : K.coeff t.1.2 t.2 j = 0 := by
              by_contra hne; exact hj ((K.support_finite t.1.2 t.2).mem_toFinset.mpr hne)
            simp [h0]).tsum_le_tsum (fun j ↦ ?_) hfin
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hxyz_le : ‖x t.1.1 * (y t.1.2 * z t.2)‖ ≤ ‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖ :=
          (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_mul_le _ _)
            (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
        calc |K.coeff t.1.1 j l| * |K.coeff t.1.2 t.2 j| * ‖x t.1.1 * (y t.1.2 * z t.2)‖ * w l
            ≤ (|K.coeff t.1.1 j l| * w l) * |K.coeff t.1.2 t.2 j| *
                (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖) := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hxyz_le
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
                (PositiveWeight.nonneg_apply (w := w) l)
          _ ≤ (w t.1.1 * w j) * |K.coeff t.1.2 t.2 j| *
                (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (K.abs_coeff_mul_weight_le t.1.1 j l) (abs_nonneg _))
                (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
          _ = (|K.coeff t.1.2 t.2 j| * w j) *
                (w t.1.1 * (‖x t.1.1‖ * ‖y t.1.2‖ * ‖z t.2‖)) := by ring
      refine hstep.trans ?_
      rw [tsum_mul_right]
      exact (mul_le_mul_of_nonneg_right (K.tsum_abs_mul_weight_le t.1.2 t.2)
        (mul_nonneg (PositiveWeight.nonneg_apply (w := w) _)
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))).trans_eq
        (by ring)
  exact ((Equiv.prodComm ι ((ι × ι) × ι)).summable_iff.mpr hR_swap).of_norm

private lemma kconv_assoc_lhs (x y z : WeightedKernelConv K A) (l : ι) :
    (∑' k : ι, ∑' p : ι, K.coeff k p l •
        ((∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)) * z p)) =
      ∑' t : (ι × ι) × ι,
        (∑ᶠ j : ι, K.coeff t.1.1 j l * K.coeff t.1.2 t.2 j) •
          (x t.1.1 * (y t.1.2 * z t.2)) := by
  have hL := kconv_lhs_summable x y z l
  let eL : (ι × (ι × ι)) ≃ ((ι × ι) × ι) := Equiv.prodComm ι (ι × ι)
  let fL : ι → ((ι × ι) × ι) → A := fun k t ↦
    (K.coeff t.1.1 t.1.2 k * K.coeff k t.2 l) • ((x t.1.1 * y t.1.2) * z t.2)
  have hL_unc : Summable (Function.uncurry fL) := hL
  have hstep1 : ∀ k : ι, (∑' p : ι, K.coeff k p l •
        ((∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)) * z p)) =
      ∑' t : (ι × ι) × ι, fL k t := fun k ↦ by
    have hk_swap : Summable (fun q : ι × (ι × ι) ↦
        (K.coeff q.2.1 q.2.2 k * K.coeff k q.1 l) • ((x q.2.1 * y q.2.2) * z q.1)) :=
      eL.summable_iff.mpr (hL.prod_factor k)
    have hp_eq : ∀ p : ι, K.coeff k p l •
          ((∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)) * z p) =
        ∑' mn : ι × ι, (K.coeff mn.1 mn.2 k * K.coeff k p l) •
          ((x mn.1 * y mn.2) * z p) := fun p ↦ by
      have hxyk_n := kconv_pair_norm_summable x y k
      have hxyk := hxyk_n.of_norm
      have hxyk_z : Summable (fun mn : ι × ι ↦
          (K.coeff mn.1 mn.2 k • (x mn.1 * y mn.2)) * z p) :=
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_mul_le _ _)
          (hxyk_n.mul_right ‖z p‖)).of_norm
      rw [← hxyk.tsum_prod, ← hxyk.tsum_mul_right (z p), ← hxyk_z.tsum_const_smul (K.coeff k p l)]
      exact tsum_congr fun mn ↦ by
        rw [smul_mul_assoc, ← mul_smul, mul_comm (K.coeff k p l)]
    simp_rw [hp_eq]
    rw [← hk_swap.tsum_prod]
    exact eL.tsum_eq (fL k)
  calc (∑' k : ι, ∑' p : ι, K.coeff k p l •
          ((∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)) * z p))
      = ∑' k : ι, ∑' t : (ι × ι) × ι, fL k t := tsum_congr hstep1
    _ = ∑' t : (ι × ι) × ι, ∑' k : ι, fL k t := hL_unc.tsum_comm.symm
    _ = ∑' t : (ι × ι) × ι,
          (∑ᶠ j : ι, K.coeff t.1.1 j l * K.coeff t.1.2 t.2 j) •
            (x t.1.1 * (y t.1.2 * z t.2)) := by
        refine tsum_congr fun t ↦ ?_
        have hsuppL : (support fun k : ι ↦ K.coeff t.1.1 t.1.2 k * K.coeff k t.2 l).Finite :=
          (K.support_finite t.1.1 t.1.2).subset fun _ hk ↦ left_ne_zero_of_mul hk
        dsimp only [fL]
        rw [tsum_smul_eq_finsum_smul hsuppL, K.coeff_assoc, mul_assoc]

private lemma kconv_assoc_rhs (x y z : WeightedKernelConv K A) (l : ι) :
    (∑' m : ι, ∑' j : ι, K.coeff m j l •
        (x m * ∑' n : ι, ∑' p : ι, K.coeff n p j • (y n * z p))) =
      ∑' t : (ι × ι) × ι,
        (∑ᶠ j : ι, K.coeff t.1.1 j l * K.coeff t.1.2 t.2 j) •
          (x t.1.1 * (y t.1.2 * z t.2)) := by
  have hR := kconv_rhs_summable x y z l
  let eR : (ι × (ι × (ι × ι))) ≃ (ι × ((ι × ι) × ι)) :=
    { toFun := fun ⟨m, j, n, p⟩ ↦ (j, ((m, n), p))
      invFun := fun ⟨j, ⟨m, n⟩, p⟩ ↦ (m, (j, (n, p)))
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl }
  let fR : ι → ((ι × ι) × ι) → A := fun j t ↦
    (K.coeff t.1.1 j l * K.coeff t.1.2 t.2 j) • (x t.1.1 * (y t.1.2 * z t.2))
  have hR_unc : Summable (Function.uncurry fR) := hR
  have hmj_eq : ∀ (m j : ι), K.coeff m j l •
        (x m * ∑' n : ι, ∑' p : ι, K.coeff n p j • (y n * z p)) =
      ∑' np : ι × ι, (K.coeff m j l * K.coeff np.1 np.2 j) •
        (x m * (y np.1 * z np.2)) := fun m j ↦ by
    have hyzj_n := kconv_pair_norm_summable y z j
    have hyzj := hyzj_n.of_norm
    have hx_yzj : Summable (fun np : ι × ι ↦
        x m * (K.coeff np.1 np.2 j • (y np.1 * z np.2))) :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_mul_le _ _)
        (hyzj_n.mul_left ‖x m‖)).of_norm
    rw [← hyzj.tsum_prod, ← hyzj.tsum_mul_left (x m), ← hx_yzj.tsum_const_smul (K.coeff m j l)]
    exact tsum_congr fun np ↦ by rw [mul_smul_comm, ← mul_smul]
  have hR' : Summable (fun r : ι × (ι × (ι × ι)) ↦
      (K.coeff r.1 r.2.1 l * K.coeff r.2.2.1 r.2.2.2 r.2.1) •
        (x r.1 * (y r.2.2.1 * z r.2.2.2))) := eR.summable_iff.mpr hR
  calc (∑' m : ι, ∑' j : ι, K.coeff m j l •
          (x m * ∑' n : ι, ∑' p : ι, K.coeff n p j • (y n * z p)))
      = ∑' m : ι, ∑' j : ι, ∑' np : ι × ι, (K.coeff m j l * K.coeff np.1 np.2 j) •
          (x m * (y np.1 * z np.2)) :=
        tsum_congr fun m ↦ tsum_congr fun j ↦ hmj_eq m j
    _ = ∑' m : ι, ∑' jnp : ι × (ι × ι), (K.coeff m jnp.1 l * K.coeff jnp.2.1 jnp.2.2 jnp.1) •
          (x m * (y jnp.2.1 * z jnp.2.2)) :=
        tsum_congr fun m ↦ (hR'.prod_factor m).tsum_prod.symm
    _ = ∑' r : ι × (ι × (ι × ι)), (K.coeff r.1 r.2.1 l * K.coeff r.2.2.1 r.2.2.2 r.2.1) •
          (x r.1 * (y r.2.2.1 * z r.2.2.2)) := hR'.tsum_prod.symm
    _ = ∑' q : ι × ((ι × ι) × ι), fR q.1 q.2 := eR.tsum_eq (fun q ↦ fR q.1 q.2)
    _ = ∑' j : ι, ∑' t : (ι × ι) × ι, fR j t := hR_unc.tsum_prod
    _ = ∑' t : (ι × ι) × ι, ∑' j : ι, fR j t := hR_unc.tsum_comm.symm
    _ = ∑' t : (ι × ι) × ι,
          (∑ᶠ j : ι, K.coeff t.1.1 j l * K.coeff t.1.2 t.2 j) •
            (x t.1.1 * (y t.1.2 * z t.2)) := by
        refine tsum_congr fun t ↦ ?_
        have hsuppR : (support fun j : ι ↦ K.coeff t.1.1 j l * K.coeff t.1.2 t.2 j).Finite :=
          (K.support_finite t.1.2 t.2).subset fun _ hj ↦ right_ne_zero_of_mul hj
        exact tsum_smul_eq_finsum_smul hsuppR _

private lemma kconv_assoc (x y z : WeightedKernelConv K A) (l : ι) :
    (∑' k : ι, ∑' p : ι, K.coeff k p l •
        ((∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)) * z p)) =
      ∑' m : ι, ∑' j : ι, K.coeff m j l •
        (x m * ∑' n : ι, ∑' p : ι, K.coeff n p j • (y n * z p)) :=
  (kconv_assoc_lhs x y z l).trans (kconv_assoc_rhs x y z l).symm

instance instNormedRing : NormedRing (WeightedKernelConv K A) where
  mul x y := ⟨⟨fun k ↦ ∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n),
    by exact (kconv_outer_summable x y).1⟩⟩
  one := single K K.zeroIdx 1
  mul_assoc x y z := by exact ext fun l ↦ kconv_assoc x y z l
  one_mul x := ext fun k ↦ by
    change (∑' m : ι, ∑' n : ι, K.coeff m n k • (single K K.zeroIdx (1 : A) m * x n)) = x k
    rw [tsum_eq_single K.zeroIdx]
    · rw [single_apply_self, tsum_eq_single k]
      · simp [K.coeff_zero_left_self]
      · intro n hn; simp [K.coeff_zero_left_of_ne hn]
    · intro m hm; simp [hm]
  mul_one x := ext fun k ↦ by
    change (∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * single K K.zeroIdx (1 : A) n)) = x k
    have hinner : ∀ m : ι,
        (∑' n : ι, K.coeff m n k • (x m * single K K.zeroIdx (1 : A) n)) =
          K.coeff m K.zeroIdx k • x m := fun m ↦ by
      rw [tsum_eq_single K.zeroIdx]
      · simp
      · intro n hn; simp [hn]
    simp_rw [hinner]
    rw [tsum_eq_single k]
    · simp
    · intro m hm; simp [K.coeff_zero_right_of_ne hm]
  left_distrib x y z := ext fun k ↦ by
    have hxyz := (kconv_pair_norm_summable x (y + z) k).of_norm
    have hxy := (kconv_pair_norm_summable x y k).of_norm
    have hxz := (kconv_pair_norm_summable x z k).of_norm
    change (∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * (y + z) n)) =
      (∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n)) +
        ∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * z n)
    rw [← hxyz.tsum_prod, ← hxy.tsum_prod, ← hxz.tsum_prod, ← hxy.tsum_add hxz]
    exact tsum_congr fun p ↦ by simp [mul_add, smul_add]
  right_distrib x y z := ext fun k ↦ by
    have hxyz := (kconv_pair_norm_summable (x + y) z k).of_norm
    have hxz := (kconv_pair_norm_summable x z k).of_norm
    have hyz := (kconv_pair_norm_summable y z k).of_norm
    change (∑' m : ι, ∑' n : ι, K.coeff m n k • ((x + y) m * z n)) =
      (∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * z n)) +
        ∑' m : ι, ∑' n : ι, K.coeff m n k • (y m * z n)
    rw [← hxyz.tsum_prod, ← hxz.tsum_prod, ← hyz.tsum_prod, ← hxz.tsum_add hyz]
    exact tsum_congr fun p ↦ by simp [add_mul, smul_add]
  zero_mul x := ext fun k ↦ by
    change (∑' m : ι, ∑' n : ι, K.coeff m n k • ((0 : A) * x n)) = 0; simp
  mul_zero x := ext fun k ↦ by
    change (∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * (0 : A))) = 0; simp
  dist_eq _ _ := rfl
  norm_mul_le x y := by exact (kconv_outer_summable x y).2

@[simp, grind =] theorem mul_apply (x y : WeightedKernelConv K A) (k : ι) :
    (x * y) k = ∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n) := by rfl

theorem one_def : (1 : WeightedKernelConv K A) = single K K.zeroIdx 1 := by rfl

@[simp, grind =] theorem one_apply_zeroIdx : (1 : WeightedKernelConv K A) K.zeroIdx = 1 :=
  single_apply_self K K.zeroIdx 1

@[simp, grind =] theorem one_apply_of_ne {i : ι} (hi : i ≠ K.zeroIdx) :
    (1 : WeightedKernelConv K A) i = 0 := single_apply_of_ne K 1 hi

@[grind =] theorem single_mul_single_apply (m n : ι) (a b : A) (k : ι) :
    (single K m a * single K n b) k = K.coeff m n k • (a * b) := by
  rw [mul_apply, tsum_eq_single m]
  · rw [single_apply_self, tsum_eq_single n]
    · simp
    · intro j hj; simp [hj]
  · intro i hi; simp [hi]

@[simp, grind =] theorem single_zeroIdx_mul_single (n : ι) (a b : A) :
    single K K.zeroIdx a * single K n b = single K n (a * b) := by
  ext k
  rw [single_mul_single_apply]
  by_cases hnk : n = k
  · subst hnk; simp [K.coeff_zero_left_self]
  · simp [K.coeff_zero_left_of_ne hnk, Ne.symm hnk]

@[simp, grind =] theorem single_mul_single_zeroIdx (m : ι) (a b : A) :
    single K m a * single K K.zeroIdx b = single K m (a * b) := by
  ext k
  rw [single_mul_single_apply]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [K.coeff_zero_right_of_ne hmk, Ne.symm hmk]

instance instNormOneClass [NormOneClass A] : NormOneClass (WeightedKernelConv K A) where
  norm_one := by rw [one_def, norm_single, norm_one, K.weight_zero, mul_one]

instance instNormedCommRing {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] : NormedCommRing (WeightedKernelConv K B) where
  mul_comm x y := ext fun k ↦ by
    have hxy := (kconv_pair_norm_summable x y k).of_norm
    have hyx := (kconv_pair_norm_summable y x k).of_norm
    rw [mul_apply, mul_apply, ← hxy.tsum_prod, ← hyx.tsum_prod, ← (Equiv.prodComm ι ι).tsum_eq]
    exact tsum_congr fun p ↦ by simp [K.coeff_symm, mul_comm]

instance instNormedAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] [SMulCommClass ℝ 𝕜 A] :
    NormedAlgebra 𝕜 (WeightedKernelConv K A) :=
  { Algebra.ofModule
      (fun c x y ↦ ext fun k ↦ by
        have hxy := (kconv_pair_norm_summable x y k).of_norm
        have hcxy := (kconv_pair_norm_summable (c • x) y k).of_norm
        rw [coe_smul, Pi.smul_apply, mul_apply, mul_apply, ← hxy.tsum_prod, ← hcxy.tsum_prod,
          ← hxy.tsum_const_smul c]
        exact tsum_congr fun p ↦ by
          change K.coeff p.1 p.2 k • (c • x p.1 * y p.2) = c • (K.coeff p.1 p.2 k • (x p.1 * y p.2))
          rw [smul_mul_assoc, smul_comm (K.coeff p.1 p.2 k) c])
      (fun c x y ↦ ext fun k ↦ by
        have hxy := (kconv_pair_norm_summable x y k).of_norm
        have hxcy := (kconv_pair_norm_summable x (c • y) k).of_norm
        rw [coe_smul, Pi.smul_apply, mul_apply, mul_apply, ← hxy.tsum_prod, ← hxcy.tsum_prod,
          ← hxy.tsum_const_smul c]
        exact tsum_congr fun p ↦ by
          change K.coeff p.1 p.2 k • (x p.1 * c • y p.2) = c • (K.coeff p.1 p.2 k • (x p.1 * y p.2))
          rw [mul_smul_comm, smul_comm (K.coeff p.1 p.2 k) c]) with
    norm_smul_le := norm_smul_le }

/-- Isometric `𝕜`-algebra embedding `a ↦ single K K.zeroIdx a` of constants into
`WeightedKernelConv K A`. -/
def ofScalar {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] [SMulCommClass ℝ 𝕜 A] :
    A →ₐ[𝕜] WeightedKernelConv K A where
  toFun a := single K K.zeroIdx a
  map_one' := rfl
  map_mul' a b := (single_zeroIdx_mul_single (K := K) K.zeroIdx a b).symm
  map_zero' := ext fun i ↦ by by_cases h : i = K.zeroIdx <;> simp [single, h]
  map_add' a b := ext fun i ↦ by by_cases h : i = K.zeroIdx <;> simp [single, h]
  commutes' r := ext fun i ↦ by
    change single K K.zeroIdx (algebraMap 𝕜 A r) i = (r • (1 : WeightedKernelConv K A)) i
    rw [Algebra.algebraMap_eq_smul_one, one_def]
    by_cases h : i = K.zeroIdx <;> simp [single, h]

@[simp, grind =] theorem ofScalar_apply {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] (a : A) :
    (ofScalar (𝕜 := 𝕜) a : WeightedKernelConv K A) = single K K.zeroIdx a := by rfl

@[grind =] theorem norm_ofScalar {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] (a : A) :
    ‖(ofScalar (𝕜 := 𝕜) a : WeightedKernelConv K A)‖ = ‖a‖ := by
  rw [ofScalar_apply, norm_single, K.weight_zero, mul_one]

end KernelAlgebra

section Evaluation

private lemma eval_term_norm_summable {ι : Type*} {w : ι → ℝ} {K : LinearizationKernel ι w}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ι → ℝ}
    (hbound : ∀ i : ι, |φ i| ≤ w i) (x : WeightedKernelConv K E) :
    Summable (fun i : ι ↦ ‖φ i • x i‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (hbound i) (norm_nonneg _))
    x.toLp.summable'

private lemma eval_term_norm_tsum_le {ι : Type*} {w : ι → ℝ} [PositiveWeight w]
    {K : LinearizationKernel ι w} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ι → ℝ} (hbound : ∀ i : ι, |φ i| ≤ w i) (x : WeightedKernelConv K E) :
    ‖∑' i : ι, φ i • x i‖ ≤ ‖x‖ :=
  (norm_tsum_le_tsum_norm (eval_term_norm_summable hbound x)).trans <|
    (eval_term_norm_summable hbound x).tsum_le_tsum
      (fun i ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left (hbound i) (norm_nonneg _))
      x.toLp.summable'

/-- Contractive continuous `𝕜`-linear evaluation map `x ↦ ∑' i : ι, φ i • x i` on
`WeightedKernelConv K E` associated with any mode sequence `φ : ι → ℝ` satisfying
`∀ i, |φ i| ≤ w i`. -/
def evalCLM {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} {w : ι → ℝ} [PositiveWeight w]
    {K : LinearizationKernel ι w} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [CompleteSpace E]
    (φ : ι → ℝ) (hbound : ∀ i : ι, |φ i| ≤ w i) :
    WeightedKernelConv K E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' i : ι, φ i • x i
      map_add' := fun x y ↦ by
        simp only [coe_add, Pi.add_apply, smul_add]
        exact (eval_term_norm_summable hbound x).of_norm.tsum_add
          (eval_term_norm_summable hbound y).of_norm
      map_smul' := fun c x ↦ by
        simp only [coe_smul, Pi.smul_apply, RingHom.id_apply]
        simp_rw [smul_comm (φ _) c]
        exact (eval_term_norm_summable hbound x).of_norm.tsum_const_smul c }
    1 fun x ↦ by rw [one_mul]; exact eval_term_norm_tsum_le hbound x

@[simp, grind =] theorem evalCLM_apply {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} {w : ι → ℝ}
    [PositiveWeight w] {K : LinearizationKernel ι w} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [CompleteSpace E]
    (φ : ι → ℝ) (hbound : ∀ i : ι, |φ i| ≤ w i) (x : WeightedKernelConv K E) :
    evalCLM (𝕜 := 𝕜) φ hbound x = ∑' i : ι, φ i • x i := by rfl

theorem norm_evalCLM_apply_le {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} {w : ι → ℝ}
    [PositiveWeight w] {K : LinearizationKernel ι w} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [CompleteSpace E]
    (φ : ι → ℝ) (hbound : ∀ i : ι, |φ i| ≤ w i) (x : WeightedKernelConv K E) :
    ‖evalCLM (𝕜 := 𝕜) φ hbound x‖ ≤ ‖x‖ := by
  exact eval_term_norm_tsum_le hbound x

theorem norm_evalCLM_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} {w : ι → ℝ}
    [PositiveWeight w] {K : LinearizationKernel ι w} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [CompleteSpace E]
    (φ : ι → ℝ) (hbound : ∀ i : ι, |φ i| ≤ w i) :
    ‖evalCLM (𝕜 := 𝕜) (K := K) (E := E) φ hbound‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[grind =] theorem evalCLM_single {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} {w : ι → ℝ}
    [PositiveWeight w] {K : LinearizationKernel ι w} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [CompleteSpace E]
    (φ : ι → ℝ) (hbound : ∀ i : ι, |φ i| ≤ w i) (i : ι) (a : E) :
    evalCLM (𝕜 := 𝕜) φ hbound (single K i a) = φ i • a := by
  rw [evalCLM_apply, tsum_eq_single i]
  · simp
  · intro j hj; simp [hj]

section AlgebraEval

variable {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} {w : ι → ℝ} [PositiveWeight w]
  {K : LinearizationKernel ι w} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAlgebra 𝕜 A] [SMulCommClass ℝ 𝕜 A] [CompleteSpace A]

@[grind =] theorem evalCLM_ofScalar (φ : ι → ℝ) (hbound : ∀ i : ι, |φ i| ≤ w i) (a : A) :
    evalCLM (𝕜 := 𝕜) (K := K) φ hbound (ofScalar (𝕜 := 𝕜) a) = φ K.zeroIdx • a :=
  evalCLM_single φ hbound K.zeroIdx a

/-- If `φ K.zeroIdx = 1`, `evalCLM` sends the convolution identity `1` to `1 : A`. -/
theorem evalCLM_one {φ : ι → ℝ} (hbound : ∀ i : ι, |φ i| ≤ w i) (hzero : φ K.zeroIdx = 1) :
    evalCLM (𝕜 := 𝕜) (K := K) (E := A) φ hbound 1 = 1 := by
  rw [one_def, evalCLM_single, hzero, one_smul]

/-- Multiplicativity of `evalCLM`: whenever `φ` satisfies the linearization identity
`∀ m n, φ m * φ n = ∑ᶠ k, K.coeff m n k * φ k`, `evalCLM` intertwines the generalized convolution
product on `WeightedKernelConv K A` with multiplication in `A`. -/
theorem evalCLM_mul {φ : ι → ℝ} (hbound : ∀ i : ι, |φ i| ≤ w i)
    (hmul : ∀ m n : ι, φ m * φ n = ∑ᶠ k : ι, K.coeff m n k * φ k)
    (x y : WeightedKernelConv K A) :
    evalCLM (𝕜 := 𝕜) φ hbound (x * y) =
      evalCLM (𝕜 := 𝕜) φ hbound x * evalCLM (𝕜 := 𝕜) φ hbound y := by
  have hprod := x.toLp.summable'.mul_of_nonneg y.toLp.summable'
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) i))
    (fun j ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w) j))
  have hjoint_swap : Summable (fun r : (ι × ι) × ι ↦
      ‖(K.coeff r.1.1 r.1.2 r.2 * φ r.2) • (x r.1.1 * y r.1.2)‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun p ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := (K.support_finite p.1 p.2).toFinset) fun k hk ↦ ?_
      have h0 : K.coeff p.1 p.2 k = 0 := by
        by_contra hne; exact hk ((K.support_finite p.1 p.2).mem_toFinset.mpr hne)
      simp [h0]
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        hprod
      have hdom : Summable (fun k : ι ↦ (|K.coeff p.1 p.2 k| * w k) * (‖x p.1‖ * ‖y p.2‖)) :=
        (K.summable_abs_mul_weight p.1 p.2).mul_right _
      have hle1 : (∑' k : ι, ‖(K.coeff p.1 p.2 k * φ k) • (x p.1 * y p.2)‖) ≤
          ∑' k : ι, (|K.coeff p.1 p.2 k| * w k) * (‖x p.1‖ * ‖y p.2‖) := by
        refine (summable_of_ne_finset_zero (s := (K.support_finite p.1 p.2).toFinset)
          fun k hk ↦ by
            have h0 : K.coeff p.1 p.2 k = 0 := by
              by_contra hne; exact hk ((K.support_finite p.1 p.2).mem_toFinset.mpr hne)
            simp [h0]).tsum_le_tsum (fun k ↦ ?_) hdom
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound k) (abs_nonneg _))
          (norm_mul_le _ _) (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (PositiveWeight.nonneg_apply (w := w) k))
      refine hle1.trans ?_
      rw [tsum_mul_right]
      exact (mul_le_mul_of_nonneg_right (K.tsum_abs_mul_weight_le p.1 p.2)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  have hjoint := ((Equiv.prodComm ι (ι × ι)).summable_iff.mpr hjoint_swap).of_norm
  have hjoint' : Summable (fun q : (ι × ι) × ι ↦
      (K.coeff q.1.1 q.1.2 q.2 * φ q.2) • (x q.1.1 * y q.1.2)) := hjoint_swap.of_norm
  calc evalCLM (𝕜 := 𝕜) φ hbound (x * y)
      = ∑' k : ι, φ k • ∑' m : ι, ∑' n : ι, K.coeff m n k • (x m * y n) := rfl
    _ = ∑' k : ι, ∑' p : ι × ι, (K.coeff p.1 p.2 k * φ k) • (x p.1 * y p.2) := by
        refine tsum_congr fun k ↦ ?_
        have hxyk := (kconv_pair_norm_summable x y k).of_norm
        rw [← hxyk.tsum_prod, ← hxyk.tsum_const_smul (φ k)]
        exact tsum_congr fun p ↦ by rw [← mul_smul, mul_comm (φ k)]
    _ = ∑' q : ι × (ι × ι), (K.coeff q.2.1 q.2.2 q.1 * φ q.1) • (x q.2.1 * y q.2.2) :=
        hjoint.tsum_prod.symm
    _ = ∑' q : (ι × ι) × ι, (K.coeff q.1.1 q.1.2 q.2 * φ q.2) • (x q.1.1 * y q.1.2) :=
        (Equiv.prodComm ι (ι × ι)).tsum_eq (fun q : (ι × ι) × ι ↦
          (K.coeff q.1.1 q.1.2 q.2 * φ q.2) • (x q.1.1 * y q.1.2))
    _ = ∑' p : ι × ι, ∑' k : ι, (K.coeff p.1 p.2 k * φ k) • (x p.1 * y p.2) := hjoint'.tsum_prod
    _ = ∑' p : ι × ι, (φ p.1 • x p.1) * (φ p.2 • y p.2) := by
        refine tsum_congr fun p ↦ ?_
        have hsupp : (support fun k : ι ↦ K.coeff p.1 p.2 k * φ k).Finite :=
          (K.support_finite p.1 p.2).subset fun _ hk ↦ left_ne_zero_of_mul hk
        rw [tsum_smul_eq_finsum_smul hsupp, ← hmul p.1 p.2, mul_smul, smul_mul_assoc,
          mul_smul_comm]
    _ = evalCLM (𝕜 := 𝕜) φ hbound x * evalCLM (𝕜 := 𝕜) φ hbound y :=
        (tsum_mul_tsum_of_summable_norm (eval_term_norm_summable hbound x)
          (eval_term_norm_summable hbound y)).symm

/-- `𝕜`-algebra homomorphism `WeightedKernelConv K A →ₐ[𝕜] A` induced by a weight-bounded
multiplicative mode evaluation sequence `φ : ι → ℝ`. -/
def evalAlgHom (φ : ι → ℝ) (hbound : ∀ i : ι, |φ i| ≤ w i) (hzero : φ K.zeroIdx = 1)
    (hmul : ∀ m n : ι, φ m * φ n = ∑ᶠ k : ι, K.coeff m n k * φ k) :
    WeightedKernelConv K A →ₐ[𝕜] A where
  toFun := evalCLM (𝕜 := 𝕜) φ hbound
  map_one' := evalCLM_one hbound hzero
  map_mul' := evalCLM_mul hbound hmul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, evalCLM_one hbound hzero,
      ← Algebra.algebraMap_eq_smul_one]

@[simp, grind =] theorem evalAlgHom_apply (φ : ι → ℝ) (hbound : ∀ i : ι, |φ i| ≤ w i)
    (hzero : φ K.zeroIdx = 1) (hmul : ∀ m n : ι, φ m * φ n = ∑ᶠ k : ι, K.coeff m n k * φ k)
    (x : WeightedKernelConv K A) :
    (evalAlgHom φ hbound hzero hmul : WeightedKernelConv K A →ₐ[𝕜] A) x =
      evalCLM (𝕜 := 𝕜) φ hbound x := by rfl

end AlgebraEval

/-- Non-vacuity witness for `evalAlgHom`: for `1 ≤ η` and `|t| ≤ η`, monomial evaluation
`n ↦ t ^ n` defines a contractive `ℝ`-algebra homomorphism on the Cauchy convolution algebra
`WeightedKernelConv (LinearizationKernel.ofAddCommMonoid (fun n : ℕ ↦ η ^ n)) ℝ`. -/
theorem evalCLM_monomial_mul {η t : ℝ} (hη : 1 ≤ η) (ht : |t| ≤ η) :
    let w : ℕ → ℝ := fun n ↦ η ^ n
    let _ : SubmultAddWeight w := SubmultAddWeight.of_geometric hη
    let K := LinearizationKernel.ofAddCommMonoid w
    have hbound : ∀ n : ℕ, |t ^ n| ≤ w n := fun n ↦ by
      simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg t) ht n
    ∀ x y : WeightedKernelConv K ℝ,
      evalCLM (𝕜 := ℝ) (fun n ↦ t ^ n) hbound (x * y) =
        evalCLM (𝕜 := ℝ) (fun n ↦ t ^ n) hbound x *
          evalCLM (𝕜 := ℝ) (fun n ↦ t ^ n) hbound y := by
  let w : ℕ → ℝ := fun n ↦ η ^ n
  let _ : SubmultAddWeight w := SubmultAddWeight.of_geometric hη
  let K := LinearizationKernel.ofAddCommMonoid w
  have hbound : ∀ n : ℕ, |t ^ n| ≤ w n := fun n ↦ by
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg t) ht n
  refine evalCLM_mul hbound fun m n ↦ ?_
  rw [finsum_eq_single _ (m + n)]
  · simp [LinearizationKernel.coeff_ofAddCommMonoid, pow_add]
  · intro k hk
    simp [LinearizationKernel.coeff_ofAddCommMonoid, Ne.symm hk]

end Evaluation

end WeightedKernelConv

/-- Sharpness witness for the growth bound `|φ i| ≤ w i` in `WeightedKernelConv.evalCLM`: for the
unit weight `w ≡ 1` on `ℕ`, the sequence `u n = (1 / 2) ^ (n + 2)` belongs to
`WeightedLpOne (fun _ : ℕ ↦ 1) ℝ`, whereas evaluating against the unbounded mode powers
`φ n = 2 ^ n` (which still satisfy `φ 0 = 1` and `φ m * φ n = φ (m + n)`) diverges. -/
theorem not_summable_eval_unbounded_geometric :
    Summable (fun n : ℕ ↦ ‖((1 / 2 : ℝ) ^ (n + 2))‖ * (1 : ℝ)) ∧
      ¬ Summable (fun n : ℕ ↦ (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ (n + 2))) := by
  refine ⟨?_, ?_⟩
  · have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (hgeom.mul_right ((1 / 2 : ℝ) ^ 2)).congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg (by norm_num) _), mul_one, pow_add]
  · have hconst : (fun n : ℕ ↦ (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ (n + 2))) = fun _ : ℕ ↦ (1 / 4 : ℝ) :=
      funext fun n ↦ by
        rw [pow_add, ← mul_assoc, ← mul_pow]
        norm_num
    rw [hconst]
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    exact absurd (tendsto_nhds_unique h0 tendsto_const_nhds) (by norm_num)

end BanachAlgebra

end
