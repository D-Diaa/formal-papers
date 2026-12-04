/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSympLie
public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.ThorneAdequacy
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.TorusGeneration

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootGeneration

/-!
# Symplectic Big-Image Adequacy for $\mathrm{GSp}_4(\mathbb{F}_\ell)$ at Primes $\ell \ge 11$

Develops the canonical Dickson--Guralnick--Thorne big-image adequacy theory for regular-weight
odd-similitude $\mathrm{GSp}_4(\mathbb{F}_\ell)$ and $\mathrm{Sp}_4(\mathbb{F}_\ell)$ at primes
$\ell \ge 11$ on top of `SiegelSympLie`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Adjoint Module and Vanishing of $H^0(\mathrm{Sp}_4(k), \mathfrak{sp}_4(k))$**: equips
   `gsp4BigImgSp4Lie k` with the adjoint $H$-action `Gsp4BigImgSp4LieMod k H`, defines the
   fixed-point submodule `gsp4BigImgSp4LieFixed H`, and proves
   $H^0(H, \mathfrak{sp}_4(k)) = 0$ for every subgroup $H \ge \mathrm{Sp}_4(k)$ over fields with
   `(2 : k) ≠ 0` possessing a regular semisimple diagonal symplectic torus element.
2. **Regular Semisimple Spanning, Spectral Projectors, and Thorne Adequacy**: proves that split
   regular semisimple elements of $\mathrm{Sp}_4(k)$ span all of $M_4(k)$ whenever `2, 3, 5, 7 ≠ 0`
   (in particular for every field of characteristic $\ell \ge 11$), deduces spanning of $M_4(k)$
   and $\mathfrak{sp}_4(k)$ by spectral projectors, proves $H^1(\mathrm{Sp}_4(k), k) = 0$ via
   perfection of $\mathrm{Sp}_4(k)$ and $H^1(H, k) = 0$ for all $\mathrm{Sp}_4(k) \le H \le
   \mathrm{GSp}_4(k)$ over finite fields, establishes `Gsp4BigImgIsSymplecticThorneAdequate`,
   and deduces irreducibility on $k^4$, scalar centralizer, Schlessinger $(H_4)$, and Thorne
   spectral projector avoidance on $\mathfrak{sp}_4(k)$.
3. **Ground Realizations and Sharpness**: zero-hypothesis realizations at $\ell = 11$ (eigenvalues
   `{2, 3, 6, 4}`) and $\ell = 19$ (`{2, 3, 10, 13}`), paired with sharpness at $\ell = 2$
   (trace-pairing degeneracy), $\ell = 3$ (`|𝔽_3ˣ| = 2 < 4`), and $\ell = 5$ (no split regular
   semisimple diagonal symplectic torus in $\mathrm{Sp}_4(\mathbb{F}_5)$).

## References

* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner, 1901.
* R. M. Guralnick, F. Herzig, and R. Taylor, Appendix A to J. Thorne, *On the automorphy of
  $l$-adic Galois representations with small residual image*, J. Inst. Math. Jussieu **11**
  (2012), no. 4, 855--920.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855--920.
* A. Genestier and J. Tilouine, *Systèmes de Taylor--Wiles pour $\mathrm{GSp}_4$*, Astérisque
  **302** (2005), 177--290.
* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ.
  **16**, Springer, 1989, pp. 385--437.
-/

public section

open Matrix
open NumberTheory.ModularityLifting
open scoped BigOperators Matrix commutatorElement

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Adjoint $\mathfrak{sp}_4$-Module and $H^0(\mathrm{Sp}_4, \mathfrak{sp}_4) = 0$ -/

section AdjointInvariants

/-- Wrapper equipping `gsp4BigImgSp4Lie k` with the adjoint conjugation $H$-module structure for
any subgroup `H ≤ gsp4BigImgGsp4Subgroup k`. -/
@[ext]
structure Gsp4BigImgSp4LieMod (k : Type*) [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)) where
  /-- Underlying matrix in the $10$-dimensional symplectic Lie algebra $\mathfrak{sp}_4(k)$. -/
  val : gsp4BigImgSp4Lie k

namespace Gsp4BigImgSp4LieMod

instance instAddCommGroup (k : Type*) [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)) :
    AddCommGroup (Gsp4BigImgSp4LieMod k H) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc _ _ _ := Gsp4BigImgSp4LieMod.ext (add_assoc _ _ _)
  zero_add _ := Gsp4BigImgSp4LieMod.ext (zero_add _)
  add_zero _ := Gsp4BigImgSp4LieMod.ext (add_zero _)
  nsmul_zero _ := Gsp4BigImgSp4LieMod.ext (zero_smul ℕ _)
  nsmul_succ _ _ := Gsp4BigImgSp4LieMod.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := Gsp4BigImgSp4LieMod.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := Gsp4BigImgSp4LieMod.ext (zero_zsmul _)
  zsmul_succ' _ _ := Gsp4BigImgSp4LieMod.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Gsp4BigImgSp4LieMod.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Gsp4BigImgSp4LieMod.ext (neg_add_cancel _)
  add_comm _ _ := Gsp4BigImgSp4LieMod.ext (add_comm _ _)

instance instModule (k : Type*) [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)) :
    Module k (Gsp4BigImgSp4LieMod k H) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := Gsp4BigImgSp4LieMod.ext (one_smul k _)
  mul_smul _ _ _ := Gsp4BigImgSp4LieMod.ext (mul_smul _ _ _)
  smul_zero _ := Gsp4BigImgSp4LieMod.ext (smul_zero _)
  smul_add _ _ _ := Gsp4BigImgSp4LieMod.ext (smul_add _ _ _)
  add_smul _ _ _ := Gsp4BigImgSp4LieMod.ext (add_smul _ _ _)
  zero_smul _ := Gsp4BigImgSp4LieMod.ext (zero_smul k _)

/-- Adjoint conjugation `DistribMulAction` of `H ≤ GSp_4(k)` on `Gsp4BigImgSp4LieMod k H`. -/
@[expose, instance_reducible]
def instDistribMulActionOfLe {k : Type*} [Field k]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)}
    (hH : H ≤ gsp4BigImgGsp4Subgroup k) :
    DistribMulAction H (Gsp4BigImgSp4LieMod k H) where
  smul g x := ⟨⟨g.1.1 * x.val.1 * (g.1⁻¹).1,
    gsp4BigImg_conj_mem_sp4Lie ⟨g.1, hH g.2⟩ x.val.2⟩⟩
  one_smul x := Gsp4BigImgSp4LieMod.ext <| Subtype.ext <| by
    change (1 : Matrix (Fin 4) (Fin 4) k) * x.val.1 * 1 = x.val.1
    rw [Matrix.one_mul, Matrix.mul_one]
  mul_smul g₁ g₂ x := Gsp4BigImgSp4LieMod.ext <| Subtype.ext <| by
    change (g₁.1.1 * g₂.1.1) * x.val.1 * ((g₂.1⁻¹).1 * (g₁.1⁻¹).1) =
      g₁.1.1 * (g₂.1.1 * x.val.1 * (g₂.1⁻¹).1) * (g₁.1⁻¹).1
    simp only [Matrix.mul_assoc]
  smul_zero g := Gsp4BigImgSp4LieMod.ext <| Subtype.ext <| by
    change g.1.1 * 0 * (g.1⁻¹).1 = 0
    simp
  smul_add g x y := Gsp4BigImgSp4LieMod.ext <| Subtype.ext <| by
    change g.1.1 * (x.val.1 + y.val.1) * (g.1⁻¹).1 =
      g.1.1 * x.val.1 * (g.1⁻¹).1 + g.1.1 * y.val.1 * (g.1⁻¹).1
    rw [Matrix.mul_add, Matrix.add_mul]

/-- Scalar commutativity for `instDistribMulActionOfLe`. -/
theorem instSMulCommClassOfLe {k : Type*} [Field k]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)}
    (hH : H ≤ gsp4BigImgGsp4Subgroup k) :
    @SMulCommClass H k (Gsp4BigImgSp4LieMod k H)
      (instDistribMulActionOfLe hH).toSMul _ :=
  @SMulCommClass.mk H k (Gsp4BigImgSp4LieMod k H) (instDistribMulActionOfLe hH).toSMul _
    fun g c x ↦ Gsp4BigImgSp4LieMod.ext <| Subtype.ext <| by
      change g.1.1 * (c • x.val.1) * (g.1⁻¹).1 = c • (g.1.1 * x.val.1 * (g.1⁻¹).1)
      rw [Matrix.mul_smul, Matrix.smul_mul]

end Gsp4BigImgSp4LieMod

/-- Fixed-point submodule $H^0(H, \mathfrak{sp}_4(k))$ for any subgroup $H \le \mathrm{GSp}_4(k)$.
-/
@[expose]
def gsp4BigImgSp4LieFixed {k : Type*} [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)) :
    Submodule k (gsp4BigImgSp4Lie k) where
  carrier := {X | ∀ g ∈ H, g.1 * X.1 * (g⁻¹).1 = X.1}
  zero_mem' g _ := by simp
  add_mem' {X Y} hX hY g hg := by
    change g.1 * (X.1 + Y.1) * (g⁻¹).1 = X.1 + Y.1
    rw [Matrix.mul_add, Matrix.add_mul, hX g hg, hY g hg]
  smul_mem' c {X} hX g hg := by
    change g.1 * (c • X.1) * (g⁻¹).1 = c • X.1
    rw [Matrix.mul_smul, Matrix.smul_mul, hX g hg]

/-- **Vanishing of $H^0(H, \mathfrak{sp}_4(k))$**: for any subgroup $H \ge \mathrm{Sp}_4(k)$ over
any field `k` with `(2 : k) ≠ 0` possessing a regular semisimple diagonal symplectic torus element,
`gsp4BigImgSp4LieFixed H = ⊥`. -/
theorem gsp4BigImg_fixedPoints_sp4Lie_eq_bot {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {a b : kˣ} (hinj : Function.Injective (gsp4BigImgTorusDiag a b))
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)}
    (hsp : gsp4BigImgSp4Subgroup k ≤ H) :
    gsp4BigImgSp4LieFixed H = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro X hX
  have hcomm : ∀ g ∈ H, g.1 * X.1 = X.1 * g.1 := fun g hg ↦ by
    have hinv : (g⁻¹).1 * g.1 = 1 := congrArg Units.val (inv_mul_cancel g)
    calc
      g.1 * X.1 = g.1 * X.1 * ((g⁻¹).1 * g.1) := by rw [hinv, Matrix.mul_one]
      _ = (g.1 * X.1 * (g⁻¹).1) * g.1 := by simp only [Matrix.mul_assoc]
      _ = X.1 * g.1 := by rw [hX g hg]
  have hcart : X ∈ gsp4BigImgCartanSubalg k := by
    rw [← (gsp4BigImg_centralizer_regSemisimple_torus_eq_cartan hinj).1]
    exact hcomm (gsp4BigImgTorusMat a b) (hsp (gsp4BigImg_torusMat_mem_sp4 a b))
  have hJ := hcomm (gsp4BigImgStdJGL k) (hsp (gsp4BigImg_stdJGL_mem_sp4Subgroup k))
  obtain ⟨h22, _, _, h33, _, _⟩ := gsp4BigImg_mem_sp4Lie_iff.mp X.2
  have h02 := congrFun (congrFun hJ 0) 2
  have h13 := congrFun (congrFun hJ 1) 3
  simp only [gsp4BigImg_stdJGL_val, gsp4BigImg_stdJ_eq, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
    one_mul, mul_zero, mul_one, add_zero, zero_add, mul_neg, h22, h33] at h02 h13
  have hx00 : X.1 0 0 = 0 := (mul_eq_zero.mp (by linear_combination -h02 : (2 : k) * X.1 0 0 = 0))
    |>.resolve_left h2
  have hx11 : X.1 1 1 = 0 := (mul_eq_zero.mp (by linear_combination -h13 : (2 : k) * X.1 1 1 = 0))
    |>.resolve_left h2
  apply Subtype.ext
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [hx00, hx11, h22, h33]
  · exact hcart i j hij

/-- `NumberTheory.fixedPointsSubmodule` formulation of $H^0(H, \mathfrak{sp}_4(k)) = 0$ for any
subgroup $\mathrm{Sp}_4(k) \le H \le \mathrm{GSp}_4(k)$. -/
theorem gsp4BigImg_fixedPointsSubmodule_sp4Lie_eq_bot {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {a b : kˣ} (hinj : Function.Injective (gsp4BigImgTorusDiag a b))
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)}
    (hsp : gsp4BigImgSp4Subgroup k ≤ H) (hgsp : H ≤ gsp4BigImgGsp4Subgroup k) :
    let _ := Gsp4BigImgSp4LieMod.instDistribMulActionOfLe hgsp
    let _ := Gsp4BigImgSp4LieMod.instSMulCommClassOfLe hgsp
    NumberTheory.fixedPointsSubmodule k H (Gsp4BigImgSp4LieMod k H) = ⊥ := by
  let _ := Gsp4BigImgSp4LieMod.instDistribMulActionOfLe hgsp
  let _ := Gsp4BigImgSp4LieMod.instSMulCommClassOfLe hgsp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hmem : x.val ∈ gsp4BigImgSp4LieFixed H := fun g hg ↦ by
    have hfix := (NumberTheory.mem_fixedPointsSubmodule_iff.mp hx) ⟨g, hg⟩
    exact congrArg (fun z : Gsp4BigImgSp4LieMod k H ↦ z.val.1) hfix
  rw [gsp4BigImg_fixedPoints_sp4Lie_eq_bot h2 hinj hsp, Submodule.mem_bot] at hmem
  exact Gsp4BigImgSp4LieMod.ext hmem

end AdjointInvariants

/-! ### 2. Regular Semisimple Spanning, Spectral Projectors, and Thorne Adequacy -/

section RegularSemisimpleSpanningAndAdequacy

/-- Set of split regular semisimple matrices arising from elements of a subgroup
$H \le \mathrm{GL}_4(k)$. -/
@[expose]
def gsp4BigImgRegSemisimpleCarrier (k : Type*) [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)) : Set (Matrix (Fin 4) (Fin 4) k) :=
  {A | ∃ g ∈ H, A = g.1 ∧ RegularSemisimpleProjector.IsSplitRegularSemisimple k A}

/-- Every element of `gsp4BigImgRegSemisimpleCarrier k H` lies in
`ThorneAdequacy.semisimpleSubgroupCarrier k 4 H`. -/
theorem gsp4BigImg_regSemisimpleCarrier_subset_semisimple (k : Type*) [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)) :
    gsp4BigImgRegSemisimpleCarrier k H ⊆ ThorneAdequacy.semisimpleSubgroupCarrier k 4 H :=
  fun _ ⟨g, hg, hA, hreg⟩ ↦ ⟨g, hg, hA, hreg.isSemisimple⟩

private def gsp4BigImg_unipGL {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R)
    (hsq : X * X = 0) : Matrix.GeneralLinearGroup (Fin 4) R where
  val := 1 + X
  inv := 1 - X
  val_inv := by simp [add_mul, mul_sub, hsq]
  inv_val := by simp [sub_mul, mul_add, hsq]

private lemma gsp4BigImg_unipGL_mem_sp4 {R : Type*} [CommRing R] {X : Matrix (Fin 4) (Fin 4) R}
    (hsq : X * X = 0) (hlie : X ∈ gsp4BigImgSp4Lie R)
    (hquad : Xᵀ * gsp4BigImgStdJ R * X = 0) :
    gsp4BigImg_unipGL X hsq ∈ gsp4BigImgSp4Subgroup R := by
  change (1 + X)ᵀ * gsp4BigImgStdJ R * (1 + X) = gsp4BigImgStdJ R
  have hX : Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X = 0 := hlie
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_mul]
  calc
    gsp4BigImgStdJ R + Xᵀ * gsp4BigImgStdJ R +
        (gsp4BigImgStdJ R * X + Xᵀ * gsp4BigImgStdJ R * X)
        = gsp4BigImgStdJ R + (Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X) +
            Xᵀ * gsp4BigImgStdJ R * X := by abel
    _ = gsp4BigImgStdJ R := by rw [hX, hquad, add_zero, add_zero]

private lemma gsp4BigImg_unip_conj_sub_mem_regSpan {k : Type*} [Field k]
    {X : Matrix (Fin 4) (Fin 4) k} (hsq : X * X = 0) (hlie : X ∈ gsp4BigImgSp4Lie k)
    (hquad : Xᵀ * gsp4BigImgStdJ k * X = 0) {a b : kˣ}
    (hinj : Function.Injective (gsp4BigImgTorusDiag a b))
    (hXdX : X * (gsp4BigImgTorusMat a b).1 * X = 0) :
    X * (gsp4BigImgTorusMat a b).1 - (gsp4BigImgTorusMat a b).1 * X ∈
      Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) := by
  let u := gsp4BigImg_unipGL X hsq
  let d := gsp4BigImgTorusMat a b
  have hu : u ∈ gsp4BigImgSp4Subgroup k := gsp4BigImg_unipGL_mem_sp4 hsq hlie hquad
  have hd : d ∈ gsp4BigImgSp4Subgroup k := gsp4BigImg_torusMat_mem_sp4 a b
  have hregD : RegularSemisimpleProjector.IsSplitRegularSemisimple k d.1 :=
    (gsp4BigImg_torusMat_isSplitRegularSemisimple hinj).1
  have hregConj : RegularSemisimpleProjector.IsSplitRegularSemisimple k (u * d * u⁻¹).1 := by
    simpa only [Units.val_mul] using hregD.conj u
  have hud : u * d * u⁻¹ ∈ gsp4BigImgSp4Subgroup k := mul_mem (mul_mem hu hd) (inv_mem hu)
  have hmem : (u * d * u⁻¹).1 - d.1 ∈
      Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) :=
    Submodule.sub_mem _ (Submodule.subset_span ⟨u * d * u⁻¹, hud, rfl, hregConj⟩)
      (Submodule.subset_span ⟨d, hd, rfl, hregD⟩)
  have hconj : (u * d * u⁻¹).1 - d.1 = X * d.1 - d.1 * X := by
    change (1 + X) * d.1 * (1 - X) - d.1 = X * d.1 - d.1 * X
    calc
      (1 + X) * d.1 * (1 - X) - d.1
          = (d.1 + X * d.1) * (1 - X) - d.1 := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = (d.1 + X * d.1) - (d.1 * X + X * d.1 * X) - d.1 := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul]
      _ = X * d.1 - d.1 * X := by rw [hXdX, add_zero]; abel
  rwa [hconj] at hmem

private lemma gsp4BigImg_single_mul_diag {R : Type*} [CommRing R] (r s : Fin 4) (d : Fin 4 → R) :
    Matrix.single r s (1 : R) * Matrix.diagonal d - Matrix.diagonal d * Matrix.single r s 1 =
      (d s - d r) • Matrix.single r s 1 := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; ring
  · ring

private lemma gsp4BigImg_single_mul_diag_mul_single {R : Type*} [CommRing R]
    {a b c e : Fin 4} (hne : b ≠ c) (d : Fin 4 → R) :
    Matrix.single a b (1 : R) * Matrix.diagonal d * Matrix.single c e 1 = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs <;> simp_all

private lemma gsp4BigImg_pair_solve_mem {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {S : Submodule k M} {x y : M} {α β γ δ : k}
    (h1 : α • x + β • y ∈ S) (h2 : γ • x + δ • y ∈ S) (hdet : α * δ - β * γ ≠ 0) :
    x ∈ S ∧ y ∈ S := by
  have hx : (α * δ - β * γ) • x = δ • (α • x + β • y) - β • (γ • x + δ • y) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, sub_smul,
      mul_comm δ α, mul_comm δ β]; abel
  have hy : (α * δ - β * γ) • y = α • (γ • x + δ • y) - γ • (α • x + β • y) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, sub_smul,
      mul_comm α γ, mul_comm γ β]; abel
  have hxS : (α * δ - β * γ) • x ∈ S := hx ▸ S.sub_mem (S.smul_mem δ h1) (S.smul_mem β h2)
  have hyS : (α * δ - β * γ) • y ∈ S := hy ▸ S.sub_mem (S.smul_mem α h2) (S.smul_mem γ h1)
  exact ⟨by simpa [smul_smul, inv_mul_cancel₀ hdet] using S.smul_mem (α * δ - β * γ)⁻¹ hxS,
    by simpa [smul_smul, inv_mul_cancel₀ hdet] using S.smul_mem (α * δ - β * γ)⁻¹ hyS⟩

private lemma gsp4BigImg_torus_perm_injective {k : Type*} [Field k] {a b : kˣ}
    (hinj : Function.Injective (gsp4BigImgTorusDiag a b)) :
    Function.Injective (gsp4BigImgTorusDiag a b⁻¹) ∧
      Function.Injective (gsp4BigImgTorusDiag a⁻¹ b) ∧
      Function.Injective (gsp4BigImgTorusDiag a⁻¹ b⁻¹) ∧
      Function.Injective (gsp4BigImgTorusDiag b a) ∧
      Function.Injective (gsp4BigImgTorusDiag b⁻¹ a⁻¹) := by
  obtain ⟨hab, haa, habi, hbai, hbb⟩ := (gsp4BigImg_torusDiag_injective_iff a b).mp hinj
  have hinv : a⁻¹ ≠ b⁻¹ := fun h ↦ hab (inv_injective h)
  refine ⟨(gsp4BigImg_torusDiag_injective_iff a b⁻¹).mpr ⟨habi, haa, by simpa using hab,
      by simpa using hinv.symm, by simpa using hbb.symm⟩,
    (gsp4BigImg_torusDiag_injective_iff a⁻¹ b).mpr ⟨hbai.symm, by simpa using haa.symm, hinv,
      by simpa using hab.symm, hbb⟩,
    (gsp4BigImg_torusDiag_injective_iff a⁻¹ b⁻¹).mpr ⟨hinv, by simpa using haa.symm,
      by simpa using hbai.symm, by simpa using habi.symm, by simpa using hbb.symm⟩,
    (gsp4BigImg_torusDiag_injective_iff b a).mpr ⟨hab.symm, hbb, hbai, habi, haa⟩,
    (gsp4BigImg_torusDiag_injective_iff b⁻¹ a⁻¹).mpr ⟨hinv.symm, by simpa using hbb.symm,
      by simpa using habi.symm, by simpa using hbai.symm, by simpa using haa.symm⟩⟩

private lemma gsp4BigImg_diag_eq_sum_single {R : Type*} [CommRing R] (d : Fin 4 → R) :
    Matrix.diagonal d =
      d 0 • Matrix.single 0 0 1 + d 1 • Matrix.single 1 1 1 +
      d 2 • Matrix.single 2 2 1 + d 3 • Matrix.single 3 3 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp

private lemma gsp4BigImg_diag_singles_mem_regSpan {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    ∀ i : Fin 4, Matrix.single i i (1 : k) ∈
      Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) := by
  let S := Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k))
  let a : kˣ := Units.mk0 (2 : k) h2
  let b : kˣ := Units.mk0 (3 : k) h3
  have hinj : Function.Injective (gsp4BigImgTorusDiag a b) :=
    gsp4BigImg_torusDiag_two_three_injective h2 h3 h5
  obtain ⟨h_ab', h_a'b, h_a'b', h_ba, h_b'a'⟩ := gsp4BigImg_torus_perm_injective hinj
  have hT : ∀ (u v : kˣ), Function.Injective (gsp4BigImgTorusDiag u v) →
      (gsp4BigImgTorusMat u v).1 ∈ S := fun u v huv ↦
    Submodule.subset_span ⟨gsp4BigImgTorusMat u v, gsp4BigImg_torusMat_mem_sp4 u v, rfl,
      (gsp4BigImg_torusMat_isSplitRegularSemisimple huv).1⟩
  have hD1 : (gsp4BigImgTorusMat a b).1 - (gsp4BigImgTorusMat a⁻¹ b).1 =
      ((a : k) - (a : k)⁻¹) •
        (Matrix.single (0 : Fin 4) 0 (1 : k) - Matrix.single 2 2 1) := by
    rw [gsp4BigImg_torusMat_val, gsp4BigImg_torusMat_val,
      gsp4BigImg_diag_eq_sum_single, gsp4BigImg_diag_eq_sum_single]
    simp only [gsp4BigImg_torusDiag_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_inv_eq_inv_val, inv_inv]
    module
  have hD2 : (gsp4BigImgTorusMat a b).1 - (gsp4BigImgTorusMat a b⁻¹).1 =
      ((b : k) - (b : k)⁻¹) •
        (Matrix.single (1 : Fin 4) 1 (1 : k) - Matrix.single 3 3 1) := by
    rw [gsp4BigImg_torusMat_val, gsp4BigImg_torusMat_val,
      gsp4BigImg_diag_eq_sum_single, gsp4BigImg_diag_eq_sum_single]
    simp only [gsp4BigImg_torusDiag_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_inv_eq_inv_val, inv_inv]
    module
  have hda : (a : k) - (a : k)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ ((gsp4BigImg_torusDiag_injective_iff a b).mp hinj).2.1
      (Units.ext (by simpa only [Units.val_inv_eq_inv_val] using h)))
  have hdb : (b : k) - (b : k)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ ((gsp4BigImg_torusDiag_injective_iff a b).mp hinj).2.2.2.2
      (Units.ext (by simpa only [Units.val_inv_eq_inv_val] using h)))
  have hm02 : Matrix.single (0 : Fin 4) 0 (1 : k) - Matrix.single 2 2 1 ∈ S := by
    have hm := Submodule.sub_mem S (hT a b hinj) (hT a⁻¹ b h_a'b)
    rw [hD1] at hm
    have hm' := S.smul_mem ((a : k) - (a : k)⁻¹)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hda, one_smul] at hm'
  have hm13 : Matrix.single (1 : Fin 4) 1 (1 : k) - Matrix.single 3 3 1 ∈ S := by
    have hm := Submodule.sub_mem S (hT a b hinj) (hT a b⁻¹ h_ab')
    rw [hD2] at hm
    have hm' := S.smul_mem ((b : k) - (b : k)⁻¹)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hdb, one_smul] at hm'
  let α : k := (a : k) + (a : k)⁻¹
  let β : k := (b : k) + (b : k)⁻¹
  have hS1 : (gsp4BigImgTorusMat a b).1 + (gsp4BigImgTorusMat a⁻¹ b⁻¹).1 =
      α • (Matrix.single (0 : Fin 4) 0 (1 : k) + Matrix.single 2 2 1) +
      β • (Matrix.single (1 : Fin 4) 1 (1 : k) + Matrix.single 3 3 1) := by
    rw [gsp4BigImg_torusMat_val, gsp4BigImg_torusMat_val,
      gsp4BigImg_diag_eq_sum_single, gsp4BigImg_diag_eq_sum_single]
    simp only [gsp4BigImg_torusDiag_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_inv_eq_inv_val, inv_inv, α, β]
    module
  have hS2 : (gsp4BigImgTorusMat b a).1 + (gsp4BigImgTorusMat b⁻¹ a⁻¹).1 =
      β • (Matrix.single (0 : Fin 4) 0 (1 : k) + Matrix.single 2 2 1) +
      α • (Matrix.single (1 : Fin 4) 1 (1 : k) + Matrix.single 3 3 1) := by
    rw [gsp4BigImg_torusMat_val, gsp4BigImg_torusMat_val,
      gsp4BigImg_diag_eq_sum_single, gsp4BigImg_diag_eq_sum_single]
    simp only [gsp4BigImg_torusDiag_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_inv_eq_inv_val, inv_inv, α, β]
    module
  have hdet : α * α - β * β ≠ 0 := by
    have heq : α * α - β * β = -(5 : k) * 5 * 7 * (2 * 2 * 3 * 3 : k)⁻¹ := by
      dsimp only [α, β, a, b]
      simp only [Units.val_mk0]
      field_simp
      ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h5) h5) h7)
      (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h3))
  obtain ⟨hp02, hp13⟩ := gsp4BigImg_pair_solve_mem
    (hS1 ▸ Submodule.add_mem S (hT a b hinj) (hT a⁻¹ b⁻¹ h_a'b'))
    (hS2 ▸ Submodule.add_mem S (hT b a h_ba) (hT b⁻¹ a⁻¹ h_b'a')) hdet
  have hsplit : ∀ (x y : Matrix (Fin 4) (Fin 4) k), x + y ∈ S → x - y ∈ S → x ∈ S ∧ y ∈ S :=
    fun x y hp hm ↦ by
      have hx : (2 : k) • x ∈ S := by
        have h := S.add_mem hp hm
        rwa [show (x + y) + (x - y) = (2 : k) • x by rw [two_smul]; abel] at h
      have hy : (2 : k) • y ∈ S := by
        have h := S.sub_mem hp hm
        rwa [show (x + y) - (x - y) = (2 : k) • y by rw [two_smul]; abel] at h
      have hx' := S.smul_mem (2 : k)⁻¹ hx
      have hy' := S.smul_mem (2 : k)⁻¹ hy
      rw [smul_smul, inv_mul_cancel₀ h2, one_smul] at hx' hy'
      exact ⟨hx', hy'⟩
  obtain ⟨h0, h2m⟩ := hsplit _ _ hp02 hm02
  obtain ⟨h1, h3m⟩ := hsplit _ _ hp13 hm13
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2m
  · exact h3m

private lemma gsp4BigImg_longRoot_mem_regSpan {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0) {r s : Fin 4}
    (hpair : (r = 0 ∧ s = 2) ∨ (r = 2 ∧ s = 0) ∨ (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1)) :
    Matrix.single r s (1 : k) ∈
      Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) := by
  let a : kˣ := Units.mk0 (2 : k) h2
  let b : kˣ := Units.mk0 (3 : k) h3
  have hinj : Function.Injective (gsp4BigImgTorusDiag a b) :=
    gsp4BigImg_torusDiag_two_three_injective h2 h3 h5
  have hfrom : ∀ (i j : Fin 4) (hne : i ≠ j),
      Matrix.single i j (1 : k) ∈ gsp4BigImgSp4Lie k →
      (Matrix.single i j (1 : k))ᵀ * gsp4BigImgStdJ k * Matrix.single i j 1 = 0 →
      Matrix.single i j (1 : k) ∈
        Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) := by
    intro i j hne hlie hquad
    have hsq : Matrix.single i j (1 : k) * Matrix.single i j 1 = 0 :=
      Matrix.single_mul_single_of_ne (c := (1 : k)) i j i hne.symm 1
    have hXdX := gsp4BigImg_single_mul_diag_mul_single (a := i) (e := j) hne.symm
      (gsp4BigImgTorusDiag a b)
    have hm := gsp4BigImg_unip_conj_sub_mem_regSpan hsq hlie hquad hinj hXdX
    have hcomm := gsp4BigImg_single_mul_diag i j (gsp4BigImgTorusDiag a b)
    rw [gsp4BigImg_torusMat_val, hcomm] at hm
    have hc : gsp4BigImgTorusDiag a b j - gsp4BigImgTorusDiag a b i ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hne (hinj h).symm
    simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _
      (gsp4BigImgTorusDiag a b j - gsp4BigImgTorusDiag a b i)⁻¹ hm
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    first
    | refine hfrom 0 2 (by decide) ?_ ?_
    | refine hfrom 2 0 (by decide) ?_ ?_
    | refine hfrom 1 3 (by decide) ?_ ?_
    | refine hfrom 3 1 (by decide) ?_ ?_
    · rw [gsp4BigImg_mem_sp4Lie_iff]
      simp
    · ext u v
      fin_cases u <;> fin_cases v <;>
        simp [gsp4BigImg_stdJ_eq, Matrix.mul_apply, Matrix.single_apply]

private lemma gsp4BigImg_shortRoot_pair_mem_regSpan {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0)
    (r₁ s₁ r₂ s₂ : Fin 4) (ε : k)
    (hsq : (Matrix.single r₁ s₁ (1 : k) + ε • Matrix.single r₂ s₂ 1) *
      (Matrix.single r₁ s₁ 1 + ε • Matrix.single r₂ s₂ 1) = 0)
    (hlie : Matrix.single r₁ s₁ (1 : k) + ε • Matrix.single r₂ s₂ 1 ∈ gsp4BigImgSp4Lie k)
    (hquad : (Matrix.single r₁ s₁ (1 : k) + ε • Matrix.single r₂ s₂ 1)ᵀ *
      gsp4BigImgStdJ k * (Matrix.single r₁ s₁ 1 + ε • Matrix.single r₂ s₂ 1) = 0)
    (hdisj : s₁ ≠ r₁ ∧ s₁ ≠ r₂ ∧ s₂ ≠ r₁ ∧ s₂ ≠ r₂)
    (hdet :
      let a : kˣ := Units.mk0 (2 : k) h2
      let b : kˣ := Units.mk0 (3 : k) h3
      let d₁ := gsp4BigImgTorusDiag a b
      let d₂ := gsp4BigImgTorusDiag a b⁻¹
      (d₁ s₁ - d₁ r₁) * (ε * (d₂ s₂ - d₂ r₂)) - (ε * (d₁ s₂ - d₁ r₂)) * (d₂ s₁ - d₂ r₁) ≠ 0) :
    Matrix.single r₁ s₁ (1 : k) ∈
        Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) ∧
      Matrix.single r₂ s₂ (1 : k) ∈
        Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) := by
  let a : kˣ := Units.mk0 (2 : k) h2
  let b : kˣ := Units.mk0 (3 : k) h3
  have hinj1 : Function.Injective (gsp4BigImgTorusDiag a b) :=
    gsp4BigImg_torusDiag_two_three_injective h2 h3 h5
  have hinj2 : Function.Injective (gsp4BigImgTorusDiag a b⁻¹) :=
    (gsp4BigImg_torus_perm_injective hinj1).1
  let X : Matrix (Fin 4) (Fin 4) k := Matrix.single r₁ s₁ 1 + ε • Matrix.single r₂ s₂ 1
  have hXdX : ∀ d : Fin 4 → k, X * Matrix.diagonal d * X = 0 := fun d ↦ by
    rcases hdisj with ⟨h11, h12, h21, h22⟩
    dsimp only [X]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      gsp4BigImg_single_mul_diag_mul_single h11 d,
      gsp4BigImg_single_mul_diag_mul_single h12 d,
      gsp4BigImg_single_mul_diag_mul_single h21 d,
      gsp4BigImg_single_mul_diag_mul_single h22 d]
    simp
  have hcomm : ∀ d : Fin 4 → k, X * Matrix.diagonal d - Matrix.diagonal d * X =
      (d s₁ - d r₁) • Matrix.single r₁ s₁ 1 + (ε * (d s₂ - d r₂)) • Matrix.single r₂ s₂ 1 :=
    fun d ↦ by
      dsimp only [X]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        show Matrix.single r₁ s₁ (1 : k) * Matrix.diagonal d +
              ε • (Matrix.single r₂ s₂ 1 * Matrix.diagonal d) -
            (Matrix.diagonal d * Matrix.single r₁ s₁ 1 +
              ε • (Matrix.diagonal d * Matrix.single r₂ s₂ 1)) =
            (Matrix.single r₁ s₁ 1 * Matrix.diagonal d -
              Matrix.diagonal d * Matrix.single r₁ s₁ 1) +
            ε • (Matrix.single r₂ s₂ 1 * Matrix.diagonal d -
              Matrix.diagonal d * Matrix.single r₂ s₂ 1) by rw [smul_sub]; abel,
        gsp4BigImg_single_mul_diag r₁ s₁ d, gsp4BigImg_single_mul_diag r₂ s₂ d, smul_smul]
  have hm1 := gsp4BigImg_unip_conj_sub_mem_regSpan hsq hlie hquad hinj1 (hXdX _)
  have hm2 := gsp4BigImg_unip_conj_sub_mem_regSpan hsq hlie hquad hinj2 (hXdX _)
  exact gsp4BigImg_pair_solve_mem (hcomm _ ▸ hm1) (hcomm _ ▸ hm2) hdet

private lemma gsp4BigImg_shortRoot_all_mem_regSpan {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0)
    {r₁ s₁ r₂ s₂ : Fin 4} (ε : k)
    (hcase : (r₁ = 0 ∧ s₁ = 1 ∧ r₂ = 3 ∧ s₂ = 2 ∧ ε = -1) ∨
      (r₁ = 1 ∧ s₁ = 0 ∧ r₂ = 2 ∧ s₂ = 3 ∧ ε = -1) ∨
      (r₁ = 0 ∧ s₁ = 3 ∧ r₂ = 1 ∧ s₂ = 2 ∧ ε = 1) ∨
      (r₁ = 2 ∧ s₁ = 1 ∧ r₂ = 3 ∧ s₂ = 0 ∧ ε = 1)) :
    Matrix.single r₁ s₁ (1 : k) ∈
        Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) ∧
      Matrix.single r₂ s₂ (1 : k) ∈
        Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) := by
  have h20 : (20 : k) * (3 * 3 : k)⁻¹ ≠ 0 := by
    have h20' : (20 : k) = 2 * 2 * 5 := by norm_num
    rw [h20']
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h5) (inv_ne_zero (mul_ne_zero h3 h3))
  rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    first
    | refine gsp4BigImg_shortRoot_pair_mem_regSpan h2 h3 h5 0 1 3 2 (-1) ?_ ?_ ?_ (by decide) ?_
    | refine gsp4BigImg_shortRoot_pair_mem_regSpan h2 h3 h5 1 0 2 3 (-1) ?_ ?_ ?_ (by decide) ?_
    | refine gsp4BigImg_shortRoot_pair_mem_regSpan h2 h3 h5 0 3 1 2 1 ?_ ?_ ?_ (by decide) ?_
    | refine gsp4BigImg_shortRoot_pair_mem_regSpan h2 h3 h5 2 1 3 0 1 ?_ ?_ ?_ (by decide) ?_
    · ext u v
      fin_cases u <;> fin_cases v <;>
        simp [Matrix.mul_apply, Matrix.single_apply]
    · rw [gsp4BigImg_mem_sp4Lie_iff]
      simp
    · ext u v
      fin_cases u <;> fin_cases v <;>
        simp [gsp4BigImg_stdJ_eq, Matrix.mul_apply, Matrix.single_apply]
  · dsimp only
    simp only [gsp4BigImg_torusDiag_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_mk0, Units.val_inv_eq_inv_val, inv_inv]
    intro h0
    have hc : ((3 : k) - 2) * (-1 * ((2 : k)⁻¹ - 3)) -
        (-1 * ((2 : k)⁻¹ - (3 : k)⁻¹)) * ((3 : k)⁻¹ - 2) = (20 : k) * (3 * 3 : k)⁻¹ := by
      field_simp; ring
    exact h20 (hc.symm.trans h0)
  · dsimp only
    simp only [gsp4BigImg_torusDiag_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_mk0, Units.val_inv_eq_inv_val, inv_inv]
    intro h0
    have hc : ((2 : k) - 3) * (-1 * (3 - (2 : k)⁻¹)) -
        (-1 * ((3 : k)⁻¹ - (2 : k)⁻¹)) * (2 - (3 : k)⁻¹) = (20 : k) * (3 * 3 : k)⁻¹ := by
      field_simp; ring
    exact h20 (hc.symm.trans h0)
  · dsimp only
    simp only [gsp4BigImg_torusDiag_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_mk0, Units.val_inv_eq_inv_val, inv_inv]
    intro h0
    have hc : ((3 : k)⁻¹ - 2) * (1 * ((2 : k)⁻¹ - (3 : k)⁻¹)) -
        (1 * ((2 : k)⁻¹ - 3)) * (3 - 2) = (20 : k) * (3 * 3 : k)⁻¹ := by
      field_simp; ring
    exact h20 (hc.symm.trans h0)
  · dsimp only
    simp only [gsp4BigImg_torusDiag_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_mk0, Units.val_inv_eq_inv_val, inv_inv]
    intro h0
    have hc : ((3 : k) - (2 : k)⁻¹) * (1 * (2 - 3)) -
        (1 * (2 - (3 : k)⁻¹)) * ((3 : k)⁻¹ - (2 : k)⁻¹) = -(20 : k) * (3 * 3 : k)⁻¹ := by
      field_simp; ring
    exact h20 (by linear_combination -(hc.symm.trans h0))

/-- **Regular Semisimple Spanning of $M_4(k)$ by $\mathrm{Sp}_4(k)$**: over any field `k` in which
`2, 3, 5, 7` are nonzero (in particular any field of characteristic $\ell \ge 11$), the split
regular semisimple elements of $\mathrm{Sp}_4(k)$ span the full matrix algebra $M_4(k)$. -/
theorem gsp4BigImg_span_regSemisimple_sp4_eq_top {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) = ⊤ := by
  have hd := gsp4BigImg_diag_singles_mem_regSpan h2 h3 h5 h7
  have hs0 := gsp4BigImg_shortRoot_all_mem_regSpan h2 h3 h5 (-1) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  have hs1 := gsp4BigImg_shortRoot_all_mem_regSpan h2 h3 h5 (-1)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  have hs2 := gsp4BigImg_shortRoot_all_mem_regSpan h2 h3 h5 1
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
  have hs3 := gsp4BigImg_shortRoot_all_mem_regSpan h2 h3 h5 1
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))
  have hsingle : ∀ i j : Fin 4, Matrix.single i j (1 : k) ∈
      Submodule.span k (gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k)) := by
    intro i j
    fin_cases i
    · fin_cases j
      · exact hd 0
      · exact hs0.1
      · exact gsp4BigImg_longRoot_mem_regSpan h2 h3 h5 (Or.inl ⟨rfl, rfl⟩)
      · exact hs2.1
    · fin_cases j
      · exact hs1.1
      · exact hd 1
      · exact hs2.2
      · exact gsp4BigImg_longRoot_mem_regSpan h2 h3 h5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · fin_cases j
      · exact gsp4BigImg_longRoot_mem_regSpan h2 h3 h5 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact hs3.1
      · exact hd 2
      · exact hs1.2
    · fin_cases j
      · exact hs3.2
      · exact gsp4BigImg_longRoot_mem_regSpan h2 h3 h5 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · exact hs0.2
      · exact hd 3
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  have hsmul : M i j • Matrix.single i j (1 : k) = Matrix.single i j (M i j) := by
    ext a b; simp [Matrix.single_apply]
  rw [← hsmul]
  exact Submodule.smul_mem _ (M i j) (hsingle i j)

/-- Spectral idempotent spanning of $M_4(k)$ and $\mathfrak{sp}_4(k)$ by regular semisimple
elements of any subgroup $H \ge \mathrm{Sp}_4(k)$ over a field with `2, 3, 5, 7 ≠ 0`. -/
theorem gsp4BigImg_span_spectralProjectors_and_sp4Lie {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0) (h7 : (7 : k) ≠ 0)
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)}
    (hsp : gsp4BigImgSp4Subgroup k ≤ H) :
    Submodule.span k (RegularSemisimpleProjector.spectralIdempotentSet k
        (gsp4BigImgRegSemisimpleCarrier k H)) = ⊤ ∧
      Submodule.span k (gsp4BigImgSp4LieProj k ''
        RegularSemisimpleProjector.spectralIdempotentSet k
          (gsp4BigImgRegSemisimpleCarrier k H)) = ⊤ ∧
      Submodule.span k (ThorneAdequacy.semisimpleSubgroupCarrier k 4 H) = ⊤ := by
  have hmono : gsp4BigImgRegSemisimpleCarrier k (gsp4BigImgSp4Subgroup k) ⊆
      gsp4BigImgRegSemisimpleCarrier k H := fun _ ⟨g, hg, hA, hr⟩ ↦ ⟨g, hsp hg, hA, hr⟩
  have hspanH : Submodule.span k (gsp4BigImgRegSemisimpleCarrier k H) = ⊤ :=
    top_unique <| (gsp4BigImg_span_regSemisimple_sp4_eq_top h2 h3 h5 h7) ▸
      Submodule.span_mono hmono
  have hdiag : ∀ A ∈ gsp4BigImgRegSemisimpleCarrier k H,
      RegularSemisimpleProjector.IsSplitDiagonalizable k A :=
    fun _ ⟨_, _, _, hr⟩ ↦ hr.isSplitDiagonalizable
  have hprojTop : Submodule.span k (RegularSemisimpleProjector.spectralIdempotentSet k
      (gsp4BigImgRegSemisimpleCarrier k H)) = ⊤ :=
    RegularSemisimpleProjector.span_spectralIdempotents_eq_top hdiag hspanH
  have hlieTop : Submodule.span k (gsp4BigImgSp4LieProj k ''
      RegularSemisimpleProjector.spectralIdempotentSet k
        (gsp4BigImgRegSemisimpleCarrier k H)) = ⊤ := by
    rw [← Submodule.map_span, hprojTop, Submodule.map_top,
      LinearMap.range_eq_top.mpr (gsp4BigImg_sp4LieProj_surjective h2)]
  have hssTop : Submodule.span k (ThorneAdequacy.semisimpleSubgroupCarrier k 4 H) = ⊤ :=
    top_unique <| hspanH ▸
      Submodule.span_mono (gsp4BigImg_regSemisimpleCarrier_subset_semisimple k H)
  exact ⟨hprojTop, hlieTop, hssTop⟩

private lemma gsp4BigImg_commutator_sp4_eq_top {k : Type*} [Field k] {a : k} (ha : a ≠ 0)
    (hasq : a ^ 2 ≠ 1) : commutator (TauCeti.GLSymplecticFin 2 k) = ⊤ := by
  classical
  let u : kˣ := Units.mk0 a ha
  have hu : u * u ≠ 1 := by
    rw [Ne, Units.ext_iff]
    simpa [u, pow_two] using hasq
  have hu1 : u ≠ 1 := fun h ↦ hu (by rw [h, mul_one])
  refine TauCeti.GLSymplecticFin.eq_top_of_root_subgroups _ fun root c ↦ ?_
  have hex : ∃ t : Fin 2 → kˣ, root.character t ≠ 1 := by
    cases root with
    | positiveLong i => exact ⟨Pi.mulSingle i u, by simpa using hu⟩
    | negativeLong i =>
      exact ⟨Pi.mulSingle i u, by
        rw [TauCeti.GLSymplecticFin.RootSubgroupIndex.character_negativeLong,
          Pi.mulSingle_eq_same]
        exact inv_ne_one.mpr hu⟩
    | difference i j hij =>
      exact ⟨Pi.mulSingle i u, by simpa [Pi.mulSingle_apply, hij.symm] using hu1⟩
    | positiveSum i j hij =>
      exact ⟨Pi.mulSingle i u, by simpa [Pi.mulSingle_apply, hij.ne'] using hu1⟩
    | negativeSum i j hij =>
      exact ⟨Pi.mulSingle i u, by simpa [Pi.mulSingle_apply, hij.ne'] using hu1⟩
  obtain ⟨t, ht⟩ := hex
  have hχ : (root.character t : k) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [Ne, Units.val_eq_one] using ht)
  have hcomm : ⁅TauCeti.GLSymplecticFin.diagonal t,
      root.hom (Multiplicative.ofAdd (c.toAdd / ((root.character t : k) - 1)))⁆ = root.hom c := by
    rw [commutatorElement_def, TauCeti.GLSymplecticFin.diagonal_mul_rootSubgroup_mul_inv,
      ← map_inv, ← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, toAdd_inv]
    have hmul : (root.character t : k) * (c.toAdd / ((root.character t : k) - 1)) -
        c.toAdd / ((root.character t : k) - 1) = c.toAdd := by
      have h1 : (root.character t : k) * (c.toAdd / ((root.character t : k) - 1)) -
          c.toAdd / ((root.character t : k) - 1) =
        ((root.character t : k) - 1) * (c.toAdd / ((root.character t : k) - 1)) := by ring
      rw [h1, mul_div_cancel₀ _ hχ]
    simpa only [sub_eq_add_neg] using hmul
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- **Perfection of $\mathrm{Sp}_4(k)$ and Vanishing of $H^1(\mathrm{Sp}_4(k), k)$**: over any
field `k` with `(2 : k) ≠ 0` and `(3 : k) ≠ 0`, $\mathrm{Sp}_4(k)$ is perfect and
$H^1(\mathrm{Sp}_4(k), k) = 0$. -/
theorem gsp4BigImg_sp4_perfect_and_h1_trivial (k : Type*) [Field k] (h2 : (2 : k) ≠ 0)
    (h3 : (3 : k) ≠ 0) :
    commutator (gsp4BigImgSp4Subgroup k) = ⊤ ∧
      Subsingleton (NumberTheory.FirstCohomology (gsp4BigImgSp4Subgroup k)
        (ThorneAdequacy.TrivialHMod k (gsp4BigImgSp4Subgroup k))) := by
  have heq : gsp4BigImgSp4Subgroup k = TauCeti.GLSymplecticFin 2 k :=
    gsp4BigImg_sp4Subgroup_eq_GLSymplecticFin k
  have hsq : (2 : k) ^ 2 ≠ 1 := fun h ↦ h3 (by linear_combination h)
  have hperf_fin : commutator (TauCeti.GLSymplecticFin 2 k) = ⊤ :=
    gsp4BigImg_commutator_sp4_eq_top h2 hsq
  have hperf : commutator (gsp4BigImgSp4Subgroup k) = ⊤ := heq ▸ hperf_fin
  have hh1 : Subsingleton (NumberTheory.FirstCohomology (gsp4BigImgSp4Subgroup k)
      (ThorneAdequacy.TrivialHMod k (gsp4BigImgSp4Subgroup k))) := by
    rw [ThorneAdequacy.subsingleton_firstCohomology_trivialHMod_iff_monoidHom_eq_one]
    intro φ
    have hker : commutator (gsp4BigImgSp4Subgroup k) ≤ φ.ker :=
      Group.Abelianization.commutator_le_ker φ
    rw [hperf, top_le_iff] at hker
    exact MonoidHom.ext fun x ↦ by
      have hx : x ∈ φ.ker := by rw [hker]; trivial
      exact hx
  exact ⟨hperf, hh1⟩

/-- **Vanishing of $H^1(H, k)$ for Odd-Similitude Subgroups $\mathrm{Sp}_4(k) \le H \le
\mathrm{GSp}_4(k)$ over Finite Fields**: since $\mathrm{Sp}_4(k)$ is perfect and
$H / \mathrm{Sp}_4(k) \hookrightarrow k^\times$ has order dividing $|k^\times| = |k| - 1$
(invertible in `k`), every additive character on $H$ vanishes. -/
theorem gsp4BigImg_h1_trivial_of_sp4_le_gsp4_finite {k : Type*} [Field k] [Finite k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)}
    (hsp : gsp4BigImgSp4Subgroup k ≤ H) (hgsp : H ≤ gsp4BigImgGsp4Subgroup k) :
    Subsingleton (NumberTheory.FirstCohomology H (ThorneAdequacy.TrivialHMod k H)) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [ThorneAdequacy.subsingleton_firstCohomology_trivialHMod_iff_additiveHom_eq_zero]
  intro f
  have hperf : commutator (gsp4BigImgSp4Subgroup k) = ⊤ :=
    (gsp4BigImg_sp4_perfect_and_h1_trivial k h2 h3).1
  let ι : gsp4BigImgSp4Subgroup k →* H := Subgroup.inclusion hsp
  let φ_sp : gsp4BigImgSp4Subgroup k →* Multiplicative k :=
    { toFun := fun x ↦ Multiplicative.ofAdd (f (Additive.ofMul (ι x)))
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [map_mul, ofMul_mul, map_add, ofAdd_add] }
  have hsp_zero : ∀ x : gsp4BigImgSp4Subgroup k, f (Additive.ofMul (ι x)) = 0 := fun x ↦ by
    have hker : commutator (gsp4BigImgSp4Subgroup k) ≤ φ_sp.ker :=
      Group.Abelianization.commutator_le_ker φ_sp
    rw [hperf, top_le_iff] at hker
    have hx : φ_sp x = 1 := by
      have hmem : x ∈ φ_sp.ker := by rw [hker]; trivial
      exact hmem
    exact Multiplicative.ofAdd.injective hx
  have hq : ((Fintype.card kˣ : ℕ) : k) ≠ 0 := by
    have hcard : Fintype.card kˣ + 1 = Fintype.card k := by
      rw [Fintype.card_units]
      exact Nat.sub_add_cancel Fintype.card_pos
    have hchar_dvd : (Fintype.card k : k) = 0 := by
      rw [← nsmul_one]
      exact card_nsmul_eq_zero
    intro h0
    have h1 : (1 : k) = 0 := by
      have hsum := congrArg (Nat.cast (R := k)) hcard
      rw [Nat.cast_add, Nat.cast_one, h0, zero_add, hchar_dvd] at hsum
      exact hsum
    exact one_ne_zero h1
  ext y
  let g : H := Additive.toMul y
  have hpow_sp : (g ^ Fintype.card kˣ).1 ∈ gsp4BigImgSp4Subgroup k := by
    let g' : gsp4BigImgGsp4Subgroup k := ⟨g.1, hgsp g.2⟩
    have hsim : gsp4BigImgSimilitudeHom k (g' ^ Fintype.card kˣ) = 1 := by
      rw [map_pow, pow_card_eq_one]
    have hmem := (gsp4BigImg_mem_ker_similitudeHom_iff (g' ^ Fintype.card kˣ)).mp hsim
    simpa only [Subgroup.coe_pow] using hmem
  have hpow_eq : g ^ Fintype.card kˣ = ι ⟨(g ^ Fintype.card kˣ).1, hpow_sp⟩ := Subtype.ext rfl
  have hmul0 : ((Fintype.card kˣ : ℕ) : k) * f y = 0 := by
    have hfpow := hsp_zero ⟨(g ^ Fintype.card kˣ).1, hpow_sp⟩
    rw [← hpow_eq, ofMul_pow, map_nsmul, nsmul_eq_mul] at hfpow
    exact hfpow
  exact (mul_eq_zero.mp hmul0).resolve_left hq

/-- **Symplectic Thorne Adequacy Predicate** for a subgroup $H \le \mathrm{GL}_4(k)$ over a field
`k` (Dickson--Guralnick--Thorne adequacy for $\mathrm{GSp}_4$): $H \le \mathrm{GSp}_4(k)$, the
symplectic trace pairing on $\mathfrak{sp}_4(k)$ is nondegenerate, $H$ contains a split regular
semisimple element with $4$ distinct eigenvalues, the spectral projectors of regular semisimple
elements of $H$ span $M_4(k)$ (and their symplectic projections span $\mathfrak{sp}_4(k)$),
$H^1(H, k) = 0$, and $H^0(H, \mathfrak{sp}_4(k)) = 0$. -/
@[expose]
def Gsp4BigImgIsSymplecticThorneAdequate (k : Type*) [Field k]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)) : Prop :=
  H ≤ gsp4BigImgGsp4Subgroup k ∧
  (gsp4BigImgTracePairing k).Nondegenerate ∧
  (∃ g ∈ H, RegularSemisimpleProjector.IsSplitRegularSemisimple k g.1) ∧
  Submodule.span k (RegularSemisimpleProjector.spectralIdempotentSet k
    (gsp4BigImgRegSemisimpleCarrier k H)) = ⊤ ∧
  Submodule.span k (gsp4BigImgSp4LieProj k ''
    RegularSemisimpleProjector.spectralIdempotentSet k
      (gsp4BigImgRegSemisimpleCarrier k H)) = ⊤ ∧
  Subsingleton (NumberTheory.FirstCohomology H (ThorneAdequacy.TrivialHMod k H)) ∧
  gsp4BigImgSp4LieFixed H = ⊥

/-- **Main Theorem (Dickson--Guralnick--Thorne Adequacy for $\mathrm{Sp}_4(k)$ at $\ell \ge 11$)**:
over any field `k` of prime characteristic $\ell \ge 11$, `gsp4BigImgSp4Subgroup k` satisfies
`Gsp4BigImgIsSymplecticThorneAdequate k`. -/
theorem gsp4BigImg_thorneAdequate_sp4 {k : Type*} [Field k] {ℓ : ℕ} [CharP k ℓ] (h11 : 11 ≤ ℓ) :
    Gsp4BigImgIsSymplecticThorneAdequate k (gsp4BigImgSp4Subgroup k) := by
  obtain ⟨h2, h3, _, h5, _, h7, hnd⟩ := gsp4BigImg_char_guards_of_ge_eleven (k := k) h11
  let a : kˣ := Units.mk0 (2 : k) h2
  let b : kˣ := Units.mk0 (3 : k) h3
  have hinj := gsp4BigImg_torusDiag_two_three_injective h2 h3 h5
  obtain ⟨hproj, hlie, _⟩ := gsp4BigImg_span_spectralProjectors_and_sp4Lie h2 h3 h5 h7 le_rfl
  exact ⟨gsp4BigImg_sp4Subgroup_le_gsp4 k, hnd,
    ⟨gsp4BigImgTorusMat a b, gsp4BigImg_torusMat_mem_sp4 a b,
      (gsp4BigImg_torusMat_isSplitRegularSemisimple hinj).1⟩,
    hproj, hlie, (gsp4BigImg_sp4_perfect_and_h1_trivial k h2 h3).2,
    gsp4BigImg_fixedPoints_sp4Lie_eq_bot h2 hinj le_rfl⟩

/-- **Main Theorem (Big-Image Adequacy for Regular-Weight Odd-Similitude Subgroups $\mathrm{Sp}_4(k)
\le H \le \mathrm{GSp}_4(k)$ at $\ell \ge 11$)**: over any finite field `k` of characteristic
$\ell \ge 11$, every subgroup $H$ between $\mathrm{Sp}_4(k)$ and $\mathrm{GSp}_4(k)$ (in particular
$\mathrm{GSp}_4(k)$ itself) satisfies `Gsp4BigImgIsSymplecticThorneAdequate k H`. -/
theorem gsp4BigImg_thorneAdequate_of_sp4_le_finite {k : Type*} [Field k] [Finite k]
    {ℓ : ℕ} [CharP k ℓ] (h11 : 11 ≤ ℓ)
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)}
    (hsp : gsp4BigImgSp4Subgroup k ≤ H) (hgsp : H ≤ gsp4BigImgGsp4Subgroup k) :
    Gsp4BigImgIsSymplecticThorneAdequate k H := by
  obtain ⟨h2, h3, _, h5, _, h7, hnd⟩ := gsp4BigImg_char_guards_of_ge_eleven (k := k) h11
  let a : kˣ := Units.mk0 (2 : k) h2
  let b : kˣ := Units.mk0 (3 : k) h3
  have hinj := gsp4BigImg_torusDiag_two_three_injective h2 h3 h5
  obtain ⟨hproj, hlie, _⟩ := gsp4BigImg_span_spectralProjectors_and_sp4Lie h2 h3 h5 h7 hsp
  exact ⟨hgsp, hnd,
    ⟨gsp4BigImgTorusMat a b, hsp (gsp4BigImg_torusMat_mem_sp4 a b),
      (gsp4BigImg_torusMat_isSplitRegularSemisimple hinj).1⟩,
    hproj, hlie, gsp4BigImg_h1_trivial_of_sp4_le_gsp4_finite h2 h3 hsp hgsp,
    gsp4BigImg_fixedPoints_sp4Lie_eq_bot h2 hinj hsp⟩

/-- **Structural Consequences of Symplectic Thorne Adequacy**: any subgroup
$H \le \mathrm{GSp}_4(k)$ satisfying `Gsp4BigImgIsSymplecticThorneAdequate k H` acts irreducibly
on $k^4$, has scalar centralizer, and satisfies Thorne's spectral projector avoidance on
$\mathfrak{sp}_4(k)$. -/
theorem gsp4BigImg_thorneAdequate_consequences {k : Type*} [Field k]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)}
    (hH : Gsp4BigImgIsSymplecticThorneAdequate k H) :
    (∀ W : Submodule k (Fin 4 → k), (∀ g ∈ H, ∀ v ∈ W, g.1.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ C : Matrix (Fin 4) (Fin 4) k, (∀ g ∈ H, g.1 * C = C * g.1) →
        ∃ c : k, C = Matrix.scalar (Fin 4) c) ∧
      (∀ ψ : gsp4BigImgSp4Lie k, ψ ≠ 0 →
        ∃ g ∈ H, ∃ α : k, ∃ e : Matrix (Fin 4) (Fin 4) k,
          RegularSemisimpleProjector.IsSplitRegularSemisimple k g.1 ∧
          RegularSemisimpleProjector.IsSpectralIdempotentOf g.1 e α ∧
          (e * ψ.1).trace ≠ 0 ∧
          gsp4BigImgTracePairing k (gsp4BigImgSp4LieProj k e) ψ ≠ 0) := by
  have h2 : (2 : k) ≠ 0 := (gsp4BigImg_tracePairing_nondegenerate_iff k).mp hH.2.1
  have hspanH : Submodule.span k {A : Matrix (Fin 4) (Fin 4) k | ∃ g ∈ H, A = g.1} = ⊤ := by
    rw [eq_top_iff]
    have hle : Submodule.span k (RegularSemisimpleProjector.spectralIdempotentSet k
        (gsp4BigImgRegSemisimpleCarrier k H)) ≤
        Submodule.span k {A : Matrix (Fin 4) (Fin 4) k | ∃ g ∈ H, A = g.1} := by
      refine Submodule.span_le.mpr ?_
      rintro e ⟨A, ⟨g, hg, rfl, _⟩, _, he⟩
      have hadj : e ∈ (Polynomial.aeval (R := k) g.1).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval k g.1]
        exact he.2.2.2
      rcases hadj with ⟨p, rfl⟩
      clear he
      change Polynomial.aeval g.1 p ∈ _
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
      | monomial m c =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ c
          (Submodule.subset_span ⟨g ^ m, pow_mem hg m, by rw [Units.val_pow_eq_pow_val]⟩)
    rw [hH.2.2.2.1] at hle
    exact hle
  refine ⟨fun W hW ↦ ?_, fun C hC ↦ ?_, fun ψ hψ ↦ ?_⟩
  · refine or_iff_not_imp_left.mpr fun hne ↦ eq_top_iff.mpr fun w _ ↦ ?_
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    let ev : Matrix (Fin 4) (Fin 4) k →ₗ[k] (Fin 4 → k) :=
      ⟨⟨fun A ↦ A.mulVec v, fun A B ↦ Matrix.add_mulVec A B v⟩, fun c A ↦ Matrix.smul_mulVec c A v⟩
    have htop : (⊤ : Submodule k (Matrix (Fin 4) (Fin 4) k)) ≤ W.comap ev :=
      hspanH ▸ Submodule.span_le.mpr (by rintro _ ⟨g, hg, rfl⟩; exact hW g hg v hvW)
    let M : Matrix (Fin 4) (Fin 4) k := Matrix.of fun i j ↦ if j = j₀ then w i * (v j₀)⁻¹ else 0
    have hMw : M.mulVec v = w := funext fun i ↦ by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
    exact hMw ▸ htop Submodule.mem_top
  · exact ThorneAdequacy.eq_scalar_of_commute_of_span_eq_top hspanH C
      (by rintro _ ⟨g, hg, rfl⟩; exact hC g hg)
  · have hψ0 : ψ.1 ≠ 0 := fun h0 ↦ hψ (Subtype.ext h0)
    have hspanProj : Submodule.span k (RegularSemisimpleProjector.spectralIdempotentSet k
        (gsp4BigImgRegSemisimpleCarrier k H)) = ⊤ := hH.2.2.2.1
    by_contra! hall
    let trPsi : Matrix (Fin 4) (Fin 4) k →ₗ[k] k :=
      (Matrix.traceLinearMap (Fin 4) k k).comp (LinearMap.mulRight k ψ.1)
    have hle : Submodule.span k (RegularSemisimpleProjector.spectralIdempotentSet k
        (gsp4BigImgRegSemisimpleCarrier k H)) ≤ LinearMap.ker trPsi :=
      Submodule.span_le.mpr fun e ⟨A, ⟨g, hg, hAg, hreg⟩, α, he⟩ ↦ by
        change (e * ψ.1).trace = 0
        by_contra htr
        have hprojTr : gsp4BigImgTracePairing k (gsp4BigImgSp4LieProj k e) ψ ≠ 0 := by
          rw [gsp4BigImg_tracePairing_apply, Matrix.trace_mul_comm,
            (gsp4BigImg_sp4LieProj_self_and_trace h2 ψ e).2, Matrix.trace_mul_comm]
          exact htr
        exact hprojTr (hall g hg α e (hAg ▸ hreg) (hAg ▸ he) htr)
    rw [hspanProj] at hle
    exact hψ0 (Matrix.ext_iff_trace_mul_left.mpr fun X ↦
      by simpa [trPsi] using hle (Submodule.mem_top : X ∈ ⊤))

/-- **Mazur--Schlessinger $(H_4)$ Bridge for Big-Image Symplectic Representations**: if
$\rho_0 : G \to \mathrm{GL}_4(k)$ has image containing a subgroup satisfying
`Gsp4BigImgIsSymplecticThorneAdequate k H`, then $\rho_0$ has scalar centralizer and
`GaloisDeformation.deformationFunctor ρ₀` satisfies Schlessinger's Condition $(H_4)$. -/
theorem gsp4BigImg_h4_of_symplecticThorneAdequate {Λ k G : Type*} [CommRing Λ] [Field k]
    [Algebra Λ k] [Group G] {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k}
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) k)}
    (hH : Gsp4BigImgIsSymplecticThorneAdequate k H) (hle : H ≤ ρ₀.range) :
    GaloisDeformation.HasScalarCentralizer ρ₀ ∧
      TauCeti.Deformation.SatisfiesH4 (GaloisDeformation.deformationFunctor (Λ := Λ) ρ₀) := by
  have hscal : GaloisDeformation.HasScalarCentralizer ρ₀ :=
    GaloisDeformation.hasScalarCentralizer_iff.mpr fun C hC ↦
      (gsp4BigImg_thorneAdequate_consequences hH).2.1 C fun g hg ↦ by
        obtain ⟨x, hx⟩ := hle hg
        simpa only [hx] using hC x
  exact ⟨hscal, GaloisDeformation.satisfiesH4_deformationFunctor_of_hasScalarCentralizer hscal⟩

end RegularSemisimpleSpanningAndAdequacy

/-! ### 3. Ground Realizations at $\ell = 11, 19$ and Sharpness at $\ell = 2, 3, 5$ -/

section GroundRealizationsAndSharpness

/-- **Ground Realization at $\ell = 11$ ($0$-hypothesis)**: over $\mathbb{F}_{11}$, with $a = 2$
and $b = 3$, the diagonal symplectic torus element $\mathrm{diag}(2, 3, 6, 4) \in
\mathrm{Sp}_4(\mathbb{F}_{11})$ has $4$ pairwise distinct eigenvalues `{2, 3, 6, 4}` and
$2$-dimensional Cartan centralizer inside the $10$-dimensional Lie algebra
$\mathfrak{sp}_4(\mathbb{F}_{11})$, the trace pairing is nondegenerate, and both
$\mathrm{Sp}_4(\mathbb{F}_{11})$ and $\mathrm{GSp}_4(\mathbb{F}_{11})$ are symplectic
Thorne-adequate. -/
theorem gsp4BigImg_ground_realization_eleven :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let u2 : (ZMod 11)ˣ := Units.mk0 (2 : ZMod 11) (by decide)
    let u3 : (ZMod 11)ˣ := Units.mk0 (3 : ZMod 11) (by decide)
    gsp4BigImgTorusDiag u2 u3 = ![2, 3, 6, 4] ∧
      Function.Injective (gsp4BigImgTorusDiag u2 u3) ∧
      Module.finrank (ZMod 11) (gsp4BigImgSp4Lie (ZMod 11)) = 10 ∧
      (gsp4BigImgTracePairing (ZMod 11)).Nondegenerate ∧
      Module.finrank (ZMod 11)
        (gsp4BigImgCentralizerInSp4Lie (ZMod 11) (gsp4BigImgTorusMat u2 u3)) = 2 ∧
      Gsp4BigImgIsSymplecticThorneAdequate (ZMod 11) (gsp4BigImgSp4Subgroup (ZMod 11)) ∧
      Gsp4BigImgIsSymplecticThorneAdequate (ZMod 11) (gsp4BigImgGsp4Subgroup (ZMod 11)) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let u2 : (ZMod 11)ˣ := Units.mk0 (2 : ZMod 11) (by decide)
  let u3 : (ZMod 11)ˣ := Units.mk0 (3 : ZMod 11) (by decide)
  have hdiag : gsp4BigImgTorusDiag u2 u3 = ![2, 3, 6, 4] := by
    have h2inv : ((u2⁻¹ : (ZMod 11)ˣ) : ZMod 11) = 6 := by
      apply mul_left_cancel₀ (show (2 : ZMod 11) ≠ 0 by decide)
      calc
        (2 : ZMod 11) * ((u2⁻¹ : (ZMod 11)ˣ) : ZMod 11) = 1 := Units.mul_inv u2
        _ = (2 : ZMod 11) * 6 := by decide
    have h3inv : ((u3⁻¹ : (ZMod 11)ˣ) : ZMod 11) = 4 := by
      apply mul_left_cancel₀ (show (3 : ZMod 11) ≠ 0 by decide)
      calc
        (3 : ZMod 11) * ((u3⁻¹ : (ZMod 11)ˣ) : ZMod 11) = 1 := Units.mul_inv u3
        _ = (3 : ZMod 11) * 4 := by decide
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2inv
    · exact h3inv
  have hinj : Function.Injective (gsp4BigImgTorusDiag u2 u3) :=
    gsp4BigImg_torusDiag_two_three_injective (by decide) (by decide) (by decide)
  exact ⟨hdiag, hinj, gsp4BigImg_finrank_sp4Lie (ZMod 11),
    (gsp4BigImg_tracePairing_nondegenerate_iff (ZMod 11)).mpr (by decide),
    (gsp4BigImg_centralizer_regSemisimple_torus_eq_cartan hinj).2,
    gsp4BigImg_thorneAdequate_sp4 (ℓ := 11) (by omega),
    gsp4BigImg_thorneAdequate_of_sp4_le_finite (ℓ := 11) (by omega)
      (gsp4BigImg_sp4Subgroup_le_gsp4 (ZMod 11)) le_rfl⟩

/-- **Ground Realization at $\ell = 19$ ($0$-hypothesis)**: over $\mathbb{F}_{19}$, with $a = 2$
and $b = 3$, `diag(2, 3, 10, 13) ∈ Sp_4(𝔽_19)` has $4$ pairwise distinct eigenvalues, Cartan
centralizer of dimension $2$, nondegenerate trace pairing on the $10$-dimensional Lie algebra, and
both $\mathrm{Sp}_4(\mathbb{F}_{19})$ and $\mathrm{GSp}_4(\mathbb{F}_{19})$ are symplectic
Thorne-adequate. -/
theorem gsp4BigImg_ground_realization_nineteen :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    let u2 : (ZMod 19)ˣ := Units.mk0 (2 : ZMod 19) (by decide)
    let u3 : (ZMod 19)ˣ := Units.mk0 (3 : ZMod 19) (by decide)
    gsp4BigImgTorusDiag u2 u3 = ![2, 3, 10, 13] ∧
      Function.Injective (gsp4BigImgTorusDiag u2 u3) ∧
      Module.finrank (ZMod 19) (gsp4BigImgSp4Lie (ZMod 19)) = 10 ∧
      (gsp4BigImgTracePairing (ZMod 19)).Nondegenerate ∧
      Module.finrank (ZMod 19)
        (gsp4BigImgCentralizerInSp4Lie (ZMod 19) (gsp4BigImgTorusMat u2 u3)) = 2 ∧
      Gsp4BigImgIsSymplecticThorneAdequate (ZMod 19) (gsp4BigImgSp4Subgroup (ZMod 19)) ∧
      Gsp4BigImgIsSymplecticThorneAdequate (ZMod 19) (gsp4BigImgGsp4Subgroup (ZMod 19)) := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  let u2 : (ZMod 19)ˣ := Units.mk0 (2 : ZMod 19) (by decide)
  let u3 : (ZMod 19)ˣ := Units.mk0 (3 : ZMod 19) (by decide)
  have hdiag : gsp4BigImgTorusDiag u2 u3 = ![2, 3, 10, 13] := by
    have h2inv : ((u2⁻¹ : (ZMod 19)ˣ) : ZMod 19) = 10 := by
      apply mul_left_cancel₀ (show (2 : ZMod 19) ≠ 0 by decide)
      calc
        (2 : ZMod 19) * ((u2⁻¹ : (ZMod 19)ˣ) : ZMod 19) = 1 := Units.mul_inv u2
        _ = (2 : ZMod 19) * 10 := by decide
    have h3inv : ((u3⁻¹ : (ZMod 19)ˣ) : ZMod 19) = 13 := by
      apply mul_left_cancel₀ (show (3 : ZMod 19) ≠ 0 by decide)
      calc
        (3 : ZMod 19) * ((u3⁻¹ : (ZMod 19)ˣ) : ZMod 19) = 1 := Units.mul_inv u3
        _ = (3 : ZMod 19) * 13 := by decide
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2inv
    · exact h3inv
  have hinj : Function.Injective (gsp4BigImgTorusDiag u2 u3) :=
    gsp4BigImg_torusDiag_two_three_injective (by decide) (by decide) (by decide)
  exact ⟨hdiag, hinj, gsp4BigImg_finrank_sp4Lie (ZMod 19),
    (gsp4BigImg_tracePairing_nondegenerate_iff (ZMod 19)).mpr (by decide),
    (gsp4BigImg_centralizer_regSemisimple_torus_eq_cartan hinj).2,
    gsp4BigImg_thorneAdequate_sp4 (ℓ := 19) (by omega),
    gsp4BigImg_thorneAdequate_of_sp4_le_finite (ℓ := 19) (by omega)
      (gsp4BigImg_sp4Subgroup_le_gsp4 (ZMod 19)) le_rfl⟩

/-- **Sharpness at $\ell = 2$**: in characteristic $2$, the trace pairing on
$\mathfrak{sp}_4(\mathbb{F}_2)$ is degenerate (with explicit nonzero radical witness), and
`Sp_4(𝔽_2)` is not symplectic Thorne-adequate. -/
theorem gsp4BigImg_sharpness_char_two :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    ¬ (gsp4BigImgTracePairing (ZMod 2)).Nondegenerate ∧
      ¬ Gsp4BigImgIsSymplecticThorneAdequate (ZMod 2) (gsp4BigImgSp4Subgroup (ZMod 2)) ∧
      Fintype.card (ZMod 2)ˣ = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hdeg : ¬ (gsp4BigImgTracePairing (ZMod 2)).Nondegenerate := by
    rw [gsp4BigImg_tracePairing_nondegenerate_iff]
    decide
  exact ⟨hdeg, fun h ↦ hdeg h.2.1, by decide⟩

/-- **Sharpness at $\ell = 3$**: over $\mathbb{F}_3$, `|𝔽_3ˣ| = 2 < 4`, so no injective
$4$-tuple of nonzero elements exists in `(ZMod 3)ˣ`, no split regular semisimple matrix exists in
$M_4(\mathbb{F}_3)$, and `Sp_4(𝔽_3)` fails symplectic Thorne adequacy. -/
theorem gsp4BigImg_sharpness_char_three :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    Fintype.card (ZMod 3)ˣ = 2 ∧
      (¬ ∃ d : Fin 4 → (ZMod 3)ˣ, Function.Injective d) ∧
      (¬ ∃ A : Matrix (Fin 4) (Fin 4) (ZMod 3),
        RegularSemisimpleProjector.IsSplitRegularSemisimple (ZMod 3) A) ∧
      ¬ Gsp4BigImgIsSymplecticThorneAdequate (ZMod 3) (gsp4BigImgSp4Subgroup (ZMod 3)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 3)ˣ = 2 := by decide
  have hno_units : ¬ ∃ d : Fin 4 → (ZMod 3)ˣ, Function.Injective d := by
    rintro ⟨d, hd⟩
    have hle := Fintype.card_le_of_injective d hd
    rw [Fintype.card_fin, hcard] at hle
    omega
  have hno_reg : ¬ ∃ A : Matrix (Fin 4) (Fin 4) (ZMod 3),
      RegularSemisimpleProjector.IsSplitRegularSemisimple (ZMod 3) A := by
    rintro ⟨_, _, d, hd, _⟩
    have hle := Fintype.card_le_of_injective d hd
    rw [Fintype.card_fin, ZMod.card 3] at hle
    omega
  exact ⟨hcard, hno_units, hno_reg, fun h ↦ by
    obtain ⟨g, _, hreg⟩ := h.2.2.1
    exact hno_reg ⟨g.1, hreg⟩⟩

/-- **Sharpness at $\ell = 5$**: even though `|𝔽_5ˣ| = 4`, the self-inverse elements `{1, 4}`
leave only one inverse pair `{2, 3}`, so NO split diagonal symplectic torus element
`diag(a, b, a⁻¹, b⁻¹) ∈ Sp_4(𝔽_5)` has $4$ pairwise distinct eigenvalues. -/
theorem gsp4BigImg_sharpness_char_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    Fintype.card (ZMod 5)ˣ = 4 ∧
      ¬ ∃ a b : (ZMod 5)ˣ, Function.Injective (gsp4BigImgTorusDiag a b) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, ?_⟩
  rintro ⟨a, b, hinj⟩
  obtain ⟨hab, haa, habi, hbai, hbb⟩ := (gsp4BigImg_torusDiag_injective_iff a b).mp hinj
  revert a b hab haa habi hbai hbb
  decide

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
