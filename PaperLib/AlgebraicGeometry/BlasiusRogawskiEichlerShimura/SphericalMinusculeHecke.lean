module

public import PaperLib.NumberTheory.Hecke.AntiInvolution
public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Uniformizer

import Mathlib.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Minuscule Spherical Hecke Operators and Contragredient Involution for $\mathrm{GL}_n$

Building directly on the canonical local-field Iwasawa/Cartan infrastructure
`Matrix.GeneralLinearGroup.integralSubgroup`,
`Matrix.GeneralLinearGroup.isHeckeTriple_integralSubgroup`,
`Matrix.GeneralLinearGroup.cartanDiag`, and `HeckeAntiInvolution.inv`, this module constructs the
minuscule spherical Hecke operators $T_\varpi^{(j)} \in \mathcal{H}(\mathrm{GL}_n(F),
\mathrm{GL}_n(\mathcal{O}_F); R)$, proves that $T_\varpi^{(n)}$ is a unit with explicit inverse
$[K_F \varpi_n^{-1} K_F]$, and proves the conjugate-contragredient anti-involution formula
$\iota_{\mathrm{inv}}(T_\varpi^{(j)}) = (T_\varpi^{(n)})^{-1} T_\varpi^{(n - j)}$ for all
$0 \le j \le n$, all strictly from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Matrix.GeneralLinearGroup.minusculeCoweight`: the $j$-th minuscule coweight
  $(1,\dots,1,0,\dots,0)$ in `Multiplicative (Fin n → ℤ)`.
* `Matrix.GeneralLinearGroup.minusculeDiag`: the minuscule diagonal matrix
  `cartanDiag ϖ (minusculeCoweight n j)` in `GL (Fin n) F`.
* `Matrix.GeneralLinearGroup.minusculeHeckeElem`: the minuscule spherical Hecke operator
  $T_\varpi^{(j)}$.
* `Matrix.GeneralLinearGroup.mul_central_single`,
  `Matrix.GeneralLinearGroup.isUnit_minusculeHeckeElem_top`: central double-coset action and
  invertibility of $T_\varpi^{(n)}$.
* `Matrix.GeneralLinearGroup.sphericalInv_minusculeHeckeElem`: exact contragredient Hecke
  identity $\iota_{\mathrm{inv}}(T_\varpi^{(j)}) = (T_\varpi^{(n)})^{-1} T_\varpi^{(n - j)}$
  for all $j \le n$.
* `Matrix.GeneralLinearGroup.exists_sphericalMinuscule_gl2_padic_witness`,
  `Matrix.GeneralLinearGroup.exists_sphericalMinuscule_gl3_contragredient_witness`: non-vacuity
  witnesses on $\mathrm{GL}_2(\mathbb{Q}_2)$ and $\mathrm{GL}_3(\mathbb{Q}_5)$.
-/

public section

open Finset ValuativeRel IsNonarchimedeanLocalField Matrix
open scoped HeckeCosetModule

namespace Matrix.GeneralLinearGroup

section MinusculeCoweights

/-- The `j`-th minuscule coweight `(1, ..., 1, 0, ..., 0)` (with `j` ones and `n - j` zeros)
in `Multiplicative (Fin n → ℤ)`. -/
@[expose] def minusculeCoweight (n j : ℕ) : Multiplicative (Fin n → ℤ) :=
  Multiplicative.ofAdd fun i : Fin n ↦ if (i : ℕ) < j then (1 : ℤ) else 0

theorem minusculeCoweight_def (n j : ℕ) :
    minusculeCoweight n j =
      Multiplicative.ofAdd (fun i : Fin n ↦ if (i : ℕ) < j then (1 : ℤ) else 0) :=
  rfl

@[simp, grind =]
theorem toAdd_minusculeCoweight_apply (n j : ℕ) (i : Fin n) :
    Multiplicative.toAdd (minusculeCoweight n j) i = if (i : ℕ) < j then (1 : ℤ) else 0 :=
  rfl

@[simp, grind =]
theorem minusculeCoweight_zero (n : ℕ) : minusculeCoweight n 0 = 1 := by
  ext i
  simp

@[simp]
theorem minusculeCoweight_self (n : ℕ) :
    minusculeCoweight n n = Multiplicative.ofAdd (fun _ : Fin n ↦ (1 : ℤ)) := by
  ext i
  simp [i.isLt]

end MinusculeCoweights

section MinusculeDiag

variable {F : Type*} [Field F]

/-- The `j`-th minuscule diagonal matrix `diag(ϖ, ..., ϖ, 1, ..., 1)` with `j` copies of `ϖ`,
defined directly via `Matrix.GeneralLinearGroup.cartanDiag`. -/
@[expose] def minusculeDiag {n : ℕ} (ϖ : Fˣ) (j : ℕ) : GL (Fin n) F :=
  cartanDiag ϖ (minusculeCoweight n j)

theorem minusculeDiag_def {n : ℕ} (ϖ : Fˣ) (j : ℕ) :
    minusculeDiag ϖ j = cartanDiag ϖ (minusculeCoweight n j) :=
  rfl

@[simp, grind =]
theorem coe_minusculeDiag {n : ℕ} (ϖ : Fˣ) (j : ℕ) :
    (minusculeDiag (n := n) ϖ j : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < j then (ϖ : F) else 1 := by
  ext i k
  rw [minusculeDiag_def, coe_cartanDiag]
  simp only [Matrix.diagonal_apply, toAdd_minusculeCoweight_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem minusculeDiag_zero {n : ℕ} (ϖ : Fˣ) :
    (minusculeDiag (n := n) ϖ 0) = 1 := by
  rw [minusculeDiag_def, minusculeCoweight_zero, cartanDiag_one]

theorem minusculeDiag_self {n : ℕ} (ϖ : Fˣ) :
    (minusculeDiag (n := n) ϖ n) = Matrix.GeneralLinearGroup.scalar (Fin n) ϖ := by
  ext i k
  simp [coe_minusculeDiag, Matrix.diagonal_apply, Matrix.scalar_apply]

end MinusculeDiag

section SphericalHeckeMinuscule

variable (F : Type*) [Field F] [ValuativeRel F]

/-- The `j`-th minuscule spherical Hecke operator
`T_ϖ^{(j)} ∈ 𝕋(⊤, integralSubgroup (Fin n) 𝒪[F], R)` for `0 ≤ j ≤ n`, and `0` for `j > n`. -/
noncomputable def minusculeHeckeElem (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] (j : ℕ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R :=
  if _hj : j ≤ n then
    HeckeCosetModule.single R
      (HeckeCoset.mk (integralSubgroup (Fin n) (𝒪[F] : Subring F))
        (integralSubgroup (Fin n) (𝒪[F] : Subring F))
        ⟨minusculeDiag ϖ j, Submonoid.mem_top _⟩) 1
  else 0

theorem minusculeHeckeElem_of_le (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] {j : ℕ} (hj : j ≤ n) :
    minusculeHeckeElem F R (n := n) ϖ j =
      HeckeCosetModule.single R
        (HeckeCoset.mk (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          ⟨minusculeDiag ϖ j, Submonoid.mem_top _⟩) 1 := by
  simp [minusculeHeckeElem, hj]

@[simp, grind =]
theorem minusculeHeckeElem_zero (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    minusculeHeckeElem F R (n := n) ϖ 0 = 1 := by
  rw [minusculeHeckeElem_of_le F R ϖ (Nat.zero_le n), HeckeCosetModule.one_def,
    HeckeCoset.one_def]
  simp

@[simp]
theorem minusculeHeckeElem_of_gt (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] {j : ℕ} (hj : n < j) :
    minusculeHeckeElem F R (n := n) ϖ j = 0 := by
  simp [minusculeHeckeElem, show ¬ j ≤ n by omega]

/-- Left multiplication by a central element `c ∈ center G` on `𝕋(⊤, H, R)` acts by coset
translation `single R [c] 1 * single R D 1 = single R [c * D.rep] 1`. -/
theorem mul_central_single {G : Type*} [Group G] (H : Subgroup G)
    [IsHeckeTriple (⊤ : Submonoid G) H H] (R : Type*) [CommSemiring R] {c : G}
    (hc : c ∈ Subgroup.center G) (D : HeckeCoset (⊤ : Submonoid G) H H) :
    HeckeCosetModule.single R (HeckeCoset.mk H H ⟨c, Submonoid.mem_top c⟩) 1 *
        HeckeCosetModule.single R D 1 =
      HeckeCosetModule.single R
        (HeckeCoset.mk H H ⟨c * (D.rep : G), Submonoid.mem_top _⟩) 1 := by
  let Dc : HeckeCoset (⊤ : Submonoid G) H H := HeckeCoset.mk H H ⟨c, Submonoid.mem_top c⟩
  let DcD : HeckeCoset (⊤ : Submonoid G) H H :=
    HeckeCoset.mk H H ⟨c * (D.rep : G), Submonoid.mem_top _⟩
  have hc_comm : ∀ g : G, g * c = c * g := fun g ↦ Subgroup.mem_center_iff.mp hc g
  have hrep_Dc : ∃ h₁ ∈ H, ∃ h₂ ∈ H, (Dc.rep : G) = h₁ * c * h₂ := by
    have hmem : (Dc.rep : G) ∈ DoubleCoset.doubleCoset c (H : Set G) H := by
      rw [← HeckeCoset.toSet_mk ⟨c, Submonoid.mem_top c⟩]
      exact HeckeCoset.rep_mem Dc
    exact DoubleCoset.mem_doubleCoset.mp hmem
  have horb_c : ∀ β : (⊤ : Submonoid G),
      HeckeCoset.smulOrbit H Dc.rep β =
        {HeckeCoset.mk ⊥ H ⟨(β : G) * c, Submonoid.mem_top _⟩} := by
    intro β
    ext z
    rw [← HeckeCoset.mk_rep z]
    set ξ := z.rep
    rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Finset.mem_singleton, eq_comm,
      HeckeCoset.mk_bot_eq_mk_bot]
    obtain ⟨h₁, hh₁, h₂, hh₂, hDc_eq⟩ := hrep_Dc
    rw [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      have hinv : ((β : G) * c)⁻¹ * (ξ : G) = a * h₁ * h₂ * b := by
        calc ((β : G) * c)⁻¹ * (ξ : G)
            = c⁻¹ * ((β : G)⁻¹ * (ξ : G)) := by group
          _ = c⁻¹ * (a * (h₁ * c * h₂) * b) := by rw [hab, hDc_eq]
          _ = c⁻¹ * (c * (a * h₁ * h₂ * b)) := by
            congr 1
            calc a * (h₁ * c * h₂) * b
                = a * (h₁ * (c * h₂)) * b := by group
              _ = a * (h₁ * (h₂ * c)) * b := by rw [hc_comm h₂]
              _ = (a * h₁ * h₂) * (c * b) := by group
              _ = (a * h₁ * h₂) * (b * c) := by rw [hc_comm b]
              _ = (a * h₁ * h₂ * b) * c := by group
              _ = c * (a * h₁ * h₂ * b) := hc_comm _
          _ = a * h₁ * h₂ * b := inv_mul_cancel_left c _
      change ((β : G) * c)⁻¹ * (ξ : G) ∈ H
      rw [hinv]
      exact H.mul_mem (H.mul_mem (H.mul_mem ha hh₁) hh₂) hb
    · intro hmem
      have hmem' : ((β : G) * c)⁻¹ * (ξ : G) ∈ H := hmem
      refine ⟨h₁⁻¹, H.inv_mem hh₁, h₂⁻¹ * (((β : G) * c)⁻¹ * (ξ : G)),
        H.mul_mem (H.inv_mem hh₂) hmem', ?_⟩
      rw [hDc_eq]
      calc (β : G)⁻¹ * (ξ : G)
          = c * (((β : G) * c)⁻¹ * (ξ : G)) := by group
        _ = h₁⁻¹ * (h₁ * c * h₂) * (h₂⁻¹ * (((β : G) * c)⁻¹ * (ξ : G))) := by group
  apply MulOpposite.op_injective
  refine eq_of_smul_eq_smul (α := LeftCosetModule (⊤ : Submonoid G) H R) fun m ↦ ?_
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ h₁ h₂ => simp only [smul_add, h₁, h₂]
  | single q a =>
    rw [MulOpposite.op_mul, mul_smul]
    change MulOpposite.op (HeckeCosetModule.single R D 1) •
        (MulOpposite.op (HeckeCosetModule.single R Dc 1) •
          (Finsupp.single q a : LeftCosetModule (⊤ : Submonoid G) H R)) =
      MulOpposite.op (HeckeCosetModule.single R DcD 1) •
        (Finsupp.single q a : LeftCosetModule (⊤ : Submonoid G) H R)
    rw [LeftCosetModule.single_smul_single, LeftCosetModule.single_smul_single, horb_c q.rep,
      Finset.sum_singleton, LeftCosetModule.single_smul_single]
    simp only [mul_one]
    congr 1
    ext z
    rw [← HeckeCoset.mk_rep z]
    set ξ := z.rep
    rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, HeckeCoset.mk_bot_mem_smulOrbit_iff]
    have hDcD_set : DoubleCoset.doubleCoset (DcD.rep : G) (H : Set G) H =
        DoubleCoset.doubleCoset (c * (D.rep : G)) (H : Set G) H := by
      rw [← HeckeCoset.toSet_mk ⟨c * (D.rep : G), Submonoid.mem_top _⟩,
        ← HeckeCoset.toSet_mk DcD.rep, HeckeCoset.mk_rep DcD]
    rw [hDcD_set]
    have hrep_c : ∃ h ∈ H,
        ((HeckeCoset.mk ⊥ H ⟨(q.rep : G) * c, Submonoid.mem_top _⟩).rep : G) =
          (q.rep : G) * c * h := by
      have hmem := HeckeCoset.inv_rep_mul_mem (H := H) ⟨(q.rep : G) * c, Submonoid.mem_top _⟩
      refine ⟨(((HeckeCoset.mk ⊥ H ⟨(q.rep : G) * c, Submonoid.mem_top _⟩).rep : G)⁻¹ *
        ((q.rep : G) * c))⁻¹, H.inv_mem hmem, ?_⟩
      group
    obtain ⟨h₀, hh₀, hh₀_eq⟩ := hrep_c
    rw [hh₀_eq]
    simp only [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨h₀ * x, H.mul_mem hh₀ hx, y, hy, ?_⟩
      have h1 : (q.rep : G)⁻¹ * (ξ : G) = c * (h₀ * (x * (D.rep : G) * y)) := by
        calc (q.rep : G)⁻¹ * (ξ : G)
            = c * (c⁻¹ * ((q.rep : G)⁻¹ * (ξ : G))) := by group
          _ = c * (h₀ * (((q.rep : G) * c * h₀)⁻¹ * (ξ : G))) := by group
          _ = c * (h₀ * (x * (D.rep : G) * y)) := by rw [hxy]
      rw [h1]
      calc c * (h₀ * (x * (D.rep : G) * y))
          = (c * (h₀ * x)) * (D.rep : G) * y := by group
        _ = ((h₀ * x) * c) * (D.rep : G) * y := by rw [hc_comm (h₀ * x)]
        _ = h₀ * x * (c * (D.rep : G)) * y := by group
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨h₀⁻¹ * x, H.mul_mem (H.inv_mem hh₀) hx, y, hy, ?_⟩
      calc ((q.rep : G) * c * h₀)⁻¹ * (ξ : G)
          = h₀⁻¹ * (c⁻¹ * ((q.rep : G)⁻¹ * (ξ : G))) := by group
        _ = h₀⁻¹ * (c⁻¹ * (x * (c * (D.rep : G)) * y)) := by rw [hxy]
        _ = h₀⁻¹ * (c⁻¹ * ((x * c) * (D.rep : G) * y)) := by group
        _ = h₀⁻¹ * (c⁻¹ * ((c * x) * (D.rep : G) * y)) := by rw [hc_comm x]
        _ = h₀⁻¹ * ((c⁻¹ * c) * x * (D.rep : G) * y) := by group
        _ = h₀⁻¹ * x * (D.rep : G) * y := by rw [inv_mul_cancel, one_mul]; group

/-- Multiplication by a central double coset `[HcH]` equals `[H(c * d)H]` directly on `[HdH]`. -/
theorem mul_central_single_mk {G : Type*} [Group G] (H : Subgroup G)
    [IsHeckeTriple (⊤ : Submonoid G) H H] (R : Type*) [CommSemiring R] {c : G}
    (hc : c ∈ Subgroup.center G) (d : G) :
    HeckeCosetModule.single R (HeckeCoset.mk H H ⟨c, Submonoid.mem_top c⟩) 1 *
        HeckeCosetModule.single R (HeckeCoset.mk H H ⟨d, Submonoid.mem_top d⟩) 1 =
      HeckeCosetModule.single R
        (HeckeCoset.mk H H ⟨c * d, Submonoid.mem_top _⟩) 1 := by
  let D : HeckeCoset (⊤ : Submonoid G) H H := HeckeCoset.mk H H ⟨d, Submonoid.mem_top d⟩
  rw [mul_central_single H R hc D]
  congr 1
  rw [HeckeCoset.eq_iff]
  change DoubleCoset.doubleCoset (c * (D.rep : G)) (H : Set G) H =
    DoubleCoset.doubleCoset (c * d) (H : Set G) H
  refine DoubleCoset.doubleCoset_eq_of_mem ?_
  have hmem : (D.rep : G) ∈ DoubleCoset.doubleCoset d (H : Set G) H := by
    rw [← HeckeCoset.toSet_mk ⟨d, Submonoid.mem_top d⟩]
    exact HeckeCoset.rep_mem D
  obtain ⟨h₁, hh₁, h₂, hh₂, hd⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  rw [DoubleCoset.mem_doubleCoset]
  refine ⟨h₁, hh₁, h₂, hh₂, ?_⟩
  rw [hd, show h₁ * (c * d) * h₂ = h₁ * (d * c) * h₂ from by
    rw [(Subgroup.mem_center_iff.mp hc d)],
    show h₁ * (d * c) * h₂ = (h₁ * d) * c * h₂ by group,
    show c * (h₁ * d * h₂) = (c * (h₁ * d)) * h₂ by group,
    ← (Subgroup.mem_center_iff.mp hc (h₁ * d))]

/-- The explicit inverse double coset `[K_F ϖ_n⁻¹ K_F]` of `T_ϖ^{(n)}`. -/
@[expose] noncomputable def minusculeHeckeElemTopInv (R : Type*) [CommSemiring R] {n : ℕ}
    (ϖ : Fˣ) :
    𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R :=
  HeckeCosetModule.single R
    (HeckeCoset.mk (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      ⟨(minusculeDiag ϖ n)⁻¹, Submonoid.mem_top _⟩) 1

theorem minusculeHeckeElemTopInv_def (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ) :
    minusculeHeckeElemTopInv F R (n := n) ϖ =
      HeckeCosetModule.single R
        (HeckeCoset.mk (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F))
          ⟨(minusculeDiag ϖ n)⁻¹, Submonoid.mem_top _⟩) 1 :=
  rfl

theorem minusculeHeckeElem_top_mul_inv (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    minusculeHeckeElem F R (n := n) ϖ n * minusculeHeckeElemTopInv F R (n := n) ϖ = 1 := by
  have hc : (minusculeDiag (n := n) ϖ n) ∈ Subgroup.center (GL (Fin n) F) := by
    rw [minusculeDiag_self]
    exact TauCeti.scalar_mem_center ϖ
  rw [minusculeHeckeElem_of_le F R ϖ (le_refl n), minusculeHeckeElemTopInv_def,
    mul_central_single_mk _ R hc, mul_inv_cancel, ← HeckeCoset.one_def,
    ← HeckeCosetModule.one_def]

theorem minusculeHeckeElem_top_inv_mul (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    minusculeHeckeElemTopInv F R (n := n) ϖ * minusculeHeckeElem F R (n := n) ϖ n = 1 := by
  have hc : (minusculeDiag (n := n) ϖ n) ∈ Subgroup.center (GL (Fin n) F) := by
    rw [minusculeDiag_self]
    exact TauCeti.scalar_mem_center ϖ
  have hcinv : (minusculeDiag (n := n) ϖ n)⁻¹ ∈ Subgroup.center (GL (Fin n) F) :=
    (Subgroup.center (GL (Fin n) F)).inv_mem hc
  rw [minusculeHeckeElem_of_le F R ϖ (le_refl n), minusculeHeckeElemTopInv_def,
    mul_central_single_mk _ R hcinv, inv_mul_cancel, ← HeckeCoset.one_def,
    ← HeckeCosetModule.one_def]

/-- The determinant-scalar minuscule operator `T_ϖ^{(n)}` is a unit in `𝕋(⊤, K_F, R)`. -/
theorem isUnit_minusculeHeckeElem_top (R : Type*) [CommSemiring R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    IsUnit (minusculeHeckeElem F R (n := n) ϖ n) :=
  ⟨⟨minusculeHeckeElem F R (n := n) ϖ n, minusculeHeckeElemTopInv F R (n := n) ϖ,
    minusculeHeckeElem_top_mul_inv F R ϖ, minusculeHeckeElem_top_inv_mul F R ϖ⟩, rfl⟩

end SphericalHeckeMinuscule

section ContragredientAntiInvolution

private def permMatrixGL (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    GL (Fin n) F where
  val := σ.permMatrix F
  inv := σ⁻¹.permMatrix F
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma permMatrixGL_val_apply (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    (permMatrixGL F σ).val i j = if σ i = j then 1 else 0 := by
  change (Equiv.Perm.permMatrix F σ i j) = _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private lemma permMatrixGL_mem_integralSubgroup (F : Type*) [Field F] [ValuativeRel F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    permMatrixGL F σ ∈ integralSubgroup (Fin n) (𝒪[F] : Subring F) := by
  rw [mem_integralSubgroup_iff]
  constructor <;> intro i j <;> change (Equiv.Perm.permMatrix F _ i j) ∈ (𝒪[F] : Subring F) <;>
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] <;> split_ifs <;>
    simp

private def revOrderPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private lemma revOrderPerm_apply {n : ℕ} (i : Fin n) : revOrderPerm n i = Fin.rev i := rfl

private lemma rev_lt_iff_not_lt_sub {n j : ℕ} (hj : j ≤ n) (i : Fin n) :
    (Fin.rev i : ℕ) < j ↔ ¬ ((i : ℕ) < n - j) := by
  rw [Fin.val_rev]
  omega

private lemma minusculeDiag_inv_conj_rev (F : Type*) [Field F] {n j : ℕ} (hj : j ≤ n) (ϖ : Fˣ) :
    permMatrixGL F (revOrderPerm n) * (minusculeDiag (n := n) ϖ j)⁻¹ *
        (permMatrixGL F (revOrderPerm n))⁻¹ =
      (minusculeDiag (n := n) ϖ n)⁻¹ * minusculeDiag (n := n) ϖ (n - j) := by
  let w₀ := revOrderPerm n
  let P := permMatrixGL F w₀
  have hinv_diag : ∀ k : ℕ, (minusculeDiag (n := n) ϖ k)⁻¹ =
      cartanDiag ϖ (minusculeCoweight n k)⁻¹ := fun k ↦ by
    rw [minusculeDiag_def, cartanDiag_inv]
  apply Units.ext
  ext a b
  have hPinv : ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (permMatrixGL F w₀⁻¹).val := rfl
  change (P.val * ((minusculeDiag (n := n) ϖ j)⁻¹).val * (P⁻¹).val) a b =
    (((minusculeDiag (n := n) ϖ n)⁻¹).val * (minusculeDiag (n := n) ϖ (n - j)).val) a b
  rw [hPinv, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (w₀ a)]
  · have hright : (((minusculeDiag (n := n) ϖ j)⁻¹).val *
        (permMatrixGL F w₀⁻¹).val) (w₀ a) b =
        (if (w₀ a : ℕ) < j then (ϖ⁻¹ : F) else 1) * (if a = b then 1 else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (w₀ a)]
      · have hinv_self : w₀⁻¹ (w₀ a) = a := by simp
        rw [permMatrixGL_val_apply, hinv_self, hinv_diag j, coe_cartanDiag,
          Matrix.diagonal_apply]
        simp only [↓reduceIte, toAdd_inv, Pi.neg_apply, toAdd_minusculeCoweight_apply]
        split_ifs <;> simp
      · intro m _ hm
        rw [hinv_diag j, coe_cartanDiag, Matrix.diagonal_apply]
        simp [hm.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [permMatrixGL_val_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, hright]
    rw [hinv_diag n, coe_cartanDiag, coe_minusculeDiag, Matrix.diagonal_mul_diagonal]
    simp only [toAdd_inv, Pi.neg_apply, toAdd_minusculeCoweight_apply, Matrix.diagonal_apply,
      a.isLt, ↓reduceIte]
    have hrev : (w₀ a : ℕ) < j ↔ ¬ ((a : ℕ) < n - j) := rev_lt_iff_not_lt_sub hj a
    by_cases hab : a = b
    · subst hab
      by_cases ha : (a : ℕ) < n - j
      · have hrev' : ¬ (w₀ a : ℕ) < j := by simp [hrev, ha]
        simp [ha, hrev']
      · have hrev' : (w₀ a : ℕ) < j := by simp [hrev, ha]
        simp [ha, hrev']
    · simp [hab]
  · intro m _ hm
    rw [permMatrixGL_val_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Canonical group-inversion anti-involution `g ↦ g⁻¹` on the spherical Hecke datum
`(⊤, integralSubgroup (Fin n) 𝒪[F])` of `GL_n(F)`. -/
@[expose] noncomputable def sphericalAntiInvolution (F : Type*) [Field F] [ValuativeRel F]
    (n : ℕ) :
    HeckeAntiInvolution (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) :=
  HeckeAntiInvolution.ofAmbient
    { toFun g := MulOpposite.op g⁻¹
      map_one' := MulOpposite.unop_injective inv_one
      map_mul' a b := by simp }
    inv_inv
    (fun _ hg ↦ (integralSubgroup (Fin n) (𝒪[F] : Subring F)).inv_mem hg)
    (fun _ _ ↦ Submonoid.mem_top _)

/-- **Conjugate-contragredient minuscule Hecke identity**: under `sphericalAntiInvolution F n`,
`(sphericalAntiInvolution F n).onHeckeRing R (T_ϖ^{(j)}) = (T_ϖ^{(n)})⁻¹ * T_ϖ^{(n - j)}`
for all `j ≤ n`. -/
theorem sphericalInv_minusculeHeckeElem (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommSemiring R] {n j : ℕ} (hj : j ≤ n) (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalAntiInvolution F n).onHeckeRing R
        (minusculeHeckeElem F R (n := n) ϖ j) =
      minusculeHeckeElemTopInv F R (n := n) ϖ *
        minusculeHeckeElem F R (n := n) ϖ (n - j) := by
  let K := integralSubgroup (Fin n) (𝒪[F] : Subring F)
  let ι₀ := sphericalAntiInvolution F n
  have hle : n - j ≤ n := Nat.sub_le n j
  rw [minusculeHeckeElem_of_le F R ϖ hj, minusculeHeckeElem_of_le F R ϖ hle,
    minusculeHeckeElemTopInv_def]
  change ι₀.onHeckeRing R (HeckeCosetModule.single R
      (HeckeCoset.mk K K ⟨minusculeDiag ϖ j, Submonoid.mem_top _⟩) 1) = _
  rw [ι₀.onHeckeRing_single]
  have hon : ι₀.onHeckeCoset (HeckeCoset.mk K K ⟨minusculeDiag ϖ j, Submonoid.mem_top _⟩) =
      HeckeCoset.mk K K ⟨(minusculeDiag ϖ j)⁻¹, Submonoid.mem_top _⟩ := by
    rw [HeckeAntiInvolution.onHeckeCoset_mk]
    congr 1
    apply Subtype.ext
    dsimp only [ι₀, sphericalAntiInvolution]
    rw [HeckeAntiInvolution.ofAmbient_bar]
    rfl
  rw [hon]
  have hc : (minusculeDiag (n := n) ϖ n)⁻¹ ∈ Subgroup.center (GL (Fin n) F) :=
    (Subgroup.center (GL (Fin n) F)).inv_mem (by
      rw [minusculeDiag_self]; exact TauCeti.scalar_mem_center ϖ)
  rw [mul_central_single_mk K R hc (minusculeDiag (n := n) ϖ (n - j))]
  congr 1
  rw [HeckeCoset.eq_iff]
  change DoubleCoset.doubleCoset ((minusculeDiag (n := n) ϖ j)⁻¹ : GL (Fin n) F) (K : Set _) K =
    DoubleCoset.doubleCoset
      (((minusculeDiag (n := n) ϖ n)⁻¹ * minusculeDiag (n := n) ϖ (n - j)) : GL (Fin n) F)
      (K : Set _) K
  refine DoubleCoset.doubleCoset_eq_of_mem ?_
  rw [← minusculeDiag_inv_conj_rev F hj ϖ, DoubleCoset.mem_doubleCoset]
  have hP := permMatrixGL_mem_integralSubgroup F (revOrderPerm n)
  exact ⟨(permMatrixGL F (revOrderPerm n))⁻¹, K.inv_mem hP,
    permMatrixGL F (revOrderPerm n), hP, by group⟩

end ContragredientAntiInvolution

section Witnesses

/-- Non-vacuity witness on `GL_2(ℚ_[2])` confirming `minusculeHeckeElem`,
`isUnit_minusculeHeckeElem_top`, and `sphericalInv_minusculeHeckeElem`. -/
theorem exists_sphericalMinuscule_gl2_padic_witness :
    let ϖ : ℚ_[2]ˣ :=
      Units.mk0 (2 : ℚ_[2]) (Nat.cast_ne_zero.2 (Fact.out : (2 : ℕ).Prime).ne_zero)
    TauCeti.IsUniformizer ℚ_[2] ϖ ∧
      minusculeHeckeElem ℚ_[2] ℤ (n := 2) ϖ 0 = 1 ∧
      minusculeHeckeElem ℚ_[2] ℤ (n := 2) ϖ 1 ≠ 0 ∧
      IsUnit (minusculeHeckeElem ℚ_[2] ℤ (n := 2) ϖ 2) ∧
      minusculeHeckeElem ℚ_[2] ℤ (n := 2) ϖ 2 ≠ 1 := by
  classical
  let ϖ : ℚ_[2]ˣ :=
    Units.mk0 (2 : ℚ_[2]) (Nat.cast_ne_zero.2 (Fact.out : (2 : ℕ).Prime).ne_zero)
  have hϖ : TauCeti.IsUniformizer ℚ_[2] ϖ := TauCeti.Padic.isUniformizer_natCast_self (p := 2)
  have h1ne : minusculeHeckeElem ℚ_[2] ℤ (n := 2) ϖ 1 ≠ 0 := by
    rw [minusculeHeckeElem_of_le ℚ_[2] ℤ ϖ (by omega)]
    intro h0
    have hcoeff := congrArg (fun f : 𝕋 (⊤ : Submonoid (GL (Fin 2) ℚ_[2]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2])) ℤ ↦
      (f : HeckeCoset (⊤ : Submonoid (GL (Fin 2) ℚ_[2]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2])) →₀ ℤ)
        (HeckeCoset.mk (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2]))
          (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2]))
          ⟨minusculeDiag ϖ 1, Submonoid.mem_top _⟩)) h0
    rw [HeckeCosetModule.single_apply] at hcoeff
    simp at hcoeff
  have h2ne1 : minusculeHeckeElem ℚ_[2] ℤ (n := 2) ϖ 2 ≠ 1 := by
    rw [minusculeHeckeElem_of_le ℚ_[2] ℤ ϖ (le_refl 2), HeckeCosetModule.one_def]
    intro heq
    have hcos : HeckeCoset.mk (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2]))
        ⟨minusculeDiag ϖ 2, Submonoid.mem_top _⟩ = 1 := by
      by_contra hne
      have hcoeff := congrArg (fun f : 𝕋 (⊤ : Submonoid (GL (Fin 2) ℚ_[2]))
          (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2])) ℤ ↦
        (f : HeckeCoset (⊤ : Submonoid (GL (Fin 2) ℚ_[2]))
          (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2]))
          (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2])) →₀ ℤ) 1) heq
      rw [HeckeCosetModule.single_apply, HeckeCosetModule.single_apply] at hcoeff
      simp [hne] at hcoeff
    rw [HeckeCoset.one_def, HeckeCoset.eq_iff] at hcos
    have hmem : (minusculeDiag (n := 2) ϖ 2 : GL (Fin 2) ℚ_[2]) ∈
        DoubleCoset.doubleCoset (1 : GL (Fin 2) ℚ_[2])
          (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2]) : Set (GL (Fin 2) ℚ_[2]))
          (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2])) := by
      change (minusculeDiag (n := 2) ϖ 2 : GL (Fin 2) ℚ_[2]) ∈
        DoubleCoset.doubleCoset ((⟨1, Submonoid.mem_top _⟩ :
          (⊤ : Submonoid (GL (Fin 2) ℚ_[2]))) : GL (Fin 2) ℚ_[2]) _ _
      rw [← hcos]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    obtain ⟨k₁, hk₁, k₂, hk₂, hmul⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    have h00 : (minusculeDiag (n := 2) ϖ 2).val 0 0 ∈ (𝒪[ℚ_[2]] : Subring ℚ_[2]) := by
      have : (k₁ * 1 * k₂).val 0 0 ∈ (𝒪[ℚ_[2]] : Subring ℚ_[2]) := by
        rw [mul_one]
        change ∑ m : Fin 2, k₁.val 0 m * k₂.val m 0 ∈ (𝒪[ℚ_[2]] : Subring ℚ_[2])
        exact sum_mem fun m _ ↦
          mul_mem ((mem_integralSubgroup_iff.mp hk₁).1 0 m)
            ((mem_integralSubgroup_iff.mp hk₂).1 m 0)
      exact hmul ▸ this
    have hinv00 : ((minusculeDiag (n := 2) ϖ 2)⁻¹).val 0 0 ∈ (𝒪[ℚ_[2]] : Subring ℚ_[2]) := by
      have hinv_mem : (minusculeDiag (n := 2) ϖ 2)⁻¹ = k₂⁻¹ * 1 * k₁⁻¹ := by
        rw [hmul]; group
      have hk2i := (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2])).inv_mem hk₂
      have hk1i := (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2])).inv_mem hk₁
      have : (k₂⁻¹ * 1 * k₁⁻¹).val 0 0 ∈ (𝒪[ℚ_[2]] : Subring ℚ_[2]) := by
        rw [mul_one]
        change ∑ m : Fin 2, (k₂⁻¹).val 0 m * (k₁⁻¹).val m 0 ∈ (𝒪[ℚ_[2]] : Subring ℚ_[2])
        exact sum_mem fun m _ ↦
          mul_mem ((mem_integralSubgroup_iff.mp hk2i).1 0 m)
            ((mem_integralSubgroup_iff.mp hk1i).1 m 0)
      exact hinv_mem ▸ this
    have hval : (TauCeti.normalizedValuation ℚ_[2] ϖ).toAdd = 0 := by
      have hpos : 0 ≤ (TauCeti.normalizedValuation ℚ_[2] ϖ).toAdd := by
        rw [← TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg]
        simpa [coe_minusculeDiag] using h00
      have hneg : 0 ≤ -(TauCeti.normalizedValuation ℚ_[2] ϖ).toAdd := by
        rw [← toAdd_inv, ← map_inv, ← TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg]
        have heqv : ((minusculeDiag (n := 2) ϖ 2)⁻¹).val 0 0 = (ϖ⁻¹ : ℚ_[2]ˣ) := by
          have : (minusculeDiag (n := 2) ϖ 2).val 0 0 *
              ((minusculeDiag (n := 2) ϖ 2)⁻¹).val 0 0 = 1 := by
            have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ_[2] ↦ M 0 0)
              (minusculeDiag (n := 2) ϖ 2).val_inv
            simpa [Matrix.mul_apply, coe_minusculeDiag, Fin.sum_univ_two] using this
          have h00eq : (minusculeDiag (n := 2) ϖ 2).val 0 0 = (ϖ : ℚ_[2]) := by
            simp [coe_minusculeDiag]
          rw [h00eq] at this
          exact eq_inv_of_mul_eq_one_right this
        exact heqv ▸ hinv00
      omega
    have h1 : (TauCeti.normalizedValuation ℚ_[2] ϖ).toAdd = 1 := by
      rw [(TauCeti.isUniformizer_def ϖ).mp hϖ]; rfl
    omega
  exact ⟨hϖ, minusculeHeckeElem_zero ℚ_[2] ℤ ϖ, h1ne,
    isUnit_minusculeHeckeElem_top ℚ_[2] ℤ ϖ, h2ne1⟩

/-- Rank-3 witness on `GL_3(ℚ_[5])` checking `sphericalInv_minusculeHeckeElem` at all
`j ∈ {0, 1, 2, 3}`: `(sphericalAntiInvolution ℚ_[5] 3).onHeckeRing ℤ (T_5^{(j)}) =
(T_5^{(3)})⁻¹ * T_5^{(3 - j)}`. -/
theorem exists_sphericalMinuscule_gl3_contragredient_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ϖ : ℚ_[5]ˣ :=
      Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
    let ι₀ := sphericalAntiInvolution ℚ_[5] 3
    TauCeti.IsUniformizer ℚ_[5] ϖ ∧
      (∀ j : Fin 4,
        ι₀.onHeckeRing ℤ (minusculeHeckeElem ℚ_[5] ℤ (n := 3) ϖ j.1) =
          minusculeHeckeElemTopInv ℚ_[5] ℤ (n := 3) ϖ *
            minusculeHeckeElem ℚ_[5] ℤ (n := 3) ϖ (3 - j.1)) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ϖ : ℚ_[5]ˣ :=
    Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
  exact ⟨TauCeti.Padic.isUniformizer_natCast_self (p := 5),
    fun j ↦ sphericalInv_minusculeHeckeElem ℚ_[5] ℤ (Nat.le_of_lt_succ j.2) ϖ⟩

end Witnesses

end Matrix.GeneralLinearGroup
