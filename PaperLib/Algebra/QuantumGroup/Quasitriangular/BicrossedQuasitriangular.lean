module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.QuantumGroup.Quasitriangular.BicrossedCoproduct

import PaperLib.Algebra.QuantumGroup.Quasitriangular.Examples
import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# Chen's Universal $R$-Matrix on Bicrossed Coproducts

Given quasitriangular `R`-bialgebras `(B₁, p₁)` and `(B₂, p₂)` and a weak $R$-matrix
`r : WeakRMatrix R B₁ B₂`, we formalize Chen's twisted universal $R$-matrix
`Bialgebra.BicrossedCoproduct.chenRMatrix p₁ p₂ r` on the bicrossed coproduct
`Bialgebra.BicrossedCoproduct r`: `[p₁, p₂] = ∑ (r_k p_i ⊗ p'_j R^l) ⊗ (p^i R_l ⊗ r^k p'^j)`.
We prove functorial projection recovery along `projLeft` and `projRight`, and supply nontrivial
positive and negative witnesses on `HopfAlgebra.SweedlerFour ℚ`.

## Main declarations

- `Bialgebra.BicrossedCoproduct.chenRUnit`, `Bialgebra.BicrossedCoproduct.chenRElem`,
  `Bialgebra.BicrossedCoproduct.chenRElem_def`, `Bialgebra.BicrossedCoproduct.chenRMatrix`:
  Chen's universal $R$-matrix construction on `BicrossedCoproduct r`.
- `Bialgebra.BicrossedCoproduct.chenRMatrix_rUnit`,
  `Bialgebra.BicrossedCoproduct.chenRMatrix_rElem`,
  `Bialgebra.BicrossedCoproduct.chenRMatrix_invElem`,
  `Bialgebra.BicrossedCoproduct.chenRElem_sum`: explicit tensor and Sweedler-sum formulas.
- `Bialgebra.BicrossedCoproduct.map_projLeft_chenRElem`,
  `Bialgebra.BicrossedCoproduct.map_projRight_chenRElem`: projection recovery of `p₁` and `p₂`.
- `Bialgebra.exists_nontrivial_chenRMatrix_sweedlerFour`,
  `Bialgebra.exists_not_isUniversalRMatrix_bicrossedCoproduct_sweedlerFour`: non-degenerate
  positive and negative witnesses on `HopfAlgebra.SweedlerFour ℚ`.
-/

public section

open scoped TensorProduct

namespace Bialgebra

namespace BicrossedCoproduct

open Algebra.TensorProduct
open PaperLib.Algebra.TensorProduct

section Helpers
private abbrev T4 (R B₁ B₂ : Type*) [CommSemiring R] [Semiring B₁] [Algebra R B₁] [Semiring B₂]
    [Algebra R B₂] := (B₁ ⊗[R] B₂) ⊗[R] (B₁ ⊗[R] B₂)

private abbrev T6 (R B₁ B₂ : Type*) [CommSemiring R] [Semiring B₁] [Algebra R B₁] [Semiring B₂]
    [Algebra R B₂] := (B₁ ⊗[R] B₂) ⊗[R] T4 R B₁ B₂

variable {R B₁ B₂ : Type*} [CommSemiring R] [Semiring B₁] [Bialgebra R B₁] [Semiring B₂]
  [Bialgebra R B₂]

private lemma eq_comp_tmul {A B C D : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Semiring C] [Algebra R C] [Semiring D] [Algebra R D]
    {f : C →ₐ[R] D} {g : A ⊗[R] B →ₐ[R] C} {h : A ⊗[R] B →ₐ[R] D}
    (ht : ∀ a b, f (g (a ⊗ₜ[R] b)) = h (a ⊗ₜ[R] b)) (w : A ⊗[R] B) : f (g w) = h w :=
  AlgHom.congr_fun (Algebra.TensorProduct.ext' ht : f.comp g = h) w

private def leg3 {A : Type*} [Semiring A] [Algebra R A] (i : Fin 3) :
    A →ₐ[R] A ⊗[R] (A ⊗[R] A) := match i with
  | 0 => includeFirst R A A | 1 => includeSecond R A A | 2 => includeThird R A A

private lemma comm_leg3 {A : Type*} [Semiring A] [Algebra R A] {i j : Fin 3} (h : i ≠ j)
    (a b : A) : Commute (leg3 (R := R) i a) (leg3 j b) := by
  fin_cases i <;> fin_cases j <;>
    [ exact absurd rfl h; exact commute_includeFirst_includeSecond _ _
    ; exact commute_includeFirst_includeThird _ _
    ; exact (commute_includeFirst_includeSecond _ _).symm; exact absurd rfl h
    ; exact commute_includeSecond_includeThird _ _
    ; exact (commute_includeFirst_includeThird _ _).symm
    ; exact (commute_includeSecond_includeThird _ _).symm; exact absurd rfl h ]

private def jE (i : Fin 3) : B₁ →ₐ[R] T6 R B₁ B₂ := (leg3 (R := R) i).comp includeLeft

private def jO (i : Fin 3) : B₂ →ₐ[R] T6 R B₁ B₂ := (leg3 (R := R) i).comp includeRight

private lemma cmLR (a : B₁) (b : B₂) :
    Commute ((includeLeft : B₁ →ₐ[R] B₁ ⊗[R] B₂) a) (includeRight b) := by
  simp [Commute, SemiconjBy, tmul_mul_tmul]

private lemma cmEE {i j : Fin 3} (h : i ≠ j) (a b : B₁) :
    Commute (jE (R := R) (B₁ := B₁) (B₂ := B₂) i a) (jE j b) := comm_leg3 h _ _

private lemma cmOO {i j : Fin 3} (h : i ≠ j) (a b : B₂) :
    Commute (jO (R := R) (B₁ := B₁) (B₂ := B₂) i a) (jO j b) := comm_leg3 h _ _

private lemma cmEO (i j : Fin 3) (a : B₁) (b : B₂) :
    Commute (jE (R := R) (B₁ := B₁) (B₂ := B₂) i a) (jO j b) := by
  rcases eq_or_ne i j with rfl | h
  · exact (cmLR a b).map (leg3 (R := R) i)
  · exact comm_leg3 h _ _

private lemma cmOE (i j : Fin 3) (a : B₂) (b : B₁) :
    Commute (jO (R := R) (B₁ := B₁) (B₂ := B₂) i a) (jE j b) := (cmEO j i b a).symm

private noncomputable def kEO (i j : Fin 3) : B₁ ⊗[R] B₂ →ₐ[R] T6 R B₁ B₂ :=
  Algebra.TensorProduct.lift (jE i) (jO j) (cmEO i j)

private noncomputable def kEE (i j : Fin 3) : B₁ ⊗[R] B₁ →ₐ[R] T6 R B₁ B₂ :=
  if h : i ≠ j then Algebra.TensorProduct.lift (jE i) (jE j) (cmEE h)
  else Algebra.TensorProduct.lift (jE 0) (jE 1) (cmEE (by decide))

private noncomputable def kOO (i j : Fin 3) : B₂ ⊗[R] B₂ →ₐ[R] T6 R B₁ B₂ :=
  if h : i ≠ j then Algebra.TensorProduct.lift (jO i) (jO j) (cmOO h)
  else Algebra.TensorProduct.lift (jO 0) (jO 1) (cmOO (by decide))

private lemma comm_lift {A₁ B₁' A₂ B₂' : Type*} [Semiring A₁] [Algebra R A₁]
    [Semiring B₁'] [Algebra R B₁'] [Semiring A₂] [Algebra R A₂] [Semiring B₂'] [Algebra R B₂']
    {f₁ : A₁ →ₐ[R] T6 R B₁ B₂} {g₁ : B₁' →ₐ[R] T6 R B₁ B₂} (h₁ : ∀ a b, Commute (f₁ a) (g₁ b))
    {f₂ : A₂ →ₐ[R] T6 R B₁ B₂} {g₂ : B₂' →ₐ[R] T6 R B₁ B₂} (h₂ : ∀ a b, Commute (f₂ a) (g₂ b))
    (h11 : ∀ a c, Commute (f₁ a) (f₂ c)) (h12 : ∀ a d, Commute (f₁ a) (g₂ d))
    (h21 : ∀ b c, Commute (g₁ b) (f₂ c)) (h22 : ∀ b d, Commute (g₁ b) (g₂ d))
    (u : A₁ ⊗[R] B₁') (v : A₂ ⊗[R] B₂') :
    Algebra.TensorProduct.lift f₁ g₁ h₁ u * Algebra.TensorProduct.lift f₂ g₂ h₂ v =
      Algebra.TensorProduct.lift f₂ g₂ h₂ v * Algebra.TensorProduct.lift f₁ g₁ h₁ u := by
  refine Commute.eq ?_
  induction u using _root_.TensorProduct.inductionOn with
  | tmul a b => induction v using _root_.TensorProduct.inductionOn with
    | tmul c d =>
      simp only [Algebra.TensorProduct.lift_tmul]
      exact ((h11 a c).mul_right (h12 a d)).mul_left ((h21 b c).mul_right (h22 b d))
    | add _ _ hv₁ hv₂ => rw [map_add]; exact hv₁.add_right hv₂
  | add _ _ hu₁ hu₂ => rw [map_add]; exact hu₁.add_left hu₂

private lemma comm_kEO_kEO {i₁ j₁ i₂ j₂ : Fin 3} (hi : i₁ ≠ i₂ := by decide)
    (hj : j₁ ≠ j₂ := by decide) (u v : B₁ ⊗[R] B₂) :
    kEO (R := R) (B₁ := B₁) (B₂ := B₂) i₁ j₁ u * kEO i₂ j₂ v = kEO i₂ j₂ v * kEO i₁ j₁ u :=
  comm_lift (cmEO i₁ j₁) (cmEO i₂ j₂) (cmEE hi) (cmEO i₁ j₂) (cmOE j₁ i₂) (cmOO hj) u v

private lemma comm_kEO_kEE {i j i₁ i₂ : Fin 3} (h1 : i ≠ i₁ := by decide)
    (h2 : i ≠ i₂ := by decide) (h12 : i₁ ≠ i₂ := by decide) (u : B₁ ⊗[R] B₂) (v : B₁ ⊗[R] B₁) :
    kEO (R := R) (B₁ := B₁) (B₂ := B₂) i j u * kEE i₁ i₂ v = kEE i₁ i₂ v * kEO i j u := by
  simp only [kEE, dite_eq_left h12]
  exact comm_lift (cmEO i j) (cmEE h12) (cmEE h1) (cmEE h2) (cmOE j i₁) (cmOE j i₂) u v

private lemma comm_kEO_kOO {i j j₁ j₂ : Fin 3} (h1 : j ≠ j₁ := by decide)
    (h2 : j ≠ j₂ := by decide) (h12 : j₁ ≠ j₂ := by decide) (u : B₁ ⊗[R] B₂) (v : B₂ ⊗[R] B₂) :
    kEO (R := R) (B₁ := B₁) (B₂ := B₂) i j u * kOO j₁ j₂ v = kOO j₁ j₂ v * kEO i j u := by
  simp only [kOO, dite_eq_left h12]
  exact comm_lift (cmEO i j) (cmOO h12) (cmEO i j₁) (cmEO i j₂) (cmOO h1) (cmOO h2) u v

private lemma comm_kEE_kOO {i₁ i₂ j₁ j₂ : Fin 3} (h1 : i₁ ≠ i₂ := by decide)
    (h2 : j₁ ≠ j₂ := by decide) (u : B₁ ⊗[R] B₁) (v : B₂ ⊗[R] B₂) :
    kEE (R := R) (B₁ := B₁) (B₂ := B₂) i₁ i₂ u * kOO j₁ j₂ v =
      kOO j₁ j₂ v * kEE i₁ i₂ u := by
  simp only [kEE, kOO, dite_eq_left h1, dite_eq_left h2]
  exact comm_lift (cmEE h1) (cmOO h2) (cmEO i₁ j₁) (cmEO i₁ j₂) (cmEO i₂ j₁) (cmEO i₂ j₂) u v

private noncomputable def LEEO (i₀ i₁ j₀ : Fin 3) :
    B₁ ⊗[R] (B₁ ⊗[R] B₂) →ₐ[R] T6 R B₁ B₂ :=
  if h : i₀ ≠ i₁ then liftThree (jE i₀) (jE i₁) (jO j₀) (cmEE h) (cmEO i₀ j₀) (cmEO i₁ j₀)
  else liftThree (jE 0) (jE 1) (jO j₀) (cmEE (by decide)) (cmEO 0 j₀) (cmEO 1 j₀)

private noncomputable def LEOO (i₀ j₀ j₁ : Fin 3) :
    B₁ ⊗[R] (B₂ ⊗[R] B₂) →ₐ[R] T6 R B₁ B₂ :=
  if h : j₀ ≠ j₁ then liftThree (jE i₀) (jO j₀) (jO j₁) (cmEO i₀ j₀) (cmEO i₀ j₁) (cmOO h)
  else liftThree (jE i₀) (jO 0) (jO 1) (cmEO i₀ 0) (cmEO i₀ 1) (cmOO (by decide))

private lemma LEEO_12 {i₀ i₁ j₀ : Fin 3} (h : i₀ ≠ i₁ := by decide) (w : B₁ ⊗[R] B₁) :
    LEEO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ i₁ j₀ (include12 B₂ w) = kEE i₀ i₁ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEEO, kEE, h]) w

private lemma LEEO_13 {i₀ i₁ j₀ : Fin 3} (h : i₀ ≠ i₁ := by decide) (w : B₁ ⊗[R] B₂) :
    LEEO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ i₁ j₀ (include13 B₁ w) = kEO i₀ j₀ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEEO, kEO, h]) w

private lemma LEEO_23 {i₀ i₁ j₀ : Fin 3} (h : i₀ ≠ i₁ := by decide) (w : B₁ ⊗[R] B₂) :
    LEEO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ i₁ j₀ (include23 B₁ w) = kEO i₁ j₀ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEEO, kEO, h]) w

private lemma LEOO_12 {i₀ j₀ j₁ : Fin 3} (h : j₀ ≠ j₁ := by decide) (w : B₁ ⊗[R] B₂) :
    LEOO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ j₀ j₁ (include12 B₂ w) = kEO i₀ j₀ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEOO, kEO, h]) w

private lemma LEOO_13 {i₀ j₀ j₁ : Fin 3} (h : j₀ ≠ j₁ := by decide) (w : B₁ ⊗[R] B₂) :
    LEOO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ j₀ j₁ (include13 B₂ w) = kEO i₀ j₁ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEOO, kEO, h]) w

private lemma LEOO_23 {i₀ j₀ j₁ : Fin 3} (h : j₀ ≠ j₁ := by decide) (w : B₂ ⊗[R] B₂) :
    LEOO (R := R) (B₁ := B₁) (B₂ := B₂) i₀ j₀ j₁ (include23 B₁ w) = kOO j₀ j₁ w :=
  eq_comp_tmul (fun _ _ ↦ by simp [LEOO, kOO, h]) w

private def conjAlgHom {A : Type*} [Semiring A] [Algebra R A] (u : Aˣ) : A →ₐ[R] A where
  toFun x := u.val * x * (u⁻¹).val
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_add' _ _ := by simp [mul_add, add_mul]
  commutes' _ := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

private lemma assoc_map_conj_id {A : Type*} [Semiring A] [Algebra R A] (u : (A ⊗[R] A)ˣ)
    (w : (A ⊗[R] A) ⊗[R] A) :
    Algebra.TensorProduct.assoc R R R A A A
        (Algebra.TensorProduct.map (conjAlgHom (R := R) u) (AlgHom.id R A) w) =
      include12 A u.val * Algebra.TensorProduct.assoc R R R A A A w * include12 A (u⁻¹).val := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul x y =>
    have ha (v : A ⊗[R] A) : Algebra.TensorProduct.assoc R R R A A A (v ⊗ₜ[R] y) =
        include12 A v * includeThird R A A y := by
      rw [← mul_one v, ← one_mul y, ← tmul_mul_tmul, map_mul, mul_one, one_mul]; rfl
    change Algebra.TensorProduct.assoc R R R A A A ((u.val * x * (u⁻¹).val) ⊗ₜ[R] y) = _
    rw [ha, ha, map_mul, map_mul, mul_assoc, mul_assoc, (commute_include12_includeThird _ _).eq]
    simp only [mul_assoc]
  | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]

private lemma map_id_conj {A : Type*} [Semiring A] [Algebra R A] (u : (A ⊗[R] A)ˣ)
    (w : A ⊗[R] (A ⊗[R] A)) :
    Algebra.TensorProduct.map (AlgHom.id R A) (conjAlgHom (R := R) u) w =
      include23 A u.val * w * include23 A (u⁻¹).val := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul a z =>
    change a ⊗ₜ[R] (u.val * z * (u⁻¹).val) = (1 ⊗ₜ[R] u.val) * (a ⊗ₜ[R] z) * (1 ⊗ₜ[R] (u⁻¹).val)
    simp [tmul_mul_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]

private lemma monoid_chen_left {M : Type*} [Monoid M] (a b c d e f g h i j : M)
    (hab : a * b = b * a) (had : a * d = d * a) (hcd : c * d = d * c) (hef : e * f = f * e)
    (hag : a * g = g * a) (hij : i * j = j * i) (hhg : h * g = g * h) (hhc : h * c = c * h)
    (hmR : a * c * f = f * c * a) (hmL : a * e * h = h * e * a) (haj : a * j = 1) :
    a * ((b * c) * (d * e) * (f * g) * (h * i)) * j = b * d * f * h * (c * e * g * i) := by
  calc a * ((b * c) * (d * e) * (f * g) * (h * i)) * j
      = b * (a * d) * c * f * e * g * h * (i * j) := by
        simp only [mul_assoc]; rw [← mul_assoc a b, hab, mul_assoc b a, ← mul_assoc c d, hcd,
          mul_assoc, ← mul_assoc e f, hef]; simp only [mul_assoc]
    _ = b * d * f * c * (a * e * h) * g * (i * j) := by
        rw [had]; simp only [mul_assoc]; rw [← mul_assoc a c, ← mul_assoc (a * c) f, hmR]
        simp only [mul_assoc]; rw [← mul_assoc g h, ← hhg]; simp only [mul_assoc]
    _ = b * d * f * h * (c * e * g) * (a * (i * j)) := by
        rw [hmL]; simp only [mul_assoc]; rw [← mul_assoc c h, ← hhc, ← mul_assoc a g, hag]
        simp only [mul_assoc]
    _ = _ := by rw [hij, ← mul_assoc a j i, haj, one_mul]; simp only [mul_assoc]

private lemma monoid_chen_right {M : Type*} [Monoid M] (a b c d e f g h i j : M)
    (hab : a * b = b * a) (hfd : f * d = d * f) (hfa : f * a = a * f) (hfc : f * c = c * f)
    (had : a * d = d * a) (hji : j * i = i * j) (hhd : h * d = d * h) (hhc : h * c = c * h)
    (hmL : a * c * e = e * c * a) (hmR : a * g * h = h * g * a) (hai : a * i = 1) :
    a * ((b * c) * (e * d) * (f * g) * (h * j)) * i = b * e * f * h * (c * d * g * j) := by
  calc a * ((b * c) * (e * d) * (f * g) * (h * j)) * i
      = b * (a * c * e) * d * f * g * h * (j * i) := by
        simp only [mul_assoc]; rw [← mul_assoc a b, hab]; simp only [mul_assoc]
    _ = b * e * (c * f) * d * (a * g * h) * (j * i) := by
        rw [hmL]; simp only [mul_assoc]; rw [← mul_assoc a d, had]; simp only [mul_assoc]
        rw [← mul_assoc a f, ← hfa]; simp only [mul_assoc]; rw [← mul_assoc d f, ← hfd]
        simp only [mul_assoc]
    _ = b * e * f * c * (d * h) * g * (a * (j * i)) := by
        rw [← hfc, hmR]; simp only [mul_assoc]
    _ = _ := by
        rw [← hhd, ← mul_assoc _ h d, mul_assoc _ c h, ← hhc, hji, ← mul_assoc a i j, hai,
          one_mul]; simp only [mul_assoc]

private lemma sum_perm_4 {α β γ δ M : Type*} [AddCommMonoid M] (s₁ : Finset α) (s₂ : Finset β)
    (s₃ : Finset γ) (s₄ : Finset δ) (f : α → β → γ → δ → M) :
    ∑ d ∈ s₄, ∑ c ∈ s₃, ∑ b ∈ s₂, ∑ a ∈ s₁, f a b c d =
      ∑ a ∈ s₁, ∑ d ∈ s₄, ∑ b ∈ s₂, ∑ c ∈ s₃, f a b c d := by
  trans ∑ d ∈ s₄, ∑ a ∈ s₁, ∑ c ∈ s₃, ∑ b ∈ s₂, f a b c d
  · exact Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
end Helpers

section Quasitriangular

variable {R B₁ B₂ : Type*} [CommSemiring R] [Semiring B₁] [Bialgebra R B₁] [Semiring B₂]
  [Bialgebra R B₂]

private noncomputable def l03 : B₁ ⊗[R] B₂ →ₐ[R] T4 R B₁ B₂ :=
  Algebra.TensorProduct.map includeLeft includeRight

private noncomputable def l02 : B₁ ⊗[R] B₁ →ₐ[R] T4 R B₁ B₂ :=
  Algebra.TensorProduct.map includeLeft includeLeft

private noncomputable def l13 : B₂ ⊗[R] B₂ →ₐ[R] T4 R B₁ B₂ :=
  Algebra.TensorProduct.map includeRight includeRight

private lemma l03_tmul (b₁ : B₁) (b₂ : B₂) :
    (l03 (R := R)) (b₁ ⊗ₜ[R] b₂) = (b₁ ⊗ₜ[R] 1) ⊗ₜ[R] (1 ⊗ₜ[R] b₂) := rfl

private lemma l03_eq :
    l03 (R := R) (B₁ := B₁) (B₂ := B₂) = Algebra.TensorProduct.map includeLeft includeRight :=
  Algebra.TensorProduct.ext' fun _ _ ↦ by simp [l03]

private lemma comm_swapMidAlgHom (w : B₁ ⊗[R] B₂) :
    _root_.TensorProduct.comm R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (swapMidAlgHom w) = l03 w :=
  eq_comp_tmul (f := (Algebra.TensorProduct.comm R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)).toAlgHom)
    (fun _ _ ↦ by simp [l03]) w

private lemma comul_tmul_one (b₁ : B₁) :
    Coalgebra.comul (R := R) (b₁ ⊗ₜ[R] (1 : B₂)) = l02 (Coalgebra.comul b₁) := by
  rw [Bialgebra.TensorProduct.comul_eq_algHom_toLinearMap]
  change (tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂).toAlgHom
      (Bialgebra.comulAlgHom R B₁ b₁ ⊗ₜ[R] Bialgebra.comulAlgHom R B₂ 1) = _
  rw [map_one]
  exact eq_comp_tmul (f := (tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂).toAlgHom)
    (g := includeLeft) (fun _ _ ↦ rfl) _

private lemma comul_one_tmul (b₂ : B₂) :
    Coalgebra.comul (R := R) ((1 : B₁) ⊗ₜ[R] b₂) = l13 (Coalgebra.comul b₂) := by
  rw [Bialgebra.TensorProduct.comul_eq_algHom_toLinearMap]
  change (tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂).toAlgHom
      (Bialgebra.comulAlgHom R B₁ 1 ⊗ₜ[R] Bialgebra.comulAlgHom R B₂ b₂) = _
  rw [map_one]
  exact eq_comp_tmul (f := (tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂).toAlgHom)
    (g := includeRight) (fun _ _ ↦ rfl) _

private noncomputable def comulBase (r : WeakRMatrix R B₁ B₂) : B₁ ⊗[R] B₂ →ₐ[R] T4 R B₁ B₂ :=
  (conjAlgHom (swapMidUnit r)).comp (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂))

private lemma map_toTensor_symm_cancel (r : WeakRMatrix R B₁ B₂) (w : T4 R B₁ B₂) :
    Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).toAlgHom
      (toTensorAlgEquiv (r := r)).toAlgHom (Algebra.TensorProduct.map
        (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (toTensorAlgEquiv (r := r)).symm.toAlgHom w) = w :=
  _root_.TensorProduct.inductionOn w (fun _ _ ↦ by simp)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma comulBase_eq_map (r : WeakRMatrix R B₁ B₂) (z : B₁ ⊗[R] B₂) :
    Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).toAlgHom
        (toTensorAlgEquiv (r := r)).toAlgHom
        (Coalgebra.comul (ofTensor z : BicrossedCoproduct r)) = comulBase r z := by
  rw [comul_ofTensor_eq]; rfl

private lemma map_comulBase_left (r : WeakRMatrix R B₁ B₂) (w : T4 R B₁ B₂) :
    (Algebra.TensorProduct.assoc R R R (BicrossedCoproduct r) (BicrossedCoproduct r)
        (BicrossedCoproduct r))
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (BicrossedCoproduct r)) (AlgHom.id R _)
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom w)) =
      Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom)
        ((Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂))
          (Algebra.TensorProduct.map (comulBase r) (AlgHom.id R _) w)) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    have ha : (Bialgebra.comulAlgHom R (BicrossedCoproduct r))
        ((toTensorAlgEquiv (r := r)).symm a) =
        Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom (comulBase r a) := by
      have h := congrArg (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (toTensorAlgEquiv (r := r)).symm.toAlgHom) (comulBase_eq_map r a)
      rw [← AlgHom.comp_apply, (Algebra.TensorProduct.ext' fun _ _ ↦ by simp :
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom).comp
          (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).toAlgHom
            (toTensorAlgEquiv (r := r)).toAlgHom) = AlgHom.id R _), AlgHom.id_apply] at h
      exact (by simpa [Bialgebra.comulAlgHom_apply] using h)
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_apply, ha]
    generalize comulBase r a = u
    induction u using _root_.TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ hu hv => simp only [_root_.TensorProduct.add_tmul, map_add, hu, hv]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma map_comulBase_right (r : WeakRMatrix R B₁ B₂) (w : T4 R B₁ B₂) :
    Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.comulAlgHom R (BicrossedCoproduct r))
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom w) =
      Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom)
        (Algebra.TensorProduct.map (AlgHom.id R _) (comulBase r) w) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    have hb : (Bialgebra.comulAlgHom R (BicrossedCoproduct r))
        ((toTensorAlgEquiv (r := r)).symm b) =
        Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom (comulBase r b) := by
      have h := congrArg (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (toTensorAlgEquiv (r := r)).symm.toAlgHom) (comulBase_eq_map r b)
      rw [← AlgHom.comp_apply, (Algebra.TensorProduct.ext' fun _ _ ↦ by simp :
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
          (toTensorAlgEquiv (r := r)).symm.toAlgHom).comp
          (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).toAlgHom
            (toTensorAlgEquiv (r := r)).toAlgHom) = AlgHom.id R _), AlgHom.id_apply] at h
      exact (by simpa [Bialgebra.comulAlgHom_apply] using h)
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_apply, hb]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma map_id_comul_swapMid :
    (Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂))).comp
        (swapMidAlgHom (R := R) (B₁ := B₁) (B₂ := B₂)) =
      (LEEO (R := R) (B₁ := B₁) (B₂ := B₂) 1 2 0).comp
        ((Algebra.TensorProduct.assoc R R R B₁ B₁ B₂).toAlgHom.comp
          (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂))) := by
  have hl : ((Algebra.TensorProduct.map (includeRight (R := R) (A := B₁) (B := B₂))
        (l02 (R := R) (B₁ := B₁) (B₂ := B₂))).comp
      (Algebra.TensorProduct.comm R (B₁ ⊗[R] B₁) B₂).toAlgHom).comp
      (Algebra.TensorProduct.assoc R R R B₁ B₁ B₂).symm.toAlgHom =
      LEEO (R := R) (B₁ := B₁) (B₂ := B₂) 1 2 0 := by
    refine ext_three ?_ ?_ ?_
    · rw [LEEO, dite_eq_left (by decide), liftThree_comp_includeFirst]; ext _
      simp [l02, jE, leg3, includeFirst_apply, includeSecond_apply, includeLeft_apply, one_def]
    · rw [LEEO, dite_eq_left (by decide), liftThree_comp_includeSecond]; ext _
      simp [l02, jE, leg3, includeSecond_apply, includeThird_apply, includeLeft_apply, one_def]
    · rw [LEEO, dite_eq_left (by decide), liftThree_comp_includeThird]; ext _
      simp [l02, jO, leg3, includeThird_apply, includeFirst_apply, includeRight_apply, one_def]
  refine Algebra.TensorProduct.ext' fun b₁ b₂ ↦ ?_
  simp only [AlgHom.comp_apply, swapMidAlgHom_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Bialgebra.comulAlgHom_apply, comul_tmul_one, ← hl, AlgEquiv.toAlgHom_apply,
    AlgEquiv.symm_apply_apply, Algebra.TensorProduct.comm_tmul, includeRight_apply]

private lemma assoc_map_comul_swapMid :
    (Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂)) (AlgHom.id R _)).comp
          swapMidAlgHom) =
      (LEOO (R := R) (B₁ := B₁) (B₂ := B₂) 2 0 1).comp
        (Algebra.TensorProduct.map (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)) := by
  have hl : ((Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)
        (B₁ ⊗[R] B₂)).toAlgHom.comp (Algebra.TensorProduct.map l13 includeLeft)).comp
      (Algebra.TensorProduct.comm R B₁ (B₂ ⊗[R] B₂)).toAlgHom =
      LEOO (R := R) (B₁ := B₁) (B₂ := B₂) 2 0 1 := by
    refine ext_three ?_ ?_ ?_
    · rw [LEOO, dite_eq_left (by decide), liftThree_comp_includeFirst]; ext _
      simp [l13, jE, leg3, includeFirst_apply, includeThird_apply, includeLeft_apply, one_def]
    · rw [LEOO, dite_eq_left (by decide), liftThree_comp_includeSecond]; ext _
      simp [l13, jO, leg3, includeSecond_apply, includeFirst_apply, includeRight_apply, one_def]
    · rw [LEOO, dite_eq_left (by decide), liftThree_comp_includeThird]; ext _
      simp [l13, jO, leg3, includeThird_apply, includeSecond_apply, includeRight_apply, one_def]
  refine Algebra.TensorProduct.ext' fun b₁ b₂ ↦ ?_
  simp only [AlgHom.comp_apply, swapMidAlgHom_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Bialgebra.comulAlgHom_apply, comul_one_tmul, ← hl,
    AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.comm_tmul]; rfl

private lemma inv_comm3 {M : Type*} [Monoid M] {a b c d : M} (hba : b * a = 1)
    (hab : a * b = 1) (h : b * c * d = d * c * b) : c * d * a = a * d * c := by
  calc c * d * a = a * (b * c * d) * a := by simp only [← mul_assoc, hab, one_mul]
    _ = a * (d * c * b) * a := by rw [h]
    _ = a * d * c := by rw [mul_assoc, mul_assoc, hba, mul_one, ← mul_assoc]

private lemma mixed_comm_left (p₁ : UniversalRMatrix R B₁) (r : WeakRMatrix R B₁ B₂) :
    include23 B₁ r.rElem * include13 B₁ r.rElem * include12 B₂ p₁.rElem =
      include12 B₂ p₁.rElem * include13 B₁ r.rElem * include23 B₁ r.rElem := by
  let Δ₁ := Bialgebra.comulAlgHom R B₁
  let Δ₁op := (Algebra.TensorProduct.comm R B₁ B₁).toAlgHom.comp Δ₁
  let α := Algebra.TensorProduct.assoc R R R B₁ B₁ B₂
  let τ12 := PaperLib.AlgHom.leg12 B₂ (Algebra.TensorProduct.comm R B₁ B₁).toAlgHom
  have hτ : τ12.comp (α.toAlgHom.comp (Algebra.TensorProduct.map Δ₁ (AlgHom.id R B₂))) =
      α.toAlgHom.comp (Algebra.TensorProduct.map Δ₁op (AlgHom.id R B₂)) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ by simp [τ12, α, Δ₁op, Δ₁, PaperLib.AlgHom.leg12_def]
  have hOp : α (Algebra.TensorProduct.map Δ₁op (AlgHom.id R B₂) r.rElem) =
      include23 B₁ r.rElem * include13 B₁ r.rElem := by
    have h1 : α (Algebra.TensorProduct.map Δ₁op (AlgHom.id R B₂) r.rElem) =
        τ12 (α (Algebra.TensorProduct.map Δ₁ (AlgHom.id R B₂) r.rElem)) :=
      AlgHom.congr_fun hτ.symm r.rElem
    rw [h1, show α (Algebra.TensorProduct.map Δ₁ (AlgHom.id R B₂) r.rElem) =
          include13 B₁ r.rElem * include23 B₁ r.rElem from r.comul_left_rElem,
      map_mul, eq_comp_tmul (h := include23 (R := R) B₁) (fun _ _ ↦ rfl),
      eq_comp_tmul (h := include13 (R := R) B₁) (fun _ _ ↦ rfl)]
  have hinter : ∀ w : B₁ ⊗[R] B₂,
      α (Algebra.TensorProduct.map Δ₁op (AlgHom.id R B₂) w) * include12 B₂ p₁.rElem =
        include12 B₂ p₁.rElem * α (Algebra.TensorProduct.map Δ₁ (AlgHom.id R B₂) w) := by
    intro w; induction w using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      have ha (u : B₁ ⊗[R] B₁) : α (u ⊗ₜ[R] y) = include12 B₂ u * includeThird R B₁ B₁ y := by
        rw [← mul_one u, ← one_mul y, ← tmul_mul_tmul, map_mul, mul_one, one_mul]; rfl
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Δ₁op, Δ₁, AlgHom.comp_apply,
        AlgEquiv.toAlgHom_apply, Bialgebra.comulAlgHom_apply, ha, mul_assoc,
        (commute_include12_includeThird p₁.rElem y).symm.eq]
      rw [← mul_assoc (include12 B₂ _), ← map_mul,
        show (Algebra.TensorProduct.comm R B₁ B₁) (Coalgebra.comul x) =
          _root_.TensorProduct.comm R B₁ B₁ (Coalgebra.comul x) from rfl,
        p₁.comulOp_mul_rElem, map_mul, mul_assoc]
    | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
  have hr := hinter r.rElem
  rw [hOp, show α (Algebra.TensorProduct.map Δ₁ (AlgHom.id R B₂) r.rElem) =
    include13 B₁ r.rElem * include23 B₁ r.rElem from r.comul_left_rElem] at hr
  simpa only [mul_assoc] using hr

private lemma mixed_comm_left_inv (p₁ : UniversalRMatrix R B₁) (r : WeakRMatrix R B₁ B₂) :
    include13 B₁ r.rElem * include12 B₂ p₁.rElem * include23 B₁ r.invElem =
      include23 B₁ r.invElem * include12 B₂ p₁.rElem * include13 B₁ r.rElem :=
  inv_comm3 (by rw [← map_mul, r.rElem_mul_invElem, map_one])
    (by rw [← map_mul, r.invElem_mul_rElem, map_one]) (mixed_comm_left p₁ r)

private lemma mixed_comm_right (p₂ : UniversalRMatrix R B₂) (r : WeakRMatrix R B₁ B₂) :
    include12 B₂ r.rElem * include13 B₂ r.rElem * include23 B₁ p₂.rElem =
      include23 B₁ p₂.rElem * include13 B₂ r.rElem * include12 B₂ r.rElem := by
  let Δ₂ := Bialgebra.comulAlgHom R B₂
  let Δ₂op := (Algebra.TensorProduct.comm R B₂ B₂).toAlgHom.comp Δ₂
  let τ23 := PaperLib.AlgHom.leg23 B₁ (Algebra.TensorProduct.comm R B₂ B₂).toAlgHom
  have hτ : τ23.comp (Algebra.TensorProduct.map (AlgHom.id R B₁) Δ₂) =
      Algebra.TensorProduct.map (AlgHom.id R B₁) Δ₂op :=
    Algebra.TensorProduct.ext' fun _ _ ↦ by simp [τ23, Δ₂op, Δ₂, PaperLib.AlgHom.leg23_def]
  have hOp : Algebra.TensorProduct.map (AlgHom.id R B₁) Δ₂op r.rElem =
      include12 B₂ r.rElem * include13 B₂ r.rElem := by
    rw [← hτ, AlgHom.comp_apply, r.comul_right_rElem, map_mul,
      eq_comp_tmul (h := include12 (R := R) B₂) (fun _ _ ↦ rfl),
      eq_comp_tmul (h := include13 (R := R) B₂) (fun _ _ ↦ rfl)]
  have hinter : ∀ w : B₁ ⊗[R] B₂,
      Algebra.TensorProduct.map (AlgHom.id R B₁) Δ₂op w * include23 B₁ p₂.rElem =
        include23 B₁ p₂.rElem * Algebra.TensorProduct.map (AlgHom.id R B₁) Δ₂ w := by
    intro w; induction w using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      change (a ⊗ₜ[R] Δ₂op b) * (1 ⊗ₜ[R] p₂.rElem) = (1 ⊗ₜ[R] p₂.rElem) * (a ⊗ₜ[R] Δ₂ b)
      simp only [Δ₂op, Δ₂, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Bialgebra.comulAlgHom_apply,
        tmul_mul_tmul, mul_one, one_mul,
        show (Algebra.TensorProduct.comm R B₂ B₂) (Coalgebra.comul b) =
          _root_.TensorProduct.comm R B₂ B₂ (Coalgebra.comul b) from rfl,
        p₂.comulOp_mul_rElem b]
    | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
  have hr := hinter r.rElem
  rw [hOp, r.comul_right_rElem] at hr
  simpa only [mul_assoc] using hr

private lemma mixed_comm_right_inv (p₂ : UniversalRMatrix R B₂) (r : WeakRMatrix R B₁ B₂) :
    include13 B₂ r.rElem * include23 B₁ p₂.rElem * include12 B₂ r.invElem =
      include12 B₂ r.invElem * include23 B₁ p₂.rElem * include13 B₂ r.rElem :=
  inv_comm3 (by rw [← map_mul, r.rElem_mul_invElem, map_one])
    (by rw [← map_mul, r.invElem_mul_rElem, map_one]) (mixed_comm_right p₂ r)

private noncomputable def chenBaseUnit (p₁ : UniversalRMatrix R B₁) (p₂ : UniversalRMatrix R B₂)
    (r : WeakRMatrix R B₁ B₂) : (T4 R B₁ B₂)ˣ :=
  Units.map (l03 (R := R) (B₁ := B₁) (B₂ := B₂)).toMonoidHom r.rUnit *
    Units.map (l02 (R := R) (B₁ := B₁) (B₂ := B₂)).toMonoidHom p₁.rUnit *
    Units.map (l13 (R := R) (B₁ := B₁) (B₂ := B₂)).toMonoidHom p₂.rUnit * (swapMidUnit r)⁻¹

/-- Invertible twisted universal $R$-matrix unit in
`(BicrossedCoproduct r ⊗[R] BicrossedCoproduct r)ˣ` constructed from `(p₁, p₂, r)`. -/
noncomputable def chenRUnit (p₁ : UniversalRMatrix R B₁) (p₂ : UniversalRMatrix R B₂)
    (r : WeakRMatrix R B₁ B₂) : (BicrossedCoproduct r ⊗[R] BicrossedCoproduct r)ˣ :=
  Units.map (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
    (toTensorAlgEquiv (r := r)).symm.toAlgHom).toMonoidHom (chenBaseUnit p₁ p₂ r)

/-- Underlying tensor element `[p₁, p₂] ∈ BicrossedCoproduct r ⊗[R] BicrossedCoproduct r` of
Chen's quasitriangular structure. -/
noncomputable def chenRElem (p₁ : UniversalRMatrix R B₁) (p₂ : UniversalRMatrix R B₂)
    (r : WeakRMatrix R B₁ B₂) : BicrossedCoproduct r ⊗[R] BicrossedCoproduct r :=
  (chenRUnit p₁ p₂ r).val

/-- Equational definition of `BicrossedCoproduct.chenRElem`. -/
theorem chenRElem_def (p₁ : UniversalRMatrix R B₁) (p₂ : UniversalRMatrix R B₂)
    (r : WeakRMatrix R B₁ B₂) : chenRElem p₁ p₂ r = (chenRUnit p₁ p₂ r).val := by rfl

private lemma chenBase_comulOp (p₁ : UniversalRMatrix R B₁) (p₂ : UniversalRMatrix R B₂)
    (r : WeakRMatrix R B₁ B₂) (z : B₁ ⊗[R] B₂) :
    _root_.TensorProduct.comm R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (comulBase r z) *
        (chenBaseUnit p₁ p₂ r).val =
      (chenBaseUnit p₁ p₂ r).val * comulBase r z := by
  let H₁₂ := B₁ ⊗[R] B₂; let Φ := (tensorTensorTensorComm R R R R B₁ B₁ B₂ B₂).toAlgHom
  have hΦp : l02 p₁.rElem * l13 p₂.rElem = Φ (p₁.rElem ⊗ₜ[R] p₂.rElem) := by
    rw [← (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [Φ, l02, one_def] :
          Φ.comp includeLeft = l02),
      ← (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [Φ, l13, one_def] :
          Φ.comp includeRight = l13),
      AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul, includeLeft_apply, includeRight_apply,
      tmul_mul_tmul, mul_one, one_mul]
  have hcomm_fn (w₁ : B₁ ⊗[R] B₁) (w₂ : B₂ ⊗[R] B₂) :
      _root_.TensorProduct.comm R H₁₂ H₁₂ (Φ (w₁ ⊗ₜ[R] w₂)) =
        Φ (_root_.TensorProduct.comm R B₁ B₁ w₁ ⊗ₜ[R] _root_.TensorProduct.comm R B₂ B₂ w₂) := by
    induction w₁ using _root_.TensorProduct.inductionOn with
    | tmul => induction w₂ using _root_.TensorProduct.inductionOn with
      | tmul => rfl
      | add _ _ hu hv => simp only [map_add, _root_.TensorProduct.tmul_add, hu, hv]
    | add _ _ hu hv => simp only [map_add, _root_.TensorProduct.add_tmul, hu, hv]
  have hmid (a : B₁) (b : B₂) :
      _root_.TensorProduct.comm R H₁₂ H₁₂ (Coalgebra.comul (R := R) (a ⊗ₜ[R] b)) *
          (l02 p₁.rElem * l13 p₂.rElem) =
        (l02 p₁.rElem * l13 p₂.rElem) * Coalgebra.comul (R := R) (a ⊗ₜ[R] b) := by
    rw [Bialgebra.TensorProduct.comul_eq_algHom_toLinearMap, hΦp]
    change _root_.TensorProduct.comm R H₁₂ H₁₂ (Φ (Coalgebra.comul a ⊗ₜ[R] Coalgebra.comul b)) *
        Φ (p₁.rElem ⊗ₜ[R] p₂.rElem) =
      Φ (p₁.rElem ⊗ₜ[R] p₂.rElem) * Φ (Coalgebra.comul a ⊗ₜ[R] Coalgebra.comul b)
    rw [hcomm_fn, ← map_mul, ← map_mul, tmul_mul_tmul, tmul_mul_tmul, p₁.comulOp_mul_rElem,
      p₂.comulOp_mul_rElem]
  have hchen : (chenBaseUnit p₁ p₂ r).val =
      l03 r.rElem * l02 p₁.rElem * l13 p₂.rElem * swapMidAlgHom r.invElem := by
    simp [chenBaseUnit, r.rElem_def, p₁.rElem_def, p₂.rElem_def]
  have hΔ (w : H₁₂) : _root_.TensorProduct.comm R H₁₂ H₁₂ (comulBase r w) =
      l03 r.rElem * _root_.TensorProduct.comm R H₁₂ H₁₂ (Coalgebra.comul w) * l03 r.invElem := by
    dsimp only [comulBase, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, conjAlgHom]
    change (Algebra.TensorProduct.comm R H₁₂ H₁₂)
      ((swapMidUnit r).val * Coalgebra.comul w * ((swapMidUnit r)⁻¹).val) = _
    rw [map_mul, map_mul, coe_swapMidUnit, coe_inv_swapMidUnit]
    change _root_.TensorProduct.comm R H₁₂ H₁₂ (swapMidAlgHom r.rElem) *
        _root_.TensorProduct.comm R H₁₂ H₁₂ (Coalgebra.comul w) *
        _root_.TensorProduct.comm R H₁₂ H₁₂ (swapMidAlgHom r.invElem) = _
    rw [comm_swapMidAlgHom, comm_swapMidAlgHom]
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    rw [hΔ, hchen]
    calc l03 r.rElem * _root_.TensorProduct.comm R H₁₂ H₁₂ (Coalgebra.comul (a ⊗ₜ[R] b)) *
          l03 r.invElem * (l03 r.rElem * l02 p₁.rElem * l13 p₂.rElem * swapMidAlgHom r.invElem)
        = l03 r.rElem * (_root_.TensorProduct.comm R H₁₂ H₁₂ (Coalgebra.comul (a ⊗ₜ[R] b)) *
            (l02 p₁.rElem * l13 p₂.rElem)) * swapMidAlgHom r.invElem := by
          simp only [mul_assoc, ← mul_assoc (l03 r.invElem), ← map_mul, r.invElem_mul_rElem,
            map_one, one_mul]
      _ = l03 r.rElem * l02 p₁.rElem * l13 p₂.rElem *
            (Coalgebra.comul (R := R) (a ⊗ₜ[R] b) * swapMidAlgHom r.invElem) := by
          rw [hmid]; simp only [mul_assoc]
      _ = _ := by
          simp only [mul_assoc]; congr 3
          change Coalgebra.comul (R := R) (a ⊗ₜ[R] b) * swapMidAlgHom r.invElem =
            swapMidAlgHom r.invElem * conjAlgHom (R := R) (swapMidUnit r)
              (Coalgebra.comul (R := R) (a ⊗ₜ[R] b))
          change _ = swapMidAlgHom r.invElem * ((swapMidUnit r).val *
            Coalgebra.comul (R := R) (a ⊗ₜ[R] b) * ((swapMidUnit r)⁻¹).val)
          rw [coe_swapMidUnit, coe_inv_swapMidUnit, ← mul_assoc, ← mul_assoc,
            ← map_mul, r.invElem_mul_rElem, map_one, one_mul]
  | add _ _ hu hv => simp only [map_add, add_mul, mul_add, hu, hv]

private lemma i13_03 (w : B₁ ⊗[R] B₂) : include13 (B₁ ⊗[R] B₂) (l03 w) = kEO 0 2 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [l03, Algebra.TensorProduct.map_tmul, includeLeft_apply, includeRight_apply,
      include13_tmul, kEO, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, jE, jO, leg3,
      includeFirst_apply, includeThird_apply, tmul_mul_tmul, mul_one, one_mul, one_def]) w

private lemma i13_02 (w : B₁ ⊗[R] B₁) : include13 (B₁ ⊗[R] B₂) (l02 w) = kEE 0 2 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [l02, Algebra.TensorProduct.map_tmul, includeLeft_apply, include13_tmul, kEE,
      dite_eq_left (by decide : (0 : Fin 3) ≠ 2), Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, jE, leg3, includeFirst_apply, includeThird_apply, tmul_mul_tmul,
      mul_one, one_mul, one_def]) w

private lemma i13_13 (w : B₂ ⊗[R] B₂) : include13 (B₁ ⊗[R] B₂) (l13 w) = kOO 0 2 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [l13, Algebra.TensorProduct.map_tmul, includeRight_apply, include13_tmul, kOO,
      dite_eq_left (by decide : (0 : Fin 3) ≠ 2), Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, jO, leg3, includeFirst_apply, includeThird_apply, tmul_mul_tmul,
      mul_one, one_mul, one_def]) w

private lemma i13_21 (w : B₁ ⊗[R] B₂) : include13 (B₁ ⊗[R] B₂) (swapMidAlgHom w) = kEO 2 0 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [swapMidAlgHom_tmul, include13_tmul, kEO, Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, jE, jO, leg3, includeThird_apply, includeFirst_apply, includeLeft_apply,
      includeRight_apply, tmul_mul_tmul, mul_one, one_mul, one_def]) w

private lemma i23_03 (w : B₁ ⊗[R] B₂) : include23 (B₁ ⊗[R] B₂) (l03 w) = kEO 1 2 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [l03, Algebra.TensorProduct.map_tmul, includeLeft_apply, includeRight_apply,
      include23_tmul, kEO, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, jE, jO, leg3,
      includeSecond_apply, includeThird_apply, tmul_mul_tmul, mul_one, one_mul, one_def]) w

private lemma i23_02 (w : B₁ ⊗[R] B₁) : include23 (B₁ ⊗[R] B₂) (l02 w) = kEE 1 2 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [l02, Algebra.TensorProduct.map_tmul, includeLeft_apply, include23_tmul, kEE,
      dite_eq_left (by decide : (1 : Fin 3) ≠ 2), Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, jE, leg3, includeSecond_apply, includeThird_apply, tmul_mul_tmul,
      mul_one, one_mul, one_def]) w

private lemma i23_13 (w : B₂ ⊗[R] B₂) : include23 (B₁ ⊗[R] B₂) (l13 w) = kOO 1 2 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [l13, Algebra.TensorProduct.map_tmul, includeRight_apply, include23_tmul, kOO,
      dite_eq_left (by decide : (1 : Fin 3) ≠ 2), Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, jO, leg3, includeSecond_apply, includeThird_apply, tmul_mul_tmul,
      mul_one, one_mul, one_def]) w

private lemma i23_21 (w : B₁ ⊗[R] B₂) : include23 (B₁ ⊗[R] B₂) (swapMidAlgHom w) = kEO 2 1 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [swapMidAlgHom_tmul, include23_tmul, kEO, Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, jE, jO, leg3, includeThird_apply, includeSecond_apply, includeLeft_apply,
      includeRight_apply, tmul_mul_tmul, mul_one, one_mul, one_def]) w

private lemma i12_03 (w : B₁ ⊗[R] B₂) : include12 (B₁ ⊗[R] B₂) (l03 w) = kEO 0 1 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [l03, Algebra.TensorProduct.map_tmul, includeLeft_apply, includeRight_apply,
      include12_tmul, kEO, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, jE, jO, leg3,
      includeFirst_apply, includeSecond_apply, tmul_mul_tmul, mul_one, one_mul, one_def]) w

private lemma i12_02 (w : B₁ ⊗[R] B₁) : include12 (B₁ ⊗[R] B₂) (l02 w) = kEE 0 1 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [l02, Algebra.TensorProduct.map_tmul, includeLeft_apply, include12_tmul, kEE,
      dite_eq_left (by decide : (0 : Fin 3) ≠ 1), Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, jE, leg3, includeFirst_apply, includeSecond_apply, tmul_mul_tmul,
      mul_one, one_mul, one_def]) w

private lemma i12_13 (w : B₂ ⊗[R] B₂) : include12 (B₁ ⊗[R] B₂) (l13 w) = kOO 0 1 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [l13, Algebra.TensorProduct.map_tmul, includeRight_apply, include12_tmul, kOO,
      dite_eq_left (by decide : (0 : Fin 3) ≠ 1), Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, jO, leg3, includeFirst_apply, includeSecond_apply, tmul_mul_tmul,
      mul_one, one_mul, one_def]) w

private lemma i12_21 (w : B₁ ⊗[R] B₂) : include12 (B₁ ⊗[R] B₂) (swapMidAlgHom w) = kEO 1 0 w :=
  eq_comp_tmul (fun _ _ ↦ by
    simp only [swapMidAlgHom_tmul, include12_tmul, kEO, Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, jE, jO, leg3, includeSecond_apply, includeFirst_apply, includeLeft_apply,
      includeRight_apply, tmul_mul_tmul, mul_one, one_mul, one_def]) w

private lemma psiL_weak {A C : Type*} [Semiring A] [Bialgebra R A] [Semiring C] [Algebra R C]
    (ι₁ : A →ₐ[R] B₁ ⊗[R] B₂) (ι₂ : C →ₐ[R] B₁ ⊗[R] B₂)
    (hι₁ : ∀ a, Coalgebra.comul (R := R) (ι₁ a) =
      Algebra.TensorProduct.map ι₁ ι₁ (Coalgebra.comul a))
    {w : A ⊗[R] C}
    (hw : Algebra.TensorProduct.assoc R R R A A C
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R C) w) =
      include13 A w * include23 A w) :
    Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂)) (AlgHom.id R _)
          (Algebra.TensorProduct.map ι₁ ι₂ w)) =
      include13 (B₁ ⊗[R] B₂) (Algebra.TensorProduct.map ι₁ ι₂ w) *
        include23 (B₁ ⊗[R] B₂) (Algebra.TensorProduct.map ι₁ ι₂ w) := by
  let M : A ⊗[R] (A ⊗[R] C) →ₐ[R] T6 R B₁ B₂ :=
    Algebra.TensorProduct.map ι₁ (Algebra.TensorProduct.map ι₁ ι₂)
  have h1 : (((Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)
        (B₁ ⊗[R] B₂)).toAlgHom.comp (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R _)
          (AlgHom.id R _))).comp (Algebra.TensorProduct.map ι₁ ι₂)) =
      M.comp ((Algebra.TensorProduct.assoc R R R A A C).toAlgHom.comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R C))) := by
    refine Algebra.TensorProduct.ext' fun a _ ↦ ?_
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Bialgebra.comulAlgHom_apply, hι₁]
    induction (Coalgebra.comul (R := R) a) using _root_.TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ hu hv => simp only [map_add, _root_.TensorProduct.add_tmul, hu, hv]
  have h1w := AlgHom.congr_fun h1 w
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h1w
  rw [h1w, hw, map_mul,
    eq_comp_tmul (h := (include13 (B₁ ⊗[R] B₂)).comp (Algebra.TensorProduct.map ι₁ ι₂))
      (fun _ _ ↦ by simp [M]) w,
    eq_comp_tmul (h := (include23 (B₁ ⊗[R] B₂)).comp (Algebra.TensorProduct.map ι₁ ι₂))
      (fun _ _ ↦ by simp [M]) w]
  rfl

private lemma psiR_weak {A C : Type*} [Semiring A] [Algebra R A] [Semiring C] [Bialgebra R C]
    (ι₁ : A →ₐ[R] B₁ ⊗[R] B₂) (ι₂ : C →ₐ[R] B₁ ⊗[R] B₂)
    (hι₂ : ∀ c, Coalgebra.comul (R := R) (ι₂ c) =
      Algebra.TensorProduct.map ι₂ ι₂ (Coalgebra.comul c))
    {w : A ⊗[R] C}
    (hw : Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.comulAlgHom R C) w =
      include13 C w * include12 C w) :
    Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂))
        (Algebra.TensorProduct.map ι₁ ι₂ w) =
      include13 (B₁ ⊗[R] B₂) (Algebra.TensorProduct.map ι₁ ι₂ w) *
        include12 (B₁ ⊗[R] B₂) (Algebra.TensorProduct.map ι₁ ι₂ w) := by
  let M : A ⊗[R] (C ⊗[R] C) →ₐ[R] T6 R B₁ B₂ :=
    Algebra.TensorProduct.map ι₁ (Algebra.TensorProduct.map ι₂ ι₂)
  have h1 : (Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.comulAlgHom R _)).comp
      (Algebra.TensorProduct.map ι₁ ι₂) =
      M.comp (Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.comulAlgHom R C)) := by
    refine Algebra.TensorProduct.ext' fun _ c ↦ ?_
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Bialgebra.comulAlgHom_apply, hι₂]; dsimp only [M]
    induction (Coalgebra.comul (R := R) c) using _root_.TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ hu hv => simp only [map_add, _root_.TensorProduct.tmul_add, hu, hv]
  have h1w := AlgHom.congr_fun h1 w
  simp only [AlgHom.comp_apply] at h1w
  rw [h1w, hw, map_mul,
    eq_comp_tmul (h := (include13 (B₁ ⊗[R] B₂)).comp (Algebra.TensorProduct.map ι₁ ι₂))
      (fun _ _ ↦ by simp [M]) w,
    eq_comp_tmul (h := (include12 (B₁ ⊗[R] B₂)).comp (Algebra.TensorProduct.map ι₁ ι₂))
      (fun _ _ ↦ by simp [M]) w]
  rfl

private lemma chenBase_comul_left (p₁ : UniversalRMatrix R B₁) (p₂ : UniversalRMatrix R B₂)
    (r : WeakRMatrix R B₁ B₂) :
    Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)
        (Algebra.TensorProduct.map (comulBase r) (AlgHom.id R _) (chenBaseUnit p₁ p₂ r).val) =
      include13 (B₁ ⊗[R] B₂) (chenBaseUnit p₁ p₂ r).val *
        include23 (B₁ ⊗[R] B₂) (chenBaseUnit p₁ p₂ r).val := by
  let α₀ := (Algebra.TensorProduct.assoc R R R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)).toAlgHom
  let ΨL := α₀.comp (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂))
    (AlgHom.id R (B₁ ⊗[R] B₂)))
  have hΨ_03 : ΨL (l03 r.rElem) = kEO 0 2 r.rElem * kEO 1 2 r.rElem := by
    dsimp only [ΨL, α₀, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    simpa only [← l03_eq, i13_03, i23_03] using
      psiL_weak includeLeft includeRight comul_tmul_one r.comul_left_rElem
  have hΨ_02 : ΨL (l02 p₁.rElem) = kEE 0 2 p₁.rElem * kEE 1 2 p₁.rElem := by
    dsimp only [ΨL, α₀, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    simpa only [show Algebra.TensorProduct.map (includeLeft : B₁ →ₐ[R] B₁ ⊗[R] B₂)
        includeLeft = l02 (R := R) (B₁ := B₁) (B₂ := B₂) from rfl, i13_02, i23_02] using
      psiL_weak (includeLeft (A := B₁) (B := B₂)) (includeLeft (A := B₁) (B := B₂))
        comul_tmul_one p₁.comul_left_rElem
  have hΨ_13 : ΨL (l13 p₂.rElem) = kOO 0 2 p₂.rElem * kOO 1 2 p₂.rElem := by
    dsimp only [ΨL, α₀, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    simpa only [show Algebra.TensorProduct.map (includeRight : B₂ →ₐ[R] B₁ ⊗[R] B₂)
        includeRight = l13 (R := R) (B₁ := B₁) (B₂ := B₂) from rfl, i13_13, i23_13] using
      psiL_weak (includeRight (A := B₁) (B := B₂)) (includeRight (A := B₁) (B := B₂))
        comul_one_tmul p₂.comul_left_rElem
  have hΨ_inv : ΨL (swapMidAlgHom r.invElem) = kEO 2 0 r.invElem * kEO 2 1 r.invElem := by
    change (α₀.comp ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R _) (AlgHom.id R _)).comp
      swapMidAlgHom)) r.invElem = _
    rw [assoc_map_comul_swapMid, AlgHom.comp_apply, r.comul_right_invElem, map_mul,
      LEOO_12, LEOO_13]
  have hmc_R : kEO 1 0 r.rElem * kEO 1 2 r.rElem * kOO 0 2 p₂.rElem =
      kOO 0 2 p₂.rElem * kEO 1 2 r.rElem * kEO 1 0 r.rElem := by
    simpa only [map_mul, LEOO_12 (i₀ := 1) (j₀ := 0) (j₁ := 2),
      LEOO_13 (i₀ := 1) (j₀ := 0) (j₁ := 2), LEOO_23 (i₀ := 1) (j₀ := 0) (j₁ := 2)] using
      congrArg (LEOO (R := R) (B₁ := B₁) (B₂ := B₂) 1 0 2) (mixed_comm_right p₂ r)
  have hmc_L : kEO 1 0 r.rElem * kEE 1 2 p₁.rElem * kEO 2 0 r.invElem =
      kEO 2 0 r.invElem * kEE 1 2 p₁.rElem * kEO 1 0 r.rElem := by
    simpa only [map_mul, LEEO_12 (i₀ := 1) (i₁ := 2) (j₀ := 0),
      LEEO_13 (i₀ := 1) (i₁ := 2) (j₀ := 0), LEEO_23 (i₀ := 1) (i₁ := 2) (j₀ := 0)] using
      congrArg (LEEO (R := R) (B₁ := B₁) (B₂ := B₂) 1 2 0) (mixed_comm_left_inv p₁ r)
  have hchen : (chenBaseUnit p₁ p₂ r).val =
      l03 r.rElem * l02 p₁.rElem * l13 p₂.rElem * swapMidAlgHom r.invElem := by
    simp [chenBaseUnit, r.rElem_def, p₁.rElem_def, p₂.rElem_def]
  have hL0 : Algebra.TensorProduct.map (comulBase r) (AlgHom.id R (B₁ ⊗[R] B₂)) =
      (Algebra.TensorProduct.map (conjAlgHom (R := R) (swapMidUnit r)) (AlgHom.id R _)).comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R _) (AlgHom.id R _)) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  have hL_step : α₀ (Algebra.TensorProduct.map (comulBase r) (AlgHom.id R _)
      (chenBaseUnit p₁ p₂ r).val) =
      kEO 1 0 r.rElem * ((kEO 0 2 r.rElem * kEO 1 2 r.rElem) *
        (kEE 0 2 p₁.rElem * kEE 1 2 p₁.rElem) *
        (kOO 0 2 p₂.rElem * kOO 1 2 p₂.rElem) *
        (kEO 2 0 r.invElem * kEO 2 1 r.invElem)) * kEO 1 0 r.invElem := by
    rw [hL0, AlgHom.comp_apply]; dsimp only [α₀]
    rw [AlgEquiv.toAlgHom_apply, assoc_map_conj_id, coe_swapMidUnit, coe_inv_swapMidUnit,
      i12_21, i12_21, hchen]
    change kEO 1 0 r.rElem * ΨL (_ * _ * _ * _) * kEO 1 0 r.invElem = _
    rw [map_mul, map_mul, map_mul, hΨ_03, hΨ_02, hΨ_13, hΨ_inv]
  change α₀ _ = _; rw [hL_step, hchen]
  simp only [map_mul, i13_03, i13_02, i13_13, i13_21, i23_03, i23_02, i23_13, i23_21]
  refine monoid_chen_left _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmc_R hmc_L ?_
  · exact comm_kEO_kEO (u := r.rElem) (v := r.rElem)
  · exact comm_kEO_kEE (u := r.rElem) (v := p₁.rElem)
  · exact comm_kEO_kEE (u := r.rElem) (v := p₁.rElem)
  · exact comm_kEE_kOO (u := p₁.rElem) (v := p₂.rElem)
  · exact comm_kEO_kOO (u := r.rElem) (v := p₂.rElem)
  · exact comm_kEO_kEO (u := r.invElem) (v := r.invElem)
  · exact comm_kEO_kOO (u := r.invElem) (v := p₂.rElem)
  · exact comm_kEO_kEO (u := r.invElem) (v := r.rElem)
  · rw [← map_mul, r.rElem_mul_invElem, map_one]

private lemma chenBase_comul_right (p₁ : UniversalRMatrix R B₁) (p₂ : UniversalRMatrix R B₂)
    (r : WeakRMatrix R B₁ B₂) :
    Algebra.TensorProduct.map (AlgHom.id R _) (comulBase r) (chenBaseUnit p₁ p₂ r).val =
      include13 (B₁ ⊗[R] B₂) (chenBaseUnit p₁ p₂ r).val *
        include12 (B₁ ⊗[R] B₂) (chenBaseUnit p₁ p₂ r).val := by
  let ΨR := Algebra.TensorProduct.map (AlgHom.id R (B₁ ⊗[R] B₂))
    (Bialgebra.comulAlgHom R (B₁ ⊗[R] B₂))
  have hΨ_03 : ΨR (l03 r.rElem) = kEO 0 2 r.rElem * kEO 0 1 r.rElem := by
    dsimp only [ΨR]
    simpa only [← l03_eq, i13_03, i12_03] using
      psiR_weak includeLeft includeRight comul_one_tmul r.comul_right_rElem
  have hΨ_02 : ΨR (l02 p₁.rElem) = kEE 0 2 p₁.rElem * kEE 0 1 p₁.rElem := by
    dsimp only [ΨR]
    simpa only [show Algebra.TensorProduct.map (includeLeft : B₁ →ₐ[R] B₁ ⊗[R] B₂)
        includeLeft = l02 (R := R) (B₁ := B₁) (B₂ := B₂) from rfl, i13_02, i12_02] using
      psiR_weak (includeLeft (A := B₁) (B := B₂)) (includeLeft (A := B₁) (B := B₂))
        comul_tmul_one p₁.comul_right_rElem
  have hΨ_13 : ΨR (l13 p₂.rElem) = kOO 0 2 p₂.rElem * kOO 0 1 p₂.rElem := by
    dsimp only [ΨR]
    simpa only [show Algebra.TensorProduct.map (includeRight : B₂ →ₐ[R] B₁ ⊗[R] B₂)
        includeRight = l13 (R := R) (B₁ := B₁) (B₂ := B₂) from rfl, i13_13, i12_13] using
      psiR_weak (includeRight (A := B₁) (B := B₂)) (includeRight (A := B₁) (B := B₂))
        comul_one_tmul p₂.comul_right_rElem
  have hΨ_inv : ΨR (swapMidAlgHom r.invElem) = kEO 2 0 r.invElem * kEO 1 0 r.invElem := by
    have h := AlgHom.congr_fun (map_id_comul_swapMid (R := R) (B₁ := B₁) (B₂ := B₂)) r.invElem
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h; refine h.trans ?_
    change LEEO 1 2 0 (Algebra.TensorProduct.assoc R R R B₁ B₁ B₂
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂) r.invElem)) = _
    rw [r.comul_left_invElem, map_mul, LEEO_23, LEEO_13]
  have hmc_L : kEO 2 1 r.rElem * kEO 0 1 r.rElem * kEE 0 2 p₁.rElem =
      kEE 0 2 p₁.rElem * kEO 0 1 r.rElem * kEO 2 1 r.rElem := by
    simpa only [map_mul, LEEO_12 (i₀ := 0) (i₁ := 2) (j₀ := 1),
      LEEO_13 (i₀ := 0) (i₁ := 2) (j₀ := 1), LEEO_23 (i₀ := 0) (i₁ := 2) (j₀ := 1)] using
      congrArg (LEEO (R := R) (B₁ := B₁) (B₂ := B₂) 0 2 1) (mixed_comm_left p₁ r)
  have hmc_R : kEO 2 1 r.rElem * kOO 0 1 p₂.rElem * kEO 2 0 r.invElem =
      kEO 2 0 r.invElem * kOO 0 1 p₂.rElem * kEO 2 1 r.rElem := by
    simpa only [map_mul, LEOO_12 (i₀ := 2) (j₀ := 0) (j₁ := 1),
      LEOO_13 (i₀ := 2) (j₀ := 0) (j₁ := 1), LEOO_23 (i₀ := 2) (j₀ := 0) (j₁ := 1)] using
      congrArg (LEOO (R := R) (B₁ := B₁) (B₂ := B₂) 2 0 1) (mixed_comm_right_inv p₂ r)
  have hchen : (chenBaseUnit p₁ p₂ r).val =
      l03 r.rElem * l02 p₁.rElem * l13 p₂.rElem * swapMidAlgHom r.invElem := by
    simp [chenBaseUnit, r.rElem_def, p₁.rElem_def, p₂.rElem_def]
  have hR0 : Algebra.TensorProduct.map (AlgHom.id R (B₁ ⊗[R] B₂)) (comulBase r) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (conjAlgHom (R := R) (swapMidUnit r))).comp ΨR :=
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  have hR_step : Algebra.TensorProduct.map (AlgHom.id R _) (comulBase r)
      (chenBaseUnit p₁ p₂ r).val =
      kEO 2 1 r.rElem * ((kEO 0 2 r.rElem * kEO 0 1 r.rElem) *
        (kEE 0 2 p₁.rElem * kEE 0 1 p₁.rElem) *
        (kOO 0 2 p₂.rElem * kOO 0 1 p₂.rElem) *
        (kEO 2 0 r.invElem * kEO 1 0 r.invElem)) * kEO 2 1 r.invElem := by
    rw [hR0, AlgHom.comp_apply, map_id_conj, coe_swapMidUnit, coe_inv_swapMidUnit,
      i23_21, i23_21, hchen]
    change kEO 2 1 r.rElem * ΨR (_ * _ * _ * _) * kEO 2 1 r.invElem = _
    rw [map_mul, map_mul, map_mul, hΨ_03, hΨ_02, hΨ_13, hΨ_inv]
  rw [hR_step, hchen]
  simp only [map_mul, i13_03, i13_02, i13_13, i13_21, i12_03, i12_02, i12_13, i12_21]
  refine monoid_chen_right _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmc_L hmc_R ?_
  · exact comm_kEO_kEO (u := r.rElem) (v := r.rElem)
  · exact (comm_kEE_kOO (u := p₁.rElem) (v := p₂.rElem)).symm
  · exact (comm_kEO_kOO (u := r.rElem) (v := p₂.rElem)).symm
  · exact (comm_kEO_kOO (u := r.rElem) (v := p₂.rElem)).symm
  · exact comm_kEO_kEE (u := r.rElem) (v := p₁.rElem)
  · exact comm_kEO_kEO (u := r.invElem) (v := r.invElem)
  · exact comm_kEO_kEE (u := r.invElem) (v := p₁.rElem)
  · exact comm_kEO_kEO (u := r.invElem) (v := r.rElem)
  · rw [← map_mul, r.rElem_mul_invElem, map_one]

/-- Chen's universal $R$-matrix `chenRMatrix p₁ p₂ r : UniversalRMatrix R (BicrossedCoproduct r)`
on the bicrossed coproduct of two quasitriangular bialgebras `(B₁, p₁)` and `(B₂, p₂)`. -/
noncomputable def chenRMatrix (p₁ : UniversalRMatrix R B₁) (p₂ : UniversalRMatrix R B₂)
    (r : WeakRMatrix R B₁ B₂) : UniversalRMatrix R (BicrossedCoproduct r) where
  rUnit := chenRUnit p₁ p₂ r
  comulOp_mul_eq x := by
    let e := toTensorAlgEquiv (r := r)
    let e2 := Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
    apply (Algebra.TensorProduct.congr e e).injective
    have hcom : Coalgebra.comul x = e2 (comulBase r (e x)) := by
      have h := congrArg e2 (comulBase_eq_map r (e x))
      have hx : (ofTensor (e x) : BicrossedCoproduct r) = x := by
        simp only [e, toTensorAlgEquiv_apply, ofTensor_toTensor]
      rw [hx] at h
      have hid : e2.comp (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) = AlgHom.id R _ :=
        Algebra.TensorProduct.ext' fun _ _ ↦ by simp [e2, e]
      rw [← AlgHom.comp_apply, hid, AlgHom.id_apply] at h
      exact h
    have hcomm : _root_.TensorProduct.comm R (BicrossedCoproduct r) (BicrossedCoproduct r)
        (Coalgebra.comul x) = e2 (_root_.TensorProduct.comm R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)
          (comulBase r (e x))) := by
      rw [hcom]
      exact AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
        (Algebra.TensorProduct.comm R (BicrossedCoproduct r) _).toAlgHom.comp e2 =
          e2.comp (Algebra.TensorProduct.comm R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)).toAlgHom)
        (comulBase r (e x))
    rw [map_mul, map_mul, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.congr_apply]
    change Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (_root_.TensorProduct.comm R _ _
        (Coalgebra.comul x)) * Algebra.TensorProduct.map e.toAlgHom e.toAlgHom
        (e2 (chenBaseUnit p₁ p₂ r).val) =
      Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (e2 (chenBaseUnit p₁ p₂ r).val) *
        Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul x)
    rw [hcomm, hcom]; dsimp only [e2, e]
    simp only [map_toTensor_symm_cancel, chenBase_comulOp]
  comul_left := by
    let e := toTensorAlgEquiv (r := r)
    let e2 := Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
    have hL := map_comulBase_left r (chenBaseUnit p₁ p₂ r).val
    change _ = include13 (BicrossedCoproduct r) (e2 (chenBaseUnit p₁ p₂ r).val) *
      include23 (BicrossedCoproduct r) (e2 (chenBaseUnit p₁ p₂ r).val)
    rw [show (chenRUnit p₁ p₂ r).val = e2 (chenBaseUnit p₁ p₂ r).val from rfl, hL,
      chenBase_comul_left p₁ p₂ r, map_mul,
      eq_comp_tmul (h := (include13 (BicrossedCoproduct r)).comp e2) (fun _ _ ↦ by simp [e2, e]),
      eq_comp_tmul (h := (include23 (BicrossedCoproduct r)).comp e2) (fun _ _ ↦ by simp [e2, e]),
      AlgHom.comp_apply, AlgHom.comp_apply]
  comul_right := by
    let e := toTensorAlgEquiv (r := r)
    let e2 := Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
    change _ = include13 (BicrossedCoproduct r) (e2 (chenBaseUnit p₁ p₂ r).val) *
      include12 (BicrossedCoproduct r) (e2 (chenBaseUnit p₁ p₂ r).val)
    rw [show (chenRUnit p₁ p₂ r).val = e2 (chenBaseUnit p₁ p₂ r).val from rfl,
      map_comulBase_right r (chenBaseUnit p₁ p₂ r).val,
      chenBase_comul_right p₁ p₂ r, map_mul,
      eq_comp_tmul (h := (include13 (BicrossedCoproduct r)).comp e2) (fun _ _ ↦ by simp [e2, e]),
      eq_comp_tmul (h := (include12 (BicrossedCoproduct r)).comp e2) (fun _ _ ↦ by simp [e2, e]),
      AlgHom.comp_apply, AlgHom.comp_apply]

/-- Underlying unit of `chenRMatrix p₁ p₂ r` is `chenRUnit p₁ p₂ r`. -/
@[simp, grind =] theorem chenRMatrix_rUnit (p₁ : UniversalRMatrix R B₁)
    (p₂ : UniversalRMatrix R B₂) (r : WeakRMatrix R B₁ B₂) :
    (chenRMatrix p₁ p₂ r).rUnit = chenRUnit p₁ p₂ r := by rfl

/-- Underlying tensor element of `chenRMatrix p₁ p₂ r` is `chenRElem p₁ p₂ r`. -/
@[simp, grind =] theorem chenRMatrix_rElem (p₁ : UniversalRMatrix R B₁)
    (p₂ : UniversalRMatrix R B₂) (r : WeakRMatrix R B₁ B₂) :
    (chenRMatrix p₁ p₂ r).rElem = chenRElem p₁ p₂ r := by rfl

/-- Underlying inverse tensor element of `chenRMatrix p₁ p₂ r`. -/
@[simp, grind =] theorem chenRMatrix_invElem (p₁ : UniversalRMatrix R B₁)
    (p₂ : UniversalRMatrix R B₂) (r : WeakRMatrix R B₁ B₂) :
    (chenRMatrix p₁ p₂ r).invElem =
      Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
        (toTensorAlgEquiv (r := r)).symm.toAlgHom (swapMidAlgHom r.rElem *
          Algebra.TensorProduct.map (includeRight : B₂ →ₐ[R] B₁ ⊗[R] B₂) includeRight p₂.invElem *
          Algebra.TensorProduct.map (includeLeft : B₁ →ₐ[R] B₁ ⊗[R] B₂) includeLeft p₁.invElem *
          (Algebra.TensorProduct.comm R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)) (swapMidAlgHom r.invElem)) := by
  change (((chenRUnit p₁ p₂ r)⁻¹ : (BicrossedCoproduct r ⊗[R] BicrossedCoproduct r)ˣ) :
      BicrossedCoproduct r ⊗[R] BicrossedCoproduct r) = _
  rw [chenRUnit, ← map_inv, chenBaseUnit]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, ← map_inv, Units.coe_map,
    AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
    AlgHom.coe_toMonoidHom, map_mul, coe_swapMidUnit, ← r.invElem_def, ← p₁.invElem_def,
    ← p₂.invElem_def, l03, l02, l13, mul_assoc,
    show (Algebra.TensorProduct.comm R (B₁ ⊗[R] B₂) (B₁ ⊗[R] B₂)) (swapMidAlgHom r.invElem) =
      Algebra.TensorProduct.map includeLeft includeRight r.invElem from
      comm_swapMidAlgHom r.invElem]

private lemma chenRElem_eq (p₁ : UniversalRMatrix R B₁) (p₂ : UniversalRMatrix R B₂)
    (r : WeakRMatrix R B₁ B₂) :
    chenRElem p₁ p₂ r = Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).symm.toAlgHom
      (toTensorAlgEquiv (r := r)).symm.toAlgHom
      (l03 r.rElem * l02 p₁.rElem * l13 p₂.rElem * swapMidAlgHom r.invElem) := by
  simp only [chenRElem, chenRUnit, chenBaseUnit, Units.coe_map, Units.val_mul,
    coe_inv_swapMidUnit, r.rElem_def, p₁.rElem_def, p₂.rElem_def]; rfl

/-- Explicit finite-sum formula for `chenRElem p₁ p₂ r`:
`[p₁, p₂] = ∑ (r_k p_i ⊗ p'_j R^l) ⊗ (p^i R_l ⊗ r^k p'^j)`. -/
theorem chenRElem_sum {p₁ : UniversalRMatrix R B₁} {p₂ : UniversalRMatrix R B₂}
    {r : WeakRMatrix R B₁ B₂} {ι₁ ι₂ κ₁ κ₂ : Type*}
    {s₁ : Finset ι₁} {s₂ : Finset ι₂} {u₁ : Finset κ₁} {u₂ : Finset κ₂}
    {a₁ : ι₁ → B₁} {b₁ : ι₁ → B₂} {a₂ : ι₂ → B₁} {b₂ : ι₂ → B₂}
    {c₁ c₂ : κ₁ → B₁} {d₁ d₂ : κ₂ → B₂}
    (hr : r.rElem = ∑ k ∈ s₁, a₁ k ⊗ₜ[R] b₁ k) (hinv : r.invElem = ∑ l ∈ s₂, a₂ l ⊗ₜ[R] b₂ l)
    (hp₁ : p₁.rElem = ∑ i ∈ u₁, c₁ i ⊗ₜ[R] c₂ i) (hp₂ : p₂.rElem = ∑ j ∈ u₂, d₁ j ⊗ₜ[R] d₂ j) :
    chenRElem p₁ p₂ r =
      ∑ k ∈ s₁, ∑ l ∈ s₂, ∑ i ∈ u₁, ∑ j ∈ u₂,
        (ofTensor ((a₁ k * c₁ i) ⊗ₜ[R] (d₁ j * b₂ l)) : BicrossedCoproduct r) ⊗ₜ[R]
          ofTensor ((c₂ i * a₂ l) ⊗ₜ[R] (b₁ k * d₂ j)) := by
  rw [chenRElem_eq, hr, hinv, hp₁, hp₂]
  simp only [map_sum, l03_tmul, l02, l13, swapMidAlgHom_tmul, Algebra.TensorProduct.map_tmul,
    includeLeft_apply, includeRight_apply, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul, one_mul,
    mul_one, AlgEquiv.toAlgHom_apply, toTensorAlgEquiv_symm_apply]
  exact sum_perm_4 (M := BicrossedCoproduct r ⊗[R] BicrossedCoproduct r) s₁ u₁ u₂ s₂
    fun k i j l ↦ (ofTensor ((a₁ k * c₁ i) ⊗ₜ[R] (d₁ j * b₂ l)) : BicrossedCoproduct r) ⊗ₜ[R]
      ofTensor ((c₂ i * a₂ l) ⊗ₜ[R] (b₁ k * d₂ j))

private lemma projectLeft_eq_rid {A C : Type*} [Semiring A] [Bialgebra R A] [Semiring C]
    [Bialgebra R C] (z : A ⊗[R] C) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) z =
      _root_.TensorProduct.rid R A (Coalgebra.counit.lTensor A z) :=
  _root_.TensorProduct.inductionOn z (fun _ _ ↦ by simp)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma projectRight_eq_lid {A C : Type*} [Semiring A] [Bialgebra R A] [Semiring C]
    [Bialgebra R C] (z : A ⊗[R] C) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) z =
      _root_.TensorProduct.lid R C (Coalgebra.counit.rTensor C z) :=
  _root_.TensorProduct.inductionOn z (fun _ _ ↦ by simp)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma projectLeft_rElem (r : WeakRMatrix R B₁ B₂) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) r.rElem = 1 :=
  (projectLeft_eq_rid r.rElem).trans r.rid_lTensor_counit_rElem

private lemma projectRight_rElem (r : WeakRMatrix R B₁ B₂) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) r.rElem = 1 :=
  (projectRight_eq_lid r.rElem).trans r.lid_rTensor_counit_rElem

private lemma projectLeft_invElem (r : WeakRMatrix R B₁ B₂) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) r.invElem = 1 :=
  (projectLeft_eq_rid r.invElem).trans r.rid_lTensor_counit_invElem

private lemma projectRight_invElem (r : WeakRMatrix R B₁ B₂) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) r.invElem = 1 :=
  (projectRight_eq_lid r.invElem).trans r.lid_rTensor_counit_invElem

private lemma pL2_swapMid_eq (z : B₁ ⊗[R] B₂)
    (hz : TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) z = 1) :
    Algebra.TensorProduct.map
        (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (swapMidAlgHom z) = 1 := by
  let pL := (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  rw [eq_comp_tmul (h := (includeRight : B₁ →ₐ[R] B₁ ⊗[R] B₁).comp pL)
    (fun _ _ ↦ by simp [pL, _root_.TensorProduct.smul_tmul']), AlgHom.comp_apply]
  simp [pL, hz, one_def]

private lemma pR2_swapMid_eq (z : B₁ ⊗[R] B₂)
    (hz : TauCeti.Bialgebra.TensorProduct.projectRight (R := R) z = 1) :
    Algebra.TensorProduct.map
        (TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (swapMidAlgHom z) = 1 := by
  let pR := (TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  rw [eq_comp_tmul (h := (includeLeft : B₂ →ₐ[R] B₂ ⊗[R] B₂).comp pR)
    (fun _ _ ↦ by simp [pR, _root_.TensorProduct.smul_tmul']), AlgHom.comp_apply]
  simp [pR, hz, one_def]

private lemma lid_map_counit_eq {A : Type*} [Semiring A] [Bialgebra R A] (w : A ⊗[R] A) :
    (Algebra.TensorProduct.lid R A)
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R A) (AlgHom.id R A) w) =
      _root_.TensorProduct.lid R A (Coalgebra.counit.rTensor A w) :=
  LinearMap.congr_fun (_root_.TensorProduct.ext' (fun _ _ ↦ rfl) :
    (Algebra.TensorProduct.lid R A).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R A) (AlgHom.id R A)).toLinearMap =
        _root_.TensorProduct.lid R A ∘ₗ Coalgebra.counit.rTensor A) w

private lemma pL2_l13 (w : B₂ ⊗[R] B₂) :
    Algebra.TensorProduct.map
        (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (l13 w) =
      algebraMap R (B₁ ⊗[R] B₁) (Coalgebra.counit (R := R) (_root_.TensorProduct.lid R B₂
        (Coalgebra.counit.rTensor B₂ w))) := by
  let pL := (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  have h : (Algebra.TensorProduct.map pL pL).comp l13 = (Algebra.ofId R (B₁ ⊗[R] B₁)).comp
      (((Bialgebra.counitAlgHom R B₂).comp (Algebra.TensorProduct.lid R B₂).toAlgHom).comp
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R B₂) (AlgHom.id R B₂))) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ by
      simp [pL, l13, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul,
        Algebra.algebraMap_eq_smul_one, one_def, smul_smul, Bialgebra.counitAlgHom_apply, mul_comm]
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Algebra.ofId_apply,
    Bialgebra.counitAlgHom_apply, lid_map_counit_eq] using AlgHom.congr_fun h w

private lemma pL2_l03_rElem (r : WeakRMatrix R B₁ B₂) :
    Algebra.TensorProduct.map
        (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
        (l03 r.rElem) = 1 := by
  let pL := (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  rw [eq_comp_tmul (h := includeLeft.comp pL)
    (fun _ _ ↦ by simp [pL, l03_tmul, _root_.TensorProduct.smul_tmul']), AlgHom.comp_apply]
  simp [pL, projectLeft_rElem, one_def]

private lemma projLeft_eq_toTensor (r : WeakRMatrix R B₁ B₂) (a : BicrossedCoproduct r) :
    projLeft a = TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) a.toTensor := by
  induction a using BicrossedCoproduct.induction_on with
  | tmul b₁ b₂ => simp
  | add x y hx hy => simp [map_add, hx, hy]

private lemma projRight_eq_toTensor (r : WeakRMatrix R B₁ B₂) (a : BicrossedCoproduct r) :
    projRight a = TauCeti.Bialgebra.TensorProduct.projectRight (R := R) a.toTensor := by
  induction a using BicrossedCoproduct.induction_on with
  | tmul b₁ b₂ => simp
  | add x y hx hy => simp [map_add, hx, hy]

/-- Pushing `chenRElem p₁ p₂ r` forward along `projLeft` recovers `p₁.rElem`. -/
@[simp, grind =] theorem map_projLeft_chenRElem (p₁ : UniversalRMatrix R B₁)
    (p₂ : UniversalRMatrix R B₂) (r : WeakRMatrix R B₁ B₂) :
    Algebra.TensorProduct.map (projLeft (r := r)).toAlgHom (projLeft (r := r)).toAlgHom
      (chenRElem p₁ p₂ r) = p₁.rElem := by
  let pL := (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  have hcomp : Algebra.TensorProduct.map (projLeft (r := r)).toAlgHom
      (projLeft (r := r)).toAlgHom = (Algebra.TensorProduct.map pL pL).comp
        (Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).toAlgHom
          (toTensorAlgEquiv (r := r)).toAlgHom) :=
    Algebra.TensorProduct.ext' fun a b ↦ by
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, BialgHom.coe_toAlgHom,
        AlgEquiv.toAlgHom_apply, toTensorAlgEquiv_apply, pL, projLeft_eq_toTensor]
  have hl02 : Algebra.TensorProduct.map pL pL (l02 p₁.rElem) = p₁.rElem :=
    eq_comp_tmul (h := AlgHom.id R _) (fun _ _ ↦ by simp [pL, l02]) p₁.rElem
  have hl13 : Algebra.TensorProduct.map pL pL (l13 p₂.rElem) = 1 := by
    rw [pL2_l13, p₂.lid_rTensor_counit_rElem, Bialgebra.counit_one, map_one]
  rw [hcomp, AlgHom.comp_apply, chenRElem_eq, map_toTensor_symm_cancel, map_mul, map_mul, map_mul,
    pL2_l03_rElem, hl02, hl13, pL2_swapMid_eq r.invElem (projectLeft_invElem r), one_mul, mul_one,
    mul_one]

/-- Pushing `chenRElem p₁ p₂ r` forward along `projRight` recovers `p₂.rElem`. -/
@[simp, grind =] theorem map_projRight_chenRElem (p₁ : UniversalRMatrix R B₁)
    (p₂ : UniversalRMatrix R B₂) (r : WeakRMatrix R B₁ B₂) :
    Algebra.TensorProduct.map (projRight (r := r)).toAlgHom (projRight (r := r)).toAlgHom
      (chenRElem p₁ p₂ r) = p₂.rElem := by
  let pR := (TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (H₁ := B₁) (H₂ := B₂)).toAlgHom
  let pR₂ := Algebra.TensorProduct.map pR pR
  have hcomp : Algebra.TensorProduct.map (projRight (r := r)).toAlgHom
      (projRight (r := r)).toAlgHom = pR₂.comp (Algebra.TensorProduct.map
        (toTensorAlgEquiv (r := r)).toAlgHom (toTensorAlgEquiv (r := r)).toAlgHom) :=
    Algebra.TensorProduct.ext' fun a b ↦ by
      simp only [pR₂, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, BialgHom.coe_toAlgHom,
        AlgEquiv.toAlgHom_apply, toTensorAlgEquiv_apply, pR, projRight_eq_toTensor]
  have hl03 : pR₂ (l03 r.rElem) = 1 := by
    rw [eq_comp_tmul (h := includeRight.comp pR)
      (fun _ _ ↦ by simp [pR₂, pR, l03_tmul, _root_.TensorProduct.smul_tmul']), AlgHom.comp_apply]
    simp [pR, projectRight_rElem, one_def]
  have hl02 : pR₂ (l02 p₁.rElem) = 1 := by
    have h1 := AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by
      simp [pR₂, pR, l02, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul,
        Algebra.algebraMap_eq_smul_one, one_def, smul_smul, Bialgebra.counitAlgHom_apply,
        mul_comm] :
      pR₂.comp l02 = (Algebra.ofId R (B₂ ⊗[R] B₂)).comp
        (((Bialgebra.counitAlgHom R B₁).comp (Algebra.TensorProduct.lid R B₁).toAlgHom).comp
          (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R B₁) (AlgHom.id R B₁)))) p₁.rElem
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Algebra.ofId_apply,
      Bialgebra.counitAlgHom_apply, lid_map_counit_eq] at h1
    rw [h1, p₁.lid_rTensor_counit_rElem, Bialgebra.counit_one, map_one]
  have hl13 : pR₂ (l13 p₂.rElem) = p₂.rElem :=
    eq_comp_tmul (h := AlgHom.id R _) (fun _ _ ↦ by simp [pR₂, pR, l13]) p₂.rElem
  rw [hcomp, AlgHom.comp_apply, chenRElem_eq, map_toTensor_symm_cancel, map_mul, map_mul, map_mul,
    hl03, hl02, hl13, pR2_swapMid_eq r.invElem (projectRight_invElem r), one_mul, one_mul, mul_one]

end Quasitriangular

end BicrossedCoproduct

section Witnesses

/-- Positive non-degenerate witness on Sweedler's Hopf algebra `HopfAlgebra.SweedlerFour ℚ`:
for `r = (radfordRMatrix 0).toWeakRMatrix`, `r ≠ 1` and `chenRMatrix (radfordRMatrix 0)
(radfordRMatrix 1) r` is a nontrivial universal $R$-matrix on `BicrossedCoproduct r`. -/
theorem exists_nontrivial_chenRMatrix_sweedlerFour :
    ∃ (r : WeakRMatrix ℚ (HopfAlgebra.SweedlerFour ℚ) (HopfAlgebra.SweedlerFour ℚ))
      (𝓡 : UniversalRMatrix ℚ (BicrossedCoproduct r)), r.rUnit ≠ 1 ∧ 𝓡.rUnit ≠ 1 := by
  let S := HopfAlgebra.SweedlerFour ℚ
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let p₁ := HopfAlgebra.SweedlerFour.radfordRMatrix (0 : ℚ)
  let p₂ := HopfAlgebra.SweedlerFour.radfordRMatrix (1 : ℚ)
  let r : WeakRMatrix ℚ S S := p₁.toWeakRMatrix
  refine ⟨r, BicrossedCoproduct.chenRMatrix p₁ p₂ r,
    fun h ↦ HopfAlgebra.SweedlerFour.not_bialgebraIsUniversalRMatrix_one
      ((p₁.toWeakRMatrix_rUnit.symm.trans h) ▸ p₁.isUniversalRMatrix_rUnit), fun h ↦ ?_⟩
  have he := congrArg (Algebra.TensorProduct.map (BicrossedCoproduct.projLeft (r := r)).toAlgHom
    (BicrossedCoproduct.projLeft (r := r)).toAlgHom) (congrArg Units.val h)
  have hp1 : p₁.rUnit = 1 := Units.ext <| by
    rw [← p₁.rElem_def, ← BicrossedCoproduct.map_projLeft_chenRElem p₁ p₂ r]
    simpa [BicrossedCoproduct.chenRElem] using he
  exact HopfAlgebra.SweedlerFour.not_bialgebraIsUniversalRMatrix_one
    (hp1 ▸ p₁.isUniversalRMatrix_rUnit)

/-- Negative witness on `BicrossedCoproduct r` over `HopfAlgebra.SweedlerFour ℚ`: replacing `p₁`
by `1` in `chenRUnit` produces an invertible tensor that fails `IsUniversalRMatrix`. -/
theorem exists_not_isUniversalRMatrix_bicrossedCoproduct_sweedlerFour :
    ∃ (r : WeakRMatrix ℚ (HopfAlgebra.SweedlerFour ℚ) (HopfAlgebra.SweedlerFour ℚ))
      (u : (BicrossedCoproduct r ⊗[ℚ] BicrossedCoproduct r)ˣ),
      r.rUnit ≠ 1 ∧ ¬ IsUniversalRMatrix u := by
  let S := HopfAlgebra.SweedlerFour ℚ
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let p₁ := HopfAlgebra.SweedlerFour.radfordRMatrix (0 : ℚ)
  let p₂ := HopfAlgebra.SweedlerFour.radfordRMatrix (1 : ℚ)
  let r : WeakRMatrix ℚ S S := p₁.toWeakRMatrix
  let e := BicrossedCoproduct.toTensorAlgEquiv (r := r)
  let e2 := Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
  let pL := (TauCeti.Bialgebra.TensorProduct.projectLeft
    (R := ℚ) (H₁ := S) (H₂ := S)).toAlgHom
  let u₀ : ((S ⊗[ℚ] S) ⊗[ℚ] (S ⊗[ℚ] S))ˣ :=
    Units.map (BicrossedCoproduct.l03 (R := ℚ) (B₁ := S) (B₂ := S)).toMonoidHom r.rUnit *
      Units.map (BicrossedCoproduct.l13 (R := ℚ) (B₁ := S) (B₂ := S)).toMonoidHom p₂.rUnit *
      (BicrossedCoproduct.swapMidUnit r)⁻¹
  refine ⟨r, Units.map e2.toMonoidHom u₀,
    fun h ↦ HopfAlgebra.SweedlerFour.not_bialgebraIsUniversalRMatrix_one
      ((p₁.toWeakRMatrix_rUnit.symm.trans h) ▸ p₁.isUniversalRMatrix_rUnit), fun hu ↦ ?_⟩
  let 𝓡₁ := (UniversalRMatrix.ofIsUniversalRMatrix (Units.map e2.toMonoidHom u₀)
    hu).mapOfSurjective (BicrossedCoproduct.projLeft (r := r))
    (BicrossedCoproduct.projLeft_surjective r)
  have hr1 : 𝓡₁.rUnit = 1 := Units.ext <| by
    have hcomp : Algebra.TensorProduct.map (BicrossedCoproduct.projLeft (r := r)).toAlgHom
        (BicrossedCoproduct.projLeft (r := r)).toAlgHom =
        (Algebra.TensorProduct.map pL pL).comp (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) :=
      Algebra.TensorProduct.ext' fun a b ↦ by
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, BialgHom.coe_toAlgHom,
          AlgEquiv.toAlgHom_apply, BicrossedCoproduct.toTensorAlgEquiv_apply, pL, e,
          BicrossedCoproduct.projLeft_eq_toTensor]
    change Algebra.TensorProduct.map (BicrossedCoproduct.projLeft (r := r)).toAlgHom
      (BicrossedCoproduct.projLeft (r := r)).toAlgHom (e2 u₀.val) = 1
    rw [hcomp, AlgHom.comp_apply, BicrossedCoproduct.map_toTensor_symm_cancel]
    simp only [u₀, Units.val_mul, Units.coe_map, AlgHom.toRingHom_eq_coe,
      RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom, AlgHom.coe_toMonoidHom,
      ← r.rElem_def, ← p₂.rElem_def, BicrossedCoproduct.coe_inv_swapMidUnit, map_mul,
      pL, BicrossedCoproduct.pL2_l03_rElem,
      BicrossedCoproduct.pL2_swapMid_eq r.invElem (BicrossedCoproduct.projectLeft_invElem r),
      one_mul, mul_one]
    rw [BicrossedCoproduct.pL2_l13]
    change algebraMap ℚ (S ⊗[ℚ] S) (Coalgebra.counit (R := ℚ)
      (_root_.TensorProduct.lid ℚ S (Coalgebra.counit.rTensor S p₂.rElem))) = 1
    rw [p₂.lid_rTensor_counit_rElem, Bialgebra.counit_one, map_one]
  exact HopfAlgebra.SweedlerFour.not_bialgebraIsUniversalRMatrix_one
    (hr1 ▸ 𝓡₁.isUniversalRMatrix_rUnit)

end Witnesses

end Bialgebra
