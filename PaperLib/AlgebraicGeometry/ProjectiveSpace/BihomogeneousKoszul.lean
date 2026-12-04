module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.BihomogeneousForm

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Diagonal Minors, Koszul Syzygies, and Double-Conic Forms on $\mathbb{P}^2 \times \mathbb{P}^2$

Building on `PaperLib.AlgebraicGeometry.ProjectiveSpace.BihomogeneousForm`, this module
develops the $2 \times 2$ diagonal minors and their Koszul syzygy resolution in bidegree $(2, 2)$
over any commutative ring $R$:

1. **Diagonal $2 \times 2$ minors**: `AlgebraicGeometry.diagMinor i j := x_i y_j - x_j y_i`, its
   $(1, 1)$-bihomogeneity, vanishing on the diagonal, factor-swap antisymmetry, and the two exact
   Koszul syzygies `AlgebraicGeometry.koszul_syzygy_left` and
   `AlgebraicGeometry.koszul_syzygy_right`.
2. **Exact Koszul syzygy kernel and image dimensions**: the $R$-linear map
   `AlgebraicGeometry.minorSyzygyMap R : V_{1, 1}(R)^3 →ₗ[R] V_{2, 2}(R)` sending
   $(l_1, l_2, l_3) \mapsto m_{0, 1} l_1 + m_{0, 2} l_2 + m_{1, 2} l_3$, together with the explicit
   $R$-linear isomorphism `AlgebraicGeometry.kerMinorSyzygyMapEquiv : ker (minorSyzygyMap R) ≃ₗ[R]
   (Fin 6 → R)` over every commutative ring $R$, yielding kernel dimension `6` and image dimension
   `21` over any field.
3. **Diagonal double-conic forms**: `AlgebraicGeometry.diagDoubleConicForm q l₁ l₂ l₃` restricting
   to $q^2$ on the diagonal, and the $18$-parameter dimension count
   `6 + (3 * 9 - 6) - 1 - 8 = 18`.

## Main declarations

- `AlgebraicGeometry.diagMinor`, `AlgebraicGeometry.isBihomogeneous_diagMinor`,
  `AlgebraicGeometry.diagonalRestrictAlgHom_diagMinor`,
  `AlgebraicGeometry.bihomSwapAlgEquiv_diagMinor`.
- `AlgebraicGeometry.koszul_syzygy_left`, `AlgebraicGeometry.koszul_syzygy_right`,
  `AlgebraicGeometry.minorSyzygyMap`, `AlgebraicGeometry.kerMinorSyzygyMapEquiv`,
  `AlgebraicGeometry.finrank_ker_minorSyzygyMap`,
  `AlgebraicGeometry.finrank_range_minorSyzygyMap`.
- `AlgebraicGeometry.diagDoubleConicForm`,
  `AlgebraicGeometry.isBihomogeneous_diagDoubleConicForm`,
  `AlgebraicGeometry.diagonalRestrictAlgHom_diagDoubleConicForm`,
  `AlgebraicGeometry.diagDoubleConic_param_count`.
-/

@[expose] public section

namespace AlgebraicGeometry

open MvPolynomial

section DiagonalMinorsAndKoszul

variable {R : Type*} [CommRing R]

/-- The diagonal $2 \times 2$ minor $m_{i, j} := x_i y_j - x_j y_i$ on
$\mathbb{P}^2 \times \mathbb{P}^2$. -/
noncomputable def diagMinor (i j : Fin 3) : BihomPoly R :=
  bihomX i * bihomY j - bihomX j * bihomY i

/-- Unfolding identity for `AlgebraicGeometry.diagMinor`. -/
theorem diagMinor_def (i j : Fin 3) :
    (diagMinor i j : BihomPoly R) = bihomX i * bihomY j - bihomX j * bihomY i := rfl

@[simp, grind =]
theorem diagMinor_self (i : Fin 3) : (diagMinor i i : BihomPoly R) = 0 := by simp [diagMinor_def]

/-- Antisymmetry of `AlgebraicGeometry.diagMinor`. -/
theorem diagMinor_swap (i j : Fin 3) : (diagMinor j i : BihomPoly R) = -diagMinor i j := by
  simp only [diagMinor_def]; ring

@[simp, grind =]
theorem eval_diagMinor (x y : Fin 3 → R) (i j : Fin 3) :
    eval (Sum.elim x y) (diagMinor i j) = x i * y j - x j * y i := by simp [diagMinor_def]

@[simp, grind =]
theorem map_diagMinor {S : Type*} [CommRing S] (φ : R →+* S) (i j : Fin 3) :
    MvPolynomial.map φ (diagMinor i j) = diagMinor i j := by simp [diagMinor_def]

/-- Every diagonal $2 \times 2$ minor $m_{i, j}$ is $(1, 1)$-bihomogeneous. -/
theorem isBihomogeneous_diagMinor (i j : Fin 3) :
    IsBihomogeneous 1 1 (diagMinor i j : BihomPoly R) := by
  rw [diagMinor_def]
  exact ((isBihomogeneous_bihomX i).mul (isBihomogeneous_bihomY j)).sub
    ((isBihomogeneous_bihomX j).mul (isBihomogeneous_bihomY i))

/-- Every diagonal $2 \times 2$ minor vanishes upon restriction to the diagonal. -/
@[simp, grind =]
theorem diagonalRestrictAlgHom_diagMinor (i j : Fin 3) :
    diagonalRestrictAlgHom R (diagMinor i j) = 0 := by
  simp only [diagMinor_def, map_sub, map_mul, diagonalRestrictAlgHom_bihomX,
    diagonalRestrictAlgHom_bihomY]
  ring

/-- Swapping the two $\mathbb{P}^2$ factors negates every diagonal $2 \times 2$ minor. -/
@[simp, grind =]
theorem bihomSwapAlgEquiv_diagMinor (i j : Fin 3) :
    bihomSwapAlgEquiv R (diagMinor i j) = -diagMinor i j := by
  simp only [diagMinor_def, map_sub, map_mul, bihomSwapAlgEquiv_bihomX, bihomSwapAlgEquiv_bihomY]
  ring

/-- Left Koszul syzygy among the three diagonal minors:
$x_2 m_{0, 1} - x_1 m_{0, 2} + x_0 m_{1, 2} = 0$. -/
theorem koszul_syzygy_left :
    bihomX 2 * (diagMinor 0 1 : BihomPoly R) - bihomX 1 * diagMinor 0 2 +
      bihomX 0 * diagMinor 1 2 = 0 := by simp only [diagMinor_def]; ring

/-- Right Koszul syzygy among the three diagonal minors:
$y_2 m_{0, 1} - y_1 m_{0, 2} + y_0 m_{1, 2} = 0$. -/
theorem koszul_syzygy_right :
    bihomY 2 * (diagMinor 0 1 : BihomPoly R) - bihomY 1 * diagMinor 0 2 +
      bihomY 0 * diagMinor 1 2 = 0 := by simp only [diagMinor_def]; ring

variable (R)

/-- The $R$-linear syzygy map $V_{1, 1}(R)^3 \to V_{2, 2}(R)$ sending
$(l_1, l_2, l_3) \mapsto m_{0, 1} l_1 + m_{0, 2} l_2 + m_{1, 2} l_3$. -/
noncomputable def minorSyzygyMap :
    (bihomSubmodule R 1 1 × bihomSubmodule R 1 1 × bihomSubmodule R 1 1) →ₗ[R]
      bihomSubmodule R 2 2 where
  toFun t :=
    ⟨diagMinor 0 1 * t.1.1 + diagMinor 0 2 * t.2.1.1 + diagMinor 1 2 * t.2.2.1,
      (((isBihomogeneous_diagMinor 0 1).mul t.1.2).add
        ((isBihomogeneous_diagMinor 0 2).mul t.2.1.2)).add
        ((isBihomogeneous_diagMinor 1 2).mul t.2.2.2)⟩
  map_add' t₁ t₂ := Subtype.ext <| by
    change diagMinor 0 1 * (t₁.1.1 + t₂.1.1) + diagMinor 0 2 * (t₁.2.1.1 + t₂.2.1.1) +
        diagMinor 1 2 * (t₁.2.2.1 + t₂.2.2.1) =
      (diagMinor 0 1 * t₁.1.1 + diagMinor 0 2 * t₁.2.1.1 + diagMinor 1 2 * t₁.2.2.1) +
      (diagMinor 0 1 * t₂.1.1 + diagMinor 0 2 * t₂.2.1.1 + diagMinor 1 2 * t₂.2.2.1)
    ring
  map_smul' r t := Subtype.ext <| by
    change diagMinor 0 1 * (r • t.1.1) + diagMinor 0 2 * (r • t.2.1.1) +
        diagMinor 1 2 * (r • t.2.2.1) =
      r • (diagMinor 0 1 * t.1.1 + diagMinor 0 2 * t.2.1.1 + diagMinor 1 2 * t.2.2.1)
    simp only [smul_eq_C_mul]; ring

variable {R}

@[simp, grind =]
theorem coe_minorSyzygyMap_apply (t : bihomSubmodule R 1 1 × bihomSubmodule R 1 1 ×
    bihomSubmodule R 1 1) :
    (minorSyzygyMap R t : BihomPoly R) =
      diagMinor 0 1 * t.1.1 + diagMinor 0 2 * t.2.1.1 + diagMinor 1 2 * t.2.2.1 := rfl

/-- Exponent vector corresponding to the bilinear monomial $x_i y_j$. -/
noncomputable def bihomBilinearExp (i j : Fin 3) : Fin 3 ⊕ Fin 3 →₀ ℕ :=
  Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1

/-- Definitional unfolding of `AlgebraicGeometry.bihomBilinearExp`. -/
theorem bihomBilinearExp_def (i j : Fin 3) :
    bihomBilinearExp i j = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 := rfl

@[simp, grind =]
theorem bihomBilinearExp_apply_inl (i j k : Fin 3) :
    bihomBilinearExp i j (Sum.inl k) = if i = k then 1 else 0 := by
  simp [bihomBilinearExp_def, Finsupp.single_apply]

@[simp, grind =]
theorem bihomBilinearExp_apply_inr (i j k : Fin 3) :
    bihomBilinearExp i j (Sum.inr k) = if j = k then 1 else 0 := by
  simp [bihomBilinearExp_def, Finsupp.single_apply]

@[simp, grind =]
theorem bihomBilinearExp_inj {i₁ j₁ i₂ j₂ : Fin 3} :
    bihomBilinearExp i₁ j₁ = bihomBilinearExp i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · have hL := congrArg (fun f : Fin 3 ⊕ Fin 3 →₀ ℕ ↦ f (Sum.inl i₁)) h
    simp only [bihomBilinearExp_apply_inl, ↓reduceIte] at hL
    by_contra hne
    simp [Ne.symm hne] at hL
  · have hR := congrArg (fun f : Fin 3 ⊕ Fin 3 →₀ ℕ ↦ f (Sum.inr j₁)) h
    simp only [bihomBilinearExp_apply_inr, ↓reduceIte] at hR
    by_contra hne
    simp [Ne.symm hne] at hR

private noncomputable def quadExp (i₁ i₂ j₁ j₂ : Fin 3) : Fin 3 ⊕ Fin 3 →₀ ℕ :=
  Finsupp.single (Sum.inl i₁) 1 + Finsupp.single (Sum.inl i₂) 1 +
    Finsupp.single (Sum.inr j₁) 1 + Finsupp.single (Sum.inr j₂) 1

private lemma coeff_bihomX_mul_bihomY_mul (f : BihomPoly R) (a b : Fin 3)
    (e : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    (bihomX a * bihomY b * f).coeff e =
      if Sum.inl a ∈ e.support ∧ Sum.inr b ∈ e.support then
        f.coeff (e - bihomBilinearExp a b)
      else 0 := by
  have hm : (bihomX a * bihomY b : BihomPoly R) = monomial (bihomBilinearExp a b) 1 := by
    rw [bihomX_def, bihomY_def, bihomBilinearExp, X, X, monomial_mul_monomial, one_mul]
  rw [hm, coeff_monomial_mul']
  have hle : bihomBilinearExp a b ≤ e ↔ Sum.inl a ∈ e.support ∧ Sum.inr b ∈ e.support := by
    rw [Finsupp.le_iff]
    constructor
    · intro h
      refine ⟨Finsupp.mem_support_iff.mpr ?_, Finsupp.mem_support_iff.mpr ?_⟩
      · have ha := h (Sum.inl a) (by simp [bihomBilinearExp])
        simp only [bihomBilinearExp, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq,
          ↓reduceIte, add_zero] at ha
        omega
      · have hb := h (Sum.inr b) (by simp [bihomBilinearExp])
        simp only [bihomBilinearExp, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq,
          ↓reduceIte, zero_add] at hb
        omega
    · rintro ⟨ha, hb⟩ v _
      rw [Finsupp.mem_support_iff] at ha hb
      rcases v with i | j
      · by_cases hi : i = a
        · subst hi
          simp only [bihomBilinearExp, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq,
            ↓reduceIte, add_zero]
          omega
        · simp [bihomBilinearExp, Ne.symm hi]
      · by_cases hj : j = b
        · subst hj
          simp only [bihomBilinearExp, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq,
            ↓reduceIte, zero_add]
          omega
        · simp [bihomBilinearExp, Ne.symm hj]
  simp [hle]

private lemma isBihomogeneous_one_one_eq_zero_of_coeff {f : BihomPoly R}
    (hf : IsBihomogeneous 1 1 f) (h0 : ∀ i j : Fin 3, f.coeff (bihomBilinearExp i j) = 0) :
    f = 0 := by
  ext e
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hne
  have ⟨hl, hr⟩ := hf hne
  rw [bihomLeftDeg_def, Fin.sum_univ_three] at hl
  rw [bihomRightDeg_def, Fin.sum_univ_three] at hr
  have hunit : ∀ g : Fin 3 → ℕ, g 0 + g 1 + g 2 = 1 →
      ∃ i : Fin 3, ∀ k : Fin 3, g k = if k = i then 1 else 0 := fun g hg ↦ by
    by_cases h0' : g 0 = 1
    · exact ⟨0, fun k ↦ by fin_cases k <;> simp <;> omega⟩
    · by_cases h1' : g 1 = 1
      · exact ⟨1, fun k ↦ by fin_cases k <;> simp <;> omega⟩
      · exact ⟨2, fun k ↦ by fin_cases k <;> simp <;> omega⟩
  obtain ⟨i, hi⟩ := hunit (fun k ↦ e (Sum.inl k)) hl
  obtain ⟨j, hj⟩ := hunit (fun k ↦ e (Sum.inr k)) hr
  have heq : e = bihomBilinearExp i j := by
    ext v
    rcases v with k | k
    · simp [hi k, bihomBilinearExp, Finsupp.single_apply, eq_comm]
    · simp [hj k, bihomBilinearExp, Finsupp.single_apply, eq_comm]
  rw [heq] at hne
  exact hne (h0 i j)

private lemma coeff_diagMinor_mul_quadExp (f : BihomPoly R) (a b i₁ i₂ j₁ j₂ : Fin 3) :
    (diagMinor a b * f).coeff (quadExp i₁ i₂ j₁ j₂) =
      (if (i₁ = a ∨ i₂ = a) ∧ (j₁ = b ∨ j₂ = b) then
          f.coeff (bihomBilinearExp (if i₁ = a then i₂ else i₁) (if j₁ = b then j₂ else j₁))
        else 0) -
      (if (i₁ = b ∨ i₂ = b) ∧ (j₁ = a ∨ j₂ = a) then
          f.coeff (bihomBilinearExp (if i₁ = b then i₂ else i₁) (if j₁ = a then j₂ else j₁))
        else 0) := by
  have hsupp : ∀ c d : Fin 3,
      (Sum.inl c ∈ (quadExp i₁ i₂ j₁ j₂).support ∧ Sum.inr d ∈ (quadExp i₁ i₂ j₁ j₂).support) ↔
        (i₁ = c ∨ i₂ = c) ∧ (j₁ = d ∨ j₂ = d) := fun c d ↦ by
    simp only [Finsupp.mem_support_iff, quadExp, Finsupp.add_apply, Finsupp.single_apply]
    constructor
    · rintro ⟨hL, hR⟩
      constructor
      · by_contra h; push Not at h; simp [h.1, h.2] at hL
      · by_contra h; push Not at h; simp [h.1, h.2] at hR
    · rintro ⟨hL, hR⟩
      exact ⟨by rcases hL with rfl | rfl <;> simp, by rcases hR with rfl | rfl <;> simp⟩
  have hsub : ∀ c d : Fin 3, (i₁ = c ∨ i₂ = c) → (j₁ = d ∨ j₂ = d) →
      quadExp i₁ i₂ j₁ j₂ - bihomBilinearExp c d =
        bihomBilinearExp (if i₁ = c then i₂ else i₁) (if j₁ = d then j₂ else j₁) := by
    intro c d hL hR
    ext v
    rcases v with k | k
    · simp only [Finsupp.tsub_apply, quadExp, bihomBilinearExp, Finsupp.add_apply,
        Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero, Sum.inl.injEq]
      rcases hL with rfl | rfl <;> by_cases h1 : i₁ = k <;> by_cases h2 : i₂ = k <;>
        by_cases h12 : i₁ = i₂ <;> simp [h1, h2, h12] <;> omega
    · simp only [Finsupp.tsub_apply, quadExp, bihomBilinearExp, Finsupp.add_apply,
        Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add, Sum.inr.injEq]
      rcases hR with rfl | rfl <;> by_cases h1 : j₁ = k <;> by_cases h2 : j₂ = k <;>
        by_cases h12 : j₁ = j₂ <;> simp [h1, h2, h12] <;> omega
  rw [diagMinor_def, sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    coeff_bihomX_mul_bihomY_mul, coeff_bihomX_mul_bihomY_mul]
  simp only [hsupp]
  congr 1
  · by_cases h : (i₁ = a ∨ i₂ = a) ∧ (j₁ = b ∨ j₂ = b)
    · simp only [h, hsub a b h.1 h.2]
    · simp only [h, ↓reduceIte]
  · by_cases h : (i₁ = b ∨ i₂ = b) ∧ (j₁ = a ∨ j₂ = a)
    · simp only [h, hsub b a h.1 h.2]
    · simp only [h, ↓reduceIte]

private lemma coeff_bihomX_mul_bihomY_exp (a b i j : Fin 3) :
    ((bihomX a * bihomY b : BihomPoly R)).coeff (bihomBilinearExp i j) =
      if a = i ∧ b = j then 1 else 0 := by
  have hm : (bihomX a * bihomY b : BihomPoly R) = monomial (bihomBilinearExp a b) 1 := by
    rw [bihomX_def, bihomY_def, bihomBilinearExp, X, X, monomial_mul_monomial, one_mul]
  rw [hm, coeff_monomial]
  have heq : bihomBilinearExp a b = bihomBilinearExp i j ↔ a = i ∧ b = j := by
    constructor
    · intro h
      have hL := congrArg (fun f : Fin 3 ⊕ Fin 3 →₀ ℕ ↦ f (Sum.inl a)) h
      have hR := congrArg (fun f : Fin 3 ⊕ Fin 3 →₀ ℕ ↦ f (Sum.inr b)) h
      simp only [bihomBilinearExp, Finsupp.add_apply, Finsupp.single_apply] at hL hR
      fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp_all
    · rintro ⟨rfl, rfl⟩; rfl
  simp [heq]

variable (R)

/-- The six Koszul syzygy basis vectors generating `LinearMap.ker (minorSyzygyMap R)`. -/
noncomputable def koszulKerBasisVec :
    Fin 6 → LinearMap.ker (minorSyzygyMap R)
  | ⟨0, _⟩ => ⟨(⟨bihomX 2 * bihomY 0, (isBihomogeneous_bihomX 2).mul (isBihomogeneous_bihomY 0)⟩,
      ⟨-(bihomX 1 * bihomY 0), ((isBihomogeneous_bihomX 1).mul (isBihomogeneous_bihomY 0)).neg⟩,
      ⟨bihomX 0 * bihomY 0, (isBihomogeneous_bihomX 0).mul (isBihomogeneous_bihomY 0)⟩),
      Subtype.ext <| by
        simp only [coe_minorSyzygyMap_apply, ZeroMemClass.coe_zero, diagMinor_def]; ring⟩
  | ⟨1, _⟩ => ⟨(⟨bihomX 2 * bihomY 1, (isBihomogeneous_bihomX 2).mul (isBihomogeneous_bihomY 1)⟩,
      ⟨-(bihomX 1 * bihomY 1), ((isBihomogeneous_bihomX 1).mul (isBihomogeneous_bihomY 1)).neg⟩,
      ⟨bihomX 0 * bihomY 1, (isBihomogeneous_bihomX 0).mul (isBihomogeneous_bihomY 1)⟩),
      Subtype.ext <| by
        simp only [coe_minorSyzygyMap_apply, ZeroMemClass.coe_zero, diagMinor_def]; ring⟩
  | ⟨2, _⟩ => ⟨(⟨bihomX 2 * bihomY 2, (isBihomogeneous_bihomX 2).mul (isBihomogeneous_bihomY 2)⟩,
      ⟨-(bihomX 1 * bihomY 2), ((isBihomogeneous_bihomX 1).mul (isBihomogeneous_bihomY 2)).neg⟩,
      ⟨bihomX 0 * bihomY 2, (isBihomogeneous_bihomX 0).mul (isBihomogeneous_bihomY 2)⟩),
      Subtype.ext <| by
        simp only [coe_minorSyzygyMap_apply, ZeroMemClass.coe_zero, diagMinor_def]; ring⟩
  | ⟨3, _⟩ => ⟨(⟨bihomX 0 * bihomY 2, (isBihomogeneous_bihomX 0).mul (isBihomogeneous_bihomY 2)⟩,
      ⟨-(bihomX 0 * bihomY 1), ((isBihomogeneous_bihomX 0).mul (isBihomogeneous_bihomY 1)).neg⟩,
      ⟨bihomX 0 * bihomY 0, (isBihomogeneous_bihomX 0).mul (isBihomogeneous_bihomY 0)⟩),
      Subtype.ext <| by
        simp only [coe_minorSyzygyMap_apply, ZeroMemClass.coe_zero, diagMinor_def]; ring⟩
  | ⟨4, _⟩ => ⟨(⟨bihomX 1 * bihomY 2, (isBihomogeneous_bihomX 1).mul (isBihomogeneous_bihomY 2)⟩,
      ⟨-(bihomX 1 * bihomY 1), ((isBihomogeneous_bihomX 1).mul (isBihomogeneous_bihomY 1)).neg⟩,
      ⟨bihomX 1 * bihomY 0, (isBihomogeneous_bihomX 1).mul (isBihomogeneous_bihomY 0)⟩),
      Subtype.ext <| by
        simp only [coe_minorSyzygyMap_apply, ZeroMemClass.coe_zero, diagMinor_def]; ring⟩
  | ⟨5, _⟩ => ⟨(⟨bihomX 2 * bihomY 2, (isBihomogeneous_bihomX 2).mul (isBihomogeneous_bihomY 2)⟩,
      ⟨-(bihomX 2 * bihomY 1), ((isBihomogeneous_bihomX 2).mul (isBihomogeneous_bihomY 1)).neg⟩,
      ⟨bihomX 2 * bihomY 0, (isBihomogeneous_bihomX 2).mul (isBihomogeneous_bihomY 0)⟩),
      Subtype.ext <| by
        simp only [coe_minorSyzygyMap_apply, ZeroMemClass.coe_zero, diagMinor_def]; ring⟩

/-- Definitional unfolding of the polynomial triple of `AlgebraicGeometry.koszulKerBasisVec`. -/
theorem koszulKerBasisVec_def (k : Fin 6) :
    ((koszulKerBasisVec R k).1.1.1, (koszulKerBasisVec R k).1.2.1.1,
      (koszulKerBasisVec R k).1.2.2.1) =
      ![(bihomX 2 * bihomY 0, -(bihomX 1 * bihomY 0), bihomX 0 * bihomY 0),
        (bihomX 2 * bihomY 1, -(bihomX 1 * bihomY 1), bihomX 0 * bihomY 1),
        (bihomX 2 * bihomY 2, -(bihomX 1 * bihomY 2), bihomX 0 * bihomY 2),
        (bihomX 0 * bihomY 2, -(bihomX 0 * bihomY 1), bihomX 0 * bihomY 0),
        (bihomX 1 * bihomY 2, -(bihomX 1 * bihomY 1), bihomX 1 * bihomY 0),
        (bihomX 2 * bihomY 2, -(bihomX 2 * bihomY 1), bihomX 2 * bihomY 0)] k := by
  fin_cases k <;> rfl

@[simp, grind =]
theorem koszulKerBasisVec_fst (k : Fin 6) :
    (koszulKerBasisVec R k).1.1.1 =
      ![bihomX 2 * bihomY 0, bihomX 2 * bihomY 1, bihomX 2 * bihomY 2,
        bihomX 0 * bihomY 2, bihomX 1 * bihomY 2, bihomX 2 * bihomY 2] k := by
  fin_cases k <;> rfl

@[simp, grind =]
theorem koszulKerBasisVec_snd_fst (k : Fin 6) :
    (koszulKerBasisVec R k).1.2.1.1 =
      ![-(bihomX 1 * bihomY 0), -(bihomX 1 * bihomY 1), -(bihomX 1 * bihomY 2),
        -(bihomX 0 * bihomY 1), -(bihomX 1 * bihomY 1), -(bihomX 2 * bihomY 1)] k := by
  fin_cases k <;> rfl

@[simp, grind =]
theorem koszulKerBasisVec_snd_snd (k : Fin 6) :
    (koszulKerBasisVec R k).1.2.2.1 =
      ![bihomX 0 * bihomY 0, bihomX 0 * bihomY 1, bihomX 0 * bihomY 2,
        bihomX 0 * bihomY 0, bihomX 1 * bihomY 0, bihomX 2 * bihomY 0] k := by
  fin_cases k <;> rfl

variable {R}

private lemma eq_zero_of_ker_minorSyzygyMap_coords
    {t : bihomSubmodule R 1 1 × bihomSubmodule R 1 1 × bihomSubmodule R 1 1}
    (ht : minorSyzygyMap R t = 0)
    (h0 : t.1.1.coeff (bihomBilinearExp 2 0) = 0) (h1 : t.1.1.coeff (bihomBilinearExp 2 1) = 0)
    (h2 : t.2.1.1.coeff (bihomBilinearExp 1 2) = 0) (h3 : t.1.1.coeff (bihomBilinearExp 0 2) = 0)
    (h4 : t.1.1.coeff (bihomBilinearExp 1 2) = 0) (h5 : t.2.1.1.coeff (bihomBilinearExp 2 1) = 0) :
    t = 0 := by
  have heq : diagMinor 0 1 * t.1.1 + diagMinor 0 2 * t.2.1.1 + diagMinor 1 2 * t.2.2.1 = 0 :=
    congrArg Subtype.val ht
  have eqAt : ∀ i₁ i₂ j₁ j₂ : Fin 3,
      (diagMinor 0 1 * t.1.1).coeff (quadExp i₁ i₂ j₁ j₂) +
        (diagMinor 0 2 * t.2.1.1).coeff (quadExp i₁ i₂ j₁ j₂) +
        (diagMinor 1 2 * t.2.2.1).coeff (quadExp i₁ i₂ j₁ j₂) = 0 := fun i₁ i₂ j₁ j₂ ↦ by
    have hc := congrArg (fun p : BihomPoly R ↦ p.coeff (quadExp i₁ i₂ j₁ j₂)) heq
    simpa [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero] using hc
  have a00 : t.1.1.coeff (bihomBilinearExp 0 0) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 0 0 0 1
  have a01 : t.1.1.coeff (bihomBilinearExp 0 1) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 0 0 1 1
  have a10 : t.1.1.coeff (bihomBilinearExp 1 0) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 1 1 0 0
  have a11 : t.1.1.coeff (bihomBilinearExp 1 1) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 1 1 0 1
  have b00 : t.2.1.1.coeff (bihomBilinearExp 0 0) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 0 0 0 2
  have b02 : t.2.1.1.coeff (bihomBilinearExp 0 2) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 0 0 2 2
  have b20 : t.2.1.1.coeff (bihomBilinearExp 2 0) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 2 2 0 0
  have b22 : t.2.1.1.coeff (bihomBilinearExp 2 2) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 2 2 0 2
  have c11 : t.2.2.1.coeff (bihomBilinearExp 1 1) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 1 1 1 2
  have c12 : t.2.2.1.coeff (bihomBilinearExp 1 2) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 1 1 2 2
  have c21 : t.2.2.1.coeff (bihomBilinearExp 2 1) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 2 2 1 1
  have c22 : t.2.2.1.coeff (bihomBilinearExp 2 2) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp] using eqAt 2 2 1 2
  have b01 : t.2.1.1.coeff (bihomBilinearExp 0 1) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp, h3] using eqAt 0 0 1 2
  have c02 : t.2.2.1.coeff (bihomBilinearExp 0 2) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp, h2] using eqAt 0 1 2 2
  have a22 : t.1.1.coeff (bihomBilinearExp 2 2) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp, h5, c02] using eqAt 0 2 1 2
  have b10 : t.2.1.1.coeff (bihomBilinearExp 1 0) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp, h0] using eqAt 1 2 0 0
  have c10 : t.2.2.1.coeff (bihomBilinearExp 1 0) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp, h4] using eqAt 1 1 0 2
  have b11 : t.2.1.1.coeff (bihomBilinearExp 1 1) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp, h1, c10] using eqAt 1 2 0 1
  have c00 : t.2.2.1.coeff (bihomBilinearExp 0 0) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp, b10, h3] using eqAt 0 1 0 2
  have c01 : t.2.2.1.coeff (bihomBilinearExp 0 1) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp, b11, h4] using eqAt 0 1 1 2
  have c20 : t.2.2.1.coeff (bihomBilinearExp 2 0) = 0 := by
    simpa [coeff_diagMinor_mul_quadExp, h5] using eqAt 2 2 0 1
  exact Prod.ext
    (Subtype.ext (isBihomogeneous_one_one_eq_zero_of_coeff t.1.2 fun i j ↦ by
      fin_cases i <;> fin_cases j <;> assumption))
    (Prod.ext
      (Subtype.ext (isBihomogeneous_one_one_eq_zero_of_coeff t.2.1.2 fun i j ↦ by
        fin_cases i <;> fin_cases j <;> assumption))
      (Subtype.ext (isBihomogeneous_one_one_eq_zero_of_coeff t.2.2.2 fun i j ↦ by
        fin_cases i <;> fin_cases j <;> assumption)))

variable (R)

/-- Explicit $R$-linear isomorphism `LinearMap.ker (minorSyzygyMap R) ≃ₗ[R] (Fin 6 → R)` over any
commutative ring $R$, induced by the six Koszul syzygy generators. -/
noncomputable def kerMinorSyzygyMapEquiv :
    LinearMap.ker (minorSyzygyMap R) ≃ₗ[R] (Fin 6 → R) where
  toFun x := ![x.1.1.1.coeff (bihomBilinearExp 2 0), x.1.1.1.coeff (bihomBilinearExp 2 1),
    -x.1.2.1.1.coeff (bihomBilinearExp 1 2), x.1.1.1.coeff (bihomBilinearExp 0 2),
    x.1.1.1.coeff (bihomBilinearExp 1 2), -x.1.2.1.1.coeff (bihomBilinearExp 2 1)]
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp
  invFun c := ∑ k : Fin 6, c k • koszulKerBasisVec R k
  left_inv x := by
    apply Subtype.ext
    rw [← sub_eq_zero]
    let d : LinearMap.ker (minorSyzygyMap R) :=
      (∑ k : Fin 6,
        (![x.1.1.1.coeff (bihomBilinearExp 2 0), x.1.1.1.coeff (bihomBilinearExp 2 1),
          -x.1.2.1.1.coeff (bihomBilinearExp 1 2), x.1.1.1.coeff (bihomBilinearExp 0 2),
          x.1.1.1.coeff (bihomBilinearExp 1 2), -x.1.2.1.1.coeff (bihomBilinearExp 2 1)] k) •
        koszulKerBasisVec R k) - x
    exact eq_zero_of_ker_minorSyzygyMap_coords d.2
      (by simp [Fin.sum_univ_six, koszulKerBasisVec, coeff_bihomX_mul_bihomY_exp])
      (by simp [Fin.sum_univ_six, koszulKerBasisVec, coeff_bihomX_mul_bihomY_exp])
      (by simp [Fin.sum_univ_six, koszulKerBasisVec, coeff_bihomX_mul_bihomY_exp])
      (by simp [Fin.sum_univ_six, koszulKerBasisVec, coeff_bihomX_mul_bihomY_exp])
      (by simp [Fin.sum_univ_six, koszulKerBasisVec, coeff_bihomX_mul_bihomY_exp])
      (by simp [Fin.sum_univ_six, koszulKerBasisVec, coeff_bihomX_mul_bihomY_exp])
  right_inv c := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_six, koszulKerBasisVec, coeff_bihomX_mul_bihomY_exp]

@[simp, grind =]
theorem kerMinorSyzygyMapEquiv_apply (x : LinearMap.ker (minorSyzygyMap R)) :
    kerMinorSyzygyMapEquiv R x =
      ![x.1.1.1.coeff (bihomBilinearExp 2 0), x.1.1.1.coeff (bihomBilinearExp 2 1),
        -x.1.2.1.1.coeff (bihomBilinearExp 1 2), x.1.1.1.coeff (bihomBilinearExp 0 2),
        x.1.1.1.coeff (bihomBilinearExp 1 2), -x.1.2.1.1.coeff (bihomBilinearExp 2 1)] := rfl

@[simp, grind =]
theorem kerMinorSyzygyMapEquiv_symm_apply (c : Fin 6 → R) :
    (kerMinorSyzygyMapEquiv R).symm c = ∑ k : Fin 6, c k • koszulKerBasisVec R k := rfl

variable {R}

/-- Over any field $K$, the Koszul syzygy kernel of `minorSyzygyMap K` has dimension $6$. -/
theorem finrank_ker_minorSyzygyMap (K : Type*) [Field K] :
    Module.finrank K (LinearMap.ker (minorSyzygyMap K)) = 6 := by
  rw [(kerMinorSyzygyMapEquiv K).finrank_eq, Module.finrank_fin_fun]

/-- Over any field $K$, the image of `minorSyzygyMap K` inside $V_{2, 2}(K)$ has dimension $21$. -/
theorem finrank_range_minorSyzygyMap (K : Type*) [Field K] :
    Module.finrank K (LinearMap.range (minorSyzygyMap K)) = 21 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (minorSyzygyMap K)
  rw [finrank_ker_minorSyzygyMap, Module.finrank_prod, Module.finrank_prod,
    finrank_bihomSubmodule_one_one] at hrn
  omega

/-- Diagonal double-conic $(2, 2)$-form
$q(x) q(y) + m_{0, 1} l_1 + m_{0, 2} l_2 + m_{1, 2} l_3$ on $\mathbb{P}^2 \times \mathbb{P}^2$. -/
noncomputable def diagDoubleConicForm (q : MvPolynomial (Fin 3) R)
    (l₁ l₂ l₃ : BihomPoly R) : BihomPoly R :=
  embedLeftAlgHom R q * embedRightAlgHom R q +
    diagMinor 0 1 * l₁ + diagMinor 0 2 * l₂ + diagMinor 1 2 * l₃

/-- Unfolding identity for `AlgebraicGeometry.diagDoubleConicForm`. -/
theorem diagDoubleConicForm_def (q : MvPolynomial (Fin 3) R) (l₁ l₂ l₃ : BihomPoly R) :
    diagDoubleConicForm q l₁ l₂ l₃ =
      embedLeftAlgHom R q * embedRightAlgHom R q +
        diagMinor 0 1 * l₁ + diagMinor 0 2 * l₂ + diagMinor 1 2 * l₃ := rfl

/-- If $q$ is a ternary quadratic form and $l_1, l_2, l_3$ are $(1, 1)$-bihomogeneous forms, then
`diagDoubleConicForm q l₁ l₂ l₃` is $(2, 2)$-bihomogeneous. -/
theorem isBihomogeneous_diagDoubleConicForm {q : MvPolynomial (Fin 3) R}
    {l₁ l₂ l₃ : BihomPoly R} (hq : q.IsHomogeneous 2)
    (hl₁ : IsBihomogeneous 1 1 l₁) (hl₂ : IsBihomogeneous 1 1 l₂)
    (hl₃ : IsBihomogeneous 1 1 l₃) :
    IsBihomogeneous 2 2 (diagDoubleConicForm q l₁ l₂ l₃) := by
  rw [diagDoubleConicForm_def]
  have hqq : IsBihomogeneous 2 2 (embedLeftAlgHom R q * embedRightAlgHom R q) := by
    simpa using (isBihomogeneous_embedLeftAlgHom hq).mul (isBihomogeneous_embedRightAlgHom hq)
  exact ((hqq.add ((isBihomogeneous_diagMinor 0 1).mul hl₁)).add
    ((isBihomogeneous_diagMinor 0 2).mul hl₂)).add ((isBihomogeneous_diagMinor 1 2).mul hl₃)

/-- Restricting `diagDoubleConicForm q l₁ l₂ l₃` to the diagonal yields $q^2$. -/
@[simp, grind =]
theorem diagonalRestrictAlgHom_diagDoubleConicForm (q : MvPolynomial (Fin 3) R)
    (l₁ l₂ l₃ : BihomPoly R) :
    diagonalRestrictAlgHom R (diagDoubleConicForm q l₁ l₂ l₃) = q ^ 2 := by
  simp only [diagDoubleConicForm_def, map_add, map_mul, diagonalRestrictAlgHom_embedLeftAlgHom,
    diagonalRestrictAlgHom_embedRightAlgHom, diagonalRestrictAlgHom_diagMinor, zero_mul, add_zero,
    sq]

/-- Over any field $K$, the parameter count for the diagonal double-conic family modulo scaling and
diagonal $\mathrm{PGL}_3$-action is $6 + (3 \cdot 9 - 6) - 1 - 8 = 18$. -/
theorem diagDoubleConic_param_count (K : Type*) [Field K] :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 3) K 2) +
      (3 * Module.finrank K (bihomSubmodule K 1 1) -
        Module.finrank K (LinearMap.ker (minorSyzygyMap K))) - 1 - 8 = 18 := by
  rw [finrank_homogeneousSubmodule_two, finrank_bihomSubmodule_one_one,
    finrank_ker_minorSyzygyMap]

end DiagonalMinorsAndKoszul

end AlgebraicGeometry
