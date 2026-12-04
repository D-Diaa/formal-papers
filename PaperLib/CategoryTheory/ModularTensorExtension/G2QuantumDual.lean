module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2QuantumFree
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Ring

/-!
# Linear-Algebraic Free Space, Radical, and Canonical Dual Basis for $U_v(\mathfrak{g}_2)$

Building on `G2QuantumFree`, this module defines:

- The finite-dimensional graded free space `G2Free F ν := G2Word ν → F`, concatenation product
  `mulFree`, skew-derivations `leftR` and `rightR`, symmetric bilinear form `g2Pair`, and its
  radical `g2Rad` (a two-sided ideal preserved by `leftR` and `rightR`).
- Canonical dual basis pairs `G2DualBasis v ν` modulo `g2Rad v ν`, together with the
  basis-independent evaluation formula `g2DualBasis_eval_eq_of_pair`, the skew-derivation
  recurrences `g2DualBasis_leftR_sum` / `g2DualBasis_rightR_sum`, and coalgebra compatibility
  `g2DualBasis_coprod_sum`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section FieldSetup

variable {F : Type*} [Field F]

/-! ### 1. Graded Free Space `G2Free`, Multiplication, Skew-Derivations, and `g2Pair` -/

/-- The finite-dimensional graded piece $f'_\nu = (\mathrm{G2Word}\,\nu \to F)$. -/
abbrev G2Free (F : Type*) (ν : ℕ × ℕ) : Type _ := G2Word ν → F

/-- Basis vector corresponding to a word `w : G2Word ν`. -/
def g2BasisVec {ν : ℕ × ℕ} (w : G2Word ν) : G2Free F ν := Pi.single w 1

lemma g2BasisVec_def {ν : ℕ × ℕ} (w : G2Word ν) :
    g2BasisVec (F := F) w = Pi.single w 1 := rfl

@[simp] lemma g2BasisVec_apply {ν : ℕ × ℕ} (w u : G2Word ν) :
    g2BasisVec (F := F) w u = if u = w then 1 else 0 := by
  simp [g2BasisVec, Pi.single_apply]

/-- Bilinear multiplication on `G2Free F` by word concatenation. -/
def mulFree (ν₁ ν₂ : ℕ × ℕ) : G2Free F ν₁ →ₗ[F] G2Free F ν₂ →ₗ[F] G2Free F (ν₁ + ν₂) :=
  LinearMap.mk₂ F
    (fun x y w ↦ ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
      if u₁.1 ++ u₂.1 = w.1 then x u₁ * y u₂ else 0)
    (fun x₁ x₂ y ↦ by
      funext w; simp only [Pi.add_apply, add_mul, ite_add_zero, Finset.sum_add_distrib])
    (fun c x y ↦ by
      funext w
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ by split_ifs <;> simp)
    (fun x y₁ y₂ ↦ by
      funext w; simp only [Pi.add_apply, mul_add, ite_add_zero, Finset.sum_add_distrib])
    (fun c x y ↦ by
      funext w
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ by
        split_ifs <;> ring)

@[simp] lemma mulFree_basisVec {ν₁ ν₂ : ℕ × ℕ} (w₁ : G2Word ν₁) (w₂ : G2Word ν₂) :
    mulFree (F := F) ν₁ ν₂ (g2BasisVec w₁) (g2BasisVec w₂) = g2BasisVec (w₁.append w₂) := by
  funext w
  simp only [mulFree, LinearMap.mk₂_apply, g2BasisVec_apply]
  rw [Finset.sum_eq_single w₁]
  · rw [Finset.sum_eq_single w₂]
    · simp only [↓reduceIte, mul_one]
      by_cases h : w = w₁.append w₂
      · subst h; simp only [G2Word.append_val, ↓reduceIte]
      · have hne : w₁.1 ++ w₂.1 ≠ w.1 := fun heq ↦ h (Subtype.ext heq.symm)
        simp [h, hne]
    · intro u₂ _ hu₂; simp [hu₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u₁ _ hu₁; exact Finset.sum_eq_zero fun u₂ _ ↦ by simp [hu₁]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Left skew-derivation linear map ${}_i r : f'_{e_i + \nu} \to f'_\nu$. -/
def leftR (v : Fˣ) (i : Fin 2) (ν : ℕ × ℕ) :
    G2Free F (g2UnitDeg i + ν) →ₗ[F] G2Free F ν where
  toFun x u := ∑ w : G2Word (g2UnitDeg i + ν), x w * leftRCoeff v i w.1 u.1
  map_add' x y := by funext u; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by funext u; simp [mul_assoc, Finset.mul_sum]

lemma leftR_apply (v : Fˣ) (i : Fin 2) (ν : ℕ × ℕ)
    (x : G2Free F (g2UnitDeg i + ν)) (u : G2Word ν) :
    leftR v i ν x u = ∑ w : G2Word (g2UnitDeg i + ν), x w * leftRCoeff v i w.1 u.1 := rfl

/-- Right skew-derivation linear map $r_i : f'_{\nu + e_i} \to f'_\nu$. -/
def rightR (v : Fˣ) (i : Fin 2) (ν : ℕ × ℕ) :
    G2Free F (ν + g2UnitDeg i) →ₗ[F] G2Free F ν where
  toFun x u := ∑ w : G2Word (ν + g2UnitDeg i), x w * rightRCoeff v i w.1 u.1
  map_add' x y := by funext u; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by funext u; simp [mul_assoc, Finset.mul_sum]

lemma rightR_apply (v : Fˣ) (i : Fin 2) (ν : ℕ × ℕ)
    (x : G2Free F (ν + g2UnitDeg i)) (u : G2Word ν) :
    rightR v i ν x u = ∑ w : G2Word (ν + g2UnitDeg i), x w * rightRCoeff v i w.1 u.1 := rfl

/-- Symmetric bilinear form `g2Pair v ν` on `G2Free F ν`. -/
def g2Pair (v : Fˣ) (ν : ℕ × ℕ) : G2Free F ν →ₗ[F] G2Free F ν →ₗ[F] F :=
  LinearMap.mk₂ F
    (fun x y ↦ ∑ w₁ : G2Word ν, ∑ w₂ : G2Word ν, x w₁ * y w₂ * pairWord v w₁.1 w₂.1)
    (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun x y₁ y₂ ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

lemma g2Pair_apply (v : Fˣ) {ν : ℕ × ℕ} (x y : G2Free F ν) :
    g2Pair v ν x y = ∑ w₁ : G2Word ν, ∑ w₂ : G2Word ν, x w₁ * y w₂ * pairWord v w₁.1 w₂.1 := rfl

lemma g2Pair_basisVec_right (v : Fˣ) {ν : ℕ × ℕ} (x : G2Free F ν) (u : G2Word ν) :
    g2Pair v ν x (g2BasisVec u) = ∑ w : G2Word ν, x w * pairWord v w.1 u.1 := by
  rw [g2Pair_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_eq_single u]
  · simp [g2BasisVec]
  · intro b _ hb; simp [g2BasisVec, hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[simp] lemma g2Pair_basisVec (v : Fˣ) {ν : ℕ × ℕ} (w₁ w₂ : G2Word ν) :
    g2Pair v ν (g2BasisVec w₁) (g2BasisVec w₂) = pairWord v w₁.1 w₂.1 := by
  rw [g2Pair_basisVec_right, Finset.sum_eq_single w₁]
  · simp [g2BasisVec]
  · intro u _ hu; simp [g2BasisVec, hu]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma g2Pair_symm (v : Fˣ) {ν : ℕ × ℕ} (x y : G2Free F ν) :
    g2Pair v ν x y = g2Pair v ν y x := by
  rw [g2Pair_apply, g2Pair_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [pairWord_symm]; ring

/-- Pairing a concatenated product `mulFree x y` against `z` expands via `coprodCoeff`. -/
lemma g2Pair_mulFree (v : Fˣ) {ν₁ ν₂ : ℕ × ℕ}
    (x : G2Free F ν₁) (y : G2Free F ν₂) (z : G2Free F (ν₁ + ν₂)) :
    g2Pair v (ν₁ + ν₂) (mulFree ν₁ ν₂ x y) z =
      ∑ w : G2Word (ν₁ + ν₂), z w *
        ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
          coprodCoeff v w.1 u₁.1 u₂.1 *
            g2Pair v ν₁ x (g2BasisVec u₁) * g2Pair v ν₂ y (g2BasisVec u₂) := by
  rw [g2Pair_apply]
  have h1 :
      (∑ a : G2Word (ν₁ + ν₂), ∑ w : G2Word (ν₁ + ν₂),
        mulFree ν₁ ν₂ x y a * z w * pairWord v a.1 w.1) =
      ∑ w : G2Word (ν₁ + ν₂), z w *
        ∑ w₁ : G2Word ν₁, ∑ w₂ : G2Word ν₂,
          x w₁ * y w₂ * pairWord v (w₁.1 ++ w₂.1) w.1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [mulFree, LinearMap.mk₂_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
    rw [Finset.sum_eq_single (w₁.append w₂)]
    · simp only [G2Word.append_val, ↓reduceIte]; ring
    · intro a _ ha
      have hne : w₁.1 ++ w₂.1 ≠ a.1 := fun h ↦ ha (Subtype.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  simp_rw [pairWord_append_left v, g2Pair_basisVec_right]
  calc ∑ w₁ : G2Word ν₁, ∑ w₂ : G2Word ν₂, x w₁ * y w₂ *
          ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
            coprodCoeff v w.1 u₁.1 u₂.1 * pairWord v w₁.1 u₁.1 * pairWord v w₂.1 u₂.1
      = ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂, ∑ w₁ : G2Word ν₁, ∑ w₂ : G2Word ν₂,
          coprodCoeff v w.1 u₁.1 u₂.1 * (x w₁ * pairWord v w₁.1 u₁.1) *
            (y w₂ * pairWord v w₂.1 u₂.1) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext w₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        conv_lhs => arg 2; ext w₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ by ring
    _ = ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
          coprodCoeff v w.1 u₁.1 u₂.1 *
            (∑ w₁ : G2Word ν₁, x w₁ * pairWord v w₁.1 u₁.1) *
            (∑ w₂ : G2Word ν₂, y w₂ * pairWord v w₂.1 u₂.1) := by
        refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]

lemma g2Pair_leftR (v : Fˣ) (i : Fin 2) {ν : ℕ × ℕ}
    (x : G2Free F ν) (y : G2Free F (g2UnitDeg i + ν)) :
    g2Pair v (g2UnitDeg i + ν) (mulFree (g2UnitDeg i) ν (g2BasisVec (G2Word.single i)) x) y =
      (g2Denom v i)⁻¹ * g2Pair v ν x (leftR v i ν y) := by
  rw [g2Pair_mulFree]
  have hLHS :
      (∑ w : G2Word (g2UnitDeg i + ν), y w *
        ∑ u₁ : G2Word (g2UnitDeg i), ∑ u₂ : G2Word ν,
          coprodCoeff v w.1 u₁.1 u₂.1 *
            g2Pair v (g2UnitDeg i) (g2BasisVec (G2Word.single i)) (g2BasisVec u₁) *
            g2Pair v ν x (g2BasisVec u₂)) =
      (g2Denom v i)⁻¹ * ∑ w : G2Word (g2UnitDeg i + ν), ∑ u₂ : G2Word ν,
        y w * leftRCoeff v i w.1 u₂.1 * g2Pair v ν x (g2BasisVec u₂) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single (G2Word.single i)]
    · rw [g2Pair_basisVec, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      change y w * (leftRCoeff v i w.1 u₂.1 * pairWord v [i] [i] *
        g2Pair v ν x (g2BasisVec u₂)) = _
      rw [pairWord_single_self]; ring
    · intro u₁ _ hu₁; exact (hu₁ (g2Word_eq_single u₁)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS]
  congr 1
  rw [g2Pair_apply]
  simp_rw [g2Pair_basisVec_right, leftR, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext u₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
  refine Finset.sum_congr rfl fun w _ ↦ by ring

lemma g2Pair_rightR (v : Fˣ) (i : Fin 2) {ν : ℕ × ℕ}
    (x : G2Free F ν) (y : G2Free F (ν + g2UnitDeg i)) :
    g2Pair v (ν + g2UnitDeg i) (mulFree ν (g2UnitDeg i) x (g2BasisVec (G2Word.single i))) y =
      (g2Denom v i)⁻¹ * g2Pair v ν x (rightR v i ν y) := by
  rw [g2Pair_mulFree]
  have hLHS :
      (∑ w : G2Word (ν + g2UnitDeg i), y w *
        ∑ u₁ : G2Word ν, ∑ u₂ : G2Word (g2UnitDeg i),
          coprodCoeff v w.1 u₁.1 u₂.1 *
            g2Pair v ν x (g2BasisVec u₁) *
            g2Pair v (g2UnitDeg i) (g2BasisVec (G2Word.single i)) (g2BasisVec u₂)) =
      (g2Denom v i)⁻¹ * ∑ w : G2Word (ν + g2UnitDeg i), ∑ u₁ : G2Word ν,
        y w * rightRCoeff v i w.1 u₁.1 * g2Pair v ν x (g2BasisVec u₁) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_eq_single (G2Word.single i)]
    · rw [g2Pair_basisVec]
      change y w * (rightRCoeff v i w.1 u₁.1 * g2Pair v ν x (g2BasisVec u₁) *
        pairWord v [i] [i]) = _
      rw [pairWord_single_self]; ring
    · intro u₂ _ hu₂; exact (hu₂ (g2Word_eq_single u₂)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS]
  congr 1
  rw [g2Pair_apply]
  simp_rw [g2Pair_basisVec_right, rightR, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext u₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun u₁ _ ↦ ?_
  refine Finset.sum_congr rfl fun w _ ↦ by ring

/-! ### 2. Radical `g2Rad` as Two-Sided Ideal Preserved by `leftR` / `rightR` -/

/-- The radical $\mathrm{rad}_\nu = \ker(\langle -, - \rangle_\nu) \subseteq f'_\nu$. -/
def g2Rad (v : Fˣ) (ν : ℕ × ℕ) : Submodule F (G2Free F ν) :=
  LinearMap.ker (g2Pair v ν)

lemma mem_g2Rad_iff (v : Fˣ) {ν : ℕ × ℕ} {x : G2Free F ν} :
    x ∈ g2Rad v ν ↔ ∀ y : G2Free F ν, g2Pair v ν x y = 0 := by
  simp only [g2Rad, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]

lemma mem_g2Rad_iff_basis (v : Fˣ) {ν : ℕ × ℕ} {x : G2Free F ν} :
    x ∈ g2Rad v ν ↔ ∀ w : G2Word ν, g2Pair v ν x (g2BasisVec w) = 0 := by
  rw [mem_g2Rad_iff]
  constructor
  · intro h w; exact h (g2BasisVec w)
  · intro h y
    have hy : y = ∑ w : G2Word ν, y w • g2BasisVec w := by
      funext w; simp [g2BasisVec, Pi.single_apply]
    rw [hy, map_sum]
    exact Finset.sum_eq_zero fun w _ ↦ by rw [map_smul, h w, smul_zero]

/-- `g2Rad` is a two-sided ideal of `G2Free`: left multiplication preserves `g2Rad`. -/
theorem mulFree_mem_g2Rad_right (v : Fˣ) {ν₁ ν₂ : ℕ × ℕ}
    (x : G2Free F ν₁) {y : G2Free F ν₂} (hy : y ∈ g2Rad v ν₂) :
    mulFree ν₁ ν₂ x y ∈ g2Rad v (ν₁ + ν₂) := by
  rw [mem_g2Rad_iff]
  intro z
  rw [g2Pair_mulFree]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have h0 : ∀ u₂ : G2Word ν₂, g2Pair v ν₂ y (g2BasisVec u₂) = 0 :=
    (mem_g2Rad_iff_basis v).mp hy
  simp [h0]

/-- `g2Rad` is a two-sided ideal of `G2Free`: right multiplication preserves `g2Rad`. -/
theorem mulFree_mem_g2Rad_left (v : Fˣ) {ν₁ ν₂ : ℕ × ℕ}
    {x : G2Free F ν₁} (hx : x ∈ g2Rad v ν₁) (y : G2Free F ν₂) :
    mulFree ν₁ ν₂ x y ∈ g2Rad v (ν₁ + ν₂) := by
  rw [mem_g2Rad_iff]
  intro z
  rw [g2Pair_mulFree]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have h0 : ∀ u₁ : G2Word ν₁, g2Pair v ν₁ x (g2BasisVec u₁) = 0 :=
    (mem_g2Rad_iff_basis v).mp hx
  simp [h0]

/-- Skew-derivations preserve `g2Rad` when $v^{d_i} - v^{-d_i} \neq 0$. -/
theorem leftR_mem_g2Rad {v : Fˣ} (hv : ValidParam v) (i : Fin 2) {ν : ℕ × ℕ}
    {y : G2Free F (g2UnitDeg i + ν)} (hy : y ∈ g2Rad v (g2UnitDeg i + ν)) :
    leftR v i ν y ∈ g2Rad v ν := by
  rw [mem_g2Rad_iff]
  intro x
  rw [g2Pair_symm]
  have h := g2Pair_leftR v i x y
  rw [g2Pair_symm, (mem_g2Rad_iff v).mp hy _] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (hv.denom_ne_zero i))

theorem rightR_mem_g2Rad {v : Fˣ} (hv : ValidParam v) (i : Fin 2) {ν : ℕ × ℕ}
    {y : G2Free F (ν + g2UnitDeg i)} (hy : y ∈ g2Rad v (ν + g2UnitDeg i)) :
    rightR v i ν y ∈ g2Rad v ν := by
  rw [mem_g2Rad_iff]
  intro x
  rw [g2Pair_symm]
  have h := g2Pair_rightR v i x y
  rw [g2Pair_symm, (mem_g2Rad_iff v).mp hy _] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (hv.denom_ne_zero i))

/-! ### 3. Canonical Dual Basis Modulo `g2Rad` and Dual Tensor $\Omega_\nu$ -/

/-- A dual basis pair modulo `g2Rad v ν` of size `d`: lifts `(b_r, b^*_r)` of a pair of dual
bases of the nondegenerate quotient $f_\nu = f'_\nu / \mathrm{rad}_\nu$. -/
structure G2DualBasis (v : Fˣ) (ν : ℕ × ℕ) where
  /-- Dimension of the nondegenerate quotient $f_\nu = f'_\nu / \mathrm{rad}_\nu$. -/
  dim : ℕ
  /-- Primal basis lifts in `G2Free F ν`. -/
  b : Fin dim → G2Free F ν
  /-- Dual basis lifts in `G2Free F ν`. -/
  bStar : Fin dim → G2Free F ν
  repr_b : ∀ x : G2Free F ν, x - ∑ r : Fin dim, g2Pair v ν x (bStar r) • b r ∈ g2Rad v ν
  repr_bStar : ∀ x : G2Free F ν, x - ∑ r : Fin dim, g2Pair v ν (b r) x • bStar r ∈ g2Rad v ν

/-- Existence of a canonical dual basis pair modulo `g2Rad v ν` for every multidegree `ν`. -/
noncomputable def g2DualBasis (v : Fˣ) (ν : ℕ × ℕ) : G2DualBasis v ν := by
  let R := g2Rad v ν
  let Q := G2Free F ν ⧸ R
  let B1 : G2Free F ν →ₗ[F] Module.Dual F Q :=
    { toFun := fun x ↦ R.liftQ (g2Pair v ν x) (fun y hy ↦ by
        rw [LinearMap.mem_ker, g2Pair_symm]; exact (mem_g2Rad_iff v).mp hy x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective R q
        simp [Submodule.liftQ_apply]
      map_smul' := fun c x ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective R q
        simp [Submodule.liftQ_apply] }
  let BQ : Q →ₗ[F] Module.Dual F Q :=
    R.liftQ B1 (fun x hx ↦ by
      rw [LinearMap.mem_ker]
      exact LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective R q
        exact (mem_g2Rad_iff v).mp hx y)
  have hBQ_apply (x y : G2Free F ν) :
      BQ (R.mkQ x) (R.mkQ y) = g2Pair v ν x y := rfl
  have hBQ_inj : Function.Injective BQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R q
    rw [Submodule.Quotient.mk_eq_zero, mem_g2Rad_iff]
    intro y
    have hq' := LinearMap.congr_fun hq (R.mkQ y)
    rw [← hBQ_apply]
    exact hq'
  have hfin_dual : Module.finrank F (Module.Dual F Q) = Module.finrank F Q :=
    Subspace.dual_finrank_eq
  have hBQ_bij : Function.Bijective BQ :=
    ⟨hBQ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dual.symm).mp hBQ_inj⟩
  let eBQ : Q ≃ₗ[F] Module.Dual F Q := LinearEquiv.ofBijective BQ hBQ_bij
  let d := Module.finrank F Q
  let basisQ : Module.Basis (Fin d) F Q := Module.finBasis F Q
  let b : Fin d → G2Free F ν := fun r ↦ (Submodule.Quotient.mk_surjective R (basisQ r)).choose
  have hb (r : Fin d) : R.mkQ (b r) = basisQ r :=
    (Submodule.Quotient.mk_surjective R (basisQ r)).choose_spec
  let bStar : Fin d → G2Free F ν :=
    fun r ↦ (Submodule.Quotient.mk_surjective R (eBQ.symm (basisQ.dualBasis r))).choose
  have hbStar (r : Fin d) : R.mkQ (bStar r) = eBQ.symm (basisQ.dualBasis r) :=
    (Submodule.Quotient.mk_surjective R (eBQ.symm (basisQ.dualBasis r))).choose_spec
  refine ⟨d, b, bStar, ?_, ?_⟩
  · intro x
    rw [← Submodule.Quotient.mk_eq_zero (p := R)]
    change R.mkQ (x - ∑ r : Fin d, g2Pair v ν x (bStar r) • b r) = 0
    rw [map_sub, map_sum]
    simp only [map_smul, hb]
    have hcoeff (r : Fin d) : g2Pair v ν x (bStar r) = basisQ.repr (R.mkQ x) r := by
      rw [g2Pair_symm, ← hBQ_apply, hbStar]
      change eBQ (eBQ.symm (basisQ.dualBasis r)) (R.mkQ x) = _
      rw [eBQ.apply_symm_apply, basisQ.dualBasis_apply]
    simp_rw [hcoeff]
    rw [basisQ.sum_repr, sub_self]
  · intro x
    rw [← Submodule.Quotient.mk_eq_zero (p := R)]
    apply hBQ_inj
    change BQ (R.mkQ (x - ∑ r : Fin d, g2Pair v ν (b r) x • bStar r)) = BQ 0
    rw [map_zero, map_sub, map_sub, sub_eq_zero]
    apply basisQ.ext
    intro s
    rw [← hb s, map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbStar]
    have hterm (r : Fin d) :
        BQ (eBQ.symm (basisQ.dualBasis r)) (basisQ s) = if r = s then 1 else 0 := by
      change eBQ (eBQ.symm (basisQ.dualBasis r)) (basisQ s) = _
      rw [eBQ.apply_symm_apply, basisQ.dualBasis_apply_self]
      simp only [eq_comm]
    rw [hBQ_apply, hb s]
    simp_rw [hterm]
    rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte, mul_one, g2Pair_symm]
    · intro r _ hrs; simp [hrs]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Basis-independent evaluation of $\Omega_\nu$**: if $\varphi(w) = \langle w, z \rangle$ for
all $w$ and $\beta$ vanishes on `g2Rad v ν`, then
$\sum_r \varphi(b_r) \cdot \beta(b^*_r) = \beta(z)$. -/
theorem g2DualBasis_eval_eq_of_pair {v : Fˣ} {ν : ℕ × ℕ} (D : G2DualBasis v ν)
    {M : Type*} [AddCommGroup M] [Module F M]
    (β : G2Free F ν →ₗ[F] M) (hβ : ∀ x ∈ g2Rad v ν, β x = 0)
    (φ : G2Free F ν →ₗ[F] F) (z : G2Free F ν)
    (hz : ∀ x : G2Free F ν, φ x = g2Pair v ν x z) :
    (∑ r : Fin D.dim, φ (D.b r) • β (D.bStar r)) = β z := by
  have hsub := hβ _ (D.repr_bStar z)
  simp only [map_sub, map_sum, map_smul, sub_eq_zero] at hsub
  rw [hsub]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [hz (D.b r)]

/-- **Left skew-derivation recurrence for $\Omega_\nu$**: for any `α` vanishing on `g2Rad v ν`
and `β` vanishing on `g2Rad v (e_i + ν)`,
$\sum_{r \in B_{e_i + \nu}} \alpha({}_i r(b_r)) \cdot \beta(b^*_r) =
(v^{d_i} - v^{-d_i}) \sum_{s \in B_\nu} \alpha(b_s) \cdot \beta([i] \cdot b^*_s)$. -/
theorem g2DualBasis_leftR_sum {v : Fˣ} (hv : ValidParam v) (i : Fin 2) (ν : ℕ × ℕ)
    {M : Type*} [AddCommGroup M] [Module F M]
    (D₁ : G2DualBasis v (g2UnitDeg i + ν)) (D₀ : G2DualBasis v ν)
    (α : G2Free F ν →ₗ[F] F) (hα : ∀ x ∈ g2Rad v ν, α x = 0)
    (β : G2Free F (g2UnitDeg i + ν) →ₗ[F] M)
    (hβ : ∀ x ∈ g2Rad v (g2UnitDeg i + ν), β x = 0) :
    (∑ r : Fin D₁.dim, α (leftR v i ν (D₁.b r)) • β (D₁.bStar r)) =
      g2Denom v i • ∑ s : Fin D₀.dim, α (D₀.b s) •
        β (mulFree (g2UnitDeg i) ν (g2BasisVec (G2Word.single i)) (D₀.bStar s)) := by
  have h1 (r : Fin D₁.dim) :
      α (leftR v i ν (D₁.b r)) =
        ∑ s : Fin D₀.dim, g2Pair v ν (leftR v i ν (D₁.b r)) (D₀.bStar s) * α (D₀.b s) := by
    have hsub := hα _ (D₀.repr_b (leftR v i ν (D₁.b r)))
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at hsub
    exact hsub
  simp_rw [h1, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpair (r : Fin D₁.dim) :
      g2Pair v ν (leftR v i ν (D₁.b r)) (D₀.bStar s) =
        g2Denom v i * g2Pair v (g2UnitDeg i + ν) (D₁.b r)
          (mulFree (g2UnitDeg i) ν (g2BasisVec (G2Word.single i)) (D₀.bStar s)) := by
    rw [g2Pair_symm v (leftR v i ν (D₁.b r)), g2Pair_symm v (D₁.b r),
      g2Pair_leftR v i (D₀.bStar s) (D₁.b r), ← mul_assoc,
      mul_inv_cancel₀ (hv.denom_ne_zero i), one_mul]
  have hsum :
      (∑ r : Fin D₁.dim,
        (g2Pair v ν (leftR v i ν (D₁.b r)) (D₀.bStar s) * α (D₀.b s)) • β (D₁.bStar r)) =
      (g2Denom v i * α (D₀.b s)) •
        ∑ r : Fin D₁.dim,
          g2Pair v (g2UnitDeg i + ν) (D₁.b r)
            (mulFree (g2UnitDeg i) ν (g2BasisVec (G2Word.single i)) (D₀.bStar s)) •
            β (D₁.bStar r) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hpair r, smul_smul]; congr 1; ring
  rw [hsum]
  have hev := g2DualBasis_eval_eq_of_pair D₁ β hβ
    ((g2Pair v (g2UnitDeg i + ν)).flip
      (mulFree (g2UnitDeg i) ν (g2BasisVec (G2Word.single i)) (D₀.bStar s)))
    (mulFree (g2UnitDeg i) ν (g2BasisVec (G2Word.single i)) (D₀.bStar s))
    (fun _ ↦ rfl)
  simp only [LinearMap.flip_apply] at hev
  rw [hev, mul_smul]

/-- **Right skew-derivation recurrence for $\Omega_\nu$**: for any `α` vanishing on `g2Rad v ν`
and `β` vanishing on `g2Rad v (ν + e_i)`,
$\sum_{r \in B_{\nu + e_i}} \alpha(r_i(b_r)) \cdot \beta(b^*_r) =
(v^{d_i} - v^{-d_i}) \sum_{s \in B_\nu} \alpha(b_s) \cdot \beta(b^*_s \cdot [i])$. -/
theorem g2DualBasis_rightR_sum {v : Fˣ} (hv : ValidParam v) (i : Fin 2) (ν : ℕ × ℕ)
    {M : Type*} [AddCommGroup M] [Module F M]
    (D₁ : G2DualBasis v (ν + g2UnitDeg i)) (D₀ : G2DualBasis v ν)
    (α : G2Free F ν →ₗ[F] F) (hα : ∀ x ∈ g2Rad v ν, α x = 0)
    (β : G2Free F (ν + g2UnitDeg i) →ₗ[F] M)
    (hβ : ∀ x ∈ g2Rad v (ν + g2UnitDeg i), β x = 0) :
    (∑ r : Fin D₁.dim, α (rightR v i ν (D₁.b r)) • β (D₁.bStar r)) =
      g2Denom v i • ∑ s : Fin D₀.dim, α (D₀.b s) •
        β (mulFree ν (g2UnitDeg i) (D₀.bStar s) (g2BasisVec (G2Word.single i))) := by
  have h1 (r : Fin D₁.dim) :
      α (rightR v i ν (D₁.b r)) =
        ∑ s : Fin D₀.dim, g2Pair v ν (rightR v i ν (D₁.b r)) (D₀.bStar s) * α (D₀.b s) := by
    have hsub := hα _ (D₀.repr_b (rightR v i ν (D₁.b r)))
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at hsub
    exact hsub
  simp_rw [h1, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpair (r : Fin D₁.dim) :
      g2Pair v ν (rightR v i ν (D₁.b r)) (D₀.bStar s) =
        g2Denom v i * g2Pair v (ν + g2UnitDeg i) (D₁.b r)
          (mulFree ν (g2UnitDeg i) (D₀.bStar s) (g2BasisVec (G2Word.single i))) := by
    rw [g2Pair_symm v (rightR v i ν (D₁.b r)), g2Pair_symm v (D₁.b r),
      g2Pair_rightR v i (D₀.bStar s) (D₁.b r), ← mul_assoc,
      mul_inv_cancel₀ (hv.denom_ne_zero i), one_mul]
  have hsum :
      (∑ r : Fin D₁.dim,
        (g2Pair v ν (rightR v i ν (D₁.b r)) (D₀.bStar s) * α (D₀.b s)) • β (D₁.bStar r)) =
      (g2Denom v i * α (D₀.b s)) •
        ∑ r : Fin D₁.dim,
          g2Pair v (ν + g2UnitDeg i) (D₁.b r)
            (mulFree ν (g2UnitDeg i) (D₀.bStar s) (g2BasisVec (G2Word.single i))) •
            β (D₁.bStar r) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hpair r, smul_smul]; congr 1; ring
  rw [hsum]
  have hev := g2DualBasis_eval_eq_of_pair D₁ β hβ
    ((g2Pair v (ν + g2UnitDeg i)).flip
      (mulFree ν (g2UnitDeg i) (D₀.bStar s) (g2BasisVec (G2Word.single i))))
    (mulFree ν (g2UnitDeg i) (D₀.bStar s) (g2BasisVec (G2Word.single i)))
    (fun _ ↦ rfl)
  simp only [LinearMap.flip_apply] at hev
  rw [hev, mul_smul]

/-- **Coalgebra compatibility of $\Omega_\nu$** (key ingredient for both braiding hexagons):
for any `α₁, α₂` vanishing on `g2Rad` and `β` vanishing on `g2Rad v (ν₁ + ν₂)`, contracting the
twisted coproduct of `b_r` against `α₁ ⊗ α₂` equals contracting `b_{r₁} · b_{r₂}` against `β`. -/
theorem g2DualBasis_coprod_sum {v : Fˣ} (ν₁ ν₂ : ℕ × ℕ)
    {M : Type*} [AddCommGroup M] [Module F M]
    (D₁₂ : G2DualBasis v (ν₁ + ν₂)) (D₁ : G2DualBasis v ν₁) (D₂ : G2DualBasis v ν₂)
    (α₁ : G2Free F ν₁ →ₗ[F] F) (hα₁ : ∀ x ∈ g2Rad v ν₁, α₁ x = 0)
    (α₂ : G2Free F ν₂ →ₗ[F] F) (hα₂ : ∀ x ∈ g2Rad v ν₂, α₂ x = 0)
    (β : G2Free F (ν₁ + ν₂) →ₗ[F] M) (hβ : ∀ x ∈ g2Rad v (ν₁ + ν₂), β x = 0) :
    (∑ r : Fin D₁₂.dim,
      (∑ w : G2Word (ν₁ + ν₂), ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
        D₁₂.b r w * coprodCoeff v w.1 u₁.1 u₂.1 * α₁ (g2BasisVec u₁) * α₂ (g2BasisVec u₂)) •
      β (D₁₂.bStar r)) =
    ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
      (α₁ (D₁.b r₁) * α₂ (D₂.b r₂)) • β (mulFree ν₁ ν₂ (D₁.bStar r₁) (D₂.bStar r₂)) := by
  have hα1_exp (u₁ : G2Word ν₁) :
      α₁ (g2BasisVec u₁) =
        ∑ r₁ : Fin D₁.dim, g2Pair v ν₁ (D₁.bStar r₁) (g2BasisVec u₁) * α₁ (D₁.b r₁) := by
    have h := hα₁ _ (D₁.repr_b (g2BasisVec u₁))
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at h
    rw [h]
    refine Finset.sum_congr rfl fun r₁ _ ↦ by rw [g2Pair_symm]
  have hα2_exp (u₂ : G2Word ν₂) :
      α₂ (g2BasisVec u₂) =
        ∑ r₂ : Fin D₂.dim, g2Pair v ν₂ (D₂.bStar r₂) (g2BasisVec u₂) * α₂ (D₂.b r₂) := by
    have h := hα₂ _ (D₂.repr_b (g2BasisVec u₂))
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at h
    rw [h]
    refine Finset.sum_congr rfl fun r₂ _ ↦ by rw [g2Pair_symm]
  have hcoeff (r : Fin D₁₂.dim) :
      (∑ w : G2Word (ν₁ + ν₂), ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
        D₁₂.b r w * coprodCoeff v w.1 u₁.1 u₂.1 * α₁ (g2BasisVec u₁) * α₂ (g2BasisVec u₂)) =
      ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
        (α₁ (D₁.b r₁) * α₂ (D₂.b r₂)) *
          g2Pair v (ν₁ + ν₂) (D₁₂.b r) (mulFree ν₁ ν₂ (D₁.bStar r₁) (D₂.bStar r₂)) := by
    have hpair_mul (r₁ : Fin D₁.dim) (r₂ : Fin D₂.dim) :
        g2Pair v (ν₁ + ν₂) (D₁₂.b r) (mulFree ν₁ ν₂ (D₁.bStar r₁) (D₂.bStar r₂)) =
          ∑ w : G2Word (ν₁ + ν₂), ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
            D₁₂.b r w * coprodCoeff v w.1 u₁.1 u₂.1 *
              g2Pair v ν₁ (D₁.bStar r₁) (g2BasisVec u₁) *
              g2Pair v ν₂ (D₂.bStar r₂) (g2BasisVec u₂) := by
      rw [g2Pair_symm, g2Pair_mulFree]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ by ring
    let f (w : G2Word (ν₁ + ν₂)) (u₁ : G2Word ν₁) (u₂ : G2Word ν₂)
        (r₁ : Fin D₁.dim) (r₂ : Fin D₂.dim) : F :=
      D₁₂.b r w * coprodCoeff v w.1 u₁.1 u₂.1 *
        g2Pair v ν₁ (D₁.bStar r₁) (g2BasisVec u₁) *
        g2Pair v ν₂ (D₂.bStar r₂) (g2BasisVec u₂) *
        (α₁ (D₁.b r₁) * α₂ (D₂.b r₂))
    have hL :
        (∑ w : G2Word (ν₁ + ν₂), ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
          D₁₂.b r w * coprodCoeff v w.1 u₁.1 u₂.1 * α₁ (g2BasisVec u₁) * α₂ (g2BasisVec u₂)) =
        ∑ w : G2Word (ν₁ + ν₂), ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
          ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim, f w u₁ u₂ r₁ r₂ := by
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u₁ _ ↦
        Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [hα1_exp u₁, hα2_exp u₂]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by
        dsimp only [f]; ring
    have hR :
        (∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
          (α₁ (D₁.b r₁) * α₂ (D₂.b r₂)) *
            g2Pair v (ν₁ + ν₂) (D₁₂.b r) (mulFree ν₁ ν₂ (D₁.bStar r₁) (D₂.bStar r₂))) =
        ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
          ∑ w : G2Word (ν₁ + ν₂), ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂, f w u₁ u₂ r₁ r₂ := by
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [hpair_mul r₁ r₂]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u₁ _ ↦
        Finset.sum_congr rfl fun u₂ _ ↦ by dsimp only [f]; ring
    rw [hL, hR]
    calc ∑ w, ∑ u₁, ∑ u₂, ∑ r₁, ∑ r₂, f w u₁ u₂ r₁ r₂
        = ∑ w, ∑ u₁, ∑ r₁, ∑ u₂, ∑ r₂, f w u₁ u₂ r₁ r₂ := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ w, ∑ r₁, ∑ u₁, ∑ u₂, ∑ r₂, f w u₁ u₂ r₁ r₂ := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r₁, ∑ w, ∑ u₁, ∑ u₂, ∑ r₂, f w u₁ u₂ r₁ r₂ := Finset.sum_comm
      _ = ∑ r₁, ∑ w, ∑ u₁, ∑ r₂, ∑ u₂, f w u₁ u₂ r₁ r₂ := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r₁, ∑ w, ∑ r₂, ∑ u₁, ∑ u₂, f w u₁ u₂ r₁ r₂ := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r₁, ∑ r₂, ∑ w, ∑ u₁, ∑ u₂, f w u₁ u₂ r₁ r₂ := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [hcoeff, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hev := g2DualBasis_eval_eq_of_pair D₁₂ β hβ
    ((g2Pair v (ν₁ + ν₂)).flip (mulFree ν₁ ν₂ (D₁.bStar r₁) (D₂.bStar r₂)))
    (mulFree ν₁ ν₂ (D₁.bStar r₁) (D₂.bStar r₂))
    (fun _ ↦ rfl)
  simp only [LinearMap.flip_apply] at hev
  rw [← hev, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]

end FieldSetup

end G2Quantum

end CategoryTheory
