module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CartanMatrix.Order
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Canonical Cartan Matrix, Euler Bilinear Form, and Coxeter Isometry

Given a finite weight sequence `p : Fin t → ℕ`, this module constructs the canonical Hom/Cartan
matrix, the unimodular Euler bilinear form, and the Coxeter transformation on the Grothendieck
lattice `StringGroup.CanonicalIndex p → ℤ`:

1. **Canonical Hom/Cartan matrix, explicit integer inverse, and unimodularity**: the upper
   unitriangular matrix `canonicalCartanMatrix p` ($H_p$), its explicit integer inverse
   `canonicalCartanInv p` ($E_p$), `(canonicalCartanMatrix p).det = 1`, two-sided inverse
   identities, bundled unit `canonicalCartanGL p`, and `isUnit_canonicalCartanMatrix`.
2. **Euler bilinear form and perfect integral pairing**: `canonicalEulerForm p`
   ($\langle u, v \rangle_p = u^{\mathsf{T}} H_p v$), explicit left and right dual isomorphisms
   `canonicalEulerToDualLeft` and `canonicalEulerToDualRight`, `instIsPerfPairCanonicalEulerForm`,
   and nondegeneracy of both the Euler form and the Cartan matrix.
3. **Coxeter transformation, Serre duality, and $\mathbb{Z}$-power Coxeter isometry**: the Coxeter
   matrix `canonicalCoxeterMatrix p` ($\Phi_p = -E_p H_p^{\mathsf{T}}$), explicit inverse
   `canonicalCoxeterInv p`, bundled unit `canonicalCoxeterGL p`, determinant formula
   `det_canonicalCoxeterMatrix`, Serre duality `canonicalEulerForm_coxeter_right` and
   `canonicalEulerForm_coxeterInv_left`, and Coxeter isometry
   $\langle \Phi_p^m u, \Phi_p^m v \rangle_p = \langle u, v \rangle_p$ for all $m \in \mathbb{Z}$.

## Main declarations

* `AlgebraicGeometry.canonicalCartanMatrix`, `AlgebraicGeometry.canonicalCartanInv`,
  `AlgebraicGeometry.canonicalCartanGL`, `AlgebraicGeometry.det_canonicalCartanMatrix`,
  `AlgebraicGeometry.isUnit_canonicalCartanMatrix`
* `AlgebraicGeometry.canonicalEulerForm`, `AlgebraicGeometry.canonicalEulerToDualLeft`,
  `AlgebraicGeometry.canonicalEulerToDualRight`,
  `AlgebraicGeometry.instIsPerfPairCanonicalEulerForm`,
  `AlgebraicGeometry.nondegenerate_canonicalEulerForm`,
  `AlgebraicGeometry.nondegenerate_canonicalCartanMatrix`
* `AlgebraicGeometry.canonicalCoxeterMatrix`, `AlgebraicGeometry.canonicalCoxeterInv`,
  `AlgebraicGeometry.canonicalCoxeterGL`, `AlgebraicGeometry.det_canonicalCoxeterMatrix`,
  `AlgebraicGeometry.canonicalEulerForm_coxeter_right`,
  `AlgebraicGeometry.canonicalEulerForm_coxeterInv_left`,
  `AlgebraicGeometry.canonicalEulerForm_coxeter`,
  `AlgebraicGeometry.canonicalEulerForm_coxeter_zpow`
-/

public section

namespace AlgebraicGeometry

open Matrix StringGroup

/-! ### 1. Canonical Hom/Cartan matrix, explicit integer inverse, and unimodularity -/

section CartanMatrix

/-- The canonical Hom/Cartan matrix $H_p \in M_{I_{\mathrm{can}}(p)}(\mathbb{Z})$ with entry `2` at
`(.zero, .top)`, `1` at all other comparable pairs `u ≤ v`, and `0` otherwise. -/
def canonicalCartanMatrix {t : ℕ} (p : Fin t → ℕ) :
    Matrix (CanonicalIndex p) (CanonicalIndex p) ℤ :=
  Matrix.of fun u v ↦ if u = .zero ∧ v = .top then 2 else if u ≤ v then 1 else 0

/-- Definitional unfolding of `canonicalCartanMatrix`. -/
theorem canonicalCartanMatrix_def {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanMatrix p =
      Matrix.of fun u v ↦ if u = .zero ∧ v = .top then 2 else if u ≤ v then 1 else 0 := by rfl

/-- Entrywise formula for `canonicalCartanMatrix p u v`. -/
@[grind =] theorem canonicalCartanMatrix_apply {t : ℕ} (p : Fin t → ℕ) (u v : CanonicalIndex p) :
    canonicalCartanMatrix p u v =
      if u = .zero ∧ v = .top then 2 else if u ≤ v then 1 else 0 := by rfl

/-- For positive weights `0 < p i`, `canonicalCartanMatrix p u v` is expressed directly in terms
of the effective cone order `u.toStringGroup ≤ v.toStringGroup` in `StringGroup p`. -/
theorem canonicalCartanMatrix_apply_of_pos {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (u v : CanonicalIndex p) [Decidable (u.toStringGroup ≤ v.toStringGroup)] :
    canonicalCartanMatrix p u v =
      if u = .zero ∧ v = .top then 2
      else if u.toStringGroup ≤ v.toStringGroup then 1 else 0 := by
  rw [canonicalCartanMatrix_apply]; congr 1
  exact ite_congr (propext (CanonicalIndex.toStringGroup_le_iff hp).symm)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Diagonal entries of `canonicalCartanMatrix p` are `1`. -/
@[simp, grind =] theorem canonicalCartanMatrix_self {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p) : canonicalCartanMatrix p u u = 1 := by
  rw [canonicalCartanMatrix_apply]; cases u <;> simp

/-- The `(.zero, .top)` entry of `canonicalCartanMatrix p` is `2`. -/
@[simp, grind =] theorem canonicalCartanMatrix_zero_top {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanMatrix p .zero .top = 2 := by simp [canonicalCartanMatrix_apply]

/-- The `(.zero, .arm i s)` entry of `canonicalCartanMatrix p` is `1`. -/
@[simp, grind =] theorem canonicalCartanMatrix_zero_arm {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) : canonicalCartanMatrix p .zero (.arm i s) = 1 := by
  simp [canonicalCartanMatrix_apply]

/-- The `(.arm i s, .top)` entry of `canonicalCartanMatrix p` is `1`. -/
@[simp, grind =] theorem canonicalCartanMatrix_arm_top {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) : canonicalCartanMatrix p (.arm i s) .top = 1 := by
  simp [canonicalCartanMatrix_apply]

/-- The `(.arm i s, .zero)` entry of `canonicalCartanMatrix p` is `0`. -/
@[simp, grind =] theorem canonicalCartanMatrix_arm_zero {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) : canonicalCartanMatrix p (.arm i s) .zero = 0 := by
  simp [canonicalCartanMatrix_apply, CanonicalIndex.le_iff_leRel]

/-- The `(.top, .zero)` entry of `canonicalCartanMatrix p` is `0`. -/
@[simp, grind =] theorem canonicalCartanMatrix_top_zero {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanMatrix p .top .zero = 0 := by
  simp [canonicalCartanMatrix_apply, CanonicalIndex.le_iff_leRel]

/-- The `(.top, .arm i s)` entry of `canonicalCartanMatrix p` is `0`. -/
@[simp, grind =] theorem canonicalCartanMatrix_top_arm {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) : canonicalCartanMatrix p .top (.arm i s) = 0 := by
  simp [canonicalCartanMatrix_apply, CanonicalIndex.le_iff_leRel]

/-- The arm-to-arm entry of `canonicalCartanMatrix p` is `1` when `i = j ∧ s.1 ≤ s'.1` and `0`
otherwise. -/
@[simp, grind =] theorem canonicalCartanMatrix_arm_arm {t : ℕ} (p : Fin t → ℕ) (i j : Fin t)
    (s : Fin (p i - 1)) (s' : Fin (p j - 1)) :
    canonicalCartanMatrix p (.arm i s) (.arm j s') = if i = j ∧ s.1 ≤ s'.1 then 1 else 0 := by
  simp [canonicalCartanMatrix_apply]

/-- `canonicalCartanMatrix p u v` vanishes whenever `¬ u ≤ v`. -/
theorem canonicalCartanMatrix_eq_zero_of_not_le {t : ℕ} {p : Fin t → ℕ}
    {u v : CanonicalIndex p} (h : ¬ u ≤ v) : canonicalCartanMatrix p u v = 0 := by
  have hnot0 : ¬ (u = .zero ∧ v = .top) := fun ⟨hu, _⟩ ↦ h (hu ▸ CanonicalIndex.zero_le v)
  simp [canonicalCartanMatrix_apply, h, hnot0]

private def lexIndex {t : ℕ} {p : Fin t → ℕ} : CanonicalIndex p → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | .zero => toLex (0, toLex (0, 0))
  | .arm i s => toLex (1, toLex (i.1, s.1))
  | .top => toLex (2, toLex (0, 0))

private lemma lexIndex_injective {t : ℕ} {p : Fin t → ℕ} :
    Function.Injective (lexIndex (p := p)) := by
  intro u v huv
  cases u with
  | zero => cases v <;> simp [lexIndex] at huv; rfl
  | top => cases v <;> simp [lexIndex] at huv; rfl
  | arm i s =>
    cases v with
    | zero => simp [lexIndex] at huv
    | top => simp [lexIndex] at huv
    | arm j s' =>
      simp only [lexIndex, toLex_inj, Prod.mk.injEq, true_and] at huv
      obtain ⟨hi, hs⟩ := huv; obtain rfl : i = j := Fin.ext hi
      exact congrArg _ (Fin.ext hs)

private lemma lexIndex_mono {t : ℕ} {p : Fin t → ℕ} {u v : CanonicalIndex p} (huv : u ≤ v) :
    lexIndex u ≤ lexIndex v := by
  cases u with
  | zero => cases v <;> simp [lexIndex, Prod.Lex.le_iff]
  | top => rw [CanonicalIndex.top_le_iff.mp huv]
  | arm i s =>
    cases v with
    | zero => exact absurd huv (by simp [CanonicalIndex.le_iff_leRel])
    | top => simp [lexIndex, Prod.Lex.le_iff]
    | arm j s' =>
      obtain ⟨rfl, hs⟩ := CanonicalIndex.arm_le_arm_iff.mp huv; simp [lexIndex, Prod.Lex.le_iff, hs]

private lemma blockTriangular_canonicalCartanMatrix {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCartanMatrix p).BlockTriangular (lexIndex (p := p)) :=
  fun _ _ hlt ↦ canonicalCartanMatrix_eq_zero_of_not_le fun huv ↦ hlt.not_ge (lexIndex_mono huv)

/-- The canonical Cartan matrix is upper unitriangular and therefore has determinant `1`. -/
@[simp, grind =] theorem det_canonicalCartanMatrix {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCartanMatrix p).det = 1 := by
  rw [(blockTriangular_canonicalCartanMatrix p).det]
  refine Finset.prod_eq_one fun a ha ↦ ?_
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
  let instU : Unique { x : CanonicalIndex p // lexIndex x = lexIndex u } :=
    { default := ⟨u, rfl⟩, uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (lexIndex_injective hx) }
  rw [Matrix.det_unique]; exact canonicalCartanMatrix_self p u

/-- Explicit integer inverse matrix $E_p \in M_{I_{\mathrm{can}}(p)}(\mathbb{Z})$ of
`canonicalCartanMatrix p`, having unit diagonal, `-1` from `zero` to each initial arm vertex
`arm i ⟨0, _⟩`, `t_{≥ 2} - 2` at `(zero, top)`, `-1` along each arm step `(arm i s, armSucc i s)`,
and `0` elsewhere. -/
def canonicalCartanInv {t : ℕ} (p : Fin t → ℕ) :
    Matrix (CanonicalIndex p) (CanonicalIndex p) ℤ :=
  Matrix.of fun u v ↦
    match u, v with
    | .zero, .zero => 1 | .zero, .arm _ s => if s.1 = 0 then -1 else 0
    | .zero, .top => ((Finset.univ.filter fun i : Fin t ↦ 2 ≤ p i).card : ℤ) - 2
    | .arm i s, w =>
      if w = .arm i s then 1 else if w = CanonicalIndex.armSucc i s then -1 else 0
    | .top, .top => 1 | .top, .zero => 0 | .top, .arm _ _ => 0

/-- Definitional unfolding of `canonicalCartanInv`. -/
theorem canonicalCartanInv_def {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanInv p = Matrix.of fun u v ↦
      match u, v with
      | .zero, .zero => 1 | .zero, .arm _ s => if s.1 = 0 then -1 else 0
      | .zero, .top => ((Finset.univ.filter fun i : Fin t ↦ 2 ≤ p i).card : ℤ) - 2
      | .arm i s, w =>
        if w = .arm i s then 1 else if w = CanonicalIndex.armSucc i s then -1 else 0
      | .top, .top => 1 | .top, .zero => 0 | .top, .arm _ _ => 0 := by rfl

/-- Entrywise formula for `canonicalCartanInv p u v`. -/
@[grind =] theorem canonicalCartanInv_apply {t : ℕ} (p : Fin t → ℕ) (u v : CanonicalIndex p) :
    canonicalCartanInv p u v =
      match u, v with
      | .zero, .zero => 1 | .zero, .arm _ s => if s.1 = 0 then -1 else 0
      | .zero, .top => ((Finset.univ.filter fun i : Fin t ↦ 2 ≤ p i).card : ℤ) - 2
      | .arm i s, w =>
        if w = .arm i s then 1 else if w = CanonicalIndex.armSucc i s then -1 else 0
      | .top, .top => 1 | .top, .zero => 0 | .top, .arm _ _ => 0 := by rfl

/-- Diagonal entries of `canonicalCartanInv p` are `1`. -/
@[simp, grind =] theorem canonicalCartanInv_self {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p) : canonicalCartanInv p u u = 1 := by
  cases u <;> simp [canonicalCartanInv_apply]

/-- The `(.zero, .arm i s)` entry of `canonicalCartanInv p` is `-1` at `s.1 = 0` and `0`
otherwise. -/
@[simp, grind =] theorem canonicalCartanInv_zero_arm {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) :
    canonicalCartanInv p .zero (.arm i s) = if s.1 = 0 then -1 else 0 := by rfl

/-- The `(.zero, .top)` entry of `canonicalCartanInv p` is `#{i | 2 ≤ p i} - 2`. -/
@[simp, grind =] theorem canonicalCartanInv_zero_top {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanInv p .zero .top =
      ((Finset.univ.filter fun i : Fin t ↦ 2 ≤ p i).card : ℤ) - 2 := by rfl

/-- The `(.arm i s, .zero)` entry of `canonicalCartanInv p` is `0`. -/
@[simp, grind =] theorem canonicalCartanInv_arm_zero {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) : canonicalCartanInv p (.arm i s) .zero = 0 := by
  simp [canonicalCartanInv_apply, Ne.symm (CanonicalIndex.armSucc_ne_zero i s)]

/-- Row formula for `canonicalCartanInv p (.arm i s) w` in terms of `armSucc i s`. -/
@[grind =] theorem canonicalCartanInv_arm_apply {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) (w : CanonicalIndex p) :
    canonicalCartanInv p (.arm i s) w =
      if w = .arm i s then 1 else if w = CanonicalIndex.armSucc i s then -1 else 0 := by rfl

/-- The `(.top, .zero)` entry of `canonicalCartanInv p` is `0`. -/
@[simp, grind =] theorem canonicalCartanInv_top_zero {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanInv p .top .zero = 0 := by rfl

/-- The `(.top, .arm i s)` entry of `canonicalCartanInv p` is `0`. -/
@[simp, grind =] theorem canonicalCartanInv_top_arm {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) : canonicalCartanInv p .top (.arm i s) = 0 := by rfl

/-- Explicit arm-to-arm entry formula for `canonicalCartanInv p`. -/
@[simp, grind =] theorem canonicalCartanInv_arm_arm {t : ℕ} (p : Fin t → ℕ) (i j : Fin t)
    (s : Fin (p i - 1)) (s' : Fin (p j - 1)) :
    canonicalCartanInv p (.arm i s) (.arm j s') =
      if i = j ∧ s'.1 = s.1 then 1 else if i = j ∧ s'.1 = s.1 + 1 then -1 else 0 := by
  rw [canonicalCartanInv_arm_apply, CanonicalIndex.armSucc_def]
  by_cases hij : i = j
  · subst hij
    have h1 : (CanonicalIndex.arm i s' = CanonicalIndex.arm i s) ↔ s'.1 = s.1 :=
      ⟨fun h ↦ by injection h with _ hs_eq; exact congrArg Fin.val hs_eq,
        fun h ↦ congrArg _ (Fin.ext h)⟩
    by_cases hlt : s.1 + 1 < p i - 1
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have h2 : (CanonicalIndex.arm i s' = CanonicalIndex.arm i ⟨s.1 + 1, hlt⟩) ↔
          s'.1 = s.1 + 1 :=
        ⟨fun h ↦ by injection h with _ hs_eq; exact congrArg Fin.val hs_eq,
          fun h ↦ congrArg _ (Fin.ext h)⟩
      simp [h1, h2]
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      have hne : s'.1 ≠ s.1 + 1 := by have hs' := s'.isLt; omega
      simp [h1, hne]
  · have hne1 : CanonicalIndex.arm j s' ≠ CanonicalIndex.arm i s := by
      intro h; injection h with hji _; exact hij hji.symm
    have hne2 : CanonicalIndex.arm j s' ≠
        (if h : s.1 + 1 < p i - 1 then CanonicalIndex.arm i ⟨s.1 + 1, h⟩ else .top) := by
      split_ifs with hlt
      · intro h; injection h with hji _; exact hij hji.symm
      · simp
    simp [hij, hne1, hne2]

/-- The `(.arm i s, .top)` entry of `canonicalCartanInv p` is `-1` at the outer arm tip and `0`
otherwise. -/
@[simp, grind =] theorem canonicalCartanInv_arm_top {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) :
    canonicalCartanInv p (.arm i s) .top = if s.1 + 1 = p i - 1 then -1 else 0 := by
  rw [canonicalCartanInv_arm_apply, CanonicalIndex.armSucc_def]; have hs := s.isLt
  by_cases hlt : s.1 + 1 < p i - 1
  · rw [dite_eq_left_of_eq_true (eq_true hlt)]; have hne : s.1 + 1 ≠ p i - 1 := by omega
    simp [hne]
  · rw [dite_eq_right_of_eq_false (eq_false hlt)]; have heq : s.1 + 1 = p i - 1 := by omega
    simp [heq]

/-- Explicit left-inverse identity $E_p H_p = I$. -/
@[simp, grind =] theorem canonicalCartanInv_mul_canonicalCartanMatrix {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanInv p * canonicalCartanMatrix p = 1 := by
  ext u z; rw [Matrix.mul_apply, Matrix.one_apply]
  cases u with
  | top =>
    rw [Fintype.sum_eq_single .top fun w hw ↦ by
      cases w with | zero => simp | arm _ _ => simp | top => exact absurd rfl hw]
    cases z <;> simp
  | arm i s =>
    have hne : CanonicalIndex.armSucc i s ≠ .arm i s := (CanonicalIndex.arm_lt_armSucc i s).ne'
    have hsum : ∑ w : CanonicalIndex p,
        canonicalCartanInv p (.arm i s) w * canonicalCartanMatrix p w z =
          canonicalCartanMatrix p (.arm i s) z -
            canonicalCartanMatrix p (CanonicalIndex.armSucc i s) z := by
      have hcompl := Finset.sum_sdiff
        (Finset.subset_univ ({.arm i s, CanonicalIndex.armSucc i s} : Finset (CanonicalIndex p)))
        (f := fun w ↦ canonicalCartanInv p (.arm i s) w * canonicalCartanMatrix p w z)
      have hzero : ∑ w ∈ Finset.univ \ {.arm i s, CanonicalIndex.armSucc i s},
          canonicalCartanInv p (.arm i s) w * canonicalCartanMatrix p w z = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hw
          simp [canonicalCartanInv_arm_apply, hw.1, hw.2]
      rw [hzero, zero_add] at hcompl
      rw [← hcompl, Finset.sum_pair hne.symm]; simp [canonicalCartanInv_arm_apply, hne]; ring
    rw [hsum, canonicalCartanMatrix_apply, canonicalCartanMatrix_apply]
    have hnot0_arm : ¬ (CanonicalIndex.arm i s = .zero ∧ z = .top) := by simp
    have hnot0_succ : ¬ (CanonicalIndex.armSucc i s = .zero ∧ z = .top) :=
      fun h ↦ CanonicalIndex.armSucc_ne_zero i s h.1
    simp only [hnot0_arm, hnot0_succ, ↓reduceIte]
    by_cases hz : CanonicalIndex.arm i s = z
    · subst hz; simp [CanonicalIndex.not_armSucc_le_self]
    · have hz' : z ≠ .arm i s := Ne.symm hz
      have hiff : (CanonicalIndex.arm i s ≤ z) ↔ (CanonicalIndex.armSucc i s ≤ z) := by
        rw [CanonicalIndex.arm_le_iff_eq_or_armSucc_le, or_iff_right hz']
      by_cases hsucc : CanonicalIndex.armSucc i s ≤ z
      · simp [hz, hsucc, hiff.mpr hsucc]
      · simp [hz, hsucc, mt hiff.mp hsucc]
  | zero =>
    rw [CanonicalIndex.sum_univ]
    have harm_sum : ∀ (i : Fin t),
        ∑ s : Fin (p i - 1),
            canonicalCartanInv p .zero (.arm i s) * canonicalCartanMatrix p (.arm i s) z =
          if hi : 2 ≤ p i then -canonicalCartanMatrix p (.arm i ⟨0, by omega⟩) z else 0 := by
      intro i; split_ifs with hi
      · let s₀ : Fin (p i - 1) := ⟨0, by omega⟩
        rw [Fintype.sum_eq_single s₀ fun s hs ↦ by
          have hs0 : s.1 ≠ 0 := fun h ↦ hs (Fin.ext h); simp [hs0]]
        simp [s₀]
      · have hempty : IsEmpty (Fin (p i - 1)) := ⟨fun s ↦ by have hs := s.isLt; omega⟩; simp
    simp_rw [harm_sum]
    cases z with
    | zero => simp
    | arm j s' =>
      have hj2 : 2 ≤ p j := by have hs' := s'.isLt; omega
      have hinner : ∑ i : Fin t,
          (if hi : 2 ≤ p i then -canonicalCartanMatrix p (.arm i ⟨0, by omega⟩) (.arm j s')
           else 0) = -1 := by
        rw [Fintype.sum_eq_single j fun i hij ↦ by split_ifs <;> simp [hij]]; simp [hj2]
      rw [hinner]; simp
    | top =>
      have hinner : ∑ i : Fin t,
          (if hi : 2 ≤ p i then -canonicalCartanMatrix p (.arm i ⟨0, by omega⟩) .top else 0) =
            -((Finset.univ.filter fun i : Fin t ↦ 2 ≤ p i).card : ℤ) := by
        have hterm : ∀ i : Fin t,
            (if hi : 2 ≤ p i then -canonicalCartanMatrix p (.arm i ⟨0, by omega⟩) .top else 0) =
              if 2 ≤ p i then (-1 : ℤ) else 0 := fun i ↦ by split_ifs <;> simp
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hinner]; simp; ring

/-- The nonsingular inverse `(canonicalCartanMatrix p)⁻¹` equals `canonicalCartanInv p`. -/
@[simp, grind =] theorem inv_canonicalCartanMatrix {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCartanMatrix p)⁻¹ = canonicalCartanInv p := by
  have hdet : IsUnit (canonicalCartanMatrix p).det := by simp
  calc (canonicalCartanMatrix p)⁻¹
    _ = (canonicalCartanInv p * canonicalCartanMatrix p) * (canonicalCartanMatrix p)⁻¹ := by
        rw [canonicalCartanInv_mul_canonicalCartanMatrix, Matrix.one_mul]
    _ = canonicalCartanInv p := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Explicit right-inverse identity $H_p E_p = I$. -/
@[simp, grind =] theorem canonicalCartanMatrix_mul_canonicalCartanInv {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanMatrix p * canonicalCartanInv p = 1 := by
  rw [← inv_canonicalCartanMatrix, Matrix.mul_nonsing_inv _ (by simp)]

/-- The explicit integer inverse `canonicalCartanInv p` has determinant `1`. -/
@[simp, grind =] theorem det_canonicalCartanInv {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCartanInv p).det = 1 := by
  have hmul : (canonicalCartanInv p * canonicalCartanMatrix p).det = 1 := by simp
  rwa [Matrix.det_mul, det_canonicalCartanMatrix, mul_one] at hmul

/-- The canonical Cartan matrix bundled as an element of
`Matrix.GeneralLinearGroup (CanonicalIndex p) ℤ` with explicit inverse `canonicalCartanInv p`. -/
def canonicalCartanGL {t : ℕ} (p : Fin t → ℕ) :
    Matrix.GeneralLinearGroup (CanonicalIndex p) ℤ where
  val := canonicalCartanMatrix p
  inv := canonicalCartanInv p
  val_inv := canonicalCartanMatrix_mul_canonicalCartanInv p
  inv_val := canonicalCartanInv_mul_canonicalCartanMatrix p

/-- Definitional unfolding of `canonicalCartanGL`. -/
theorem canonicalCartanGL_def {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanGL p =
      { val := canonicalCartanMatrix p, inv := canonicalCartanInv p,
        val_inv := canonicalCartanMatrix_mul_canonicalCartanInv p,
        inv_val := canonicalCartanInv_mul_canonicalCartanMatrix p } := by rfl

/-- The underlying matrix of `canonicalCartanGL p` is `canonicalCartanMatrix p`. -/
@[simp, grind =] theorem val_canonicalCartanGL {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCartanGL p : Matrix (CanonicalIndex p) (CanonicalIndex p) ℤ) =
      canonicalCartanMatrix p := by rfl

/-- The underlying matrix of `(canonicalCartanGL p)⁻¹` is `canonicalCartanInv p`. -/
@[grind =] theorem val_inv_canonicalCartanGL {t : ℕ} (p : Fin t → ℕ) :
    (↑(canonicalCartanGL p)⁻¹ : Matrix (CanonicalIndex p) (CanonicalIndex p) ℤ) =
      canonicalCartanInv p := by rfl

/-- `canonicalCartanMatrix p` is a unit in the integer matrix ring. -/
theorem isUnit_canonicalCartanMatrix {t : ℕ} (p : Fin t → ℕ) :
    IsUnit (canonicalCartanMatrix p) := (canonicalCartanGL p).isUnit

/-- The bundled unit determinant of `canonicalCartanGL p` is `1`. -/
@[simp, grind =] theorem det_canonicalCartanGL {t : ℕ} (p : Fin t → ℕ) :
    Matrix.GeneralLinearGroup.det (canonicalCartanGL p) = 1 := by ext; simp

end CartanMatrix

/-! ### 2. Euler bilinear form, Coxeter matrix, Serre duality, and Coxeter isometry -/

section EulerAndCoxeter

/-- The canonical Euler bilinear form $\langle u, v \rangle_p = u^{\mathsf{T}} H_p v$ on the
Grothendieck lattice `CanonicalIndex p → ℤ`. -/
def canonicalEulerForm {t : ℕ} (p : Fin t → ℕ) :
    LinearMap.BilinForm ℤ (CanonicalIndex p → ℤ) := Matrix.toBilin' (canonicalCartanMatrix p)

/-- Definitional unfolding of `canonicalEulerForm`. -/
theorem canonicalEulerForm_def {t : ℕ} (p : Fin t → ℕ) :
    canonicalEulerForm p = Matrix.toBilin' (canonicalCartanMatrix p) := by rfl

/-- Evaluation of `canonicalEulerForm p u v` as `u ⬝ᵥ canonicalCartanMatrix p *ᵥ v`. -/
@[simp, grind =] theorem canonicalEulerForm_apply {t : ℕ} (p : Fin t → ℕ)
    (u v : CanonicalIndex p → ℤ) :
    canonicalEulerForm p u v = u ⬝ᵥ canonicalCartanMatrix p *ᵥ v :=
  Matrix.toBilin'_apply' (canonicalCartanMatrix p) u v

/-- On standard basis vectors, `canonicalEulerForm p` recovers `canonicalCartanMatrix p y z`. -/
@[grind =] theorem canonicalEulerForm_single {t : ℕ} (p : Fin t → ℕ) (y z : CanonicalIndex p) :
    canonicalEulerForm p (Pi.single y 1) (Pi.single z 1) = canonicalCartanMatrix p y z :=
  Matrix.toBilin'_single (canonicalCartanMatrix p) y z

/-- The matrix representing `canonicalEulerForm p` in the standard basis is
`canonicalCartanMatrix p`. -/
@[simp, grind =] theorem toMatrix'_canonicalEulerForm {t : ℕ} (p : Fin t → ℕ) :
    LinearMap.BilinForm.toMatrix' (canonicalEulerForm p) = canonicalCartanMatrix p :=
  LinearMap.BilinForm.toMatrix'_toBilin' (canonicalCartanMatrix p)

private lemma linearForm_eq_dotProduct_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.Dual ℤ (ι → ℤ)) (v : ι → ℤ) :
    (fun y ↦ f (Pi.single y 1)) ⬝ᵥ v = f v := by
  conv_rhs => rw [pi_eq_sum_univ' v]
  rw [map_sum, dotProduct]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Explicit left unimodular duality isomorphism `u ↦ canonicalEulerForm p u` identifying
`CanonicalIndex p → ℤ` with `Module.Dual ℤ (CanonicalIndex p → ℤ)`. -/
def canonicalEulerToDualLeft {t : ℕ} (p : Fin t → ℕ) :
    (CanonicalIndex p → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (CanonicalIndex p → ℤ) where
  toLinearMap := canonicalEulerForm p
  invFun f := (canonicalCartanInv p).transpose *ᵥ fun y ↦ f (Pi.single y 1)
  left_inv u := by
    change (canonicalCartanInv p).transpose *ᵥ
      (fun y ↦ canonicalEulerForm p u (Pi.single y 1)) = u
    have hval : (fun y ↦ canonicalEulerForm p u (Pi.single y 1)) =
        (canonicalCartanMatrix p).transpose *ᵥ u := by
      ext y
      simp [canonicalEulerForm_apply, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum, dotProduct]
    rw [hval, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      canonicalCartanMatrix_mul_canonicalCartanInv, Matrix.transpose_one, Matrix.one_mulVec]
  right_inv f := by
    apply LinearMap.ext; intro v
    change canonicalEulerForm p
      ((canonicalCartanInv p).transpose *ᵥ fun y ↦ f (Pi.single y 1)) v = f v
    rw [canonicalEulerForm_apply, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, canonicalCartanInv_mul_canonicalCartanMatrix, Matrix.vecMul_one]
    exact linearForm_eq_dotProduct_single f v

/-- The underlying linear map of `canonicalEulerToDualLeft p` is `canonicalEulerForm p`. -/
theorem canonicalEulerToDualLeft_def {t : ℕ} (p : Fin t → ℕ) :
    (canonicalEulerToDualLeft p).toLinearMap = canonicalEulerForm p := by rfl

/-- Evaluation of `canonicalEulerToDualLeft p u` at `v` equals `canonicalEulerForm p u v`. -/
@[simp, grind =] theorem canonicalEulerToDualLeft_apply {t : ℕ} (p : Fin t → ℕ)
    (u v : CanonicalIndex p → ℤ) :
    canonicalEulerToDualLeft p u v = canonicalEulerForm p u v := by rfl

/-- Explicit formula for the inverse `(canonicalEulerToDualLeft p).symm f`. -/
@[simp, grind =] theorem canonicalEulerToDualLeft_symm_apply {t : ℕ} (p : Fin t → ℕ)
    (f : Module.Dual ℤ (CanonicalIndex p → ℤ)) :
    (canonicalEulerToDualLeft p).symm f =
      (canonicalCartanInv p).transpose *ᵥ fun y ↦ f (Pi.single y 1) := by rfl

/-- Explicit right unimodular duality isomorphism `v ↦ canonicalEulerForm p · v` identifying
`CanonicalIndex p → ℤ` with `Module.Dual ℤ (CanonicalIndex p → ℤ)`. -/
def canonicalEulerToDualRight {t : ℕ} (p : Fin t → ℕ) :
    (CanonicalIndex p → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (CanonicalIndex p → ℤ) where
  toLinearMap := (canonicalEulerForm p).flip
  invFun f := canonicalCartanInv p *ᵥ fun y ↦ f (Pi.single y 1)
  left_inv v := by
    change canonicalCartanInv p *ᵥ (fun y ↦ canonicalEulerForm p (Pi.single y 1) v) = v
    have hval : (fun y ↦ canonicalEulerForm p (Pi.single y 1) v) =
        canonicalCartanMatrix p *ᵥ v := by ext y; simp [canonicalEulerForm_apply]
    rw [hval, Matrix.mulVec_mulVec, canonicalCartanInv_mul_canonicalCartanMatrix, Matrix.one_mulVec]
  right_inv f := by
    apply LinearMap.ext; intro u
    change canonicalEulerForm p u (canonicalCartanInv p *ᵥ fun y ↦ f (Pi.single y 1)) = f u
    rw [canonicalEulerForm_apply, Matrix.mulVec_mulVec,
      canonicalCartanMatrix_mul_canonicalCartanInv, Matrix.one_mulVec, dotProduct_comm]
    exact linearForm_eq_dotProduct_single f u

/-- The underlying linear map of `canonicalEulerToDualRight p` is `(canonicalEulerForm p).flip`. -/
theorem canonicalEulerToDualRight_def {t : ℕ} (p : Fin t → ℕ) :
    (canonicalEulerToDualRight p).toLinearMap = (canonicalEulerForm p).flip := by rfl

/-- Evaluation of `canonicalEulerToDualRight p v` at `u` equals `canonicalEulerForm p u v`. -/
@[simp, grind =] theorem canonicalEulerToDualRight_apply {t : ℕ} (p : Fin t → ℕ)
    (v u : CanonicalIndex p → ℤ) :
    canonicalEulerToDualRight p v u = canonicalEulerForm p u v := by rfl

/-- Explicit formula for the inverse `(canonicalEulerToDualRight p).symm f`. -/
@[simp, grind =] theorem canonicalEulerToDualRight_symm_apply {t : ℕ} (p : Fin t → ℕ)
    (f : Module.Dual ℤ (CanonicalIndex p → ℤ)) :
    (canonicalEulerToDualRight p).symm f =
      canonicalCartanInv p *ᵥ fun y ↦ f (Pi.single y 1) := by rfl

/-- `canonicalEulerForm p` is a perfect integral bilinear pairing (`LinearMap.IsPerfPair`). -/
instance instIsPerfPairCanonicalEulerForm {t : ℕ} (p : Fin t → ℕ) :
    (canonicalEulerForm p).IsPerfPair where
  bijective_left := (canonicalEulerToDualLeft p).bijective
  bijective_right := (canonicalEulerToDualRight p).bijective

/-- Unimodular nondegeneracy of `canonicalEulerForm p` over `ℤ`. -/
theorem nondegenerate_canonicalEulerForm {t : ℕ} (p : Fin t → ℕ) :
    (canonicalEulerForm p).Nondegenerate := LinearMap.IsPerfPair.nondegenerate inferInstance

/-- Nondegeneracy of `canonicalCartanMatrix p` over `ℤ`. -/
theorem nondegenerate_canonicalCartanMatrix {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCartanMatrix p).Nondegenerate := Matrix.nondegenerate_of_det_ne_zero (by simp)

/-- The canonical Coxeter matrix $\Phi_p = -E_p H_p^{\mathsf{T}}$. -/
def canonicalCoxeterMatrix {t : ℕ} (p : Fin t → ℕ) :
    Matrix (CanonicalIndex p) (CanonicalIndex p) ℤ :=
  -(canonicalCartanInv p * (canonicalCartanMatrix p).transpose)

/-- Definitional unfolding of `canonicalCoxeterMatrix`. -/
theorem canonicalCoxeterMatrix_def {t : ℕ} (p : Fin t → ℕ) :
    canonicalCoxeterMatrix p =
      -(canonicalCartanInv p * (canonicalCartanMatrix p).transpose) := by rfl

/-- Rewrites `canonicalCoxeterMatrix p` in terms of the matrix inverse
`(canonicalCartanMatrix p)⁻¹`. -/
theorem canonicalCoxeterMatrix_eq_neg_inv_mul_transpose {t : ℕ} (p : Fin t → ℕ) :
    canonicalCoxeterMatrix p =
      -((canonicalCartanMatrix p)⁻¹ * (canonicalCartanMatrix p).transpose) := by
  rw [inv_canonicalCartanMatrix, canonicalCoxeterMatrix_def]

/-- Explicit integer inverse $\Phi_p^{-1} = -E_p^{\mathsf{T}} H_p$ of `canonicalCoxeterMatrix p`. -/
def canonicalCoxeterInv {t : ℕ} (p : Fin t → ℕ) :
    Matrix (CanonicalIndex p) (CanonicalIndex p) ℤ :=
  -((canonicalCartanInv p).transpose * canonicalCartanMatrix p)

/-- Definitional unfolding of `canonicalCoxeterInv`. -/
theorem canonicalCoxeterInv_def {t : ℕ} (p : Fin t → ℕ) :
    canonicalCoxeterInv p = -((canonicalCartanInv p).transpose * canonicalCartanMatrix p) := by rfl

/-- Defining intertwining relation $H_p \Phi_p = -H_p^{\mathsf{T}}$. -/
theorem canonicalCartanMatrix_mul_canonicalCoxeterMatrix {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanMatrix p * canonicalCoxeterMatrix p = -(canonicalCartanMatrix p).transpose := by
  rw [canonicalCoxeterMatrix_def, Matrix.mul_neg, ← Matrix.mul_assoc,
    canonicalCartanMatrix_mul_canonicalCartanInv, Matrix.one_mul]

/-- Right-inverse identity $\Phi_p \Phi_p^{-1} = I$. -/
@[simp, grind =] theorem canonicalCoxeterMatrix_mul_canonicalCoxeterInv {t : ℕ} (p : Fin t → ℕ) :
    canonicalCoxeterMatrix p * canonicalCoxeterInv p = 1 := by
  rw [canonicalCoxeterMatrix_def, canonicalCoxeterInv_def, neg_mul_neg]
  calc canonicalCartanInv p * (canonicalCartanMatrix p).transpose *
        ((canonicalCartanInv p).transpose * canonicalCartanMatrix p)
    _ = canonicalCartanInv p * (((canonicalCartanMatrix p).transpose *
          (canonicalCartanInv p).transpose) * canonicalCartanMatrix p) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [← Matrix.transpose_mul, canonicalCartanInv_mul_canonicalCartanMatrix,
          Matrix.transpose_one, Matrix.one_mul, canonicalCartanInv_mul_canonicalCartanMatrix]

/-- Left-inverse identity $\Phi_p^{-1} \Phi_p = I$. -/
@[simp, grind =] theorem canonicalCoxeterInv_mul_canonicalCoxeterMatrix {t : ℕ} (p : Fin t → ℕ) :
    canonicalCoxeterInv p * canonicalCoxeterMatrix p = 1 := by
  rw [canonicalCoxeterMatrix_def, canonicalCoxeterInv_def, neg_mul_neg]
  calc (canonicalCartanInv p).transpose * canonicalCartanMatrix p *
        (canonicalCartanInv p * (canonicalCartanMatrix p).transpose)
    _ = (canonicalCartanInv p).transpose * ((canonicalCartanMatrix p * canonicalCartanInv p) *
          (canonicalCartanMatrix p).transpose) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [canonicalCartanMatrix_mul_canonicalCartanInv, Matrix.one_mul, ← Matrix.transpose_mul,
          canonicalCartanMatrix_mul_canonicalCartanInv, Matrix.transpose_one]

/-- The canonical Coxeter matrix bundled in `Matrix.GeneralLinearGroup (CanonicalIndex p) ℤ`. -/
def canonicalCoxeterGL {t : ℕ} (p : Fin t → ℕ) :
    Matrix.GeneralLinearGroup (CanonicalIndex p) ℤ where
  val := canonicalCoxeterMatrix p
  inv := canonicalCoxeterInv p
  val_inv := canonicalCoxeterMatrix_mul_canonicalCoxeterInv p
  inv_val := canonicalCoxeterInv_mul_canonicalCoxeterMatrix p

/-- Definitional unfolding of `canonicalCoxeterGL`. -/
theorem canonicalCoxeterGL_def {t : ℕ} (p : Fin t → ℕ) :
    canonicalCoxeterGL p =
      { val := canonicalCoxeterMatrix p, inv := canonicalCoxeterInv p,
        val_inv := canonicalCoxeterMatrix_mul_canonicalCoxeterInv p,
        inv_val := canonicalCoxeterInv_mul_canonicalCoxeterMatrix p } := by rfl

/-- The underlying matrix of `canonicalCoxeterGL p` is `canonicalCoxeterMatrix p`. -/
@[simp, grind =] theorem val_canonicalCoxeterGL {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCoxeterGL p : Matrix (CanonicalIndex p) (CanonicalIndex p) ℤ) =
      canonicalCoxeterMatrix p := by rfl

/-- The underlying matrix of `(canonicalCoxeterGL p)⁻¹` is `canonicalCoxeterInv p`. -/
@[grind =] theorem val_inv_canonicalCoxeterGL {t : ℕ} (p : Fin t → ℕ) :
    (↑(canonicalCoxeterGL p)⁻¹ : Matrix (CanonicalIndex p) (CanonicalIndex p) ℤ) =
      canonicalCoxeterInv p := by rfl

/-- The nonsingular matrix inverse `(canonicalCoxeterMatrix p)⁻¹` equals `canonicalCoxeterInv p`. -/
@[simp, grind =] theorem inv_canonicalCoxeterMatrix {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCoxeterMatrix p)⁻¹ = canonicalCoxeterInv p := by
  have hdet : IsUnit (canonicalCoxeterMatrix p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (canonicalCoxeterGL p).isUnit
  calc (canonicalCoxeterMatrix p)⁻¹
    _ = (canonicalCoxeterInv p * canonicalCoxeterMatrix p) * (canonicalCoxeterMatrix p)⁻¹ := by
        rw [canonicalCoxeterInv_mul_canonicalCoxeterMatrix, Matrix.one_mul]
    _ = canonicalCoxeterInv p := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Determinant formula $\det(\Phi_p) = (-1)^{|I_{\mathrm{can}}(p)|}$. -/
theorem det_canonicalCoxeterMatrix {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCoxeterMatrix p).det = (-1 : ℤ) ^ Fintype.card (CanonicalIndex p) := by
  rw [canonicalCoxeterMatrix_def, Matrix.det_neg, Matrix.det_mul, Matrix.det_transpose,
    det_canonicalCartanInv, det_canonicalCartanMatrix, mul_one, mul_one]

/-- **Serre duality** on the Grothendieck lattice:
$\langle u, \Phi_p v \rangle_p = -\langle v, u \rangle_p$. -/
theorem canonicalEulerForm_coxeter_right {t : ℕ} (p : Fin t → ℕ)
    (u v : CanonicalIndex p → ℤ) :
    canonicalEulerForm p u (canonicalCoxeterMatrix p *ᵥ v) = -canonicalEulerForm p v u := by
  rw [canonicalEulerForm_apply, canonicalEulerForm_apply, Matrix.mulVec_mulVec,
    canonicalCartanMatrix_mul_canonicalCoxeterMatrix, Matrix.neg_mulVec, dotProduct_neg,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- **Coxeter isometry**: $\langle \Phi_p u, \Phi_p v \rangle_p = \langle u, v \rangle_p$. -/
@[grind =] theorem canonicalEulerForm_coxeter {t : ℕ} (p : Fin t → ℕ)
    (u v : CanonicalIndex p → ℤ) :
    canonicalEulerForm p (canonicalCoxeterMatrix p *ᵥ u) (canonicalCoxeterMatrix p *ᵥ v) =
      canonicalEulerForm p u v := by
  rw [canonicalEulerForm_coxeter_right, canonicalEulerForm_coxeter_right, neg_neg]

/-- Left inverse-Serre duality $\langle \Phi_p^{-1} u, v \rangle_p = -\langle v, u \rangle_p$. -/
theorem canonicalEulerForm_coxeterInv_left {t : ℕ} (p : Fin t → ℕ)
    (u v : CanonicalIndex p → ℤ) :
    canonicalEulerForm p (canonicalCoxeterInv p *ᵥ u) v = -canonicalEulerForm p v u := by
  have hstep := canonicalEulerForm_coxeter_right p v (canonicalCoxeterInv p *ᵥ u)
  rw [Matrix.mulVec_mulVec, canonicalCoxeterMatrix_mul_canonicalCoxeterInv, Matrix.one_mulVec]
    at hstep
  linarith

/-- Iterated Coxeter isometry for natural-number powers `n : ℕ`. -/
@[grind =] theorem canonicalEulerForm_coxeter_pow {t : ℕ} (p : Fin t → ℕ) (n : ℕ)
    (u v : CanonicalIndex p → ℤ) :
    canonicalEulerForm p (((canonicalCoxeterGL p ^ n).val) *ᵥ u)
        (((canonicalCoxeterGL p ^ n).val) *ᵥ v) = canonicalEulerForm p u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Units.val_mul, val_canonicalCoxeterGL, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, canonicalEulerForm_coxeter, ih]

private lemma coxeterGL_pow_mulVec_negSucc {t : ℕ} (p : Fin t → ℕ) (n : ℕ)
    (w : CanonicalIndex p → ℤ) :
    (canonicalCoxeterGL p ^ (n + 1)).val *ᵥ
      ((canonicalCoxeterGL p ^ Int.negSucc n).val *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
    show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Units.val_one,
    Matrix.one_mulVec]

/-- Iterated **Coxeter isometry** for arbitrary integer powers `m : ℤ`:
$\langle \Phi_p^m u, \Phi_p^m v \rangle_p = \langle u, v \rangle_p$. -/
@[grind =] theorem canonicalEulerForm_coxeter_zpow {t : ℕ} (p : Fin t → ℕ) (m : ℤ)
    (u v : CanonicalIndex p → ℤ) :
    canonicalEulerForm p (((canonicalCoxeterGL p ^ m).val) *ᵥ u)
        (((canonicalCoxeterGL p ^ m).val) *ᵥ v) = canonicalEulerForm p u v := by
  rcases m with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using canonicalEulerForm_coxeter_pow p n u v
  · have key := canonicalEulerForm_coxeter_pow p (n + 1)
      ((canonicalCoxeterGL p ^ Int.negSucc n).val *ᵥ u)
      ((canonicalCoxeterGL p ^ Int.negSucc n).val *ᵥ v)
    rwa [coxeterGL_pow_mulVec_negSucc, coxeterGL_pow_mulVec_negSucc, eq_comm] at key

end EulerAndCoxeter

end AlgebraicGeometry
