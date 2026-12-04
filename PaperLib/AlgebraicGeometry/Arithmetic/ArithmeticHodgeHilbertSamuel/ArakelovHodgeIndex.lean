module

public import PaperLib.AlgebraicGeometry.Arakelov.GreenKernel
public import PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.SymmetricPairing
public import PaperLib.AlgebraicGeometry.K3Surface.Severi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Arithmetic Hodge-Index Theorem, Khovanskii–Teissier Inequalities, and Arakelov Surface Forms

This module develops the bilinear and multilinear algebraic foundations of the arithmetic
Hodge-index theorem, Khovanskii–Teissier log-concavity, arithmetic Brunn–Minkowski inequalities,
and Faltings–Hriljac–Zariski intersection forms on arithmetic surfaces. All results are proved
under standard Lean axioms.

## Main Definitions

* `PaperLib.AlgebraicGeometry.Arakelov.HasArithHodgeIndexAt`: real bilinear Hodge-index property
  at a class `h`, requiring `0 < B h h` and `B x x ≤ 0` on the orthogonal complement of `h`.
* `PaperLib.AlgebraicGeometry.Arakelov.HasSignatureOneNeg`: existence of an orthogonal basis of
  signature `(1, k)` for a real bilinear form.
* `PaperLib.AlgebraicGeometry.Arakelov.polarizedBilinForm`: bilinear form obtained by polarizing a
  multilinear intersection form `B` along `m` classes `H : Fin m → P`.
* `PaperLib.AlgebraicGeometry.Arakelov.mixedIntersectionSeq`: sequence of mixed intersection numbers
  `B(L, …, L, M, …, M)` with `k` copies of `L` and `n - k` copies of `M`.
* `PaperLib.AlgebraicGeometry.Arakelov.arithSurfaceBlockForm`, `arithSurfaceConnectedFiberForm`,
  `arithSurfaceFiberComplementForm`, `p1FubiniStudyGramForm`, and `p1MultiPrimeFubiniStudyForm`:
  Faltings–Hriljac–Zariski arithmetic surface forms and explicit witnesses on the arithmetic
  projective line.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.AlgebraicGeometry.Arakelov

/-! ### Section 1: Arithmetic Hodge-Index Property and Signature `(1, k)` -/

section BilinearHodgeIndex

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- A real bilinear form `B` satisfies the arithmetic Hodge-index property at `h` if `B h h > 0`
and `B` is negative semidefinite on the orthogonal complement `{x | B h x = 0}`. -/
def HasArithHodgeIndexAt (B : LinearMap.BilinForm ℝ P) (h : P) : Prop :=
  0 < B h h ∧ ∀ x : P, B h x = 0 → B x x ≤ 0

theorem hasArithHodgeIndexAt_def (B : LinearMap.BilinForm ℝ P) (h : P) :
    HasArithHodgeIndexAt B h = (0 < B h h ∧ ∀ x : P, B h x = 0 → B x x ≤ 0) := by
  rfl

theorem hasArithHodgeIndexAt_iff {B : LinearMap.BilinForm ℝ P} {h : P} :
    HasArithHodgeIndexAt B h ↔ 0 < B h h ∧ ∀ x : P, B h x = 0 → B x x ≤ 0 :=
  Iff.rfl

theorem HasArithHodgeIndexAt.self_pos {B : LinearMap.BilinForm ℝ P} {h : P}
    (hH : HasArithHodgeIndexAt B h) : 0 < B h h :=
  hH.1

theorem HasArithHodgeIndexAt.nonpos_of_ortho {B : LinearMap.BilinForm ℝ P} {h : P}
    (hH : HasArithHodgeIndexAt B h) {x : P} (hx : B h x = 0) : B x x ≤ 0 :=
  hH.2 x hx

/-- The zero class never satisfies `HasArithHodgeIndexAt`. -/
theorem not_hasArithHodgeIndexAt_zero (B : LinearMap.BilinForm ℝ P) :
    ¬ HasArithHodgeIndexAt B 0 := fun hH ↦ by
  have hpos : 0 < B 0 0 := hH.self_pos
  simp at hpos

/-- Invariance of `HasArithHodgeIndexAt` under linear equivalence. -/
theorem HasArithHodgeIndexAt.congr {P' : Type*} [AddCommGroup P'] [Module ℝ P']
    (e : P ≃ₗ[ℝ] P') {B : LinearMap.BilinForm ℝ P} {h : P} :
    HasArithHodgeIndexAt (B.congr e) (e h) ↔ HasArithHodgeIndexAt B h := by
  constructor <;> intro hH <;> refine ⟨?_, fun x hx ↦ ?_⟩
  · simpa [LinearMap.BilinForm.congr_apply] using hH.self_pos
  · have hxo : B.congr e (e h) (e x) = 0 := by simpa [LinearMap.BilinForm.congr_apply] using hx
    simpa [LinearMap.BilinForm.congr_apply] using hH.nonpos_of_ortho hxo
  · simpa [LinearMap.BilinForm.congr_apply] using hH.self_pos
  · have hxo : B h (e.symm x) = 0 := by simpa [LinearMap.BilinForm.congr_apply] using hx
    simpa [LinearMap.BilinForm.congr_apply] using hH.nonpos_of_ortho hxo

/-- Fundamental Hodge-index quadratic inequality: `B h h * B x x ≤ B h x ^ 2`. -/
theorem HasArithHodgeIndexAt.mul_le_sq {B : LinearMap.BilinForm ℝ P} (hB : B.IsSymm)
    {h : P} (hH : HasArithHodgeIndexAt B h) (x : P) :
    B h h * B x x ≤ B h x ^ 2 := by
  let u : P := B h h • x - B h x • h
  have hu : B h u = 0 := by simp only [u, map_sub, map_smul, smul_eq_mul]; ring
  have hle : B u u ≤ 0 := hH.nonpos_of_ortho hu
  have hexp : B u u = B h h * (B h h * B x x - B h x ^ 2) := by
    have hsym : B x h = B h x := hB.eq x h
    simp only [u, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hsym]
    ring
  rw [hexp] at hle
  have hpos : 0 < B h h := hH.self_pos
  nlinarith

/-- Dimension-free transfer of `HasArithHodgeIndexAt` across the positive cone. -/
theorem HasArithHodgeIndexAt.of_self_pos {B : LinearMap.BilinForm ℝ P} (hB : B.IsSymm)
    {h L : P} (hH : HasArithHodgeIndexAt B h) (hL : 0 < B L L) :
    HasArithHodgeIndexAt B L := by
  refine ⟨hL, fun x hx ↦ ?_⟩
  let v : P := B h L • x - B h x • L
  have hv : B h v = 0 := by simp only [v, map_sub, map_smul, smul_eq_mul]; ring
  have hle : B v v ≤ 0 := hH.nonpos_of_ortho hv
  have hexp : B v v = B h L ^ 2 * B x x + B h x ^ 2 * B L L := by
    have hsym : B x L = 0 := by rw [hB.eq x L, hx]
    simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hx, hsym]
    ring
  rw [hexp] at hle
  have hpos_sq : 0 < B h L ^ 2 := lt_of_lt_of_le (mul_pos hH.self_pos hL) (hH.mul_le_sq hB L)
  have hnonneg : 0 ≤ B h x ^ 2 * B L L := mul_nonneg (sq_nonneg _) (le_of_lt hL)
  nlinarith

theorem HasArithHodgeIndexAt.nonpos_of_self_pos_ortho {B : LinearMap.BilinForm ℝ P} (hB : B.IsSymm)
    {h L M : P} (hH : HasArithHodgeIndexAt B h) (hL : 0 < B L L) (hortho : B L M = 0) :
    B M M ≤ 0 :=
  (hH.of_self_pos hB hL).nonpos_of_ortho hortho

theorem HasArithHodgeIndexAt.mul_le_sq_of_self_pos {B : LinearMap.BilinForm ℝ P} (hB : B.IsSymm)
    {h L : P} (hH : HasArithHodgeIndexAt B h) (hL : 0 < B L L) (M : P) :
    B L L * B M M ≤ B L M ^ 2 :=
  (hH.of_self_pos hB hL).mul_le_sq hB M

/-- Two classes in the same positive-cone sheet have strictly positive pairing `0 < B L M`. -/
theorem HasArithHodgeIndexAt.pos_of_posCone {B : LinearMap.BilinForm ℝ P} (hB : B.IsSymm)
    {h L M : P} (hH : HasArithHodgeIndexAt B h)
    (hL : 0 < B L L) (hM : 0 < B M M) (hhL : 0 < B h L) (hhM : 0 < B h M) :
    0 < B L M := by
  let v : P := B h M • L - B h L • M
  have hv : B h v = 0 := by simp only [v, map_sub, map_smul, smul_eq_mul]; ring
  have hle : B v v ≤ 0 := hH.nonpos_of_ortho hv
  have hexp : B v v = B h M ^ 2 * B L L - 2 * B h M * B h L * B L M + B h L ^ 2 * B M M := by
    have hsym : B M L = B L M := hB.eq M L
    simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hsym]
    ring
  rw [hexp] at hle
  have h1 : 0 < B h M ^ 2 * B L L := mul_pos (sq_pos_of_pos hhM) hL
  have h2 : 0 < B h L ^ 2 * B M M := mul_pos (sq_pos_of_pos hhL) hM
  have h3 : 0 < 2 * B h M * B h L := by positivity
  nlinarith

/-- Reverse Cauchy–Schwarz inequality on the positive cone: `√(B L L) * √(B M M) ≤ B L M`. -/
theorem HasArithHodgeIndexAt.sqrt_mul_sqrt_le {B : LinearMap.BilinForm ℝ P} (hB : B.IsSymm)
    {h L M : P} (hH : HasArithHodgeIndexAt B h)
    (hL : 0 < B L L) (hM : 0 < B M M) (hhL : 0 < B h L) (hhM : 0 < B h M) :
    Real.sqrt (B L L) * Real.sqrt (B M M) ≤ B L M := by
  have hLM : 0 < B L M := hH.pos_of_posCone hB hL hM hhL hhM
  have hsq : B L L * B M M ≤ B L M ^ 2 := hH.mul_le_sq_of_self_pos hB hL M
  have hprod : (Real.sqrt (B L L) * Real.sqrt (B M M)) ^ 2 = B L L * B M M := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hL), Real.sq_sqrt (le_of_lt hM)]
  have hnonneg : 0 ≤ Real.sqrt (B L L) * Real.sqrt (B M M) := by positivity
  nlinarith

/-- Reverse Minkowski inequality on the positive cone:
`√(B L L) + √(B M M) ≤ √(B (L + M) (L + M))`. -/
theorem HasArithHodgeIndexAt.sqrt_add_sqrt_le {B : LinearMap.BilinForm ℝ P} (hB : B.IsSymm)
    {h L M : P} (hH : HasArithHodgeIndexAt B h)
    (hL : 0 < B L L) (hM : 0 < B M M) (hhL : 0 < B h L) (hhM : 0 < B h M) :
    Real.sqrt (B L L) + Real.sqrt (B M M) ≤ Real.sqrt (B (L + M) (L + M)) := by
  have hrcs := hH.sqrt_mul_sqrt_le hB hL hM hhL hhM
  have hsym : B M L = B L M := hB.eq M L
  have hexp : B (L + M) (L + M) = B L L + 2 * B L M + B M M := by
    simp only [map_add, LinearMap.add_apply, hsym]; ring
  refine Real.le_sqrt_of_sq_le ?_
  rw [hexp]
  have h1 : Real.sqrt (B L L) ^ 2 = B L L := Real.sq_sqrt (le_of_lt hL)
  have h2 : Real.sqrt (B M M) ^ 2 = B M M := Real.sq_sqrt (le_of_lt hM)
  nlinarith

/-- A real bilinear form `B` on `P` has exact signature `(1, k)` if `P` admits a `B`-orthogonal
basis indexed by `Fin (k + 1)` with `0 < B (b 0) (b 0)` and `B (b i.succ) (b i.succ) < 0`. -/
def HasSignatureOneNeg (B : LinearMap.BilinForm ℝ P) (k : ℕ) : Prop :=
  ∃ b : Module.Basis (Fin (k + 1)) ℝ P,
    (∀ i j : Fin (k + 1), i ≠ j → B (b i) (b j) = 0) ∧
    0 < B (b 0) (b 0) ∧
    ∀ i : Fin k, B (b i.succ) (b i.succ) < 0

theorem hasSignatureOneNeg_def (B : LinearMap.BilinForm ℝ P) (k : ℕ) :
    HasSignatureOneNeg B k =
      ∃ b : Module.Basis (Fin (k + 1)) ℝ P,
        (∀ i j : Fin (k + 1), i ≠ j → B (b i) (b j) = 0) ∧
        0 < B (b 0) (b 0) ∧
        ∀ i : Fin k, B (b i.succ) (b i.succ) < 0 := by
  rfl

theorem hasSignatureOneNeg_iff {B : LinearMap.BilinForm ℝ P} {k : ℕ} :
    HasSignatureOneNeg B k ↔
      ∃ b : Module.Basis (Fin (k + 1)) ℝ P,
        (∀ i j : Fin (k + 1), i ≠ j → B (b i) (b j) = 0) ∧
        0 < B (b 0) (b 0) ∧
        ∀ i : Fin k, B (b i.succ) (b i.succ) < 0 :=
  Iff.rfl

private theorem bilin_eq_sum_of_orthogonal_basis {k : ℕ} {B : LinearMap.BilinForm ℝ P}
    (b : Module.Basis (Fin (k + 1)) ℝ P)
    (hortho : ∀ i j : Fin (k + 1), i ≠ j → B (b i) (b j) = 0) (x y : P) :
    B x y = ∑ i : Fin (k + 1), b.repr x i * b.repr y i * B (b i) (b i) := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    rw [hortho j i hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A bilinear form of signature `(1, k)` is automatically symmetric. -/
theorem HasSignatureOneNeg.isSymm {B : LinearMap.BilinForm ℝ P} {k : ℕ}
    (hSig : HasSignatureOneNeg B k) : B.IsSymm := by
  rcases hSig with ⟨b, hortho, _, _⟩
  rw [LinearMap.BilinForm.isSymm_iff, LinearMap.isSymm_iff_eq_flip]
  ext x y
  simp only [LinearMap.flip_apply]
  rw [bilin_eq_sum_of_orthogonal_basis b hortho x y,
    bilin_eq_sum_of_orthogonal_basis b hortho y x]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The basis vector `b 0` of a signature-`(1, k)` orthogonal basis satisfies the strict
Hodge-index property `LinearMap.BilinForm.HasHodgeIndexAt`. -/
theorem hasHodgeIndexAt_of_signatureOneNeg_basis {B : LinearMap.BilinForm ℝ P} {k : ℕ}
    (b : Module.Basis (Fin (k + 1)) ℝ P)
    (hortho : ∀ i j : Fin (k + 1), i ≠ j → B (b i) (b j) = 0)
    (hpos : 0 < B (b 0) (b 0)) (hneg : ∀ i : Fin k, B (b i.succ) (b i.succ) < 0) :
    B.HasHodgeIndexAt (b 0) := by
  rw [LinearMap.BilinForm.hasHodgeIndexAt_iff]
  refine ⟨hpos, fun v hv ↦ ?_⟩
  rw [LinearMap.BilinForm.primitiveSubmodule_def, LinearMap.mem_ker] at hv
  have hv0_eq : B (b 0) v = b.repr v 0 * B (b 0) (b 0) := by
    rw [bilin_eq_sum_of_orthogonal_basis b hortho (b 0) v, Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp
    · intro j _ hj; simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hv0 : b.repr v 0 = 0 :=
    (mul_eq_zero.mp (hv0_eq ▸ hv)).resolve_right (ne_of_gt hpos)
  have hdiag : B v v = ∑ i : Fin k, (b.repr v i.succ) ^ 2 * B (b i.succ) (b i.succ) := by
    rw [bilin_eq_sum_of_orthogonal_basis b hortho v v, Fin.sum_univ_succ, hv0]; simp [sq]
  have hterm : ∀ i : Fin k, (b.repr v i.succ) ^ 2 * B (b i.succ) (b i.succ) ≤ 0 :=
    fun i ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt (hneg i))
  refine ⟨hdiag ▸ Finset.sum_nonpos fun i _ ↦ hterm i, fun hvv ↦ ?_⟩
  rw [hdiag] at hvv
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hterm i).mp hvv
  apply b.repr.injective
  ext j
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine Fin.cases hv0 (fun i ↦ ?_) j
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_right
    (ne_of_lt (hneg i)))

/-- A form of signature `(1, k)` determines `Module.finrank ℝ P = k + 1`. -/
theorem HasSignatureOneNeg.finrank_eq {B : LinearMap.BilinForm ℝ P} {k : ℕ}
    (hSig : HasSignatureOneNeg B k) : Module.finrank ℝ P = k + 1 := by
  rcases hSig with ⟨b, _, _, _⟩
  simpa using Module.finrank_eq_card_basis b

/-- Uniqueness of the negative inertia index `k` in `HasSignatureOneNeg B k`. -/
theorem HasSignatureOneNeg.unique {B : LinearMap.BilinForm ℝ P} {k₁ k₂ : ℕ}
    (h₁ : HasSignatureOneNeg B k₁) (h₂ : HasSignatureOneNeg B k₂) : k₁ = k₂ := by
  have hdim : k₁ + 1 = k₂ + 1 := h₁.finrank_eq.symm.trans h₂.finrank_eq
  omega

/-- Every bilinear form of signature `(1, k)` is nondegenerate. -/
theorem HasSignatureOneNeg.nondegenerate {B : LinearMap.BilinForm ℝ P} {k : ℕ}
    (hSig : HasSignatureOneNeg B k) : B.Nondegenerate := by
  rcases hSig with ⟨b, hortho, hpos, hneg⟩
  refine B.nondegenerate_of_det_ne_zero b ?_
  have hmat : LinearMap.BilinForm.toMatrix b B = Matrix.diagonal (fun i ↦ B (b i) (b i)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hortho i j hij]
  rw [hmat, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Fin.cases (ne_of_gt hpos) (fun j ↦ ne_of_lt (hneg j)) i

/-- Invariance of `HasSignatureOneNeg` under linear equivalence. -/
theorem HasSignatureOneNeg.congr {P' : Type*} [AddCommGroup P'] [Module ℝ P']
    (e : P ≃ₗ[ℝ] P') {B : LinearMap.BilinForm ℝ P} {k : ℕ} :
    HasSignatureOneNeg (B.congr e) k ↔ HasSignatureOneNeg B k := by
  constructor <;> rintro ⟨b, hortho, hpos, hneg⟩
  · exact ⟨b.map e.symm,
    fun i j hij ↦ by simpa [LinearMap.BilinForm.congr_apply] using hortho i j hij,
      by simpa [LinearMap.BilinForm.congr_apply] using hpos,
      fun i ↦ by simpa [LinearMap.BilinForm.congr_apply] using hneg i⟩
  · exact ⟨b.map e, fun i j hij ↦ by simpa [LinearMap.BilinForm.congr_apply] using hortho i j hij,
      by simpa [LinearMap.BilinForm.congr_apply] using hpos,
      fun i ↦ by simpa [LinearMap.BilinForm.congr_apply] using hneg i⟩

end BilinearHodgeIndex

end PaperLib.AlgebraicGeometry.Arakelov

/-! ### Bridge to `LinearMap.BilinForm.HasHodgeIndexAt` -/

namespace PaperLib.LinearMap.BilinForm

section RealBridge

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- The strict Hodge-index property `LinearMap.BilinForm.HasHodgeIndexAt` implies
`PaperLib.AlgebraicGeometry.Arakelov.HasArithHodgeIndexAt`. -/
theorem HasHodgeIndexAt.hasArithHodgeIndexAt {B : LinearMap.BilinForm ℝ P} {h : P}
    (hH : B.HasHodgeIndexAt h) :
    PaperLib.AlgebraicGeometry.Arakelov.HasArithHodgeIndexAt B h := by
  rw [LinearMap.BilinForm.hasHodgeIndexAt_iff] at hH
  refine ⟨hH.1, fun x hx ↦ (hH.2 x ?_).1⟩
  rw [LinearMap.BilinForm.primitiveSubmodule_def, LinearMap.mem_ker]; exact hx

end RealBridge

end PaperLib.LinearMap.BilinForm

namespace PaperLib.AlgebraicGeometry.Arakelov

section SignatureTransfer

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- Positive-cone transfer for the strict Hodge-index property `LinearMap.BilinForm.HasHodgeIndexAt`
over `ℝ`. -/
theorem hasHodgeIndexAt_of_self_pos {B : LinearMap.BilinForm ℝ P} (hB : B.IsSymm)
    {h L : P} (hH : B.HasHodgeIndexAt h) (hL : 0 < B L L) :
    B.HasHodgeIndexAt L := by
  have hA := PaperLib.LinearMap.BilinForm.HasHodgeIndexAt.hasArithHodgeIndexAt hH
  have hAL := hA.of_self_pos hB hL
  rw [LinearMap.BilinForm.hasHodgeIndexAt_iff] at hH ⊢
  refine ⟨hL, fun x hx ↦ ?_⟩
  rw [LinearMap.BilinForm.primitiveSubmodule_def, LinearMap.mem_ker] at hx
  refine ⟨hAL.nonpos_of_ortho hx, fun hxx ↦ ?_⟩
  let v : P := B h L • x - B h x • L
  have hv_mem : v ∈ B.primitiveSubmodule h := by
    rw [LinearMap.BilinForm.primitiveSubmodule_def, LinearMap.mem_ker]
    simp only [v, map_sub, map_smul, smul_eq_mul]; ring
  have hvv : B v v = B h x ^ 2 * B L L := by
    have hsym : B x L = 0 := by rw [hB.eq x L, hx]
    simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hx, hsym, hxx]
    ring
  have hvv0 : B v v = 0 :=
    le_antisymm (hH.2 v hv_mem).1 (hvv.symm ▸ mul_nonneg (sq_nonneg _) (le_of_lt hL))
  have hv0 : v = 0 := (hH.2 v hv_mem).2 hvv0
  have hBhx : B h x = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hvv ▸ hvv0)).resolve_right (ne_of_gt hL))
  have hBhL_ne : B h L ≠ 0 := fun hz ↦ by
    have hsq := hA.mul_le_sq hB L
    rw [hz] at hsq
    linarith [mul_pos hH.1 hL]
  have hsmul0 : B h L • x = 0 := by
    have : B h L • x - B h x • L = 0 := hv0
    rwa [hBhx, zero_smul, sub_zero] at this
  exact (smul_eq_zero.mp hsmul0).resolve_left hBhL_ne

/-- Every positive-self-intersection class `L` for a form of signature `(1, k)` satisfies the
strict Hodge-index property `B.HasHodgeIndexAt L`. -/
theorem HasSignatureOneNeg.hasHodgeIndexAt {B : LinearMap.BilinForm ℝ P} {k : ℕ}
    (hSig : HasSignatureOneNeg B k) {L : P} (hL : 0 < B L L) :
    B.HasHodgeIndexAt L := by
  have hsymm := hSig.isSymm
  rcases hSig with ⟨b, hortho, hpos, hneg⟩
  exact hasHodgeIndexAt_of_self_pos hsymm
    (hasHodgeIndexAt_of_signatureOneNeg_basis b hortho hpos hneg) hL

theorem HasSignatureOneNeg.exists_hasHodgeIndexAt {B : LinearMap.BilinForm ℝ P} {k : ℕ}
    (hSig : HasSignatureOneNeg B k) : ∃ h : P, B.HasHodgeIndexAt h := by
  rcases hSig with ⟨b, hortho, hpos, hneg⟩
  exact ⟨b 0, hasHodgeIndexAt_of_signatureOneNeg_basis b hortho hpos hneg⟩

end SignatureTransfer

/-! ### Section 2: Higher-Dimensional Nef Polarization Hyperplanes -/

section PolarizedBilinForm

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

private def liftPermSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv i := Fin.cases (by simp) (fun j ↦ by simp) i
  right_inv i := Fin.cases (by simp) (fun j ↦ by simp) i

omit [AddCommGroup P] [Module ℝ P] in
private lemma cons_comp_liftPermSucc {m : ℕ} (y : P) (H : Fin m → P) (σ : Equiv.Perm (Fin m)) :
    Fin.cons y (H ∘ σ) = (Fin.cons y H) ∘ liftPermSucc σ := by
  ext i
  exact Fin.cases (by simp [liftPermSucc]) (fun j ↦ by simp [liftPermSucc]) i

/-- Bilinear form obtained by polarizing an `(m + 2)`-linear form `B` along `H : Fin m → P`:
`(x, y) ↦ B (x, y, H 0, …, H (m - 1))`. -/
def polarizedBilinForm {m : ℕ} (B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ)
    (H : Fin m → P) : LinearMap.BilinForm ℝ P :=
  LinearMap.mk₂ ℝ (fun x y ↦ B (Fin.cons x (Fin.cons y H)))
    (fun x₁ x₂ y ↦ by
      have h0 (u : P) : (Fin.cons u (Fin.cons y H) : Fin (m + 2) → P) =
          Function.update (Fin.cons x₁ (Fin.cons y H) : Fin (m + 2) → P) 0 u := by
        ext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i
      rw [h0 (x₁ + x₂), B.map_update_add, ← h0 x₁, ← h0 x₂])
    (fun c x y ↦ by
      have h0 (u : P) : (Fin.cons u (Fin.cons y H) : Fin (m + 2) → P) =
          Function.update (Fin.cons x (Fin.cons y H) : Fin (m + 2) → P) 0 u := by
        ext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i
      rw [h0 (c • x), B.map_update_smul, ← h0 x, RingHom.id_apply])
    (fun x y₁ y₂ ↦ by
      have h1 (u : P) : (Fin.cons x (Fin.cons u H) : Fin (m + 2) → P) =
          Function.update (Fin.cons x (Fin.cons y₁ H) : Fin (m + 2) → P) 1 u := by
        ext i
        refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun l ↦ ?_) j) i
        rw [Function.update_of_ne (by simp [Fin.ext_iff])]; simp
      rw [h1 (y₁ + y₂), B.map_update_add, ← h1 y₁, ← h1 y₂])
    (fun c x y ↦ by
      have h1 (u : P) : (Fin.cons x (Fin.cons u H) : Fin (m + 2) → P) =
          Function.update (Fin.cons x (Fin.cons y H) : Fin (m + 2) → P) 1 u := by
        ext i
        refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun l ↦ ?_) j) i
        rw [Function.update_of_ne (by simp [Fin.ext_iff])]; simp
      rw [h1 (c • y), B.map_update_smul, ← h1 y, RingHom.id_apply])

@[simp]
theorem polarizedBilinForm_apply {m : ℕ} (B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ)
    (H : Fin m → P) (x y : P) :
    polarizedBilinForm B H x y = B (Fin.cons x (Fin.cons y H)) := by
  rfl

/-- Symmetry of a multilinear form induces symmetry of every polarized bilinear form. -/
theorem isSymm_polarizedBilinForm {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (H : Fin m → P) : (polarizedBilinForm B H).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_iff, LinearMap.isSymm_iff_eq_flip]
  ext x y
  exact cons_cons_swap_of_isSymmetric hB x y H

/-- Permutation invariance of `polarizedBilinForm` in the polarizing tuple `H`. -/
theorem polarizedBilinForm_comp_perm {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (H : Fin m → P) (σ : Equiv.Perm (Fin m)) :
    polarizedBilinForm B (H ∘ σ) = polarizedBilinForm B H := by
  ext x y
  simp only [polarizedBilinForm_apply]
  rw [cons_comp_liftPermSucc y H σ]
  exact cons_comp_perm_of_isSymmetric hB x (Fin.cons y H) (liftPermSucc σ)

theorem polarizedBilinForm_add_right {m : ℕ} (B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ)
    (H : Fin m → P) (x y₁ y₂ : P) :
    polarizedBilinForm B H x (y₁ + y₂) =
      polarizedBilinForm B H x y₁ + polarizedBilinForm B H x y₂ :=
  map_add (polarizedBilinForm B H x) y₁ y₂

theorem polarizedBilinForm_smul_right {m : ℕ} (B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ)
    (H : Fin m → P) (x : P) (c : ℝ) (y : P) :
    polarizedBilinForm B H x (c • y) = c * polarizedBilinForm B H x y := by
  rw [map_smul, smul_eq_mul]

theorem polarizedBilinForm_add_map {m : ℕ}
    (B₁ B₂ : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ) (H : Fin m → P) :
    polarizedBilinForm (B₁ + B₂) H = polarizedBilinForm B₁ H + polarizedBilinForm B₂ H := by
  ext x y; simp

theorem polarizedBilinForm_smul_map {m : ℕ}
    (c : ℝ) (B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ) (H : Fin m → P) :
    polarizedBilinForm (c • B) H = c • polarizedBilinForm B H := by
  ext x y; simp

omit [AddCommGroup P] [Module ℝ P] in
private lemma cons_cons_update_eq {m : ℕ} (x y : P) (H : Fin m → P) (k : Fin m) (w : P) :
    (Fin.cons x (Fin.cons y (Function.update H k w)) : Fin (m + 2) → P) =
      Function.update (Fin.cons x (Fin.cons y H) : Fin (m + 2) → P) k.succ.succ w := by
  ext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
  · rw [Function.update_of_ne (by simp [Fin.ext_iff])]; simp
  · rw [Function.update_of_ne (by simp [Fin.ext_iff])]
    simp only [Fin.cons_succ, Fin.cons_zero]
  · by_cases hlk : l = k
    · subst hlk; simp
    · simp [Function.update_of_ne, hlk]

theorem polarizedBilinForm_update_add {m : ℕ} (B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ)
    (H : Fin m → P) (k : Fin m) (u v : P) :
    polarizedBilinForm B (Function.update H k (u + v)) =
      polarizedBilinForm B (Function.update H k u) +
        polarizedBilinForm B (Function.update H k v) := by
  ext x y
  simp only [polarizedBilinForm_apply, LinearMap.add_apply]
  rw [cons_cons_update_eq, cons_cons_update_eq, cons_cons_update_eq, B.map_update_add]

theorem polarizedBilinForm_update_smul {m : ℕ} (B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ)
    (H : Fin m → P) (k : Fin m) (c : ℝ) (u : P) :
    polarizedBilinForm B (Function.update H k (c • u)) =
      c • polarizedBilinForm B (Function.update H k u) := by
  ext x y
  simp only [polarizedBilinForm_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [cons_cons_update_eq, cons_cons_update_eq, B.map_update_smul, smul_eq_mul, RingHom.id_apply]

/-- Higher-dimensional polarized Hodge-index theorem: if `polarizedBilinForm B H` satisfies the
arithmetic Hodge-index property at `L` and `B(L, M, H) = 0`, then `B(M, M, H) ≤ 0`. -/
theorem polarized_self_nonpos_of_ortho {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ}
    {H : Fin m → P} {L M : P}
    (hH : HasArithHodgeIndexAt (polarizedBilinForm B H) L)
    (hortho : B (Fin.cons L (Fin.cons M H)) = 0) :
    B (Fin.cons M (Fin.cons M H)) ≤ 0 :=
  hH.nonpos_of_ortho hortho

/-- Higher-dimensional polarized Hodge-index quadratic inequality:
`B(L, L, H) * B(M, M, H) ≤ B(L, M, H)^2`. -/
theorem polarized_mul_le_sq {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    {H : Fin m → P} {L M : P}
    (hH : HasArithHodgeIndexAt (polarizedBilinForm B H) L) :
    B (Fin.cons L (Fin.cons L H)) * B (Fin.cons M (Fin.cons M H)) ≤
      B (Fin.cons L (Fin.cons M H)) ^ 2 :=
  hH.mul_le_sq (isSymm_polarizedBilinForm hB H) M

end PolarizedBilinForm

/-! ### Section 3: Arithmetic Khovanskii–Teissier Log-Concavity and Brunn–Minkowski -/

section KhovanskiiTeissier

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- Sequence of mixed intersection numbers `B(L, …, L, M, …, M)` placing `L` in the first `k`
slots (`(i : ℕ) < k`) and `M` in the remaining slots. -/
def mixedIntersectionSeq {n : ℕ} (B : (Fin n → P) →ₘₗ[ℝ] ℝ)
    (L M : P) (k : ℕ) : ℝ :=
  B (fun i : Fin n ↦ if (i : ℕ) < k then L else M)

theorem mixedIntersectionSeq_def {n : ℕ} (B : (Fin n → P) →ₘₗ[ℝ] ℝ)
    (L M : P) (k : ℕ) :
    mixedIntersectionSeq B L M k = B (fun i : Fin n ↦ if (i : ℕ) < k then L else M) := by
  rfl

@[simp]
theorem mixedIntersectionSeq_zero {n : ℕ} (B : (Fin n → P) →ₘₗ[ℝ] ℝ)
    (L M : P) : mixedIntersectionSeq B L M 0 = B.evalDiag M := by
  simp [mixedIntersectionSeq_def, MultilinearMap.evalDiag_apply]

@[simp]
theorem mixedIntersectionSeq_self {n : ℕ} (B : (Fin n → P) →ₘₗ[ℝ] ℝ)
    (L M : P) : mixedIntersectionSeq B L M n = B.evalDiag L := by
  rw [mixedIntersectionSeq_def, MultilinearMap.evalDiag_apply]
  congr 1; ext i; simp [i.isLt]

theorem mixedIntersectionSeq_eq_of_ge {n : ℕ} (B : (Fin n → P) →ₘₗ[ℝ] ℝ)
    (L M : P) {k : ℕ} (hk : n ≤ k) : mixedIntersectionSeq B L M k = B.evalDiag L := by
  rw [mixedIntersectionSeq_def, MultilinearMap.evalDiag_apply]
  congr 1; ext i; exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.isLt hk) h

/-- Swapping `L` and `M` reverses the mixed intersection sequence of a symmetric form. -/
theorem mixedIntersectionSeq_swap {n : ℕ} {B : (Fin n → P) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) (L M : P) {k : ℕ} (hk : k ≤ n) :
    mixedIntersectionSeq B L M k = mixedIntersectionSeq B M L (n - k) := by
  rw [mixedIntersectionSeq_def, mixedIntersectionSeq_def, ← hB.apply_comp Fin.revPerm]
  congr 1; ext i
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
  by_cases h : (i : ℕ) < n - k
  · have h' : ¬ n - (i.val + 1) < k := by omega
    simp [h, h']
  · have h' : n - (i.val + 1) < k := by omega
    simp [h, h']

private lemma card_filter_val_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = k := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ?_)
    · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · rw [Finset.mem_range] at hj
      exact ⟨⟨j, lt_of_lt_of_le hj hk⟩, by simp [hj], rfl⟩
  simpa using hbij

private lemma apply_ite_mem_eq_mixedIntersectionSeq {n : ℕ}
    {B : (Fin n → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (L M : P) (s : Finset (Fin n)) :
    B (fun i : Fin n ↦ if i ∈ s then L else M) = mixedIntersectionSeq B L M s.card := by
  classical
  let t : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < s.card)
  have ht : t.card = s.card := card_filter_val_lt n s.card (by simpa using Finset.card_le_univ s)
  have e₁ : {i : Fin n // i ∈ t} ≃ {i : Fin n // i ∈ s} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using ht)
  have e₂ : {i : Fin n // i ∉ t} ≃ {i : Fin n // i ∉ s} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {i : Fin n // i ∉ t} = tᶜ.card := by
        simpa [Finset.mem_compl] using Fintype.card_coe tᶜ
      have h2 : Fintype.card {i : Fin n // i ∉ s} = sᶜ.card := by
        simpa [Finset.mem_compl] using Fintype.card_coe sᶜ
      rw [h1, h2, Finset.card_compl, Finset.card_compl, ht])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ t)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
  have hmem : ∀ i : Fin n, σ i ∈ s ↔ (i : ℕ) < s.card := by
    intro i
    by_cases hi : i ∈ t
    · have hσ : σ i = (e₁ ⟨i, hi⟩ : Fin n) := by simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
      rw [hσ]; exact ⟨fun _ ↦ (Finset.mem_filter.mp hi).2, fun _ ↦ (e₁ ⟨i, hi⟩).2⟩
    · have hσ : σ i = (e₂ ⟨i, hi⟩ : Fin n) := by simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
      have hilt : ¬ (i : ℕ) < s.card := by simpa [t] using hi
      rw [hσ]; exact ⟨fun h ↦ absurd h (e₂ ⟨i, hi⟩).2, fun h ↦ absurd h hilt⟩
  rw [mixedIntersectionSeq_def, ← hB.apply_comp σ]
  congr 1; ext i; simp [Function.comp_apply, hmem i]

private lemma map_ite_add_eq_sum_powerset {n : ℕ}
    (B : (Fin n → P) →ₘₗ[ℝ] ℝ) (L M : P) :
    ∀ (t : Finset (Fin n)) (v : Fin n → P),
      B (fun i ↦ if i ∈ t then L + M else v i) =
        ∑ s ∈ t.powerset, B (fun i ↦ if i ∈ t then (if i ∈ s then L else M) else v i) := by
  classical
  intro t
  refine Finset.induction_on t (fun v ↦ by simp) fun a t hat ih v ↦ ?_
  have hupd : (fun i ↦ if i ∈ insert a t then L + M else v i) =
      Function.update (fun i ↦ if i ∈ t then L + M else v i) a (L + M) := by
    ext i; by_cases hia : i = a
    · subst hia; simp
    · simp [hia, Function.update_of_ne]
  have hbranch (w : P) :
      Function.update (fun i ↦ if i ∈ t then L + M else v i) a w =
        (fun i ↦ if i ∈ t then L + M else Function.update v a w i) := by
    ext i; by_cases hia : i = a
    · subst hia; simp [hat]
    · simp [hia, Function.update_of_ne]
  rw [hupd, B.map_update_add, hbranch L, hbranch M, ih _, ih _,
    Finset.powerset_insert, Finset.sum_union]
  · rw [add_comm, Finset.sum_image]
    · congr 1 <;> refine Finset.sum_congr rfl fun s hs ↦ ?_
      · have hsa : a ∉ s := fun h ↦ hat (Finset.mem_powerset.mp hs h)
        congr 1; ext i; by_cases hia : i = a
        · subst hia; simp [hat, hsa]
        · simp [hia, Function.update_of_ne]
      · congr 1; ext i; by_cases hia : i = a
        · subst hia; simp [hat]
        · simp [hia, Function.update_of_ne]
    · intro s₁ hs₁ s₂ hs₂ h
      have h1 : a ∉ s₁ := fun ha ↦ hat (Finset.mem_powerset.mp hs₁ ha)
      have h2 : a ∉ s₂ := fun ha ↦ hat (Finset.mem_powerset.mp hs₂ ha)
      ext x
      have hx := Finset.ext_iff.mp h x
      by_cases hxa : x = a
      · subst hxa; simp [h1, h2]
      · simpa [hxa] using hx
  · rw [Finset.disjoint_left]
    intro s hs hmem
    rcases Finset.mem_image.mp hmem with ⟨s', _, rfl⟩
    exact hat (Finset.mem_powerset.mp hs (Finset.mem_insert_self a s'))

/-- Exact binomial expansion for the diagonal evaluation `B.evalDiag (L + M)` of a symmetric
multilinear form `B`. -/
theorem evalDiag_add_eq_sum_mixedIntersectionSeq {n : ℕ}
    {B : (Fin n → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) (L M : P) :
    B.evalDiag (L + M) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * mixedIntersectionSeq B L M k := by
  classical
  have h1 : B.evalDiag (L + M) = ∑ s : Finset (Fin n), B (fun i ↦ if i ∈ s then L else M) := by
    simpa [MultilinearMap.evalDiag_apply, Finset.powerset_univ] using
      map_ite_add_eq_sum_powerset B L M Finset.univ (fun _ ↦ M)
  rw [h1]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset (Fin n))), s.card ∈ Finset.range (n + 1) :=
    fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k),
      B (fun i ↦ if i ∈ s then L else M) =
      ∑ _s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k),
        mixedIntersectionSeq B L M k :=
    Finset.sum_congr rfl fun s hs ↦ by
      rw [apply_ite_mem_eq_mixedIntersectionSeq hB L M s, (Finset.mem_filter.mp hs).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k)).card =
      Nat.choose n k := by
    have hpc : Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hpc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

/-- Quadratic Khovanskii–Teissier log-concavity from the polarized Hodge-index property at `L`:
`s (k - 1) * s (k + 1) ≤ s k ^ 2`. -/
theorem khovanskiiTeissier_logConcave {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (L M : P) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1)
    (hH : HasArithHodgeIndexAt
      (polarizedBilinForm B (fun i : Fin m ↦ if (i : ℕ) < k - 1 then L else M)) L) :
    mixedIntersectionSeq B L M (k - 1) * mixedIntersectionSeq B L M (k + 1) ≤
      mixedIntersectionSeq B L M k ^ 2 := by
  classical
  let H : Fin m → P := fun i ↦ if (i : ℕ) < k - 1 then L else M
  have hmul := polarized_mul_le_sq hB hH (M := M)
  let emb : Fin m ↪ Fin (m + 2) :=
    ⟨fun l ↦ l.succ.succ, fun _ _ h ↦ Fin.succ_injective _ (Fin.succ_injective _ h)⟩
  let base : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k - 1)
  have hbase_card : base.card = k - 1 := card_filter_val_lt m (k - 1) (by omega)
  let sMM : Finset (Fin (m + 2)) := base.map emb
  have h0_not_mem : (0 : Fin (m + 2)) ∉ sMM := by
    simp only [sMM, Finset.mem_map, emb]
    rintro ⟨a, _, h⟩
    exact Fin.succ_ne_zero a.succ h
  have h1_not_mem : (1 : Fin (m + 2)) ∉ sMM := by
    simp only [sMM, Finset.mem_map, emb]
    rintro ⟨a, _, h⟩
    have hval : a.val + 1 + 1 = 1 := congrArg Fin.val h
    omega
  have hmem_succ (l : Fin m) : l.succ.succ ∈ sMM ↔ l.val < k - 1 := by
    simp only [sMM, Finset.mem_map, emb, base, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ by
      have := Fin.succ_injective _ (Fin.succ_injective _ heq); subst this; exact ha,
      fun h ↦ ⟨l, h, rfl⟩⟩
  have hLL : B (Fin.cons L (Fin.cons L H)) = mixedIntersectionSeq B L M (k + 1) := by
    rw [mixedIntersectionSeq_def]; congr 1; ext i
    refine Fin.cases (by simp) (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
    · have hlt : (1 : ℕ) < k + 1 := by omega
      simp [hlt]
    · simp only [Fin.cons_succ, H, Fin.val_succ]
      have hiff : l.val < k - 1 ↔ l.val + 1 + 1 < k + 1 := by omega
      simp [hiff]
  have hLM : B (Fin.cons L (Fin.cons M H)) = mixedIntersectionSeq B L M k := by
    have hvec : Fin.cons L (Fin.cons M H) =
        fun i : Fin (m + 2) ↦ if i ∈ insert 0 sMM then L else M := by
      ext i
      refine Fin.cases (by simp) (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
      · simp [Fin.succ_zero_eq_one, h1_not_mem]
      · simp only [Fin.cons_succ, H, Finset.mem_insert, Fin.succ_ne_zero, false_or, hmem_succ]
    rw [hvec, apply_ite_mem_eq_mixedIntersectionSeq hB L M,
      Finset.card_insert_of_notMem h0_not_mem, Finset.card_map, hbase_card]
    congr 1; omega
  have hMM : B (Fin.cons M (Fin.cons M H)) = mixedIntersectionSeq B L M (k - 1) := by
    have hvec : Fin.cons M (Fin.cons M H) = fun i : Fin (m + 2) ↦ if i ∈ sMM then L else M := by
      ext i
      refine Fin.cases (by simp [h0_not_mem]) (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
      · simp [Fin.succ_zero_eq_one, h1_not_mem]
      · simp only [Fin.cons_succ, H, hmem_succ]
    rw [hvec, apply_ite_mem_eq_mixedIntersectionSeq hB L M, Finset.card_map, hbase_card]
  rw [hLL, hLM, hMM] at hmul
  linarith

/-- Symmetric version of `khovanskiiTeissier_logConcave` when `HasArithHodgeIndexAt` holds at
`M` instead of `L`. -/
theorem khovanskiiTeissier_logConcave_of_right {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (L M : P) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1)
    (hH : HasArithHodgeIndexAt
      (polarizedBilinForm B (fun i : Fin m ↦ if (i : ℕ) < k - 1 then L else M)) M) :
    mixedIntersectionSeq B L M (k - 1) * mixedIntersectionSeq B L M (k + 1) ≤
      mixedIntersectionSeq B L M k ^ 2 := by
  let k' := m + 2 - k
  have hH' : HasArithHodgeIndexAt
      (polarizedBilinForm B (fun i : Fin m ↦ if (i : ℕ) < k' - 1 then M else L)) M := by
    have hperm : (fun i : Fin m ↦ if (i : ℕ) < k' - 1 then M else L) =
        (fun i : Fin m ↦ if (i : ℕ) < k - 1 then L else M) ∘ Fin.revPerm := by
      ext i; simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      by_cases h : (i : ℕ) < k' - 1
      · have h' : ¬ m - (i.val + 1) < k - 1 := by omega
        simp [h, h']
      · have h' : m - (i.val + 1) < k - 1 := by omega
        simp [h, h']
    rw [hperm, polarizedBilinForm_comp_perm hB]; exact hH
  have hres := khovanskiiTeissier_logConcave hB M L (by omega) (by omega) hH'
  have h1 : mixedIntersectionSeq B M L (k' - 1) = mixedIntersectionSeq B L M (k + 1) := by
    rw [mixedIntersectionSeq_swap hB M L (by omega)]; congr 1; omega
  have h2 : mixedIntersectionSeq B M L (k' + 1) = mixedIntersectionSeq B L M (k - 1) := by
    rw [mixedIntersectionSeq_swap hB M L (by omega)]; congr 1; omega
  have h3 : mixedIntersectionSeq B M L k' = mixedIntersectionSeq B L M k := by
    rw [mixedIntersectionSeq_swap hB M L (by omega)]; congr 1; omega
  rw [h1, h2, h3] at hres; linarith

/-- Ratio monotonicity for a strictly positive log-concave sequence: for `1 ≤ j ≤ k < n`,
`s (k + 1) * s (j - 1) ≤ s k * s j`. -/
theorem logConcave_ratio_le {n : ℕ} {s : ℕ → ℝ}
    (hpos : ∀ m ≤ n, 0 < s m)
    (hlc : ∀ m, 1 ≤ m → m < n → s (m - 1) * s (m + 1) ≤ s m ^ 2)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k < n) :
    s (k + 1) * s (j - 1) ≤ s k * s j := by
  have hdiv : s (k + 1) / s k ≤ s j / s (j - 1) := by
    induction k, hjk using Nat.le_induction with
    | base =>
      have h1 := hlc j hj hkn
      rw [div_le_div_iff₀ (hpos j (by omega)) (hpos (j - 1) (by omega))]
      nlinarith
    | succ m _hm ih =>
      have hstep : s (m + 2) / s (m + 1) ≤ s (m + 1) / s m := by
        have h1 := hlc (m + 1) (by omega) hkn
        have hm' : m + 1 - 1 = m := by omega
        rw [hm'] at h1
        rw [div_le_div_iff₀ (hpos (m + 1) (by omega)) (hpos m (by omega))]
        nlinarith
      exact le_trans hstep (ih (by omega))
  rw [mul_comm (s k) (s j)]
  exact (div_le_div_iff₀ (hpos k (by omega)) (hpos (j - 1) (by omega))).mp hdiv

private lemma prod_le_prod_nonneg {α : Type*} (t : Finset α)
    {f g : α → ℝ} (hf : ∀ i ∈ t, 0 ≤ f i) (hfg : ∀ i ∈ t, f i ≤ g i) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hat_le : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hat_le
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      ht0 (le_trans ha0 hat_le)

private lemma telescoping_prod_ratio (s : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hpos : ∀ m, a ≤ m → m ≤ b → 0 < s m) :
    ∏ m ∈ Finset.Icc (a + 1) b, (s m / s (m - 1)) = s b / s a := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc (a + 1) a = ∅ := by ext x; simp
    rw [hemp, Finset.prod_empty, div_self (ne_of_gt (hpos a le_rfl le_rfl))]
  | succ m hm ih =>
    have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih (fun j hj1 hj2 ↦ hpos j hj1 (by omega))]
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1]
    have hsm : s m ≠ 0 := ne_of_gt (hpos m hm (by omega))
    field_simp [hsm]

/-- General power inequality for a nonnegative log-concave sequence without internal zeros:
`s 0 ^ (n - k) * s n ^ k ≤ s k ^ n` for all `0 ≤ k ≤ n`. -/
theorem logConcave_pow_ge {n : ℕ} {s : ℕ → ℝ}
    (hnonneg : ∀ m ≤ n, 0 ≤ s m)
    (hlc : ∀ m, 1 ≤ m → m < n → s (m - 1) * s (m + 1) ≤ s m ^ 2)
    (hnozero : 0 < s 0 → 0 < s n → ∀ m, 1 ≤ m → m < n → 0 < s m)
    {k : ℕ} (hk : k ≤ n) :
    s 0 ^ (n - k) * s n ^ k ≤ s k ^ n := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hkn : k = n
  · subst hkn; simp
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hklt : k < n := lt_of_le_of_ne hk hkn
  by_cases hs0 : s 0 = 0
  · rw [hs0, zero_pow (by omega : n - k ≠ 0), zero_mul]; exact pow_nonneg (hnonneg k hk) n
  by_cases hsn : s n = 0
  · rw [hsn, zero_pow hk0, mul_zero]; exact pow_nonneg (hnonneg k hk) n
  have hpos0 : 0 < s 0 := lt_of_le_of_ne (hnonneg 0 (Nat.zero_le n)) (Ne.symm hs0)
  have hposn : 0 < s n := lt_of_le_of_ne (hnonneg n le_rfl) (Ne.symm hsn)
  have hpos : ∀ m ≤ n, 0 < s m := fun m hm ↦ by
    by_cases hm0 : m = 0
    · subst hm0; exact hpos0
    by_cases hmn : m = n
    · subst hmn; exact hposn
    exact hnozero hpos0 hposn m (Nat.one_le_iff_ne_zero.mpr hm0) (lt_of_le_of_ne hm hmn)
  let ρ : ℝ := s k / s (k - 1)
  have hρ_pos : 0 < ρ := div_pos (hpos k hk) (hpos (k - 1) (by omega))
  have hleft : ρ ^ k ≤ s k / s 0 := by
    have hprod := prod_le_prod_nonneg (Finset.Icc 1 k) (f := fun _ ↦ ρ)
      (g := fun m ↦ s m / s (m - 1)) (fun _ _ ↦ le_of_lt hρ_pos) (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm
        by_cases hmk : m = k
        · subst hmk; exact le_rfl
        · have hrat := logConcave_ratio_le hpos hlc hm.1 (by omega : m ≤ k - 1) (by omega)
          have hkm1 : k - 1 + 1 = k := by omega
          rw [hkm1, mul_comm (s (k - 1))] at hrat
          exact (div_le_div_iff₀ (hpos (k - 1) (by omega)) (hpos (m - 1) (by omega))).mpr hrat)
    rwa [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      telescoping_prod_ratio s 0 k (Nat.zero_le k) (fun m _ hm ↦ hpos m (by omega))] at hprod
  have hright : s n / s k ≤ ρ ^ (n - k) := by
    have hprod := prod_le_prod_nonneg (Finset.Icc (k + 1) n)
      (f := fun m ↦ s m / s (m - 1)) (g := fun _ ↦ ρ)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm
        exact le_of_lt (div_pos (hpos m hm.2) (hpos (m - 1) (by omega))))
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm
        have hrat := logConcave_ratio_le hpos hlc hk1 (by omega : k ≤ m - 1) (by omega)
        have hmm1 : m - 1 + 1 = m := by omega
        rw [hmm1, mul_comm (s (m - 1))] at hrat
        exact (div_le_div_iff₀ (hpos (m - 1) (by omega)) (hpos (k - 1) (by omega))).mpr hrat)
    have hcard : (Finset.Icc (k + 1) n).card = n - k := by rw [Nat.card_Icc]; omega
    rwa [Finset.prod_const, hcard,
      telescoping_prod_ratio s k n hk (fun m _ hm ↦ hpos m hm)] at hprod
  have hL : s 0 * ρ ^ k ≤ s k := by
    have := (le_div_iff₀ hpos0).mp hleft; linarith
  have hR : s n ≤ s k * ρ ^ (n - k) := by
    have := (div_le_iff₀ (hpos k hk)).mp hright; linarith
  have hcomb := mul_le_mul (pow_le_pow_left₀ (by positivity) hL (n - k))
    (pow_le_pow_left₀ (le_of_lt hposn) hR k)
    (pow_nonneg (le_of_lt hposn) k) (pow_nonneg (le_of_lt (hpos k hk)) _)
  have hlhs_eq : (s 0 * ρ ^ k) ^ (n - k) * s n ^ k =
      (s 0 ^ (n - k) * s n ^ k) * ρ ^ (k * (n - k)) := by rw [mul_pow, ← pow_mul]; ring
  have hrhs_eq : s k ^ (n - k) * (s k * ρ ^ (n - k)) ^ k = s k ^ n * ρ ^ (k * (n - k)) := by
    rw [mul_pow, ← pow_mul, mul_comm (n - k) k]
    calc s k ^ (n - k) * (s k ^ k * ρ ^ (k * (n - k)))
        = (s k ^ (n - k) * s k ^ k) * ρ ^ (k * (n - k)) := by ring
      _ = s k ^ (n - k + k) * ρ ^ (k * (n - k)) := by rw [← pow_add]
      _ = s k ^ n * ρ ^ (k * (n - k)) := by rw [Nat.sub_add_cancel hk]
  rw [hlhs_eq, hrhs_eq] at hcomb
  exact le_of_mul_le_mul_right hcomb (pow_pos hρ_pos _)

/-- Sharpness witness showing that the no-internal-zeros hypothesis in `logConcave_pow_ge` is
necessary: `[1, 0, 0, 1]` is nonnegative and locally log-concave yet violates `s 0^2 s 3 ≤ s 1^3`.
-/
theorem exists_logConcave_internal_zeros_counterexample :
    ∃ s : ℕ → ℝ, (∀ m ≤ 3, 0 ≤ s m) ∧
      (∀ m, 1 ≤ m → m < 3 → s (m - 1) * s (m + 1) ≤ s m ^ 2) ∧
      ¬ (s 0 ^ (3 - 1) * s 3 ^ 1 ≤ s 1 ^ 3) := by
  refine ⟨fun m ↦ if m = 0 ∨ m = 3 then 1 else 0, ?_, ?_, ?_⟩
  · intro m _; dsimp only; split_ifs <;> norm_num
  · intro m hm1 hm3
    have hcases : m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl <;> norm_num
  · norm_num

/-- Real-power Khovanskii–Teissier inequality:
`s 0 ^ ((n - k) / n) * s n ^ (k / n) ≤ s k`. -/
theorem khovanskiiTeissier_rpow_ineq {n : ℕ} (hn : 1 ≤ n) {s : ℕ → ℝ}
    (hnonneg : ∀ m ≤ n, 0 ≤ s m)
    (hlc : ∀ m, 1 ≤ m → m < n → s (m - 1) * s (m + 1) ≤ s m ^ 2)
    (hnozero : 0 < s 0 → 0 < s n → ∀ m, 1 ≤ m → m < n → 0 < s m)
    {k : ℕ} (hk : k ≤ n) :
    s 0 ^ (((n - k : ℕ) : ℝ) / (n : ℝ)) * s n ^ ((k : ℝ) / (n : ℝ)) ≤ s k := by
  have hpow := logConcave_pow_ge hnonneg hlc hnozero hk
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hn)
  have hlhs_pow :
      (s 0 ^ (((n - k : ℕ) : ℝ) / (n : ℝ)) * s n ^ ((k : ℝ) / (n : ℝ))) ^ n =
        s 0 ^ (n - k) * s n ^ k := by
    rw [mul_pow]; congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (hnonneg 0 (Nat.zero_le n)),
        div_mul_cancel₀ _ hn_ne, Real.rpow_natCast]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (hnonneg n le_rfl),
        div_mul_cancel₀ _ hn_ne, Real.rpow_natCast]
  exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (hnonneg k hk) (hlhs_pow.symm ▸ hpow)

/-- Arithmetic Brunn–Minkowski inequality:
`(B.evalDiag L) ^ (1 / n) + (B.evalDiag M) ^ (1 / n) ≤ (B.evalDiag (L + M)) ^ (1 / n)`. -/
theorem arithBrunnMinkowski_ineq {n : ℕ} (hn : 1 ≤ n)
    {B : (Fin n → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) (L M : P)
    (hnonneg : ∀ k ≤ n, 0 ≤ mixedIntersectionSeq B L M k)
    (hlc : ∀ k, 1 ≤ k → k < n →
      mixedIntersectionSeq B L M (k - 1) * mixedIntersectionSeq B L M (k + 1) ≤
        mixedIntersectionSeq B L M k ^ 2)
    (hnozero : 0 < B.evalDiag M → 0 < B.evalDiag L →
      ∀ k, 1 ≤ k → k < n → 0 < mixedIntersectionSeq B L M k) :
    (B.evalDiag L) ^ ((1 : ℝ) / (n : ℝ)) + (B.evalDiag M) ^ ((1 : ℝ) / (n : ℝ)) ≤
      (B.evalDiag (L + M)) ^ ((1 : ℝ) / (n : ℝ)) := by
  let a : ℝ := (B.evalDiag L) ^ ((1 : ℝ) / (n : ℝ))
  let b : ℝ := (B.evalDiag M) ^ ((1 : ℝ) / (n : ℝ))
  have hL0 : 0 ≤ B.evalDiag L := by simpa [mixedIntersectionSeq_self] using hnonneg n le_rfl
  have hM0 : 0 ≤ B.evalDiag M := by
    simpa [mixedIntersectionSeq_zero] using hnonneg 0 (Nat.zero_le n)
  have hnozero' : 0 < mixedIntersectionSeq B L M 0 → 0 < mixedIntersectionSeq B L M n →
      ∀ k, 1 ≤ k → k < n → 0 < mixedIntersectionSeq B L M k := by
    simpa [mixedIntersectionSeq_zero, mixedIntersectionSeq_self] using hnozero
  have hpow_le : (a + b) ^ n ≤ B.evalDiag (L + M) := by
    rw [add_pow, evalDiag_add_eq_sum_mixedIntersectionSeq hB L M]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hrpow := khovanskiiTeissier_rpow_ineq hn hnonneg hlc hnozero'
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    rw [mixedIntersectionSeq_zero, mixedIntersectionSeq_self] at hrpow
    have hak : a ^ k = (B.evalDiag L) ^ ((k : ℝ) / (n : ℝ)) := by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL0, one_div_mul_eq_div]
    have hbk : b ^ (n - k) = (B.evalDiag M) ^ (((n - k : ℕ) : ℝ) / (n : ℝ)) := by
      dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM0, one_div_mul_eq_div]
    have hprod : a ^ k * b ^ (n - k) ≤ mixedIntersectionSeq B L M k := by
      rw [hak, hbk, mul_comm]; exact hrpow
    have hterm := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) (Nat.choose n k))
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hn)
  have hab0 : 0 ≤ a + b := add_nonneg (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hM0 _)
  have hab_pow : ((a + b) ^ n) ^ ((1 : ℝ) / (n : ℝ)) = a + b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hab0, mul_one_div_cancel hn_ne, Real.rpow_one]
  calc a + b = ((a + b) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := hab_pow.symm
    _ ≤ (B.evalDiag (L + M)) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hab0 n) hpow_le (by positivity)

/-- Arithmetic Brunn–Minkowski inequality directly from polarized Hodge-index hypotheses
(interior positivity is derived automatically). -/
theorem arithBrunnMinkowski_of_polarizedHodgeIndex {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) (L M : P)
    (hnonneg : ∀ k ≤ m + 2, 0 ≤ mixedIntersectionSeq B L M k)
    (hpol : ∀ k, 1 ≤ k → k ≤ m + 1 →
      HasArithHodgeIndexAt
        (polarizedBilinForm B (fun i : Fin m ↦ if (i : ℕ) < k - 1 then L else M)) L) :
    (B.evalDiag L) ^ ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) +
        (B.evalDiag M) ^ ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤
      (B.evalDiag (L + M)) ^ ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
  have hlc : ∀ k, 1 ≤ k → k < m + 2 →
      mixedIntersectionSeq B L M (k - 1) * mixedIntersectionSeq B L M (k + 1) ≤
        mixedIntersectionSeq B L M k ^ 2 :=
    fun k hk1 hkm ↦ khovanskiiTeissier_logConcave hB L M hk1 (Nat.lt_succ_iff.mp hkm)
      (hpol k hk1 (Nat.lt_succ_iff.mp hkm))
  refine arithBrunnMinkowski_ineq (by omega : 1 ≤ m + 2) hB L M hnonneg hlc ?_
  intro hMpos _ k hk1 hkm
  have hpos_ge2 : ∀ j, 2 ≤ j → j ≤ m + 2 → 0 < mixedIntersectionSeq B L M j := fun j hj2 hjm ↦ by
    have hself := (hpol (j - 1) (by omega) (by omega)).self_pos
    have heq : B (Fin.cons L (Fin.cons L
        (fun i : Fin m ↦ if (i : ℕ) < j - 1 - 1 then L else M))) =
        mixedIntersectionSeq B L M j := by
      rw [mixedIntersectionSeq_def]; congr 1; ext i
      refine Fin.cases ?_ (fun a ↦ Fin.cases ?_ (fun l ↦ ?_) a) i
      · have h0 : (0 : ℕ) < j := by omega
        simp [h0]
      · have h1 : (1 : ℕ) < j := by omega
        simp [h1]
      · simp only [Fin.cons_succ, Fin.val_succ]
        have hiff : l.val < j - 1 - 1 ↔ l.val + 1 + 1 < j := by omega
        simp [hiff]
    rwa [polarizedBilinForm_apply, heq] at hself
  by_cases hk2 : 2 ≤ k
  · exact hpos_ge2 k hk2 (le_of_lt hkm)
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    have h0 : 0 < mixedIntersectionSeq B L M 0 := by simpa [mixedIntersectionSeq_zero] using hMpos
    have h2 : 0 < mixedIntersectionSeq B L M 2 := hpos_ge2 2 le_rfl (by omega)
    have hsq := hlc 1 le_rfl (by omega)
    have h1_nonneg : 0 ≤ mixedIntersectionSeq B L M 1 := hnonneg 1 (by omega)
    nlinarith [mul_pos h0 h2]

end KhovanskiiTeissier

/-! ### Section 4: Faltings–Hriljac–Zariski Arithmetic Surface Forms and $\mathbb{P}^1_{\mathbb{Z}}$
Witnesses -/

section ArithSurfaceForms

noncomputable section

/-- Arithmetic surface block bilinear form on `ℝ × ℝ × (Fin r → ℝ)`:
`B (h₁, c₁, v₁) (h₂, c₂, v₂) = α * h₁ * h₂ + δ * (h₁ * c₂ + c₁ * h₂) - ∑ i, w i * v₁ i * v₂ i`.
-/
def arithSurfaceBlockForm {r : ℕ} (α δ : ℝ) (w : Fin r → ℝ) :
    LinearMap.BilinForm ℝ (ℝ × ℝ × (Fin r → ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ α * u.1 * v.1 + δ * (u.1 * v.2.1 + u.2.1 * v.1) -
      ∑ i : Fin r, w i * u.2.2 i * v.2.2 i)
    (fun u₁ u₂ v ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      have hs : ∑ i : Fin r, w i * (u₁.2.2 i + u₂.2.2 i) * v.2.2 i =
          (∑ i : Fin r, w i * u₁.2.2 i * v.2.2 i) +
            ∑ i : Fin r, w i * u₂.2.2 i * v.2.2 i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring)
    (fun a u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      have hs : ∑ i : Fin r, w i * (a * u.2.2 i) * v.2.2 i =
          a * ∑ i : Fin r, w i * u.2.2 i * v.2.2 i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring)
    (fun u v₁ v₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      have hs : ∑ i : Fin r, w i * u.2.2 i * (v₁.2.2 i + v₂.2.2 i) =
          (∑ i : Fin r, w i * u.2.2 i * v₁.2.2 i) +
            ∑ i : Fin r, w i * u.2.2 i * v₂.2.2 i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring)
    (fun a u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      have hs : ∑ i : Fin r, w i * u.2.2 i * (a * v.2.2 i) =
          a * ∑ i : Fin r, w i * u.2.2 i * v.2.2 i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring)

@[simp]
theorem arithSurfaceBlockForm_apply {r : ℕ} (α δ : ℝ) (w : Fin r → ℝ)
    (u v : ℝ × ℝ × (Fin r → ℝ)) :
    arithSurfaceBlockForm α δ w u v =
      α * u.1 * v.1 + δ * (u.1 * v.2.1 + u.2.1 * v.1) -
        ∑ i : Fin r, w i * u.2.2 i * v.2.2 i := by
  rfl

theorem isSymm_arithSurfaceBlockForm {r : ℕ} (α δ : ℝ) (w : Fin r → ℝ) :
    (arithSurfaceBlockForm α δ w).IsSymm := by
  refine LinearMap.BilinForm.isSymm_iff.mpr ⟨fun u v ↦ ?_⟩
  simp only [RingHom.id_apply, arithSurfaceBlockForm_apply]
  have hs : ∑ i : Fin r, w i * u.2.2 i * v.2.2 i = ∑ i : Fin r, w i * v.2.2 i * u.2.2 i :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]; ring

private def arithSurfaceDiagEquiv {r : ℕ} (α δ : ℝ) (hδ : δ ≠ 0) :
    (Fin (r + 2) → ℝ) ≃ₗ[ℝ] (ℝ × ℝ × (Fin r → ℝ)) where
  toFun x :=
    (x 0 + x (Fin.succ 0),
      ((1 - α) / (2 * δ)) * x 0 + ((-1 - α) / (2 * δ)) * x (Fin.succ 0),
      fun i : Fin r ↦ x i.succ.succ)
  invFun u :=
    Fin.cons (((1 + α) * u.1 + 2 * δ * u.2.1) / 2)
      (Fin.cons (((1 - α) * u.1 - 2 * δ * u.2.1) / 2) u.2.2)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun _ ↦ by simp) j) i
    · simp only [Fin.cons_zero]; field_simp [hδ]; ring
    · simp only [Fin.cons_succ, Fin.cons_zero]; field_simp [hδ]; ring
  right_inv u := by
    rcases u with ⟨h, c, v⟩
    refine Prod.ext (by simp; ring) (Prod.ext (by simp; field_simp [hδ]; ring) (by ext i; simp))

/-- Exact orthogonal diagonalization: for any `α : ℝ`, `0 < δ`, and strictly positive vertical
weights `w : Fin r → ℝ`, `arithSurfaceBlockForm α δ w` has exact signature `(1, r + 1)`. -/
theorem hasSignatureOneNeg_arithSurfaceBlockForm {r : ℕ} (α : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {w : Fin r → ℝ} (hw : ∀ i : Fin r, 0 < w i) :
    HasSignatureOneNeg (arithSurfaceBlockForm α δ w) (r + 1) := by
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  let e := arithSurfaceDiagEquiv (r := r) α δ hδ0
  let b : Module.Basis (Fin (r + 2)) ℝ (ℝ × ℝ × (Fin r → ℝ)) := Module.Basis.ofEquivFun e.symm
  have hb_apply : ∀ i : Fin (r + 2), b i = e (Pi.single i 1) := fun i ↦ by
    simp [b, Module.Basis.coe_ofEquivFun]
  have hb0 : b 0 = (1, (1 - α) / (2 * δ), 0) := by
    rw [hb_apply]; ext <;> simp [e, arithSurfaceDiagEquiv]
  have hb1 : b (Fin.succ 0) = (1, (-1 - α) / (2 * δ), 0) := by
    rw [hb_apply]
    refine Prod.ext (by simp [e, arithSurfaceDiagEquiv])
      (Prod.ext (by simp [e, arithSurfaceDiagEquiv]) ?_)
    ext j
    simp only [e, arithSurfaceDiagEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.zero_apply]
    exact Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _
  have hbsucc : ∀ i : Fin r, b i.succ.succ = (0, 0, Pi.single i 1) := fun i ↦ by
    rw [hb_apply]
    have h0ne : (0 : Fin (r + 2)) ≠ i.succ.succ := by simp [Fin.ext_iff]
    have h1ne : (Fin.succ 0 : Fin (r + 2)) ≠ i.succ.succ := by simp [Fin.ext_iff]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [e, arithSurfaceDiagEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Pi.single_eq_of_ne h0ne, Pi.single_eq_of_ne h1ne]; ring
    · simp only [e, arithSurfaceDiagEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Pi.single_eq_of_ne h0ne, Pi.single_eq_of_ne h1ne]; ring
    · ext j
      simp only [e, arithSurfaceDiagEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hji : j = i
      · subst hji; simp
      · rw [Pi.single_eq_of_ne (fun h ↦ hji (Fin.succ_injective _ (Fin.succ_injective _ h))),
          Pi.single_eq_of_ne hji]
  have h00 : arithSurfaceBlockForm α δ w (b 0) (b 0) = 1 := by
    rw [hb0, arithSurfaceBlockForm_apply]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    field_simp [hδ0]; ring
  have h11 : arithSurfaceBlockForm α δ w (b (Fin.succ 0)) (b (Fin.succ 0)) = -1 := by
    rw [hb1, arithSurfaceBlockForm_apply]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    field_simp [hδ0]; ring
  have h01 : arithSurfaceBlockForm α δ w (b 0) (b (Fin.succ 0)) = 0 := by
    rw [hb0, hb1, arithSurfaceBlockForm_apply]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    field_simp [hδ0]; ring
  have hss : ∀ i j : Fin r,
      arithSurfaceBlockForm α δ w (b i.succ.succ) (b j.succ.succ) =
        if i = j then -w i else 0 := fun i j ↦ by
    rw [hbsucc i, hbsucc j, arithSurfaceBlockForm_apply]
    simp only [mul_zero, add_zero, zero_sub]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Pi.single_eq_of_ne hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ↓reduceIte, neg_eq_zero]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hli : l = i
      · subst hli; simp [Pi.single_eq_of_ne hij]
      · simp [Pi.single_eq_of_ne hli]
  refine ⟨b, fun i j ↦ ?_, by rw [h00]; norm_num, fun i ↦ ?_⟩
  · refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ ?_) i') i
    · refine Fin.cases (fun h ↦ absurd rfl h) (fun j' ↦ Fin.cases (fun _ ↦ h01)
        (fun j'' _ ↦ by rw [hb0, hbsucc j'', arithSurfaceBlockForm_apply]; simp) j') j
    · refine Fin.cases (fun _ ↦ by rw [(isSymm_arithSurfaceBlockForm α δ w).eq, h01])
        (fun j' ↦ Fin.cases (fun h ↦ absurd rfl h)
          (fun j'' _ ↦ by rw [hb1, hbsucc j'', arithSurfaceBlockForm_apply]; simp) j') j
    · refine Fin.cases (fun _ ↦ by rw [hbsucc i'', hb0, arithSurfaceBlockForm_apply]; simp)
        (fun j' ↦ Fin.cases (fun _ ↦ by rw [hbsucc i'', hb1, arithSurfaceBlockForm_apply]; simp)
          (fun j'' hne ↦ by
            have hne' : i'' ≠ j'' := fun h ↦ hne (by subst h; rfl)
            simp [hss i'' j'', hne']) j') j
  · refine Fin.cases (by rw [h11]; norm_num) (fun i' ↦ ?_) i
    simp only [hss i' i', ↓reduceIte]
    linarith [hw i']

/-- Arithmetic surface intersection form with a general Zariski-connected vertical fiber matrix
`A` at a prime `p`:
`B (h₁, c₁, v₁) (h₂, c₂, v₂) = α * h₁ * h₂ + δ * (h₁ * c₂ + c₁ * h₂) + log p * (v₁ ⬝ᵥ A *ᵥ v₂)`.
-/
def arithSurfaceConnectedFiberForm {C : Type*} [Fintype C]
    (α δ : ℝ) (p : ℕ) (A : Matrix C C ℝ) :
    LinearMap.BilinForm ℝ (ℝ × ℝ × (C → ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ α * u.1 * v.1 + δ * (u.1 * v.2.1 + u.2.1 * v.1) +
      Real.log p * (u.2.2 ⬝ᵥ A *ᵥ v.2.2))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, dotProduct_add]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      ring)

@[simp]
theorem arithSurfaceConnectedFiberForm_apply {C : Type*} [Fintype C]
    (α δ : ℝ) (p : ℕ) (A : Matrix C C ℝ) (u v : ℝ × ℝ × (C → ℝ)) :
    arithSurfaceConnectedFiberForm α δ p A u v =
      α * u.1 * v.1 + δ * (u.1 * v.2.1 + u.2.1 * v.1) +
        Real.log p * (u.2.2 ⬝ᵥ A *ᵥ v.2.2) := by
  rfl

theorem isSymm_arithSurfaceConnectedFiberForm {C : Type*} [Fintype C]
    (α δ : ℝ) (p : ℕ) {A : Matrix C C ℝ} (hA : A.IsSymm) :
    (arithSurfaceConnectedFiberForm α δ p A).IsSymm := by
  refine LinearMap.BilinForm.isSymm_iff.mpr ⟨fun u v ↦ ?_⟩
  simp only [RingHom.id_apply, arithSurfaceConnectedFiberForm_apply]
  have hdot : u.2.2 ⬝ᵥ A *ᵥ v.2.2 = v.2.2 ⬝ᵥ A *ᵥ u.2.2 := by
    calc u.2.2 ⬝ᵥ A *ᵥ v.2.2 = u.2.2 ᵥ* A ⬝ᵥ v.2.2 := Matrix.dotProduct_mulVec _ _ _
      _ = v.2.2 ⬝ᵥ u.2.2 ᵥ* A := dotProduct_comm _ _
      _ = v.2.2 ⬝ᵥ Aᵀ *ᵥ u.2.2 := by rw [Matrix.mulVec_transpose]
      _ = v.2.2 ⬝ᵥ A *ᵥ u.2.2 := by rw [hA.eq]
  rw [hdot]; ring

/-- On the full divisor space including a connected fiber at a prime `p` (with Zariski radical
`ℝ • m`), `arithSurfaceConnectedFiberForm` satisfies `HasArithHodgeIndexAt` at
`(1, (1 - α) / (2 * δ), 0)`. -/
theorem hasArithHodgeIndexAt_arithSurfaceConnectedFiberForm {C : Type*} [Fintype C]
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : Nat.Prime p)
    (m : C → ℝ) (A : Matrix C C ℝ) [hF : Matrix.IsConnectedFiberMatrix m A] :
    HasArithHodgeIndexAt (arithSurfaceConnectedFiberForm α δ p A)
      (1, (1 - α) / (2 * δ), 0) := by
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  refine ⟨?_, fun ⟨h, c, v⟩ hu ↦ ?_⟩
  · simp only [arithSurfaceConnectedFiberForm_apply, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
      add_zero]
    have hval : α * 1 * 1 + δ * (1 * ((1 - α) / (2 * δ)) + (1 - α) / (2 * δ) * 1) = 1 := by
      field_simp [hδ0]; ring
    linarith
  · simp only [arithSurfaceConnectedFiberForm_apply, zero_dotProduct, mul_zero, add_zero] at hu ⊢
    have hδc : δ * c = -((1 + α) / 2) * h := by
      have h2 : δ * ((1 - α) / (2 * δ)) = (1 - α) / 2 := by field_simp [hδ0]
      have h1 : α * h + δ * c + δ * ((1 - α) / (2 * δ)) * h = 0 := by linarith
      rw [h2] at h1; linarith
    have hquad : α * h * h + δ * (h * c + c * h) = -h ^ 2 := by
      have : α * h * h + δ * (h * c + c * h) = α * h ^ 2 + 2 * h * (δ * c) := by ring
      rw [this, hδc]; ring
    have hlog_nonpos : Real.log p * (v ⬝ᵥ A *ᵥ v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlog) (hF.dotProduct_mulVec_nonpos v)
    rw [hquad]; nlinarith [sq_nonneg h]

/-- Radical characterization for a Zariski-connected fiber: a class orthogonal to
`(1, (1 - α) / (2 * δ), 0)` has zero self-intersection iff it is a multiple of `(0, 0, m)`. -/
theorem arithSurfaceConnectedFiberForm_self_eq_zero_iff {C : Type*} [Fintype C]
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : Nat.Prime p)
    (m : C → ℝ) (A : Matrix C C ℝ) [hF : Matrix.IsConnectedFiberMatrix m A]
    {u : ℝ × ℝ × (C → ℝ)}
    (hu : arithSurfaceConnectedFiberForm α δ p A (1, (1 - α) / (2 * δ), 0) u = 0) :
    arithSurfaceConnectedFiberForm α δ p A u u = 0 ↔
      ∃ lam : ℝ, u = (0, 0, lam • m) := by
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rcases u with ⟨h, c, v⟩
  simp only [arithSurfaceConnectedFiberForm_apply, zero_dotProduct, mul_zero, add_zero] at hu ⊢
  have hδc : δ * c = -((1 + α) / 2) * h := by
    have h2 : δ * ((1 - α) / (2 * δ)) = (1 - α) / 2 := by field_simp [hδ0]
    have h1 : α * h + δ * c + δ * ((1 - α) / (2 * δ)) * h = 0 := by linarith
    rw [h2] at h1; linarith
  have hquad : α * h * h + δ * (h * c + c * h) = -h ^ 2 := by
    have : α * h * h + δ * (h * c + c * h) = α * h ^ 2 + 2 * h * (δ * c) := by ring
    rw [this, hδc]; ring
  rw [hquad]
  constructor
  · intro hzero
    have hlog_nonpos : Real.log p * (v ⬝ᵥ A *ᵥ v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlog) (hF.dotProduct_mulVec_nonpos v)
    have hh0 : h = 0 := by nlinarith [sq_nonneg h]
    have hc0 : c = 0 := by
      rw [hh0, mul_zero] at hδc; exact (mul_eq_zero.mp hδc).resolve_left hδ0
    have hv0 : v ⬝ᵥ A *ᵥ v = 0 :=
      (mul_eq_zero.mp (by nlinarith [hh0] : Real.log p * (v ⬝ᵥ A *ᵥ v) = 0)).resolve_left
        (ne_of_gt hlog)
    rcases (hF.dotProduct_mulVec_eq_zero_iff v).mp hv0 with ⟨lam, rfl⟩
    exact ⟨lam, by simp [hh0, hc0]⟩
  · rintro ⟨lam, hEq⟩
    have hh0 : h = 0 := congrArg Prod.fst hEq
    have hv0 : v ⬝ᵥ A *ᵥ v = 0 :=
      (hF.dotProduct_mulVec_eq_zero_iff v).mpr ⟨lam, congrArg (fun x ↦ x.2.2) hEq⟩
    simp [hh0, hv0]

/-- Restriction of `arithSurfaceConnectedFiberForm` to the multiplicity-orthogonal fiber
complement `ℝ × ℝ × Matrix.multiplicityOrthogonal m`. -/
def arithSurfaceFiberComplementForm {C : Type*} [Fintype C]
    (α δ : ℝ) (p : ℕ) (m : C → ℝ) (A : Matrix C C ℝ) :
    LinearMap.BilinForm ℝ (ℝ × ℝ × Matrix.multiplicityOrthogonal m) :=
  (arithSurfaceConnectedFiberForm α δ p A).comp
    (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (Submodule.subtype _)))
    (LinearMap.prodMap LinearMap.id (LinearMap.prodMap LinearMap.id (Submodule.subtype _)))

@[simp]
theorem arithSurfaceFiberComplementForm_apply {C : Type*} [Fintype C]
    (α δ : ℝ) (p : ℕ) (m : C → ℝ) (A : Matrix C C ℝ)
    (u v : ℝ × ℝ × Matrix.multiplicityOrthogonal m) :
    arithSurfaceFiberComplementForm α δ p m A u v =
      α * u.1 * v.1 + δ * (u.1 * v.2.1 + u.2.1 * v.1) +
        Real.log p * ((u.2.2 : C → ℝ) ⬝ᵥ A *ᵥ (v.2.2 : C → ℝ)) := by
  rfl

/-- Strict Hodge-index theorem on the multiplicity-orthogonal fiber complement for any
Zariski-connected fiber matrix `A` at a prime `p`. -/
theorem hasHodgeIndexAt_arithSurfaceFiberComplementForm {C : Type*} [Fintype C]
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : Nat.Prime p)
    (m : C → ℝ) (A : Matrix C C ℝ) [hF : Matrix.IsConnectedFiberMatrix m A] :
    (arithSurfaceFiberComplementForm α δ p m A).HasHodgeIndexAt
      (1, (1 - α) / (2 * δ), 0) := by
  have hA := hasArithHodgeIndexAt_arithSurfaceConnectedFiberForm α hδ hp m A
  rw [LinearMap.BilinForm.hasHodgeIndexAt_iff]
  refine ⟨hA.self_pos, fun u hu ↦ ?_⟩
  rw [LinearMap.BilinForm.primitiveSubmodule_def, LinearMap.mem_ker] at hu
  let u' : ℝ × ℝ × (C → ℝ) := (u.1, u.2.1, (u.2.2 : C → ℝ))
  have hu' : arithSurfaceConnectedFiberForm α δ p A (1, (1 - α) / (2 * δ), 0) u' = 0 := hu
  refine ⟨hA.nonpos_of_ortho hu', fun hzero ↦ ?_⟩
  rcases (arithSurfaceConnectedFiberForm_self_eq_zero_iff α hδ hp m A hu').mp hzero with
    ⟨lam, hEq⟩
  have hu22 : (u.2.2 : C → ℝ) = lam • m := congrArg (fun x ↦ x.2.2) hEq
  have hmem : m ⬝ᵥ (u.2.2 : C → ℝ) = 0 := Matrix.mem_multiplicityOrthogonal.mp u.2.2.2
  have hvzero : (u.2.2 : C → ℝ) = 0 := by
    rw [hu22, dotProduct_smul, smul_eq_mul] at hmem
    by_cases hC : Nonempty C
    · rcases hC with ⟨c₀⟩
      have hmm_pos : 0 < m ⬝ᵥ m :=
        Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_of_lt (hF.pos_multiplicity i))
          (le_of_lt (hF.pos_multiplicity i)))
          ⟨c₀, Finset.mem_univ c₀, mul_pos (hF.pos_multiplicity c₀) (hF.pos_multiplicity c₀)⟩
      rw [hu22, (mul_eq_zero.mp hmem).resolve_right (ne_of_gt hmm_pos), zero_smul]
    · ext c; exact False.elim (hC ⟨c⟩)
  have hu1 : u.1 = 0 := congrArg Prod.fst hEq
  have hu21 : u.2.1 = 0 := congrArg (fun x ↦ x.2.1) hEq
  have hu22' : u.2.2 = 0 := Subtype.ext hvzero
  exact Prod.ext hu1 (Prod.ext hu21 hu22')

/-- Concrete Fubini–Study Arakelov Gram form on the arithmetic projective line with horizontal
hyperplane (`α = 1 / 2`, `δ = 1`), constant metric twist, and vertical fiber components at primes
`p, q` with weights `log p, log q`. -/
def p1FubiniStudyGramForm (p q : ℕ) : LinearMap.BilinForm ℝ (ℝ × ℝ × (Fin 2 → ℝ)) :=
  arithSurfaceBlockForm (1 / 2) 1 ![Real.log p, Real.log q]

theorem p1FubiniStudyGramForm_def (p q : ℕ) :
    p1FubiniStudyGramForm p q = arithSurfaceBlockForm (1 / 2) 1 ![Real.log p, Real.log q] := by
  rfl

@[simp]
theorem p1FubiniStudyGramForm_apply (p q : ℕ) (u v : ℝ × ℝ × (Fin 2 → ℝ)) :
    p1FubiniStudyGramForm p q u v =
      (1 / 2 : ℝ) * u.1 * v.1 + (u.1 * v.2.1 + u.2.1 * v.1) -
        (Real.log p * u.2.2 0 * v.2.2 0 + Real.log q * u.2.2 1 * v.2.2 1) := by
  simp [p1FubiniStudyGramForm_def, arithSurfaceBlockForm_apply, Fin.sum_univ_two]

/-- For any primes `p, q`, `p1FubiniStudyGramForm p q` has exact signature `(1, 3)`. -/
theorem hasSignatureOneNeg_p1FubiniStudyGramForm {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    HasSignatureOneNeg (p1FubiniStudyGramForm p q) 3 := by
  refine hasSignatureOneNeg_arithSurfaceBlockForm (1 / 2) one_pos fun i ↦ ?_
  fin_cases i
  · exact Real.log_pos (by exact_mod_cast hp.one_lt)
  · exact Real.log_pos (by exact_mod_cast hq.one_lt)

/-- The Fubini–Study hyperplane class `(1, 0, 0)` satisfies `HasHodgeIndexAt`. -/
theorem hasHodgeIndexAt_p1FubiniStudyGramForm_hyperplane {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (p1FubiniStudyGramForm p q).HasHodgeIndexAt (1, 0, 0) := by
  refine (hasSignatureOneNeg_p1FubiniStudyGramForm hp hq).hasHodgeIndexAt ?_
  simp only [p1FubiniStudyGramForm_apply, Pi.zero_apply]; norm_num

/-- Any class orthogonal to `(1, 0, 0)` has nonpositive self-intersection, vanishing iff zero. -/
theorem p1FubiniStudyGramForm_self_nonpos_of_ortho {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) {M : ℝ × ℝ × (Fin 2 → ℝ)}
    (hM : p1FubiniStudyGramForm p q (1, 0, 0) M = 0) :
    p1FubiniStudyGramForm p q M M ≤ 0 ∧ (p1FubiniStudyGramForm p q M M = 0 ↔ M = 0) := by
  have hH := (LinearMap.BilinForm.hasHodgeIndexAt_iff).mp
    (hasHodgeIndexAt_p1FubiniStudyGramForm_hyperplane hp hq)
  have hmem : M ∈ (p1FubiniStudyGramForm p q).primitiveSubmodule (1, 0, 0) := by
    rw [LinearMap.BilinForm.primitiveSubmodule_def, LinearMap.mem_ker]; exact hM
  exact ⟨(hH.2 M hmem).1, ⟨(hH.2 M hmem).2, fun h0 ↦ by simp [h0]⟩⟩

/-- Negative sharpness witness: the trivial metric twist `(0, 1, 0)` fails `HasHodgeIndexAt`. -/
theorem not_hasHodgeIndexAt_p1FubiniStudyGramForm_constTwist (p q : ℕ) :
    ¬ (p1FubiniStudyGramForm p q).HasHodgeIndexAt (0, 1, 0) := fun hH ↦ by
  have hpos := (LinearMap.BilinForm.hasHodgeIndexAt_iff.mp hH).1
  simp only [p1FubiniStudyGramForm_apply, Pi.zero_apply] at hpos; norm_num at hpos

/-- Negative sharpness witness: vertical component `(0, 0, ![1, 0])` fails `HasHodgeIndexAt`. -/
theorem not_hasHodgeIndexAt_p1FubiniStudyGramForm_vertical_zero {p q : ℕ} (hp : Nat.Prime p) :
    ¬ (p1FubiniStudyGramForm p q).HasHodgeIndexAt (0, 0, ![1, 0]) := fun hH ↦ by
  have hpos := (LinearMap.BilinForm.hasHodgeIndexAt_iff.mp hH).1
  simp only [p1FubiniStudyGramForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
  linarith [Real.log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)]

/-- Negative sharpness witness: vertical component `(0, 0, ![0, 1])` fails `HasHodgeIndexAt`. -/
theorem not_hasHodgeIndexAt_p1FubiniStudyGramForm_vertical_one {p q : ℕ} (hq : Nat.Prime q) :
    ¬ (p1FubiniStudyGramForm p q).HasHodgeIndexAt (0, 0, ![0, 1]) := fun hH ↦ by
  have hpos := (LinearMap.BilinForm.hasHodgeIndexAt_iff.mp hH).1
  simp only [p1FubiniStudyGramForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
  linarith [Real.log_pos (by exact_mod_cast hq.one_lt : (1 : ℝ) < q)]

/-- Concrete specialization at distinct primes `p = 2, q = 3`. -/
private theorem p1FubiniStudyGramForm_two_three_witness :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ (2 : ℕ) ≠ 3 ∧
      HasSignatureOneNeg (p1FubiniStudyGramForm 2 3) 3 ∧
      (p1FubiniStudyGramForm 2 3).HasHodgeIndexAt (1, 0, 0) ∧
      ¬ (p1FubiniStudyGramForm 2 3).HasHodgeIndexAt (0, 1, 0) ∧
      ¬ (p1FubiniStudyGramForm 2 3).HasHodgeIndexAt (0, 0, ![1, 0]) ∧
      ¬ (p1FubiniStudyGramForm 2 3).HasHodgeIndexAt (0, 0, ![0, 1]) :=
  ⟨Nat.prime_two, Nat.prime_three, by decide,
    hasSignatureOneNeg_p1FubiniStudyGramForm Nat.prime_two Nat.prime_three,
    hasHodgeIndexAt_p1FubiniStudyGramForm_hyperplane Nat.prime_two Nat.prime_three,
    not_hasHodgeIndexAt_p1FubiniStudyGramForm_constTwist 2 3,
    not_hasHodgeIndexAt_p1FubiniStudyGramForm_vertical_zero Nat.prime_two,
    not_hasHodgeIndexAt_p1FubiniStudyGramForm_vertical_one Nat.prime_three⟩

/-- General `k`-prime Fubini–Study Gram form on the arithmetic projective line. -/
def p1MultiPrimeFubiniStudyForm {k : ℕ} (p : Fin k → ℕ) :
    LinearMap.BilinForm ℝ (ℝ × ℝ × (Fin k → ℝ)) :=
  arithSurfaceBlockForm (1 / 2) 1 (fun i ↦ Real.log (p i))

theorem p1MultiPrimeFubiniStudyForm_def {k : ℕ} (p : Fin k → ℕ) :
    p1MultiPrimeFubiniStudyForm p =
      arithSurfaceBlockForm (1 / 2) 1 (fun i ↦ Real.log (p i)) := by
  rfl

@[simp]
theorem p1MultiPrimeFubiniStudyForm_apply {k : ℕ} (p : Fin k → ℕ)
    (u v : ℝ × ℝ × (Fin k → ℝ)) :
    p1MultiPrimeFubiniStudyForm p u v =
      (1 / 2 : ℝ) * u.1 * v.1 + (u.1 * v.2.1 + u.2.1 * v.1) -
        ∑ i : Fin k, Real.log (p i) * u.2.2 i * v.2.2 i := by
  simp [p1MultiPrimeFubiniStudyForm_def, arithSurfaceBlockForm_apply]

/-- For any `k`-tuple of primes, `p1MultiPrimeFubiniStudyForm p` has exact signature `(1, k + 1)`.
-/
theorem hasSignatureOneNeg_p1MultiPrimeFubiniStudyForm {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, Nat.Prime (p i)) :
    HasSignatureOneNeg (p1MultiPrimeFubiniStudyForm p) (k + 1) :=
  hasSignatureOneNeg_arithSurfaceBlockForm (1 / 2) one_pos fun i ↦
    Real.log_pos (by exact_mod_cast (hp i).one_lt)

theorem hasHodgeIndexAt_p1MultiPrimeFubiniStudyForm_hyperplane {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, Nat.Prime (p i)) :
    (p1MultiPrimeFubiniStudyForm p).HasHodgeIndexAt (1, 0, 0) := by
  refine (hasSignatureOneNeg_p1MultiPrimeFubiniStudyForm hp).hasHodgeIndexAt ?_
  simp only [p1MultiPrimeFubiniStudyForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  norm_num

end

end ArithSurfaceForms

end PaperLib.AlgebraicGeometry.Arakelov
