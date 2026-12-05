module

public import PaperLib.RingTheory.HahnSeries.ValuationSubring
public import Mathlib.RingTheory.LaurentSeries

/-!
# Rank-One Chevalley--Steinberg Commutators, Moy--Prasad Lattice Chains, and Dynamic Big Cells

Under standard Lean axioms, matrix and Laurent-series foundations for parahoric flag geometry
built directly on
`Matrix.SpecialLinearGroup`, `Matrix.GeneralLinearGroup`, `LaurentSeries`, and
`HahnSeries.nonnegSubring`:

1. **Rank-one Chevalley--Steinberg commutator identity in $\mathrm{SL}_2(R)$**:
   root unipotents `sl2RootPos` and `sl2RootNeg`, additive homomorphisms `sl2RootPosHom` and
   `sl2RootNegHom`, commutator matrix `sl2CommMatrix`, `commutator_sl2RootNeg_sl2RootPos`, and
   affine loop-group root elements `sl2AffineRootPos` and `sl2AffineRootNeg` over `LaurentSeries k`.
2. **Moy--Prasad periodic lattice chains and diagonal integrality over `LaurentSeries k`**:
   ceiling exponents `moyPrasadExp`, $\mathcal{O}$-lattices `moyPrasadLattice` over
   `HahnSeries.nonnegSubring ℤ k` with antitonicity and $t$-shift periodicity, automorphism
   subgroup `moyPrasadAutSubgroup`, entry valuation bounds, diagonal and equal-weight integrality,
   and $\mathrm{GL}_2$ sharpness witnesses.
3. **Matrix dynamic block-parabolic, opposite unipotent, and stabilizer big-cell pullback**:
   `posParabolicGL`, `negUnipotentGL`, `dynamicBigCellGL`, trivial intersection, multiplication
   injectivity, unit determinant on `negUnipotentGL`, `lineStabilizerGL`, Dedekind modular
   big-cell pullback (with `LaurentSeries k` specializations), and $\mathrm{GL}_2$ witnesses.

## Main declarations

* `sl2RootPos`, `sl2RootNeg`, `sl2RootPosHom`, `sl2RootNegHom`, `sl2CommMatrix`,
  `commutator_sl2RootNeg_sl2RootPos`, `sl2AffineRootPos`, `sl2AffineRootNeg`,
  `commutator_sl2AffineRootNeg_sl2AffineRootPos`,
  `commutator_sl2AffineRootNeg_sl2AffineRootPos_mem_nonnegSubring`
* `moyPrasadExp`, `moyPrasadLattice`, `moyPrasadLattice_antitone`, `moyPrasadLattice_add_one`,
  `single_basis_mem_moyPrasadLattice`, `moyPrasadAutSubgroup`,
  `entry_order_ge_of_mem_moyPrasadAutSubgroup`,
  `diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup`, `entry_mem_nonnegSubring_of_wt_eq`,
  `exists_nontrivial_mem_moyPrasadAutSubgroup`, `exists_diag_not_mem_moyPrasadAutSubgroup`
* `posParabolicGL`, `negUnipotentGL`, `dynamicBigCellGL`,
  `negUnipotentGL_inf_posParabolicGL_eq_bot`, `dynamicBigCellGL_mul_injective`,
  `det_eq_one_of_mem_negUnipotentGL`, `det_posParabolic_eq_of_mul`, `lineStabilizerGL`,
  `posParabolicGL_le_lineStabilizerGL`, `subgroup_inter_dynamicBigCellGL`,
  `lineStabilizerGL_inter_dynamicBigCellGL`, `subgroup_inter_dynamicBigCellGL_laurentSeries`,
  `lineStabilizerGL_inter_dynamicBigCellGL_laurentSeries`
-/

@[expose] public section

namespace AlgebraicGeometry.Parahoric

open Matrix (GeneralLinearGroup SpecialLinearGroup)

/-! ### Rank-one Chevalley--Steinberg commutator identity in `SL₂(R)` -/

section SL2Commutator
open scoped commutatorElement
variable {R : Type*} [CommRing R]

/-- The upper unipotent root matrix $\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{SL}_2(R)$. -/
def sl2RootPos (x : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else x) else (if j = 0 then 0 else 1),
    by simp [Matrix.det_fin_two]⟩

/-- Underlying matrix of `sl2RootPos x`. -/
theorem sl2RootPos_def (x : R) : (sl2RootPos x : Matrix (Fin 2) (Fin 2) R) =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else x) else (if j = 0 then 0 else 1) := rfl

/-- Matrix entries of `sl2RootPos x`. -/
@[simp, grind =] theorem coe_sl2RootPos_apply (x : R) (i j : Fin 2) :
    (sl2RootPos x : Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then (if j = 0 then 1 else x) else (if j = 0 then 0 else 1) := rfl

/-- The lower unipotent root matrix $\begin{pmatrix} 1 & 0 \\ x & 1 \end{pmatrix}$ in
$\mathrm{SL}_2(R)$. -/
def sl2RootNeg (x : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then x else 1),
    by simp [Matrix.det_fin_two]⟩

/-- Underlying matrix of `sl2RootNeg x`. -/
theorem sl2RootNeg_def (x : R) : (sl2RootNeg x : Matrix (Fin 2) (Fin 2) R) =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then x else 1) := rfl

/-- Matrix entries of `sl2RootNeg x`. -/
@[simp, grind =] theorem coe_sl2RootNeg_apply (x : R) (i j : Fin 2) :
    (sl2RootNeg x : Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then x else 1) := rfl

/-- `sl2RootPos 0` is the identity matrix in $\mathrm{SL}_2(R)$. -/
@[simp, grind =] theorem sl2RootPos_zero : sl2RootPos (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `sl2RootNeg 0` is the identity matrix in $\mathrm{SL}_2(R)$. -/
@[simp, grind =] theorem sl2RootNeg_zero : sl2RootNeg (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplication of upper unipotent root matrices adds their off-diagonal entries. -/
@[simp, grind =] theorem sl2RootPos_mul (x y : R) :
    sl2RootPos x * sl2RootPos y = sl2RootPos (x + y) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Multiplication of lower unipotent root matrices adds their off-diagonal entries. -/
@[simp, grind =] theorem sl2RootNeg_mul (x y : R) :
    sl2RootNeg x * sl2RootNeg y = sl2RootNeg (x + y) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The inverse of `sl2RootPos x` is `sl2RootPos (-x)`. -/
@[simp, grind =] theorem sl2RootPos_inv (x : R) : (sl2RootPos x)⁻¹ = sl2RootPos (-x) :=
  mul_eq_one_iff_inv_eq.mp (by rw [sl2RootPos_mul, add_neg_cancel, sl2RootPos_zero])

/-- The inverse of `sl2RootNeg x` is `sl2RootNeg (-x)`. -/
@[simp, grind =] theorem sl2RootNeg_inv (x : R) : (sl2RootNeg x)⁻¹ = sl2RootNeg (-x) :=
  mul_eq_one_iff_inv_eq.mp (by rw [sl2RootNeg_mul, add_neg_cancel, sl2RootNeg_zero])

/-- `sl2RootPos` is injective over any commutative ring `R`. -/
theorem sl2RootPos_injective : Function.Injective (sl2RootPos (R := R)) := fun _ _ h ↦ by
  simpa using congr_arg (fun g : SpecialLinearGroup (Fin 2) R ↦ g.1 0 1) h

/-- `sl2RootNeg` is injective over any commutative ring `R`. -/
theorem sl2RootNeg_injective : Function.Injective (sl2RootNeg (R := R)) := fun _ _ h ↦ by
  simpa using congr_arg (fun g : SpecialLinearGroup (Fin 2) R ↦ g.1 1 0) h

variable (R) in
/-- Additive root homomorphism `Multiplicative R →* SL₂(R)` sending `x` to `sl2RootPos x`. -/
def sl2RootPosHom : Multiplicative R →* SpecialLinearGroup (Fin 2) R where
  toFun x := sl2RootPos (Multiplicative.toAdd x)
  map_one' := sl2RootPos_zero
  map_mul' _ _ := (sl2RootPos_mul _ _).symm

variable (R) in
/-- Underlying function of the positive root homomorphism `sl2RootPosHom R`. -/
theorem sl2RootPosHom_def :
    ⇑(sl2RootPosHom R) = fun x : Multiplicative R ↦ sl2RootPos (Multiplicative.toAdd x) := rfl

/-- Evaluation of `sl2RootPosHom R` at `x : Multiplicative R`. -/
@[simp, grind =] theorem sl2RootPosHom_apply (x : Multiplicative R) :
    sl2RootPosHom R x = sl2RootPos (Multiplicative.toAdd x) := rfl

/-- The positive root homomorphism `sl2RootPosHom R` is injective. -/
theorem sl2RootPosHom_injective : Function.Injective (sl2RootPosHom R) :=
  sl2RootPos_injective.comp Multiplicative.toAdd.injective

variable (R) in
/-- Additive root homomorphism `Multiplicative R →* SL₂(R)` sending `x` to `sl2RootNeg x`. -/
def sl2RootNegHom : Multiplicative R →* SpecialLinearGroup (Fin 2) R where
  toFun x := sl2RootNeg (Multiplicative.toAdd x)
  map_one' := sl2RootNeg_zero
  map_mul' _ _ := (sl2RootNeg_mul _ _).symm

variable (R) in
/-- Underlying function of the negative root homomorphism `sl2RootNegHom R`. -/
theorem sl2RootNegHom_def :
    ⇑(sl2RootNegHom R) = fun x : Multiplicative R ↦ sl2RootNeg (Multiplicative.toAdd x) := rfl

/-- Evaluation of `sl2RootNegHom R` at `x : Multiplicative R`. -/
@[simp, grind =] theorem sl2RootNegHom_apply (x : Multiplicative R) :
    sl2RootNegHom R x = sl2RootNeg (Multiplicative.toAdd x) := rfl

/-- The negative root homomorphism `sl2RootNegHom R` is injective. -/
theorem sl2RootNegHom_injective : Function.Injective (sl2RootNegHom R) :=
  sl2RootNeg_injective.comp Multiplicative.toAdd.injective

/-- The explicit rank-one Chevalley--Steinberg commutator element
$\begin{pmatrix} 1 - x y & x y^2 \\ -x^2 y & 1 + x y + x^2 y^2 \end{pmatrix} \in
\mathrm{SL}_2(R)$. -/
def sl2CommMatrix (x y : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - x * y else x * y ^ 2)
      else (if j = 0 then -(x ^ 2 * y) else 1 + x * y + x ^ 2 * y ^ 2),
    by simp [Matrix.det_fin_two]; ring⟩

/-- Underlying matrix of `sl2CommMatrix x y`. -/
theorem sl2CommMatrix_def (x y : R) :
    (sl2CommMatrix x y : Matrix (Fin 2) (Fin 2) R) = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - x * y else x * y ^ 2)
      else (if j = 0 then -(x ^ 2 * y) else 1 + x * y + x ^ 2 * y ^ 2) := rfl

/-- Matrix entries of `sl2CommMatrix x y`. -/
@[simp, grind =] theorem coe_sl2CommMatrix_apply (x y : R) (i j : Fin 2) :
    (sl2CommMatrix x y : Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then (if j = 0 then 1 - x * y else x * y ^ 2)
      else (if j = 0 then -(x ^ 2 * y) else 1 + x * y + x ^ 2 * y ^ 2) := rfl

/-- `sl2CommMatrix 0 y` is the identity matrix in $\mathrm{SL}_2(R)$. -/
@[simp, grind =] theorem sl2CommMatrix_zero_left (y : R) : sl2CommMatrix 0 y = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `sl2CommMatrix x 0` is the identity matrix in $\mathrm{SL}_2(R)$. -/
@[simp, grind =] theorem sl2CommMatrix_zero_right (x : R) : sl2CommMatrix x 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Rank-one Chevalley--Steinberg commutator identity in $\mathrm{SL}_2(R)$:
`⁅sl2RootNeg x, sl2RootPos y⁆ = sl2CommMatrix x y`. -/
theorem commutator_sl2RootNeg_sl2RootPos (x y : R) :
    ⁅sl2RootNeg x, sl2RootPos y⁆ = sl2CommMatrix x y := by
  rw [commutatorElement_def, sl2RootNeg_inv, sl2RootPos_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end SL2Commutator

section AffineSL2Commutator
open scoped commutatorElement
variable {k : Type*} [CommRing k]

/-- Positive affine root element $u_{\alpha + m}(c) = U_+(c t^m)$ in $\mathrm{SL}_2(k((t)))$. -/
noncomputable def sl2AffineRootPos (m : ℤ) (c : k) : SpecialLinearGroup (Fin 2) (LaurentSeries k) :=
  sl2RootPos (HahnSeries.single m c)

/-- Definitional unfolding of `sl2AffineRootPos m c`. -/
theorem sl2AffineRootPos_def (m : ℤ) (c : k) :
    sl2AffineRootPos m c = sl2RootPos (HahnSeries.single m c) := rfl

/-- Negative affine root element $u_{-\alpha + m}(c) = U_-(c t^m)$ in $\mathrm{SL}_2(k((t)))$. -/
noncomputable def sl2AffineRootNeg (m : ℤ) (c : k) : SpecialLinearGroup (Fin 2) (LaurentSeries k) :=
  sl2RootNeg (HahnSeries.single m c)

/-- Definitional unfolding of `sl2AffineRootNeg m c`. -/
theorem sl2AffineRootNeg_def (m : ℤ) (c : k) :
    sl2AffineRootNeg m c = sl2RootNeg (HahnSeries.single m c) := rfl

/-- `sl2AffineRootPos m 0` is the identity matrix in $\mathrm{SL}_2(k((t)))$. -/
@[simp, grind =] theorem sl2AffineRootPos_zero (m : ℤ) : sl2AffineRootPos m (0 : k) = 1 := by
  simp [sl2AffineRootPos_def]

/-- `sl2AffineRootNeg m 0` is the identity matrix in $\mathrm{SL}_2(k((t)))$. -/
@[simp, grind =] theorem sl2AffineRootNeg_zero (m : ℤ) : sl2AffineRootNeg m (0 : k) = 1 := by
  simp [sl2AffineRootNeg_def]

/-- Multiplication of positive affine root elements of equal degree adds coefficients. -/
@[simp, grind =] theorem sl2AffineRootPos_mul (m : ℤ) (c₁ c₂ : k) :
    sl2AffineRootPos m c₁ * sl2AffineRootPos m c₂ = sl2AffineRootPos m (c₁ + c₂) := by
  simp [sl2AffineRootPos_def]

/-- Multiplication of negative affine root elements of equal degree adds coefficients. -/
@[simp, grind =] theorem sl2AffineRootNeg_mul (m : ℤ) (c₁ c₂ : k) :
    sl2AffineRootNeg m c₁ * sl2AffineRootNeg m c₂ = sl2AffineRootNeg m (c₁ + c₂) := by
  simp [sl2AffineRootNeg_def]

/-- The inverse of `sl2AffineRootPos m c` is `sl2AffineRootPos m (-c)`. -/
@[simp, grind =] theorem sl2AffineRootPos_inv (m : ℤ) (c : k) :
    (sl2AffineRootPos m c)⁻¹ = sl2AffineRootPos m (-c) := by simp [sl2AffineRootPos_def]

/-- The inverse of `sl2AffineRootNeg m c` is `sl2AffineRootNeg m (-c)`. -/
@[simp, grind =] theorem sl2AffineRootNeg_inv (m : ℤ) (c : k) :
    (sl2AffineRootNeg m c)⁻¹ = sl2AffineRootNeg m (-c) := by simp [sl2AffineRootNeg_def]

/-- `sl2AffineRootPos m` is injective for every degree `m : ℤ`. -/
theorem sl2AffineRootPos_injective (m : ℤ) : Function.Injective (sl2AffineRootPos (k := k) m) :=
  sl2RootPos_injective.comp (HahnSeries.single_injective m)

/-- `sl2AffineRootNeg m` is injective for every degree `m : ℤ`. -/
theorem sl2AffineRootNeg_injective (m : ℤ) : Function.Injective (sl2AffineRootNeg (k := k) m) :=
  sl2RootNeg_injective.comp (HahnSeries.single_injective m)

/-- Affine rank-one Chevalley--Steinberg commutator formula in $\mathrm{SL}_2(k((t)))$:
`⁅sl2AffineRootNeg m a, sl2AffineRootPos n b⁆ = sl2CommMatrix (a t^m) (b t^n)`. -/
theorem commutator_sl2AffineRootNeg_sl2AffineRootPos (m n : ℤ) (a b : k) :
    ⁅sl2AffineRootNeg m a, sl2AffineRootPos n b⁆ =
      sl2CommMatrix (HahnSeries.single m a) (HahnSeries.single n b) :=
  commutator_sl2RootNeg_sl2RootPos (HahnSeries.single m a) (HahnSeries.single n b)

/-- Integrality of the affine rank-one commutator: whenever $m + n \ge 0$, $m + 2 n \ge 0$, and
$2 m + n \ge 0$, every entry of `⁅sl2AffineRootNeg m a, sl2AffineRootPos n b⁆` belongs to
`HahnSeries.nonnegSubring ℤ k`. -/
theorem commutator_sl2AffineRootNeg_sl2AffineRootPos_mem_nonnegSubring {m n : ℤ}
    (hmn : 0 ≤ m + n) (hm2n : 0 ≤ m + 2 * n) (h2mn : 0 ≤ 2 * m + n) (a b : k) (i j : Fin 2) :
    ((⁅sl2AffineRootNeg m a, sl2AffineRootPos n b⁆ : SpecialLinearGroup (Fin 2) (LaurentSeries k)) :
        Matrix (Fin 2) (Fin 2) (LaurentSeries k)) i j ∈ HahnSeries.nonnegSubring ℤ k := by
  rw [commutator_sl2AffineRootNeg_sl2AffineRootPos, coe_sl2CommMatrix_apply]
  have hxy : HahnSeries.single m a * HahnSeries.single n b ∈ HahnSeries.nonnegSubring ℤ k := by
    rw [HahnSeries.single_mul_single]; exact HahnSeries.single_mem_nonnegSubring hmn (a * b)
  fin_cases i <;> fin_cases j
  · exact sub_mem (one_mem _) hxy
  · rw [sq, ← mul_assoc, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
    exact HahnSeries.single_mem_nonnegSubring (by omega) (a * b * b)
  · refine neg_mem ?_
    rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
    exact HahnSeries.single_mem_nonnegSubring (by omega) (a * a * b)
  · refine add_mem (add_mem (one_mem _) hxy) ?_
    rw [show (HahnSeries.single m a) ^ 2 * (HahnSeries.single n b) ^ 2 =
      (HahnSeries.single m a * HahnSeries.single n b) *
        (HahnSeries.single m a * HahnSeries.single n b) by ring]
    exact mul_mem hxy hxy
end AffineSL2Commutator

/-! ### Moy--Prasad periodic lattice chains and diagonal integrality over `LaurentSeries k` -/

section MoyPrasadLattice
variable {ι : Type*}

/-- Moy--Prasad ceiling exponent $\lceil r - \mathrm{wt}(i) \rceil \in \mathbb{Z}$ for a rational
weight profile `wt : ι → ℚ` and filtration level `r : ℚ`. -/
def moyPrasadExp (wt : ι → ℚ) (r : ℚ) (i : ι) : ℤ := Int.ceil (r - wt i)

/-- Definitional unfolding of `moyPrasadExp wt r i`. -/
theorem moyPrasadExp_def (wt : ι → ℚ) (r : ℚ) (i : ι) :
    moyPrasadExp wt r i = Int.ceil (r - wt i) := rfl

/-- Shifting the filtration level by `1` increases `moyPrasadExp` by `1`. -/
@[simp, grind =] theorem moyPrasadExp_add_one (wt : ι → ℚ) (r : ℚ) (i : ι) :
    moyPrasadExp wt (r + 1) i = moyPrasadExp wt r i + 1 := by
  rw [moyPrasadExp_def, moyPrasadExp_def,
    show r + 1 - wt i = (r - wt i) + (1 : ℤ) by ring, Int.ceil_add_intCast]

/-- Monotonicity of `moyPrasadExp` in the filtration parameter `r : ℚ`. -/
theorem moyPrasadExp_mono (wt : ι → ℚ) {r₁ r₂ : ℚ} (hr : r₁ ≤ r₂) (i : ι) :
    moyPrasadExp wt r₁ i ≤ moyPrasadExp wt r₂ i := Int.ceil_mono (sub_le_sub_right hr (wt i))

/-- For the zero weight profile, `moyPrasadExp 0 r i` equals `Int.ceil r`. -/
@[simp, grind =] theorem moyPrasadExp_zero_wt (r : ℚ) (i : ι) :
    moyPrasadExp (0 : ι → ℚ) r i = Int.ceil r := by simp [moyPrasadExp_def]

variable {k : Type*} [CommRing k]

private theorem single_mul_mem_nonnegSubring_of_le {a b : ℤ} (hab : a ≤ b) {x : LaurentSeries k}
    (hx : HahnSeries.single (-b) (1 : k) * x ∈ HahnSeries.nonnegSubring ℤ k) :
    HahnSeries.single (-a) (1 : k) * x ∈ HahnSeries.nonnegSubring ℤ k := by
  rw [show HahnSeries.single (-a) (1 : k) * x =
      HahnSeries.single (b - a) (1 : k) * (HahnSeries.single (-b) (1 : k) * x) by
    rw [← mul_assoc, HahnSeries.single_mul_single, one_mul, show b - a + -b = -a by omega]]
  exact mul_mem (HahnSeries.single_mem_nonnegSubring (sub_nonneg.mpr hab) (1 : k)) hx

variable (k) in
/-- Weight-graded Moy--Prasad lattice $L_{\mathrm{wt}, r} \subseteq k((t))^\iota$ over
`HahnSeries.nonnegSubring ℤ k`: $v \in L_{\mathrm{wt}, r}$ iff
$t^{-\lceil r - \mathrm{wt}(i) \rceil} v_i \in k[[t]]$ for every `i : ι`. -/
noncomputable def moyPrasadLattice (wt : ι → ℚ) (r : ℚ) :
    Submodule (HahnSeries.nonnegSubring ℤ k) (ι → LaurentSeries k) where
  carrier :=
    {v | ∀ i, HahnSeries.single (-moyPrasadExp wt r i) (1 : k) * v i ∈
      HahnSeries.nonnegSubring ℤ k}
  zero_mem' i := by simp
  add_mem' {v w} hv hw i := by
    change HahnSeries.single (-moyPrasadExp wt r i) (1 : k) * (v i + w i) ∈
      HahnSeries.nonnegSubring ℤ k
    rw [mul_add]; exact add_mem (hv i) (hw i)
  smul_mem' a {v} hv i := by
    change HahnSeries.single (-moyPrasadExp wt r i) (1 : k) * ((a : LaurentSeries k) * v i) ∈
      HahnSeries.nonnegSubring ℤ k
    rw [mul_left_comm]; exact mul_mem a.2 (hv i)

variable (k) in
/-- Underlying set of `moyPrasadLattice k wt r`. -/
theorem moyPrasadLattice_def (wt : ι → ℚ) (r : ℚ) :
    (moyPrasadLattice k wt r : Set (ι → LaurentSeries k)) =
      {v | ∀ i, HahnSeries.single (-moyPrasadExp wt r i) (1 : k) * v i ∈
        HahnSeries.nonnegSubring ℤ k} := rfl

/-- Membership characterization of `moyPrasadLattice k wt r`. -/
@[grind =] theorem mem_moyPrasadLattice_iff {wt : ι → ℚ} {r : ℚ} {v : ι → LaurentSeries k} :
    v ∈ moyPrasadLattice k wt r ↔
      ∀ i, HahnSeries.single (-moyPrasadExp wt r i) (1 : k) * v i ∈
        HahnSeries.nonnegSubring ℤ k := Iff.rfl

/-- Coefficient-vanishing characterization of `moyPrasadLattice`: `v ∈ moyPrasadLattice k wt r` iff
every coordinate `v i` vanishes below exponent `moyPrasadExp wt r i`. -/
theorem mem_moyPrasadLattice_iff_coeff_eq_zero {wt : ι → ℚ} {r : ℚ} {v : ι → LaurentSeries k} :
    v ∈ moyPrasadLattice k wt r ↔
      ∀ i (n : ℤ), n < moyPrasadExp wt r i → (v i).coeff n = 0 := by
  simp only [mem_moyPrasadLattice_iff, HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero,
    HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  exact ⟨fun h i n hn ↦ by simpa using h i (n - moyPrasadExp wt r i) (by omega),
    fun h i g hg ↦ h i (g + moyPrasadExp wt r i) (by omega)⟩

variable (k) in
/-- Antitonicity of the Moy--Prasad filtration: $r_1 \le r_2 \implies L_{\mathrm{wt}, r_2} \le
L_{\mathrm{wt}, r_1}$. -/
theorem moyPrasadLattice_antitone (wt : ι → ℚ) : Antitone (moyPrasadLattice k wt) :=
  fun _ _ hr _ hv i ↦ single_mul_mem_nonnegSubring_of_le (moyPrasadExp_mono wt hr i) (hv i)

variable (k) in
/-- $t$-shift periodicity of `moyPrasadLattice`: $v \in L_{\mathrm{wt}, r + 1}$ iff
$t^{-1} \cdot v \in L_{\mathrm{wt}, r}$. -/
theorem moyPrasadLattice_add_one (wt : ι → ℚ) (r : ℚ) (v : ι → LaurentSeries k) :
    v ∈ moyPrasadLattice k wt (r + 1) ↔
      HahnSeries.single (-1 : ℤ) (1 : k) • v ∈ moyPrasadLattice k wt r := by
  simp only [mem_moyPrasadLattice_iff, Pi.smul_apply, smul_eq_mul, moyPrasadExp_add_one]
  refine forall_congr' fun i ↦ ?_
  rw [← mul_assoc, HahnSeries.single_mul_single, one_mul,
    show -moyPrasadExp wt r i + -1 = -(moyPrasadExp wt r i + 1) by omega]

variable (k) in
/-- Forward $t$-shift periodicity of `moyPrasadLattice`: $t \cdot v \in L_{\mathrm{wt}, r + 1}$
iff $v \in L_{\mathrm{wt}, r}$. -/
theorem single_one_smul_mem_moyPrasadLattice_add_one (wt : ι → ℚ) (r : ℚ)
    (v : ι → LaurentSeries k) :
    HahnSeries.single (1 : ℤ) (1 : k) • v ∈ moyPrasadLattice k wt (r + 1) ↔
      v ∈ moyPrasadLattice k wt r := by
  rw [moyPrasadLattice_add_one]
  rw [show HahnSeries.single (-1 : ℤ) (1 : k) • (HahnSeries.single (1 : ℤ) (1 : k) • v) = v by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, HahnSeries.single_mul_single,
      neg_add_cancel, mul_one, HahnSeries.single_zero_one, one_mul]]

/-- Adapted basis vector $t^{\lceil r - \mathrm{wt}(i) \rceil} e_i$ belongs to
`moyPrasadLattice k wt r`. -/
theorem single_basis_mem_moyPrasadLattice [DecidableEq ι] (wt : ι → ℚ) (r : ℚ) (i : ι) :
    Pi.single i (HahnSeries.single (moyPrasadExp wt r i) (1 : k)) ∈
      moyPrasadLattice k wt r := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp [HahnSeries.single_mul_single]
  · simp [Pi.single_eq_of_ne hji]

section AutSubgroup

variable [Fintype ι] [DecidableEq ι]

variable (k) in
/-- Automorphism subgroup $\mathrm{Aut}(L_{\mathrm{wt}, \bullet}) \le \mathrm{GL}_\iota(k((t)))$
whose forward and inverse actions preserve `moyPrasadLattice k wt r` for all $r \in \mathbb{Q}$. -/
noncomputable def moyPrasadAutSubgroup (wt : ι → ℚ) :
    Subgroup (GeneralLinearGroup ι (LaurentSeries k)) where
  carrier :=
    {g : GeneralLinearGroup ι (LaurentSeries k) |
      (∀ r : ℚ, ∀ v ∈ moyPrasadLattice k wt r,
        (g : Matrix ι ι (LaurentSeries k)).mulVec v ∈ moyPrasadLattice k wt r) ∧
      (∀ r : ℚ, ∀ v ∈ moyPrasadLattice k wt r,
        (↑g⁻¹ : Matrix ι ι (LaurentSeries k)).mulVec v ∈ moyPrasadLattice k wt r)}
  mul_mem' {g h} hg hh :=
    ⟨fun r v hv ↦ by rw [Units.val_mul, ← Matrix.mulVec_mulVec]; exact hg.1 r _ (hh.1 r v hv),
      fun r v hv ↦ by
        rw [mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]; exact hh.2 r _ (hg.2 r v hv)⟩
  one_mem' := ⟨fun _ _ hv ↦ by simpa using hv, fun _ _ hv ↦ by simpa using hv⟩
  inv_mem' hg := ⟨hg.2, fun r v hv ↦ by simpa using hg.1 r v hv⟩

variable (k) in
/-- Underlying set of `moyPrasadAutSubgroup k wt`. -/
theorem moyPrasadAutSubgroup_def (wt : ι → ℚ) :
    (moyPrasadAutSubgroup k wt : Set (GeneralLinearGroup ι (LaurentSeries k))) =
      {g : GeneralLinearGroup ι (LaurentSeries k) |
        (∀ r : ℚ, ∀ v ∈ moyPrasadLattice k wt r,
          (g : Matrix ι ι (LaurentSeries k)).mulVec v ∈ moyPrasadLattice k wt r) ∧
        (∀ r : ℚ, ∀ v ∈ moyPrasadLattice k wt r,
          (↑g⁻¹ : Matrix ι ι (LaurentSeries k)).mulVec v ∈ moyPrasadLattice k wt r)} := rfl

/-- Membership characterization of `moyPrasadAutSubgroup k wt`. -/
@[grind =] theorem mem_moyPrasadAutSubgroup_iff {wt : ι → ℚ}
    {g : GeneralLinearGroup ι (LaurentSeries k)} :
    g ∈ moyPrasadAutSubgroup k wt ↔
      (∀ r : ℚ, ∀ v ∈ moyPrasadLattice k wt r,
        (g : Matrix ι ι (LaurentSeries k)).mulVec v ∈ moyPrasadLattice k wt r) ∧
      (∀ r : ℚ, ∀ v ∈ moyPrasadLattice k wt r,
        (↑g⁻¹ : Matrix ι ι (LaurentSeries k)).mulVec v ∈ moyPrasadLattice k wt r) := Iff.rfl

/-- Off-diagonal entry valuation bound for `moyPrasadAutSubgroup`: for every
$g \in \mathrm{Aut}(L_{\mathrm{wt}, \bullet})$, $r \in \mathbb{Q}$, and $i, j \in \iota$,
$t^{a_r(j) - a_r(i)} g_{i, j} \in k\llbracket t \rrbracket$ where $a_r(i)$ is
`moyPrasadExp wt r i`. -/
theorem entry_order_ge_of_mem_moyPrasadAutSubgroup {wt : ι → ℚ}
    {g : GeneralLinearGroup ι (LaurentSeries k)} (hg : g ∈ moyPrasadAutSubgroup k wt)
    (r : ℚ) (i j : ι) :
    HahnSeries.single (moyPrasadExp wt r j - moyPrasadExp wt r i) (1 : k) *
        (g : Matrix ι ι (LaurentSeries k)) i j ∈ HahnSeries.nonnegSubring ℤ k := by
  have hmem := hg.1 r _ (single_basis_mem_moyPrasadLattice (k := k) wt r j) i
  have hmulVec : ((g : Matrix ι ι (LaurentSeries k)).mulVec
      (Pi.single j (HahnSeries.single (moyPrasadExp wt r j) (1 : k)))) i =
      (g : Matrix ι ι (LaurentSeries k)) i j * HahnSeries.single (moyPrasadExp wt r j) (1 : k) := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmulVec, ← mul_assoc, mul_comm (HahnSeries.single (-moyPrasadExp wt r i) (1 : k)),
    mul_assoc, HahnSeries.single_mul_single, one_mul, mul_comm,
    show -moyPrasadExp wt r i + moyPrasadExp wt r j =
      moyPrasadExp wt r j - moyPrasadExp wt r i by omega] at hmem
  exact hmem

/-- Diagonal integrality of Moy--Prasad lattice-chain automorphisms: for every
$g \in \mathrm{Aut}(L_{\mathrm{wt}, \bullet})$ and $i \in \iota$, both $g_{i, i}$ and
$(g^{-1})_{i, i}$ belong to `HahnSeries.nonnegSubring ℤ k`. -/
theorem diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup {wt : ι → ℚ}
    {g : GeneralLinearGroup ι (LaurentSeries k)} (hg : g ∈ moyPrasadAutSubgroup k wt) (i : ι) :
    (g : Matrix ι ι (LaurentSeries k)) i i ∈ HahnSeries.nonnegSubring ℤ k ∧
      (↑g⁻¹ : Matrix ι ι (LaurentSeries k)) i i ∈ HahnSeries.nonnegSubring ℤ k := by
  have h₁ := entry_order_ge_of_mem_moyPrasadAutSubgroup hg 0 i i
  have h₂ := entry_order_ge_of_mem_moyPrasadAutSubgroup
    ((moyPrasadAutSubgroup k wt).inv_mem hg) 0 i i
  simp only [sub_self, HahnSeries.single_zero_one, one_mul] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Equal-weight entry integrality: if `wt i = wt j` and
$g \in \mathrm{Aut}(L_{\mathrm{wt}, \bullet})$, then $g_{i, j} \in k[[t]]$. -/
theorem entry_mem_nonnegSubring_of_wt_eq {wt : ι → ℚ}
    {g : GeneralLinearGroup ι (LaurentSeries k)} (hg : g ∈ moyPrasadAutSubgroup k wt)
    {i j : ι} (hij : wt i = wt j) :
    (g : Matrix ι ι (LaurentSeries k)) i j ∈ HahnSeries.nonnegSubring ℤ k := by
  have h := entry_order_ge_of_mem_moyPrasadAutSubgroup hg 0 i j
  have hexp : moyPrasadExp wt 0 j = moyPrasadExp wt 0 i := by simp [moyPrasadExp_def, hij]
  simpa [hexp] using h

end AutSubgroup

end MoyPrasadLattice

section MoyPrasadWitnesses

private noncomputable def diagLaurentShiftGL (k : Type*) [CommRing k] :
    GeneralLinearGroup (Fin 2) (LaurentSeries k) :=
  ⟨Matrix.of fun i j ↦
      if i = j then (if i = 0 then HahnSeries.single (-1 : ℤ) (1 : k)
        else HahnSeries.single (1 : ℤ) (1 : k)) else 0,
    Matrix.of fun i j ↦
      if i = j then (if i = 0 then HahnSeries.single (1 : ℤ) (1 : k)
        else HahnSeries.single (-1 : ℤ) (1 : k)) else 0,
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, HahnSeries.single_mul_single],
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, HahnSeries.single_mul_single]⟩

private theorem sl2RootPos_mulVec_mem_moyPrasadLattice_zero {k : Type*} [CommRing k]
    {x : LaurentSeries k} (hx : x ∈ HahnSeries.nonnegSubring ℤ k) (r : ℚ)
    {v : Fin 2 → LaurentSeries k} (hv : v ∈ moyPrasadLattice k (0 : Fin 2 → ℚ) r) :
    ((SpecialLinearGroup.toGL (sl2RootPos x) :
        Matrix (Fin 2) (Fin 2) (LaurentSeries k)).mulVec v) ∈
      moyPrasadLattice k (0 : Fin 2 → ℚ) r := fun i ↦ by
  let M : Matrix (Fin 2) (Fin 2) (LaurentSeries k) := SpecialLinearGroup.toGL (sl2RootPos x)
  fin_cases i
  · change HahnSeries.single (-moyPrasadExp (0 : Fin 2 → ℚ) r 0) (1 : k) * (M.mulVec v) 0 ∈
      HahnSeries.nonnegSubring ℤ k
    rw [show (M.mulVec v) 0 = v 0 + x * v 1 by
        simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two], mul_add, mul_left_comm]
    exact add_mem (hv 0) (mul_mem hx (by simpa [moyPrasadExp_zero_wt] using hv 1))
  · change HahnSeries.single (-moyPrasadExp (0 : Fin 2 → ℚ) r 1) (1 : k) * (M.mulVec v) 1 ∈
      HahnSeries.nonnegSubring ℤ k
    rw [show (M.mulVec v) 1 = v 1 by simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    exact hv 1

/-- Nontrivial positive witness for `moyPrasadAutSubgroup`: over any nontrivial commutative ring
`k`, $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(k((t)))$ is non-identity and
belongs to `moyPrasadAutSubgroup k (0 : Fin 2 → ℚ)`. -/
theorem exists_nontrivial_mem_moyPrasadAutSubgroup (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ g : GeneralLinearGroup (Fin 2) (LaurentSeries k),
      g ≠ 1 ∧ g ∈ moyPrasadAutSubgroup k (0 : Fin 2 → ℚ) := by
  let g : GeneralLinearGroup (Fin 2) (LaurentSeries k) :=
    SpecialLinearGroup.toGL (sl2RootPos (1 : LaurentSeries k))
  refine ⟨g, fun h ↦ ?_, ⟨fun r _ hv ↦ sl2RootPos_mulVec_mem_moyPrasadLattice_zero (one_mem _) r hv,
    fun r _ hv ↦ ?_⟩⟩
  · have h01 := congr_arg (fun m : GeneralLinearGroup (Fin 2) (LaurentSeries k) ↦
      (m : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 0 1) h
    simp [g] at h01
  · rw [show g⁻¹ = SpecialLinearGroup.toGL (sl2RootPos (-1 : LaurentSeries k)) by
      rw [← map_inv, sl2RootPos_inv]]
    exact sl2RootPos_mulVec_mem_moyPrasadLattice_zero (neg_mem (one_mem _)) r hv

/-- Sharpness witness for `diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup`: on `Fin 2` with
`wt = 0` over any nontrivial commutative ring `k`, $\mathrm{diag}(t^{-1}, t) \in
\mathrm{GL}_2(k((t)))$ fails `g ∈ moyPrasadAutSubgroup k 0` and has non-integral $(0, 0)$-entry
$t^{-1} \notin k[[t]]$. -/
theorem exists_diag_not_mem_moyPrasadAutSubgroup (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ g : GeneralLinearGroup (Fin 2) (LaurentSeries k),
      g ∉ moyPrasadAutSubgroup k (0 : Fin 2 → ℚ) ∧
        (g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 0 0 ∉ HahnSeries.nonnegSubring ℤ k := by
  have hnot : (diagLaurentShiftGL k : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 0 0 ∉
      HahnSeries.nonnegSubring ℤ k := by
    rw [show (diagLaurentShiftGL k : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 0 0 =
        HahnSeries.single (-1 : ℤ) (1 : k) by simp [diagLaurentShiftGL],
      HahnSeries.single_mem_nonnegSubring_iff one_ne_zero]
    omega
  exact ⟨diagLaurentShiftGL k,
    fun hmem ↦ hnot (diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup hmem 0).1, hnot⟩
end MoyPrasadWitnesses

/-! ### Matrix dynamic block-parabolic, opposite unipotent, and stabilizer big-cell pullback -/

section DynamicBigCellGL
open scoped Pointwise
variable {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι]

private theorem lineStabilizer_iff_blockTriangular (i₀ : ι) (M : Matrix ι ι A) :
    (∀ i, i ≠ i₀ → M i i₀ = 0) ↔ M.BlockTriangular (fun i ↦ if i = i₀ then (0 : ℤ) else 1) :=
  ⟨fun hM i j hij ↦ by
      by_cases hj : j = i₀
      · subst hj; by_cases hi : i = j
        · simp [hi] at hij
        · exact hM i hi
      · by_cases hi : i = i₀ <;> simp [hi, hj] at hij,
    fun hM i hi ↦ hM (by simp [hi])⟩

variable [Fintype ι]

private theorem gl_blockTriangular_inv {α : Type*} [LinearOrder α] {b : ι → α}
    {g : GeneralLinearGroup ι A} (hg : (g : Matrix ι ι A).BlockTriangular b) :
    (↑g⁻¹ : Matrix ι ι A).BlockTriangular b := by
  let _ : Invertible (g : Matrix ι ι A) := Units.invertible g
  rw [(Matrix.inv_eq_right_inv g.mul_inv).symm]
  exact Matrix.blockTriangular_inv_of_blockTriangular hg

variable (A) in
/-- Dynamic block-parabolic subgroup $P_{\mathrm{GL}_\iota}(\mathrm{deg})(A)$ of
$\mathrm{GL}_\iota(A)$ for `deg : ι → ℤ`, consisting of matrices with $g_{i, j} = 0$ whenever
$\mathrm{deg}(i) < \mathrm{deg}(j)$. -/
def posParabolicGL (deg : ι → ℤ) : Subgroup (GeneralLinearGroup ι A) where
  carrier := {g : GeneralLinearGroup ι A | ∀ i j, deg i < deg j → (g : Matrix ι ι A) i j = 0}
  one_mem' i j hij := by simp [Matrix.one_apply_ne (fun h : i = j ↦ hij.ne (congr_arg deg h))]
  mul_mem' {g h} hg hh := by
    exact fun _ _ hij ↦ ((show (g : Matrix ι ι A).BlockTriangular (fun i ↦ -deg i) from
        fun _ _ h' ↦ hg _ _ (neg_lt_neg_iff.mp h')).mul
      (fun _ _ h' ↦ hh _ _ (neg_lt_neg_iff.mp h'))) (neg_lt_neg_iff.mpr hij)
  inv_mem' {g} hg := by
    exact fun _ _ hij ↦ gl_blockTriangular_inv (b := fun i ↦ -deg i)
      (fun _ _ h' ↦ hg _ _ (neg_lt_neg_iff.mp h')) (neg_lt_neg_iff.mpr hij)

variable (A) in
/-- Underlying set of `posParabolicGL A deg`. -/
theorem posParabolicGL_def (deg : ι → ℤ) :
    (posParabolicGL A deg : Set (GeneralLinearGroup ι A)) =
      {g : GeneralLinearGroup ι A | ∀ i j, deg i < deg j → (g : Matrix ι ι A) i j = 0} := rfl

/-- Membership characterization of `posParabolicGL A deg`. -/
@[grind =] theorem mem_posParabolicGL_iff {deg : ι → ℤ} {g : GeneralLinearGroup ι A} :
    g ∈ posParabolicGL A deg ↔ ∀ i j, deg i < deg j → (g : Matrix ι ι A) i j = 0 := Iff.rfl

variable (A) in
/-- Opposite dynamic block-unipotent subgroup $U_{\mathrm{GL}_\iota}(-\mathrm{deg})(A)$ of
$\mathrm{GL}_\iota(A)$ for `deg : ι → ℤ`, consisting of matrices with $g_{i, j} = 0$ for
$\mathrm{deg}(j) < \mathrm{deg}(i)$ and identity blocks on each fiber
$\mathrm{deg}(i) = \mathrm{deg}(j)$. -/
def negUnipotentGL (deg : ι → ℤ) : Subgroup (GeneralLinearGroup ι A) where
  carrier :=
    {g : GeneralLinearGroup ι A |
      (∀ i j, deg j < deg i → (g : Matrix ι ι A) i j = 0) ∧
      (∀ i j, deg i = deg j → (g : Matrix ι ι A) i j = if i = j then 1 else 0)}
  one_mem' :=
    ⟨fun i j hij ↦ by simp [Matrix.one_apply_ne (fun h : i = j ↦ hij.ne (congr_arg deg h.symm))],
      fun _ _ _ ↦ by simp [Matrix.one_apply]⟩
  mul_mem' {g h} hg hh := by
    refine ⟨fun i j hij ↦ Matrix.BlockTriangular.mul hg.1 hh.1 hij, fun i j hij ↦ ?_⟩
    rw [Units.val_mul, Matrix.mul_apply]
    have hterm : ∀ m : ι, (g : Matrix ι ι A) i m * (h : Matrix ι ι A) m j =
        if m = i then (if i = j then 1 else 0) else 0 := fun m ↦ by
      rcases lt_trichotomy (deg m) (deg i) with hlt | heq | hgt
      · have hne : m ≠ i := fun h ↦ hlt.ne (congr_arg deg h); simp [hg.1 i m hlt, hne]
      · rw [hg.2 i m heq.symm, hh.2 m j (heq.trans hij)]
        by_cases hmi : m = i
        · subst hmi; simp
        · simp [hmi, Ne.symm hmi]
      · have hne : m ≠ i := fun h ↦ hgt.ne (congr_arg deg h.symm)
        simp [hh.1 m j (hij ▸ hgt), hne]
    simp [hterm]
  inv_mem' {g} hg := by
    have hinv_bt : (↑g⁻¹ : Matrix ι ι A).BlockTriangular deg := gl_blockTriangular_inv hg.1
    refine ⟨fun i j hij ↦ hinv_bt hij, fun i j hij ↦ ?_⟩
    have hprod : ((↑g⁻¹ : Matrix ι ι A) * (g : Matrix ι ι A)) i j = (1 : Matrix ι ι A) i j := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [Matrix.mul_apply] at hprod
    have hterm : ∀ m : ι, (↑g⁻¹ : Matrix ι ι A) i m * (g : Matrix ι ι A) m j =
        if m = j then (↑g⁻¹ : Matrix ι ι A) i j else 0 := fun m ↦ by
      rcases lt_trichotomy (deg m) (deg i) with hlt | heq | hgt
      · have hne : m ≠ j := fun h ↦ hlt.ne (hij ▸ congr_arg deg h); simp [hinv_bt hlt, hne]
      · rw [hg.2 m j (heq.trans hij)]
        by_cases hmj : m = j
        · subst hmj; simp
        · simp [hmj]
      · have hne : m ≠ j := fun h ↦ hgt.ne (hij ▸ congr_arg deg h.symm)
        simp [hg.1 m j (hij ▸ hgt), hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply] at hprod
    exact hprod

variable (A) in
/-- Underlying set of `negUnipotentGL A deg`. -/
theorem negUnipotentGL_def (deg : ι → ℤ) :
    (negUnipotentGL A deg : Set (GeneralLinearGroup ι A)) =
      {g : GeneralLinearGroup ι A |
        (∀ i j, deg j < deg i → (g : Matrix ι ι A) i j = 0) ∧
        (∀ i j, deg i = deg j → (g : Matrix ι ι A) i j = if i = j then 1 else 0)} := rfl

/-- Membership characterization of `negUnipotentGL A deg`. -/
@[grind =] theorem mem_negUnipotentGL_iff {deg : ι → ℤ} {g : GeneralLinearGroup ι A} :
    g ∈ negUnipotentGL A deg ↔
      (∀ i j, deg j < deg i → (g : Matrix ι ι A) i j = 0) ∧
      (∀ i j, deg i = deg j → (g : Matrix ι ι A) i j = if i = j then 1 else 0) := Iff.rfl

variable (A) in
/-- The dynamic big cell $\Omega_{\mathrm{GL}_\iota}(\mathrm{deg})(A) =
U_{\mathrm{GL}_\iota}(-\mathrm{deg})(A) \cdot P_{\mathrm{GL}_\iota}(\mathrm{deg})(A) \subseteq
\mathrm{GL}_\iota(A)$. -/
def dynamicBigCellGL (deg : ι → ℤ) : Set (GeneralLinearGroup ι A) :=
  (negUnipotentGL A deg : Set (GeneralLinearGroup ι A)) *
    (posParabolicGL A deg : Set (GeneralLinearGroup ι A))

variable (A) in
/-- Definitional unfolding of `dynamicBigCellGL A deg` as `U(-deg) * P(deg)`. -/
theorem dynamicBigCellGL_def (deg : ι → ℤ) :
    dynamicBigCellGL A deg =
      (negUnipotentGL A deg : Set (GeneralLinearGroup ι A)) *
        (posParabolicGL A deg : Set (GeneralLinearGroup ι A)) := rfl

/-- Membership characterization of `dynamicBigCellGL A deg`. -/
@[grind =] theorem mem_dynamicBigCellGL_iff {deg : ι → ℤ} {g : GeneralLinearGroup ι A} :
    g ∈ dynamicBigCellGL A deg ↔
      ∃ u ∈ negUnipotentGL A deg, ∃ p ∈ posParabolicGL A deg, u * p = g := Set.mem_mul

/-- The identity matrix belongs to `dynamicBigCellGL A deg`. -/
theorem one_mem_dynamicBigCellGL (deg : ι → ℤ) :
    (1 : GeneralLinearGroup ι A) ∈ dynamicBigCellGL A deg :=
  mem_dynamicBigCellGL_iff.mpr ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩

/-- Opposite dynamic unipotent and parabolic subgroups meet trivially:
$U_{\mathrm{GL}_\iota}(-\mathrm{deg})(A) \cap P_{\mathrm{GL}_\iota}(\mathrm{deg})(A) = \{1\}$. -/
theorem negUnipotentGL_inf_posParabolicGL_eq_bot (deg : ι → ℤ) :
    negUnipotentGL A deg ⊓ posParabolicGL A deg = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hu, hp⟩; rw [Subgroup.mem_bot]
  apply Units.ext; ext i j
  rcases lt_trichotomy (deg i) (deg j) with hlt | heq | hgt
  · rw [hp i j hlt, Units.val_one, Matrix.one_apply_ne (fun h : i = j ↦ hlt.ne (congr_arg deg h))]
  · rw [hu.2 i j heq, Units.val_one, Matrix.one_apply]
  · rw [hu.1 i j hgt, Units.val_one,
      Matrix.one_apply_ne (fun h : i = j ↦ hgt.ne (congr_arg deg h.symm))]

/-- Big-cell multiplication $(u, p) \mapsto u p$ on
`negUnipotentGL A deg × posParabolicGL A deg` is injective. -/
theorem dynamicBigCellGL_mul_injective (deg : ι → ℤ) :
    Function.Injective (fun up : negUnipotentGL A deg × posParabolicGL A deg ↦
      (up.1 : GeneralLinearGroup ι A) * up.2) := by
  rintro ⟨⟨u₁, hu₁⟩, ⟨p₁, hp₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨p₂, hp₂⟩⟩ hmul
  dsimp only at hmul
  have heq : u₂⁻¹ * u₁ = p₂ * p₁⁻¹ := by
    calc u₂⁻¹ * u₁ = u₂⁻¹ * (u₁ * p₁) * p₁⁻¹ := by group
      _ = u₂⁻¹ * (u₂ * p₂) * p₁⁻¹ := by rw [hmul]
      _ = p₂ * p₁⁻¹ := by group
  have hmem : u₂⁻¹ * u₁ ∈ negUnipotentGL A deg ⊓ posParabolicGL A deg :=
    ⟨(negUnipotentGL A deg).mul_mem ((negUnipotentGL A deg).inv_mem hu₂) hu₁,
      heq ▸ (posParabolicGL A deg).mul_mem hp₂ ((posParabolicGL A deg).inv_mem hp₁)⟩
  rw [negUnipotentGL_inf_posParabolicGL_eq_bot, Subgroup.mem_bot] at hmem
  have hu : u₁ = u₂ := (inv_mul_eq_one.mp hmem).symm
  subst hu; exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))

/-- Every element of `negUnipotentGL A deg` has determinant `1`. -/
theorem det_eq_one_of_mem_negUnipotentGL {deg : ι → ℤ} {u : GeneralLinearGroup ι A}
    (hu : u ∈ negUnipotentGL A deg) : (u : Matrix ι ι A).det = 1 := by
  rw [(show (u : Matrix ι ι A).BlockTriangular deg from fun _ _ hij ↦ hu.1 _ _ hij).det]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  rw [show (u : Matrix ι ι A).toSquareBlock deg a = 1 by
    ext i j
    change (u : Matrix ι ι A) i.1 j.1 = (1 : Matrix {x // deg x = a} {x // deg x = a} A) i j
    rw [hu.2 i.1 j.1 (i.2.trans j.2.symm), Matrix.one_apply]; simp [Subtype.ext_iff]]
  exact Matrix.det_one

/-- Determinant invariance under left multiplication by `negUnipotentGL A deg`. -/
theorem det_eq_of_mem_negUnipotentGL_mul {deg : ι → ℤ} {g u p : GeneralLinearGroup ι A}
    (hu : u ∈ negUnipotentGL A deg) (hg : g = u * p) :
    (g : Matrix ι ι A).det = (p : Matrix ι ι A).det := by
  rw [hg, Units.val_mul, Matrix.det_mul, det_eq_one_of_mem_negUnipotentGL hu, one_mul]

/-- Determinant invariance along big-cell factorizations $g = u p$ with $u$ unipotent and $p$
parabolic. -/
theorem det_posParabolic_eq_of_mul {deg : ι → ℤ} {g : GeneralLinearGroup ι A}
    {u : negUnipotentGL A deg} {p : posParabolicGL A deg}
    (hg : g = (u : GeneralLinearGroup ι A) * p) :
    (g : Matrix ι ι A).det = ((p : GeneralLinearGroup ι A) : Matrix ι ι A).det :=
  det_eq_of_mem_negUnipotentGL_mul u.2 hg

/-- Block-diagonal determinant product formula for elements of `posParabolicGL A deg`. -/
theorem det_posParabolicGL {deg : ι → ℤ} {p : GeneralLinearGroup ι A}
    (hp : p ∈ posParabolicGL A deg) :
    (p : Matrix ι ι A).det = ∏ a ∈ Finset.univ.image (fun i ↦ -deg i),
      ((p : Matrix ι ι A).toSquareBlock (fun i ↦ -deg i) a).det :=
  (show (p : Matrix ι ι A).BlockTriangular (fun i ↦ -deg i) from
    fun _ _ hij ↦ hp _ _ (neg_lt_neg_iff.mp hij)).det

variable (A) in
/-- Line stabilizer subgroup in $\mathrm{GL}_\iota(A)$ preserving the coordinate line spanned by
$e_{i_0}$, consisting of invertible matrices with $g_{i, i_0} = 0$ for all $i \ne i_0$. -/
def lineStabilizerGL (i₀ : ι) : Subgroup (GeneralLinearGroup ι A) where
  carrier := {g : GeneralLinearGroup ι A | ∀ i, i ≠ i₀ → (g : Matrix ι ι A) i i₀ = 0}
  one_mem' i hi := by simp [Matrix.one_apply_ne hi]
  mul_mem' {g h} hg hh := by
    exact (lineStabilizer_iff_blockTriangular i₀ _).mpr
      (((lineStabilizer_iff_blockTriangular i₀ _).mp hg).mul
        ((lineStabilizer_iff_blockTriangular i₀ _).mp hh))
  inv_mem' {g} hg := by
    exact (lineStabilizer_iff_blockTriangular i₀ _).mpr
      (gl_blockTriangular_inv ((lineStabilizer_iff_blockTriangular i₀ _).mp hg))

variable (A) in
/-- Underlying set of `lineStabilizerGL A i₀`. -/
theorem lineStabilizerGL_def (i₀ : ι) :
    (lineStabilizerGL A i₀ : Set (GeneralLinearGroup ι A)) =
      {g : GeneralLinearGroup ι A | ∀ i, i ≠ i₀ → (g : Matrix ι ι A) i i₀ = 0} := rfl

/-- Membership characterization of `lineStabilizerGL A i₀`. -/
@[grind =] theorem mem_lineStabilizerGL_iff {i₀ : ι} {g : GeneralLinearGroup ι A} :
    g ∈ lineStabilizerGL A i₀ ↔ ∀ i, i ≠ i₀ → (g : Matrix ι ι A) i i₀ = 0 := Iff.rfl

/-- If `i₀` is the unique index of strictly maximal degree under `deg`, then the dynamic parabolic
subgroup `posParabolicGL A deg` stabilizes the coordinate line spanned by $e_{i_0}$. -/
theorem posParabolicGL_le_lineStabilizerGL {deg : ι → ℤ} {i₀ : ι}
    (hdeg : ∀ i, i ≠ i₀ → deg i < deg i₀) : posParabolicGL A deg ≤ lineStabilizerGL A i₀ :=
  fun _ hg i hi ↦ hg i i₀ (hdeg i hi)

/-- Dedekind modular big-cell pullback: for any subgroup $H \le \mathrm{GL}_\iota(A)$ containing
$P_{\mathrm{GL}_\iota}(\mathrm{deg})(A)$,
$H \cap \Omega_{\mathrm{GL}_\iota}(\mathrm{deg})(A) =
(H \cap U_{\mathrm{GL}_\iota}(-\mathrm{deg})(A)) \cdot
(H \cap P_{\mathrm{GL}_\iota}(\mathrm{deg})(A))$. -/
theorem subgroup_inter_dynamicBigCellGL {deg : ι → ℤ} (H : Subgroup (GeneralLinearGroup ι A))
    (hP : posParabolicGL A deg ≤ H) :
    (H : Set (GeneralLinearGroup ι A)) ∩ dynamicBigCellGL A deg =
      ((H ⊓ negUnipotentGL A deg : Subgroup _) : Set (GeneralLinearGroup ι A)) *
        ((H ⊓ posParabolicGL A deg : Subgroup _) : Set (GeneralLinearGroup ι A)) := by
  ext g
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_dynamicBigCellGL_iff, Set.mem_mul,
    Subgroup.mem_inf]
  exact ⟨fun ⟨hgH, u, huU, p, hpP, hup⟩ ↦
      ⟨u, ⟨by simpa [← hup] using mul_mem hgH (inv_mem (hP hpP)), huU⟩, p, ⟨hP hpP, hpP⟩, hup⟩,
    fun ⟨u, ⟨huH, huU⟩, p, ⟨hpH, hpP⟩, hup⟩ ↦ ⟨hup ▸ mul_mem huH hpH, u, huU, p, hpP, hup⟩⟩

/-- Line-stabilizer big-cell pullback: if `i₀` is the unique index of strictly maximal degree under
`deg`, then intersecting `dynamicBigCellGL A deg` with `lineStabilizerGL A i₀` factors across
`negUnipotentGL A deg` and `posParabolicGL A deg`. -/
theorem lineStabilizerGL_inter_dynamicBigCellGL {deg : ι → ℤ} {i₀ : ι}
    (hdeg : ∀ i, i ≠ i₀ → deg i < deg i₀) :
    (lineStabilizerGL A i₀ : Set (GeneralLinearGroup ι A)) ∩ dynamicBigCellGL A deg =
      ((lineStabilizerGL A i₀ ⊓ negUnipotentGL A deg : Subgroup _) : Set (GeneralLinearGroup ι A)) *
        ((lineStabilizerGL A i₀ ⊓ posParabolicGL A deg : Subgroup _) :
          Set (GeneralLinearGroup ι A)) :=
  subgroup_inter_dynamicBigCellGL (lineStabilizerGL A i₀) (posParabolicGL_le_lineStabilizerGL hdeg)

/-- Specialization of `subgroup_inter_dynamicBigCellGL` to loop groups over `LaurentSeries k`. -/
theorem subgroup_inter_dynamicBigCellGL_laurentSeries {k : Type*} [CommRing k] {deg : ι → ℤ}
    (H : Subgroup (GeneralLinearGroup ι (LaurentSeries k)))
    (hP : posParabolicGL (LaurentSeries k) deg ≤ H) :
    (H : Set (GeneralLinearGroup ι (LaurentSeries k))) ∩ dynamicBigCellGL (LaurentSeries k) deg =
      ((H ⊓ negUnipotentGL (LaurentSeries k) deg : Subgroup _) : Set _) *
        ((H ⊓ posParabolicGL (LaurentSeries k) deg : Subgroup _) : Set _) :=
  subgroup_inter_dynamicBigCellGL H hP

/-- Specialization of `lineStabilizerGL_inter_dynamicBigCellGL` to `LaurentSeries k`. -/
theorem lineStabilizerGL_inter_dynamicBigCellGL_laurentSeries {k : Type*} [CommRing k]
    {deg : ι → ℤ} {i₀ : ι} (hdeg : ∀ i, i ≠ i₀ → deg i < deg i₀) :
    (lineStabilizerGL (LaurentSeries k) i₀ : Set (GeneralLinearGroup ι (LaurentSeries k))) ∩
        dynamicBigCellGL (LaurentSeries k) deg =
      ((lineStabilizerGL (LaurentSeries k) i₀ ⊓ negUnipotentGL (LaurentSeries k) deg : Subgroup _) :
          Set _) *
        ((lineStabilizerGL (LaurentSeries k) i₀ ⊓ posParabolicGL (LaurentSeries k) deg :
          Subgroup _) : Set _) :=
  lineStabilizerGL_inter_dynamicBigCellGL hdeg
end DynamicBigCellGL

section DynamicBigCellWitnesses

private def swapFin2GL (A : Type*) [CommRing A] : GeneralLinearGroup (Fin 2) A :=
  ⟨Matrix.of fun i j ↦ if i = j then 0 else 1, Matrix.of fun i j ↦ if i = j then 0 else 1,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem swapFin2GL_not_mem_dynamicBigCellGL (A : Type*) [CommRing A] [Nontrivial A] :
    swapFin2GL A ∉ dynamicBigCellGL A (fun i : Fin 2 ↦ (i : ℤ)) := fun hmem ↦ by
  rcases mem_dynamicBigCellGL_iff.mp hmem with ⟨u, hu, p, hp, hmul⟩
  have h11 := congr_arg
    (fun g : GeneralLinearGroup (Fin 2) A ↦ (g : Matrix (Fin 2) (Fin 2) A) 1 1) hmul.symm
  have h01 := congr_arg
    (fun g : GeneralLinearGroup (Fin 2) A ↦ (g : Matrix (Fin 2) (Fin 2) A) 0 1) hmul.symm
  have hu10 : (u : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 := hu.1 1 0 (by decide)
  have hu00 : (u : Matrix (Fin 2) (Fin 2) A) 0 0 = 1 := by simpa using hu.2 0 0 rfl
  have hu11 : (u : Matrix (Fin 2) (Fin 2) A) 1 1 = 1 := by simpa using hu.2 1 1 rfl
  have hp01 : (p : Matrix (Fin 2) (Fin 2) A) 0 1 = 0 := hp 0 1 (by decide)
  have hp11 : (p : Matrix (Fin 2) (Fin 2) A) 1 1 = 0 := by
    simpa [swapFin2GL, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hu10, hu11] using h11.symm
  simp [swapFin2GL, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hu00, hp01, hp11] at h01

private theorem exists_dynamicBigCellGL_witness_aux (A : Type*) [CommRing A] [Nontrivial A] :
    ∃ u p w : GeneralLinearGroup (Fin 2) A, u ≠ 1 ∧ p ≠ 1 ∧
      u ∈ negUnipotentGL A (fun i : Fin 2 ↦ (i : ℤ)) ∧
      p ∈ posParabolicGL A (fun i : Fin 2 ↦ (i : ℤ)) ∧
      u * p ∈ dynamicBigCellGL A (fun i : Fin 2 ↦ (i : ℤ)) ∧
      w ∉ dynamicBigCellGL A (fun i : Fin 2 ↦ (i : ℤ)) := by
  let u : GeneralLinearGroup (Fin 2) A := SpecialLinearGroup.toGL (sl2RootPos (1 : A))
  let p : GeneralLinearGroup (Fin 2) A := SpecialLinearGroup.toGL (sl2RootNeg (1 : A))
  have hu : u ∈ negUnipotentGL A (fun i : Fin 2 ↦ (i : ℤ)) :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]⟩
  have hp : p ∈ posParabolicGL A (fun i : Fin 2 ↦ (i : ℤ)) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  refine ⟨u, p, swapFin2GL A, fun h ↦ ?_, fun h ↦ ?_, hu, hp,
    mem_dynamicBigCellGL_iff.mpr ⟨u, hu, p, hp, rfl⟩, swapFin2GL_not_mem_dynamicBigCellGL A⟩
  · have h01 := congr_arg
      (fun g : GeneralLinearGroup (Fin 2) A ↦ (g : Matrix (Fin 2) (Fin 2) A) 0 1) h
    simp [u] at h01
  · have h10 := congr_arg
      (fun g : GeneralLinearGroup (Fin 2) A ↦ (g : Matrix (Fin 2) (Fin 2) A) 1 0) h
    simp [p] at h10

/-- Concrete witness on $\mathrm{GL}_2(\mathbb{Q})$ with $\mathrm{deg}(i) = i$: nontrivial elements
of `negUnipotentGL` and `posParabolicGL` in `dynamicBigCellGL`, plus a swap outside it. -/
theorem exists_dynamicBigCellGL_witness_rat :
    ∃ u p w : GeneralLinearGroup (Fin 2) ℚ, u ≠ 1 ∧ p ≠ 1 ∧
      u ∈ negUnipotentGL ℚ (fun i : Fin 2 ↦ (i : ℤ)) ∧
      p ∈ posParabolicGL ℚ (fun i : Fin 2 ↦ (i : ℤ)) ∧
      u * p ∈ dynamicBigCellGL ℚ (fun i : Fin 2 ↦ (i : ℤ)) ∧
      w ∉ dynamicBigCellGL ℚ (fun i : Fin 2 ↦ (i : ℤ)) :=
  exists_dynamicBigCellGL_witness_aux ℚ

/-- Concrete witness on $\mathrm{GL}_2(\mathbb{Q}((t)))$ with $\mathrm{deg}(i) = i$: nontrivial
elements of `negUnipotentGL` and `posParabolicGL` in `dynamicBigCellGL`, plus a swap outside it. -/
theorem exists_dynamicBigCellGL_witness_laurentSeries_rat :
    ∃ u p w : GeneralLinearGroup (Fin 2) (LaurentSeries ℚ), u ≠ 1 ∧ p ≠ 1 ∧
      u ∈ negUnipotentGL (LaurentSeries ℚ) (fun i : Fin 2 ↦ (i : ℤ)) ∧
      p ∈ posParabolicGL (LaurentSeries ℚ) (fun i : Fin 2 ↦ (i : ℤ)) ∧
      u * p ∈ dynamicBigCellGL (LaurentSeries ℚ) (fun i : Fin 2 ↦ (i : ℤ)) ∧
      w ∉ dynamicBigCellGL (LaurentSeries ℚ) (fun i : Fin 2 ↦ (i : ℤ)) :=
  exists_dynamicBigCellGL_witness_aux (LaurentSeries ℚ)
end DynamicBigCellWitnesses

end AlgebraicGeometry.Parahoric
