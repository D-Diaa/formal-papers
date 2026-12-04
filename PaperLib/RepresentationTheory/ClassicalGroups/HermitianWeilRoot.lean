module

public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.WittChain
public import TauCeti.LinearAlgebra.QuadraticForm.Real
public import TauCeti.NumberTheory.HilbertSymbol.Archimedean
public import TauCeti.NumberTheory.HilbertSymbol.Henselian
public import TauCeti.NumberTheory.LocalField.Henselian
public import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula

/-!
# Exact Eighth-Root Weil Factor Identities and Global Reciprocity for Hermitian Forms
Eighth-root Weil homomorphisms, Hermitian orthogonal diagonalization, restriction-of-scalars trace
quadratic forms, local Weil factors via Witt's chain theorem, Perrin's Hermitian Weil factorization,
Archimedean and odd-prime $p$-adic realizations, and global reciprocity over number fields.
* G. Lion, M. Vergne, *The Weil Representation, Maslov Index and Theta Series*, Birkhäuser (1980).
* P. Perrin, *Représentations de Schrödinger, indice de Maslov et groupe métaplectique* (1981).
-/

@[expose] public section

namespace RepresentationTheory.ClassicalGroups.HermitianWeilRoot

open scoped Matrix BigOperators QuadraticAlgebra
/-! ### 1. Eighth Roots of Unity and the Weil Eighth-Root Homomorphism -/
/-- The canonical primitive eighth root of unity $\zeta_8 = \exp(\pi i / 4) \in \mathbb{C}$. -/
noncomputable def zetaEight : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)
/-- Algebraic radical formula $\zeta_8 = (1 + i) / \sqrt{2}$. -/
theorem zetaEight_eq_one_add_I_div_sqrt_two : zetaEight = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / (Real.sqrt 2 : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, div_eq_div_iff (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))]
    exact_mod_cast (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)).trans (one_mul 2).symm
  rw [zetaEight, Complex.exp_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_four, ←
    Complex.ofReal_sin, Real.sin_pi_div_four, hhalf]
  ring
/-- Squaring $\zeta_8$ yields the imaginary unit $i$. -/
@[scoped simp] theorem zetaEight_sq : zetaEight ^ 2 = Complex.I := by
  rw [zetaEight_eq_one_add_I_div_sqrt_two, div_pow, show (1 + Complex.I) ^ 2 = 2 * Complex.I by
    rw [add_sq, Complex.I_sq]
    ring, show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by positivity)]
  ring
/-- The fourth power of $\zeta_8$ equals $-1$. -/
@[scoped simp] theorem zetaEight_pow_four : zetaEight ^ 4 = -1 := by
  rw [show zetaEight ^ 4 = (zetaEight ^ 2) ^ 2 by ring, zetaEight_sq, Complex.I_sq]
private theorem zetaEight_pow_six : zetaEight ^ 6 = -Complex.I := by
  rw [show zetaEight ^ 6 = zetaEight ^ 4 * zetaEight ^ 2 by ring, zetaEight_pow_four, zetaEight_sq,
    neg_one_mul]
/-- The eighth power of $\zeta_8$ equals $1$. -/
@[scoped simp] theorem zetaEight_pow_eight : zetaEight ^ 8 = 1 := by
  rw [show zetaEight ^ 8 = (zetaEight ^ 4) ^ 2 by ring, zetaEight_pow_four, neg_one_sq]
private theorem zetaEight_ne_zero : zetaEight ≠ 0 := fun h ↦ one_ne_zero
    (zetaEight_pow_eight.symm.trans (by simp [h]))
/-- The complex norm of $\zeta_8$ equals $1$. -/
@[scoped simp] theorem norm_zetaEight : ‖zetaEight‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi /
    4)
private theorem star_zetaEight : star zetaEight = zetaEight⁻¹ := by
  rw [zetaEight, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.exp_neg]
/-- Evaluates $\zeta_8^k \in \mathbb{C}$ on a residue class $k \in \mathrm{ZMod}\ 8$. -/
noncomputable def weilEighthRootMod (k : ZMod 8) : ℂ := zetaEight ^ k.val
private theorem weilEighthRootMod_zero : weilEighthRootMod 0 = 1 := by simp [weilEighthRootMod]
/-- At residue $2 \in \mathrm{ZMod}\ 8$, `weilEighthRootMod` evaluates to $i$. -/
@[scoped simp] theorem weilEighthRootMod_two : weilEighthRootMod 2 = Complex.I := zetaEight_sq
/-- At residue $4 \in \mathrm{ZMod}\ 8$, `weilEighthRootMod` evaluates to $-1$. -/
@[scoped simp] theorem weilEighthRootMod_four : weilEighthRootMod 4 = -1 := zetaEight_pow_four
/-- Addition in `ZMod 8` maps to multiplication under `weilEighthRootMod`. -/
theorem weilEighthRoot_add (a b : ZMod 8) : weilEighthRootMod (a + b) = weilEighthRootMod a *
    weilEighthRootMod b := by
  rw [weilEighthRootMod, weilEighthRootMod, weilEighthRootMod, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 8, pow_add, pow_mul, zetaEight_pow_eight,
    one_pow, one_mul]
private theorem weilEighthRootMod_pow_eight (a : ZMod 8) : weilEighthRootMod a ^ 8 = 1 := by
  rw [weilEighthRootMod, ← pow_mul, mul_comm, pow_mul, zetaEight_pow_eight, one_pow]
/-- Negation in `ZMod 8` corresponds to complex conjugation on `weilEighthRootMod`. -/
theorem weilEighthRootMod_neg (a : ZMod 8) : weilEighthRootMod (-a) = star (weilEighthRootMod a) :=
    by
  rw [show star (weilEighthRootMod a) = (weilEighthRootMod a)⁻¹ by
    rw [weilEighthRootMod, Complex.star_def, map_pow, ← Complex.star_def, star_zetaEight, inv_pow]]
  exact eq_inv_of_mul_eq_one_right (by rw [← weilEighthRoot_add, add_neg_cancel,
    weilEighthRootMod_zero])
private theorem zetaEight_pow_eq_one_iff_dvd {d : ℕ} (hd : d < 8) : zetaEight ^ d = 1 ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, pow_zero]⟩
  have h4 : (-1 : ℂ) ^ d = 1 := zetaEight_pow_four ▸ (pow_right_comm zetaEight 4 d).trans (by rw [h,
    one_pow])
  have h2 : Complex.I ^ d = 1 := zetaEight_sq ▸ (pow_right_comm zetaEight 2 d).trans (by rw [h,
    one_pow])
  interval_cases d
  exacts [rfl, by norm_num at h4, by norm_num [Complex.I_sq] at h2, by norm_num at h4,
    absurd (zetaEight_pow_four.symm.trans h) (by norm_num), by norm_num at h4,
    absurd (congrArg Complex.im (zetaEight_pow_six.symm.trans h)) (by simp), by norm_num at h4]
/-- The map `weilEighthRootMod : ZMod 8 → ℂ` is injective. -/
theorem weilEighthRootMod_injective : Function.Injective weilEighthRootMod := fun a b hab ↦ by
  have hdiff : weilEighthRootMod (a - b) = 1 := by
    rw [sub_eq_add_neg, weilEighthRoot_add, hab, ← weilEighthRoot_add, add_neg_cancel,
      weilEighthRootMod_zero]
  exact sub_eq_zero.mp ((ZMod.val_eq_zero (a - b)).mp ((zetaEight_pow_eq_one_iff_dvd (ZMod.val_lt (a
    - b))).mp hdiff))
/-- Weil eighth-root group homomorphism from `Multiplicative (ZMod 8)` into `ℂˣ`. -/
noncomputable def weilEighthRoot : Multiplicative (ZMod 8) →* ℂˣ :=
  ⟨⟨fun x ↦ ⟨weilEighthRootMod (Multiplicative.toAdd x),
      weilEighthRootMod (-Multiplicative.toAdd x),
      by rw [← weilEighthRoot_add, add_neg_cancel, weilEighthRootMod_zero],
      by rw [← weilEighthRoot_add, neg_add_cancel, weilEighthRootMod_zero]⟩,
    Units.ext (by simp [weilEighthRootMod_zero])⟩,
   fun x y ↦ Units.ext (weilEighthRoot_add (Multiplicative.toAdd x) (Multiplicative.toAdd y))⟩
/-- Underlying complex value of `weilEighthRoot`. -/
@[scoped simp] theorem coe_weilEighthRoot (x : Multiplicative (ZMod 8)) : (weilEighthRoot x : ℂ) =
    weilEighthRootMod (Multiplicative.toAdd x) := rfl
/-- The homomorphism `weilEighthRoot : Multiplicative (ZMod 8) →* ℂˣ` is injective. -/
theorem weilEighthRoot_injective : Function.Injective weilEighthRoot := fun _ _ hxy ↦
    Multiplicative.toAdd.injective (weilEighthRootMod_injective (congrArg Units.val hxy))
/-! ### 2. Nondegenerate Hermitian Forms, Orthogonal Diagonalization, and Trace Quadratic Forms -/
private theorem re_sum_finset {ι F : Type*} [AddCommMonoid F] {a b : F} (s : Finset ι)
    (f : ι → QuadraticAlgebra F a b) : (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re :=
  map_sum ({ toFun := QuadraticAlgebra.re, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    QuadraticAlgebra F a b →+ F) f s
/-- Explicit $m$-dimensional Gram representation over `QuadraticAlgebra F radicand 0`. -/
structure HermitianGramForm (m : ℕ) (F : Type*) where
  /-- Quadratic extension parameter $a \in F$ defining $E = F(\sqrt{a})$. -/
  radicand : F
  /-- Rational real-part $m \times m$ component matrix over $F$. -/
  reMat : Matrix (Fin m) (Fin m) F
  /-- Rational $\omega$-imaginary $m \times m$ component matrix over $F$. -/
  imMat : Matrix (Fin m) (Fin m) F
/-- Assembled $m \times m$ matrix over `QuadraticAlgebra F V.radicand 0`. -/
def HermitianGramForm.gramMatrix {m : ℕ} {F : Type*} [Zero F] (V : HermitianGramForm m F) : Matrix
    (Fin m) (Fin m) (QuadraticAlgebra F V.radicand 0) := fun i j ↦ ⟨V.reMat i j, V.imMat i j⟩
/-- Componentwise characterization of conjugate symmetry `V.gramMatrix.IsHermitian`. -/
theorem isHermitian_gramMatrix_iff {m : ℕ} {F : Type*} [CommRing F] (V : HermitianGramForm m F) :
    V.gramMatrix.IsHermitian ↔ V.reMat.IsSymm ∧ V.imMatᵀ = -V.imMat := by
  refine ⟨fun h ↦ ⟨Matrix.IsSymm.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩, fun ⟨hre, him⟩ ↦
    Matrix.IsHermitian.ext fun i j ↦ QuadraticAlgebra.ext ?_ ?_⟩
  · simpa [HermitianGramForm.gramMatrix] using congrArg QuadraticAlgebra.re (h.apply i j)
  · exact neg_eq_iff_eq_neg.mp
      (by simpa [HermitianGramForm.gramMatrix] using congrArg QuadraticAlgebra.im (h.apply i j))
  · simpa [HermitianGramForm.gramMatrix] using hre.apply i j
  · exact neg_eq_iff_eq_neg.mpr
      (by simpa [HermitianGramForm.gramMatrix] using congrFun (congrFun him i) j)
/-- Nondegenerate Hermitian Gram predicate: $a \ne 0$, $H^H = H$, and `IsUnit H.det`. -/
def IsNondegenerateHermitianForm {m : ℕ} {F : Type*} [CommRing F] (V : HermitianGramForm m F) : Prop
    := V.radicand ≠ 0 ∧ V.gramMatrix.IsHermitian ∧ IsUnit V.gramMatrix.det
/-- Concrete $2 \times 2$ definite Gaussian Hermitian Gram form over $\mathbb{Q}(\sqrt{-1})$. -/
def gaussianDefiniteForm : HermitianGramForm 2 ℚ := ⟨-1, ![![2, 1], ![1, 3]], ![![0, 1], ![-1, 0]]⟩
/-- Concrete $2 \times 2$ indefinite Eisenstein Hermitian Gram form over $\mathbb{Q}(\sqrt{-3})$. -/
def eisensteinIndefiniteForm : HermitianGramForm 2 ℚ := ⟨-3, ![![1, 2], ![2, -2]], ![![0, 2], ![-2,
    0]]⟩
/-- Canonical inhabited instance on `HermitianGramForm 2 ℚ` via `gaussianDefiniteForm`. -/
scoped instance instInhabitedHermitianGramForm : Inhabited (HermitianGramForm 2 ℚ) :=
    ⟨gaussianDefiniteForm⟩
private theorem isHermitian_fin_two_of_entries {F : Type*} [CommRing F] (V : HermitianGramForm 2 F)
    (hre : V.reMat 1 0 = V.reMat 0 1) (him0 : V.imMat 0 0 = 0) (him1 : V.imMat 1 1 = 0) (him10 :
    V.imMat 1 0 = -V.imMat 0 1) : V.gramMatrix.IsHermitian := (isHermitian_gramMatrix_iff V).mpr
    ⟨Matrix.IsSymm.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, hre⟩,
    Fin.forall_fin_two.mpr ⟨hre.symm, rfl⟩⟩), Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simp [him0], by simp [him10]⟩, Fin.forall_fin_two.mpr ⟨by simp
    [him10], by simp [him1]⟩⟩)⟩
/-- Ground verification for `gaussianDefiniteForm` with determinant $4$. -/
theorem isNondegenerate_gaussianDefiniteForm : IsNondegenerateHermitianForm gaussianDefiniteForm ∧
    gaussianDefiniteForm.gramMatrix.det = 4 := by
  have hdet : gaussianDefiniteForm.gramMatrix.det = 4 := (Matrix.det_fin_two _).trans
    (QuadraticAlgebra.ext (by norm_num [gaussianDefiniteForm, HermitianGramForm.gramMatrix]) (by
    norm_num [gaussianDefiniteForm, HermitianGramForm.gramMatrix]))
  exact ⟨⟨by norm_num [gaussianDefiniteForm], isHermitian_fin_two_of_entries _ rfl rfl rfl
    (by norm_num [gaussianDefiniteForm]), hdet ▸ IsUnit.map
    (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)) (isUnit_iff_ne_zero.mpr (by norm_num))⟩, hdet⟩
/-- Ground verification and full field distinctness for `eisensteinIndefiniteForm`. -/
theorem isNondegenerate_eisensteinForm : IsNondegenerateHermitianForm eisensteinIndefiniteForm ∧
    eisensteinIndefiniteForm.gramMatrix.det = -18 ∧ eisensteinIndefiniteForm.radicand ≠
    gaussianDefiniteForm.radicand ∧ eisensteinIndefiniteForm.reMat ≠ gaussianDefiniteForm.reMat ∧
    eisensteinIndefiniteForm.imMat ≠ gaussianDefiniteForm.imMat := by
  have hdet : eisensteinIndefiniteForm.gramMatrix.det = -18 := (Matrix.det_fin_two _).trans
    (QuadraticAlgebra.ext (by norm_num [eisensteinIndefiniteForm, HermitianGramForm.gramMatrix]) (by
    norm_num [eisensteinIndefiniteForm, HermitianGramForm.gramMatrix]))
  have hre_ne : eisensteinIndefiniteForm.reMat ≠ gaussianDefiniteForm.reMat := fun h ↦ by
    simpa [eisensteinIndefiniteForm, gaussianDefiniteForm] using congrFun (congrFun h 0) 0
  have him_ne : eisensteinIndefiniteForm.imMat ≠ gaussianDefiniteForm.imMat := fun h ↦ by
    simpa [eisensteinIndefiniteForm, gaussianDefiniteForm] using congrFun (congrFun h 0) 1
  exact ⟨⟨by norm_num [eisensteinIndefiniteForm], isHermitian_fin_two_of_entries _ rfl rfl rfl
    (by norm_num [eisensteinIndefiniteForm]), hdet ▸ IsUnit.map
    (algebraMap ℚ (QuadraticAlgebra ℚ (-3) 0)) (isUnit_iff_ne_zero.mpr (by norm_num))⟩, hdet,
    by norm_num [eisensteinIndefiniteForm, gaussianDefiniteForm], hre_ne, him_ne⟩
/-- Local existence of a nondegenerate Hermitian form in every dimension $m$ over $F$. -/
theorem exists_isNondegenerateHermitianForm (m : ℕ) (F : Type*) [Field F] [CharZero F] : ∃ V :
    HermitianGramForm m F, IsNondegenerateHermitianForm V := by
  let d : Fin m → F := fun i ↦ (i : ℕ) + 1
  refine ⟨⟨-1, Matrix.diagonal d, 0⟩, neg_ne_zero.mpr one_ne_zero, (isHermitian_gramMatrix_iff
    _).mpr ⟨Matrix.isSymm_diagonal d, by simp⟩, ?_⟩
  have hgram : (⟨-1, Matrix.diagonal d, 0⟩ : HermitianGramForm m F).gramMatrix =
      Matrix.diagonal (fun i ↦ algebraMap F (QuadraticAlgebra F (-1) 0) (d i)) :=
    Matrix.ext fun i j ↦ by
      rcases eq_or_ne i j with rfl | hij
      exacts [QuadraticAlgebra.ext (by simp [HermitianGramForm.gramMatrix]) (by simp
        [HermitianGramForm.gramMatrix]), QuadraticAlgebra.ext (by simp
        [HermitianGramForm.gramMatrix, Matrix.diagonal_apply_ne _ hij]) (by simp
        [HermitianGramForm.gramMatrix, Matrix.diagonal_apply_ne _ hij])]
  rw [hgram, Matrix.det_diagonal, ← map_prod]
  exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Nat.cast_add_one_ne_zero i))
private theorem isHermitian_diagonal_real {m : ℕ} {F : Type*} [CommRing F] (a : F) (c : Fin m → F) :
    (Matrix.diagonal fun j ↦ algebraMap F (QuadraticAlgebra F a 0) (c j)).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    exacts [QuadraticAlgebra.ext (by simp) (by simp), by simp [Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ hij.symm]]
private theorem det_eq_algebraMap_re_of_isHermitian {m : ℕ} {F : Type*} [Field F] [CharZero F] {a :
    F} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)} (hH : H.IsHermitian) : H.det =
    algebraMap
    F (QuadraticAlgebra F a 0) H.det.re := by
  have him : -(H.det.im) = H.det.im := congrArg QuadraticAlgebra.im ((Matrix.det_conjTranspose
    H).symm.trans (congrArg Matrix.det hH.eq))
  exact QuadraticAlgebra.ext (by simp) (by simp [(mul_eq_zero.mp
    (by linear_combination -him : (2 : F) * H.det.im = 0)).resolve_left two_ne_zero])
private theorem det_re_ne_zero_of_isHermitian {m : ℕ} {F : Type*} [Field F] [CharZero F] {a : F} {H
    : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)} (hH : H.IsHermitian) (hd : IsUnit H.det) :
    H.det.re ≠ 0 := fun hzero ↦ not_isUnit_zero (by rwa [det_eq_algebraMap_re_of_isHermitian hH,
    hzero, map_zero] at hd)
/-- For any nondegenerate `HermitianGramForm`, the Gram determinant lies in $F^\times$. -/
theorem det_gramMatrix_eq_algebraMap_re {m : ℕ} {F : Type*} [Field F] [CharZero F] {V :
    HermitianGramForm m F} (hV : IsNondegenerateHermitianForm V) : V.gramMatrix.det = algebraMap F
    (QuadraticAlgebra F V.radicand 0) V.gramMatrix.det.re ∧ V.gramMatrix.det.re ≠ 0 :=
    ⟨det_eq_algebraMap_re_of_isHermitian hV.2.1, det_re_ne_zero_of_isHermitian hV.2.1 hV.2.2⟩
private theorem im_self_eq_zero_of_isHermitian {m : ℕ} {F : Type*} [Field F] [CharZero F] {a : F} {H
    : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)} (hH : H.IsHermitian) (i : Fin m) : (H i i).im
    =
    0 := by
  have him : -(H i i).im = (H i i).im := congrArg QuadraticAlgebra.im (hH.apply i i)
  exact (mul_eq_zero.mp (by linear_combination -him : (2 : F) * (H i i).im = 0)).resolve_left
    two_ne_zero
private theorem exists_pivot_conjTranspose {n : ℕ} {F : Type*} [Field F] [CharZero F] {a : F} (ha :
    a ≠ 0) {H : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadraticAlgebra F a 0)} (hH : H.IsHermitian)
    (hd
    : IsUnit H.det) : ∃ (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (QuadraticAlgebra F a 0)) (i₀ : Fin
    (n + 1)), IsUnit Q.det ∧ ((Qᴴ * H * Q) i₀ i₀).re ≠ 0 := by
  classical
  by_cases hdiag : ∃ i : Fin (n + 1), (H i i).re ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hdiag
    exact ⟨1, i₀, by simp, by simpa using hi₀⟩
  · push Not at hdiag
    have hdz : ∀ k : Fin (n + 1), H k k = 0 := fun k ↦
      QuadraticAlgebra.ext (hdiag k) (im_self_eq_zero_of_isHermitian hH k)
    obtain ⟨i, j, hij_val⟩ : ∃ i j : Fin (n + 1), H i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact not_isUnit_zero (by rwa [show H = 0 from Matrix.ext hall, Matrix.det_zero] at hd)
    have hij : i ≠ j := fun heq ↦ hij_val (heq ▸ hdz i)
    let α : QuadraticAlgebra F a 0 := if (H i j).re ≠ 0 then 1 else QuadraticAlgebra.omega
    have hα_re : (α * H i j).re ≠ 0 := by
      by_cases hre : (H i j).re ≠ 0
      · simp [α, hre]
      · push Not at hre
        have him : (H i j).im ≠ 0 := fun him0 ↦ hij_val (QuadraticAlgebra.ext hre him0)
        simp [α, hre, ha, him]
    let S := Matrix.single j i α
    let T := Matrix.transvection j i α
    have hmul_r : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) _) (r : Fin _),
        (M * S) r i = M r j * α := fun M r ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      exacts [by simp [S], fun k _ hkj ↦ by simp [S, hkj.symm],
        fun hm ↦ False.elim (hm (Finset.mem_univ _))]
    have hmul_l : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) _) (c : Fin _),
        (Sᴴ * M) i c = star α * M j c := fun M c ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      exacts [by simp [S], fun k _ hkj ↦ by simp [S, Matrix.conjTranspose_apply, hkj.symm],
        fun hm ↦ False.elim (hm (Finset.mem_univ _))]
    refine ⟨T, i, (Matrix.det_transvection_of_ne j i hij.symm α).symm ▸ isUnit_one, ?_⟩
    rw [show Tᴴ * H * T = H + H * S + Sᴴ * H + Sᴴ * H * S by
      simp only [T, Matrix.transvection, S, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        add_mul, mul_add, one_mul, mul_one]
      abel]
    simp only [Matrix.add_apply, hdz i, hmul_r H i, hmul_l H i, hmul_r (Sᴴ * H) i, hmul_l H j, hdz
      j, mul_zero, zero_mul, zero_add, add_zero]
    rw [(hH.apply j i).symm, mul_comm (H i j) α, ← star_mul (H i j) α, mul_comm (H i j) α]
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, zero_mul, add_zero]
    exact fun h0 ↦ mul_ne_zero two_ne_zero hα_re (by linear_combination h0)
private def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) := ⟨Sum.elim (fun _ ↦ 0) Fin.succ,
    Fin.cases (Sum.inl ()) Sum.inr, fun x ↦ Sum.casesOn x (fun _ ↦ rfl) fun _ ↦ rfl, fun k ↦
    Fin.cases rfl (fun _ ↦ rfl) k⟩
private theorem schur_block_conjTranspose {n : ℕ} {F : Type*} [Field F] {a c₀ : F} (hc₀ : c₀ ≠ 0)
    (B : Matrix Unit (Fin n) (QuadraticAlgebra F a 0))
    (D : Matrix (Fin n) (Fin n) (QuadraticAlgebra F a 0)) :
    let A : Matrix Unit Unit (QuadraticAlgebra F a 0) := Matrix.diagonal (fun _ ↦ algebraMap F _ c₀)
    let cinv : QuadraticAlgebra F a 0 := algebraMap F _ c₀⁻¹
    let U : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) _ := Matrix.fromBlocks 1 (-(cinv • B)) 0 1
    Uᴴ * Matrix.fromBlocks A B Bᴴ D * U = Matrix.fromBlocks A 0 0 (D - Bᴴ * (cinv • B)) := by
  intro A cinv U
  rw [show Uᴴ = Matrix.fromBlocks 1 0 (-(cinv • B)ᴴ) 1 by simp [U, Matrix.fromBlocks_conjTranspose],
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hcinv_star : star cinv = cinv := QuadraticAlgebra.ext (by simp [cinv]) (by simp [cinv])
  have hA_B : A * (cinv • B) = B := Matrix.ext fun i j ↦ by
    rw [Subsingleton.elim i (), Matrix.mul_apply, Fintype.sum_unique]
    simp only [A, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, cinv, ← mul_assoc, ←
      map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
  have h12 : A * -(cinv • B) + B = 0 := by rw [Matrix.mul_neg, hA_B, neg_add_cancel]
  have hAh : Aᴴ = A := Matrix.ext fun i j ↦ Subsingleton.elim i () ▸ Subsingleton.elim j () ▸
    QuadraticAlgebra.ext (by simp [A]) (by simp [A])
  have h21 : -(cinv • B)ᴴ * A + Bᴴ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose (-(cinv • B)ᴴ * A + Bᴴ), Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hAh, h12, Matrix.conjTranspose_zero]
  have hsym : -(cinv • B)ᴴ * B = -(Bᴴ * (cinv • B)) := Matrix.ext fun r s ↦ by
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, star_mul, hcinv_star, Fintype.sum_unique]
    ring
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    h12, h21, hsym, sub_eq_add_neg, add_comm]
/-- **Hermitian Orthogonal Diagonalization**: every nondegenerate $m \times m$ Hermitian matrix $H$
is congruent via $P \in \mathrm{GL}_m(E)$ to a diagonal matrix over $F^\times$. -/
theorem exists_conjTranspose_mul_diagonal {m : ℕ} {F : Type*} [Field F] [CharZero F] {a : F} (ha : a
    ≠ 0) {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)} (hH : H.IsHermitian) (hd : IsUnit
    H.det) : ∃ (P : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)) (c : Fin m → F), IsUnit P.det ∧
    (∀ j : Fin m, c j ≠ 0) ∧ Pᴴ * H * P = Matrix.diagonal (fun j ↦ algebraMap F (QuadraticAlgebra F
    a 0) (c j)) := by
  classical
  induction m with
  | zero => exact ⟨1, fun j ↦ (Nat.not_lt_zero j.1 j.2).elim, by simp,
      fun j ↦ (Nat.not_lt_zero j.1 j.2).elim, Matrix.ext fun i ↦ (Nat.not_lt_zero i.1 i.2).elim⟩
  | succ n ih =>
    obtain ⟨Q₁, i₀, hQ₁_det, hQ₁_re⟩ := exists_pivot_conjTranspose ha hH hd
    let H₁ := Q₁ᴴ * H * Q₁
    have hH₁ : H₁.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul Q₁ hH
    have hH₁_det : IsUnit H₁.det := by
      simp only [H₁, Matrix.det_mul, Matrix.det_conjTranspose]
      exact (hQ₁_det.star.mul hd).mul hQ₁_det
    let e : Unit ⊕ Fin n ≃ Fin (n + 1) := (unitSumFinEquiv n).trans (Equiv.swap 0 i₀)
    let H₁b := H₁.submatrix e e
    have hH₁b_herm : H₁b.IsHermitian := hH₁.submatrix e
    let A : Matrix Unit Unit (QuadraticAlgebra F a 0) := Matrix.diagonal fun _ ↦ algebraMap F _ (H₁
      i₀ i₀).re
    let cinv : QuadraticAlgebra F a 0 := algebraMap F _ (H₁ i₀ i₀).re⁻¹
    let U : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) _ := Matrix.fromBlocks 1 (-(cinv • H₁b.toBlocks₁₂))
      0 1
    let D' := H₁b.toBlocks₂₂ - H₁b.toBlocks₁₂ᴴ * (cinv • H₁b.toBlocks₁₂)
    have hH₁b_eq : H₁b = Matrix.fromBlocks A H₁b.toBlocks₁₂ H₁b.toBlocks₁₂ᴴ H₁b.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks H₁b]
      have hA : H₁b.toBlocks₁₁ = A := Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i (), Subsingleton.elim j ()]
        change H₁ (e (Sum.inl ())) (e (Sum.inl ())) = _
        rw [show e (Sum.inl ()) = i₀ from Equiv.swap_apply_left 0 i₀]
        exact QuadraticAlgebra.ext rfl (im_self_eq_zero_of_isHermitian hH₁ i₀)
      rw [hA, show H₁b.toBlocks₂₁ = H₁b.toBlocks₁₂ᴴ from Matrix.ext fun r s ↦ (hH₁b_herm.apply
        (Sum.inr r) (Sum.inl s)).symm]
    have hU_cong : Uᴴ * H₁b * U = Matrix.fromBlocks A 0 0 D' := hH₁b_eq ▸ schur_block_conjTranspose
      hQ₁_re H₁b.toBlocks₁₂ H₁b.toBlocks₂₂
    have hD'_herm : D'.IsHermitian := (Matrix.isHermitian_fromBlocks_iff.mp (hU_cong ▸
      Matrix.isHermitian_conjTranspose_mul_mul U hH₁b_herm)).2.2.2
    have hD'_det : IsUnit D'.det := by
      have hH₁b_det : IsUnit H₁b.det := by
        change IsUnit (Matrix.reindex e.symm e.symm H₁).det
        rwa [Matrix.det_reindex_self]
      have hcong : IsUnit (Uᴴ * H₁b * U).det := by
        simpa [U, Matrix.det_mul, Matrix.det_conjTranspose] using hH₁b_det
      rw [hU_cong, Matrix.det_fromBlocks_zero₂₁] at hcong
      exact isUnit_of_mul_isUnit_right hcong
    obtain ⟨Q₂, c', hQ₂_det, hc', hQ₂_diag⟩ := ih hD'_herm hD'_det
    let W := U * Matrix.fromBlocks 1 0 0 Q₂
    let cSum : Unit ⊕ Fin n → F := Sum.elim (fun _ ↦ (H₁ i₀ i₀).re) c'
    have hW_cong : Wᴴ * H₁b * W = Matrix.diagonal (fun k ↦ algebraMap F _ (cSum k)) := by
      rw [show Wᴴ * H₁b * W = (Matrix.fromBlocks 1 0 0 Q₂)ᴴ * (Uᴴ * H₁b * U) *
          Matrix.fromBlocks 1 0 0 Q₂ by simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc],
        hU_cong, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.one_mul, Matrix.mul_one, hQ₂_diag, A, Matrix.fromBlocks_diagonal]
      exact congrArg Matrix.diagonal (funext fun k ↦ Sum.casesOn k (fun _ ↦ rfl) (fun _ ↦ rfl))
    let W' := W.submatrix e.symm e.symm
    have hW'_det : IsUnit W'.det := by
      change IsUnit (Matrix.reindex e e W).det
      rw [Matrix.det_reindex_self]
      simpa [W, U, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] using hQ₂_det
    refine ⟨Q₁ * W', fun j ↦ cSum (e.symm j), (Matrix.det_mul Q₁ W').symm ▸ hQ₁_det.mul hW'_det, fun
      j ↦ ?_, ?_⟩
    · rcases hsum : e.symm j with _ | i1
      exacts [by simpa [hsum, cSum] using hQ₁_re, by simpa [hsum, cSum] using hc' i1]
    · rw [show (Q₁ * W')ᴴ * H * (Q₁ * W') = W'ᴴ * H₁ * W' by
          simp [H₁, Matrix.conjTranspose_mul, Matrix.mul_assoc],
        show H₁ = H₁b.submatrix e.symm e.symm from Matrix.ext fun _ _ ↦ by simp [H₁b],
        show W'ᴴ = Wᴴ.submatrix e.symm e.symm from rfl,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hW_cong]
      exact Matrix.ext fun r s ↦ by
        rcases eq_or_ne r s with rfl | hrs
        exacts [by simp, by simp [Matrix.diagonal_apply_ne _ hrs,
          Matrix.diagonal_apply_ne _ (fun h ↦ hrs (e.symm.injective h))]]
private theorem norm_det_mul_re_det_eq_prod_of_conjTranspose_diagonal {m : ℕ} {F : Type*} [Field F]
    [CharZero F] {a : F} {H P : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)} {c : Fin m → F} (hH
    : H.IsHermitian) (hdiag : Pᴴ * H * P = Matrix.diagonal (fun j ↦ algebraMap F (QuadraticAlgebra F
    a 0) (c j))) : QuadraticAlgebra.norm P.det * H.det.re = ∏ j : Fin m, c j := by
  have hdet := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal,
    show star P.det * H.det * P.det = (P.det * star P.det) * H.det by ring,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, det_eq_algebraMap_re_of_isHermitian hH,
    ← map_mul, ← map_prod] at hdet
  exact congrArg QuadraticAlgebra.re hdet
private def resCoordEquiv {m : ℕ} {F : Type*} [CommRing F] (a : F) : (Fin m → QuadraticAlgebra F a
    0) ≃ₗ[F] (Fin m ⊕ Fin m → F) := ⟨⟨⟨fun z s ↦ Sum.casesOn s (fun i ↦ (z i).re) (fun i ↦ (z
    i).im), fun _ _ ↦ funext fun s ↦ Sum.casesOn s (fun _ ↦ rfl) (fun _ ↦ rfl)⟩, fun _ _ ↦ funext
    fun s ↦ Sum.casesOn s (fun _ ↦ rfl) (fun _ ↦ rfl)⟩, fun uv i ↦ ⟨uv (Sum.inl i), uv (Sum.inr i)⟩,
    fun _ ↦ funext fun _ ↦ rfl, fun _ ↦ funext fun s ↦ Sum.casesOn s (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
private def restrictScalarsMatrix {m : ℕ} {F : Type*} [CommRing F] (a : F) (M : Matrix (Fin m) (Fin
    m) (QuadraticAlgebra F a 0)) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := Matrix.fromBlocks
    (M.map QuadraticAlgebra.re) (a • M.map QuadraticAlgebra.im) (M.map QuadraticAlgebra.im) (M.map
    QuadraticAlgebra.re)
/-- Symmetric $2m \times 2m$ Gram matrix $G_F(H)$ of the $F$-trace quadratic form $q_H$. -/
def traceGramMatrix {m : ℕ} {F : Type*} [CommRing F] (a : F) (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F a 0)) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := Matrix.fromBlocks (H.map
    QuadraticAlgebra.re) (a • H.map QuadraticAlgebra.im) ((-a) • H.map QuadraticAlgebra.im) ((-a) •
    H.map QuadraticAlgebra.re)
/-- Diagonal decomposition $G_F(\mathrm{diag}(c)) = \mathrm{diag}(c_1, \dots, -a c_m)$. -/
theorem traceGramMatrix_diagonal {m : ℕ} {F : Type*} [CommRing F] (a : F) (c : Fin m → F) :
    traceGramMatrix a (Matrix.diagonal (fun j ↦ algebraMap F (QuadraticAlgebra F a 0) (c j))) =
    Matrix.diagonal (Sum.elim c (fun j ↦ -a * c j)) := by
  ext (i | i) (j | j)
  all_goals rcases eq_or_ne i j with rfl | hij
  exacts [by simp [traceGramMatrix], by simp [traceGramMatrix, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (fun h ↦ hij (Sum.inl.inj h))],
    by simp [traceGramMatrix], by simp [traceGramMatrix],
    by simp [traceGramMatrix], by simp [traceGramMatrix],
    by simp [traceGramMatrix], by simp [traceGramMatrix, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (fun h ↦ hij (Sum.inr.inj h))]]
private theorem det_restrictScalarsMatrix {m : ℕ} {F : Type*} [CommRing F] (a : F) (M : Matrix (Fin
    m) (Fin m) (QuadraticAlgebra F a 0)) : (restrictScalarsMatrix a M).det = QuadraticAlgebra.norm
    M.det := by
  classical
  let bF : Module.Basis (Fin m ⊕ Fin m) F (Fin m → QuadraticAlgebra F a 0) :=
    Module.Basis.ofEquivFun (resCoordEquiv a)
  let f := Matrix.toLin' M
  have hbF : ∀ s : Fin m ⊕ Fin m, bF s = Sum.casesOn s
      (fun j ↦ Pi.single j (1 : QuadraticAlgebra F a 0))
      (fun j ↦ Pi.single j (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)) := fun s ↦
    bF.repr.injective (Finsupp.ext fun t ↦ by
      rw [bF.repr_self, Module.Basis.ofEquivFun_repr_apply]
      rcases s with j | j
      all_goals rcases t with i | i
      all_goals rcases eq_or_ne i j with rfl | hij
      exacts [by simp [resCoordEquiv], by simp [resCoordEquiv, hij],
        by simp [resCoordEquiv], by simp [resCoordEquiv, Pi.single_eq_of_ne hij],
        by simp [resCoordEquiv], by simp [resCoordEquiv, Pi.single_eq_of_ne hij],
        by simp [resCoordEquiv], by simp [resCoordEquiv, hij]])
  have hmat : LinearMap.toMatrix bF bF (f.restrictScalars F) = restrictScalarsMatrix a M := by
    ext (i | i) (j | j)
    all_goals rw [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, hbF]
    exacts [by simp [bF, resCoordEquiv, f, restrictScalarsMatrix],
      by simp [bF, resCoordEquiv, f, restrictScalarsMatrix, QuadraticAlgebra.omega, mul_comm],
      by simp [bF, resCoordEquiv, f, restrictScalarsMatrix],
      by simp [bF, resCoordEquiv, f, restrictScalarsMatrix, QuadraticAlgebra.omega]]
  rw [← hmat, LinearMap.det_toMatrix, LinearMap.det_restrictScalars, LinearMap.det_toLin',
    Algebra.norm_apply, show Algebra.lmul F (QuadraticAlgebra F a 0) M.det = DistribSMul.toLinearMap
    F (QuadraticAlgebra F a 0) M.det from LinearMap.ext fun _ ↦ rfl,
    QuadraticAlgebra.det_toLinearMap_eq_norm]
/-- Exact determinant formula $\det(G_F(H)) = (-a)^m ((\det H)_{\mathrm{re}})^2 \in F^\times$. -/
theorem det_traceGramMatrix_of_isHermitian {m : ℕ} {F : Type*} [Field F] [CharZero F] {a : F} (ha :
    a ≠ 0) {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)} (hH : H.IsHermitian) (hd : IsUnit
    H.det) : (traceGramMatrix a H).det = (-a) ^ m * H.det.re ^ 2 ∧ IsUnit (traceGramMatrix a H).det
    := by
  have hmul : traceGramMatrix a H =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) F) 0 0 ((-a) • 1) * restrictScalarsMatrix a H :=
    by simp [traceGramMatrix, restrictScalarsMatrix, Matrix.fromBlocks_multiply,
      Algebra.smul_mul_assoc]
  have hdet : (traceGramMatrix a H).det = (-a) ^ m * H.det.re ^ 2 := by
    rw [hmul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
      Matrix.det_smul, Matrix.det_one, mul_one, det_restrictScalarsMatrix, Fintype.card_fin]
    conv_lhs => rw [det_eq_algebraMap_re_of_isHermitian hH, QuadraticAlgebra.norm_algebraMap]
  exact ⟨hdet, hdet ▸ isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr ha))
    (pow_ne_zero 2 (det_re_ne_zero_of_isHermitian hH hd)))⟩
/-- The $2m$-dimensional $F$-trace quadratic form $q_H(z) = (z^H H z)_{\mathrm{re}}$ on $E^m$. -/
def hermitianTraceQuadraticForm {m : ℕ} {F : Type*} [CommRing F] (a : F)
    (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)) :
    QuadraticForm F (Fin m → QuadraticAlgebra F a 0) :=
  LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂ F (fun x y ↦ (dotProduct (star x) (H.mulVec y)).re)
      (fun _ _ _ ↦ by simp [add_dotProduct, QuadraticAlgebra.re_add])
      (fun r x y ↦ by
        rw [show star (r • x) = r • star x from funext fun _ ↦ QuadraticAlgebra.ext (by simp) (by
          simp), smul_dotProduct, QuadraticAlgebra.re_smul, smul_eq_mul])
      (fun _ _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add, QuadraticAlgebra.re_add])
      (fun r x y ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, QuadraticAlgebra.re_smul]))
/-- Evaluation formula $(q_H)(z) = (z^H H z)_{\mathrm{re}}$ for `hermitianTraceQuadraticForm`. -/
@[scoped simp] theorem hermitianTraceQuadraticForm_apply {m : ℕ} {F : Type*} [CommRing F] (a : F) (H
    : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)) (z : Fin m → QuadraticAlgebra F a 0) :
    hermitianTraceQuadraticForm a H z = (dotProduct (star z) (H.mulVec z)).re := rfl
/-- Orthogonal decomposition of $q_H$ into $\bigoplus_{j=1}^m \langle c_j, -a c_j \rangle$. -/
theorem hermitianTrace_equiv_diagonal {m : ℕ} {F : Type*} [Field F] {a : F} {H P : Matrix (Fin m)
    (Fin m) (QuadraticAlgebra F a 0)} {c : Fin m → F} (hP : IsUnit P.det) (hdiag : Pᴴ * H * P =
    Matrix.diagonal (fun j ↦ algebraMap F (QuadraticAlgebra F a 0) (c j))) :
    (hermitianTraceQuadraticForm a H).Equivalent (QuadraticMap.weightedSumSquares F (Sum.elim c (fun
    j ↦ -a * c j))) := by
  classical
  obtain ⟨uP, huP⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  let eMul : (Fin m → QuadraticAlgebra F a 0) ≃ₗ[F] (Fin m → QuadraticAlgebra F a 0) :=
    { toFun := P.mulVec, map_add' := Matrix.mulVec_add P, map_smul' := fun r x ↦ P.mulVec_smul r x
      invFun := (↑uP⁻¹ : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)).mulVec
      left_inv := fun x ↦ by simp [Matrix.mulVec_mulVec, ← huP]
      right_inv := fun x ↦ by simp [Matrix.mulVec_mulVec, ← huP] }
  refine ⟨QuadraticMap.IsometryEquiv.symm
    { (resCoordEquiv a).symm.trans eMul with map_app' := fun uv ↦ ?_ }⟩
  let w : Fin m → QuadraticAlgebra F a 0 := fun j ↦ ⟨uv (Sum.inl j), uv (Sum.inr j)⟩
  change (dotProduct (star (P.mulVec w)) (H.mulVec (P.mulVec w))).re =
    QuadraticMap.weightedSumSquares F (Sum.elim c (fun j ↦ -a * c j)) uv
  rw [Matrix.star_mulVec P w, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ←
    Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal, re_sum_finset,
    QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (star w) j = ⟨uv (Sum.inl j), -uv (Sum.inr j)⟩ by simp [w],
    show algebraMap F (QuadraticAlgebra F a 0) (c j) = ⟨c j, 0⟩ from
      QuadraticAlgebra.ext (by simp) (by simp)]
  simp only [w, QuadraticAlgebra.mk_mul_mk, zero_mul, add_zero]
  ring
/-! ### 3. Local Weil Eighth-Root Factors, Perrin's Theorem, and Local Realizations -/
/-- Local Weil eighth-root factor and quadratic norm-residue symbol over a field `F`. -/
structure LocalWeilFactor (F : Type*) where
  /-- Unary Weil eighth-root factor $c \mapsto \gamma_F(\psi \circ \langle c \rangle)$. -/
  unaryWeil : F → ℂ
  /-- Quadratic Hilbert symbol $(c, a)_F \in \mathbb{C}$. -/
  hilbertSymbol : F → F → ℂ
/-- Binary norm Weil factor $\gamma_F(a, \psi) := \gamma_F(\psi \circ \langle 1, -a \rangle)$. -/
def LocalWeilFactor.binaryNormWeil {F : Type*} [Ring F] (W : LocalWeilFactor F) (a : F) : ℂ :=
    W.unaryWeil 1 * W.unaryWeil (-a)
/-- Exact local Hermitian norm sign $\varepsilon(V) := ((\det H)_{\mathrm{re}}, a)_F$. -/
def LocalWeilFactor.hermitianNormSign {m : ℕ} {F : Type*} [CommRing F] (W : LocalWeilFactor F) (a :
    F) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F a 0)) : ℂ := W.hilbertSymbol H.det.re a
/-- Local Weil eighth-root index $\gamma_F(\psi \circ Q)$ of a finite-dimensional quadratic form. -/
noncomputable def LocalWeilFactor.quadraticWeil {F M : Type*} [Field F] [CharZero F] [AddCommGroup
    M] [Module F M] [FiniteDimensional F M] (W : LocalWeilFactor F) (Q : QuadraticForm F M) : ℂ := ∏
    i : Fin (Module.finrank F M), W.unaryWeil (Classical.choose
    (@QuadraticForm.equivalent_weightedSumSquares F M _ (invertibleOfNonzero two_ne_zero) _ _ _ Q)
    i)
/-- Pullback of a `LocalWeilFactor` along a ring homomorphism $\sigma : K \to+* F$. -/
def LocalWeilFactor.comap {K F : Type*} [Semiring K] [Semiring F] (σ : K →+* F) (W : LocalWeilFactor
    F) : LocalWeilFactor K := ⟨fun c ↦ W.unaryWeil (σ c), fun c a ↦ W.hilbertSymbol (σ c) (σ a)⟩
/-- Axioms for `W.hilbertSymbol` as a symmetric $\{\pm 1\}$-valued quadratic norm character. -/
def IsQuadraticNormCharacter {F : Type*} [Field F] (W : LocalWeilFactor F) : Prop := (∀ x a : F, x ≠
    0 → a ≠ 0 → W.hilbertSymbol x a = 1 ∨ W.hilbertSymbol x a = -1) ∧ (∀ x y a : F, x ≠ 0 → y ≠ 0 →
    a ≠ 0 → W.hilbertSymbol (x * y) a = W.hilbertSymbol x a * W.hilbertSymbol y a) ∧ (∀ x a : F, x ≠
    0 → a ≠ 0 → W.hilbertSymbol x a = W.hilbertSymbol a x) ∧ (∀ a : F, a ≠ 0 → ∀ z :
    QuadraticAlgebra F a 0, QuadraticAlgebra.norm z ≠ 0 → W.hilbertSymbol (QuadraticAlgebra.norm z)
    a = 1)
/-- Weil's local eighth-root axioms over a field `F`. -/
def IsLocalWeilFactor {F : Type*} [Field F] (W : LocalWeilFactor F) : Prop :=
    IsQuadraticNormCharacter W ∧ (∀ c : F, c ≠ 0 → ∃ k : ZMod 8, W.unaryWeil c = weilEighthRootMod
    k) ∧ (∀ c t : F, c ≠ 0 → t ≠ 0 → W.unaryWeil (c * t ^ 2) = W.unaryWeil c) ∧ (∀ c : F, c ≠ 0 →
    W.unaryWeil c * W.unaryWeil (-c) = 1) ∧ (∀ c a : F, c ≠ 0 → a ≠ 0 → (W.unaryWeil c * W.unaryWeil
    (-a * c)) / (W.unaryWeil 1 * W.unaryWeil (-a)) = W.hilbertSymbol c a)
private theorem unaryWeil_ne_zero {F : Type*} [Field F] {W : LocalWeilFactor F} (hW :
    IsLocalWeilFactor W) {c : F} (hc : c ≠ 0) : W.unaryWeil c ≠ 0 := by
  obtain ⟨k, hk⟩ := hW.2.1 c hc
  exact hk ▸ fun h0 ↦ one_ne_zero ((weilEighthRootMod_pow_eight k).symm.trans (by simp [h0]))
private theorem hilbertSymbol_sq_eq_one {F : Type*} [Field F] {W : LocalWeilFactor F} (hQ :
    IsQuadraticNormCharacter W) {x a : F} (hx : x ≠ 0) (ha : a ≠ 0) : W.hilbertSymbol x a ^ 2 = 1 :=
    by
  rcases hQ.1 x a hx ha with h1 | hneg
  exacts [by rw [h1, one_pow], by rw [hneg, neg_one_sq]]
private theorem hilbertSymbol_eq_one_of_isSquare {F : Type*} [Field F] {W : LocalWeilFactor F} (hQ :
    IsQuadraticNormCharacter W) {x a : F} (hx : x ≠ 0) (ha : a ≠ 0) (hsq : IsSquare a) :
    W.hilbertSymbol x a = 1 := by
  obtain ⟨b, rfl⟩ := hsq
  have hnorm : QuadraticAlgebra.norm (⟨b, 0⟩ : QuadraticAlgebra F x 0) = b * b := by
    simp [QuadraticAlgebra.norm_def]
  rw [hQ.2.2.1 x (b * b) hx ha, ← hnorm]
  exact hQ.2.2.2 x hx ⟨b, 0⟩ (hnorm.symm ▸ ha)
private theorem isQuadraticNormCharacter_of_hilbertSymbol {F : Type*} [Field F] [CharZero F] {W :
    LocalWeilFactor F} (heq : ∀ (x a : F) (hx : x ≠ 0) (ha : a ≠ 0), W.hilbertSymbol x a =
    ((TauCeti.hilbertSymbol (Units.mk0 x hx) (Units.mk0 a ha) : ℤˣ) : ℤ)) (hmul : ∀ u v b : Fˣ,
    TauCeti.hilbertSymbol (u * v) b = TauCeti.hilbertSymbol u b * TauCeti.hilbertSymbol v b) :
    IsQuadraticNormCharacter W := by
  refine ⟨fun x a hx ha ↦ ?_, fun x y a hx hy ha ↦ ?_, fun x a hx ha ↦ ?_, fun a ha z hnz ↦ ?_⟩
  · rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (Units.mk0 x hx) (Units.mk0 a ha)) with h | h
    exacts [Or.inl (by simp [heq x a hx ha, h]), Or.inr (by simp [heq x a hx ha, h])]
  · rw [heq (x * y) a (mul_ne_zero hx hy) ha, heq x a hx ha, heq y a hy ha, show Units.mk0 (x * y)
      (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy from Units.ext rfl, hmul]
    push_cast
    rfl
  · rw [heq x a hx ha, heq a x ha hx, TauCeti.hilbertSymbol_comm]
  · rw [heq z.norm a hnz ha, TauCeti.hilbertSymbol_comm,
      (TauCeti.hilbertSymbol_eq_one_iff_exists_norm_eq (Units.mk0 a ha) (Units.mk0 z.norm hnz)).mpr
      ⟨z, rfl⟩]
    simp
private theorem four_term_of_mul {F : Type*} [Field F] {W : LocalWeilFactor F} (hne : ∀ x : F, x ≠ 0
    → W.unaryWeil x ≠ 0) (hneg : ∀ x : F, x ≠ 0 → W.unaryWeil x * W.unaryWeil (-x) = 1) {c a : F}
    (hc
    : c ≠ 0) (ha : a ≠ 0) (hsym : W.unaryWeil c * W.unaryWeil a = W.unaryWeil 1 * W.unaryWeil (a *
    c) * W.hilbertSymbol c a) : (W.unaryWeil c * W.unaryWeil (-a * c)) / (W.unaryWeil 1 *
    W.unaryWeil (-a)) = W.hilbertSymbol c a := by
  rw [div_eq_iff (mul_ne_zero (hne 1 one_ne_zero) (hne (-a) (neg_ne_zero.mpr ha)))]
  have h1 : W.unaryWeil c * W.unaryWeil a * (W.unaryWeil (-a) * W.unaryWeil (-(a * c))) =
    W.hilbertSymbol c a * (W.unaryWeil 1 * W.unaryWeil (-a)) := by
    rw [hsym, show W.unaryWeil 1 * W.unaryWeil (a * c) * W.hilbertSymbol c a *
      (W.unaryWeil (-a) * W.unaryWeil (-(a * c))) = W.hilbertSymbol c a *
      (W.unaryWeil 1 * W.unaryWeil (-a)) * (W.unaryWeil (a * c) * W.unaryWeil (-(a * c))) by ring,
      hneg (a * c) (mul_ne_zero ha hc), mul_one]
  rw [← h1, show -a * c = -(a * c) by ring, show W.unaryWeil c * W.unaryWeil (-(a * c)) =
    W.unaryWeil c * (W.unaryWeil a * W.unaryWeil (-a)) * W.unaryWeil (-(a * c)) by
    rw [hneg a ha, mul_one]]
  ring
private def sumArrowEquiv (α β R : Type*) [Semiring R] : ((α → R) × (β → R)) ≃ₗ[R] (α ⊕ β → R) :=
    ⟨⟨⟨fun pq s ↦ Sum.casesOn s pq.1 pq.2, fun _ _ ↦ funext fun s ↦ Sum.casesOn s (fun _ ↦ rfl) (fun
    _ ↦ rfl)⟩, fun _ _ ↦ funext fun s ↦ Sum.casesOn s (fun _ ↦ rfl) (fun _ ↦ rfl)⟩, fun f ↦ (fun i ↦
    f (Sum.inl i), fun j ↦ f (Sum.inr j)), fun _ ↦ rfl, fun _ ↦ funext fun s ↦ Sum.casesOn s (fun _
    ↦ rfl) (fun _ ↦ rfl)⟩
section LocalWeilTheory
variable {F : Type*} [Field F] [CharZero F] {W : LocalWeilFactor F}
/-- Squaring the binary norm Weil factor yields $\gamma_F(a, \psi)^2 = (-1, a)_F$. -/
theorem binaryNormWeil_sq_eq_hilbertSymbol (hW : IsLocalWeilFactor W) {a : F} (ha : a ≠ 0) :
    W.binaryNormWeil a ^ 2 = W.hilbertSymbol (-1) a := by
  have h4 := hW.2.2.2.2 (-1) a (neg_ne_zero.mpr one_ne_zero) ha
  rw [show -a * (-1 : F) = a by ring] at h4
  have hbn_ne : W.binaryNormWeil a ≠ 0 := mul_ne_zero (unaryWeil_ne_zero hW one_ne_zero)
    (unaryWeil_ne_zero hW (neg_ne_zero.mpr ha))
  have hmul : W.hilbertSymbol (-1) a * W.binaryNormWeil a * W.binaryNormWeil a = 1 := by
    rw [← (div_eq_iff hbn_ne).mp h4, LocalWeilFactor.binaryNormWeil, show W.unaryWeil (-1) *
      W.unaryWeil a * (W.unaryWeil 1 * W.unaryWeil (-a)) = (W.unaryWeil 1 * W.unaryWeil (-1)) *
      (W.unaryWeil a * W.unaryWeil (-a)) by ring, hW.2.2.2.1 1 one_ne_zero, hW.2.2.2.1 a ha,
      mul_one]
  rw [← one_mul (W.binaryNormWeil a ^ 2), ← hilbertSymbol_sq_eq_one hW.1 (neg_ne_zero.mpr
    one_ne_zero) ha, show W.hilbertSymbol (-1) a ^ 2 * W.binaryNormWeil a ^ 2 = (W.hilbertSymbol
    (-1) a * W.binaryNormWeil a * W.binaryNormWeil a) * W.hilbertSymbol (-1) a by ring, hmul,
    one_mul]
private theorem unaryWeil_mul_eq_of_represents_binary (hW : IsLocalWeilFactor W) (u₁ u₂ e : Fˣ) (he
    : e ∈ QuadraticMap.unitValueSet (QuadraticMap.weightedSumSquares F ![(u₁ : F), (u₂ : F)])) :
    W.unaryWeil (e : F) * W.unaryWeil ((u₁ * u₂ * e : Fˣ) : F) = W.unaryWeil (u₁ : F) * W.unaryWeil
    (u₂ : F) := by
  rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff, Set.mem_range] at he
  obtain ⟨v, hv⟩ := he
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul] at hv
  let a : F := -(u₁ : F) * (u₂ : F)
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr u₁.ne_zero) u₂.ne_zero
  let z : QuadraticAlgebra F a 0 := ⟨v 0, (u₁ : F)⁻¹ * v 1⟩
  have hnorm : QuadraticAlgebra.norm z = (u₁ : F)⁻¹ * (e : F) := by
    simp only [z, QuadraticAlgebra.norm_def, a]
    have hu1 := u₁.ne_zero
    field_simp
    linear_combination hv
  have hhilb_eq : W.hilbertSymbol (e : F) a = W.hilbertSymbol (u₁ : F) a := by
    conv_lhs => rw [show (e : F) = (u₁ : F) * ((u₁ : F)⁻¹ * (e : F)) by
      rw [← mul_assoc, mul_inv_cancel₀ u₁.ne_zero, one_mul]]
    rw [hW.1.2.1 _ _ a u₁.ne_zero (mul_ne_zero (inv_ne_zero u₁.ne_zero) e.ne_zero) ha, ← hnorm,
      hW.1.2.2.2 a ha z (hnorm.symm ▸ mul_ne_zero (inv_ne_zero u₁.ne_zero) e.ne_zero), mul_one]
  have hbn_ne : W.unaryWeil 1 * W.unaryWeil (-a) ≠ 0 := mul_ne_zero (unaryWeil_ne_zero hW
    one_ne_zero) (unaryWeil_ne_zero hW (neg_ne_zero.mpr ha))
  have ha_def : -a = (u₁ : F) * u₂ := by simp [a]
  rw [show ((u₁ * u₂ * e : Fˣ) : F) = -a * (e : F) by rw [ha_def, Units.val_mul, Units.val_mul],
    (div_eq_iff hbn_ne).mp (hW.2.2.2.2 e a e.ne_zero ha), hhilb_eq,
    ← (div_eq_iff hbn_ne).mp (hW.2.2.2.2 u₁ a u₁.ne_zero ha),
    show -a * (u₁ : F) = (u₂ : F) * (u₁ : F) ^ 2 by linear_combination (u₁ : F) * ha_def,
    hW.2.2.1 u₂ u₁ u₂.ne_zero u₁.ne_zero]
private theorem unaryWeil_mul_eq_of_equivalent_binary (hW : IsLocalWeilFactor W) (u₁ u₂ v₁ v₂ : Fˣ)
    (heq : (QuadraticMap.weightedSumSquares F ![(u₁ : F), (u₂ : F)]).Equivalent
    (QuadraticMap.weightedSumSquares F ![(v₁ : F), (v₂ : F)])) : W.unaryWeil (u₁ : F) * W.unaryWeil
    (u₂ : F) = W.unaryWeil (v₁ : F) * W.unaryWeil (v₂ : F) := by
  obtain ⟨⟨t, ht⟩, e, heu, hev⟩ := (TauCeti.equivalent_binary_iff u₁ u₂ v₁ v₂).mp heq
  rw [← unaryWeil_mul_eq_of_represents_binary hW u₁ u₂ e heu, ←
    unaryWeil_mul_eq_of_represents_binary hW v₁ v₂ e hev]
  have hsq : ((u₁ * u₂ * e : Fˣ) : F) = ((v₁ * v₂ * e : Fˣ) : F) * ((t * (v₁ * v₂)⁻¹ : Fˣ) : F) ^ 2
    := by
    have hv1 := v₁.ne_zero
    have hv2 := v₂.ne_zero
    simp only [sq, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination (by exact_mod_cast ht : (u₁ : F) * u₂ * ((v₁ : F) * v₂) = (t : F) * t)
  rw [hsq, hW.2.2.1 _ _ (v₁ * v₂ * e).ne_zero (t * (v₁ * v₂)⁻¹).ne_zero]
private theorem prod_unaryWeil_eq_of_equivalent_units {n : ℕ} (hW : IsLocalWeilFactor W) {w w' : Fin
    n → Fˣ} (h : (QuadraticMap.weightedSumSquares F fun i ↦ (w i : F)).Equivalent
    (QuadraticMap.weightedSumSquares F fun i ↦ (w' i : F))) : (∏ i : Fin n, W.unaryWeil (w i : F)) =
    ∏ i : Fin n, W.unaryWeil (w' i : F) := by
  classical
  rcases n with _ | _ | m
  · simp
  · obtain ⟨e⟩ := h
    have happ := e.map_app 1
    rw [QuadraticMap.weightedSumSquares_apply, QuadraticMap.weightedSumSquares_apply,
      Fin.sum_univ_one, Fin.sum_univ_one] at happ
    simp only [Pi.one_apply, mul_one, smul_eq_mul] at happ
    have he0 : e 1 0 ≠ 0 := fun h0 ↦ (w 0).ne_zero (by rw [← happ, h0, mul_zero, mul_zero])
    rw [Fin.prod_univ_one, Fin.prod_univ_one, show (w 0 : F) = (w' 0 : F) * e 1 0 ^ 2 by
      linear_combination -happ, hW.2.2.1 (w' 0) (e 1 0) (w' 0).ne_zero he0]
  · refine TauCeti.DiagonalChain.induction_on (TauCeti.diagonalChain_iff_equivalent.mpr h)
      (P := fun v ↦ (∏ i : Fin (m + 2), W.unaryWeil (w i : F)) =
        ∏ i : Fin (m + 2), W.unaryWeil (v i : F)) rfl fun {v v'} hstep ih ↦ ih.trans ?_
    refine hstep.elim (fun hp ↦ ?_) (fun hb ↦ ?_)
    · obtain ⟨σ, hσ⟩ := hp.exists_perm
      rw [show (fun i ↦ W.unaryWeil (v' i : F)) = fun i ↦ W.unaryWeil (v (σ i) : F) from funext fun
        i ↦ by rw [hσ i], ← Equiv.prod_comp σ (fun i ↦ W.unaryWeil (v i : F))]
    · obtain ⟨i, j, hij, hrest, hpair⟩ := hb.exists_pair
      have hsplit : ∀ u : Fin (m + 2) → Fˣ, (∏ k : Fin (m + 2), W.unaryWeil (u k : F)) =
          (W.unaryWeil (u i : F) * W.unaryWeil (u j : F)) *
            ∏ k ∈ (Finset.univ.erase i).erase j, W.unaryWeil (u k : F) := fun u ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ W.unaryWeil (u k : F)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ W.unaryWeil (u k : F))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]
      rw [hsplit v, hsplit v', unaryWeil_mul_eq_of_equivalent_binary hW (v i) (v j) (v' i) (v' j)
        hpair]
      exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
        rw [hrest k (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1 (Finset.mem_erase.mp
          hk).1])
private theorem radical_weightedSumSquares_eq_bot_iff {ι : Type*} [Fintype ι] {w : ι → F} :
    (QuadraticMap.weightedSumSquares F w).radical = ⊥ ↔ ∀ i : ι, w i ≠ 0 := by
  rw [← Submodule.finrank_eq_zero, QuadraticForm.finrank_radical_of_equiv_weightedSumSquares
    (QuadraticMap.Equivalent.refl (QuadraticMap.weightedSumSquares F w)), Set.ncard_eq_zero]
  simp [Set.ext_iff]
private theorem quadraticWeil_of_equivalent_weightedSumSquares {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] (hW : IsLocalWeilFactor W) {Q :
    QuadraticForm F M} {w :
    ι → F} (hw : ∀ i : ι, w i ≠ 0) (heq : Q.Equivalent (QuadraticMap.weightedSumSquares F w)) :
    W.quadraticWeil Q = (∏ i : ι, W.unaryWeil (w i)) ∧ Q.radical = ⊥ := by
  classical
  obtain ⟨eIso⟩ := id heq
  have hrad_Q : Q.radical = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ eIso.injective
    (by simpa [radical_weightedSumSquares_eq_bot_iff.mpr hw, ← eIso.map_radical] using
      Submodule.mem_map_of_mem (f := eIso.toLinearMap) hx)
  let hex := @QuadraticForm.equivalent_weightedSumSquares F M _ (invertibleOfNonzero two_ne_zero) _
    _ _ Q
  let w₀ : Fin (Module.finrank F M) → F := Classical.choose hex
  have hw₀_eq : Q.Equivalent (QuadraticMap.weightedSumSquares F w₀) := Classical.choose_spec hex
  obtain ⟨e₀⟩ := id hw₀_eq
  have hw₀_ne : ∀ j, w₀ j ≠ 0 := radical_weightedSumSquares_eq_bot_iff.mp (by rw [← e₀.map_radical,
    hrad_Q, Submodule.map_bot])
  let σ : ι ≃ Fin (Module.finrank F M) := Fintype.equivFinOfCardEq (by rw [←
    Module.finrank_fintype_fun_eq_card F, eIso.toLinearEquiv.finrank_eq])
  have heq_u : (QuadraticMap.weightedSumSquares F fun j ↦ (Units.mk0 (w₀ j) (hw₀_ne j) :
    F)).Equivalent (QuadraticMap.weightedSumSquares F fun j ↦ (Units.mk0 (w (σ.symm j)) (hw (σ.symm
    j)) : F)) := hw₀_eq.symm.trans (heq.trans (TauCeti.equivalent_weightedSumSquares_comp w σ.symm))
  exact ⟨(prod_unaryWeil_eq_of_equivalent_units hW heq_u).trans (Equiv.prod_comp σ.symm (fun i ↦
    W.unaryWeil (w i))), hrad_Q⟩
private theorem exists_diag_ne_zero {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F
    M] (Q : QuadraticForm F M) (hrad : Q.radical = ⊥) : ∃ w : Fin (Module.finrank F M) → F, (∀ i, w
    i ≠
    0) ∧ Q.Equivalent (QuadraticMap.weightedSumSquares F w) := by
  obtain ⟨w, ⟨e⟩⟩ := @QuadraticForm.equivalent_weightedSumSquares F M _ (invertibleOfNonzero
    two_ne_zero) _ _ _ Q
  exact ⟨w, radical_weightedSumSquares_eq_bot_iff.mp (by rw [← e.map_radical, hrad,
    Submodule.map_bot]), ⟨e⟩⟩
/-- Explicit diagonal formula for `LocalWeilFactor.quadraticWeil` on `weightedSumSquares`. -/
theorem quadraticWeil_weightedSumSquares {ι : Type*} [Fintype ι] (hW : IsLocalWeilFactor W) {w : ι →
    F} (hw : ∀ i : ι, w i ≠ 0) : W.quadraticWeil (QuadraticMap.weightedSumSquares F w) = ∏ i : ι,
    W.unaryWeil (w i) := (quadraticWeil_of_equivalent_weightedSumSquares hW hw
    (QuadraticMap.Equivalent.refl _)).1
/-- Isometry invariance of `LocalWeilFactor.quadraticWeil` on nondegenerate quadratic forms. -/
theorem quadraticWeil_eq_of_equivalent {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [FiniteDimensional F M₁] [AddCommGroup M₂] [Module F M₂] [FiniteDimensional F M₂] (hW :
    IsLocalWeilFactor W) {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂} (hrad : Q₁.radical = ⊥)
    (heq : Q₁.Equivalent Q₂) : W.quadraticWeil Q₁ = W.quadraticWeil Q₂ := by
  obtain ⟨e₁₂⟩ := id heq
  obtain ⟨w₂, hw₂_ne, hw₂⟩ := exists_diag_ne_zero Q₂ (by rw [← e₁₂.map_radical, hrad,
    Submodule.map_bot])
  rw [(quadraticWeil_of_equivalent_weightedSumSquares hW hw₂_ne (heq.trans hw₂)).1,
    (quadraticWeil_of_equivalent_weightedSumSquares hW hw₂_ne hw₂).1]
/-- Orthogonal-sum multiplicativity of `LocalWeilFactor.quadraticWeil`. -/
theorem quadraticWeil_prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁] [FiniteDimensional F M₁]
    [AddCommGroup M₂] [Module F M₂] [FiniteDimensional F M₂] (hW : IsLocalWeilFactor W) {Q₁ :
    QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂} (hrad₁ : Q₁.radical = ⊥) (hrad₂ : Q₂.radical = ⊥)
    : W.quadraticWeil (Q₁.prod Q₂) = W.quadraticWeil Q₁ * W.quadraticWeil Q₂ := by
  obtain ⟨w₁, hw₁_ne, he₁⟩ := exists_diag_ne_zero Q₁ hrad₁
  obtain ⟨w₂, hw₂_ne, he₂⟩ := exists_diag_ne_zero Q₂ hrad₂
  have hprod_eq : (Q₁.prod Q₂).Equivalent (QuadraticMap.weightedSumSquares F (Sum.elim w₁ w₂)) :=
    (he₁.prod he₂).trans ⟨{ sumArrowEquiv _ _ F with
      map_app' := fun pq ↦ by simp [sumArrowEquiv, QuadraticMap.weightedSumSquares_apply] }⟩
  rw [(quadraticWeil_of_equivalent_weightedSumSquares hW (fun s ↦ Sum.casesOn s hw₁_ne hw₂_ne)
    hprod_eq).1, (quadraticWeil_of_equivalent_weightedSumSquares hW hw₁_ne he₁).1,
    (quadraticWeil_of_equivalent_weightedSumSquares hW hw₂_ne he₂).1, Fintype.prod_sum_type]
  rfl
/-- Metabolic triviality $\gamma_F(\psi \circ \langle c, -c \rangle) = 1$ for $c \ne 0$. -/
theorem quadraticWeil_hyperbolic_binary (hW : IsLocalWeilFactor W) {c : F} (hc : c ≠ 0) :
    W.quadraticWeil (QuadraticMap.weightedSumSquares F ![c, -c]) = 1 := by
  rw [quadraticWeil_weightedSumSquares hW (Fin.forall_fin_two.mpr ⟨hc, neg_ne_zero.mpr hc⟩),
    Fin.prod_univ_two]
  exact hW.2.2.2.1 c hc
/-- Binary norm-plane Hilbert ratio identity for `LocalWeilFactor.quadraticWeil`. -/
theorem quadraticWeil_hilbert_ratio (hW : IsLocalWeilFactor W) {c a : F} (hc : c ≠ 0) (ha : a ≠ 0) :
    W.quadraticWeil (QuadraticMap.weightedSumSquares F ![c, -a * c]) / W.quadraticWeil
    (QuadraticMap.weightedSumSquares F ![1, -a]) = W.hilbertSymbol c a := by
  rw [quadraticWeil_weightedSumSquares hW (Fin.forall_fin_two.mpr ⟨hc, mul_ne_zero (neg_ne_zero.mpr
    ha) hc⟩), quadraticWeil_weightedSumSquares hW (Fin.forall_fin_two.mpr ⟨one_ne_zero,
    neg_ne_zero.mpr ha⟩), Fin.prod_univ_two, Fin.prod_univ_two]
  exact hW.2.2.2.2 c a hc ha
private theorem hilbertSymbol_prod {ι : Type*} [Fintype ι] (hQ : IsQuadraticNormCharacter W) {a : F}
    (ha : a ≠ 0) (f : ι → F) (hf : ∀ i, f i ≠ 0) : W.hilbertSymbol (∏ i : ι, f i) a = ∏ i : ι,
    W.hilbertSymbol (f i) a := by
  classical
  suffices ∀ s : Finset ι, (∀ i ∈ s, f i ≠ 0) →
      W.hilbertSymbol (∏ i ∈ s, f i) a = ∏ i ∈ s, W.hilbertSymbol (f i) a from
    this Finset.univ fun i _ ↦ hf i
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty, ← QuadraticAlgebra.norm_one (a := a) (b := 0)]
    exact hQ.2.2.2 a ha 1 (by simp)
  | insert x s hx ih =>
    exact fun hs ↦ by rw [Finset.prod_insert hx, Finset.prod_insert hx, hQ.2.1 (f x) (∏ i ∈ s, f i)
      a (hs x (Finset.mem_insert_self x s)) (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hs i
      (Finset.mem_insert_of_mem hi)) ha, ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]
/-- **Perrin's Exact Local Hermitian Weil Factorization Theorem** (Perrin 1981, Thm. 3.4). -/
theorem gamma_hermitian_trace_eq {m : ℕ} (hW : IsLocalWeilFactor W) {a : F} (ha : a ≠ 0) {H : Matrix
    (Fin m) (Fin m) (QuadraticAlgebra F a 0)} (hH : H.IsHermitian) (hd : IsUnit H.det) :
    W.quadraticWeil (hermitianTraceQuadraticForm a H) = W.binaryNormWeil a ^ m * W.hermitianNormSign
    a H := by
  obtain ⟨P, c, hP, hc, hdiag⟩ := exists_conjTranspose_mul_diagonal ha hH hd
  have heq := hermitianTrace_equiv_diagonal hP hdiag
  have hw : ∀ s : Fin m ⊕ Fin m, Sum.elim c (fun j ↦ -a * c j) s ≠ 0 := fun s ↦
    Sum.casesOn s hc fun j ↦ mul_ne_zero (neg_ne_zero.mpr ha) (hc j)
  rw [(quadraticWeil_of_equivalent_weightedSumSquares hW hw heq).1, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.prod_mul_distrib]
  have hbn_ne : W.binaryNormWeil a ≠ 0 := mul_ne_zero (unaryWeil_ne_zero hW one_ne_zero)
    (unaryWeil_ne_zero hW (neg_ne_zero.mpr ha))
  have hterm : ∀ j : Fin m, W.unaryWeil (c j) * W.unaryWeil (-a * c j) = W.binaryNormWeil a *
    W.hilbertSymbol (c j) a := fun j ↦ mul_comm (W.binaryNormWeil a) _ ▸ (div_eq_iff hbn_ne).mp
    (hW.2.2.2.2 (c j) a (hc j) ha)
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← hilbertSymbol_prod hW.1 ha c hc, ← norm_det_mul_re_det_eq_prod_of_conjTranspose_diagonal hH
    hdiag]
  have hP_norm : QuadraticAlgebra.norm P.det ≠ 0 := isUnit_iff_ne_zero.mp (hP.map
    QuadraticAlgebra.norm)
  rw [hW.1.2.1 _ _ a hP_norm (det_re_ne_zero_of_isHermitian hH hd) ha, hW.1.2.2.2 a ha P.det
    hP_norm, one_mul, LocalWeilFactor.hermitianNormSign]
end LocalWeilTheory
/-- Standard split Hermitian hyperbolic plane $H_E = \mathrm{diag}(1, -1) \in M_2(E)$. -/
def splitHermitianHyperbolicPlane {F : Type*} [CommRing F] (a : F) : Matrix (Fin 2) (Fin 2)
    (QuadraticAlgebra F a 0) := Matrix.diagonal fun j ↦ algebraMap F _ (![1, -1] j)
/-- **Split Hermitian Hyperbolic-Plane Invariance** of the local Weil index. -/
theorem gamma_hermitian_splitHyperbolic {m : ℕ} {F : Type*} [Field F] [CharZero F] {W :
    LocalWeilFactor F} (hW : IsLocalWeilFactor W) {a : F} (ha : a ≠ 0) {H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F a 0)} (hH : H.IsHermitian) (hd : IsUnit H.det) : W.quadraticWeil
    (hermitianTraceQuadraticForm a ((Matrix.fromBlocks H 0 0 (splitHermitianHyperbolicPlane
    a)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)) = W.quadraticWeil
    (hermitianTraceQuadraticForm a H) := by
  let H₂ := (Matrix.fromBlocks H 0 0 (splitHermitianHyperbolicPlane a)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  have hH₂_herm : H₂.IsHermitian := (Matrix.isHermitian_fromBlocks_iff.mpr ⟨hH, by simp, by simp,
    isHermitian_diagonal_real a ![1, -1]⟩).submatrix finSumFinEquiv.symm
  have hdet₂ : H₂.det = -H.det := by
    rw [show H₂ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks H 0 0
      (splitHermitianHyperbolicPlane a)) from rfl, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₂₁]
    simp [splitHermitianHyperbolicPlane, Fin.prod_univ_two]
  change W.quadraticWeil (hermitianTraceQuadraticForm a H₂) = _
  rw [gamma_hermitian_trace_eq hW ha hH₂_herm (hdet₂ ▸ hd.neg),
    gamma_hermitian_trace_eq hW ha hH hd, pow_add, binaryNormWeil_sq_eq_hilbertSymbol hW ha,
    LocalWeilFactor.hermitianNormSign, LocalWeilFactor.hermitianNormSign, hdet₂,
    show (-H.det).re = (-1 : F) * H.det.re by simp,
    hW.1.2.1 (-1) H.det.re a (neg_ne_zero.mpr one_ne_zero) (det_re_ne_zero_of_isHermitian hH hd) ha,
    show W.binaryNormWeil a ^ m * W.hilbertSymbol (-1) a * (W.hilbertSymbol (-1) a *
      W.hilbertSymbol H.det.re a) = W.binaryNormWeil a ^ m * W.hilbertSymbol (-1) a ^ 2 *
      W.hilbertSymbol H.det.re a by ring,
    hilbertSymbol_sq_eq_one hW.1 (neg_ne_zero.mpr one_ne_zero) ha, mul_one]
/-- Archimedean real Weil eighth-root factor for $\psi_\infty(t) = e^{2\pi i t}$. -/
noncomputable def archimedeanWeilFactor : LocalWeilFactor ℝ := ⟨fun c ↦ if 0 < c then zetaEight else
    star zetaEight, fun c a ↦ if c < 0 ∧ a < 0 then -1 else 1⟩
/-- Canonical inhabited instance on `LocalWeilFactor ℝ` via `archimedeanWeilFactor`. -/
noncomputable scoped instance instInhabitedLocalWeilFactorReal : Inhabited (LocalWeilFactor ℝ) :=
    ⟨archimedeanWeilFactor⟩
/-- Rational restriction of `archimedeanWeilFactor` at the real place of $\mathbb{Q}$. -/
noncomputable def archimedeanRatWeilFactor : LocalWeilFactor ℚ := archimedeanWeilFactor.comap
    (Rat.castHom ℝ)
/-- Unconditional verification of Weil's local axioms for `archimedeanWeilFactor`. -/
theorem isLocalWeilFactor_archimedean : IsLocalWeilFactor archimedeanWeilFactor := by
  have hmul : zetaEight * star zetaEight = 1 := by
    rw [star_zetaEight, mul_inv_cancel₀ zetaEight_ne_zero]
  have hmul' : star zetaEight * zetaEight = 1 := by rw [mul_comm, hmul]
  have hneg_a : ∀ c : ℝ, c ≠ 0 →
      archimedeanWeilFactor.unaryWeil c * archimedeanWeilFactor.unaryWeil (-c) = 1 := fun c hc ↦ by
    rcases lt_or_gt_of_ne hc with hc_n | hc_p
    exacts [by simpa [archimedeanWeilFactor, not_lt.mpr hc_n.le, neg_pos.mpr hc_n] using hmul',
      by simpa [archimedeanWeilFactor, hc_p, not_lt.mpr (neg_neg_of_pos hc_p).le] using hmul]
  have hne_a : ∀ c : ℝ, c ≠ 0 → archimedeanWeilFactor.unaryWeil c ≠ 0 := fun c hc ↦
    left_ne_zero_of_mul_eq_one (hneg_a c hc)
  have hQ : IsQuadraticNormCharacter archimedeanWeilFactor :=
    isQuadraticNormCharacter_of_hilbertSymbol
      (fun x a hx ha ↦ by
        rw [TauCeti.hilbertSymbol_real]
        simp only [Units.val_mk0, archimedeanWeilFactor]
        by_cases h : x < 0 ∧ a < 0
        exacts [by simp [h], by simp [h]])
      TauCeti.hilbertSymbol_real_mul_left
  refine ⟨hQ, fun c _ ↦ ?_, fun c t _ ht ↦ ?_, hneg_a, fun c a hc ha ↦ four_term_of_mul hne_a hneg_a
    hc ha ?_⟩
  · by_cases hc : 0 < c
    · exact ⟨1, by simp [archimedeanWeilFactor, hc, weilEighthRootMod,
        show (1 : ZMod 8).val = 1 from rfl]⟩
    · refine ⟨7, ?_⟩
      simp only [archimedeanWeilFactor, hc, ite_false]
      rw [show (7 : ZMod 8) = -(1 : ZMod 8) by decide, weilEighthRootMod_neg, weilEighthRootMod]
      exact congrArg star (pow_one zetaEight).symm
  · simp only [archimedeanWeilFactor, mul_pos_iff_of_pos_right (sq_pos_of_ne_zero ht)]
  · rcases lt_or_gt_of_ne hc with hc_n | hc_p
    · rcases lt_or_gt_of_ne ha with ha_n | ha_p
      · simp only [archimedeanWeilFactor, not_lt.mpr hc_n.le, not_lt.mpr ha_n.le, zero_lt_one,
          mul_pos_of_neg_of_neg ha_n hc_n, hc_n, ha_n, and_self, ite_true, ite_false,
          star_zetaEight]
        have hz := zetaEight_ne_zero
        rw [show zetaEight * zetaEight * -1 = (-zetaEight ^ 4) * (zetaEight⁻¹ * zetaEight⁻¹) by
          field_simp, zetaEight_pow_four, neg_neg, one_mul]
      · simp only [archimedeanWeilFactor, not_lt.mpr hc_n.le, ha_p, zero_lt_one, not_lt.mpr
          (mul_neg_of_pos_of_neg ha_p hc_n).le, not_lt.mpr ha_p.le, and_false, ite_true, ite_false,
          hmul', hmul, mul_one]
    · simp only [archimedeanWeilFactor, hc_p, zero_lt_one, mul_pos_iff_of_pos_right hc_p, not_lt.mpr
        hc_p.le, false_and, ite_true, ite_false, mul_one]
private theorem isLocalWeilFactor_conjugate {F : Type*} [Field F] {W : LocalWeilFactor F} (hW :
    IsLocalWeilFactor W) : IsLocalWeilFactor ⟨fun c ↦ star (W.unaryWeil c), W.hilbertSymbol⟩ := by
  refine ⟨hW.1, fun c hc ↦ ?_, fun c t hc ht ↦ congrArg star (hW.2.2.1 c t hc ht), fun c hc ↦ ?_,
    fun c a hc ha ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hW.2.1 c hc
    exact ⟨-k, by simp [hk, weilEighthRootMod_neg]⟩
  · simp only [Complex.star_def, ← map_mul, hW.2.2.2.1 c hc, map_one]
  · simp only [Complex.star_def, ← map_mul, ← map_div₀, hW.2.2.2.2 c a hc ha]
    rcases hW.1.1 c a hc ha with h1 | hneg
    exacts [by simp [h1], by simp [hneg]]
private theorem isLocalWeilFactor_trivial (F : Type*) [Field F] :
    IsLocalWeilFactor (⟨fun _ ↦ 1, fun _ _ ↦ 1⟩ : LocalWeilFactor F) :=
  ⟨⟨fun _ _ _ _ ↦ Or.inl rfl, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
    fun _ _ ↦ ⟨0, by simp [weilEighthRootMod_zero]⟩, fun _ _ _ _ ↦ rfl, fun _ _ ↦ by simp,
    fun _ _ _ _ ↦ by simp⟩
/-- Local existence of `IsQuadraticNormCharacter` over every field. -/
theorem exists_isQuadraticNormCharacter (F : Type*) [Field F] : ∃ W : LocalWeilFactor F,
    IsQuadraticNormCharacter W := ⟨⟨fun _ ↦ 1, fun _ _ ↦ 1⟩, (isLocalWeilFactor_trivial F).1⟩
/-- Local existence of `IsLocalWeilFactor` over every field. -/
theorem exists_isLocalWeilFactor (F : Type*) [Field F] : ∃ W : LocalWeilFactor F, IsLocalWeilFactor
    W := ⟨⟨fun _ ↦ 1, fun _ _ ↦ 1⟩, isLocalWeilFactor_trivial F⟩
private theorem isLocalWeilFactor_comap {K F : Type*} [Field K] [Field F] (σ : K →+* F) {W :
    LocalWeilFactor F} (hW : IsLocalWeilFactor W) : IsLocalWeilFactor (W.comap σ) := by
  have hne : ∀ {x : K}, x ≠ 0 → σ x ≠ 0 := fun hx h0 ↦ hx ((map_eq_zero σ).mp h0)
  refine ⟨⟨fun x a hx ha ↦ hW.1.1 (σ x) (σ a) (hne hx) (hne ha),
    fun x y a hx hy ha ↦ by
      simpa [LocalWeilFactor.comap] using hW.1.2.1 (σ x) (σ y) (σ a) (hne hx) (hne hy) (hne ha),
    fun x a hx ha ↦ hW.1.2.2.1 (σ x) (σ a) (hne hx) (hne ha), fun a ha z hnz ↦ ?_⟩,
    fun c hc ↦ hW.2.1 (σ c) (hne hc),
    fun c t hc ht ↦ by simpa [LocalWeilFactor.comap] using hW.2.2.1 (σ c) (σ t) (hne hc) (hne ht),
    fun c hc ↦ by simpa [LocalWeilFactor.comap] using hW.2.2.2.1 (σ c) (hne hc),
    fun c a hc ha ↦ by simpa [LocalWeilFactor.comap] using hW.2.2.2.2 (σ c) (σ a) (hne hc) (hne ha)⟩
  have hnorm : σ z.norm = (⟨σ z.re, σ z.im⟩ : QuadraticAlgebra F (σ a) 0).norm := by
    simp [QuadraticAlgebra.norm_def]
  change W.hilbertSymbol (σ z.norm) (σ a) = 1
  exact hnorm.symm ▸ hW.1.2.2.2 (σ a) (hne ha) ⟨σ z.re, σ z.im⟩ (hnorm ▸ hne hnz)
/-- `archimedeanRatWeilFactor` satisfies `IsLocalWeilFactor` over $\mathbb{Q}$. -/
theorem isLocalWeilFactor_archimedeanRat : IsLocalWeilFactor archimedeanRatWeilFactor :=
    isLocalWeilFactor_comap (Rat.castHom ℝ) isLocalWeilFactor_archimedean
/-- **Archimedean Real Signature Formula** (Lion–Vergne 1980, Thm. 1.6.11). -/
theorem archimedean_quadraticWeil_signature {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {Q : QuadraticForm ℝ M} (hrad : Q.radical = ⊥) :
    archimedeanWeilFactor.quadraticWeil Q = zetaEight ^ ((sigPos Q : ℤ) - (sigNeg Q : ℤ)) := by
  have heq := QuadraticForm.equivalent_realSignatureForm Q
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad)
  rw [QuadraticForm.realSignatureForm_def] at heq
  have hw : ∀ s : Fin (sigPos Q) ⊕ Fin (sigNeg Q), Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) s ≠
    0 := fun s ↦ Sum.casesOn s (fun _ ↦ one_ne_zero) (fun _ ↦ neg_ne_zero.mpr one_ne_zero)
  rw [(quadraticWeil_of_equivalent_weightedSumSquares isLocalWeilFactor_archimedean hw heq).1,
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, archimedeanWeilFactor, zero_lt_one, ite_true, not_lt.mpr
    (by norm_num : (-1 : ℝ) ≤ 0), ite_false, star_zetaEight, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, zpow_sub₀ zetaEight_ne_zero, zpow_natCast, div_eq_mul_inv, inv_pow]
/-- Canonical diagonal Hermitian Gram matrix of signature $(p, q)$ over $\mathbb{C}$. -/
def archimedeanSignatureGram (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) (QuadraticAlgebra ℝ (-1)
    0) := Matrix.diagonal (fun j ↦ algebraMap ℝ _ (if j.val < p then (1 : ℝ) else -1))
/-- **Archimedean Unitary Signature & Sign Theorem**: signature $2(p - q)$ and sign $(-1)^q$. -/
theorem archimedean_hermitian_weil_eq (p q : ℕ) : ((sigPos (hermitianTraceQuadraticForm (-1 : ℝ)
    (archimedeanSignatureGram p q)) : ℤ) - (sigNeg (hermitianTraceQuadraticForm (-1 : ℝ)
    (archimedeanSignatureGram p q)) : ℤ) = 2 * ((p : ℤ) - (q : ℤ))) ∧
    archimedeanWeilFactor.binaryNormWeil (-1) = Complex.I ∧ archimedeanWeilFactor.hermitianNormSign
    (-1) (archimedeanSignatureGram p q) = (-1 : ℂ) ^ q ∧ archimedeanWeilFactor.quadraticWeil
    (hermitianTraceQuadraticForm (-1 : ℝ) (archimedeanSignatureGram p q)) = Complex.I ^ (p + q) *
    (-1 : ℂ) ^ q ∧ archimedeanWeilFactor.quadraticWeil (hermitianTraceQuadraticForm (-1 : ℝ)
    (archimedeanSignatureGram p q)) = zetaEight ^ (2 * ((p : ℤ) - (q : ℤ))) := by
  classical
  let H := archimedeanSignatureGram p q
  let Q := hermitianTraceQuadraticForm (-1 : ℝ) H
  let c : Fin (p + q) → ℝ := fun j ↦ if j.val < p then 1 else -1
  have hc_ne : ∀ j, c j ≠ 0 := fun j ↦
    (em (j.val < p)).elim (fun hj ↦ by simp [c, hj]) (fun hj ↦ by simp [c, hj])
  have heq : Q.Equivalent (QuadraticMap.weightedSumSquares ℝ (Sum.elim c (fun j ↦ -(-1 : ℝ) * c j)))
    := hermitianTrace_equiv_diagonal (by simp : IsUnit (1 : Matrix (Fin (p + q)) (Fin (p + q))
    (QuadraticAlgebra ℝ (-1) 0)).det) (by simp [H, archimedeanSignatureGram, c] : (1 : Matrix _ _
    _)ᴴ * H * 1 = _)
  rw [show Sum.elim c (fun j ↦ -(-1 : ℝ) * c j) = Sum.elim c c from funext fun s ↦ Sum.casesOn s
    (fun _ ↦ rfl) (fun _ ↦ by simp)] at heq
  have hc_sum : c = Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin q ↦ (-1 : ℝ)) ∘
      finSumFinEquiv.symm := funext fun j ↦ by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective j
    exacts [by simp [c, i.isLt], by simp [c]]
  have heq_real : (QuadraticMap.weightedSumSquares ℝ c).Equivalent (QuadraticForm.realSignatureForm
    p q) := hc_sum ▸ QuadraticForm.realSignatureForm_def p q ▸
    (TauCeti.equivalent_weightedSumSquares_comp (Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin q ↦
    (-1 : ℝ))) finSumFinEquiv.symm).symm
  have hsig_diff : (sigPos Q : ℤ) - (sigNeg Q : ℤ) = 2 * ((p : ℤ) - (q : ℤ)) := by
    have hp2 : Q.Equivalent ((QuadraticForm.realSignatureForm p q).prod
        (QuadraticForm.realSignatureForm p q)) := heq.trans (QuadraticMap.Equivalent.trans
      ⟨{ (sumArrowEquiv _ _ ℝ).symm with
        map_app' := fun f ↦ by simp [sumArrowEquiv, QuadraticMap.weightedSumSquares_apply] }⟩
      (heq_real.prod heq_real))
    rw [hp2.sigPos_eq, hp2.sigNeg_eq, QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod,
      QuadraticForm.sigPos_realSignatureForm, QuadraticForm.sigNeg_realSignatureForm]
    push_cast
    ring
  have hbn : archimedeanWeilFactor.binaryNormWeil (-1) = Complex.I := by
    simp [LocalWeilFactor.binaryNormWeil, archimedeanWeilFactor, ← sq, zetaEight_sq]
  have hdet_re : H.det.re = (-1 : ℝ) ^ q := by
    rw [show H = Matrix.diagonal (fun j ↦ algebraMap ℝ _ (c j)) from rfl, Matrix.det_diagonal, ←
      map_prod, show ∀ r : ℝ, (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0) r).re = r from fun _ ↦ by
      simp, hc_sum]
    dsimp only [Function.comp_def]
    rw [Equiv.prod_comp finSumFinEquiv.symm, Fintype.prod_sum_type]
    simp
  have hsign : archimedeanWeilFactor.hermitianNormSign (-1) H = (-1 : ℂ) ^ q :=
    (Nat.even_or_odd q).elim
      (fun hqe ↦ by norm_num [LocalWeilFactor.hermitianNormSign, hdet_re, archimedeanWeilFactor,
        hqe.neg_one_pow])
      (fun hqo ↦ by norm_num [LocalWeilFactor.hermitianNormSign, hdet_re, archimedeanWeilFactor,
        hqo.neg_one_pow])
  have hH_herm : H.IsHermitian := isHermitian_diagonal_real (-1) c
  have hH_det : IsUnit H.det := det_eq_algebraMap_re_of_isHermitian hH_herm ▸ hdet_re ▸ IsUnit.map
    (algebraMap ℝ _) (isUnit_iff_ne_zero.mpr (pow_ne_zero q (by norm_num)))
  have hrad : Q.radical = ⊥ := (quadraticWeil_of_equivalent_weightedSumSquares
    isLocalWeilFactor_archimedean (fun s ↦ Sum.casesOn s hc_ne hc_ne) heq).2
  exact ⟨hsig_diff, hbn, hsign, by rw [gamma_hermitian_trace_eq
      isLocalWeilFactor_archimedean (by norm_num) hH_herm hH_det, hbn, hsign],
    by rw [archimedean_quadraticWeil_signature hrad, hsig_diff]⟩
/-- **Sign-Discrepancy Sharpness Theorem**: at $q = 2$, $(-1)^2 = +1 \ne (-1)^{q(q-1)/2} = -1$. -/
theorem hermitianNormSign_ne_orthogonal_two : archimedeanWeilFactor.hermitianNormSign (-1)
    (archimedeanSignatureGram 0 2) = 1 ∧ archimedeanWeilFactor.hermitianNormSign (-1)
    (archimedeanSignatureGram 0 2) ≠ (-1 : ℂ) ^ (2 * (2 - 1) / 2) := by
  rw [(archimedean_hermitian_weil_eq 0 2).2.2.1]
  norm_num
/-- Odd-prime tame $p$-adic Weil eighth-root factor and Hilbert symbol on $\mathbb{Q}_p$. -/
noncomputable def padicTameWeilFactor (p : ℕ) [hfp : Fact p.Prime] : LocalWeilFactor ℚ_[p] := ⟨fun c
    ↦ @dite _ (c = 0) (Classical.propDecidable _) (fun _ ↦ 1) fun hc ↦ @ite _ (Even c.valuation)
    (Classical.propDecidable _) 1 ((((TauCeti.hilbertSymbol (Units.mk0 c hc) (Units.mk0 (p : ℚ_[p])
    (Nat.cast_ne_zero.mpr hfp.out.ne_zero)) : ℤˣ) : ℤ) : ℂ) * if TauCeti.hilbertSymbol (-1 : ℚ_[p]ˣ)
    (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hfp.out.ne_zero)) = 1 then 1 else Complex.I), fun c
    a ↦ @dite _ (c = 0) (Classical.propDecidable _) (fun _ ↦ 1) fun hc ↦ @dite _ (a = 0)
    (Classical.propDecidable _) (fun _ ↦ 1) fun ha ↦ (((TauCeti.hilbertSymbol (Units.mk0 c hc)
    (Units.mk0 a ha) : ℤˣ) : ℤ) : ℂ)⟩
/-- Concrete $3$-adic tame Weil factor restricted to $\mathbb{Q}$ (`p = 3`). -/
noncomputable def padicThreeWeilFactor : LocalWeilFactor ℚ := (padicTameWeilFactor 3).comap
    (algebraMap ℚ ℚ_[3])
private theorem padic_valuation_neg {p : ℕ} [hfp : Fact p.Prime] (x : ℚ_[p]) : (-x).valuation =
    x.valuation := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm : (p : ℝ) ^ (-(-x).valuation) = (p : ℝ) ^ (-x.valuation) := by
      rw [← Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hx), norm_neg,
        Padic.norm_eq_zpow_neg_valuation hx]
    have hinj := (zpow_right_inj₀ (Nat.cast_pos.mpr hfp.out.pos : (0 : ℝ) < p) (by exact_mod_cast
      hfp.out.ne_one : (p : ℝ) ≠ 1)).mp hnorm
    omega
private theorem hilbertSymbol_eq_one_of_even_val {p : ℕ} [hfp : Fact p.Prime] (hp : p ≠ 2) {u v :
    ℚ_[p]ˣ} (hu : Even (u : ℚ_[p]).valuation) (hv : Even (v : ℚ_[p]).valuation) :
    TauCeti.hilbertSymbol u v = 1 := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨m, hm⟩ := hv
  obtain ⟨u₀, hu₀⟩ := Padic.exists_eq_zpow_valuation_mul u.ne_zero
  obtain ⟨v₀, hv₀⟩ := Padic.exists_eq_zpow_valuation_mul v.ne_zero
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hfp.out.ne_zero
  let π : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) hp0
  let emb : ℤ_[p]ˣ → ℚ_[p]ˣ := fun w ↦
    Units.map (Subring.subtype (ValuativeRel.valuation ℚ_[p]).integer).toMonoidHom
      (Units.map (_root_.Padic.integerRingEquiv p).symm.toRingHom.toMonoidHom w)
  have hfac : ∀ (w : ℚ_[p]ˣ) (w₀ : ℤ_[p]ˣ) (n : ℤ),
      (w : ℚ_[p]) = (p : ℚ_[p]) ^ (w : ℚ_[p]).valuation * w₀ → (w : ℚ_[p]).valuation = n + n →
      w = emb w₀ * (π ^ n) ^ 2 := fun w w₀ n hw hn ↦ Units.ext (by
    rw [hw, hn, zpow_add₀ hp0]
    simp [emb, π, sq]
    ring)
  rw [hfac u u₀ k hu₀ hk, hfac v v₀ m hv₀ hm, TauCeti.hilbertSymbol_mul_sq_left,
    TauCeti.hilbertSymbol_mul_sq_right]
  exact TauCeti.hilbertSymbol_units_map_eq_one (_root_.Padic.isUnit_two_integerRing hp) _ _
/-- **Tame $p$-adic Local Weil Theorem** for odd primes $p$ on `padicTameWeilFactor p`. -/
theorem isLocalWeilFactor_padicTame {p : ℕ} [hfp : Fact p.Prime] (hp : p ≠ 2) : IsLocalWeilFactor
    (padicTameWeilFactor p) := by
  classical
  let W := padicTameWeilFactor p
  have hQ : IsQuadraticNormCharacter W := isQuadraticNormCharacter_of_hilbertSymbol (fun x a hx ha ↦
    by simp [W, padicTameWeilFactor, hx, ha]) (fun u v b ↦ TauCeti.hilbertSymbol_mul_left
    two_ne_zero b u v)
  let π : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hfp.out.ne_zero)
  let φ : ℤˣ →* ℂ := { toFun := fun u ↦ ((u : ℤ) : ℂ), map_one' := by simp, map_mul' := by simp }
  have hφ_sq : ∀ u : ℤˣ, φ u ^ 2 = 1 := fun u ↦
    (Int.units_eq_one_or u).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h, φ])
  let gp : ℂ := if TauCeti.hilbertSymbol (-1 : ℚ_[p]ˣ) π = 1 then 1 else Complex.I
  have hgp_sq : gp ^ 2 = φ (TauCeti.hilbertSymbol (-1 : ℚ_[p]ˣ) π) := (Int.units_eq_one_or
    (TauCeti.hilbertSymbol (-1 : ℚ_[p]ˣ) π)).elim (fun h1 ↦ by simp [gp, h1]) (fun h1 ↦ by simp [gp,
    h1, φ])
  have hun : ∀ {x : ℚ_[p]} (hx : x ≠ 0), W.unaryWeil x = @ite _ (Even x.valuation)
      (Classical.propDecidable _) 1 (φ (TauCeti.hilbertSymbol (Units.mk0 x hx) π) * gp) :=
    fun {x} hx ↦ by simp [W, padicTameWeilFactor, φ, hx, π, gp]
  have hhs : ∀ {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0),
      W.hilbertSymbol x y = φ (TauCeti.hilbertSymbol (Units.mk0 x hx) (Units.mk0 y hy)) :=
    fun {x y} hx hy ↦ by simp [W, padicTameWeilFactor, φ, hx, hy]
  have hv_pi_inv : ((π⁻¹ : ℚ_[p]ˣ) : ℚ_[p]).valuation = -1 := by
    have hmul := Padic.valuation_mul π.ne_zero (π⁻¹).ne_zero
    rw [show (π : ℚ_[p]) * (π⁻¹ : ℚ_[p]ˣ) = 1 from π.val_inv, Padic.valuation_one, show (π :
      ℚ_[p]).valuation = 1 from Padic.valuation_p] at hmul
    omega
  have hshift : ∀ {w : ℚ_[p]ˣ}, Odd (w : ℚ_[p]).valuation →
      ∃ w₀ : ℚ_[p]ˣ, Even (w₀ : ℚ_[p]).valuation ∧ w = w₀ * π := fun {w} ⟨k, hk⟩ ↦ by
    refine ⟨w * π⁻¹, ⟨k, ?_⟩, by simp⟩
    rw [Units.val_mul, Padic.valuation_mul w.ne_zero (π⁻¹).ne_zero, hv_pi_inv, hk]
    omega
  have hneg_p : ∀ c : ℚ_[p], c ≠ 0 → W.unaryWeil c * W.unaryWeil (-c) = 1 := fun c hc ↦ by
    rw [hun hc, hun (neg_ne_zero.mpr hc), padic_valuation_neg]
    by_cases hev : Even c.valuation
    · simp [hev]
    · simp only [hev, ite_false, show Units.mk0 (-c) (neg_ne_zero.mpr hc) = (-1 : ℚ_[p]ˣ) *
        Units.mk0 c hc from Units.ext (by simp), TauCeti.hilbertSymbol_mul_left two_ne_zero,
        map_mul]
      rw [show φ (TauCeti.hilbertSymbol (Units.mk0 c hc) π) * gp *
        (φ (TauCeti.hilbertSymbol (-1) π) * φ (TauCeti.hilbertSymbol (Units.mk0 c hc) π) * gp) =
        φ (TauCeti.hilbertSymbol (Units.mk0 c hc) π) ^ 2 *
          (φ (TauCeti.hilbertSymbol (-1) π) * gp ^ 2) by ring,
        hφ_sq, hgp_sq, ← sq, hφ_sq, mul_one]
  have hne_p : ∀ c : ℚ_[p], c ≠ 0 → W.unaryWeil c ≠ 0 := fun c hc ↦
    left_ne_zero_of_mul_eq_one (hneg_p c hc)
  have hev_left : ∀ {c a : ℚ_[p]} (hc : c ≠ 0) (ha : a ≠ 0), Even c.valuation →
      W.unaryWeil c * W.unaryWeil a =
        W.unaryWeil 1 * W.unaryWeil (a * c) * W.hilbertSymbol c a := fun {c a} hc ha hvc ↦ by
    have hac : a * c ≠ 0 := mul_ne_zero ha hc
    let uc := Units.mk0 c hc
    let ua := Units.mk0 a ha
    rw [hun hc, hun ha, hun one_ne_zero, hun hac, hhs hc ha]
    simp only [hvc, Padic.valuation_one, Even.zero, ite_true, one_mul, Padic.valuation_mul ha hc]
    rcases Int.even_or_odd a.valuation with hva | hva
    · simp only [hva, hva.add hvc, ite_true, one_mul, hilbertSymbol_eq_one_of_even_val hp (u :=
        Units.mk0 c hc) (v := Units.mk0 a ha) hvc hva, map_one]
    · obtain ⟨a₀, ha₀, hua_eq⟩ := hshift (w := ua) (by simpa [ua] using hva)
      simp only [Int.not_even_iff_odd.mpr hva, Int.not_even_iff_odd.mpr (hva.add_even hvc),
        ite_false, show Units.mk0 (a * c) hac = ua * uc from Units.ext (by simp [ua, uc])]
      have hrel : TauCeti.hilbertSymbol uc ua = TauCeti.hilbertSymbol uc π := by
        rw [hua_eq, TauCeti.hilbertSymbol_mul_right two_ne_zero, hilbertSymbol_eq_one_of_even_val hp
          (u := uc) (v := a₀) hvc ha₀, one_mul]
      rw [TauCeti.hilbertSymbol_mul_left two_ne_zero, map_mul, hrel,
        show (φ (TauCeti.hilbertSymbol ua π) * φ (TauCeti.hilbertSymbol uc π) * gp) *
          φ (TauCeti.hilbertSymbol uc π) =
          φ (TauCeti.hilbertSymbol ua π) * φ (TauCeti.hilbertSymbol uc π) ^ 2 * gp by ring,
        hφ_sq, mul_one]
  refine ⟨hQ, fun c hc ↦ ?_, fun c t hc ht ↦ ?_, hneg_p, fun c a hc ha ↦ four_term_of_mul hne_p
    hneg_p hc ha ?_⟩
  · rw [hun hc]
    by_cases hev : Even c.valuation
    · exact ⟨0, by simp [hev, weilEighthRootMod_zero]⟩
    · simp only [hev, ite_false]
      rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (Units.mk0 c hc) π) with hs | hs
      all_goals by_cases h1 : TauCeti.hilbertSymbol (-1 : ℚ_[p]ˣ) π = 1
      exacts [⟨0, by simp [hs, gp, h1, weilEighthRootMod_zero, φ]⟩, ⟨2, by simp [hs, gp, h1, φ]⟩,
        ⟨4, by simp [hs, gp, h1, φ]⟩,
        ⟨6, by
          simp [hs, gp, h1, φ, weilEighthRootMod, show (6 : ZMod 8).val = 6 from rfl,
            zetaEight_pow_six]⟩]
  · have hct : c * t ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 ht)
    have hev_iff : Even (c * t ^ 2).valuation ↔ Even c.valuation := by
      rw [Padic.valuation_mul hc (pow_ne_zero 2 ht), Padic.valuation_pow, Nat.cast_ofNat]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - t.valuation, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + t.valuation, by omega⟩⟩
    rw [hun hct, hun hc, show Units.mk0 (c * t ^ 2) hct = Units.mk0 c hc * Units.mk0 t ht ^ 2 from
      Units.ext (by simp [sq])]
    by_cases hev : Even c.valuation
    exacts [by simp [hev, hev_iff.mpr hev], by simp [hev, mt hev_iff.mp hev]]
  · rcases Int.even_or_odd c.valuation with hvc | hvc
    · exact hev_left hc ha hvc
    · rcases Int.even_or_odd a.valuation with hva | hva
      · rw [mul_comm (W.unaryWeil c), mul_comm a c, hQ.2.2.1 c a hc ha]
        exact hev_left ha hc hva
      · have hac : a * c ≠ 0 := mul_ne_zero ha hc
        let uc := Units.mk0 c hc
        let ua := Units.mk0 a ha
        obtain ⟨c₀, hc₀, huc_eq⟩ := hshift (w := uc) (by simpa [uc] using hvc)
        obtain ⟨a₀, ha₀, hua_eq⟩ := hshift (w := ua) (by simpa [ua] using hva)
        have hpi_self : TauCeti.hilbertSymbol π π = TauCeti.hilbertSymbol (-1 : ℚ_[p]ˣ) π :=
          (TauCeti.hilbertSymbol_self π).trans (TauCeti.hilbertSymbol_comm π (-1))
        rw [hun hc, hun ha, hun one_ne_zero, hun hac, hhs hc ha]
        simp only [Int.not_even_iff_odd.mpr hvc, Int.not_even_iff_odd.mpr hva, Padic.valuation_one,
          Even.zero, Padic.valuation_mul ha hc, hva.add_odd hvc, ite_true, ite_false, one_mul]
        have h3 : TauCeti.hilbertSymbol (c₀ * π) (a₀ * π) = TauCeti.hilbertSymbol c₀ π *
          (TauCeti.hilbertSymbol a₀ π * TauCeti.hilbertSymbol (-1) π) := by
          rw [TauCeti.hilbertSymbol_mul_right two_ne_zero, TauCeti.hilbertSymbol_mul_left
            two_ne_zero, TauCeti.hilbertSymbol_mul_left two_ne_zero,
            hilbertSymbol_eq_one_of_even_val hp hc₀ ha₀, one_mul, TauCeti.hilbertSymbol_comm π a₀,
            hpi_self]
          ac_rfl
        change (φ (TauCeti.hilbertSymbol uc π) * gp) * (φ (TauCeti.hilbertSymbol ua π) * gp) = φ
          (TauCeti.hilbertSymbol uc ua)
        rw [huc_eq, hua_eq, h3, TauCeti.hilbertSymbol_mul_left two_ne_zero,
          TauCeti.hilbertSymbol_mul_left two_ne_zero, hpi_self, map_mul, map_mul, map_mul, map_mul,
          show φ (TauCeti.hilbertSymbol c₀ π) * φ (TauCeti.hilbertSymbol (-1) π) * gp * (φ
          (TauCeti.hilbertSymbol a₀ π) * φ (TauCeti.hilbertSymbol (-1) π) * gp) = φ
          (TauCeti.hilbertSymbol c₀ π) * φ (TauCeti.hilbertSymbol a₀ π) * φ (TauCeti.hilbertSymbol
          (-1) π) ^ 2 * gp ^ 2 by ring, hφ_sq, hgp_sq]
        ring
/-- Ground verification and full field distinctness for `padicThreeWeilFactor`. -/
theorem isLocalWeilFactor_padicThree : IsLocalWeilFactor padicThreeWeilFactor ∧
    padicThreeWeilFactor.binaryNormWeil (-3) = -Complex.I ∧ padicThreeWeilFactor.unaryWeil ≠
    archimedeanRatWeilFactor.unaryWeil ∧ padicThreeWeilFactor.hilbertSymbol ≠
    archimedeanRatWeilFactor.hilbertSymbol := by
  classical
  have hf3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbn : padicThreeWeilFactor.binaryNormWeil (-3) = -Complex.I := by
    have h3ne : (3 : ℚ_[3]) ≠ 0 := by norm_num
    let π3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) h3ne
    have hn1 : TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) π3 = -1 :=
      _root_.Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three 3 rfl
    dsimp only [padicThreeWeilFactor, LocalWeilFactor.comap, LocalWeilFactor.binaryNormWeil,
      padicTameWeilFactor]
    rw [neg_neg, map_one, show algebraMap ℚ ℚ_[3] 3 = (3 : ℚ_[3]) by norm_num]
    simp [Padic.valuation_one, h3ne, show Units.mk0 (3 : ℚ_[3]) _ = π3 from rfl,
      TauCeti.hilbertSymbol_comm π3 (-1), hn1]
  refine ⟨isLocalWeilFactor_comap _ (isLocalWeilFactor_padicTame (by decide)), hbn, fun h ↦ ?_, fun
    h ↦ ?_⟩
  · have h1 := congrFun h 1
    simp only [padicThreeWeilFactor, archimedeanRatWeilFactor, LocalWeilFactor.comap,
      padicTameWeilFactor, archimedeanWeilFactor, map_one, one_ne_zero, dite_false,
      Padic.valuation_one, Even.zero, zero_lt_one, ite_true] at h1
    exact absurd (congrArg Complex.im (h1 ▸ zetaEight_sq)) (by simp)
  · have hm := congrFun (congrFun h (-1)) (-1)
    have hneg_ne : (-1 : ℚ_[3]) ≠ 0 := by norm_num
    have h11 : TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) (-1 : ℚ_[3]ˣ) = 1 :=
      hilbertSymbol_eq_one_of_even_val (by decide) (by simp [padic_valuation_neg,
      Padic.valuation_one]) (by simp [padic_valuation_neg, Padic.valuation_one])
    simp only [padicThreeWeilFactor, archimedeanRatWeilFactor, LocalWeilFactor.comap,
      padicTameWeilFactor, archimedeanWeilFactor, map_neg, map_one, hneg_ne, dite_false, show
      Units.mk0 (-1 : ℚ_[3]) hneg_ne = (-1 : ℚ_[3]ˣ) from Units.ext rfl, h11] at hm
    norm_num at hm
/-! ### 4. Global Number-Field Weil Reciprocity and Concrete Reciprocal Realizations -/
/-- Place-indexed global Hermitian Weil family over an arbitrary number field `F`. -/
structure GlobalWeilFactor (F : Type*) [Field F] [NumberField F] where
  /-- Global quadratic extension parameter $a \in F$. -/
  radicand : F
  /-- Place-indexed family of local Weil factors over `InfinitePlace F ⊕ FinitePlace F`. -/
  placeFactor : NumberField.InfinitePlace F ⊕ NumberField.FinitePlace F → LocalWeilFactor F
/-- Placewise Hermitian trace Weil factor $\gamma_{F_v}(\psi_v \circ q_H) \in \mathbb{C}$. -/
noncomputable def GlobalWeilFactor.hermitianPlaceWeil {m : ℕ} {F : Type*} [Field F] [NumberField F]
    (G : GlobalWeilFactor F) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F G.radicand 0)) (v :
    NumberField.InfinitePlace F ⊕ NumberField.FinitePlace F) : ℂ := (G.placeFactor v).quadraticWeil
    (hermitianTraceQuadraticForm G.radicand H)
/-- Placewise Hermitian norm sign $\varepsilon_v(H) = ((\det H)_{\mathrm{re}}, a)_{F_v}$. -/
def GlobalWeilFactor.hermitianPlaceSign {m : ℕ} {F : Type*} [Field F] [NumberField F] (G :
    GlobalWeilFactor F) (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F G.radicand 0)) (v :
    NumberField.InfinitePlace F ⊕ NumberField.FinitePlace F) : ℂ := (G.placeFactor
    v).hermitianNormSign G.radicand H
/-- Finite multiplicative support together with unit global product $\prod'_v f(v) = 1$. -/
def HasUnitAdelicProduct {ι : Type*} (f : ι → ℂ) : Prop := f.HasFiniteMulSupport ∧ (∏ᶠ v, f v) = 1
/-- Concrete non-constant two-point family satisfying `HasUnitAdelicProduct`. -/
theorem exists_hasUnitAdelicProduct : ∃ f : Bool → ℂ, HasUnitAdelicProduct f :=
    ⟨fun b ↦ if b then Complex.I else -Complex.I, Set.toFinite _,
      (finprod_eq_prod_of_fintype _).trans (by simp)⟩
/-- Adelic global Weil reciprocity axioms over a number field `F`. -/
def IsGlobalWeilFactor {F : Type*} [Field F] [NumberField F] (G : GlobalWeilFactor F) : Prop :=
    G.radicand ≠ 0 ∧ (∀ v, IsLocalWeilFactor (G.placeFactor v)) ∧ HasUnitAdelicProduct (fun v ↦
    (G.placeFactor v).binaryNormWeil G.radicand) ∧ (∀ x : F, x ≠ 0 → HasUnitAdelicProduct (fun v ↦
    (G.placeFactor v).hilbertSymbol x G.radicand))
/-- Unconditional existence of `IsGlobalWeilFactor` over every number field `F`. -/
theorem exists_isGlobalWeilFactor (F : Type*) [Field F] [NumberField F] : ∃ G : GlobalWeilFactor F,
    IsGlobalWeilFactor G := ⟨⟨2, fun _ ↦ ⟨fun _ ↦ 1, fun _ _ ↦ 1⟩⟩, two_ne_zero, fun _ ↦
    isLocalWeilFactor_trivial F, ⟨Set.finite_empty.subset (by simp
    [LocalWeilFactor.binaryNormWeil]), by simp [LocalWeilFactor.binaryNormWeil]⟩, fun _ _ ↦
    ⟨Set.finite_empty.subset (by simp), by simp⟩⟩
section GlobalWeilTheory
variable {m : ℕ} {F : Type*} [Field F] [NumberField F]
private theorem isGlobalWeilFactor_conjugate {G : GlobalWeilFactor F} (hG : IsGlobalWeilFactor G) :
    IsGlobalWeilFactor ⟨G.radicand, fun v ↦ ⟨fun c ↦ star ((G.placeFactor v).unaryWeil c),
    (G.placeFactor v).hilbertSymbol⟩⟩ := by
  have hbn : (fun v ↦ (⟨fun c ↦ star ((G.placeFactor v).unaryWeil c),
      (G.placeFactor v).hilbertSymbol⟩ : LocalWeilFactor F).binaryNormWeil G.radicand) =
      fun v ↦ (starRingEnd ℂ).toMonoidHom ((G.placeFactor v).binaryNormWeil G.radicand) :=
    funext fun v ↦ by simp [LocalWeilFactor.binaryNormWeil]
  refine ⟨hG.1, fun v ↦ isLocalWeilFactor_conjugate (hG.2.1 v), ⟨hbn ▸ hG.2.2.1.1.subset fun v hv h1
    ↦ hv (by simp [h1]), ?_⟩, hG.2.2.2⟩
  rw [hbn, ← (starRingEnd ℂ).toMonoidHom.map_finprod hG.2.2.1.1, hG.2.2.1.2, map_one]
/-- At any locally split place $v$, the local Hermitian norm sign $\varepsilon_v(H)$ equals $+1$. -/
theorem hermitianPlaceSign_eq_one_of_isSquare {K : Type*} [Field K] {G : GlobalWeilFactor F} {W :
    LocalWeilFactor K} (hQ : IsQuadraticNormCharacter W) (σ : F →+* K) {H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra F G.radicand 0)} (ha : G.radicand ≠ 0) (hH : H.IsHermitian) (hd : IsUnit
    H.det) {v : NumberField.InfinitePlace F ⊕ NumberField.FinitePlace F} (hv : G.placeFactor v =
    W.comap σ) (hsq : IsSquare (σ G.radicand)) : G.hermitianPlaceSign H v = 1 := by
  simp only [GlobalWeilFactor.hermitianPlaceSign, LocalWeilFactor.hermitianNormSign, hv,
    LocalWeilFactor.comap]
  exact hilbertSymbol_eq_one_of_isSquare hQ (fun h0 ↦ det_re_ne_zero_of_isHermitian hH hd
    ((map_eq_zero σ).mp h0)) (fun h0 ↦ ha ((map_eq_zero σ).mp h0)) hsq
/-- Global Hermitian norm-sign parity over a number field `F`: $\prod'_v \varepsilon_v(H) = 1$. -/
theorem prod_global_hermitian_normSign_eq_one {G : GlobalWeilFactor F} (hG : IsGlobalWeilFactor G)
    {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F G.radicand 0)} (hH : H.IsHermitian) (hd : IsUnit
    H.det) : (∏ᶠ v, G.hermitianPlaceSign H v) = 1 := (hG.2.2.2 H.det.re
    (det_re_ne_zero_of_isHermitian hH hd)).2
/-- **Global Hermitian Weil Product Reciprocity**: finite support and $\prod_v \gamma_v = 1$. -/
theorem prod_global_hermitian_weil_eq_one {G : GlobalWeilFactor F} (hG : IsGlobalWeilFactor G) {H :
    Matrix (Fin m) (Fin m) (QuadraticAlgebra F G.radicand 0)} (hH : H.IsHermitian) (hd : IsUnit
    H.det) : HasUnitAdelicProduct (G.hermitianPlaceWeil H) ∧ (∏ᶠ v, G.hermitianPlaceWeil H v) = 1 :=
    by
  have hfin_pow : (fun v ↦ (G.placeFactor v).binaryNormWeil G.radicand ^ m).HasFiniteMulSupport :=
    hG.2.2.1.1.subset fun v hv h1 ↦ hv (by simp [h1])
  have hfin_sign : (G.hermitianPlaceSign H).HasFiniteMulSupport := (hG.2.2.2 H.det.re
    (det_re_ne_zero_of_isHermitian hH hd)).1
  have hfn : G.hermitianPlaceWeil H = fun v ↦ (G.placeFactor v).binaryNormWeil G.radicand ^ m *
    G.hermitianPlaceSign H v := funext fun v ↦ gamma_hermitian_trace_eq (hG.2.1 v) hG.1 hH hd
  have hfin : (G.hermitianPlaceWeil H).HasFiniteMulSupport := hfn ▸
    (hG.2.2.1.1.union hfin_sign).subset fun v hv ↦ by
      by_contra hnot
      simp only [Set.mem_union, Function.mem_mulSupport, not_or, Decidable.not_not] at hnot
      exact hv (by simp [hnot.1, hnot.2])
  have hpr : (∏ᶠ v, G.hermitianPlaceWeil H v) = 1 := by
    simp_rw [GlobalWeilFactor.hermitianPlaceWeil, fun v ↦ gamma_hermitian_trace_eq (hG.2.1 v) hG.1
      hH hd]
    change (∏ᶠ v, (G.placeFactor v).binaryNormWeil G.radicand ^ m * G.hermitianPlaceSign H v) = 1
    rw [finprod_mul_distrib hfin_pow hfin_sign, ← finprod_pow hG.2.2.1.1 m, hG.2.2.1.2, one_pow,
      one_mul, prod_global_hermitian_normSign_eq_one hG hH hd]
  exact ⟨⟨hfin, hpr⟩, hpr⟩
/-- **Single-Place Omission Sharpness**: omitting a nontrivial place breaks global reciprocity. -/
theorem prod_global_hermitian_weil_erase_ne {G : GlobalWeilFactor F} (hG : IsGlobalWeilFactor G) {H
    : Matrix (Fin m) (Fin m) (QuadraticAlgebra F G.radicand 0)} (hH : H.IsHermitian) (hd : IsUnit
    H.det) {v₀ : NumberField.InfinitePlace F ⊕ NumberField.FinitePlace F} (hv₀ :
    G.hermitianPlaceWeil H v₀ ≠ 1) : (∏ᶠ (v) (_ : v ≠ v₀), G.hermitianPlaceWeil H v) =
    (G.hermitianPlaceWeil H v₀)⁻¹ ∧ (∏ᶠ (v) (_ : v ≠ v₀), G.hermitianPlaceWeil H v) ≠ 1 := by
  have heq := eq_inv_of_mul_eq_one_right ((mul_finprod_cond_ne v₀ (prod_global_hermitian_weil_eq_one
    hG hH hd).1.1).trans (prod_global_hermitian_weil_eq_one hG hH hd).2)
  exact ⟨heq, fun h1 ↦ hv₀ (inv_eq_one.mp (heq.symm.trans h1))⟩
end GlobalWeilTheory
/-- Reciprocal two-place global Weil family over $\mathbb{Q}(\sqrt{a})$ at $\{\infty, p\}$. -/
noncomputable def ratReciprocalGlobalWeil (a : ℚ) (p : ℕ) : GlobalWeilFactor ℚ :=
  ⟨a, fun v ↦ match v with
    | Sum.inl _ => archimedeanRatWeilFactor
    | Sum.inr w =>
      if (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)
        (NumberField.FinitePlace.equivHeightOneSpectrum w)).1 = p then
        ⟨fun c ↦ star (archimedeanRatWeilFactor.unaryWeil c),
          archimedeanRatWeilFactor.hilbertSymbol⟩
      else ⟨fun _ ↦ 1, fun _ _ ↦ 1⟩⟩
/-- Closed Gaussian global Weil family over $\mathbb{Q}(\sqrt{-1})$ at $\{\infty, 2\}$. -/
noncomputable def gaussianReciprocalGlobalWeil : GlobalWeilFactor ℚ := ratReciprocalGlobalWeil (-1)
    2
/-- Closed Eisenstein global Weil family over $\mathbb{Q}(\sqrt{-3})$ at $\{\infty, 3\}$. -/
noncomputable def eisensteinReciprocalGlobalWeil : GlobalWeilFactor ℚ := ⟨-3, fun v ↦ ⟨fun c ↦ star
    (((ratReciprocalGlobalWeil (-3) 3).placeFactor v).unaryWeil c), ((ratReciprocalGlobalWeil (-3)
    3).placeFactor v).hilbertSymbol⟩⟩
/-- Canonical inhabited instance on `GlobalWeilFactor ℚ` via `gaussianReciprocalGlobalWeil`. -/
noncomputable scoped instance instInhabitedGlobalWeilFactorRat : Inhabited (GlobalWeilFactor ℚ) :=
    ⟨gaussianReciprocalGlobalWeil⟩
private theorem hasUnitAdelicProduct_rat_pair {f : NumberField.InfinitePlace ℚ ⊕
    NumberField.FinitePlace ℚ → ℂ} {w₀ : NumberField.FinitePlace ℚ} (hrest : ∀ w, w ≠ w₀ → f
    (Sum.inr w) = 1) (hmul : f (Sum.inl Rat.infinitePlace) * f (Sum.inr w₀) = 1) :
    HasUnitAdelicProduct f := by
  classical
  let v₁ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ := Sum.inl Rat.infinitePlace
  let v₂ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ := Sum.inr w₀
  have hsupp : Function.mulSupport f ⊆ ({v₁, v₂} : Finset _) := fun v hv ↦ by
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rcases v with w | w
      · exact Or.inl (congrArg Sum.inl (Subsingleton.elim w Rat.infinitePlace))
      · exact Or.inr (by_contra fun hne ↦ hv (hrest w fun hw ↦ hne (congrArg Sum.inr hw)))
  exact ⟨(Finset.finite_toSet _).subset hsupp, (finprod_eq_prod_of_mulSupport_subset _ hsupp).trans
    ((Finset.prod_pair Sum.inl_ne_inr).trans hmul)⟩
private theorem archimedeanRat_bn_neg {a : ℚ} (ha : a < 0) : archimedeanRatWeilFactor.binaryNormWeil
    a = Complex.I := by
  simp [archimedeanRatWeilFactor, LocalWeilFactor.comap, LocalWeilFactor.binaryNormWeil,
    archimedeanWeilFactor, ha, ← sq, zetaEight_sq]
/-- For any $a < 0$ and prime $p$, `ratReciprocalGlobalWeil a p` satisfies `IsGlobalWeilFactor`. -/
theorem isGlobalWeilFactor_ratReciprocal {a : ℚ} (ha : a < 0) {p : ℕ} (hp : p.Prime) :
    IsGlobalWeilFactor (ratReciprocalGlobalWeil a p) := by
  let e := NumberField.FinitePlace.equivHeightOneSpectrum.trans (Rat.HeightOneSpectrum.primesEquiv
    (R := NumberField.RingOfIntegers ℚ))
  let w₀ : NumberField.FinitePlace ℚ := e.symm ⟨p, hp⟩
  have hw₀ : (e w₀).1 = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
  have hne₀ : ∀ {w}, w ≠ w₀ → (e w).1 ≠ p := fun {w} hne hp0 ↦
    hne (e.injective (Subtype.ext (hp0.trans hw₀.symm)))
  have hpf : ∀ w, (ratReciprocalGlobalWeil a p).placeFactor (Sum.inr w) = if (e w).1 = p then ⟨fun c
    ↦ star (archimedeanRatWeilFactor.unaryWeil c), archimedeanRatWeilFactor.hilbertSymbol⟩ else ⟨fun
    _ ↦ 1, fun _ _ ↦ 1⟩ := fun _ ↦ rfl
  have hpf₀ : (ratReciprocalGlobalWeil a p).placeFactor (Sum.inr w₀) =
      ⟨fun c ↦ star (archimedeanRatWeilFactor.unaryWeil c),
        archimedeanRatWeilFactor.hilbertSymbol⟩ := by simp [hpf, hw₀]
  refine ⟨ha.ne, fun v ↦ match v with
    | Sum.inl _ => isLocalWeilFactor_archimedeanRat
    | Sum.inr w => by
      rw [hpf]
      split_ifs
      exacts [isLocalWeilFactor_conjugate isLocalWeilFactor_archimedeanRat,
        isLocalWeilFactor_trivial ℚ],
    hasUnitAdelicProduct_rat_pair (w₀ := w₀)
      (fun w hne ↦ by simp [hpf, hne₀ hne, LocalWeilFactor.binaryNormWeil])
      (by
        change archimedeanRatWeilFactor.binaryNormWeil a * ((ratReciprocalGlobalWeil a
          p).placeFactor (Sum.inr w₀)).binaryNormWeil a = 1
        rw [hpf₀, show (⟨fun c ↦ star (archimedeanRatWeilFactor.unaryWeil c),
          archimedeanRatWeilFactor.hilbertSymbol⟩ : LocalWeilFactor ℚ).binaryNormWeil a =
          star (archimedeanRatWeilFactor.binaryNormWeil a) by simp [LocalWeilFactor.binaryNormWeil],
          archimedeanRat_bn_neg ha]
        norm_num),
    fun x hx ↦ hasUnitAdelicProduct_rat_pair (w₀ := w₀)
      (fun w hne ↦ by simp [hpf, hne₀ hne])
      (by
        change archimedeanRatWeilFactor.hilbertSymbol x a * ((ratReciprocalGlobalWeil a
          p).placeFactor (Sum.inr w₀)).hilbertSymbol x a = 1
        rw [hpf₀]
        simpa [sq] using hilbertSymbol_sq_eq_one isLocalWeilFactor_archimedeanRat.1 hx ha.ne)⟩
/-- Ground verification and single-place omission sharpness for `gaussianReciprocalGlobalWeil`. -/
theorem isGlobalWeilFactor_gaussianReciprocal : IsGlobalWeilFactor gaussianReciprocalGlobalWeil ∧
    gaussianReciprocalGlobalWeil.hermitianPlaceWeil (Matrix.diagonal (![1, 2, 3] : Fin 3 →
    QuadraticAlgebra ℚ gaussianReciprocalGlobalWeil.radicand 0)) (Sum.inl Rat.infinitePlace) =
    -Complex.I ∧ (∏ᶠ (v) (_ : v ≠ Sum.inl Rat.infinitePlace),
    gaussianReciprocalGlobalWeil.hermitianPlaceWeil (Matrix.diagonal (![1, 2, 3] : Fin 3 →
    QuadraticAlgebra ℚ gaussianReciprocalGlobalWeil.radicand 0)) v) ≠ 1 := by
  have hG : IsGlobalWeilFactor gaussianReciprocalGlobalWeil := isGlobalWeilFactor_ratReciprocal (by
    norm_num) (by decide)
  let H3 : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra ℚ gaussianReciprocalGlobalWeil.radicand 0) :=
    Matrix.diagonal ![1, 2, 3]
  have hH3 : H3.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals exact QuadraticAlgebra.ext (by norm_num [H3]) (by norm_num [H3])
  have hdet3 : H3.det = 6 := Matrix.det_diagonal.trans (by norm_num [Fin.prod_univ_three, H3])
  have hd3 : IsUnit H3.det := hdet3 ▸ IsUnit.map (algebraMap ℚ (QuadraticAlgebra ℚ
    gaussianReciprocalGlobalWeil.radicand 0)) (isUnit_iff_ne_zero.mpr (by norm_num))
  have hval : gaussianReciprocalGlobalWeil.hermitianPlaceWeil H3 (Sum.inl Rat.infinitePlace) =
    -Complex.I := by
    rw [GlobalWeilFactor.hermitianPlaceWeil, gamma_hermitian_trace_eq (hG.2.1 _) hG.1 hH3 hd3,
      show (gaussianReciprocalGlobalWeil.placeFactor (Sum.inl Rat.infinitePlace)).binaryNormWeil
        gaussianReciprocalGlobalWeil.radicand =
        archimedeanRatWeilFactor.binaryNormWeil (-1) from rfl, archimedeanRat_bn_neg (by norm_num),
      LocalWeilFactor.hermitianNormSign, show H3.det.re = 6 by simp [hdet3],
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul]]
    norm_num [gaussianReciprocalGlobalWeil, ratReciprocalGlobalWeil, archimedeanRatWeilFactor,
      LocalWeilFactor.comap, archimedeanWeilFactor]
  exact ⟨hG, hval, (prod_global_hermitian_weil_erase_ne hG hH3 hd3 (hval ▸ fun h ↦ absurd (congrArg
    Complex.im h) (by simp))).2⟩
/-- Ground verification and full field distinctness for `eisensteinReciprocalGlobalWeil`. -/
theorem isGlobalWeilFactor_eisensteinRecip : IsGlobalWeilFactor eisensteinReciprocalGlobalWeil ∧
    eisensteinReciprocalGlobalWeil.radicand ≠ gaussianReciprocalGlobalWeil.radicand ∧
    eisensteinReciprocalGlobalWeil.placeFactor ≠ gaussianReciprocalGlobalWeil.placeFactor := by
  refine ⟨isGlobalWeilFactor_conjugate (isGlobalWeilFactor_ratReciprocal (by norm_num) (by decide)),
    by norm_num [eisensteinReciprocalGlobalWeil, gaussianReciprocalGlobalWeil,
      ratReciprocalGlobalWeil], fun h ↦ ?_⟩
  have hval := congrFun (congrArg LocalWeilFactor.unaryWeil (congrFun h (Sum.inl
    Rat.infinitePlace))) 1
  simp only [eisensteinReciprocalGlobalWeil, gaussianReciprocalGlobalWeil, ratReciprocalGlobalWeil,
    archimedeanRatWeilFactor, LocalWeilFactor.comap, archimedeanWeilFactor, map_one, zero_lt_one,
    ite_true, star_zetaEight] at hval
  have h1 : zetaEight ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← hval]
    exact inv_mul_cancel₀ zetaEight_ne_zero
  exact absurd (congrArg Complex.im (zetaEight_sq.symm.trans h1)) (by simp)

end RepresentationTheory.ClassicalGroups.HermitianWeilRoot
