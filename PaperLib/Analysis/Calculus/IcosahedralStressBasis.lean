module

public import PaperLib.Analysis.Calculus.VectorCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nash–De Lellis–Székelyhidi Icosahedral Rank-One Basis of Symmetric $3 \times 3$ Tensors

This module develops the symmetric outer product on $\mathbb{R}^3$ together with the classical
six-direction golden-ratio icosahedral basis of the six-dimensional space of real symmetric
$3 \times 3$ matrices and its oriented orthonormal frame completions orthogonal to $e_3$:

- Symmetric dyadic tensor product `symOuterProd3D` ($a \odot b = \frac{1}{2}(a \otimes b +
  b \otimes a)$), trace formula, and Elsässer difference-of-squares polarization
  $(w + b) \odot (w - b) = w \otimes w - b \otimes b$.
- Golden ratio `icosahedralGolden`, normalization factor `icosahedralScale`, six unit directions
  `icosahedralDir`, and dual linear functionals `icosahedralCoeff`
  ($q_i(S) = \frac{5}{4}\langle \zeta_i, S \zeta_i \rangle - \frac{1}{4}\mathrm{tr}\,S$).
- Unit-norm, pairwise inner-product-square, partition-of-identity, dual biorthogonality, exact
  rank-one reconstruction $S = \sum_{i=0}^5 q_i(S)\,\zeta_i \otimes \zeta_i$ for every symmetric
  $3 \times 3$ matrix $S$, congruence frame transfer $S = \sum_{i=0}^5 q_i(M S M^\top)\,
  (M^{-1}\zeta_i) \otimes (M^{-1}\zeta_i)$, and quantitative positivity radius around $I_3$.
- Explicit horizontal wave vectors `icosahedralWaveDir` ($k_i \in e_3^\perp \cap \zeta_i^\perp$)
  and auxiliary covector directions `icosahedralAuxDir` ($\nu_i = \zeta_i \times k_i$) completing
  each $\zeta_i$ to a positively oriented orthonormal frame $(k_i, \nu_i, \zeta_i)$ with
  $k_i \times \nu_i = \zeta_i$.

## Main declarations

- `VectorCalculus3D.symOuterProd3D`, `VectorCalculus3D.isSymm_symOuterProd3D`,
  `VectorCalculus3D.symOuterProd3D_comm`, `VectorCalculus3D.symOuterProd3D_self`,
  `VectorCalculus3D.trace_symOuterProd3D`, `VectorCalculus3D.symOuterProd3D_add_sub`.
- `VectorCalculus3D.icosahedralGolden`, `VectorCalculus3D.icosahedralScale`,
  `VectorCalculus3D.icosahedralDir`, `VectorCalculus3D.icosahedralCoeff`.
- `VectorCalculus3D.norm_icosahedralDir`, `VectorCalculus3D.inner_sq_icosahedralDir`,
  `VectorCalculus3D.sum_outerProd3D_icosahedralDir`,
  `VectorCalculus3D.icosahedralCoeff_outerProd3D`, `VectorCalculus3D.icosahedralCoeff_one`,
  `VectorCalculus3D.eq_sum_icosahedralCoeff_outerProd3D`,
  `VectorCalculus3D.eq_sum_icosahedralCoeff_congruence`,
  `VectorCalculus3D.quarter_le_icosahedralCoeff_of_sum_abs_sub_le`,
  `VectorCalculus3D.exists_symm_icosahedralCoeff_neg`.
- `VectorCalculus3D.icosahedralWaveDir`, `VectorCalculus3D.icosahedralAuxDir`,
  `VectorCalculus3D.norm_icosahedralWaveDir`, `VectorCalculus3D.icosahedralWaveDir_two`,
  `VectorCalculus3D.inner_icosahedralWaveDir_icosahedralDir`,
  `VectorCalculus3D.norm_icosahedralAuxDir`,
  `VectorCalculus3D.inner_icosahedralWaveDir_icosahedralAuxDir`,
  `VectorCalculus3D.inner_icosahedralAuxDir_icosahedralDir`,
  `VectorCalculus3D.cross3D_icosahedralWaveDir_icosahedralAuxDir`.

## Source correspondence

- `\label{def:isb-sym-outer}`: `VectorCalculus3D.symOuterProd3D`.
- `\label{lem:isb-sym-outer-props}`: `VectorCalculus3D.isSymm_symOuterProd3D`,
  `VectorCalculus3D.symOuterProd3D_comm`, `VectorCalculus3D.symOuterProd3D_self`,
  `VectorCalculus3D.trace_symOuterProd3D`, `VectorCalculus3D.symOuterProd3D_add_sub`.
- `\label{def:isb-icosahedral-data}`: `VectorCalculus3D.icosahedralGolden`,
  `VectorCalculus3D.icosahedralScale`, `VectorCalculus3D.icosahedralDir`,
  `VectorCalculus3D.icosahedralCoeff`.
- `\label{thm:isb-rank-one-basis}`: `VectorCalculus3D.norm_icosahedralDir`,
  `VectorCalculus3D.inner_sq_icosahedralDir`,
  `VectorCalculus3D.sum_outerProd3D_icosahedralDir`,
  `VectorCalculus3D.icosahedralCoeff_outerProd3D`, `VectorCalculus3D.icosahedralCoeff_one`,
  `VectorCalculus3D.eq_sum_icosahedralCoeff_outerProd3D`,
  `VectorCalculus3D.eq_sum_icosahedralCoeff_congruence`.
- `\label{prop:isb-positivity-radius}`:
  `VectorCalculus3D.quarter_le_icosahedralCoeff_of_sum_abs_sub_le`,
  `VectorCalculus3D.exists_symm_icosahedralCoeff_neg`.
- `\label{def:isb-frame-completion}`: `VectorCalculus3D.icosahedralWaveDir`,
  `VectorCalculus3D.icosahedralAuxDir`.
- `\label{thm:isb-orthonormal-completion}`: `VectorCalculus3D.norm_icosahedralWaveDir`,
  `VectorCalculus3D.icosahedralWaveDir_two`,
  `VectorCalculus3D.inner_icosahedralWaveDir_icosahedralDir`,
  `VectorCalculus3D.norm_icosahedralAuxDir`,
  `VectorCalculus3D.inner_icosahedralWaveDir_icosahedralAuxDir`,
  `VectorCalculus3D.inner_icosahedralAuxDir_icosahedralDir`,
  `VectorCalculus3D.cross3D_icosahedralWaveDir_icosahedralAuxDir`.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Matrix

namespace VectorCalculus3D

/-! ### 1. Symmetric Dyadic Tensor Product and Polarization Identities -/

/-- Symmetric dyadic outer product $a \odot b = \frac{1}{2}(a \otimes b + b \otimes a)$ of two
vectors in $\mathbb{R}^3$. -/
def symOuterProd3D (a b : Vec3) : Mat3 :=
  symPart3D (outerProd3D a b)

lemma symOuterProd3D_def (a b : Vec3) :
    symOuterProd3D a b = symPart3D (outerProd3D a b) := by rfl

@[simp, grind =] lemma symOuterProd3D_apply (a b : Vec3) (i j : Fin 3) :
    symOuterProd3D a b i j = (1 / 2 : ℝ) * (a i * b j + b i * a j) := by
  simp [symOuterProd3D_def, symPart3D_apply, outerProd3D_apply, mul_comm]

/-- Every symmetric outer product $a \odot b$ is a symmetric $3 \times 3$ matrix. -/
theorem isSymm_symOuterProd3D (a b : Vec3) : (symOuterProd3D a b).IsSymm :=
  isSymm_symPart3D (outerProd3D a b)

/-- Commutativity $a \odot b = b \odot a$ of the symmetric outer product. -/
theorem symOuterProd3D_comm (a b : Vec3) : symOuterProd3D a b = symOuterProd3D b a := by
  ext i j
  simp only [symOuterProd3D_apply]
  ring

/-- On equal arguments, $a \odot a = a \otimes a$. -/
@[simp] theorem symOuterProd3D_self (a : Vec3) : symOuterProd3D a a = outerProd3D a a := by
  ext i j
  simp only [symOuterProd3D_apply, outerProd3D_apply]
  ring

@[simp] theorem symOuterProd3D_zero_left (b : Vec3) : symOuterProd3D 0 b = 0 := by
  ext i j; simp

@[simp] theorem symOuterProd3D_zero_right (a : Vec3) : symOuterProd3D a 0 = 0 := by
  ext i j; simp

theorem symOuterProd3D_add_left (a₁ a₂ b : Vec3) :
    symOuterProd3D (a₁ + a₂) b = symOuterProd3D a₁ b + symOuterProd3D a₂ b := by
  ext i j
  simp only [symOuterProd3D_apply, PiLp.add_apply, Matrix.add_apply]
  ring

theorem symOuterProd3D_add_right (a b₁ b₂ : Vec3) :
    symOuterProd3D a (b₁ + b₂) = symOuterProd3D a b₁ + symOuterProd3D a b₂ := by
  ext i j
  simp only [symOuterProd3D_apply, PiLp.add_apply, Matrix.add_apply]
  ring

theorem symOuterProd3D_smul_left (c : ℝ) (a b : Vec3) :
    symOuterProd3D (c • a) b = c • symOuterProd3D a b := by
  ext i j
  simp only [symOuterProd3D_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem symOuterProd3D_smul_right (c : ℝ) (a b : Vec3) :
    symOuterProd3D a (c • b) = c • symOuterProd3D a b := by
  ext i j
  simp only [symOuterProd3D_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Trace identity $\mathrm{tr}(a \odot b) = \langle a, b \rangle$. -/
theorem trace_symOuterProd3D (a b : Vec3) : (symOuterProd3D a b).trace = ⟪a, b⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag_apply, symOuterProd3D_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- Difference-of-squares polarization $(w + b) \odot (w - b) = w \otimes w - b \otimes b$. -/
theorem symOuterProd3D_add_sub (w b : Vec3) :
    symOuterProd3D (w + b) (w - b) = outerProd3D w w - outerProd3D b b := by
  ext i j
  simp only [symOuterProd3D_apply, outerProd3D_apply, PiLp.add_apply, PiLp.sub_apply,
    Matrix.sub_apply]
  ring

/-! ### 2. Golden-Ratio Icosahedral Directions and Dual Linear Functionals -/

/-- Golden ratio $g = \frac{1 + \sqrt{5}}{2}$ parameterizing the icosahedral vertices. -/
def icosahedralGolden : ℝ := (1 + Real.sqrt 5) / 2

lemma icosahedralGolden_def : icosahedralGolden = (1 + Real.sqrt 5) / 2 := by rfl

/-- Normalization constant $s = (1 + g^2)^{-1/2}$ of the icosahedral unit directions. -/
def icosahedralScale : ℝ := (Real.sqrt (1 + icosahedralGolden ^ 2))⁻¹

lemma icosahedralScale_def :
    icosahedralScale = (Real.sqrt (1 + icosahedralGolden ^ 2))⁻¹ := by rfl

private lemma icosahedralGolden_sq : icosahedralGolden ^ 2 = icosahedralGolden + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [icosahedralGolden_def]
  calc
    ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
    _ = (1 + 2 * Real.sqrt 5 + 5) / 4 := by rw [h5]
    _ = (1 + Real.sqrt 5) / 2 + 1 := by ring

private lemma one_add_icosahedralGolden_sq_eq :
    1 + icosahedralGolden ^ 2 = (5 + Real.sqrt 5) / 2 := by
  rw [icosahedralGolden_sq, icosahedralGolden_def]
  ring

private lemma one_add_icosahedralGolden_sq_pos : 0 < 1 + icosahedralGolden ^ 2 := by
  positivity

private lemma icosahedralScale_sq_mul :
    icosahedralScale ^ 2 * (1 + icosahedralGolden ^ 2) = 1 := by
  rw [icosahedralScale_def, inv_pow,
    Real.sq_sqrt (le_of_lt one_add_icosahedralGolden_sq_pos),
    inv_mul_cancel₀ (ne_of_gt one_add_icosahedralGolden_sq_pos)]

private lemma icosahedralScale_sq_eq :
    icosahedralScale ^ 2 = (5 - Real.sqrt 5) / 10 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hmul := icosahedralScale_sq_mul
  rw [one_add_icosahedralGolden_sq_eq] at hmul
  have hprod : ((5 - Real.sqrt 5) / 10) * ((5 + Real.sqrt 5) / 2) = 1 := by
    calc
      ((5 - Real.sqrt 5) / 10) * ((5 + Real.sqrt 5) / 2) =
          (25 - Real.sqrt 5 ^ 2) / 20 := by ring
      _ = (25 - 5) / 20 := by rw [h5]
      _ = 1 := by norm_num
  have hne : (5 + Real.sqrt 5) / 2 ≠ 0 := by positivity
  exact mul_right_cancel₀ hne (hmul.trans hprod.symm)

/-- Six unit icosahedral directions $\zeta_i \in \mathbb{R}^3$ ($i \in \mathrm{Fin}\,6$) obtained
by normalizing $(0, \pm 1, g)$, $(\pm 1, g, 0)$, and $(g, 0, \pm 1)$. -/
def icosahedralDir : Fin 6 → Vec3
  | 0 => icosahedralScale • WithLp.toLp 2 ![0, 1, icosahedralGolden]
  | 1 => icosahedralScale • WithLp.toLp 2 ![0, -1, icosahedralGolden]
  | 2 => icosahedralScale • WithLp.toLp 2 ![1, icosahedralGolden, 0]
  | 3 => icosahedralScale • WithLp.toLp 2 ![-1, icosahedralGolden, 0]
  | 4 => icosahedralScale • WithLp.toLp 2 ![icosahedralGolden, 0, 1]
  | 5 => icosahedralScale • WithLp.toLp 2 ![icosahedralGolden, 0, -1]

/-- Dual linear functional $q_i(S) = \frac{5}{4}\langle \zeta_i, S \zeta_i \rangle
- \frac{1}{4}\mathrm{tr}(S)$ associated with the $i$-th icosahedral direction. -/
def icosahedralCoeff (i : Fin 6) (S : Mat3) : ℝ :=
  (5 / 4 : ℝ) * ⟪icosahedralDir i, matAct3D S (icosahedralDir i)⟫_ℝ - (1 / 4 : ℝ) * S.trace

lemma icosahedralCoeff_def (i : Fin 6) (S : Mat3) :
    icosahedralCoeff i S =
      (5 / 4 : ℝ) * ⟪icosahedralDir i, matAct3D S (icosahedralDir i)⟫_ℝ -
        (1 / 4 : ℝ) * S.trace := by rfl

@[simp, grind =] lemma icosahedralCoeff_apply (i : Fin 6) (S : Mat3) :
    icosahedralCoeff i S =
      (5 / 4 : ℝ) * ⟪icosahedralDir i, matAct3D S (icosahedralDir i)⟫_ℝ -
        (1 / 4 : ℝ) * S.trace := by rfl

theorem icosahedralCoeff_add (i : Fin 6) (A B : Mat3) :
    icosahedralCoeff i (A + B) = icosahedralCoeff i A + icosahedralCoeff i B := by
  have hact : matAct3D (A + B) (icosahedralDir i) =
      matAct3D A (icosahedralDir i) + matAct3D B (icosahedralDir i) := by
    ext k; simp [matAct3D_apply, Fin.sum_univ_three]; ring
  rw [icosahedralCoeff_apply, icosahedralCoeff_apply, icosahedralCoeff_apply, hact,
    inner_add_right, Matrix.trace_add]
  ring

theorem icosahedralCoeff_sub (i : Fin 6) (A B : Mat3) :
    icosahedralCoeff i (A - B) = icosahedralCoeff i A - icosahedralCoeff i B := by
  have hact : matAct3D (A - B) (icosahedralDir i) =
      matAct3D A (icosahedralDir i) - matAct3D B (icosahedralDir i) := by
    ext k; simp [matAct3D_apply, Fin.sum_univ_three]; ring
  rw [icosahedralCoeff_apply, icosahedralCoeff_apply, icosahedralCoeff_apply, hact,
    inner_sub_right, Matrix.trace_sub]
  ring

theorem icosahedralCoeff_smul (i : Fin 6) (c : ℝ) (S : Mat3) :
    icosahedralCoeff i (c • S) = c * icosahedralCoeff i S := by
  have hact : matAct3D (c • S) (icosahedralDir i) = c • matAct3D S (icosahedralDir i) := by
    ext k; simp [matAct3D_apply, Fin.sum_univ_three]; ring
  rw [icosahedralCoeff_apply, icosahedralCoeff_apply, hact, inner_smul_right, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-! ### 3. Exact Rank-One Decomposition and Positivity Radius -/

private lemma norm_sq_icosahedralDir (i : Fin 6) : ‖icosahedralDir i‖ ^ 2 = 1 := by
  have hsc := icosahedralScale_sq_mul
  fin_cases i <;>
    simp only [icosahedralDir, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, Real.norm_eq_abs, sq_abs] <;>
    nlinarith [hsc]

/-- Every icosahedral direction $\zeta_i$ has unit Euclidean norm $\|\zeta_i\| = 1$. -/
@[simp] theorem norm_icosahedralDir (i : Fin 6) : ‖icosahedralDir i‖ = 1 := by
  have hsq := norm_sq_icosahedralDir i
  nlinarith [norm_nonneg (icosahedralDir i)]

/-- Squared inner products of the six icosahedral unit directions:
$\langle \zeta_i, \zeta_j \rangle^2 = 1$ for $i = j$ and $1/5$ for $i \ne j$. -/
theorem inner_sq_icosahedralDir (i j : Fin 6) :
    ⟪icosahedralDir i, icosahedralDir j⟫_ℝ ^ 2 = if i = j then 1 else 1 / 5 := by
  have hs2 : icosahedralScale ^ 2 = (5 - Real.sqrt 5) / 10 := icosahedralScale_sq_eq
  have hs4 : icosahedralScale ^ 4 = ((5 - Real.sqrt 5) / 10) ^ 2 := by rw [← hs2]; ring
  have hr2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [hr2]
  have hr4 : Real.sqrt 5 ^ 4 = 25 := by
    calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hr2]; norm_num
  have hr5 : Real.sqrt 5 ^ 5 = 25 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 5 = Real.sqrt 5 ^ 4 * Real.sqrt 5 := by ring
      _ = 25 * Real.sqrt 5 := by rw [hr4]
  have hr6 : Real.sqrt 5 ^ 6 = 125 := by
    calc Real.sqrt 5 ^ 6 = Real.sqrt 5 ^ 4 * Real.sqrt 5 ^ 2 := by ring
      _ = 125 := by rw [hr4, hr2]; norm_num
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, icosahedralDir, PiLp.inner_apply,
      Fin.sum_univ_three, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, RCLike.inner_apply,
      conj_trivial] <;>
    ring_nf <;>
    simp only [hs4, icosahedralGolden_def] <;>
    ring_nf <;>
    simp only [hr2, hr3, hr4, hr5, hr6] <;>
    ring

/-- Isotropic frame identity $\sum_{i=0}^5 \zeta_i \otimes \zeta_i = 2 I_3$. -/
theorem sum_outerProd3D_icosahedralDir :
    (∑ i : Fin 6, outerProd3D (icosahedralDir i) (icosahedralDir i)) = (2 : ℝ) • (1 : Mat3) := by
  have hsc := icosahedralScale_sq_mul
  ext a b
  rw [Fin.sum_univ_six]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outerProd3D_apply, icosahedralDir,
      PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, Matrix.smul_apply,
      Matrix.one_apply, Matrix.add_apply, Fin.reduceEq, ↓reduceIte] <;>
    nlinarith [hsc]

/-- Dual biorthogonality $q_i(\zeta_j \otimes \zeta_j) = \delta_{i j}$. -/
theorem icosahedralCoeff_outerProd3D (i j : Fin 6) :
    icosahedralCoeff i (outerProd3D (icosahedralDir j) (icosahedralDir j)) =
      if i = j then 1 else 0 := by
  have hact (u v : Vec3) : ⟪u, matAct3D (outerProd3D v v) u⟫_ℝ = ⟪u, v⟫_ℝ ^ 2 := by
    simp only [PiLp.inner_apply, matAct3D_apply, outerProd3D_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three]
    ring
  rw [icosahedralCoeff_apply, hact, trace_outerProd3D, real_inner_self_eq_norm_sq,
    norm_icosahedralDir, inner_sq_icosahedralDir]
  split_ifs <;> norm_num

/-- On the $3 \times 3$ identity matrix, $q_i(I_3) = 1 / 2$ for every $i \in \mathrm{Fin}\,6$. -/
theorem icosahedralCoeff_one (i : Fin 6) : icosahedralCoeff i 1 = 1 / 2 := by
  have htr : (1 : Mat3).trace = 3 := by
    simp [Matrix.trace]
  rw [icosahedralCoeff_apply, matAct3D_one, real_inner_self_eq_norm_sq, norm_icosahedralDir, htr]
  norm_num

/-- **Nash–De Lellis–Székelyhidi rank-one reconstruction**: every symmetric $3 \times 3$ real
matrix $S$ decomposes as $S = \sum_{i=0}^5 q_i(S)\,\zeta_i \otimes \zeta_i$. -/
theorem eq_sum_icosahedralCoeff_outerProd3D {S : Mat3} (hS : S.IsSymm) :
    S = ∑ i : Fin 6, icosahedralCoeff i S • outerProd3D (icosahedralDir i) (icosahedralDir i) := by
  have h01 : S 1 0 = S 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hS 0) 1
  have h02 : S 2 0 = S 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hS 0) 2
  have h12 : S 2 1 = S 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hS 1) 2
  have hs2 : icosahedralScale ^ 2 = (5 - Real.sqrt 5) / 10 := icosahedralScale_sq_eq
  have hs4 : icosahedralScale ^ 4 = ((5 - Real.sqrt 5) / 10) ^ 2 := by rw [← hs2]; ring
  have hr2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [hr2]
  have hr4 : Real.sqrt 5 ^ 4 = 25 := by
    calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hr2]; norm_num
  have hr5 : Real.sqrt 5 ^ 5 = 25 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 5 = Real.sqrt 5 ^ 4 * Real.sqrt 5 := by ring
      _ = 25 * Real.sqrt 5 := by rw [hr4]
  have hr6 : Real.sqrt 5 ^ 6 = 125 := by
    calc Real.sqrt 5 ^ 6 = Real.sqrt 5 ^ 4 * Real.sqrt 5 ^ 2 := by ring
      _ = 125 := by rw [hr4, hr2]; norm_num
  ext a b
  rw [Fin.sum_univ_six]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerProd3D_apply,
    icosahedralCoeff_apply, PiLp.inner_apply, matAct3D_apply, RCLike.inner_apply, conj_trivial,
    Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, h01, h02, h12]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, icosahedralDir, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, h01, h02, h12] <;>
    ring_nf <;>
    simp only [hs2, hs4, icosahedralGolden_def] <;>
    ring_nf <;>
    simp only [hr2, hr3, hr4, hr5, hr6] <;>
    ring

/-- **Congruence frame transfer**: for any invertible $M \in \mathrm{Mat}_3$ and symmetric
$S \in \mathrm{Mat}_3$, $S = \sum_{i=0}^5 q_i(M S M^\top)\,(M^{-1}\zeta_i) \otimes
(M^{-1}\zeta_i)$. -/
theorem eq_sum_icosahedralCoeff_congruence {M S : Mat3} (hM : IsUnit M.det) (hS : S.IsSymm) :
    S = ∑ i : Fin 6, icosahedralCoeff i (M * S * Mᵀ) •
      outerProd3D (matAct3D M⁻¹ (icosahedralDir i)) (matAct3D M⁻¹ (icosahedralDir i)) := by
  have hMSM : (M * S * Mᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.eq, Matrix.mul_assoc]
  have hcongr (u : Vec3) :
      outerProd3D (matAct3D M⁻¹ u) (matAct3D M⁻¹ u) =
        M⁻¹ * outerProd3D u u * (M⁻¹)ᵀ := by
    ext a b
    simp only [outerProd3D_apply, matAct3D_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
    ring
  have hrec := eq_sum_icosahedralCoeff_outerProd3D hMSM
  calc
    S = M⁻¹ * (M * S * Mᵀ) * (M⁻¹)ᵀ := by
      have htr : Mᵀ * (M⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hM, Matrix.transpose_one]
      have hassoc : M⁻¹ * (M * S * Mᵀ) * (M⁻¹)ᵀ = ((M⁻¹ * M) * S) * (Mᵀ * (M⁻¹)ᵀ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.nonsing_inv_mul _ hM, htr, Matrix.one_mul, Matrix.mul_one]
    _ = M⁻¹ * (∑ i : Fin 6, icosahedralCoeff i (M * S * Mᵀ) •
          outerProd3D (icosahedralDir i) (icosahedralDir i)) * (M⁻¹)ᵀ := by
      rw [← hrec]
    _ = ∑ i : Fin 6, icosahedralCoeff i (M * S * Mᵀ) •
          (M⁻¹ * outerProd3D (icosahedralDir i) (icosahedralDir i) * (M⁻¹)ᵀ) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ i : Fin 6, icosahedralCoeff i (M * S * Mᵀ) •
          outerProd3D (matAct3D M⁻¹ (icosahedralDir i)) (matAct3D M⁻¹ (icosahedralDir i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcongr]

private lemma abs_coord_icosahedralDir_le_one (i : Fin 6) (a : Fin 3) :
    |icosahedralDir i a| ≤ 1 := by
  have hnorm : ‖icosahedralDir i‖ = 1 := norm_icosahedralDir i
  have hle : |icosahedralDir i a| ≤ ‖icosahedralDir i‖ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (icosahedralDir i) a)
  linarith

/-- **Quantitative positivity radius around $I_3$**: if $\sum_{a,b} |S_{a b} - \delta_{a b}| \le
1 / 6$, then $1 / 4 \le q_i(S) \le 3 / 4$ for every $i \in \mathrm{Fin}\,6$. -/
theorem quarter_le_icosahedralCoeff_of_sum_abs_sub_le {S : Mat3}
    (hdist : (∑ a : Fin 3, ∑ b : Fin 3, |S a b - (1 : Mat3) a b|) ≤ 1 / 6) (i : Fin 6) :
    1 / 4 ≤ icosahedralCoeff i S ∧ icosahedralCoeff i S ≤ 3 / 4 := by
  let E : Mat3 := S - 1
  have hS : S = 1 + E := by simp [E]
  have hquad : |⟪icosahedralDir i, matAct3D E (icosahedralDir i)⟫_ℝ| ≤
      ∑ a : Fin 3, ∑ b : Fin 3, |E a b| := by
    rw [PiLp.inner_apply]
    simp only [matAct3D_apply, RCLike.inner_apply, conj_trivial]
    have hsum_eq : (∑ a : Fin 3, (∑ b : Fin 3, E a b * icosahedralDir i b) * icosahedralDir i a) =
        ∑ a : Fin 3, ∑ b : Fin 3, E a b * (icosahedralDir i a * icosahedralDir i b) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hsum_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have ha := abs_coord_icosahedralDir_le_one i a
    have hb := abs_coord_icosahedralDir_le_one i b
    have hprod : |icosahedralDir i a| * |icosahedralDir i b| ≤ 1 := by
      nlinarith [abs_nonneg (icosahedralDir i a), abs_nonneg (icosahedralDir i b)]
    nlinarith [abs_nonneg (E a b)]
  have htr : |E.trace| ≤ ∑ a : Fin 3, ∑ b : Fin 3, |E a b| := by
    rw [Matrix.trace]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [Matrix.diag_apply]
    exact Finset.single_le_sum (fun b _ ↦ abs_nonneg (E a b)) (Finset.mem_univ a)
  have hE_bound : |icosahedralCoeff i E| ≤ (3 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, |E a b| := by
    rw [icosahedralCoeff_apply]
    have hsub := abs_sub ((5 / 4 : ℝ) * ⟪icosahedralDir i, matAct3D E (icosahedralDir i)⟫_ℝ)
      ((1 / 4 : ℝ) * E.trace)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hsub
    linarith
  have hsum_le : (∑ a : Fin 3, ∑ b : Fin 3, |E a b|) ≤ 1 / 6 := hdist
  have habs : |icosahedralCoeff i E| ≤ 1 / 4 := by linarith
  rw [hS, icosahedralCoeff_add, icosahedralCoeff_one]
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- Sharpness witness: outside a neighborhood of $I_3$, symmetric matrices need not have positive
icosahedral coefficients ($q_0(-I_3) = -1/2 < 0$). -/
theorem exists_symm_icosahedralCoeff_neg :
    ∃ S : Mat3, S.IsSymm ∧ icosahedralCoeff 0 S < 0 := by
  refine ⟨-(1 : Mat3), Matrix.isSymm_one.neg, ?_⟩
  have hneg : -(1 : Mat3) = (-1 : ℝ) • (1 : Mat3) := by ext a b; simp
  rw [hneg, icosahedralCoeff_smul, icosahedralCoeff_one]
  norm_num

/-! ### 4. Oriented Orthonormal Frame Completions Orthogonal to $e_3$ -/

/-- Horizontal unit wave direction $k_i \in e_3^\perp \cap \zeta_i^\perp$ associated with
$\zeta_i$. -/
def icosahedralWaveDir : Fin 6 → Vec3
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => icosahedralScale • WithLp.toLp 2 ![-icosahedralGolden, 1, 0]
  | 3 => icosahedralScale • WithLp.toLp 2 ![icosahedralGolden, 1, 0]
  | 4 => WithLp.toLp 2 ![0, 1, 0]
  | 5 => WithLp.toLp 2 ![0, 1, 0]

/-- Auxiliary unit direction $\nu_i = \zeta_i \times k_i$ completing $(k_i, \nu_i, \zeta_i)$ to a
positively oriented orthonormal frame. -/
def icosahedralAuxDir (i : Fin 6) : Vec3 :=
  cross3D (icosahedralDir i) (icosahedralWaveDir i)

lemma icosahedralAuxDir_def (i : Fin 6) :
    icosahedralAuxDir i = cross3D (icosahedralDir i) (icosahedralWaveDir i) := by rfl

/-- Every horizontal wave direction $k_i$ has vanishing third coordinate ($k_i \cdot e_3 = 0$). -/
@[simp] theorem icosahedralWaveDir_two (i : Fin 6) : icosahedralWaveDir i 2 = 0 := by
  fin_cases i <;> simp [icosahedralWaveDir]

private lemma norm_sq_icosahedralWaveDir (i : Fin 6) : ‖icosahedralWaveDir i‖ ^ 2 = 1 := by
  have hsc := icosahedralScale_sq_mul
  fin_cases i <;>
    simp only [icosahedralWaveDir, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, Real.norm_eq_abs,
      sq_abs] <;>
    nlinarith [hsc]

/-- Every wave direction $k_i$ has unit Euclidean norm $\|k_i\| = 1$. -/
@[simp] theorem norm_icosahedralWaveDir (i : Fin 6) : ‖icosahedralWaveDir i‖ = 1 := by
  have hsq := norm_sq_icosahedralWaveDir i
  nlinarith [norm_nonneg (icosahedralWaveDir i)]

/-- Orthogonality $\langle k_i, \zeta_i \rangle = 0$ between $k_i$ and $\zeta_i$. -/
@[simp] theorem inner_icosahedralWaveDir_icosahedralDir (i : Fin 6) :
    ⟪icosahedralWaveDir i, icosahedralDir i⟫_ℝ = 0 := by
  fin_cases i <;>
    simp only [icosahedralWaveDir, icosahedralDir, PiLp.inner_apply, Fin.sum_univ_three,
      PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, RCLike.inner_apply,
      conj_trivial] <;>
    ring

/-- Orthogonality $\langle k_i, \nu_i \rangle = 0$. -/
@[simp] theorem inner_icosahedralWaveDir_icosahedralAuxDir (i : Fin 6) :
    ⟪icosahedralWaveDir i, icosahedralAuxDir i⟫_ℝ = 0 :=
  inner_cross3D_right (icosahedralDir i) (icosahedralWaveDir i)

/-- Orthogonality $\langle \nu_i, \zeta_i \rangle = 0$. -/
@[simp] theorem inner_icosahedralAuxDir_icosahedralDir (i : Fin 6) :
    ⟪icosahedralAuxDir i, icosahedralDir i⟫_ℝ = 0 := by
  rw [real_inner_comm, icosahedralAuxDir_def]
  exact inner_cross3D_left (icosahedralDir i) (icosahedralWaveDir i)

/-- Right-handed cross-product closure $k_i \times \nu_i = \zeta_i$. -/
@[simp] theorem cross3D_icosahedralWaveDir_icosahedralAuxDir (i : Fin 6) :
    cross3D (icosahedralWaveDir i) (icosahedralAuxDir i) = icosahedralDir i := by
  have hkw : ‖icosahedralWaveDir i‖ ^ 2 = 1 := norm_sq_icosahedralWaveDir i
  have hkz : ⟪icosahedralWaveDir i, icosahedralDir i⟫_ℝ = 0 :=
    inner_icosahedralWaveDir_icosahedralDir i
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hkw
  simp only [Real.norm_eq_abs, sq_abs] at hkw
  rw [PiLp.inner_apply, Fin.sum_univ_three] at hkz
  simp only [RCLike.inner_apply, conj_trivial] at hkz
  ext a
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, icosahedralAuxDir_def,
      cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
  · calc
      icosahedralWaveDir i 1 *
          (icosahedralDir i 0 * icosahedralWaveDir i 1 -
            icosahedralDir i 1 * icosahedralWaveDir i 0) -
        icosahedralWaveDir i 2 *
          (icosahedralDir i 2 * icosahedralWaveDir i 0 -
            icosahedralDir i 0 * icosahedralWaveDir i 2) =
        (icosahedralWaveDir i 0 ^ 2 + icosahedralWaveDir i 1 ^ 2 +
            icosahedralWaveDir i 2 ^ 2) * icosahedralDir i 0 -
          (icosahedralDir i 0 * icosahedralWaveDir i 0 +
            icosahedralDir i 1 * icosahedralWaveDir i 1 +
            icosahedralDir i 2 * icosahedralWaveDir i 2) * icosahedralWaveDir i 0 := by ring
      _ = 1 * icosahedralDir i 0 - 0 * icosahedralWaveDir i 0 := by rw [hkw, hkz]
      _ = icosahedralDir i 0 := by ring
  · calc
      icosahedralWaveDir i 2 *
          (icosahedralDir i 1 * icosahedralWaveDir i 2 -
            icosahedralDir i 2 * icosahedralWaveDir i 1) -
        icosahedralWaveDir i 0 *
          (icosahedralDir i 0 * icosahedralWaveDir i 1 -
            icosahedralDir i 1 * icosahedralWaveDir i 0) =
        (icosahedralWaveDir i 0 ^ 2 + icosahedralWaveDir i 1 ^ 2 +
            icosahedralWaveDir i 2 ^ 2) * icosahedralDir i 1 -
          (icosahedralDir i 0 * icosahedralWaveDir i 0 +
            icosahedralDir i 1 * icosahedralWaveDir i 1 +
            icosahedralDir i 2 * icosahedralWaveDir i 2) * icosahedralWaveDir i 1 := by ring
      _ = 1 * icosahedralDir i 1 - 0 * icosahedralWaveDir i 1 := by rw [hkw, hkz]
      _ = icosahedralDir i 1 := by ring
  · calc
      icosahedralWaveDir i 0 *
          (icosahedralDir i 2 * icosahedralWaveDir i 0 -
            icosahedralDir i 0 * icosahedralWaveDir i 2) -
        icosahedralWaveDir i 1 *
          (icosahedralDir i 1 * icosahedralWaveDir i 2 -
            icosahedralDir i 2 * icosahedralWaveDir i 1) =
        (icosahedralWaveDir i 0 ^ 2 + icosahedralWaveDir i 1 ^ 2 +
            icosahedralWaveDir i 2 ^ 2) * icosahedralDir i 2 -
          (icosahedralDir i 0 * icosahedralWaveDir i 0 +
            icosahedralDir i 1 * icosahedralWaveDir i 1 +
            icosahedralDir i 2 * icosahedralWaveDir i 2) * icosahedralWaveDir i 2 := by ring
      _ = 1 * icosahedralDir i 2 - 0 * icosahedralWaveDir i 2 := by rw [hkw, hkz]
      _ = icosahedralDir i 2 := by ring

/-- Every auxiliary covector direction $\nu_i$ has unit Euclidean norm $\|\nu_i\| = 1$. -/
@[simp] theorem norm_icosahedralAuxDir (i : Fin 6) : ‖icosahedralAuxDir i‖ = 1 := by
  have hsq : ‖icosahedralAuxDir i‖ ^ 2 = 1 := by
    have hz := norm_sq_icosahedralDir i
    have hk := norm_sq_icosahedralWaveDir i
    have hkz := inner_icosahedralWaveDir_icosahedralDir i
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hz hk ⊢
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hkz
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, icosahedralAuxDir_def,
      cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two] at hz hk hkz ⊢
    calc
      (icosahedralDir i 1 * icosahedralWaveDir i 2 -
          icosahedralDir i 2 * icosahedralWaveDir i 1) ^ 2 +
        (icosahedralDir i 2 * icosahedralWaveDir i 0 -
          icosahedralDir i 0 * icosahedralWaveDir i 2) ^ 2 +
        (icosahedralDir i 0 * icosahedralWaveDir i 1 -
          icosahedralDir i 1 * icosahedralWaveDir i 0) ^ 2 =
        (icosahedralDir i 0 ^ 2 + icosahedralDir i 1 ^ 2 + icosahedralDir i 2 ^ 2) *
          (icosahedralWaveDir i 0 ^ 2 + icosahedralWaveDir i 1 ^ 2 +
            icosahedralWaveDir i 2 ^ 2) -
          (icosahedralDir i 0 * icosahedralWaveDir i 0 +
            icosahedralDir i 1 * icosahedralWaveDir i 1 +
            icosahedralDir i 2 * icosahedralWaveDir i 2) ^ 2 := by ring
      _ = 1 * 1 - 0 ^ 2 := by rw [hz, hk, hkz]
      _ = 1 := by norm_num
  nlinarith [norm_nonneg (icosahedralAuxDir i)]

end VectorCalculus3D
