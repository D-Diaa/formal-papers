module

public import Mathlib.Algebra.Order.Floor.Defs
public import TauCeti.LowDimTopology.DehnSurgery.LensSpace

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LowDimTopology.DehnSurgery.Unknot

/-!
# Gluing Matrices, Bolsinov--Fomenko Marks, Glued Solid Tori, and Topalov's Formula

Reusable algebraic and three-manifold topology infrastructure for Fomenko--Zieschang labeled
molecules of integrable Hamiltonian systems with two degrees of freedom, following A. V. Bolsinov
and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology, Classification* (Chapman &
Hall/CRC, 2004, Vol. 1, Chapter 4 and Vol. 2, \S 1.9).

1. **Gluing matrices and numerical edge marks $(r, \varepsilon)$**: determinant-($-1$) torus
   gluing matrices, explicit involutive inverse `PaperLib.FomenkoZieschang.invGluingMatrix`,
   oriented mark `PaperLib.FomenkoZieschang.fomenkoMarkR`, unoriented mark
   `PaperLib.FomenkoZieschang.fomenkoUnorientedMarkR`, and sign mark
   `PaperLib.FomenkoZieschang.fomenkoMarkEps`.
2. **Admissible gauge transformations and orientation reversal**: gauge invariance of
   $(r, \varepsilon)$, edge shift laws for `outgoingFloor`, `incomingFloor`, and
   `internalContrib`, graph-level invariance of `PaperLib.FomenkoZieschang.familyMarkN`, and the
   $-2 \leftrightarrow 0$ flip on the projective-plane saddle family.
3. **Topological classification of $A - A$ molecules
   (`PaperLib.FomenkoZieschang.GluedSolidTori`)**: solid-torus gluing along
   `C.transpose.torusMap`, topological gauge invariance, unknot Dehn-filling bridge, and
   classifications into $S^1 \times S^2$, $S^3$, $L(2; 1, 1)$, and $L(4; 1, 1)$.
4. **Topalov's formula (`PaperLib.FomenkoZieschang.equippedMoleculeEnergy`)**: equality with the
   homology presentation determinant `PaperLib.FomenkoZieschang.starlessRelationMatrix` and
   $N(W^*) = 4 \iff n \in \{0, -2\}$ deductions.

## Main declarations

* `PaperLib.FomenkoZieschang.IsGluingMatrix`, `PaperLib.FomenkoZieschang.invGluingMatrix`,
  `PaperLib.FomenkoZieschang.FomenkoMarkR`, `PaperLib.FomenkoZieschang.fomenkoMarkR`,
  `PaperLib.FomenkoZieschang.fomenkoUnorientedMarkR`, `PaperLib.FomenkoZieschang.fomenkoMarkEps`
* `PaperLib.FomenkoZieschang.gaugeShiftGluing`, `PaperLib.FomenkoZieschang.outgoingFloor`,
  `PaperLib.FomenkoZieschang.incomingFloor`, `PaperLib.FomenkoZieschang.internalContrib`,
  `PaperLib.FomenkoZieschang.familyMarkN`, `PaperLib.FomenkoZieschang.familyMarkN_gaugeShift_eq`
* `PaperLib.FomenkoZieschang.orientRevElliptic`, `PaperLib.FomenkoZieschang.orientRevSaddle`,
  `PaperLib.FomenkoZieschang.orientRevVToA`, `PaperLib.FomenkoZieschang.orientRevAToV`,
  `PaperLib.FomenkoZieschang.orientRevVToV`, `PaperLib.FomenkoZieschang.orientRevAToA`,
  `PaperLib.FomenkoZieschang.rp2FamilyMarkN_eq_neg_two`,
  `PaperLib.FomenkoZieschang.rp2FamilyMarkN_orientRev_eq_zero`
* `PaperLib.FomenkoZieschang.GluedSolidTori`,
  `PaperLib.FomenkoZieschang.gluedSolidToriGaugeHomeomorph`,
  `PaperLib.FomenkoZieschang.nonempty_gluedSolidTori_homeomorph_s1_prod_s2_diag`,
  `PaperLib.FomenkoZieschang.nonempty_gluedSolidTori_homeomorph_s1_prod_s2_shear`,
  `PaperLib.FomenkoZieschang.nonempty_gluedSolidTori_homeomorph_s3`,
  `PaperLib.FomenkoZieschang.nonempty_gluedSolidTori_homeomorph_lensSpace`,
  `PaperLib.FomenkoZieschang.nonempty_gluedSolidTori_homeomorph_lensSpace_two`,
  `PaperLib.FomenkoZieschang.nonempty_gluedSolidTori_homeomorph_lensSpace_four_three`,
  `PaperLib.FomenkoZieschang.nonempty_gluedSolidTori_homeomorph_lensSpace_four_neg_one`,
  `PaperLib.FomenkoZieschang.not_nonempty_sphere_homeomorph_lensSpace_four`
* `PaperLib.FomenkoZieschang.familyEnergy`, `PaperLib.FomenkoZieschang.equippedMoleculeEnergy`,
  `PaperLib.FomenkoZieschang.starlessRelationMatrix`,
  `PaperLib.FomenkoZieschang.det_starlessRelationMatrix`,
  `PaperLib.FomenkoZieschang.equippedMoleculeEnergy_starless_single_node`,
  `PaperLib.FomenkoZieschang.equippedMoleculeEnergy_two_two_half_eq_four_iff`,
  `PaperLib.FomenkoZieschang.equippedMoleculeEnergy_one_one_two_stars_eq_four_iff`
-/

public section

open Metric Set Topology TauCeti

namespace PaperLib.FomenkoZieschang

/-! ### Gluing matrices and Bolsinov--Fomenko $(r, \varepsilon)$ marks -/

/-- A $2 \times 2$ integer matrix $C$ is a Liouville torus **gluing matrix** when it reverses
boundary torus orientation ($\det C = -1$). -/
def IsGluingMatrix (C : Matrix (Fin 2) (Fin 2) ℤ) : Prop := C.det = -1

/-- Defining determinant condition for `IsGluingMatrix`. -/
theorem isGluingMatrix_def (C : Matrix (Fin 2) (Fin 2) ℤ) : IsGluingMatrix C ↔ C.det = -1 :=
  Iff.rfl

@[simp, grind =]
theorem isGluingMatrix_iff (C : Matrix (Fin 2) (Fin 2) ℤ) :
    IsGluingMatrix C ↔ C 0 0 * C 1 1 - C 0 1 * C 1 0 = -1 := by
  rw [isGluingMatrix_def, Matrix.det_fin_two]

/-- Explicit inverse formula $\begin{pmatrix} -\delta & \beta \\ \gamma & -\alpha \end{pmatrix}$
for a determinant-($-1$) gluing matrix $C = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta
\end{pmatrix}$. -/
def invGluingMatrix (C : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![-C 1 1, C 0 1], ![C 1 0, -C 0 0]]

/-- Defining formula for `invGluingMatrix`. -/
theorem invGluingMatrix_def (C : Matrix (Fin 2) (Fin 2) ℤ) :
    invGluingMatrix C = Matrix.of ![![-C 1 1, C 0 1], ![C 1 0, -C 0 0]] := (rfl)

@[simp, grind =]
theorem invGluingMatrix_zero_zero (C : Matrix (Fin 2) (Fin 2) ℤ) : invGluingMatrix C 0 0 = -C 1 1 :=
  (rfl)

@[simp, grind =]
theorem invGluingMatrix_zero_one (C : Matrix (Fin 2) (Fin 2) ℤ) : invGluingMatrix C 0 1 = C 0 1 :=
  (rfl)

@[simp, grind =]
theorem invGluingMatrix_one_zero (C : Matrix (Fin 2) (Fin 2) ℤ) : invGluingMatrix C 1 0 = C 1 0 :=
  (rfl)

@[simp, grind =]
theorem invGluingMatrix_one_one (C : Matrix (Fin 2) (Fin 2) ℤ) : invGluingMatrix C 1 1 = -C 0 0 :=
  (rfl)

/-- Applying `invGluingMatrix` twice returns the original matrix. -/
@[simp, grind =]
theorem invGluingMatrix_invGluingMatrix (C : Matrix (Fin 2) (Fin 2) ℤ) :
    invGluingMatrix (invGluingMatrix C) = C := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [invGluingMatrix_def]

/-- Right inverse law $C \cdot C^{-1} = I_2$ for any gluing matrix $C$. -/
theorem mul_invGluingMatrix {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : IsGluingMatrix C) :
    C * invGluingMatrix C = 1 := by
  rw [isGluingMatrix_iff] at hC; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      invGluingMatrix_zero_zero, invGluingMatrix_zero_one, invGluingMatrix_one_zero,
      invGluingMatrix_one_one, Matrix.one_apply, ↓reduceIte, one_ne_zero, zero_ne_one] <;> linarith

/-- Left inverse law $C^{-1} \cdot C = I_2$ for any gluing matrix $C$. -/
theorem invGluingMatrix_mul {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : IsGluingMatrix C) :
    invGluingMatrix C * C = 1 := by
  rw [isGluingMatrix_iff] at hC; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      invGluingMatrix_zero_zero, invGluingMatrix_zero_one, invGluingMatrix_one_zero,
      invGluingMatrix_one_one, Matrix.one_apply, ↓reduceIte, one_ne_zero, zero_ne_one] <;> linarith

/-- The inverse of a gluing matrix is again a gluing matrix. -/
theorem isGluingMatrix_invGluingMatrix {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : IsGluingMatrix C) :
    IsGluingMatrix (invGluingMatrix C) := by
  rw [isGluingMatrix_iff] at hC ⊢
  simp only [invGluingMatrix_zero_zero, invGluingMatrix_zero_one, invGluingMatrix_one_zero,
    invGluingMatrix_one_one]; linarith

/-- Extended rational value space $([0, 1) \cap \mathbb{Q}) \cup \{\infty\}$ for the
Bolsinov--Fomenko $r$-mark on a molecule edge. -/
inductive FomenkoMarkR : Type
  /-- Finite rational $r$-mark value. -/
  | finite (val : ℚ)
  /-- Infinite $r$-mark ($\beta = 0$). -/
  | infinity
  deriving DecidableEq

/-- Oriented Bolsinov--Fomenko $r$-mark of a gluing matrix $C$: $\infty$ when $C_{01} = 0$, and
$\mathrm{fract}(C_{00} / C_{01}) \in [0, 1) \cap \mathbb{Q}$ otherwise. -/
def fomenkoMarkR (C : Matrix (Fin 2) (Fin 2) ℤ) : FomenkoMarkR :=
  if C 0 1 = 0 then .infinity else .finite (Int.fract ((C 0 0 : ℚ) / (C 0 1 : ℚ)))

/-- Defining formula for `fomenkoMarkR`. -/
theorem fomenkoMarkR_def (C : Matrix (Fin 2) (Fin 2) ℤ) :
    fomenkoMarkR C =
      if C 0 1 = 0 then .infinity else .finite (Int.fract ((C 0 0 : ℚ) / (C 0 1 : ℚ))) := (rfl)

@[simp, grind =]
theorem fomenkoMarkR_eq_infinity_iff (C : Matrix (Fin 2) (Fin 2) ℤ) :
    fomenkoMarkR C = .infinity ↔ C 0 1 = 0 := by
  rw [fomenkoMarkR_def]; split_ifs with h <;> simp [h]

/-- Explicit value of `fomenkoMarkR` when $C_{01} \neq 0$. -/
theorem fomenkoMarkR_of_ne_zero {C : Matrix (Fin 2) (Fin 2) ℤ} (h : C 0 1 ≠ 0) :
    fomenkoMarkR C = .finite (Int.fract ((C 0 0 : ℚ) / (C 0 1 : ℚ))) := by
  simp [fomenkoMarkR_def, h]

/-- Every finite value produced by `fomenkoMarkR` lies in the half-open interval $[0, 1)$. -/
theorem fomenkoMarkR_finite_bounds {C : Matrix (Fin 2) (Fin 2) ℤ} {q : ℚ}
    (hq : fomenkoMarkR C = .finite q) : 0 ≤ q ∧ q < 1 := by
  rw [fomenkoMarkR_def] at hq; split_ifs at hq; injection hq with hq'
  rw [← hq']; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Unoriented $r$-mark on an $A - A$ molecule edge, identifying $q$ with $\mathrm{fract}(-q)$ to
forget orientation of the ambient isoenergy three-manifold. -/
def fomenkoUnorientedMarkR : FomenkoMarkR → FomenkoMarkR
  | .infinity => .infinity
  | .finite q => .finite (min q (Int.fract (-q)))

/-- Defining formula for `fomenkoUnorientedMarkR`. -/
theorem fomenkoUnorientedMarkR_def (r : FomenkoMarkR) :
    fomenkoUnorientedMarkR r =
      match r with
      | .infinity => .infinity
      | .finite q => .finite (min q (Int.fract (-q))) := (rfl)

@[simp, grind =]
theorem fomenkoUnorientedMarkR_infinity : fomenkoUnorientedMarkR .infinity = .infinity := (rfl)

@[simp, grind =]
theorem fomenkoUnorientedMarkR_finite (q : ℚ) :
    fomenkoUnorientedMarkR (.finite q) = .finite (min q (Int.fract (-q))) := (rfl)

/-- For $q \in [0, 1)$, the unoriented representative $\min(q, \mathrm{fract}(-q))$ lies in
$[0, 1/2]$. -/
theorem fomenkoUnorientedMarkR_finite_bounds {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ min q (Int.fract (-q)) ∧ min q (Int.fract (-q)) ≤ 1 / 2 := by
  refine ⟨le_min hq0 (Int.fract_nonneg _), ?_⟩
  rcases eq_or_lt_of_le hq0 with rfl | hpos
  · simp
  · have hfloor : ⌊-q⌋ = -1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [show Int.fract (-q) = 1 - q by rw [Int.fract, hfloor]; push_cast; ring]
    rcases le_total q (1 / 2) with hle | hge
    · exact le_trans (min_le_left _ _) hle
    · exact le_trans (min_le_right _ _) (by linarith)

/-- Bolsinov--Fomenko sign mark $\varepsilon(C) \in \{\pm 1\}$: $\mathrm{sgn}(C_{01})$ when
$C_{01} \neq 0$, and $C_{00}$ when $C_{01} = 0$. -/
def fomenkoMarkEps (C : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if C 0 1 = 0 then C 0 0 else if 0 < C 0 1 then 1 else -1

/-- Defining formula for `fomenkoMarkEps`. -/
theorem fomenkoMarkEps_def (C : Matrix (Fin 2) (Fin 2) ℤ) :
    fomenkoMarkEps C = if C 0 1 = 0 then C 0 0 else if 0 < C 0 1 then 1 else -1 := (rfl)

/-- For any gluing matrix $C$ ($\det C = -1$) with $C_{01} = 0$, $C_{00} \in \{1, -1\}$ and
$C_{11} = -C_{00}$. -/
theorem entry_eq_of_isGluingMatrix_of_zero_one_eq_zero {C : Matrix (Fin 2) (Fin 2) ℤ}
    (hC : IsGluingMatrix C) (h01 : C 0 1 = 0) :
    (C 0 0 = 1 ∨ C 0 0 = -1) ∧ C 1 1 = -C 0 0 := by
  rw [isGluingMatrix_iff, h01, zero_mul, sub_zero] at hC
  have hu : IsUnit (C 0 0) := ⟨⟨C 0 0, -C 1 1, by linarith, by linarith⟩, rfl⟩
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · rw [h1] at hC ⊢; exact ⟨Or.inl rfl, by linarith⟩
  · rw [hm1] at hC ⊢; exact ⟨Or.inr rfl, by linarith⟩

/-- Whenever `IsGluingMatrix C` holds, `fomenkoMarkEps C` takes values strictly in $\{1, -1\}$. -/
theorem fomenkoMarkEps_eq_one_or_neg_one {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : IsGluingMatrix C) :
    fomenkoMarkEps C = 1 ∨ fomenkoMarkEps C = -1 := by
  rw [fomenkoMarkEps_def]; split_ifs with h0 hpos
  · exact (entry_eq_of_isGluingMatrix_of_zero_one_eq_zero hC h0).1
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sign mark $\varepsilon(C)$ is symmetric under edge reversal $C \mapsto C^{-1}$. -/
theorem fomenkoMarkEps_invGluingMatrix {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : IsGluingMatrix C) :
    fomenkoMarkEps (invGluingMatrix C) = fomenkoMarkEps C := by
  rw [fomenkoMarkEps_def, fomenkoMarkEps_def, invGluingMatrix_zero_one, invGluingMatrix_zero_zero]
  split_ifs with h0
  · rw [(entry_eq_of_isGluingMatrix_of_zero_one_eq_zero hC h0).2, neg_neg]
  · rfl
  · rfl

/-! ### Gauge transformations and invariance of $(r, \varepsilon, n)$ -/

/-- Gauge-transformed gluing matrix $C' = S(k_+) C S(-k_-)$ under admissible section shifts
$\mu'_- = \mu_- + k_- \lambda_-$ and $\mu'_+ = \mu_+ + k_+ \lambda_+$. -/
def gaugeShiftGluing (C : Matrix (Fin 2) (Fin 2) ℤ) (kMinus kPlus : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, 0], ![kPlus, 1]] * C * Matrix.of ![![1, 0], ![-kMinus, 1]]

/-- Defining formula for `gaugeShiftGluing`. -/
theorem gaugeShiftGluing_def (C : Matrix (Fin 2) (Fin 2) ℤ) (kMinus kPlus : ℤ) :
    gaugeShiftGluing C kMinus kPlus =
      Matrix.of ![![1, 0], ![kPlus, 1]] * C * Matrix.of ![![1, 0], ![-kMinus, 1]] := (rfl)

@[simp, grind =]
theorem gaugeShiftGluing_zero_zero (C : Matrix (Fin 2) (Fin 2) ℤ) (kMinus kPlus : ℤ) :
    gaugeShiftGluing C kMinus kPlus 0 0 = C 0 0 - kMinus * C 0 1 := by
  simp only [gaugeShiftGluing_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

@[simp, grind =]
theorem gaugeShiftGluing_zero_one (C : Matrix (Fin 2) (Fin 2) ℤ) (kMinus kPlus : ℤ) :
    gaugeShiftGluing C kMinus kPlus 0 1 = C 0 1 := by
  simp [gaugeShiftGluing_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

@[simp, grind =]
theorem gaugeShiftGluing_one_one (C : Matrix (Fin 2) (Fin 2) ℤ) (kMinus kPlus : ℤ) :
    gaugeShiftGluing C kMinus kPlus 1 1 = C 1 1 + kPlus * C 0 1 := by
  simp only [gaugeShiftGluing_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

@[simp, grind =]
theorem gaugeShiftGluing_one_zero (C : Matrix (Fin 2) (Fin 2) ℤ) (kMinus kPlus : ℤ) :
    gaugeShiftGluing C kMinus kPlus 1 0 =
      C 1 0 - kMinus * C 1 1 + kPlus * C 0 0 - kMinus * kPlus * C 0 1 := by
  simp only [gaugeShiftGluing_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- On an internal saddle-family edge ($C_{01} = 0$, $\det C = -1$), the $(1, 0)$ entry transforms
as $C'_{10} = C_{10} + C_{00}(k_- + k_+)$. -/
theorem gaugeShiftGluing_one_zero_of_zero_one_eq_zero {C : Matrix (Fin 2) (Fin 2) ℤ}
    (hC : IsGluingMatrix C) (h01 : C 0 1 = 0) (kMinus kPlus : ℤ) :
    gaugeShiftGluing C kMinus kPlus 1 0 = C 1 0 + C 0 0 * (kMinus + kPlus) := by
  rw [gaugeShiftGluing_one_zero, h01, (entry_eq_of_isGluingMatrix_of_zero_one_eq_zero hC h01).2]
  ring

/-- `gaugeShiftGluing` preserves the determinant-($-1$) gluing condition. -/
@[grind =]
theorem isGluingMatrix_gaugeShiftGluing_iff (C : Matrix (Fin 2) (Fin 2) ℤ) (kMinus kPlus : ℤ) :
    IsGluingMatrix (gaugeShiftGluing C kMinus kPlus) ↔ IsGluingMatrix C := by
  rw [isGluingMatrix_def, isGluingMatrix_def, gaugeShiftGluing_def, Matrix.det_mul, Matrix.det_mul]
  have hd1 : (Matrix.of ![![(1 : ℤ), 0], ![kPlus, 1]]).det = 1 := by simp [Matrix.det_fin_two]
  have hd2 : (Matrix.of ![![(1 : ℤ), 0], ![-kMinus, 1]]).det = 1 := by simp [Matrix.det_fin_two]
  rw [hd1, hd2, one_mul, mul_one]

/-- Complete gauge invariance of the Bolsinov--Fomenko $r$-mark under arbitrary integer shifts. -/
@[simp, grind =]
theorem fomenkoMarkR_gaugeShiftGluing (C : Matrix (Fin 2) (Fin 2) ℤ) (kMinus kPlus : ℤ) :
    fomenkoMarkR (gaugeShiftGluing C kMinus kPlus) = fomenkoMarkR C := by
  rw [fomenkoMarkR_def, fomenkoMarkR_def, gaugeShiftGluing_zero_one, gaugeShiftGluing_zero_zero]
  split_ifs with h01
  · rfl
  · congr 1
    have h01Q : (C 0 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h01
    rw [show ((C 0 0 - kMinus * C 0 1 : ℤ) : ℚ) / (C 0 1 : ℚ) =
        (C 0 0 : ℚ) / (C 0 1 : ℚ) - (kMinus : ℚ) by push_cast; field_simp,
      Int.fract, Int.fract, Int.floor_sub_intCast]
    push_cast; ring

/-- Complete gauge invariance of the Bolsinov--Fomenko $\varepsilon$-mark under integer shifts. -/
@[simp, grind =]
theorem fomenkoMarkEps_gaugeShiftGluing (C : Matrix (Fin 2) (Fin 2) ℤ) (kMinus kPlus : ℤ) :
    fomenkoMarkEps (gaugeShiftGluing C kMinus kPlus) = fomenkoMarkEps C := by
  rw [fomenkoMarkEps_def, fomenkoMarkEps_def, gaugeShiftGluing_zero_one, gaugeShiftGluing_zero_zero]
  split_ifs with h01 <;> simp [h01]

/-- Integer-part contribution $\lfloor C_{00} / C_{01} \rfloor$ of an outgoing external edge. -/
def outgoingFloor (C : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := ⌊(C 0 0 : ℚ) / (C 0 1 : ℚ)⌋

/-- Defining formula for `outgoingFloor`. -/
theorem outgoingFloor_def (C : Matrix (Fin 2) (Fin 2) ℤ) :
    outgoingFloor C = ⌊(C 0 0 : ℚ) / (C 0 1 : ℚ)⌋ := (rfl)

/-- Integer-part contribution $\lfloor -C_{11} / C_{01} \rfloor$ of an incoming external edge. -/
def incomingFloor (C : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := ⌊-(C 1 1 : ℚ) / (C 0 1 : ℚ)⌋

/-- Defining formula for `incomingFloor`. -/
theorem incomingFloor_def (C : Matrix (Fin 2) (Fin 2) ℤ) :
    incomingFloor C = ⌊-(C 1 1 : ℚ) / (C 0 1 : ℚ)⌋ := (rfl)

/-- Internal edge contribution $-C_{00} C_{10}$ on an $r = \infty$ edge ($C_{01} = 0$). -/
def internalContrib (C : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := -(C 0 0) * (C 1 0)

/-- Defining formula for `internalContrib`. -/
theorem internalContrib_def (C : Matrix (Fin 2) (Fin 2) ℤ) :
    internalContrib C = -(C 0 0) * (C 1 0) := (rfl)

/-- Reversing an incoming edge converts `incomingFloor` into `outgoingFloor` of `invGluingMatrix`.
-/
@[simp, grind =]
theorem incomingFloor_eq_outgoingFloor_invGluingMatrix (C : Matrix (Fin 2) (Fin 2) ℤ) :
    incomingFloor C = outgoingFloor (invGluingMatrix C) := by
  simp [incomingFloor_def, outgoingFloor_def]

/-- Bolsinov--Fomenko integer $n$-mark of a saddle family. -/
def familyMarkN (outgoing incoming internal : List (Matrix (Fin 2) (Fin 2) ℤ)) : ℤ :=
  (outgoing.map outgoingFloor).sum + (incoming.map incomingFloor).sum +
    (internal.map internalContrib).sum

/-- Defining formula for `familyMarkN`. -/
theorem familyMarkN_def (outgoing incoming internal : List (Matrix (Fin 2) (Fin 2) ℤ)) :
    familyMarkN outgoing incoming internal = (outgoing.map outgoingFloor).sum +
      (incoming.map incomingFloor).sum + (internal.map internalContrib).sum := (rfl)

@[simp, grind =]
theorem familyMarkN_nil : familyMarkN [] [] [] = 0 := (rfl)

/-- Shift law for `outgoingFloor` when $C_{01} \neq 0$: subtracts $k_V$, independent of $k_A$. -/
theorem outgoingFloor_gaugeShiftGluing {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : C 0 1 ≠ 0)
    (kV kA : ℤ) : outgoingFloor (gaugeShiftGluing C kV kA) = outgoingFloor C - kV := by
  rw [outgoingFloor_def, outgoingFloor_def, gaugeShiftGluing_zero_zero, gaugeShiftGluing_zero_one]
  have h01Q : (C 0 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hC
  rw [show ((C 0 0 - kV * C 0 1 : ℤ) : ℚ) / (C 0 1 : ℚ) =
      (C 0 0 : ℚ) / (C 0 1 : ℚ) - (kV : ℚ) by push_cast; field_simp, Int.floor_sub_intCast]

/-- Specialization of `outgoingFloor_gaugeShiftGluing` when $0 < C_{01}$. -/
theorem outgoingFloor_gaugeShiftGluing_of_pos {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : 0 < C 0 1)
    (kV kA : ℤ) : outgoingFloor (gaugeShiftGluing C kV kA) = outgoingFloor C - kV :=
  outgoingFloor_gaugeShiftGluing hC.ne' kV kA

/-- Shift law for `incomingFloor` when $C_{01} \neq 0$: subtracts $k_V$, independent of $k_A$. -/
theorem incomingFloor_gaugeShiftGluing {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : C 0 1 ≠ 0)
    (kA kV : ℤ) : incomingFloor (gaugeShiftGluing C kA kV) = incomingFloor C - kV := by
  rw [incomingFloor_def, incomingFloor_def, gaugeShiftGluing_one_one, gaugeShiftGluing_zero_one]
  have h01Q : (C 0 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hC
  rw [show -((C 1 1 + kV * C 0 1 : ℤ) : ℚ) / (C 0 1 : ℚ) =
      -(C 1 1 : ℚ) / (C 0 1 : ℚ) - (kV : ℚ) by push_cast; field_simp; ring, Int.floor_sub_intCast]

/-- Specialization of `incomingFloor_gaugeShiftGluing` when $0 < C_{01}$. -/
theorem incomingFloor_gaugeShiftGluing_of_pos {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : 0 < C 0 1)
    (kA kV : ℤ) : incomingFloor (gaugeShiftGluing C kA kV) = incomingFloor C - kV :=
  incomingFloor_gaugeShiftGluing hC.ne' kA kV

/-- Shift law for `internalContrib` when $\det C = -1$ and $C_{01} = 0$: subtracts $k_{V_1} +
k_{V_2}$. -/
theorem internalContrib_gaugeShiftGluing {C : Matrix (Fin 2) (Fin 2) ℤ} (hC : IsGluingMatrix C)
    (h01 : C 0 1 = 0) (kV1 kV2 : ℤ) :
    internalContrib (gaugeShiftGluing C kV1 kV2) = internalContrib C - kV1 - kV2 := by
  rw [internalContrib_def, internalContrib_def, gaugeShiftGluing_zero_zero, h01, mul_zero,
    sub_zero, gaugeShiftGluing_one_zero_of_zero_one_eq_zero hC h01]
  have hsq : C 0 0 * C 0 0 = 1 := by
    rcases (entry_eq_of_isGluingMatrix_of_zero_one_eq_zero hC h01).1 with h1 | hm1 <;>
      [simp [h1]; simp [hm1]]
  linear_combination -(kV1 + kV2) * hsq

/-- **Gauge invariance of the saddle-family $n$-mark.** On any saddle-family graph with vertex type
`V`, outgoing external edges (`outSrc`, `outMat`), incoming external edges (`inDst`, `inMat`), and
internal $r = \infty$ edges (`intSrc`, `intDst`, `intMat`), if the sum of incident boundary shifts
vanishes at every vertex $v \in V$, then `familyMarkN` is strictly invariant under
`gaugeShiftGluing` for arbitrary external shifts `kOutA` and `kInA`. -/
theorem familyMarkN_gaugeShift_eq {V : Type*} [DecidableEq V] {mOut mIn mInt : ℕ}
    (outSrc : Fin mOut → V) (outMat : Fin mOut → Matrix (Fin 2) (Fin 2) ℤ)
    (kOutV kOutA : Fin mOut → ℤ)
    (inDst : Fin mIn → V) (inMat : Fin mIn → Matrix (Fin 2) (Fin 2) ℤ)
    (kInA kInV : Fin mIn → ℤ)
    (intSrc intDst : Fin mInt → V) (intMat : Fin mInt → Matrix (Fin 2) (Fin 2) ℤ)
    (kIntSrc kIntDst : Fin mInt → ℤ)
    (hOut : ∀ i, outMat i 0 1 ≠ 0) (hIn : ∀ i, inMat i 0 1 ≠ 0)
    (hIntG : ∀ i, IsGluingMatrix (intMat i)) (hIntZ : ∀ i, intMat i 0 1 = 0)
    (hv : ∀ v : V, (∑ i, if outSrc i = v then kOutV i else 0) +
      (∑ i, if inDst i = v then kInV i else 0) +
      (∑ i, ((if intSrc i = v then kIntSrc i else 0) +
        (if intDst i = v then kIntDst i else 0))) = 0) :
    familyMarkN (List.ofFn fun i ↦ gaugeShiftGluing (outMat i) (kOutV i) (kOutA i))
      (List.ofFn fun i ↦ gaugeShiftGluing (inMat i) (kInA i) (kInV i))
      (List.ofFn fun i ↦ gaugeShiftGluing (intMat i) (kIntSrc i) (kIntDst i)) =
    familyMarkN (List.ofFn outMat) (List.ofFn inMat) (List.ofFn intMat) := by
  let S : Finset V := Finset.univ.image outSrc ∪ Finset.univ.image inDst ∪
    Finset.univ.image intSrc ∪ Finset.univ.image intDst
  have htot : ∑ v ∈ S, ((∑ i, if outSrc i = v then kOutV i else 0) +
      (∑ i, if inDst i = v then kInV i else 0) +
      (∑ i, ((if intSrc i = v then kIntSrc i else 0) +
        (if intDst i = v then kIntDst i else 0)))) = 0 := by simp [hv]
  have h1 : (∑ v ∈ S, ∑ i, if outSrc i = v then kOutV i else 0) = ∑ i, kOutV i := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp [S]
  have h2 : (∑ v ∈ S, ∑ i, if inDst i = v then kInV i else 0) = ∑ i, kInV i := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp [S]
  have h3 : (∑ v ∈ S, ∑ i, ((if intSrc i = v then kIntSrc i else 0) +
      (if intDst i = v then kIntDst i else 0))) = ∑ i, (kIntSrc i + kIntDst i) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib]; simp [S]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3] at htot
  simp only [familyMarkN_def, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  have hO : (∑ i, outgoingFloor (gaugeShiftGluing (outMat i) (kOutV i) (kOutA i))) =
      (∑ i, outgoingFloor (outMat i)) - ∑ i, kOutV i := by
    simp_rw [outgoingFloor_gaugeShiftGluing (hOut _), Finset.sum_sub_distrib]
  have hI : (∑ i, incomingFloor (gaugeShiftGluing (inMat i) (kInA i) (kInV i))) =
      (∑ i, incomingFloor (inMat i)) - ∑ i, kInV i := by
    simp_rw [incomingFloor_gaugeShiftGluing (hIn _), Finset.sum_sub_distrib]
  have hM : (∑ i, internalContrib (gaugeShiftGluing (intMat i) (kIntSrc i) (kIntDst i))) =
      (∑ i, internalContrib (intMat i)) - ∑ i, (kIntSrc i + kIntDst i) := by
    have hstep : ∀ i, internalContrib (gaugeShiftGluing (intMat i) (kIntSrc i) (kIntDst i)) =
        internalContrib (intMat i) - (kIntSrc i + kIntDst i) := fun i ↦ by
      rw [internalContrib_gaugeShiftGluing (hIntG i) (hIntZ i)]; ring
    simp_rw [hstep, Finset.sum_sub_distrib]
  rw [hO, hI, hM]; linarith

/-! ### Orientation reversal and the projective-plane molecule flip -/

/-- Basis change $\begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$ on an elliptic $3$-atom $A$ under
ambient orientation reversal. -/
def orientRevElliptic : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 0], ![0, 1]]

/-- Defining formula for `orientRevElliptic`. -/
theorem orientRevElliptic_def : orientRevElliptic = Matrix.of ![![-1, 0], ![0, 1]] := (rfl)

/-- Basis change $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ on a saddle $3$-atom $V$ under
ambient orientation reversal. -/
def orientRevSaddle : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]

/-- Defining formula for `orientRevSaddle`. -/
theorem orientRevSaddle_def : orientRevSaddle = Matrix.of ![![1, 0], ![0, -1]] := (rfl)

/-- Transformation of a $V \to A$ gluing matrix under ambient orientation reversal. -/
def orientRevVToA (C : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  orientRevElliptic * C * orientRevSaddle

/-- Transformation of an $A \to V$ gluing matrix under ambient orientation reversal. -/
def orientRevAToV (C : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  orientRevSaddle * C * orientRevElliptic

/-- Transformation of a $V \to V$ gluing matrix under ambient orientation reversal. -/
def orientRevVToV (C : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  orientRevSaddle * C * orientRevSaddle

/-- Transformation of an $A \to A$ gluing matrix under ambient orientation reversal. -/
def orientRevAToA (C : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  orientRevElliptic * C * orientRevElliptic

/-- Explicit entry formula for `orientRevVToA`. -/
@[simp, grind =]
theorem orientRevVToA_eq (C : Matrix (Fin 2) (Fin 2) ℤ) :
    orientRevVToA C = Matrix.of ![![-C 0 0, C 0 1], ![C 1 0, -C 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [orientRevVToA, orientRevElliptic_def, orientRevSaddle_def, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Explicit entry formula for `orientRevAToV`. -/
@[simp, grind =]
theorem orientRevAToV_eq (C : Matrix (Fin 2) (Fin 2) ℤ) :
    orientRevAToV C = Matrix.of ![![-C 0 0, C 0 1], ![C 1 0, -C 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [orientRevAToV, orientRevElliptic_def, orientRevSaddle_def, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Explicit entry formula for `orientRevVToV`. -/
@[simp, grind =]
theorem orientRevVToV_eq (C : Matrix (Fin 2) (Fin 2) ℤ) :
    orientRevVToV C = Matrix.of ![![C 0 0, -C 0 1], ![-C 1 0, C 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [orientRevVToV, orientRevSaddle_def, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

/-- Explicit entry formula for `orientRevAToA`. -/
@[simp, grind =]
theorem orientRevAToA_eq (C : Matrix (Fin 2) (Fin 2) ℤ) :
    orientRevAToA C = Matrix.of ![![C 0 0, -C 0 1], ![-C 1 0, C 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [orientRevAToA, orientRevElliptic_def, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

/-- Orientation reversal negates the internal edge contribution on $V \to V$ edges. -/
theorem internalContrib_orientRevVToV (C : Matrix (Fin 2) (Fin 2) ℤ) :
    internalContrib (orientRevVToV C) = -internalContrib C := by
  simp [internalContrib_def, orientRevVToV_eq]

/-- Outgoing $V \to A$ gluing matrices of the two-vertex saddle family on $S^*\mathbb{R}P^2$. -/
def rp2OutgoingMatrices : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  [Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![1, 2], ![1, 1]]]

/-- Incoming $A \to V$ gluing matrices of the two-vertex saddle family on $S^*\mathbb{R}P^2$. -/
def rp2IncomingMatrices : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  [Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![-1, 2], ![1, -1]]]

/-- Internal $V \to V$ gluing matrix of the two-vertex saddle family on $S^*\mathbb{R}P^2$. -/
def rp2InternalMatrices : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  [Matrix.of ![![-1, 0], ![-2, 1]]]

/-- On the $\mathbb{R}P^2$ molecule saddle family, `familyMarkN` evaluates to $-2$. -/
theorem rp2FamilyMarkN_eq_neg_two :
    familyMarkN rp2OutgoingMatrices rp2IncomingMatrices rp2InternalMatrices = -2 := by
  simp only [familyMarkN_def, rp2OutgoingMatrices, rp2IncomingMatrices, rp2InternalMatrices,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, outgoingFloor_def,
    incomingFloor_def, internalContrib_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; norm_num

/-- After reversing orientation on the $\mathbb{R}P^2$ molecule saddle family, `familyMarkN` flips
from $-2$ to $0$. -/
theorem rp2FamilyMarkN_orientRev_eq_zero :
    familyMarkN (rp2OutgoingMatrices.map orientRevVToA) (rp2IncomingMatrices.map orientRevAToV)
      (rp2InternalMatrices.map orientRevVToV) = 0 := by
  simp only [familyMarkN_def, rp2OutgoingMatrices, rp2IncomingMatrices, rp2InternalMatrices,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, orientRevVToA_eq, orientRevAToV_eq,
    orientRevVToV_eq, outgoingFloor_def, incomingFloor_def, internalContrib_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-! ### Glued solid tori and topological classification of $A - A$ molecules -/

/-- Generating relation on `SolidTorus ⊕ SolidTorus` identifying `boundaryInclusion q` in the left
solid torus ($V_+$) with `boundaryInclusion (C.transpose.torusMap q)` in the right solid torus
($V_-$), realizing $(\lambda_+, \mu_+) = C (\lambda_-, \mu_-)$ on boundary homology cycles. -/
inductive GluedSolidToriRel (C : Matrix (Fin 2) (Fin 2) ℤ) :
    SolidTorus ⊕ SolidTorus → SolidTorus ⊕ SolidTorus → Prop
  /-- Boundary gluing relation along `C.transpose.torusMap`. -/
  | glue (q : Circle × Circle) :
      GluedSolidToriRel C (Sum.inl (SolidTorus.boundaryInclusion q))
        (Sum.inr (SolidTorus.boundaryInclusion (C.transpose.torusMap q)))

/-- Three-manifold obtained by gluing two copies of `TauCeti.SolidTorus` along their boundary tori
via the cycle gluing matrix $C$. -/
def GluedSolidTori (C : Matrix (Fin 2) (Fin 2) ℤ) : Type := Quot (GluedSolidToriRel C)

/-- Quotient topology on `GluedSolidTori C`. -/
instance instTopologicalSpaceGluedSolidTori (C : Matrix (Fin 2) (Fin 2) ℤ) :
    TopologicalSpace (GluedSolidTori C) :=
  inferInstanceAs (TopologicalSpace (Quot (GluedSolidToriRel C)))

/-- Continuous inclusion of the left solid torus $V_+$ into `GluedSolidTori C`. -/
def GluedSolidTori.inl (C : Matrix (Fin 2) (Fin 2) ℤ) : C(SolidTorus, GluedSolidTori C) :=
  ⟨fun x ↦ Quot.mk (GluedSolidToriRel C) (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- Continuous inclusion of the right solid torus $V_-$ into `GluedSolidTori C`. -/
def GluedSolidTori.inr (C : Matrix (Fin 2) (Fin 2) ℤ) : C(SolidTorus, GluedSolidTori C) :=
  ⟨fun x ↦ Quot.mk (GluedSolidToriRel C) (Sum.inr x), continuous_quot_mk.comp continuous_inr⟩

/-- Boundary identification identity inside `GluedSolidTori C`. -/
theorem GluedSolidTori.inl_boundaryInclusion (C : Matrix (Fin 2) (Fin 2) ℤ)
    (q : Circle × Circle) :
    GluedSolidTori.inl C (SolidTorus.boundaryInclusion q) =
      GluedSolidTori.inr C (SolidTorus.boundaryInclusion (C.transpose.torusMap q)) :=
  Quot.sound (GluedSolidToriRel.glue q)

/-- Universal homeomorphism constructor identifying `GluedSolidTori C` with any space `Y` covered
by two closed embeddings of `SolidTorus` meeting along `C.transpose.torusMap`. -/
noncomputable def gluedSolidToriHomeomorphOfCover {C : Matrix (Fin 2) (Fin 2) ℤ}
    {Y : Type*} [TopologicalSpace Y] {iL iR : SolidTorus → Y}
    (hiL : IsClosedEmbedding iL) (hiR : IsClosedEmbedding iR) (hcov : range iL ∪ range iR = univ)
    (hglue : ∀ q, iL (SolidTorus.boundaryInclusion q) =
      iR (SolidTorus.boundaryInclusion (C.transpose.torusMap q)))
    (hinter : ∀ x p, iL x = iR p → ∃ q, x = SolidTorus.boundaryInclusion q ∧
      p = SolidTorus.boundaryInclusion (C.transpose.torusMap q)) : GluedSolidTori C ≃ₜ Y := by
  have hfwdRel : ∀ a b, GluedSolidToriRel C a b → Sum.elim iL iR a = Sum.elim iL iR b := by
    rintro _ _ ⟨q⟩; exact hglue q
  let bwd : C(Y, GluedSolidTori C) :=
    ContinuousMap.glueClosedEmbeddings (GluedSolidTori.inl C) (GluedSolidTori.inr C)
      hiL hiR hcov (fun x p hxp ↦ by
        obtain ⟨q, rfl, rfl⟩ := hinter x p hxp; exact GluedSolidTori.inl_boundaryInclusion C q)
  refine ⟨⟨Quot.lift (Sum.elim iL iR) hfwdRel, bwd, Quot.ind fun s ↦ ?_, fun y ↦ ?_⟩,
    continuous_quot_lift hfwdRel (hiL.continuous.sumElim hiR.continuous), bwd.continuous⟩
  · cases s with
    | inl x => exact ContinuousMap.glueClosedEmbeddings_apply_left _ _ hiL hiR hcov _ x
    | inr p => exact ContinuousMap.glueClosedEmbeddings_apply_right _ _ hiL hiR hcov _ p
  · obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := hcov.symm ▸ mem_univ y
    · rw [show bwd (iL x) = GluedSolidTori.inl C x from
        ContinuousMap.glueClosedEmbeddings_apply_left _ _ hiL hiR hcov _ x]; rfl
    · rw [show bwd (iR p) = GluedSolidTori.inr C p from
        ContinuousMap.glueClosedEmbeddings_apply_right _ _ hiL hiR hcov _ p]; rfl

/-- Meridian-disc twists induce `GluedSolidTori (gaugeShiftGluing C kMinus kPlus) ≃ₜ
GluedSolidTori C` for all $k_-, k_+ \in \mathbb{Z}$. -/
noncomputable def gluedSolidToriGaugeHomeomorph (C : Matrix (Fin 2) (Fin 2) ℤ)
    (kMinus kPlus : ℤ) : GluedSolidTori (gaugeShiftGluing C kMinus kPlus) ≃ₜ GluedSolidTori C := by
  have hrel : ∀ kM kP (D : Matrix (Fin 2) (Fin 2) ℤ) (q : Circle × Circle),
      GluedSolidTori.inl D (SolidTorus.twist kP (SolidTorus.boundaryInclusion q)) =
        GluedSolidTori.inr D (SolidTorus.twist kM
          (SolidTorus.boundaryInclusion ((gaugeShiftGluing D kM kP).transpose.torusMap q))) := by
    intro kM kP D q; rw [SolidTorus.twist_boundaryInclusion, SolidTorus.twist_boundaryInclusion]
    have hL : (q.1 * q.2 ^ kP, q.2) = (Matrix.of ![![1, kP], ![0, 1]]).torusMap q := by
      simp [Matrix.torusMap_apply]
    have hR : (((gaugeShiftGluing D kM kP).transpose.torusMap q).1 *
        ((gaugeShiftGluing D kM kP).transpose.torusMap q).2 ^ kM,
        ((gaugeShiftGluing D kM kP).transpose.torusMap q).2) =
        (Matrix.of ![![1, kM], ![0, 1]] * (gaugeShiftGluing D kM kP).transpose).torusMap q := by
      rw [← Matrix.torusMap_torusMap]; simp [Matrix.torusMap_apply]
    rw [hL, GluedSolidTori.inl_boundaryInclusion, Matrix.torusMap_torusMap, hR]; congr 3
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        gaugeShiftGluing_zero_zero, gaugeShiftGluing_zero_one, gaugeShiftGluing_one_zero,
        gaugeShiftGluing_one_one] <;> ring
  let mapFrom (D E : Matrix (Fin 2) (Fin 2) ℤ) (kM kP : ℤ)
      (hDE : ∀ q, GluedSolidTori.inl E (SolidTorus.twist kP (SolidTorus.boundaryInclusion q)) =
        GluedSolidTori.inr E (SolidTorus.twist kM
          (SolidTorus.boundaryInclusion (D.transpose.torusMap q)))) :
      C(GluedSolidTori D, GluedSolidTori E) :=
    ⟨Quot.lift (Sum.elim (fun x ↦ GluedSolidTori.inl E (SolidTorus.twist kP x))
        (fun p ↦ GluedSolidTori.inr E (SolidTorus.twist kM p))) (by rintro _ _ ⟨q⟩; exact hDE q),
      continuous_quot_lift _
        (((GluedSolidTori.inl E).continuous.comp (SolidTorus.twist kP).continuous).sumElim
          ((GluedSolidTori.inr E).continuous.comp (SolidTorus.twist kM).continuous))⟩
  have hback : gaugeShiftGluing (gaugeShiftGluing C kMinus kPlus) (-kMinus) (-kPlus) = C := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, gaugeShiftGluing_zero_zero, gaugeShiftGluing_zero_one,
        gaugeShiftGluing_one_zero, gaugeShiftGluing_one_one] <;> ring
  let fwd := mapFrom (gaugeShiftGluing C kMinus kPlus) C kMinus kPlus (hrel kMinus kPlus C)
  let bwd := mapFrom C (gaugeShiftGluing C kMinus kPlus) (-kMinus) (-kPlus) (fun q ↦ by
    have h := hrel (-kMinus) (-kPlus) (gaugeShiftGluing C kMinus kPlus) q; rwa [hback] at h)
  refine ⟨⟨fwd, bwd, Quot.ind fun s ↦ ?_, Quot.ind fun s ↦ ?_⟩, fwd.continuous, bwd.continuous⟩
  · cases s with
    | inl x =>
      change GluedSolidTori.inl _ (SolidTorus.twist (-kPlus) (SolidTorus.twist kPlus x)) =
        GluedSolidTori.inl _ x; rw [← SolidTorus.twist_symm, Homeomorph.symm_apply_apply]
    | inr p =>
      change GluedSolidTori.inr _ (SolidTorus.twist (-kMinus) (SolidTorus.twist kMinus p)) =
        GluedSolidTori.inr _ p; rw [← SolidTorus.twist_symm, Homeomorph.symm_apply_apply]
  · cases s with
    | inl x =>
      change GluedSolidTori.inl _ (SolidTorus.twist kPlus (SolidTorus.twist (-kPlus) x)) =
        GluedSolidTori.inl _ x; rw [← SolidTorus.twist_symm, Homeomorph.apply_symm_apply]
    | inr p =>
      change GluedSolidTori.inr _ (SolidTorus.twist kMinus (SolidTorus.twist (-kMinus) p)) =
        GluedSolidTori.inr _ p; rw [← SolidTorus.twist_symm, Homeomorph.apply_symm_apply]

private noncomputable def gluedSolidToriHomeomorphOfUnknotDehnFilling
    {C : Matrix (Fin 2) (Fin 2) ℤ}
    {s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H}
    {Y : Type*} [TopologicalSpace Y]
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s Y) (ψ : SolidTorus ≃ₜ SolidTorus)
    (hmap : ∀ q, SolidTorus.boundaryInclusion (F.gluing q).swap =
      ψ (SolidTorus.boundaryInclusion (C.transpose.torusMap q))) : GluedSolidTori C ≃ₜ Y := by
  let iR : SolidTorus → Y := F.exteriorEmbedding ∘ unknotExteriorHomeomorph.symm ∘ ψ
  have hiR : IsClosedEmbedding iR := F.isClosedEmbedding_exteriorEmbedding.comp
    (unknotExteriorHomeomorph.symm.isClosedEmbedding.comp ψ.isClosedEmbedding)
  have hcov : range F.solidTorusEmbedding ∪ range iR = univ := by
    have hrR : range iR = range F.exteriorEmbedding := by
      dsimp only [iR]; rw [(unknotExteriorHomeomorph.symm.surjective.comp ψ.surjective).range_comp]
    rw [hrR, union_comm]; exact F.range_union_range
  refine gluedSolidToriHomeomorphOfCover F.isClosedEmbedding_solidTorusEmbedding hiR hcov
    (fun q ↦ ?_) (fun x p hxp ↦ ?_)
  · simp only [iR, Function.comp_apply, ← hmap q,
      ← unknotExteriorHomeomorph_exteriorBoundaryInclusion, Homeomorph.symm_apply_apply,
      F.exteriorEmbedding_exteriorBoundaryInclusion]
  · obtain ⟨q, rfl, hxq⟩ := DehnFilling.exteriorEmbedding_eq_solidTorusEmbedding_iff.mp hxp.symm
    have hxq' := congrArg unknotExteriorHomeomorph hxq
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply,
      unknotExteriorHomeomorph_exteriorBoundaryInclusion] at hxq'
    exact ⟨q, rfl, ψ.injective (by rw [hxq', hmap q])⟩

/-- For $C = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ ($r = \infty, \varepsilon = 1$), the
glued $A - A$ manifold is homeomorphic to $S^1 \times S^2$. -/
theorem nonempty_gluedSolidTori_homeomorph_s1_prod_s2_diag :
    Nonempty (GluedSolidTori (Matrix.of ![![1, 0], ![0, -1]]) ≃ₜ
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨gluedSolidToriHomeomorphOfUnknotDehnFilling unknotZeroDehnFilling
    ((Homeomorph.refl _).prodCongr (Homeomorph.inv Circle)) fun _ ↦ by
      ext <;> simp [Matrix.torusMap_apply]⟩

/-- For $C = \begin{pmatrix} 1 & 0 \\ 1 & -1 \end{pmatrix}$ ($r = \infty, \varepsilon = 1$), the
glued $A - A$ manifold is homeomorphic to $S^1 \times S^2$. -/
theorem nonempty_gluedSolidTori_homeomorph_s1_prod_s2_shear :
    Nonempty (GluedSolidTori (Matrix.of ![![1, 0], ![1, -1]]) ≃ₜ
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := nonempty_gluedSolidTori_homeomorph_s1_prod_s2_diag
  have hEq : Matrix.of ![![(1 : ℤ), 0], ![1, -1]] =
      gaugeShiftGluing (Matrix.of ![![1, 0], ![0, -1]]) 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact hEq ▸ ⟨(gluedSolidToriGaugeHomeomorph _ 0 1).trans e⟩

/-- For $C = \begin{pmatrix} 1 & 1 \\ 0 & -1 \end{pmatrix}$ ($r = 0, \varepsilon = 1$), the glued
$A - A$ manifold is homeomorphic to $S^3 \subset \mathbb{R}^4$. -/
theorem nonempty_gluedSolidTori_homeomorph_s3 :
    Nonempty (GluedSolidTori (Matrix.of ![![1, 1], ![0, -1]]) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have heSwap := gluedSolidToriHomeomorphOfUnknotDehnFilling
    isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling (Homeomorph.refl _)
    (C := Matrix.of ![![0, 1], ![1, 0]]) (fun _ ↦ by ext <;> simp [Matrix.torusMap_apply])
  have hEq : Matrix.of ![![(1 : ℤ), 1], ![0, -1]] =
      gaugeShiftGluing (Matrix.of ![![0, 1], ![1, 0]]) (-1) (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact hEq ▸ ⟨(gluedSolidToriGaugeHomeomorph _ (-1) (-1)).trans heSwap⟩

/-- General lens-space classification: whenever $s p + t q = 1$ and $\ell_1 = -q \ell_0 \pmod p$,
`GluedSolidTori ![![q, p], ![s, -t]]` is homeomorphic to `TauCeti.LensSpace p ℓ`. -/
theorem nonempty_gluedSolidTori_homeomorph_lensSpace (p : ℕ) [NeZero p]
    (ℓ : Fin 2 → (ZMod p)ˣ) {q s t : ℤ} (hst : s * p + t * q = 1)
    (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0) :
    Nonempty (GluedSolidTori (Matrix.of ![![q, (p : ℤ)], ![s, -t]]) ≃ₜ LensSpace p ℓ) :=
  ⟨gluedSolidToriHomeomorphOfUnknotDehnFilling (unknotLensSpaceDehnFilling p ℓ hst hℓ)
    (Homeomorph.refl _) fun _ ↦ by ext <;> simp [Matrix.torusMap_apply]⟩

/-- For $C = \begin{pmatrix} 1 & 2 \\ 0 & -1 \end{pmatrix}$ ($r = 1/2, \varepsilon = 1$), the glued
$A - A$ manifold is homeomorphic to $L(2; 1, 1)$. -/
theorem nonempty_gluedSolidTori_homeomorph_lensSpace_two :
    Nonempty (GluedSolidTori (Matrix.of ![![1, 2], ![0, -1]]) ≃ₜ LensSpace 2 ![1, 1]) := by
  simpa using nonempty_gluedSolidTori_homeomorph_lensSpace 2 ![1, 1]
    (q := 1) (s := 0) (t := 1) (by norm_num) (by decide)

/-- For $C = \begin{pmatrix} 3 & 4 \\ 1 & 1 \end{pmatrix}$, `GluedSolidTori C` is homeomorphic to
$L(4; 1, 1)$. -/
theorem nonempty_gluedSolidTori_homeomorph_lensSpace_four_three :
    Nonempty (GluedSolidTori (Matrix.of ![![3, 4], ![1, 1]]) ≃ₜ LensSpace 4 ![1, 1]) := by
  simpa using nonempty_gluedSolidTori_homeomorph_lensSpace 4 ![1, 1]
    (q := 3) (s := 1) (t := -1) (by norm_num) (by decide)

/-- For $C = \begin{pmatrix} -1 & 4 \\ 0 & 1 \end{pmatrix}$, `GluedSolidTori C` is homeomorphic to
$L(4; 1, 1)$. -/
theorem nonempty_gluedSolidTori_homeomorph_lensSpace_four_neg_one :
    Nonempty (GluedSolidTori (Matrix.of ![![-1, 4], ![0, 1]]) ≃ₜ LensSpace 4 ![1, 1]) := by
  simpa using nonempty_gluedSolidTori_homeomorph_lensSpace 4 ![1, 1]
    (q := -1) (s := 0) (t := -1) (by norm_num) (by decide)

/-- Both $\begin{pmatrix} 3 & 4 \\ 1 & 1 \end{pmatrix}$ and
$\begin{pmatrix} -1 & 4 \\ 0 & 1 \end{pmatrix}$ have oriented mark $r = 3/4 \neq 1/4$ and
unoriented mark $1/4$. -/
theorem fomenkoMarkR_three_four_ne_quarter :
    fomenkoMarkR (Matrix.of ![![3, 4], ![1, 1]]) = .finite (3 / 4) ∧
      fomenkoMarkR (Matrix.of ![![-1, 4], ![0, 1]]) = .finite (3 / 4) ∧
      fomenkoUnorientedMarkR (fomenkoMarkR (Matrix.of ![![3, 4], ![1, 1]])) = .finite (1 / 4) ∧
      fomenkoMarkR (Matrix.of ![![3, 4], ![1, 1]]) ≠ .finite (1 / 4) := by
  have h1 : fomenkoMarkR (Matrix.of ![![3, 4], ![1, 1]]) = .finite (3 / 4) := by
    rw [fomenkoMarkR_def]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [show Int.fract ((3 : ℚ) / 4) = 3 / 4 from
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  have h2 : fomenkoMarkR (Matrix.of ![![-1, 4], ![0, 1]]) = .finite (3 / 4) := by
    have hEq : Matrix.of ![![(-1 : ℤ), 4], ![0, 1]] =
        gaugeShiftGluing (Matrix.of ![![3, 4], ![1, 1]]) 1 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hEq, fomenkoMarkR_gaugeShiftGluing, h1]
  have h3 : fomenkoUnorientedMarkR (.finite (3 / 4)) = .finite (1 / 4) := by
    rw [fomenkoUnorientedMarkR_finite, show Int.fract (-(3 / 4 : ℚ)) = 1 / 4 by
      rw [Int.fract, show ⌊-(3 / 4 : ℚ)⌋ = -1 from
        Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]; norm_num]; norm_num
  refine ⟨h1, h2, by rw [h1, h3], fun hEq ↦ ?_⟩
  rw [h1] at hEq; injection hEq with hq; norm_num at hq

/-- Topological sharpness: $S^3$ is not homeomorphic to $L(4; 1, 1)$. -/
theorem not_nonempty_sphere_homeomorph_lensSpace_four :
    ¬ Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ LensSpace 4 ![1, 1]) := by
  rintro ⟨φ⟩
  obtain ⟨eS3⟩ := nonempty_gluedSolidTori_homeomorph_s3
  have hL1 : Nonempty (GluedSolidTori (Matrix.of ![![1, 1], ![0, -1]]) ≃ₜ LensSpace 1 ![1, 1]) := by
    simpa using nonempty_gluedSolidTori_homeomorph_lensSpace 1 ![1, 1]
      (q := 1) (s := 0) (t := 1) (by norm_num) (Subsingleton.elim _ _)
  obtain ⟨eL1⟩ := hL1
  exact absurd (LensSpace.eq_of_homeomorph (m := 1) ![1, 1] ![1, 1] le_rfl le_rfl
    (eL1.symm.trans (eS3.trans φ))) (by decide)

/-- Topological sharpness: $L(2; 1, 1)$ is not homeomorphic to $L(4; 1, 1)$. -/
theorem not_nonempty_lensSpace_two_homeomorph_four :
    ¬ Nonempty (LensSpace 2 ![1, 1] ≃ₜ LensSpace 4 ![1, 1]) := fun ⟨φ⟩ ↦
  absurd (LensSpace.eq_of_homeomorph (m := 2) ![1, 1] ![1, 1] le_rfl le_rfl φ) (by decide)

/-! ### Topalov's formula and first-homology relation determinant -/

/-- Rational saddle-family energy $n + \sum r_j + p / 2$. -/
def familyEnergy (n : ℤ) (outR : List ℚ) (starCount : ℕ) : ℚ :=
  (n : ℚ) + outR.sum + (starCount : ℚ) / 2

/-- Defining formula for `familyEnergy`. -/
theorem familyEnergy_def (n : ℤ) (outR : List ℚ) (starCount : ℕ) :
    familyEnergy n outR starCount = (n : ℚ) + outR.sum + (starCount : ℚ) / 2 := (rfl)

@[simp, grind =]
theorem familyEnergy_nil_zero (n : ℤ) : familyEnergy n [] 0 = n := by simp [familyEnergy_def]

/-- Topalov's numerical invariant $N(W^*) = 2^p (\prod_j \beta_j) \cdot |n + \sum_j r_j + p / 2|$.
-/
def equippedMoleculeEnergy (outBeta : List ℤ) (starCount : ℕ) (n : ℤ) (outR : List ℚ) : ℚ :=
  (2 : ℚ) ^ starCount * (outBeta.prod : ℚ) * |familyEnergy n outR starCount|

/-- Defining formula for `equippedMoleculeEnergy`. -/
theorem equippedMoleculeEnergy_def (outBeta : List ℤ) (starCount : ℕ) (n : ℤ) (outR : List ℚ) :
    equippedMoleculeEnergy outBeta starCount n outR =
      (2 : ℚ) ^ starCount * (outBeta.prod : ℚ) * |familyEnergy n outR starCount| := (rfl)

@[simp, grind =]
theorem equippedMoleculeEnergy_zero_stars (outBeta : List ℤ) (n : ℤ) (outR : List ℚ) :
    equippedMoleculeEnergy outBeta 0 n outR = (outBeta.prod : ℚ) * |familyEnergy n outR 0| := by
  simp [equippedMoleculeEnergy_def]

/-- Integer $(m + 1) \times (m + 1)$ presentation matrix of
$\mathbb{Z}^{m + 1} / \langle \sum_j \mu_j = 0,\; \alpha_j \lambda + \beta_j \mu_j = 0 \rangle$. -/
def starlessRelationMatrix {m : ℕ} (C : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i k ↦ Fin.cases (Fin.cases 0 (fun _ ↦ 1) k)
    (fun j ↦ Fin.cases (C j 0 0) (fun l ↦ if j = l then C j 0 1 else 0) k) i

/-- Defining formula for `starlessRelationMatrix`. -/
theorem starlessRelationMatrix_def {m : ℕ} (C : Fin m → Matrix (Fin 2) (Fin 2) ℤ) :
    starlessRelationMatrix C = Matrix.of fun i k ↦ Fin.cases (Fin.cases 0 (fun _ ↦ 1) k)
      (fun j ↦ Fin.cases (C j 0 0) (fun l ↦ if j = l then C j 0 1 else 0) k) i := (rfl)

/-- Exact determinant of `starlessRelationMatrix C` when $0 < C_j(0, 1)$ for every $j$:
$\det R_m = -\sum_j \alpha_j \prod_{k \neq j} \beta_k$. -/
theorem det_starlessRelationMatrix {m : ℕ} (C : Fin m → Matrix (Fin 2) (Fin 2) ℤ)
    (hβ : ∀ j, 0 < C j 0 1) :
    (starlessRelationMatrix C).det =
      -∑ j : Fin m, C j 0 0 * ∏ k ∈ Finset.univ.erase j, C k 0 1 := by
  have hβQ : ∀ j, (C j 0 1 : ℚ) ≠ 0 := fun j ↦ Int.cast_ne_zero.mpr (hβ j).ne'
  apply Int.cast_injective (α := ℚ)
  let MQ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    (Int.castRingHom ℚ).mapMatrix (starlessRelationMatrix C)
  rw [show ((starlessRelationMatrix C).det : ℚ) = MQ.det from
    RingHom.map_det (Int.castRingHom ℚ) (starlessRelationMatrix C)]
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun i k ↦
    Fin.cases (Fin.cases 1 (fun l ↦ -(1 / (C l 0 1 : ℚ))) k)
      (fun j ↦ Fin.cases 0 (fun l ↦ if j = l then 1 else 0) k) i
  have hE_upper : E.IsUpperTriangular := fun i k hik ↦ by
    change k < i at hik; cases i using Fin.cases with
    | zero => exact absurd hik (Fin.not_lt_zero _)
    | succ j =>
      cases k using Fin.cases with
      | zero => simp [E]
      | succ l => simp [E, show j ≠ l from fun h ↦ by subst h; exact lt_irrefl _ hik]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_upper]
    exact Finset.prod_eq_one fun i _ ↦ by cases i using Fin.cases <;> simp [E]
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := E * MQ
  have hLT_upper : L.transpose.IsUpperTriangular := fun i k hik ↦ by
    change k < i at hik; cases i using Fin.cases with
    | zero => exact absurd hik (Fin.not_lt_zero _)
    | succ l =>
      cases k using Fin.cases with
      | zero =>
        simp only [Matrix.transpose_apply, L, Matrix.mul_apply, Fin.sum_univ_succ, E, MQ,
          starlessRelationMatrix_def, RingHom.mapMatrix_apply, Matrix.map_apply,
          Int.coe_castRingHom, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Int.cast_one,
          mul_one, Int.cast_ite, Int.cast_zero]
        have hsum : (∑ x : Fin m, -(1 / (C x 0 1 : ℚ)) *
            (if x = l then (C x 0 1 : ℚ) else 0)) = -1 := by
          rw [Finset.sum_eq_single l]
          · simp [hβQ l]
          · exact fun b _ hbl ↦ by simp [hbl]
          · exact fun hl ↦ absurd (Finset.mem_univ l) hl
        linarith
      | succ j =>
        have hjl : j ≠ l := ne_of_lt (Fin.succ_lt_succ_iff.mp hik)
        simp only [Matrix.transpose_apply, L, Matrix.mul_apply, Fin.sum_univ_succ, E, MQ,
          starlessRelationMatrix_def, RingHom.mapMatrix_apply, Matrix.map_apply,
          Int.coe_castRingHom, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxj : j = x
        · subst hxj; simp [hjl]
        · simp [hxj]
  have hL_det : L.det = (-∑ j : Fin m, (C j 0 0 : ℚ) / (C j 0 1 : ℚ)) *
      ∏ k : Fin m, (C k 0 1 : ℚ) := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hLT_upper, Fin.prod_univ_succ]
    simp only [Matrix.transpose_apply]; congr 1
    · simp only [L, Matrix.mul_apply, Fin.sum_univ_succ, E, MQ, starlessRelationMatrix_def,
        RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, Int.cast_zero, mul_zero, zero_add, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [L, Matrix.mul_apply, Fin.sum_univ_succ, E, MQ, starlessRelationMatrix_def,
        RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · exact fun b _ hbk ↦ by simp [Ne.symm hbk]
      · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  rw [show MQ.det = L.det by rw [show L.det = E.det * MQ.det from Matrix.det_mul E MQ, hE_det,
    one_mul], hL_det, neg_mul, Finset.sum_mul]; push_cast; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (C k 0 1 : ℚ)) (Finset.mem_univ j)]
  field_simp [hβQ j]

/-- **Topalov's formula for a starless single-node saddle family**: for $m$ outgoing $V \to A$
matrices $C_j$ with $0 < C_j(0, 1)$, `equippedMoleculeEnergy` equals
$|\sum_j C_j(0, 0) \prod_{k \neq j} C_k(0, 1)| = |(\det R_m : \mathbb{Q})|$. -/
theorem equippedMoleculeEnergy_starless_single_node {m : ℕ}
    (C : Fin m → Matrix (Fin 2) (Fin 2) ℤ) (hβ : ∀ j, 0 < C j 0 1) :
    equippedMoleculeEnergy (List.ofFn fun j ↦ C j 0 1) 0 (familyMarkN (List.ofFn C) [] [])
        (List.ofFn fun j ↦ Int.fract ((C j 0 0 : ℚ) / (C j 0 1 : ℚ))) =
      |∑ j : Fin m, (C j 0 0 : ℚ) * ∏ k ∈ Finset.univ.erase j, (C k 0 1 : ℚ)| ∧
      |∑ j : Fin m, (C j 0 0 : ℚ) * ∏ k ∈ Finset.univ.erase j, (C k 0 1 : ℚ)| =
        |((starlessRelationMatrix C).det : ℚ)| := by
  have hβQ_pos : ∀ j, 0 < (C j 0 1 : ℚ) := fun j ↦ Int.cast_pos.mpr (hβ j)
  refine ⟨?_, by rw [det_starlessRelationMatrix C hβ]; push_cast; rw [abs_neg]⟩
  rw [equippedMoleculeEnergy_zero_stars, familyEnergy_def]
  simp only [List.prod_ofFn, Int.cast_prod, familyMarkN_def, List.map_ofFn, List.map_nil,
    List.sum_nil, add_zero, Function.comp_def, List.sum_ofFn, Nat.cast_zero, zero_div, Int.cast_sum]
  have hsum : (∑ j : Fin m, (outgoingFloor (C j) : ℚ)) +
      (∑ j : Fin m, Int.fract ((C j 0 0 : ℚ) / (C j 0 1 : ℚ))) =
      ∑ j : Fin m, (C j 0 0 : ℚ) / (C j 0 1 : ℚ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [outgoingFloor_def, Int.floor_add_fract]
  rw [hsum, ← abs_of_pos (Finset.prod_pos fun k _ ↦ hβQ_pos k), ← abs_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (C k 0 1 : ℚ)) (Finset.mem_univ j)]
  field_simp [(hβQ_pos j).ne']

private theorem four_mul_abs_add_one_eq_four_iff (n : ℤ) :
    4 * |(n : ℚ) + 1| = 4 ↔ n = 0 ∨ n = -2 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
  have habs : |(n : ℚ) + 1| = 1 := by linarith
  rcases abs_cases ((n : ℚ) + 1) with ⟨hval, _⟩ | ⟨hval, _⟩
  · exact Or.inl (by exact_mod_cast (show (n : ℚ) = 0 by linarith [habs, hval]))
  · exact Or.inr (by exact_mod_cast (show (n : ℚ) = -2 by linarith [habs, hval]))

/-- Topalov deduction for $\beta = [2, 2]$, $r = [1/2, 1/2]$, $p = 0$: $N(W^*) = 4 \iff n \in
\{0, -2\}$. -/
theorem equippedMoleculeEnergy_two_two_half_eq_four_iff (n : ℤ) :
    equippedMoleculeEnergy [2, 2] 0 n [1 / 2, 1 / 2] = 4 ↔ n = 0 ∨ n = -2 := by
  rw [equippedMoleculeEnergy_def, familyEnergy_def]
  simp only [pow_zero, one_mul, List.prod_cons, List.prod_nil, mul_one, List.sum_cons,
    List.sum_nil, add_zero, Nat.cast_zero, zero_div]
  rw [show ((2 * 2 : ℤ) : ℚ) * |(n : ℚ) + (1 / 2 + 1 / 2)| = 4 * |(n : ℚ) + 1| by norm_num]
  exact four_mul_abs_add_one_eq_four_iff n

/-- Topalov deduction for $\beta = [1, 1]$, $r = [0, 0]$, $p = 2$: $N(W^*) = 4 \iff n \in
\{0, -2\}$. -/
theorem equippedMoleculeEnergy_one_one_two_stars_eq_four_iff (n : ℤ) :
    equippedMoleculeEnergy [1, 1] 2 n [0, 0] = 4 ↔ n = 0 ∨ n = -2 := by
  rw [equippedMoleculeEnergy_def, familyEnergy_def]
  simp only [List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero]
  rw [show (2 : ℚ) ^ 2 * (1 : ℤ) * |(n : ℚ) + (2 : ℕ) / 2| = 4 * |(n : ℚ) + 1| by norm_num]
  exact four_mul_abs_add_one_eq_four_iff n

end PaperLib.FomenkoZieschang
