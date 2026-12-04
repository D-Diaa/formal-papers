module

public import PaperLib.GroupTheory.Perm.Bruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell

/-!
# Elek–Lu Bott–Samelson Affine Charts and Top-Chart Normal Form in Type A

This module develops the Elek–Lu Bott–Samelson affine charts on type-$A_{n-1}$ matrix groups over
an arbitrary commutative ring $R$: elementary simple root subgroups $u_{\pm \alpha_i}(z)$, pinned
simple reflection representatives $\dot{s}_i$, the rank-one gluing transition on units, the chart
matrices $\phi^{Q,\sigma}(z)$, the top-chart normal form $\phi^Q(z)\,\dot{w}_Q^{-1} \in U_w$, the
induced bijections $R^{|Q|} \simeq U_w \simeq B P_w B / B$ for reduced words $Q$, and the diagonal
torus weight formula on the top chart.

## Main declarations

- `Matrix.posRootMatrix`, `Matrix.negRootMatrix`, `Matrix.pinnedSimpleMatrix`,
  `Matrix.posRootGL`, `Matrix.negRootGL`, `Matrix.pinnedSimpleGL`,
  `Matrix.posRootSL`, `Matrix.negRootSL`, `Matrix.pinnedSimpleSL`.
- `Matrix.negRootMatrix_eq_posRootMatrix_mul_pinnedSimpleMatrix_mul`.
- `Matrix.bottSamelsonChartMatrix`, `Matrix.bottSamelsonChartGL`,
  `Matrix.topChartMatrix`, `Matrix.topChartGL`, `Matrix.pinnedWordMatrix`, `Matrix.pinnedWordGL`.
- `Matrix.pinnedWordGL_eq_diagGL_mul_permutationGL`,
  `Matrix.pinnedWordMatrix_col_eq_smul_single`,
  `Matrix.topChartGL_mul_pinnedWordGL_inv_mem_unitriangularInversionGroup`,
  `Matrix.topChartEquivUnitriangular`, `Matrix.topChartEquivBruhatCell`,
  `Matrix.diagGL_mul_topChartGL_mul_inv`.
-/

@[expose] public section

namespace Matrix

open TauCeti TauCeti.BraidGroup

/-! ### Section 1: Elementary Root Subgroups, Pinned Weyl Representatives, and Elek–Lu Charts -/

section RootMatrices

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The positive simple root subgroup element $u_{\alpha_i}(z) = I + z E_{i, i+1}$ in
$\mathrm{M}_n(R)$. -/
def posRootMatrix (i : Fin (n - 1)) (z : R) : Matrix (Fin n) (Fin n) R :=
  1 + Matrix.single (strand i) (strandSucc i) z

/-- Definitional unfolding of `Matrix.posRootMatrix`. -/
theorem posRootMatrix_def (i : Fin (n - 1)) (z : R) :
    posRootMatrix R n i z = 1 + Matrix.single (strand i) (strandSucc i) z := rfl

/-- The negative simple root subgroup element $u_{-\alpha_i}(z) = I + z E_{i+1, i}$ in
$\mathrm{M}_n(R)$. -/
def negRootMatrix (i : Fin (n - 1)) (z : R) : Matrix (Fin n) (Fin n) R :=
  1 + Matrix.single (strandSucc i) (strand i) z

/-- Definitional unfolding of `Matrix.negRootMatrix`. -/
theorem negRootMatrix_def (i : Fin (n - 1)) (z : R) :
    negRootMatrix R n i z = 1 + Matrix.single (strandSucc i) (strand i) z := rfl

/-- The pinned simple reflection representative
$\dot{s}_i = u_{\alpha_i}(-1)\, u_{-\alpha_i}(1)\, u_{\alpha_i}(-1)$ in $\mathrm{M}_n(R)$. -/
def pinnedSimpleMatrix (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  posRootMatrix R n i (-1) * negRootMatrix R n i 1 * posRootMatrix R n i (-1)

/-- Definitional unfolding of `Matrix.pinnedSimpleMatrix`. -/
theorem pinnedSimpleMatrix_def (i : Fin (n - 1)) :
    pinnedSimpleMatrix R n i =
      posRootMatrix R n i (-1) * negRootMatrix R n i 1 * posRootMatrix R n i (-1) := rfl

/-- The positive simple root element in $\mathrm{GL}_n(R)$, reusing `TauCeti.transvectionUnit`. -/
def posRootGL (i : Fin (n - 1)) (z : R) : GL (Fin n) R :=
  TauCeti.transvectionUnit (strand_ne_strandSucc i) z

/-- The negative simple root element in $\mathrm{GL}_n(R)$, reusing `TauCeti.transvectionUnit`. -/
def negRootGL (i : Fin (n - 1)) (z : R) : GL (Fin n) R :=
  TauCeti.transvectionUnit (strand_ne_strandSucc i).symm z

/-- The pinned simple reflection representative $\dot{s}_i$ as an element of $\mathrm{GL}_n(R)$. -/
def pinnedSimpleGL (i : Fin (n - 1)) : GL (Fin n) R :=
  posRootGL R n i (-1) * negRootGL R n i 1 * posRootGL R n i (-1)

@[simp]
theorem coe_posRootGL (i : Fin (n - 1)) (z : R) :
    (posRootGL R n i z : Matrix (Fin n) (Fin n) R) = posRootMatrix R n i z := by
  rw [posRootGL, TauCeti.coe_transvectionUnit, Matrix.transvection, posRootMatrix]

@[simp]
theorem coe_negRootGL (i : Fin (n - 1)) (z : R) :
    (negRootGL R n i z : Matrix (Fin n) (Fin n) R) = negRootMatrix R n i z := by
  rw [negRootGL, TauCeti.coe_transvectionUnit, Matrix.transvection, negRootMatrix]

@[simp]
theorem coe_pinnedSimpleGL (i : Fin (n - 1)) :
    (pinnedSimpleGL R n i : Matrix (Fin n) (Fin n) R) = pinnedSimpleMatrix R n i := by
  simp [pinnedSimpleGL, pinnedSimpleMatrix, Units.val_mul]

@[simp]
theorem posRootMatrix_zero (i : Fin (n - 1)) : posRootMatrix R n i 0 = 1 := by
  simp [posRootMatrix]

@[simp]
theorem negRootMatrix_zero (i : Fin (n - 1)) : negRootMatrix R n i 0 = 1 := by
  simp [negRootMatrix]

@[simp]
theorem posRootMatrix_mul_posRootMatrix (i : Fin (n - 1)) (z w : R) :
    posRootMatrix R n i z * posRootMatrix R n i w = posRootMatrix R n i (z + w) := by
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  simp [posRootMatrix, add_mul, mul_add, hne.symm, add_assoc, single_add]

@[simp]
theorem negRootMatrix_mul_negRootMatrix (i : Fin (n - 1)) (z w : R) :
    negRootMatrix R n i z * negRootMatrix R n i w = negRootMatrix R n i (z + w) := by
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  simp [negRootMatrix, add_mul, mul_add, hne, add_assoc, single_add]

@[simp]
theorem det_posRootMatrix (i : Fin (n - 1)) (z : R) :
    (posRootMatrix R n i z).det = 1 := by
  have h := TauCeti.det_transvectionUnit (A := R) (strand_ne_strandSucc i) z
  simpa [Matrix.GeneralLinearGroup.det, posRootMatrix,
    TauCeti.coe_transvectionUnit, Matrix.transvection] using congrArg Units.val h

@[simp]
theorem det_negRootMatrix (i : Fin (n - 1)) (z : R) :
    (negRootMatrix R n i z).det = 1 := by
  have h := TauCeti.det_transvectionUnit (A := R) (strand_ne_strandSucc i).symm z
  simpa [Matrix.GeneralLinearGroup.det, negRootMatrix,
    TauCeti.coe_transvectionUnit, Matrix.transvection] using congrArg Units.val h

@[simp]
theorem det_pinnedSimpleMatrix (i : Fin (n - 1)) :
    (pinnedSimpleMatrix R n i).det = 1 := by
  simp [pinnedSimpleMatrix, Matrix.det_mul]

/-- The positive simple root element in $\mathrm{SL}_n(R)$. -/
def posRootSL (i : Fin (n - 1)) (z : R) : SpecialLinearGroup (Fin n) R :=
  ⟨posRootMatrix R n i z, det_posRootMatrix R n i z⟩

/-- The negative simple root element in $\mathrm{SL}_n(R)$. -/
def negRootSL (i : Fin (n - 1)) (z : R) : SpecialLinearGroup (Fin n) R :=
  ⟨negRootMatrix R n i z, det_negRootMatrix R n i z⟩

/-- The pinned simple reflection element in $\mathrm{SL}_n(R)$. -/
def pinnedSimpleSL (i : Fin (n - 1)) : SpecialLinearGroup (Fin n) R :=
  ⟨pinnedSimpleMatrix R n i, det_pinnedSimpleMatrix R n i⟩

@[simp]
theorem posRootMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1)) (z : R) :
    (posRootMatrix R n i z).map f = posRootMatrix S n i (f z) := by
  ext a b
  simp [posRootMatrix, Matrix.one_apply, Matrix.single_apply, apply_ite f]

@[simp]
theorem negRootMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1)) (z : R) :
    (negRootMatrix R n i z).map f = negRootMatrix S n i (f z) := by
  ext a b
  simp [negRootMatrix, Matrix.one_apply, Matrix.single_apply, apply_ite f]

@[simp]
theorem pinnedSimpleMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1)) :
    (pinnedSimpleMatrix R n i).map f = pinnedSimpleMatrix S n i := by
  simp [pinnedSimpleMatrix, Matrix.map_mul]

/-- Explicit entry formula for `pinnedSimpleMatrix`: $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$
on block $(i, i+1)$ and the identity elsewhere. -/
theorem pinnedSimpleMatrix_apply (i : Fin (n - 1)) (a b : Fin n) :
    pinnedSimpleMatrix R n i a b =
      if a = strand i then -(1 : Matrix (Fin n) (Fin n) R) (strandSucc i) b
      else if a = strandSucc i then (1 : Matrix (Fin n) (Fin n) R) (strand i) b
      else (1 : Matrix (Fin n) (Fin n) R) a b := by
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  rw [pinnedSimpleMatrix, posRootMatrix, negRootMatrix]
  simp only [add_mul, mul_add, one_mul, mul_one,
    Matrix.single_mul_single_same, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases ha1 : a = strand i <;> by_cases ha2 : a = strandSucc i <;>
    by_cases hb1 : b = strand i <;> by_cases hb2 : b = strandSucc i <;>
    first | exact absurd (ha1.symm.trans ha2) hne | exact absurd (hb1.symm.trans hb2) hne |
      simp [ha1, ha2, hb1, hb2, hne, hne.symm, eq_comm]

/-- Explicit entry formula for $u_{\alpha_i}(z)\,\dot{s}_i$:
$\begin{pmatrix} z & -1 \\ 1 & 0 \end{pmatrix}$ on block $(i, i+1)$ and the identity elsewhere. -/
theorem posRootMatrix_mul_pinnedSimpleMatrix_apply (i : Fin (n - 1)) (z : R) (a b : Fin n) :
    (posRootMatrix R n i z * pinnedSimpleMatrix R n i) a b =
      if a = strand i then
        if b = strand i then z else if b = strandSucc i then -1 else 0
      else if a = strandSucc i then
        if b = strand i then 1 else 0
      else (1 : Matrix (Fin n) (Fin n) R) a b := by
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  rw [posRootMatrix, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply, pinnedSimpleMatrix_apply]
  have h2 : ∑ x : Fin n, Matrix.single (strand i) (strandSucc i) z a x *
      pinnedSimpleMatrix R n i x b =
      if a = strand i then z * pinnedSimpleMatrix R n i (strandSucc i) b else 0 := by
    by_cases ha : a = strand i
    · subst ha; simp [Matrix.single_apply]
    · simp [ha, Ne.symm ha]
  rw [h2, pinnedSimpleMatrix_apply]
  by_cases ha1 : a = strand i <;> by_cases ha2 : a = strandSucc i <;>
    by_cases hb1 : b = strand i <;> by_cases hb2 : b = strandSucc i <;>
    first | exact absurd (ha1.symm.trans ha2) hne | exact absurd (hb1.symm.trans hb2) hne |
      simp [ha1, ha2, hb1, hb2, hne, hne.symm, Matrix.one_apply, eq_comm]

/-- Right multiplication by $u_{\alpha_i}(z)\,\dot{s}_i$ acts on columns `strand i` and
`strandSucc i` by $(c_i, c_{i+1}) \mapsto (z c_i + c_{i+1}, -c_i)$ and fixes all other columns. -/
theorem mul_posRootMatrix_mul_pinnedSimpleMatrix_apply (M : Matrix (Fin n) (Fin n) R)
    (i : Fin (n - 1)) (z : R) (a b : Fin n) :
    (M * (posRootMatrix R n i z * pinnedSimpleMatrix R n i)) a b =
      if b = strand i then z * M a (strand i) + M a (strandSucc i)
      else if b = strandSucc i then -M a (strand i)
      else M a b := by
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  rw [Matrix.mul_apply]
  by_cases hb1 : b = strand i
  · subst hb1; simp only [↓reduceIte]
    rw [Finset.sum_eq_add (strand i) (strandSucc i) hne]
    · simp [posRootMatrix_mul_pinnedSimpleMatrix_apply, hne.symm, mul_comm]
    · intro x _ hx; rw [posRootMatrix_mul_pinnedSimpleMatrix_apply]; simp [hx.1, hx.2]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · by_cases hb2 : b = strandSucc i
    · subst hb2; simp only [hne.symm, ↓reduceIte]
      rw [Finset.sum_eq_single (strand i)]
      · simp [posRootMatrix_mul_pinnedSimpleMatrix_apply, hne.symm]
      · intro x _ hx1; rw [posRootMatrix_mul_pinnedSimpleMatrix_apply]
        by_cases hx2 : x = strandSucc i <;> simp [hx1, hx2, hne.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [hb1, hb2, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp [posRootMatrix_mul_pinnedSimpleMatrix_apply, hb1, hb2]
      · intro x _ hxb; rw [posRootMatrix_mul_pinnedSimpleMatrix_apply]
        by_cases hx1 : x = strand i <;> by_cases hx2 : x = strandSucc i <;>
          simp [hx1, hx2, hb1, hb2, hxb, hne.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Right multiplication by $\dot{s}_i$ acts on columns `strand i` and `strandSucc i` by
$(c_i, c_{i+1}) \mapsto (c_{i+1}, -c_i)$ and fixes all other columns. -/
theorem mul_pinnedSimpleMatrix_apply (M : Matrix (Fin n) (Fin n) R)
    (i : Fin (n - 1)) (a b : Fin n) :
    (M * pinnedSimpleMatrix R n i) a b =
      if b = strand i then M a (strandSucc i)
      else if b = strandSucc i then -M a (strand i)
      else M a b := by
  have h := mul_posRootMatrix_mul_pinnedSimpleMatrix_apply R n M i 0 a b
  simpa using h

/-- **Gluing transition for the Elek–Lu Bott–Samelson charts**: for any unit $z \in R^\times$,
$u_{-\alpha_i}(z) = u_{\alpha_i}(z^{-1})\,\dot{s}_i\, b$ for an explicit upper-triangular
matrix $b \in \mathrm{SL}_n(R)$ (with block $\begin{pmatrix} z & 1 \\ 0 & z^{-1} \end{pmatrix}$). -/
theorem negRootMatrix_eq_posRootMatrix_mul_pinnedSimpleMatrix_mul (i : Fin (n - 1)) (z : Rˣ) :
    ∃ b : GL (Fin n) R, b ∈ TauCeti.upperTriangularGroup (Fin n) R ∧
      (b : Matrix (Fin n) (Fin n) R).det = 1 ∧
      negRootMatrix R n i (z : R) =
        posRootMatrix R n i ((z⁻¹ : Rˣ) : R) * pinnedSimpleMatrix R n i *
          (b : Matrix (Fin n) (Fin n) R) := by
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  have hlt : strand i < strandSucc i := Fin.lt_def.mpr (by simp)
  let d : Fin n → Rˣ := fun a ↦
    if a = strand i then z else if a = strandSucc i then z⁻¹ else 1
  let b : GL (Fin n) R := TauCeti.diagGL d * posRootGL R n i ((z⁻¹ : Rˣ) : R)
  have hb_mem : b ∈ TauCeti.upperTriangularGroup (Fin n) R := by
    refine mul_mem ?_ ?_
    · exact TauCeti.UpperTriangularGroup.diagonalTorus_le
        (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩)
    · exact TauCeti.transvectionUnit_mem_upperTriangularGroup hlt _
  have hb_det : (b : Matrix (Fin n) (Fin n) R).det = 1 := by
    rw [Units.val_mul, Matrix.det_mul, TauCeti.diagGL_coe, Matrix.det_diagonal, coe_posRootGL,
      det_posRootMatrix, mul_one]
    rw [Finset.prod_eq_mul (strand i) (strandSucc i) hne]
    · simp [d, hne.symm]
    · intro x _ hx; simp [d, hx.1, hx.2]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  refine ⟨b, hb_mem, hb_det, ?_⟩
  ext a c
  have hb_apply : ∀ x y : Fin n, (b : Matrix (Fin n) (Fin n) R) x y =
      if x = strand i then
        if y = strand i then (z : R) else if y = strandSucc i then 1 else 0
      else if x = strandSucc i then
        if y = strandSucc i then ((z⁻¹ : Rˣ) : R) else 0
      else (1 : Matrix (Fin n) (Fin n) R) x y := by
    intro x y
    rw [Units.val_mul, TauCeti.diagGL_coe, coe_posRootGL, Matrix.diagonal_mul]
    simp only [posRootMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, d]
    by_cases hx1 : x = strand i <;> by_cases hx2 : x = strandSucc i <;>
      by_cases hy1 : y = strand i <;> by_cases hy2 : y = strandSucc i <;>
      first | exact absurd (hx1.symm.trans hx2) hne | exact absurd (hy1.symm.trans hy2) hne |
        simp [hx1, hx2, hy1, hy2, hne, hne.symm, eq_comm]
  rw [Matrix.mul_apply]
  have hsum : ∑ x : Fin n,
      (posRootMatrix R n i ((z⁻¹ : Rˣ) : R) * pinnedSimpleMatrix R n i) a x *
        (b : Matrix (Fin n) (Fin n) R) x c =
      (posRootMatrix R n i ((z⁻¹ : Rˣ) : R) * pinnedSimpleMatrix R n i) a (strand i) *
        (b : Matrix (Fin n) (Fin n) R) (strand i) c +
      (posRootMatrix R n i ((z⁻¹ : Rˣ) : R) * pinnedSimpleMatrix R n i) a (strandSucc i) *
        (b : Matrix (Fin n) (Fin n) R) (strandSucc i) c +
      ∑ x ∈ (Finset.univ.erase (strand i)).erase (strandSucc i),
        (posRootMatrix R n i ((z⁻¹ : Rˣ) : R) * pinnedSimpleMatrix R n i) a x *
          (b : Matrix (Fin n) (Fin n) R) x c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (strand i)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
    ring
  rw [hsum]
  have hrest : ∑ x ∈ (Finset.univ.erase (strand i)).erase (strandSucc i),
      (posRootMatrix R n i ((z⁻¹ : Rˣ) : R) * pinnedSimpleMatrix R n i) a x *
        (b : Matrix (Fin n) (Fin n) R) x c =
      if a = strand i ∨ a = strandSucc i then 0
      else if a = c then 1 else 0 := by
    by_cases ha : a = strand i ∨ a = strandSucc i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx2 : x ≠ strandSucc i := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ strand i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [posRootMatrix_mul_pinnedSimpleMatrix_apply]
      rcases ha with rfl | rfl <;> simp [hx1, hx2, hne.symm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]; push Not at ha
      rw [Finset.sum_eq_single a]
      · simp [posRootMatrix_mul_pinnedSimpleMatrix_apply, hb_apply, ha.1, ha.2, Matrix.one_apply]
      · intro x _ hxa; simp [posRootMatrix_mul_pinnedSimpleMatrix_apply, ha.1, ha.2, hxa.symm]
      · exact fun h ↦ absurd (Finset.mem_erase.mpr ⟨ha.2,
          Finset.mem_erase.mpr ⟨ha.1, Finset.mem_univ a⟩⟩) h
  rw [hrest, posRootMatrix_mul_pinnedSimpleMatrix_apply, posRootMatrix_mul_pinnedSimpleMatrix_apply,
    hb_apply, hb_apply]
  simp only [negRootMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases ha1 : a = strand i <;> by_cases ha2 : a = strandSucc i <;>
    by_cases hc1 : c = strand i <;> by_cases hc2 : c = strandSucc i <;>
    first | exact absurd (ha1.symm.trans ha2) hne | exact absurd (hc1.symm.trans hc2) hne |
      simp [ha1, ha2, hc1, hc2, hne, hne.symm, eq_comm]

/-- The Elek–Lu Bott–Samelson affine chart matrix attached to a word $Q$ of simple reflections,
a sign choice $\sigma \in \{\mathrm{false}, \mathrm{true}\}^{|Q|}$, and coordinates
$z \in R^{|Q|}$: the product of $u_{\alpha_{Q_k}}(z_k)\,\dot{s}_{Q_k}$ (when $\sigma_k = \top$)
and $u_{-\alpha_{Q_k}}(z_k)$ (when $\sigma_k = \bot$). -/
def bottSamelsonChartMatrix (Q : List (Fin (n - 1))) (σ : Fin Q.length → Bool)
    (z : Fin Q.length → R) : Matrix (Fin n) (Fin n) R :=
  (List.ofFn fun k : Fin Q.length ↦
    if σ k then posRootMatrix R n (Q.get k) (z k) * pinnedSimpleMatrix R n (Q.get k)
    else negRootMatrix R n (Q.get k) (z k)).prod

/-- Definitional unfolding of `Matrix.bottSamelsonChartMatrix`. -/
theorem bottSamelsonChartMatrix_def (Q : List (Fin (n - 1))) (σ : Fin Q.length → Bool)
    (z : Fin Q.length → R) :
    bottSamelsonChartMatrix R n Q σ z =
      (List.ofFn fun k : Fin Q.length ↦
        if σ k then posRootMatrix R n (Q.get k) (z k) * pinnedSimpleMatrix R n (Q.get k)
        else negRootMatrix R n (Q.get k) (z k)).prod := rfl

/-- The Elek–Lu Bott–Samelson chart element in $\mathrm{GL}_n(R)$. -/
def bottSamelsonChartGL (Q : List (Fin (n - 1))) (σ : Fin Q.length → Bool)
    (z : Fin Q.length → R) : GL (Fin n) R :=
  (List.ofFn fun k : Fin Q.length ↦
    if σ k then posRootGL R n (Q.get k) (z k) * pinnedSimpleGL R n (Q.get k)
    else negRootGL R n (Q.get k) (z k)).prod

@[simp]
theorem coe_bottSamelsonChartGL (Q : List (Fin (n - 1))) (σ : Fin Q.length → Bool)
    (z : Fin Q.length → R) :
    (bottSamelsonChartGL R n Q σ z : Matrix (Fin n) (Fin n) R) =
      bottSamelsonChartMatrix R n Q σ z := by
  have h : ∀ l : List (GL (Fin n) R),
      ((l.prod : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = (l.map Units.val).prod := fun l ↦ by
    induction l with | nil => simp | cons a l ih => simp [ih]
  rw [bottSamelsonChartGL, h, List.map_ofFn, bottSamelsonChartMatrix]
  congr 1; refine congrArg List.ofFn (funext fun k ↦ ?_)
  dsimp only [Function.comp_apply]; cases σ k <;> simp

@[simp]
theorem det_bottSamelsonChartMatrix (Q : List (Fin (n - 1))) (σ : Fin Q.length → Bool)
    (z : Fin Q.length → R) :
    (bottSamelsonChartMatrix R n Q σ z).det = 1 := by
  rw [bottSamelsonChartMatrix]
  have h : ∀ l : List (Matrix (Fin n) (Fin n) R), (∀ M ∈ l, M.det = 1) → l.prod.det = 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, Matrix.det_mul, hl a (by simp), one_mul]
      exact ih fun M hM ↦ hl M (by simp [hM])
  refine h _ fun M hM ↦ ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hM
  cases σ k <;> simp [Matrix.det_mul]

@[simp]
theorem bottSamelsonChartMatrix_nil (σ : Fin ([] : List (Fin (n - 1))).length → Bool)
    (z : Fin ([] : List (Fin (n - 1))).length → R) :
    bottSamelsonChartMatrix R n [] σ z = 1 := by
  simp [bottSamelsonChartMatrix]

/-- Appending a single reflection to the word factors the Elek–Lu chart matrix on the right. -/
theorem bottSamelsonChartMatrix_append_singleton (Q : List (Fin (n - 1))) (s : Fin (n - 1))
    (σ : Fin (Q ++ [s]).length → Bool) (z : Fin (Q ++ [s]).length → R) :
    bottSamelsonChartMatrix R n (Q ++ [s]) σ z =
      bottSamelsonChartMatrix R n Q
        (fun k ↦ σ ⟨k.1, by simp⟩)
        (fun k ↦ z ⟨k.1, by simp⟩) *
      (if σ ⟨Q.length, by simp⟩ then
        posRootMatrix R n s (z ⟨Q.length, by simp⟩) * pinnedSimpleMatrix R n s
      else negRootMatrix R n s (z ⟨Q.length, by simp⟩)) := by
  let f : Fin (Q ++ [s]).length → Matrix (Fin n) (Fin n) R := fun k ↦
    if σ k then posRootMatrix R n ((Q ++ [s]).get k) (z k) *
      pinnedSimpleMatrix R n ((Q ++ [s]).get k)
    else negRootMatrix R n ((Q ++ [s]).get k) (z k)
  have hof : List.ofFn f =
      List.ofFn (fun k : Fin Q.length ↦ f ⟨k.1, by simp⟩) ++ [f ⟨Q.length, by simp⟩] := by
    apply List.ext_getElem (by simp)
    intro m hm1 _
    rw [List.getElem_ofFn]
    by_cases hm : m < Q.length
    · rw [List.getElem_append_left (by simp [hm]), List.getElem_ofFn]
    · have hmeq : m = Q.length := by simp at hm1; omega
      subst hmeq; rw [List.getElem_append_right (by simp)]; simp
  rw [bottSamelsonChartMatrix, hof, List.prod_append, List.prod_singleton, bottSamelsonChartMatrix]
  congr 1
  · exact congrArg List.prod (congrArg List.ofFn (funext fun k ↦ by simp [f]))
  · simp [f]

/-- Appending a `true`-marked simple reflection multiplies the chart matrix on the right by
$u_{\alpha_s}(z_{\mathrm{last}})\,\dot{s}$. -/
theorem bottSamelsonChartMatrix_append_singleton_true (Q : List (Fin (n - 1))) (s : Fin (n - 1))
    (σ : Fin (Q ++ [s]).length → Bool) (z : Fin (Q ++ [s]).length → R)
    (hσ : σ ⟨Q.length, by simp⟩ = true) :
    bottSamelsonChartMatrix R n (Q ++ [s]) σ z =
      bottSamelsonChartMatrix R n Q
        (fun k ↦ σ ⟨k.1, by simp⟩)
        (fun k ↦ z ⟨k.1, by simp⟩) *
      (posRootMatrix R n s (z ⟨Q.length, by simp⟩) * pinnedSimpleMatrix R n s) := by
  rw [bottSamelsonChartMatrix_append_singleton, hσ]; rfl

/-- Appending a `false`-marked simple reflection multiplies the chart matrix on the right by
$u_{-\alpha_s}(z_{\mathrm{last}})$. -/
theorem bottSamelsonChartMatrix_append_singleton_false (Q : List (Fin (n - 1))) (s : Fin (n - 1))
    (σ : Fin (Q ++ [s]).length → Bool) (z : Fin (Q ++ [s]).length → R)
    (hσ : σ ⟨Q.length, by simp⟩ = false) :
    bottSamelsonChartMatrix R n (Q ++ [s]) σ z =
      bottSamelsonChartMatrix R n Q
        (fun k ↦ σ ⟨k.1, by simp⟩)
        (fun k ↦ z ⟨k.1, by simp⟩) *
      negRootMatrix R n s (z ⟨Q.length, by simp⟩) := by
  rw [bottSamelsonChartMatrix_append_singleton, hσ]; rfl

/-- Functoriality of `bottSamelsonChartMatrix` under any ring homomorphism. -/
@[simp]
theorem bottSamelsonChartMatrix_map {S : Type*} [CommRing S] (f : R →+* S)
    (Q : List (Fin (n - 1))) (σ : Fin Q.length → Bool) (z : Fin Q.length → R) :
    (bottSamelsonChartMatrix R n Q σ z).map f =
      bottSamelsonChartMatrix S n Q σ (f ∘ z) := by
  have hprod : ∀ l : List (Matrix (Fin n) (Fin n) R),
      l.prod.map f = (l.map (Matrix.map · f)).prod := fun l ↦ by
    induction l with | nil => simp | cons a l ih => simp [Matrix.map_mul, ih]
  rw [bottSamelsonChartMatrix, hprod, List.map_ofFn, bottSamelsonChartMatrix]
  refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
  dsimp only [Function.comp_apply]; cases σ k <;> simp [Matrix.map_mul]

/-- The top Elek–Lu affine chart matrix $\phi^Q(z) = \prod_{k} u_{\alpha_{Q_k}}(z_k)\,\dot{s}_{Q_k}$
(all signs `true`). -/
def topChartMatrix (Q : List (Fin (n - 1))) (z : Fin Q.length → R) : Matrix (Fin n) (Fin n) R :=
  bottSamelsonChartMatrix R n Q (fun _ ↦ true) z

/-- Definitional unfolding of `Matrix.topChartMatrix`. -/
theorem topChartMatrix_def (Q : List (Fin (n - 1))) (z : Fin Q.length → R) :
    topChartMatrix R n Q z = bottSamelsonChartMatrix R n Q (fun _ ↦ true) z := rfl

/-- The top Elek–Lu affine chart element in $\mathrm{GL}_n(R)$. -/
def topChartGL (Q : List (Fin (n - 1))) (z : Fin Q.length → R) : GL (Fin n) R :=
  bottSamelsonChartGL R n Q (fun _ ↦ true) z

/-- The pinned Weyl representative $\dot{w}_Q = \phi^Q(0) = \prod_{k} \dot{s}_{Q_k}$ as a matrix. -/
def pinnedWordMatrix (Q : List (Fin (n - 1))) : Matrix (Fin n) (Fin n) R :=
  topChartMatrix R n Q 0

/-- Definitional unfolding of `Matrix.pinnedWordMatrix`. -/
theorem pinnedWordMatrix_def (Q : List (Fin (n - 1))) :
    pinnedWordMatrix R n Q = topChartMatrix R n Q 0 := rfl

@[simp]
theorem pinnedWordMatrix_nil : pinnedWordMatrix R n [] = 1 :=
  bottSamelsonChartMatrix_nil R n (fun _ ↦ true) 0

/-- The pinned Weyl representative $\dot{w}_Q = \phi^Q(0)$ in $\mathrm{GL}_n(R)$. -/
def pinnedWordGL (Q : List (Fin (n - 1))) : GL (Fin n) R :=
  topChartGL R n Q 0

@[simp]
theorem coe_topChartGL (Q : List (Fin (n - 1))) (z : Fin Q.length → R) :
    (topChartGL R n Q z : Matrix (Fin n) (Fin n) R) = topChartMatrix R n Q z :=
  coe_bottSamelsonChartGL R n Q (fun _ ↦ true) z

@[simp]
theorem coe_pinnedWordGL (Q : List (Fin (n - 1))) :
    (pinnedWordGL R n Q : Matrix (Fin n) (Fin n) R) = pinnedWordMatrix R n Q :=
  coe_topChartGL R n Q 0

@[simp]
theorem topChartMatrix_nil (z : Fin ([] : List (Fin (n - 1))).length → R) :
    topChartMatrix R n [] z = 1 :=
  bottSamelsonChartMatrix_nil R n _ z

@[simp]
theorem topChartMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (Q : List (Fin (n - 1)))
    (z : Fin Q.length → R) :
    (topChartMatrix R n Q z).map f = topChartMatrix S n Q (f ∘ z) :=
  bottSamelsonChartMatrix_map R n f Q (fun _ ↦ true) z

theorem topChartMatrix_append_singleton (Q : List (Fin (n - 1))) (s : Fin (n - 1))
    (z : Fin (Q ++ [s]).length → R) :
    topChartMatrix R n (Q ++ [s]) z =
      topChartMatrix R n Q (fun k ↦ z ⟨k.1, by simp⟩) *
        (posRootMatrix R n s (z ⟨Q.length, by simp⟩) * pinnedSimpleMatrix R n s) :=
  bottSamelsonChartMatrix_append_singleton_true R n Q s (fun _ ↦ true) z rfl

theorem topChartGL_append_singleton (Q : List (Fin (n - 1))) (s : Fin (n - 1))
    (z : Fin (Q ++ [s]).length → R) :
    topChartGL R n (Q ++ [s]) z =
      topChartGL R n Q (fun k ↦ z ⟨k.1, by simp⟩) *
        (posRootGL R n s (z ⟨Q.length, by simp⟩) * pinnedSimpleGL R n s) :=
  Units.ext (by simpa [Units.val_mul] using topChartMatrix_append_singleton R n Q s z)

theorem pinnedWordGL_append_singleton (Q : List (Fin (n - 1))) (s : Fin (n - 1)) :
    pinnedWordGL R n (Q ++ [s]) = pinnedWordGL R n Q * pinnedSimpleGL R n s := by
  have h := topChartGL_append_singleton R n Q s 0
  have hz : posRootGL R n s 0 = 1 := Units.ext (by simp)
  rw [pinnedWordGL, pinnedWordGL, h, show (0 : Fin (Q ++ [s]).length → R) ⟨Q.length, by simp⟩ = 0
    from rfl, hz, one_mul]
  rfl

@[simp]
theorem pinnedWordGL_nil : pinnedWordGL R n [] = 1 :=
  Units.ext (by simp [pinnedWordGL, topChartGL])

end RootMatrices

/-! ### Section 2: Signed Permutation Form, Top-Chart Normal Form, and Torus Weights -/

section TopChartNormalForm

variable (R : Type*) [CommRing R] {n : ℕ}

/-- Every pinned simple reflection $\dot{s}_i$ equals a sign-diagonal matrix times
`TauCeti.permutationGL (transposition i)`. -/
theorem pinnedSimpleGL_eq_diagGL_mul_permutationGL (i : Fin (n - 1)) :
    ∃ ε : Fin n → Rˣ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      pinnedSimpleGL R n i =
        TauCeti.diagGL ε * TauCeti.permutationGL (k := R) (transposition i) := by
  let ε : Fin n → Rˣ := fun a ↦ if a = strand i then -1 else 1
  refine ⟨ε, fun a ↦ by simp only [ε]; split_ifs <;> simp, Units.ext ?_⟩
  ext a b
  rw [coe_pinnedSimpleGL, pinnedSimpleMatrix_apply, Units.val_mul, TauCeti.diagGL_coe,
    Matrix.diagonal_mul, TauCeti.permutationGL_coe]
  have hpm : (transposition i)⁻¹.permMatrix R a b = if transposition i a = b then 1 else 0 := by
    simp [transposition_eq_swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [hpm]
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  by_cases ha1 : a = strand i
  · subst ha1; by_cases hb : b = strandSucc i <;> simp [ε, hb, Matrix.one_apply, eq_comm]
  · by_cases ha2 : a = strandSucc i
    · subst ha2; simp [ε, hne.symm, Matrix.one_apply, eq_comm]
    · have hfix : transposition i a = a := by
        rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne ha1 ha2
      simp [ε, ha1, ha2, hfix, Matrix.one_apply]

/-- For every word $Q$ of simple reflections, `pinnedWordGL R n Q` is a signed permutation matrix
for `w = (permCoxeterSystem n).wordProd Q`, i.e., `diagGL ε * permutationGL w` with `ε a = ±1`. -/
theorem pinnedWordGL_eq_diagGL_mul_permutationGL (Q : List (Fin (n - 1))) :
    ∃ ε : Fin n → Rˣ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      pinnedWordGL R n Q =
        TauCeti.diagGL ε * TauCeti.permutationGL (k := R) ((permCoxeterSystem n).wordProd Q) := by
  induction Q using List.reverseRecOn with
  | nil => exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by simp⟩
  | append_singleton Q s ih =>
    obtain ⟨ε₁, hε₁, hQ⟩ := ih
    obtain ⟨ε₂, hε₂, hs⟩ := pinnedSimpleGL_eq_diagGL_mul_permutationGL R s
    set w := (permCoxeterSystem n).wordProd Q
    let ε : Fin n → Rˣ := fun a ↦ ε₁ a * ε₂ (w⁻¹ a)
    refine ⟨ε, fun a ↦ ?_, ?_⟩
    · change ε₁ a * ε₂ (w⁻¹ a) = 1 ∨ ε₁ a * ε₂ (w⁻¹ a) = -1
      rcases hε₁ a with h1 | h1 <;> rcases hε₂ (w⁻¹ a) with h2 | h2 <;> rw [h1, h2] <;> simp
    · rw [pinnedWordGL_append_singleton, hQ, hs, CoxeterSystem.wordProd_append,
        CoxeterSystem.wordProd_singleton, permCoxeterSystem_simple, map_mul]
      have hcomm : TauCeti.permutationGL (k := R) w * TauCeti.diagGL ε₂ =
          TauCeti.diagGL (fun a ↦ ε₂ (w⁻¹ a)) * TauCeti.permutationGL (k := R) w := by
        rw [← TauCeti.permutationGL_mul_diagGL_mul_inv (k := R) w ε₂, inv_mul_cancel_right]
      calc
        TauCeti.diagGL ε₁ * TauCeti.permutationGL (k := R) w *
            (TauCeti.diagGL ε₂ * TauCeti.permutationGL (k := R) (transposition s))
            = TauCeti.diagGL ε₁ * (TauCeti.permutationGL (k := R) w * TauCeti.diagGL ε₂) *
                TauCeti.permutationGL (k := R) (transposition s) := by group
        _ = TauCeti.diagGL ε₁ * TauCeti.diagGL (fun a ↦ ε₂ (w⁻¹ a)) *
              (TauCeti.permutationGL (k := R) w *
                TauCeti.permutationGL (k := R) (transposition s)) := by rw [hcomm]; group
        _ = TauCeti.diagGL ε * (TauCeti.permutationGL (k := R) w *
              TauCeti.permutationGL (k := R) (transposition s)) := by rw [← map_mul]; rfl

/-- Column $b$ of `pinnedWordMatrix R n Q` is $\varepsilon_b e_{w(b)}$ for a sign
$\varepsilon_b \in \{\pm 1\}$, where $w = \mathrm{wordProd}(Q)$. -/
theorem pinnedWordMatrix_col_eq_smul_single (Q : List (Fin (n - 1))) (b : Fin n) :
    ∃ ε : Rˣ, (ε = 1 ∨ ε = -1) ∧
      ∀ a : Fin n, pinnedWordMatrix R n Q a b =
        (ε : R) * (if a = (permCoxeterSystem n).wordProd Q b then 1 else 0) := by
  obtain ⟨δ, hδ, hQ⟩ := pinnedWordGL_eq_diagGL_mul_permutationGL R Q
  set w := (permCoxeterSystem n).wordProd Q
  refine ⟨δ (w b), hδ (w b), fun a ↦ ?_⟩
  rw [← coe_pinnedWordGL, hQ, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul,
    TauCeti.permutationGL_coe]
  have hpm : w⁻¹.permMatrix R a b = if a = w b then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.symm_apply_eq]
  rw [hpm]; by_cases ha : a = w b <;> simp [ha]

/-- Conjugating a positive simple root subgroup $u_{\alpha_s}(z)$ by a pinned word
$\dot{w}_Q$ gives the root transvection $x_{w(s), w(s+1)}(\pm z)$ for $w = \mathrm{wordProd}(Q)$. -/
theorem pinnedWordGL_mul_posRootGL_mul_inv (Q : List (Fin (n - 1))) (s : Fin (n - 1)) :
    ∃ ε : Rˣ, (ε = 1 ∨ ε = -1) ∧
      ∀ z : R, pinnedWordGL R n Q * posRootGL R n s z * (pinnedWordGL R n Q)⁻¹ =
        TauCeti.transvectionUnit
          (((permCoxeterSystem n).wordProd Q).injective.ne (strand_ne_strandSucc s))
          ((ε : R) * z) := by
  obtain ⟨δ, hδ, hQ⟩ := pinnedWordGL_eq_diagGL_mul_permutationGL R Q
  set w := (permCoxeterSystem n).wordProd Q
  refine ⟨δ (w (strand s)) * (δ (w (strandSucc s)))⁻¹, ?_, fun z ↦ ?_⟩
  · rcases hδ (w (strand s)) with h1 | h1 <;> rcases hδ (w (strandSucc s)) with h2 | h2 <;>
      simp [h1, h2]
  · rw [hQ, _root_.mul_inv_rev]
    have hperm : TauCeti.permutationGL (k := R) w * posRootGL R n s z *
        (TauCeti.permutationGL (k := R) w)⁻¹ =
        TauCeti.transvectionUnit (w.injective.ne (strand_ne_strandSucc s)) z := by
      simpa [posRootGL] using
        TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL (A := R) w⁻¹
          (strand_ne_strandSucc s) z
    calc
      TauCeti.diagGL δ * TauCeti.permutationGL (k := R) w * posRootGL R n s z *
          ((TauCeti.permutationGL (k := R) w)⁻¹ * (TauCeti.diagGL δ)⁻¹)
          = TauCeti.diagGL δ *
              (TauCeti.permutationGL (k := R) w * posRootGL R n s z *
                (TauCeti.permutationGL (k := R) w)⁻¹) *
              (TauCeti.diagGL δ)⁻¹ := by group
      _ = TauCeti.diagGL δ *
            TauCeti.transvectionUnit (w.injective.ne (strand_ne_strandSucc s)) z *
            (TauCeti.diagGL δ)⁻¹ := by rw [hperm]
      _ = TauCeti.transvectionUnit (w.injective.ne (strand_ne_strandSucc s))
            ((δ (w (strand s)) : R) * z * ((δ (w (strandSucc s)))⁻¹ : Rˣ)) :=
            TauCeti.diagGL_mul_transvectionUnit_mul_inv _ δ z
      _ = _ := by congr 1; simp only [Units.val_mul]; ring

private theorem isUpperUnitriangular_transvectionUnit {a b : Fin n} (hab : a < b) (c : R) :
    ((TauCeti.transvectionUnit hab.ne c : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨TauCeti.UpperTriangularGroup.mem_iff.mp
    (TauCeti.transvectionUnit_mem_upperTriangularGroup hab c), fun x ↦ ?_⟩
  rw [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_eq, Matrix.single_apply]
  split_ifs with h
  · exact absurd (h.1.trans h.2.symm) hab.ne
  · simp

private theorem reduced_append_singleton_aux {Q' : List (Fin (n - 1))} {s : Fin (n - 1)}
    (hQ : (permCoxeterSystem n).IsReduced (Q' ++ [s])) :
    (permCoxeterSystem n).IsReduced Q' ∧
      ¬ (permCoxeterSystem n).IsRightDescent ((permCoxeterSystem n).wordProd Q') s ∧
      (permCoxeterSystem n).wordProd Q' (strand s) <
        (permCoxeterSystem n).wordProd Q' (strandSucc s) := by
  have hQ' : (permCoxeterSystem n).IsReduced Q' := by simpa using hQ.take Q'.length
  have hnot : ¬ (permCoxeterSystem n).IsRightDescent ((permCoxeterSystem n).wordProd Q') s := by
    rw [(permCoxeterSystem n).not_isRightDescent_iff, hQ'.eq]
    simpa [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append] using hQ
  have hlt := lt_of_le_of_ne (not_lt.mp (isRightDescent_permCoxeterSystem_iff.not.mp hnot))
    (((permCoxeterSystem n).wordProd Q').injective.ne (strand_ne_strandSucc s))
  exact ⟨hQ', hnot, hlt⟩

/-- For a reduced word $Q$ spelling $w$, the shifted top chart
$\phi^Q(z)\,\dot{w}_Q^{-1}$ lies in the unipotent inversion group $U_w$. -/
theorem topChartGL_mul_pinnedWordGL_inv_mem_unitriangularInversionGroup
    {Q : List (Fin (n - 1))} (hQ : (permCoxeterSystem n).IsReduced Q) (z : Fin Q.length → R) :
    topChartGL R n Q z * (pinnedWordGL R n Q)⁻¹ ∈
      TauCeti.unitriangularInversionGroup R ((permCoxeterSystem n).wordProd Q) := by
  induction Q using List.reverseRecOn with
  | nil => simp [topChartGL, pinnedWordGL, bottSamelsonChartGL]
  | append_singleton Q' s ih =>
    obtain ⟨hQ', _, hlt⟩ := reduced_append_singleton_aux hQ
    set w' := (permCoxeterSystem n).wordProd Q'
    set w := (permCoxeterSystem n).wordProd (Q' ++ [s])
    have hw_eq : w = w' * transposition s := by simp [w, w', CoxeterSystem.wordProd_append]
    have hwinv : ∀ x : Fin n, w.symm x = transposition s (w'.symm x) := fun x ↦ by
      rw [hw_eq, Equiv.Perm.mul_def, Equiv.symm_trans_apply]; simp [transposition_eq_swap]
    have hfactor : topChartGL R n (Q' ++ [s]) z * (pinnedWordGL R n (Q' ++ [s]))⁻¹ =
        (topChartGL R n Q' (fun k ↦ z ⟨k.1, by simp⟩) * (pinnedWordGL R n Q')⁻¹) *
        (pinnedWordGL R n Q' * posRootGL R n s (z ⟨Q'.length, by simp⟩) *
          (pinnedWordGL R n Q')⁻¹) := by
      rw [topChartGL_append_singleton, pinnedWordGL_append_singleton, _root_.mul_inv_rev]; group
    rw [hfactor]
    refine mul_mem ?_ ?_
    · have hmem' := ih hQ' (fun k ↦ z ⟨k.1, by simp⟩)
      rw [TauCeti.mem_unitriangularInversionGroup_iff] at hmem' ⊢
      refine ⟨hmem'.1, fun i j hij hwij ↦ hmem'.2 i j hij ?_⟩
      rw [hwinv, hwinv] at hwij
      by_contra hge
      have hgt : w'.symm j < w'.symm i :=
        lt_of_le_of_ne (not_lt.mp hge) (w'.symm.injective.ne hij.ne).symm
      obtain ⟨h1, h2⟩ := eq_strand_of_transposition_lt hgt hwij
      have hi : i = w' (strandSucc s) := by simpa using congrArg w' h2
      have hj : j = w' (strand s) := by simpa using congrArg w' h1
      exact lt_asymm hlt (hi ▸ hj ▸ hij)
    · obtain ⟨ε, _, hconj⟩ := pinnedWordGL_mul_posRootGL_mul_inv R Q' s
      rw [hconj, TauCeti.mem_unitriangularInversionGroup_iff]
      refine ⟨isUpperUnitriangular_transvectionUnit R hlt _, fun i j hij hwij ↦ ?_⟩
      rw [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply_ne hij.ne, zero_add, Matrix.single_apply]
      split_ifs with hpair
      · exfalso
        obtain ⟨rfl, rfl⟩ := hpair
        have h1 : w.symm (w' (strand s)) = strandSucc s := by rw [hwinv]; simp
        have h2 : w.symm (w' (strandSucc s)) = strand s := by rw [hwinv]; simp
        rw [h1, h2] at hwij
        exact not_lt.mpr (Fin.lt_def.mpr (by simp : (strand s).1 < (strandSucc s).1)).le hwij
      · rfl

/-- The shifted top Elek–Lu chart for a reduced word $Q$ is a bijection onto $U_w$. -/
theorem topChartGL_mul_pinnedWordGL_inv_bijective {Q : List (Fin (n - 1))}
    (hQ : (permCoxeterSystem n).IsReduced Q) :
    Function.Bijective (fun z : Fin Q.length → R ↦
      (⟨topChartGL R n Q z * (pinnedWordGL R n Q)⁻¹,
        topChartGL_mul_pinnedWordGL_inv_mem_unitriangularInversionGroup R hQ z⟩ :
        TauCeti.unitriangularInversionGroup R ((permCoxeterSystem n).wordProd Q))) := by
  induction Q using List.reverseRecOn with
  | nil =>
    refine ⟨fun z₁ z₂ _ ↦ funext fun k ↦ Fin.elim0 k, fun u ↦ ⟨fun k ↦ Fin.elim0 k, ?_⟩⟩
    apply Subtype.ext
    have hu := TauCeti.mem_unitriangularInversionGroup_iff.mp u.2
    have h1 : (u : GL (Fin n) R) = 1 := Units.ext <|
      hu.1.ext Matrix.isUpperUnitriangular_one fun i j hij ↦ by
        rw [Units.val_one, Matrix.one_apply_ne hij.ne]
        exact hu.2 i j hij (by rw [CoxeterSystem.wordProd_nil]; exact hij)
    simp [topChartGL, pinnedWordGL, bottSamelsonChartGL, h1]
  | append_singleton Q' s ih =>
    obtain ⟨hQ', _, hlt⟩ := reduced_append_singleton_aux hQ
    set w' := (permCoxeterSystem n).wordProd Q'
    set w := (permCoxeterSystem n).wordProd (Q' ++ [s])
    have hw_eq : w = w' * transposition s := by simp [w, w', CoxeterSystem.wordProd_append]
    have hwinv : ∀ x : Fin n, w.symm x = transposition s (w'.symm x) := fun x ↦ by
      rw [hw_eq, Equiv.Perm.mul_def, Equiv.symm_trans_apply]; simp [transposition_eq_swap]
    obtain ⟨ε, _, hconj⟩ := pinnedWordGL_mul_posRootGL_mul_inv R Q' s
    set a₀ := w' (strand s)
    set b₀ := w' (strandSucc s)
    have hab : a₀ ≠ b₀ := hlt.ne
    have hmul_single : ∀ (M : Matrix (Fin n) (Fin n) R) (c : R) (i j : Fin n),
        (M * Matrix.single a₀ b₀ c) i j = if j = b₀ then M i a₀ * c else 0 := fun M c i j ↦ by
      rw [Matrix.mul_apply]
      by_cases hj : j = b₀
      · subst hj; simp only [↓reduceIte]
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro x _ hxa; simp [hxa.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceIte]; exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm hj]
    have hentry_zero : ∀ u' ∈ TauCeti.unitriangularInversionGroup R w',
        ((u' : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a₀ b₀ = 0 := fun u' hu' ↦
      (TauCeti.mem_unitriangularInversionGroup_iff.mp hu').2 a₀ b₀ hlt
        (by simp [a₀, b₀, Fin.lt_def])
    have hprod_entry : ∀ u' ∈ TauCeti.unitriangularInversionGroup R w', ∀ c : R,
        (((u' * TauCeti.transvectionUnit hab c : GL (Fin n) R) : Matrix (Fin n) (Fin n) R))
          a₀ b₀ = c := fun u' hu' c ↦ by
      rw [Units.val_mul, TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.mul_add,
        Matrix.mul_one, Matrix.add_apply, hentry_zero u' hu', zero_add, hmul_single]
      simp [(TauCeti.mem_unitriangularInversionGroup_iff.mp hu').1.apply_diag]
    have hfactor : ∀ z : Fin (Q' ++ [s]).length → R,
        topChartGL R n (Q' ++ [s]) z * (pinnedWordGL R n (Q' ++ [s]))⁻¹ =
          (topChartGL R n Q' (fun k ↦ z ⟨k.1, by simp⟩) * (pinnedWordGL R n Q')⁻¹) *
            TauCeti.transvectionUnit hab ((ε : R) * z ⟨Q'.length, by simp⟩) := fun z ↦ by
      rw [topChartGL_append_singleton, pinnedWordGL_append_singleton, _root_.mul_inv_rev, ← hconj]
      group
    constructor
    · intro z₁ z₂ hEq
      have hval := congrArg Subtype.val hEq; dsimp only at hval
      rw [hfactor z₁, hfactor z₂] at hval
      have hu₁ := topChartGL_mul_pinnedWordGL_inv_mem_unitriangularInversionGroup R hQ'
        (fun k ↦ z₁ ⟨k.1, by simp⟩)
      have hu₂ := topChartGL_mul_pinnedWordGL_inv_mem_unitriangularInversionGroup R hQ'
        (fun k ↦ z₂ ⟨k.1, by simp⟩)
      have hlast_mul : (ε : R) * z₁ ⟨Q'.length, by simp⟩ = (ε : R) * z₂ ⟨Q'.length, by simp⟩ := by
        have h := congrArg (fun g : GL (Fin n) R ↦ (g : Matrix (Fin n) (Fin n) R) a₀ b₀) hval
        rwa [hprod_entry _ hu₁, hprod_entry _ hu₂] at h
      have hlast : z₁ ⟨Q'.length, by simp⟩ = z₂ ⟨Q'.length, by simp⟩ := by
        simpa [← mul_assoc] using congrArg (fun x ↦ ((ε⁻¹ : Rˣ) : R) * x) hlast_mul
      rw [hlast] at hval
      have hz' := (ih hQ').1 (Subtype.ext (mul_right_cancel hval))
      funext k
      by_cases hk : k.1 < Q'.length
      · exact congrFun hz' ⟨k.1, hk⟩
      · have hklt : k.1 < Q'.length + 1 := by simpa using k.isLt
        rw [show k = ⟨Q'.length, by simp⟩ from Fin.ext (show k.1 = Q'.length by omega), hlast]
    · intro u
      let c : R := ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a₀ b₀
      let u' : GL (Fin n) R := (u : GL (Fin n) R) * TauCeti.transvectionUnit hab (-c)
      have hu'_mem : u' ∈ TauCeti.unitriangularInversionGroup R w' := by
        obtain ⟨huU, huinv⟩ := TauCeti.mem_unitriangularInversionGroup_iff.mp u.2
        have hu'U : (u' : Matrix (Fin n) (Fin n) R).IsUpperUnitriangular := by
          simpa [u', Units.val_mul] using huU.mul (isUpperUnitriangular_transvectionUnit R hlt (-c))
        refine TauCeti.mem_unitriangularInversionGroup_iff.mpr ⟨hu'U, fun i j hij hw'ij ↦ ?_⟩
        rw [show (u' : Matrix (Fin n) (Fin n) R) =
              ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * (1 + Matrix.single a₀ b₀ (-c)) by
            simp [u', Units.val_mul, TauCeti.coe_transvectionUnit, Matrix.transvection],
          Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, hmul_single]
        by_cases hjb : j = b₀
        · subst hjb; simp only [↓reduceIte]
          by_cases hia : i = a₀
          · subst hia; rw [huU.apply_diag]; simp [c]
          · have hwi_ne : w'.symm i ≠ strand s := fun h ↦ hia (by simpa [a₀] using congrArg w' h)
            have hwi_lt : w'.symm i < strand s := by
              have hle : w'.symm i < strandSucc s := by simpa [b₀] using hw'ij
              have hle' : (w'.symm i).1 < (strandSucc s).1 := hle
              have hne' : (w'.symm i).1 ≠ (strand s).1 := fun h ↦ hwi_ne (Fin.ext h)
              rw [Fin.lt_def, val_strand]; rw [val_strandSucc] at hle'; rw [val_strand] at hne'
              omega
            have hfix : transposition s (w'.symm i) = w'.symm i := by
              rw [transposition_eq_swap]
              exact Equiv.swap_apply_of_ne_of_ne hwi_ne
                (by rw [ne_eq, Fin.ext_iff]; have : (w'.symm i).1 < (strand s).1 := hwi_lt
                    simp only [val_strand, val_strandSucc] at this ⊢; omega)
            have h1 : ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i b₀ = 0 :=
              huinv i b₀ hij (by rw [hwinv, hwinv, hfix]; simpa [b₀] using hwi_lt)
            have h2 : ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i a₀ = 0 := by
              rcases lt_or_gt_of_ne hia with hlt_ia | hgt_ia
              · refine huinv i a₀ hlt_ia ?_
                rw [hwinv, hwinv, hfix, show w'.symm a₀ = strand s by simp [a₀],
                  transposition_apply_strand]
                exact hwi_lt.trans (Fin.lt_def.mpr (by simp))
              · exact huU.isUpperTriangular hgt_ia
            rw [h1, h2]; simp
        · simp only [hjb, ↓reduceIte, add_zero]
          refine huinv i j hij ?_
          rw [hwinv, hwinv]
          by_contra hge
          have hgt : transposition s (w'.symm j) < transposition s (w'.symm i) :=
            lt_of_le_of_ne (not_lt.mp hge)
              ((transposition s).injective.ne (w'.symm.injective.ne hij.ne)).symm
          obtain ⟨_, h2⟩ := eq_strand_of_transposition_lt hw'ij hgt
          exact hjb (by simpa [b₀] using congrArg w' h2)
      obtain ⟨z', hz'⟩ := (ih hQ').2 ⟨u', hu'_mem⟩
      let z : Fin (Q' ++ [s]).length → R := fun k ↦
        if hk : k.1 < Q'.length then z' ⟨k.1, hk⟩ else ((ε⁻¹ : Rˣ) : R) * c
      refine ⟨z, Subtype.ext ?_⟩
      dsimp only
      have hz'_val : topChartGL R n Q' z' * (pinnedWordGL R n Q')⁻¹ = u' := congrArg Subtype.val hz'
      rw [hfactor z, show (fun k : Fin Q'.length ↦ z ⟨k.1, by simp⟩) = z' from
        funext fun k ↦ by simp [z, k.isLt], show z ⟨Q'.length, by simp⟩ = ((ε⁻¹ : Rˣ) : R) * c by
        simp [z], hz'_val, show (ε : R) * (((ε⁻¹ : Rˣ) : R) * c) = c by rw [← mul_assoc]; simp]
      dsimp only [u']
      rw [mul_assoc, ← TauCeti.transvectionUnit_add, neg_add_cancel, TauCeti.transvectionUnit_zero,
        mul_one]

/-- For a reduced word $Q$ spelling $w$, the shifted top Elek–Lu chart gives an explicit bijection
$R^{|Q|} \simeq U_w$ onto the unipotent inversion group. -/
noncomputable def topChartEquivUnitriangular {Q : List (Fin (n - 1))}
    (hQ : (permCoxeterSystem n).IsReduced Q) :
    (Fin Q.length → R) ≃ TauCeti.unitriangularInversionGroup R ((permCoxeterSystem n).wordProd Q) :=
  Equiv.ofBijective _ (topChartGL_mul_pinnedWordGL_inv_bijective R hQ)

@[simp]
theorem coe_topChartEquivUnitriangular_apply {Q : List (Fin (n - 1))}
    (hQ : (permCoxeterSystem n).IsReduced Q) (z : Fin Q.length → R) :
    ((topChartEquivUnitriangular R hQ z :
        TauCeti.unitriangularInversionGroup R ((permCoxeterSystem n).wordProd Q)) : GL (Fin n) R) =
      topChartGL R n Q z * (pinnedWordGL R n Q)⁻¹ := by
  simp [topChartEquivUnitriangular]

/-- For a reduced word $Q$ spelling $w$, the top Elek–Lu chart induces a bijection
$R^{|Q|} \simeq B P_w B / B$ onto the Bruhat cell of $w$. -/
noncomputable def topChartEquivBruhatCell {Q : List (Fin (n - 1))}
    (hQ : (permCoxeterSystem n).IsReduced Q) :
    (Fin Q.length → R) ≃ TauCeti.bruhatCell R ((permCoxeterSystem n).wordProd Q) :=
  (topChartEquivUnitriangular R hQ).trans
    (TauCeti.unitriangularInversionGroupEquivBruhatCell R ((permCoxeterSystem n).wordProd Q))

@[simp]
theorem coe_topChartEquivBruhatCell_apply {Q : List (Fin (n - 1))}
    (hQ : (permCoxeterSystem n).IsReduced Q) (z : Fin Q.length → R) :
    ((topChartEquivBruhatCell R hQ z :
        TauCeti.bruhatCell R ((permCoxeterSystem n).wordProd Q)) :
        GL (Fin n) R ⧸ TauCeti.upperTriangularGroup (Fin n) R) =
      QuotientGroup.mk (topChartGL R n Q z) := by
  rw [topChartEquivBruhatCell, Equiv.trans_apply,
    TauCeti.coe_unitriangularInversionGroupEquivBruhatCell_apply,
    coe_topChartEquivUnitriangular_apply, QuotientGroup.eq]
  obtain ⟨ε, _, hQ_eq⟩ := pinnedWordGL_eq_diagGL_mul_permutationGL R Q
  set w := (permCoxeterSystem n).wordProd Q
  have hgoal : (topChartGL R n Q z * (pinnedWordGL R n Q)⁻¹ * TauCeti.permutationGL (k := R) w)⁻¹ *
      topChartGL R n Q z =
      (TauCeti.permutationGL (k := R) w)⁻¹ * TauCeti.diagGL ε *
        TauCeti.permutationGL (k := R) w := by
    conv_lhs => rw [hQ_eq]
    group
  rw [hgoal]
  have h := TauCeti.permutationGL_mul_diagGL_mul_inv (k := R) w⁻¹ ε
  rw [map_inv, inv_inv] at h
  rw [h]
  exact TauCeti.UpperTriangularGroup.diagonalTorus_le
    (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩)

/-- Conjugation by a diagonal matrix $t$ commutes past a single factor $u_{\alpha_s}(z)\,\dot{s}$
by rescaling $z \mapsto t_s t_{s+1}^{-1} z$ and permuting $t$ by $s$. -/
theorem diagGL_mul_posRootGL_mul_pinnedSimpleGL (t : Fin n → Rˣ) (s : Fin (n - 1)) (z : R) :
    TauCeti.diagGL t * (posRootGL R n s z * pinnedSimpleGL R n s) =
      (posRootGL R n s (((t (strand s) : R) * ((t (strandSucc s))⁻¹ : Rˣ)) * z) *
        pinnedSimpleGL R n s) * TauCeti.diagGL (t ∘ transposition s) := by
  have h1 : TauCeti.diagGL t * posRootGL R n s z =
      posRootGL R n s (((t (strand s) : R) * ((t (strandSucc s))⁻¹ : Rˣ)) * z) *
        TauCeti.diagGL t := by
    have h := TauCeti.diagGL_mul_transvectionUnit_mul_inv (A := R) (strand_ne_strandSucc s) t z
    have hmul : (t (strand s) : R) * z * ((t (strandSucc s))⁻¹ : Rˣ) =
        ((t (strand s) : R) * ((t (strandSucc s))⁻¹ : Rˣ)) * z := by ring
    rw [hmul] at h
    change TauCeti.diagGL t * TauCeti.transvectionUnit (strand_ne_strandSucc s) z =
      TauCeti.transvectionUnit (strand_ne_strandSucc s) _ * TauCeti.diagGL t
    rw [← h, inv_mul_cancel_right]
  have h2 : TauCeti.diagGL t * pinnedSimpleGL R n s =
      pinnedSimpleGL R n s * TauCeti.diagGL (t ∘ transposition s) := by
    obtain ⟨ε, _, hs⟩ := pinnedSimpleGL_eq_diagGL_mul_permutationGL R s
    rw [hs]
    have hcomm_d : TauCeti.diagGL t * TauCeti.diagGL ε = TauCeti.diagGL ε * TauCeti.diagGL t := by
      rw [← map_mul, ← map_mul]; congr 1; funext a; exact mul_comm _ _
    calc
      TauCeti.diagGL t * (TauCeti.diagGL ε * TauCeti.permutationGL (k := R) (transposition s))
          = (TauCeti.diagGL t * TauCeti.diagGL ε) *
              TauCeti.permutationGL (k := R) (transposition s) := by group
      _ = TauCeti.diagGL ε * (TauCeti.diagGL t *
            TauCeti.permutationGL (k := R) (transposition s)) := by rw [hcomm_d]; group
      _ = TauCeti.diagGL ε * (TauCeti.permutationGL (k := R) (transposition s) *
            TauCeti.diagGL (t ∘ transposition s)) := by
            rw [TauCeti.diagGL_mul_permutationGL]; rfl
      _ = _ := by group
  calc
    TauCeti.diagGL t * (posRootGL R n s z * pinnedSimpleGL R n s)
        = (TauCeti.diagGL t * posRootGL R n s z) * pinnedSimpleGL R n s := by group
    _ = posRootGL R n s (((t (strand s) : R) * ((t (strandSucc s))⁻¹ : Rˣ)) * z) *
          (TauCeti.diagGL t * pinnedSimpleGL R n s) := by rw [h1]; group
    _ = _ := by rw [h2]; group

/-- **Torus weight formula on the top Elek–Lu chart**: conjugating $\phi^Q(z)$ by a diagonal
matrix $t = \mathrm{diag}(t_0, \dots, t_{n-1})$ preserves the top chart and rescales each
coordinate $z_k$ by the root weight $t_{w_k(Q_k)} t_{w_k(Q_k + 1)}^{-1}$, where $w_k$ is the
prefix product before step $k$. In particular, on $Q = Q' \mathbin{++} [s]$ with
$w = \mathrm{wordProd}(Q)$, the last coordinate is scaled by $t_{w(s+1)} t_{w(s)}^{-1}$
(weight $-w \cdot \alpha_s$). -/
theorem diagGL_mul_topChartGL_mul_inv (Q : List (Fin (n - 1))) (t : Fin n → Rˣ)
    (z : Fin Q.length → R) :
    TauCeti.diagGL t * topChartGL R n Q z *
        (TauCeti.diagGL (t ∘ (permCoxeterSystem n).wordProd Q))⁻¹ =
      topChartGL R n Q (fun k ↦
        let w_k := (permCoxeterSystem n).wordProd (Q.take k.1)
        ((t (w_k (strand (Q.get k))) : R) * ((t (w_k (strandSucc (Q.get k))))⁻¹ : Rˣ)) * z k) := by
  induction Q using List.reverseRecOn generalizing t with
  | nil =>
    simp [topChartGL, bottSamelsonChartGL]
  | append_singleton Q' s ih =>
    set w' := (permCoxeterSystem n).wordProd Q'
    have hQ : (permCoxeterSystem n).wordProd (Q' ++ [s]) = w' * transposition s := by
      simp [w', CoxeterSystem.wordProd_append]
    let z' : Fin Q'.length → R := fun k ↦ z ⟨k.1, by simp⟩
    have hih := ih t z'
    have hstep := diagGL_mul_posRootGL_mul_pinnedSimpleGL R (t ∘ w') s (z ⟨Q'.length, by simp⟩)
    rw [topChartGL_append_singleton, hQ]
    have hcomp : (t ∘ (w' * transposition s)) = (t ∘ w') ∘ transposition s := rfl
    rw [hcomp]
    have hlhs : TauCeti.diagGL t *
        (topChartGL R n Q' z' * (posRootGL R n s (z ⟨Q'.length, by simp⟩) * pinnedSimpleGL R n s)) *
        (TauCeti.diagGL ((t ∘ w') ∘ transposition s))⁻¹ =
        (TauCeti.diagGL t * topChartGL R n Q' z' * (TauCeti.diagGL (t ∘ w'))⁻¹) *
        (TauCeti.diagGL (t ∘ w') *
          (posRootGL R n s (z ⟨Q'.length, by simp⟩) * pinnedSimpleGL R n s) *
          (TauCeti.diagGL ((t ∘ w') ∘ transposition s))⁻¹) := by group
    rw [hlhs, hih, hstep, mul_inv_cancel_right]
    rw [topChartGL_append_singleton]
    congr 1
    · congr 1; funext k
      have htake : (Q' ++ [s]).take k.1 = Q'.take k.1 := List.take_append_of_le_length k.isLt.le
      simp [htake, z']
    · have htake : (Q' ++ [s]).take Q'.length = Q' := by simp
      simp [htake, w']

end TopChartNormalForm

end Matrix
