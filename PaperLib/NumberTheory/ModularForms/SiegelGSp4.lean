module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The General Symplectic Group $\mathrm{GSp}_4$, Spinor Hecke Polynomials, and $p$-Ordinarity

This module develops foundational Layer 3 infrastructure for the general symplectic group
$\mathrm{GSp}_4$ over arbitrary commutative rings, its Borel and $p$-adic Iwahori subgroups, the
Deligne–Shimura morphism $h : \mathbb{C}^\times \to \mathrm{GSp}_4(\mathbb{R})$, the abstract
degree-$4$ spinor Hecke polynomial $Q_\ell(X)$ with its Yoshida lift factorization, and the
$p$-ordinary Satake valuation equivalence and gap inequalities for regular Siegel weights.

## Conventions for the symplectic form

We use `TauCeti.JFin 2 R` as the canonical alternating form on $R^4$, which satisfies
`JFin 2 R = !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]` (i.e.,
$\begin{pmatrix} 0 & -I_2 \\ I_2 & 0 \end{pmatrix}$). This is the negative of
$\begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$, so the defining equation
$g J g^{\mathsf{T}} = \mu J$ is identical for both forms (`mem_GSp4_iff_neg_JFin`).

## Main declarations

* `SiegelGSp4.GSp4`, `SiegelGSp4.similitude`, `SiegelGSp4.ker_similitude_eq_comap_sp4`: the
  general symplectic group $\mathrm{GSp}_4(R) \le \mathrm{GL}_4(R)$ and its similitude character
  $\nu : \mathrm{GSp}_4(R) \to R^\times$, whose kernel matches `TauCeti.GLSymplecticFin 2 R`.
* `SiegelGSp4.diagTorus`, `SiegelGSp4.sp4Torus`: the diagonal torus embeddings
  $(a, b, c) \mapsto \mathrm{diag}(a, b, a^{-1} c, b^{-1} c)$ and
  $(t_1, t_2) \mapsto \mathrm{diag}(t_1, t_2, t_1^{-1}, t_2^{-1})$.
* `SiegelGSp4.borelSubgroup`, `SiegelGSp4.GSp4.map`, `SiegelGSp4.iwahoriSubgroup`: the standard
  Borel subgroup $B(R)$, ring base-change functoriality, and the $p$-adic Iwahori subgroup
  $I_p = \mathrm{red}_p^{-1}(B(\mathbb{F}_p)) \le \mathrm{GSp}_4(\mathbb{Z}_p)$.
* `SiegelGSp4.deligneH`: the Deligne–Shimura morphism $h : \mathbb{C}^\times \to
  \mathrm{GSp}_4(\mathbb{R})$ with similitude $\nu(h(z)) = |z|^2$.
* `SiegelGSp4.spinorHeckePoly`, `SiegelGSp4.spinorHeckePoly_reciprocal_eval`,
  `SiegelGSp4.spinorHeckePoly_eq_mul_of_yoshida`: the monic degree-$4$ spinor Hecke polynomial
  $Q_\ell(X)$, its reciprocal symmetry, and its Yoshida lift factorization.
* `SiegelGSp4.yoshidaWeight`, `SiegelGSp4.hodgeTateWeights_yoshidaWeight`,
  `SiegelGSp4.IsGSp4OrdinaryValuations`, `SiegelGSp4.yoshida_ordinary_valuations_iff`,
  `SiegelGSp4.ordinary_valuation_gaps_gt_one`: Yoshida Siegel weights, Hodge–Tate weight sets,
  the $p$-ordinarity Satake valuation criterion, and strict valuation gaps $> 1$ with sharpness.
-/

public section

open Matrix Polynomial

namespace SiegelGSp4

/-! ### The General Symplectic Group $\mathrm{GSp}_4$ and its Similitude Character -/

section GSp4Basic

/-- The standard Siegel alternating matrix $J_4 = \begin{pmatrix} 0 & -I_2 \\ I_2 & 0 \end{pmatrix}$
in `Fin 4` coordinates, reusing `TauCeti.JFin 2 R`. -/
abbrev J4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R := TauCeti.JFin 2 R

/-- Explicit entry formula for `TauCeti.JFin 2 R`. -/
theorem JFin_two_apply {R : Type*} [CommRing R] (i j : Fin 4) :
    TauCeti.JFin 2 R i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then -1
      else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1
      else 0 := by
  have hij := congrFun (congrFun (TauCeti.JFin_two_eq R) i) j
  fin_cases i <;> fin_cases j <;> simpa using hij

/-- The scalar multiplier in $M J_4 M^{\mathsf{T}} = \mu J_4$ is uniquely determined as the
$(2, 0)$-entry of $M J_4 M^{\mathsf{T}}$. -/
theorem smul_JFin_two_eq_iff {R : Type*} [CommRing R] {a b : R} :
    a • TauCeti.JFin 2 R = b • TauCeti.JFin 2 R ↔ a = b := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  simpa [Matrix.smul_apply, JFin_two_apply] using congrFun (congrFun h 2) 0

private lemma mul_JFin_mul_transpose_mul {R : Type*} [CommRing R]
    {A B : Matrix (Fin 4) (Fin 4) R} {μ ν : R}
    (hA : A * TauCeti.JFin 2 R * Aᵀ = μ • TauCeti.JFin 2 R)
    (hB : B * TauCeti.JFin 2 R * Bᵀ = ν • TauCeti.JFin 2 R) :
    (A * B) * TauCeti.JFin 2 R * (A * B)ᵀ = (μ * ν) • TauCeti.JFin 2 R := by
  calc (A * B) * TauCeti.JFin 2 R * (A * B)ᵀ
      = A * (B * TauCeti.JFin 2 R * Bᵀ) * Aᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ν • (A * TauCeti.JFin 2 R * Aᵀ) := by
          rw [hB, Matrix.mul_smul, Matrix.smul_mul]
    _ = (μ * ν) • TauCeti.JFin 2 R := by rw [hA, smul_smul, mul_comm]

/-- The general symplectic group $\mathrm{GSp}_4(R)$ as a subgroup of $\mathrm{GL}_4(R)$:
invertible $4 \times 4$ matrices $g$ scaling `TauCeti.JFin 2 R` by a unit $\mu \in R^\times$ via
$g J_4 g^{\mathsf{T}} = \mu J_4$. -/
def GSp4 (R : Type*) [CommRing R] : Subgroup (GL (Fin 4) R) where
  carrier := {g | ∃ μ : Rˣ, g.val * TauCeti.JFin 2 R * g.valᵀ = (μ : R) • TauCeti.JFin 2 R}
  one_mem' := ⟨1, by simp⟩
  mul_mem' {a b} := by
    rintro ⟨μ, hμ⟩ ⟨ν, hν⟩
    exact ⟨μ * ν, by simpa [Units.val_mul] using mul_JFin_mul_transpose_mul hμ hν⟩
  inv_mem' {g} := by
    rintro ⟨μ, hμ⟩
    refine ⟨μ⁻¹, ?_⟩
    have hgg : g⁻¹.val * g.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hggt : g.valᵀ * (g⁻¹.val)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hgg, Matrix.transpose_one]
    have h1 : TauCeti.JFin 2 R = (μ : R) • (g⁻¹.val * TauCeti.JFin 2 R * (g⁻¹.val)ᵀ) := by
      calc TauCeti.JFin 2 R
          = (g⁻¹.val * g.val) * TauCeti.JFin 2 R * (g.valᵀ * (g⁻¹.val)ᵀ) := by
              rw [hgg, hggt, Matrix.one_mul, Matrix.mul_one]
        _ = g⁻¹.val * (g.val * TauCeti.JFin 2 R * g.valᵀ) * (g⁻¹.val)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (μ : R) • (g⁻¹.val * TauCeti.JFin 2 R * (g⁻¹.val)ᵀ) := by
              rw [hμ, Matrix.mul_smul, Matrix.smul_mul]
    have h2 := congrArg (((μ⁻¹ : Rˣ) : R) • ·) h1
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h2
    exact h2.symm

variable {R : Type*} [CommRing R]

/-- Membership in `GSp4 R` in defining equation form. -/
theorem mem_GSp4_iff {g : GL (Fin 4) R} :
    g ∈ GSp4 R ↔ ∃ μ : Rˣ, g.val * TauCeti.JFin 2 R * g.valᵀ = (μ : R) • TauCeti.JFin 2 R :=
  Iff.rfl

/-- Membership in `GSp4 R` is invariant under replacing `TauCeti.JFin 2 R` by its negative
$\begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$. -/
theorem mem_GSp4_iff_neg_JFin {g : GL (Fin 4) R} :
    g ∈ GSp4 R ↔
      ∃ μ : Rˣ, g.val * (-TauCeti.JFin 2 R) * g.valᵀ = (μ : R) • (-TauCeti.JFin 2 R) := by
  simp only [mem_GSp4_iff, Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_inj]

/-- The similitude multiplier of $g \in \mathrm{GSp}_4(R)$ is the unique unit $\mu \in R^\times$
satisfying $g J_4 g^{\mathsf{T}} = \mu J_4$. -/
theorem existsUnique_similitude (g : GSp4 R) :
    ∃! μ : Rˣ, g.1.val * TauCeti.JFin 2 R * g.1.valᵀ = (μ : R) • TauCeti.JFin 2 R := by
  obtain ⟨μ, hμ⟩ := g.2
  exact ⟨μ, hμ, fun ν hν ↦ Units.ext (smul_JFin_two_eq_iff.mp (hν.symm.trans hμ))⟩

/-- The similitude character $\nu : \mathrm{GSp}_4(R) \to R^\times$ defined by
$g J_4 g^{\mathsf{T}} = \nu(g) J_4$. -/
noncomputable def similitude : GSp4 R →* Rˣ where
  toFun g := (existsUnique_similitude g).choose
  map_one' := by
    apply Units.ext
    have h := (existsUnique_similitude (1 : GSp4 R)).choose_spec.1
    change (1 : Matrix (Fin 4) (Fin 4) R) * TauCeti.JFin 2 R *
        (1 : Matrix (Fin 4) (Fin 4) R)ᵀ = _ at h
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
    exact smul_JFin_two_eq_iff.mp (by simpa using h.symm)
  map_mul' a b := by
    apply Units.ext
    have ha := (existsUnique_similitude a).choose_spec.1
    have hb := (existsUnique_similitude b).choose_spec.1
    have hab := (existsUnique_similitude (a * b)).choose_spec.1
    have hcalc := mul_JFin_mul_transpose_mul ha hb
    simpa [Subgroup.coe_mul, Units.val_mul] using
      smul_JFin_two_eq_iff.mp (hab.symm.trans hcalc)

/-- Defining equation for `similitude`: $g J_4 g^{\mathsf{T}} = \nu(g) J_4$. -/
@[simp]
theorem mul_JFin_mul_transpose (g : GSp4 R) :
    g.1.val * TauCeti.JFin 2 R * g.1.valᵀ = (similitude g : R) • TauCeti.JFin 2 R :=
  (existsUnique_similitude g).choose_spec.1

/-- Uniqueness characterization of `similitude`. -/
theorem similitude_eq_iff (g : GSp4 R) (μ : Rˣ) :
    similitude g = μ ↔ g.1.val * TauCeti.JFin 2 R * g.1.valᵀ = (μ : R) • TauCeti.JFin 2 R :=
  ⟨by rintro rfl; exact mul_JFin_mul_transpose g,
    fun h ↦ Units.ext (smul_JFin_two_eq_iff.mp ((mul_JFin_mul_transpose g).symm.trans h))⟩

/-- Explicit entry formula for `similitude g` as the $(2, 0)$-entry of $g J_4 g^{\mathsf{T}}$. -/
theorem coe_similitude_eq (g : GSp4 R) :
    (similitude g : R) = (g.1.val * TauCeti.JFin 2 R * g.1.valᵀ) 2 0 := by
  have h := congrFun (congrFun (mul_JFin_mul_transpose g) 2) 0
  rw [Matrix.smul_apply, JFin_two_apply] at h
  simpa using h.symm

/-- Explicit symplectic inverse formula in $\mathrm{GSp}_4(R)$:
$g^{-1} = -\nu(g)^{-1} J_4 g^{\mathsf{T}} J_4$. -/
theorem inv_val_eq_symplectic_adj (g : GSp4 R) :
    g⁻¹.1.val =
      -(((similitude g)⁻¹ : Rˣ) : R) • (TauCeti.JFin 2 R * g.1.valᵀ * TauCeti.JFin 2 R) := by
  set X : Matrix (Fin 4) (Fin 4) R :=
    -(((similitude g)⁻¹ : Rˣ) : R) • (TauCeti.JFin 2 R * g.1.valᵀ * TauCeti.JFin 2 R)
  have hmul : g.1.val * X = 1 := by
    calc g.1.val * X
        = -(((similitude g)⁻¹ : Rˣ) : R) •
            ((g.1.val * TauCeti.JFin 2 R * g.1.valᵀ) * TauCeti.JFin 2 R) := by
            simp only [X, Matrix.mul_smul, neg_smul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((((similitude g)⁻¹ : Rˣ) : R) * (similitude g : R)) •
            (TauCeti.JFin 2 R * TauCeti.JFin 2 R) := by
            rw [mul_JFin_mul_transpose]
            simp only [Matrix.smul_mul, neg_smul, smul_smul, neg_mul]
      _ = -(1 : R) • (-1 : Matrix (Fin 4) (Fin 4) R) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, TauCeti.JFin_mul_self]
      _ = 1 := by simp
  have hgl : g⁻¹.1.val * g.1.val = 1 := by
    rw [Subgroup.coe_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc g⁻¹.1.val = (g⁻¹.1.val * g.1.val) * X := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    _ = X := by rw [hgl, Matrix.one_mul]

/-- The symplectic group $\mathrm{Sp}_4(R) = \mathrm{TauCeti.GLSymplecticFin}\;2\;R$ is contained
in $\mathrm{GSp}_4(R)$. -/
theorem glSymplecticFin_le_GSp4 : TauCeti.GLSymplecticFin 2 R ≤ GSp4 R := fun g hg ↦
  ⟨1, by
    rw [Units.val_one, one_smul]
    exact (TauCeti.GLSymplecticFin.mem_iff (m := 2) (R := R) (M := g)).mp hg⟩

/-- The kernel of `similitude` coincides with `TauCeti.GLSymplecticFin 2 R` pulled back to
`GSp4 R`. -/
theorem ker_similitude_eq_comap_sp4 :
    (similitude (R := R)).ker = (TauCeti.GLSymplecticFin 2 R).comap (GSp4 R).subtype := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.coe_subtype,
    similitude_eq_iff, Units.val_one, one_smul]
  exact (TauCeti.GLSymplecticFin.mem_iff (m := 2) (R := R) (M := g.1)).symm

/-- An element of `GSp4 R` lies in `TauCeti.GLSymplecticFin 2 R` iff its similitude is $1$. -/
@[simp]
theorem mem_glSymplecticFin_iff_similitude_eq_one (g : GSp4 R) :
    g.1 ∈ TauCeti.GLSymplecticFin 2 R ↔ similitude g = 1 := by
  rw [similitude_eq_iff, Units.val_one, one_smul]
  exact TauCeti.GLSymplecticFin.mem_iff (m := 2) (R := R) (M := g.1)

private lemma scalar_symplectic (u : Rˣ) :
    ((Units.map (Matrix.scalar (Fin 4)).toMonoidHom u : GL (Fin 4) R) :
        Matrix (Fin 4) (Fin 4) R) * TauCeti.JFin 2 R *
      ((Units.map (Matrix.scalar (Fin 4)).toMonoidHom u : GL (Fin 4) R) :
        Matrix (Fin 4) (Fin 4) R)ᵀ = ((u ^ 2 : Rˣ) : R) • TauCeti.JFin 2 R := by
  have hval : ((Units.map (Matrix.scalar (Fin 4)).toMonoidHom u : GL (Fin 4) R) :
      Matrix (Fin 4) (Fin 4) R) = (u : R) • (1 : Matrix (Fin 4) (Fin 4) R) := by
    change Matrix.scalar (Fin 4) (u : R) = _
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  rw [hval, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, Units.val_pow_eq_pow_val, sq]

/-- Scalar units $\lambda \cdot I_4$ lie in $\mathrm{GSp}_4(R)$ with similitude $\lambda^2$. -/
def scalarHom : Rˣ →* GSp4 R where
  toFun u := ⟨Units.map (Matrix.scalar (Fin 4)).toMonoidHom u, ⟨u ^ 2, scalar_symplectic u⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul _ u v)

@[simp]
theorem similitude_scalarHom (u : Rˣ) : similitude (scalarHom u) = u ^ 2 :=
  (similitude_eq_iff _ _).mpr (scalar_symplectic u)

/-! ### Diagonal Torus, Standard Borel Subgroup, Base Change, and Iwahori Subgroup -/

private def diag4 (a b c d : R) : Matrix (Fin 4) (Fin 4) R := Matrix.diagonal ![a, b, c, d]

private def diag4Unit (a b c d : Rˣ) : GL (Fin 4) R where
  val := diag4 a b c d
  inv := diag4 (a⁻¹ : Rˣ) (b⁻¹ : Rˣ) (c⁻¹ : Rˣ) (d⁻¹ : Rˣ)
  val_inv := by
    rw [diag4, diag4, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    rw [diag4, diag4, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diag4_symplectic (a b c : Rˣ) :
    diag4 (a : R) (b : R) ((a⁻¹ * c : Rˣ) : R) ((b⁻¹ * c : Rˣ) : R) * TauCeti.JFin 2 R *
      (diag4 (a : R) (b : R) ((a⁻¹ * c : Rˣ) : R) ((b⁻¹ * c : Rˣ) : R))ᵀ =
      (c : R) • TauCeti.JFin 2 R := by
  rw [diag4, Matrix.diagonal_transpose]; ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [JFin_two_apply, Units.val_mul, mul_right_comm]

/-- The diagonal torus embedding $T(R) \hookrightarrow \mathrm{GSp}_4(R)$ sending
$(a, b, c) \mapsto \mathrm{diag}(a, b, a^{-1} c, b^{-1} c)$ with similitude $c$. -/
def diagTorus : Rˣ × Rˣ × Rˣ →* GSp4 R where
  toFun t :=
    ⟨diag4Unit t.1 t.2.1 (t.1⁻¹ * t.2.2) (t.2.1⁻¹ * t.2.2),
      ⟨t.2.2, diag4_symplectic t.1 t.2.1 t.2.2⟩⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag4Unit, diag4]
  map_mul' x y := by
    apply Subtype.ext; apply Units.ext
    change diag4 _ _ _ _ = diag4 _ _ _ _ * diag4 _ _ _ _
    rw [diag4, diag4, diag4, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Units.val_mul] <;> ring

/-- Defining entry formula for `diagTorus`. -/
theorem diagTorus_def (a b c : Rˣ) :
    (diagTorus (a, b, c)).1.val =
      Matrix.diagonal ![(a : R), (b : R), ((a⁻¹ * c : Rˣ) : R), ((b⁻¹ * c : Rˣ) : R)] := (rfl)

@[simp]
theorem diagTorus_apply (a b c : Rˣ) (i j : Fin 4) :
    (diagTorus (a, b, c)).1.val i j =
      if i = j then ![(a : R), (b : R), ((a⁻¹ * c : Rˣ) : R), ((b⁻¹ * c : Rˣ) : R)] i else 0 := by
  rw [diagTorus_def, Matrix.diagonal_apply]

/-- The similitude of `diagTorus (a, b, c)` equals $c$. -/
@[simp]
theorem similitude_diagTorus (a b c : Rˣ) : similitude (diagTorus (a, b, c)) = c :=
  (similitude_eq_iff _ _).mpr (diag4_symplectic a b c)

/-- The determinant of `diagTorus (a, b, c)` equals $c^2$. -/
@[simp]
theorem det_diagTorus (a b c : Rˣ) : (diagTorus (a, b, c)).1.val.det = (c : R) ^ 2 := by
  rw [diagTorus_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_mul]
  calc (a : R) * (b : R) * ((a⁻¹ : Rˣ) * (c : R)) * ((b⁻¹ : Rˣ) * (c : R))
      = ((a : R) * (a⁻¹ : Rˣ)) * ((b : R) * (b⁻¹ : Rˣ)) * (c : R) ^ 2 := by ring
    _ = (c : R) ^ 2 := by simp

/-- The diagonal torus $T^1(R) \hookrightarrow \mathrm{GSp}_4(R)$ inside $\mathrm{Sp}_4(R)$,
sending $(t_1, t_2) \mapsto \mathrm{diag}(t_1, t_2, t_1^{-1}, t_2^{-1})$. -/
def sp4Torus : Rˣ × Rˣ →* GSp4 R where
  toFun t := diagTorus (t.1, t.2, 1)
  map_one' := (diagTorus (R := R)).map_one
  map_mul' x y := by simpa using (diagTorus (R := R)).map_mul (x.1, x.2, 1) (y.1, y.2, 1)

theorem sp4Torus_def (t₁ t₂ : Rˣ) : sp4Torus (t₁, t₂) = diagTorus (t₁, t₂, 1) := (rfl)

@[simp]
theorem similitude_sp4Torus (t₁ t₂ : Rˣ) : similitude (sp4Torus (t₁, t₂)) = 1 :=
  similitude_diagTorus t₁ t₂ 1

/-- Every element of `sp4Torus` lies in `TauCeti.GLSymplecticFin 2 R`. -/
theorem sp4Torus_mem_glSymplecticFin (t₁ t₂ : Rˣ) :
    (sp4Torus (t₁, t₂)).1 ∈ TauCeti.GLSymplecticFin 2 R :=
  (mem_glSymplecticFin_iff_similitude_eq_one _).mpr (similitude_sp4Torus t₁ t₂)

/-- Predicate cutting out the standard Borel subgroup $B(R) \le \mathrm{GSp}_4(R)$: block upper
triangular with upper-triangular top-left $2 \times 2$ block and lower-triangular bottom-right
$2 \times 2$ block (zeros at $(1,0), (2,0), (2,1), (2,3), (3,0), (3,1)$). -/
def IsBorelMatrix (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0

@[simp]
theorem isBorelMatrix_iff (M : Matrix (Fin 4) (Fin 4) R) :
    IsBorelMatrix M ↔
      M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 := Iff.rfl

private lemma isBorelMatrix_one : IsBorelMatrix (1 : Matrix (Fin 4) (Fin 4) R) := by
  simp [IsBorelMatrix]

private lemma isBorelMatrix_mul {M N : Matrix (Fin 4) (Fin 4) R}
    (hM : IsBorelMatrix M) (hN : IsBorelMatrix N) : IsBorelMatrix (M * N) := by
  rcases hM with ⟨hM10, hM20, hM21, hM23, hM30, hM31⟩
  rcases hN with ⟨hN10, hN20, hN21, hN23, hN30, hN31⟩
  simp only [IsBorelMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hM10, hM20, hM21, hM23, hM30, hM31, hN10, hN20, hN21, hN23, hN30, hN31]

private lemma isBorelMatrix_symplectic_adj {M : Matrix (Fin 4) (Fin 4) R} (hM : IsBorelMatrix M) :
    IsBorelMatrix (TauCeti.JFin 2 R * Mᵀ * TauCeti.JFin 2 R) := by
  rcases hM with ⟨h10, h20, h21, h23, h30, h31⟩
  simp only [IsBorelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    JFin_two_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h10, h20, h21, h23, h30, h31]

end GSp4Basic

/-- The standard Borel subgroup $B(R) \le \mathrm{GSp}_4(R)$ of block upper-triangular symplectic
similitudes whose top-left $2 \times 2$ block is upper triangular and bottom-right $2 \times 2$
block is lower triangular. -/
def borelSubgroup (R : Type*) [CommRing R] : Subgroup (GSp4 R) where
  carrier := {g | IsBorelMatrix g.1.val}
  one_mem' := isBorelMatrix_one
  mul_mem' {a b} ha hb := isBorelMatrix_mul ha hb
  inv_mem' {g} hg := by
    change IsBorelMatrix g⁻¹.1.val
    rw [inv_val_eq_symplectic_adj]
    rcases isBorelMatrix_symplectic_adj hg with ⟨h10, h20, h21, h23, h30, h31⟩
    simp [IsBorelMatrix, h10, h20, h21, h23, h30, h31]

section BorelAndIwahori

variable {R : Type*} [CommRing R]

@[simp]
theorem mem_borelSubgroup_iff {g : GSp4 R} : g ∈ borelSubgroup R ↔ IsBorelMatrix g.1.val := Iff.rfl

/-- The diagonal torus lies inside the standard Borel subgroup. -/
theorem diagTorus_mem_borelSubgroup (a b c : Rˣ) : diagTorus (a, b, c) ∈ borelSubgroup R := by
  simp [IsBorelMatrix]

private lemma map_mul_JFin_mul_transpose {S : Type*} [CommRing S] (f : R →+* S) (g : GSp4 R) :
    g.1.val.map f * TauCeti.JFin 2 S * (g.1.val.map f)ᵀ =
      (Units.map f.toMonoidHom (similitude g) : S) • TauCeti.JFin 2 S := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) R ↦ M.map f) (mul_JFin_mul_transpose g)
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, TauCeti.JFin_map] at h
  rw [h, ← TauCeti.JFin_map 2 f]
  ext i j; simp [Matrix.smul_apply, Matrix.map_apply]

/-- Functoriality of $\mathrm{GSp}_4$ under ring homomorphisms $f : R \to S$, acting entrywise. -/
def GSp4.map {S : Type*} [CommRing S] (f : R →+* S) : GSp4 R →* GSp4 S where
  toFun g :=
    ⟨Matrix.GeneralLinearGroup.map f g.1,
      ⟨Units.map f.toMonoidHom (similitude g), by
        change g.1.val.map f * TauCeti.JFin 2 S * (g.1.val.map f)ᵀ = _
        exact map_mul_JFin_mul_transpose f g⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

@[simp]
theorem GSp4.coe_map {S : Type*} [CommRing S] (f : R →+* S) (g : GSp4 R) :
    (GSp4.map f g).1.val = g.1.val.map f := (rfl)

@[simp]
theorem similitude_map {S : Type*} [CommRing S] (f : R →+* S) (g : GSp4 R) :
    similitude (GSp4.map f g) = Units.map f.toMonoidHom (similitude g) := by
  rw [similitude_eq_iff, GSp4.coe_map]; exact map_mul_JFin_mul_transpose f g

@[simp]
theorem GSp4.map_id : GSp4.map (RingHom.id R) = MonoidHom.id (GSp4 R) := by ext g i j; simp

@[simp]
theorem GSp4.map_comp {S T : Type*} [CommRing S] [CommRing T] (f : R →+* S) (h : S →+* T) :
    GSp4.map (h.comp f) = (GSp4.map h).comp (GSp4.map f) := by ext g i j; simp

/-- `GSp4.map` preserves membership in the standard Borel subgroup. -/
theorem GSp4.map_mem_borelSubgroup {S : Type*} [CommRing S] (f : R →+* S) {g : GSp4 R}
    (hg : g ∈ borelSubgroup R) : GSp4.map f g ∈ borelSubgroup S := by
  rcases hg with ⟨h10, h20, h21, h23, h30, h31⟩
  simp [IsBorelMatrix, h10, h20, h21, h23, h30, h31]

/-- The $p$-adic Iwahori subgroup $I_p \le \mathrm{GSp}_4(\mathbb{Z}_p)$ defined as the preimage of
the mod-$p$ standard Borel subgroup $B(\mathbb{Z}/p\mathbb{Z})$ under reduction modulo $p$. -/
noncomputable def iwahoriSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (GSp4 ℤ_[p]) :=
  (borelSubgroup (ZMod p)).comap (GSp4.map (PadicInt.toZMod (p := p)))

@[simp]
theorem mem_iwahoriSubgroup_iff (p : ℕ) [Fact p.Prime] {g : GSp4 ℤ_[p]} :
    g ∈ iwahoriSubgroup p ↔ GSp4.map (PadicInt.toZMod (p := p)) g ∈ borelSubgroup (ZMod p) :=
  Iff.rfl

/-- Every element of `borelSubgroup ℤ_[p]` lies in the Iwahori subgroup `iwahoriSubgroup p`. -/
theorem borelSubgroup_le_iwahoriSubgroup (p : ℕ) [Fact p.Prime] :
    borelSubgroup ℤ_[p] ≤ iwahoriSubgroup p := fun _ hg ↦
  GSp4.map_mem_borelSubgroup (PadicInt.toZMod (p := p)) hg

end BorelAndIwahori

/-! ### The Deligne–Shimura Morphism $h : \mathbb{C}^\times \to \mathrm{GSp}_4(\mathbb{R})$ -/

section DeligneH

private def deligneMatrix (z : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then z.re
    else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then z.im
    else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -z.im
    else 0

private lemma deligneMatrix_one : deligneMatrix 1 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [deligneMatrix]

private lemma deligneMatrix_mul (z w : ℂ) :
    deligneMatrix (z * w) = deligneMatrix z * deligneMatrix w := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [deligneMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private def deligneGL (z : ℂˣ) : GL (Fin 4) ℝ where
  val := deligneMatrix z.val
  inv := deligneMatrix (z⁻¹ : ℂˣ).val
  val_inv := by rw [← deligneMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    deligneMatrix_one]
  inv_val := by rw [← deligneMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    deligneMatrix_one]

private lemma deligneMatrix_symplectic (z : ℂ) :
    deligneMatrix z * TauCeti.JFin 2 ℝ * (deligneMatrix z)ᵀ =
      Complex.normSq z • TauCeti.JFin 2 ℝ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [deligneMatrix, Matrix.mul_apply, Fin.sum_univ_four, JFin_two_apply,
      Complex.normSq_apply] <;> ring

/-- The Deligne–Shimura morphism $h : \mathbb{C}^\times \to \mathrm{GSp}_4(\mathbb{R})$ sending
$x + i y \mapsto \begin{pmatrix} x I_2 & y I_2 \\ -y I_2 & x I_2 \end{pmatrix}$. -/
noncomputable def deligneH : ℂˣ →* GSp4 ℝ where
  toFun z :=
    ⟨deligneGL z,
      ⟨Units.mk0 (Complex.normSq z.val) (Complex.normSq_pos.mpr z.ne_zero).ne',
        deligneMatrix_symplectic z.val⟩⟩
  map_one' := Subtype.ext (Units.ext deligneMatrix_one)
  map_mul' z w := Subtype.ext (Units.ext (deligneMatrix_mul z.val w.val))

@[simp]
theorem deligneH_apply (z : ℂˣ) (i j : Fin 4) :
    (deligneH z).1.val i j =
      if i = j then z.val.re
      else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then z.val.im
      else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -z.val.im
      else 0 := (rfl)

/-- The similitude of `deligneH z` is the squared modulus $|z|^2 = \mathrm{normSq}(z)$. -/
@[simp]
theorem similitude_deligneH (z : ℂˣ) :
    (similitude (deligneH z) : ℝ) = Complex.normSq z.val := by
  have h : similitude (deligneH z) =
      Units.mk0 (Complex.normSq z.val) (Complex.normSq_pos.mpr z.ne_zero).ne' :=
    (similitude_eq_iff _ _).mpr (deligneMatrix_symplectic z.val)
  simpa using congrArg Units.val h

end DeligneH

/-! ### Abstract Spinor Hecke Polynomial and Yoshida Factorization -/

section SpinorHeckePoly

variable {A : Type*} [CommRing A]

/-- The abstract degree-$4$ spinor Hecke polynomial for $\mathrm{GSp}_4$ over a commutative ring
$A$:
$$Q_\ell(X) = X^4 - T X^3 + \ell(R + (\ell^2 + 1) S) X^2 - \ell^3 T S X + \ell^6 S^2.$$ -/
noncomputable def spinorHeckePoly (ℓ T R S : A) : Polynomial A :=
  X ^ 4 - C T * X ^ 3 + C (ℓ * (R + (ℓ ^ 2 + 1) * S)) * X ^ 2 -
    C (ℓ ^ 3 * T * S) * X + C (ℓ ^ 6 * S ^ 2)

theorem spinorHeckePoly_def (ℓ T R S : A) :
    spinorHeckePoly ℓ T R S =
      X ^ 4 - C T * X ^ 3 + C (ℓ * (R + (ℓ ^ 2 + 1) * S)) * X ^ 2 -
        C (ℓ ^ 3 * T * S) * X + C (ℓ ^ 6 * S ^ 2) := (rfl)

@[simp]
theorem eval_spinorHeckePoly (ℓ T R S x : A) :
    (spinorHeckePoly ℓ T R S).eval x =
      x ^ 4 - T * x ^ 3 + ℓ * (R + (ℓ ^ 2 + 1) * S) * x ^ 2 -
        ℓ ^ 3 * T * S * x + ℓ ^ 6 * S ^ 2 := by
  simp [spinorHeckePoly_def]

private lemma coeff_spinorHeckePoly (ℓ T R S : A) (n : ℕ) :
    (spinorHeckePoly ℓ T R S).coeff n =
      (if n = 4 then 1 else 0) - (if n = 3 then T else 0) +
        (if n = 2 then ℓ * (R + (ℓ ^ 2 + 1) * S) else 0) -
        (if n = 1 then ℓ ^ 3 * T * S else 0) +
        (if n = 0 then ℓ ^ 6 * S ^ 2 else 0) := by
  rw [spinorHeckePoly_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases n with _ | _ | _ | _ | _ | k <;> simp

@[simp]
theorem coeff_spinorHeckePoly_zero (ℓ T R S : A) :
    (spinorHeckePoly ℓ T R S).coeff 0 = ℓ ^ 6 * S ^ 2 := by rw [coeff_spinorHeckePoly]; simp

@[simp]
theorem coeff_spinorHeckePoly_one (ℓ T R S : A) :
    (spinorHeckePoly ℓ T R S).coeff 1 = -(ℓ ^ 3 * T * S) := by rw [coeff_spinorHeckePoly]; simp

@[simp]
theorem coeff_spinorHeckePoly_two (ℓ T R S : A) :
    (spinorHeckePoly ℓ T R S).coeff 2 = ℓ * (R + (ℓ ^ 2 + 1) * S) := by
  rw [coeff_spinorHeckePoly]; simp

@[simp]
theorem coeff_spinorHeckePoly_three (ℓ T R S : A) :
    (spinorHeckePoly ℓ T R S).coeff 3 = -T := by rw [coeff_spinorHeckePoly]; simp

@[simp]
theorem coeff_spinorHeckePoly_four (ℓ T R S : A) :
    (spinorHeckePoly ℓ T R S).coeff 4 = 1 := by rw [coeff_spinorHeckePoly]; simp

/-- All coefficients of `spinorHeckePoly` above degree $4$ vanish. -/
theorem coeff_spinorHeckePoly_of_gt_four (ℓ T R S : A) {n : ℕ} (hn : 4 < n) :
    (spinorHeckePoly ℓ T R S).coeff n = 0 := by
  rw [coeff_spinorHeckePoly]
  have h : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 := by omega
  simp [h]

/-- `spinorHeckePoly ℓ T R S` has degree at most $4$ over any commutative ring $A$. -/
theorem natDegree_spinorHeckePoly_le (ℓ T R S : A) : (spinorHeckePoly ℓ T R S).natDegree ≤ 4 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦
    coeff_spinorHeckePoly_of_gt_four ℓ T R S hn

/-- Over any nontrivial commutative ring $A$, `spinorHeckePoly ℓ T R S` has exact degree $4$. -/
@[simp]
theorem natDegree_spinorHeckePoly [Nontrivial A] (ℓ T R S : A) :
    (spinorHeckePoly ℓ T R S).natDegree = 4 :=
  le_antisymm (natDegree_spinorHeckePoly_le ℓ T R S)
    (Polynomial.le_natDegree_of_ne_zero (by simp))

/-- `spinorHeckePoly ℓ T R S` is monic over every commutative ring $A$. -/
theorem spinorHeckePoly_monic (ℓ T R S : A) : (spinorHeckePoly ℓ T R S).Monic := by
  nontriviality A
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_spinorHeckePoly,
    coeff_spinorHeckePoly_four]

@[simp]
theorem map_spinorHeckePoly {B : Type*} [CommRing B] (f : A →+* B) (ℓ T R S : A) :
    (spinorHeckePoly ℓ T R S).map f = spinorHeckePoly (f ℓ) (f T) (f R) (f S) := by
  simp [spinorHeckePoly_def]

/-- Exact reciprocal symmetry identity for the spinor Hecke polynomial: whenever
$\alpha \beta = \ell^3 S$, one has $\alpha^4 Q_\ell(\beta) = (\ell^3 S)^2 Q_\ell(\alpha)$. -/
theorem spinorHeckePoly_reciprocal_eval (ℓ T R S α β : A) (h : α * β = ℓ ^ 3 * S) :
    α ^ 4 * (spinorHeckePoly ℓ T R S).eval β =
      (ℓ ^ 3 * S) ^ 2 * (spinorHeckePoly ℓ T R S).eval α := by
  simp only [eval_spinorHeckePoly]
  calc α ^ 4 * (β ^ 4 - T * β ^ 3 + ℓ * (R + (ℓ ^ 2 + 1) * S) * β ^ 2 -
          ℓ ^ 3 * T * S * β + ℓ ^ 6 * S ^ 2)
      = (α * β) ^ 4 - T * α * (α * β) ^ 3 +
          ℓ * (R + (ℓ ^ 2 + 1) * S) * α ^ 2 * (α * β) ^ 2 -
          ℓ ^ 3 * T * S * α ^ 3 * (α * β) + α ^ 4 * (ℓ ^ 6 * S ^ 2) := by ring
    _ = (ℓ ^ 3 * S) ^ 2 * (α ^ 4 - T * α ^ 3 + ℓ * (R + (ℓ ^ 2 + 1) * S) * α ^ 2 -
          ℓ ^ 3 * T * S * α + ℓ ^ 6 * S ^ 2) := by rw [h]; ring

/-- **Yoshida factorization identity**: if two quadratic Hecke polynomials
$P_i(X) = X^2 - a_i X + d$ ($i = 1, 2$) share constant term $d = \ell^3 S$ and satisfy
$T = a_1 + a_2$ and $\ell R = (\ell^3 - \ell) S + a_1 a_2$, then
$Q_\ell(X) = P_1(X) P_2(X)$ over any commutative ring $A$. -/
theorem spinorHeckePoly_eq_mul_of_yoshida (ℓ T R S a₁ a₂ d : A)
    (hd : ℓ ^ 3 * S = d) (hT : T = a₁ + a₂) (hR : ℓ * R = (ℓ ^ 3 - ℓ) * S + a₁ * a₂) :
    spinorHeckePoly ℓ T R S =
      (X ^ 2 - C a₁ * X + C d) * (X ^ 2 - C a₂ * X + C d) := by
  have hc2 : ℓ * (R + (ℓ ^ 2 + 1) * S) = 2 * d + a₁ * a₂ := by
    calc ℓ * (R + (ℓ ^ 2 + 1) * S) = ℓ * R + (ℓ ^ 3 + ℓ) * S := by ring
      _ = 2 * (ℓ ^ 3 * S) + a₁ * a₂ := by rw [hR]; ring
      _ = 2 * d + a₁ * a₂ := by rw [hd]
  have hc1 : ℓ ^ 3 * T * S = (a₁ + a₂) * d := by
    calc ℓ ^ 3 * T * S = T * (ℓ ^ 3 * S) := by ring
      _ = (a₁ + a₂) * d := by rw [hT, hd]
  have hc0 : ℓ ^ 6 * S ^ 2 = d ^ 2 := by
    calc ℓ ^ 6 * S ^ 2 = (ℓ ^ 3 * S) ^ 2 := by ring
      _ = d ^ 2 := by rw [hd]
  rw [spinorHeckePoly_def, hc2, hc1, hc0, hT]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

end SpinorHeckePoly

/-! ### Yoshida Weights, Hodge–Tate Weights, and $p$-Ordinarity Valuations -/

section YoshidaWeights

/-- The Siegel modular weight $(k_1, k_2) = ((\kappa_1 + \kappa_2)/2, (\kappa_1 - \kappa_2)/2 + 2)$
associated to a Yoshida lift of elliptic modular forms of weights $\kappa_1 \ge \kappa_2 \ge 2$
with $\kappa_1 \equiv \kappa_2 \pmod 2$. -/
def yoshidaWeight (κ₁ κ₂ : ℕ) : ℕ × ℕ := ((κ₁ + κ₂) / 2, (κ₁ - κ₂) / 2 + 2)

theorem yoshidaWeight_def (κ₁ κ₂ : ℕ) :
    yoshidaWeight κ₁ κ₂ = ((κ₁ + κ₂) / 2, (κ₁ - κ₂) / 2 + 2) := (rfl)

@[simp]
theorem yoshidaWeight_fst (κ₁ κ₂ : ℕ) : (yoshidaWeight κ₁ κ₂).1 = (κ₁ + κ₂) / 2 := (rfl)

@[simp]
theorem yoshidaWeight_snd (κ₁ κ₂ : ℕ) : (yoshidaWeight κ₁ κ₂).2 = (κ₁ - κ₂) / 2 + 2 := (rfl)

/-- Strict inequality $k_1 > k_2$ for a Yoshida weight $(k_1, k_2)$ holds if and only if
$\kappa_2 > 2$ (assuming $\kappa_2 \le \kappa_1$ and $\kappa_1 \equiv \kappa_2 \pmod 2$). -/
theorem yoshidaWeight_fst_gt_snd_iff {κ₁ κ₂ : ℕ} (hle : κ₂ ≤ κ₁) (hpar : κ₁ ≡ κ₂ [MOD 2]) :
    (yoshidaWeight κ₁ κ₂).2 < (yoshidaWeight κ₁ κ₂).1 ↔ 2 < κ₂ := by
  simp only [yoshidaWeight_fst, yoshidaWeight_snd]
  have hmod : κ₁ % 2 = κ₂ % 2 := hpar
  omega

/-- Strict inequality $k_2 > 3$ for a Yoshida weight $(k_1, k_2)$ holds if and only if
$\kappa_1 \ge \kappa_2 + 4$ (assuming $\kappa_2 \le \kappa_1$ and
$\kappa_1 \equiv \kappa_2 \pmod 2$). -/
theorem yoshidaWeight_snd_gt_three_iff {κ₁ κ₂ : ℕ} (hle : κ₂ ≤ κ₁) (hpar : κ₁ ≡ κ₂ [MOD 2]) :
    3 < (yoshidaWeight κ₁ κ₂).2 ↔ κ₂ + 4 ≤ κ₁ := by
  simp only [yoshidaWeight_snd]
  have hmod : κ₁ % 2 = κ₂ % 2 := hpar
  omega

/-- **Hodge–Tate weight set identity for Yoshida lifts**: for $\kappa_1 \ge \kappa_2 \ge 2$ of the
same parity and $(k_1, k_2) = \mathrm{yoshidaWeight}(\kappa_1, \kappa_2)$, the four Siegel
Hodge–Tate weights $\{0, k_2 - 2, k_1 - 1, k_1 + k_2 - 3\}$ equal
$\{0, \kappa_1 - 1, (\kappa_1 - \kappa_2)/2, (\kappa_1 + \kappa_2)/2 - 1\}$. -/
theorem hodgeTateWeights_yoshidaWeight {κ₁ κ₂ : ℕ} (h₂ : 2 ≤ κ₂) (hle : κ₂ ≤ κ₁)
    (hpar : κ₁ ≡ κ₂ [MOD 2]) :
    ({0, (yoshidaWeight κ₁ κ₂).2 - 2, (yoshidaWeight κ₁ κ₂).1 - 1,
        (yoshidaWeight κ₁ κ₂).1 + (yoshidaWeight κ₁ κ₂).2 - 3} : Finset ℕ) =
      {0, κ₁ - 1, (κ₁ - κ₂) / 2, (κ₁ + κ₂) / 2 - 1} := by
  have hmod : κ₁ % 2 = κ₂ % 2 := hpar
  have h1 : (yoshidaWeight κ₁ κ₂).2 - 2 = (κ₁ - κ₂) / 2 := by simp only [yoshidaWeight_snd]; omega
  have h2 : (yoshidaWeight κ₁ κ₂).1 - 1 = (κ₁ + κ₂) / 2 - 1 := rfl
  have h3 : (yoshidaWeight κ₁ κ₂).1 + (yoshidaWeight κ₁ κ₂).2 - 3 = κ₁ - 1 := by
    simp only [yoshidaWeight_fst, yoshidaWeight_snd]; omega
  rw [h1, h2, h3]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Predicate asserting that the four Satake valuations $(v_0, v_1, v_2, v_3) \in \mathbb{Q}^4$
attain the $p$-ordinary values $(0, k_2 - 2, k_1 - 1, k_1 + k_2 - 3)$ for Siegel weight
$(k_1, k_2)$. -/
def IsGSp4OrdinaryValuations (k₁ k₂ : ℕ) (v₀ v₁ v₂ v₃ : ℚ) : Prop :=
  v₀ = 0 ∧ v₁ = (k₂ : ℚ) - 2 ∧ v₂ = (k₁ : ℚ) - 1 ∧ v₃ = (k₁ : ℚ) + k₂ - 3

@[simp]
theorem isGSp4OrdinaryValuations_iff (k₁ k₂ : ℕ) (v₀ v₁ v₂ v₃ : ℚ) :
    IsGSp4OrdinaryValuations k₁ k₂ v₀ v₁ v₂ v₃ ↔
      v₀ = 0 ∧ v₁ = (k₂ : ℚ) - 2 ∧ v₂ = (k₁ : ℚ) - 1 ∧ v₃ = (k₁ : ℚ) + k₂ - 3 :=
  Iff.rfl

/-- **$p$-Ordinarity Satake valuation equivalence for Yoshida lifts**: for regular Siegel weights
$k_1 \ge k_2 \ge 3$, set $c = (k_1 + k_2 - 3)/2$, $a_1 = c$, and $a_2 = (k_1 - k_2 + 1)/2$.
Under the Newton-above-Hodge inequalities $0 \le b_1 \le a_1$ and $0 \le b_2 \le a_2$, the
unordered set of four Satake valuations $\{c \pm b_1, c \pm b_2\}$ coincides with the ordinary
valuation set $\{0, k_2 - 2, k_1 - 1, k_1 + k_2 - 3\}$ if and only if both factors are ordinary
($b_1 = a_1$ and $b_2 = a_2$). -/
theorem yoshida_ordinary_valuations_iff {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (hk₂ : 3 ≤ k₂)
    {b₁ b₂ : ℚ}
    (hb₁₀ : 0 ≤ b₁) (hb₁ : b₁ ≤ ((k₁ : ℚ) + k₂ - 3) / 2)
    (hb₂₀ : 0 ≤ b₂) (hb₂ : b₂ ≤ ((k₁ : ℚ) - k₂ + 1) / 2) :
    let c : ℚ := ((k₁ : ℚ) + k₂ - 3) / 2
    ({b₁ + c, b₂ + c, -b₂ + c, -b₁ + c} : Finset ℚ) =
        {0, (k₂ : ℚ) - 2, (k₁ : ℚ) - 1, (k₁ : ℚ) + k₂ - 3} ↔
      b₁ = ((k₁ : ℚ) + k₂ - 3) / 2 ∧ b₂ = ((k₁ : ℚ) - k₂ + 1) / 2 := by
  intro c
  have hc_def : c = ((k₁ : ℚ) + k₂ - 3) / 2 := rfl
  have hk_q : (k₂ : ℚ) ≤ (k₁ : ℚ) := Nat.cast_le.mpr hk
  have hk₂_q : (3 : ℚ) ≤ (k₂ : ℚ) := by exact_mod_cast hk₂
  constructor
  · intro hset
    have h0mem : (0 : ℚ) ∈ ({b₁ + c, b₂ + c, -b₂ + c, -b₁ + c} : Finset ℚ) := by
      rw [hset]; simp
    have hk2mem : ((k₂ : ℚ) - 2) ∈ ({b₁ + c, b₂ + c, -b₂ + c, -b₁ + c} : Finset ℚ) := by
      rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem hk2mem
    have hb1_eq : b₁ = ((k₁ : ℚ) + k₂ - 3) / 2 := by
      rcases h0mem with h | h | h | h <;> linarith
    have hb2_eq : b₂ = ((k₁ : ℚ) - k₂ + 1) / 2 := by
      rcases hk2mem with h | h | h | h <;> linarith
    exact ⟨hb1_eq, hb2_eq⟩
  · rintro ⟨rfl, rfl⟩
    have e1 : ((k₁ : ℚ) + k₂ - 3) / 2 + c = (k₁ : ℚ) + k₂ - 3 := by rw [hc_def]; ring
    have e2 : ((k₁ : ℚ) - k₂ + 1) / 2 + c = (k₁ : ℚ) - 1 := by rw [hc_def]; ring
    have e3 : -(((k₁ : ℚ) - k₂ + 1) / 2) + c = (k₂ : ℚ) - 2 := by rw [hc_def]; ring
    have e4 : -(((k₁ : ℚ) + k₂ - 3) / 2) + c = 0 := by rw [hc_def]; ring
    rw [e1, e2, e3, e4]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **Strict valuation gap $> 1$ for regular $p$-ordinary weights**: whenever $k_1 > k_2 > 3$ and
$(v_0, v_1, v_2, v_3)$ satisfies `IsGSp4OrdinaryValuations k₁ k₂`, consecutive valuations differ by
strictly more than $1$. -/
theorem ordinary_valuation_gaps_gt_one {k₁ k₂ : ℕ} (hk : k₂ < k₁) (hk₂ : 3 < k₂)
    {v₀ v₁ v₂ v₃ : ℚ} (hord : IsGSp4OrdinaryValuations k₁ k₂ v₀ v₁ v₂ v₃) :
    1 < v₁ - v₀ ∧ 1 < v₂ - v₁ ∧ 1 < v₃ - v₂ := by
  rcases hord with ⟨rfl, rfl, rfl, rfl⟩
  have hk₂_q : (3 : ℚ) < (k₂ : ℚ) := by exact_mod_cast hk₂
  have h1 : (k₂ : ℚ) + 1 ≤ (k₁ : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hk
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Sharpness witness for `ordinary_valuation_gaps_gt_one` when $k_2 = 3$: the outer gaps collapse
to $1$ (not $> 1$). -/
theorem ordinary_valuation_gap_not_gt_one_at_k2_three :
    ∃ v₀ v₁ v₂ v₃ : ℚ, IsGSp4OrdinaryValuations 5 3 v₀ v₁ v₂ v₃ ∧
      v₁ - v₀ = 1 ∧ v₃ - v₂ = 1 :=
  ⟨0, 1, 4, 5, ⟨rfl, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Sharpness witness for `ordinary_valuation_gaps_gt_one` when $k_1 = k_2$: the middle gap
collapses to $1$ (not $> 1$). -/
theorem ordinary_valuation_gap_not_gt_one_at_k1_eq_k2 :
    ∃ v₀ v₁ v₂ v₃ : ℚ, IsGSp4OrdinaryValuations 4 4 v₀ v₁ v₂ v₃ ∧ v₂ - v₁ = 1 :=
  ⟨0, 2, 3, 5, ⟨rfl, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

end YoshidaWeights

/-! ### Nontriviality and Non-Vacuity Witnesses -/

section Witnesses

private def sympJ4 (R : Type*) [CommRing R] : GSp4 R :=
  ⟨⟨TauCeti.JFin 2 R, -TauCeti.JFin 2 R,
      by rw [Matrix.mul_neg, TauCeti.JFin_mul_self, neg_neg],
      by rw [Matrix.neg_mul, TauCeti.JFin_mul_self, neg_neg]⟩,
    ⟨1, by
      change TauCeti.JFin 2 R * TauCeti.JFin 2 R * (TauCeti.JFin 2 R)ᵀ = (1 : R) • TauCeti.JFin 2 R
      rw [TauCeti.JFin_mul_self, TauCeti.JFin_transpose]; simp⟩⟩

/-- Non-vacuity witness: `GSp4 ℚ` contains a non-identity element with similitude $2 \neq 1$, and
`GL (Fin 4) ℚ` also contains elements outside `GSp4 ℚ`. -/
theorem exists_mem_and_notMem_GSp4_rat :
    (∃ g : GSp4 ℚ, similitude g ≠ 1) ∧ (∃ g : GL (Fin 4) ℚ, g ∉ GSp4 ℚ) := by
  refine ⟨⟨diagTorus (1, 1, Units.mk0 2 (by norm_num)), ?_⟩, ?_⟩
  · rw [similitude_diagTorus]
    intro h; have hval := congrArg Units.val h; norm_num at hval
  · refine ⟨diag4Unit (Units.mk0 2 (by norm_num)) 1 1 1, ?_⟩
    rintro ⟨μ, hμ⟩
    have h20 := congrFun (congrFun hμ 2) 0
    have h31 := congrFun (congrFun hμ 3) 1
    simp [diag4Unit, diag4, Matrix.mul_apply, Fin.sum_univ_four, JFin_two_apply] at h20 h31
    linarith

/-- Non-vacuity witness for `borelSubgroup ℚ`: it contains the non-identity torus element
`diagTorus (2, 1, 1)` and excludes the symplectic form $J_4$. -/
theorem exists_mem_and_notMem_borelSubgroup_rat :
    (∃ g : GSp4 ℚ, g ≠ 1 ∧ g ∈ borelSubgroup ℚ) ∧ (∃ g : GSp4 ℚ, g ∉ borelSubgroup ℚ) := by
  constructor
  · refine ⟨diagTorus (Units.mk0 2 (by norm_num), 1, 1), ?_, diagTorus_mem_borelSubgroup _ _ _⟩
    intro h
    have h00 := congrFun (congrFun (congrArg (fun x : GSp4 ℚ ↦ x.1.val) h) 0) 0
    norm_num at h00
  · refine ⟨sympJ4 ℚ, fun hB ↦ ?_⟩
    have h20 : (TauCeti.JFin 2 ℚ) 2 0 = 0 := hB.2.1
    rw [JFin_two_apply] at h20; norm_num at h20

/-- Non-vacuity witness for `iwahoriSubgroup p`: for every prime $p$, the Iwahori subgroup contains
$1$ and excludes the symplectic form $J_4 \in \mathrm{GSp}_4(\mathbb{Z}_p)$. -/
theorem exists_mem_and_notMem_iwahoriSubgroup (p : ℕ) [Fact p.Prime] :
    (∃ g : GSp4 ℤ_[p], g ∈ iwahoriSubgroup p) ∧ (∃ g : GSp4 ℤ_[p], g ∉ iwahoriSubgroup p) := by
  refine ⟨⟨1, (iwahoriSubgroup p).one_mem⟩, ⟨sympJ4 ℤ_[p], fun hI ↦ ?_⟩⟩
  have h20 : (GSp4.map (PadicInt.toZMod (p := p)) (sympJ4 ℤ_[p])).1.val 2 0 = 0 := hI.2.1
  have hval : (GSp4.map (PadicInt.toZMod (p := p)) (sympJ4 ℤ_[p])).1.val 2 0 = (1 : ZMod p) := by
    simp [sympJ4, JFin_two_apply]
  rw [hval] at h20
  exact one_ne_zero h20

/-- Concrete integral witness of `spinorHeckePoly` and its Yoshida factorization over $\mathbb{Z}$:
at $\ell = 2$, $S = 1$, $a_1 = 3$, $a_2 = 4$, $d = 8$, $T = 7$, $R = 9$, one has
$Q_2(X) = (X^2 - 3 X + 8)(X^2 - 4 X + 8)$. -/
theorem spinorHeckePoly_yoshida_int_witness :
    spinorHeckePoly (2 : ℤ) 7 9 1 =
      (X ^ 2 - C (3 : ℤ) * X + C 8) * (X ^ 2 - C (4 : ℤ) * X + C 8) :=
  spinorHeckePoly_eq_mul_of_yoshida 2 7 9 1 3 4 8 (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity and non-tautology witness for `IsGSp4OrdinaryValuations` on $\mathbb{Q}$. -/
theorem exists_isGSp4OrdinaryValuations_and_not :
    (∃ v₀ v₁ v₂ v₃ : ℚ, IsGSp4OrdinaryValuations 5 4 v₀ v₁ v₂ v₃) ∧
      (∃ v₀ v₁ v₂ v₃ : ℚ, ¬ IsGSp4OrdinaryValuations 5 4 v₀ v₁ v₂ v₃) :=
  ⟨⟨0, 2, 4, 6, ⟨rfl, by norm_num, by norm_num, by norm_num⟩⟩, ⟨1, 2, 4, 6, by simp⟩⟩

end Witnesses

end SiegelGSp4
