module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.TensorProduct.Basic

import PaperLib.NumberTheory.ArithmeticHyperbolic.QuaternionTrace
import TauCeti.Algebra.Quaternion.BaseChange

/-!
# Trace Fields, Quaternion Subalgebras, and Real Ramification

This module develops the trace-field and quaternion-subalgebra formalism for subgroups of
$\mathrm{SL}(2, \mathbb{C})$ (Maclachlan--Reid, *The Arithmetic of Hyperbolic 3-Manifolds*,
Chapter 3):

1. **Trace fields and quaternion subalgebras**: for any subgroup
   $\Gamma \le \mathrm{SL}(2, \mathbb{C})$, we define its trace field
   $k_\Gamma = \mathbb{Q}(\mathrm{tr}\,\Gamma) \le \mathbb{C}$, its quaternion subalgebra
   $A_\Gamma = k_\Gamma[\Gamma] \le M_2(\mathbb{C})$, the algebraic irreducibility predicate
   `Subgroup.IsIrreducibleSL2` (holding for every non-elementary Kleinian group as well as
   irreducible finite subgroups of $\mathrm{SU}(2)$), and the real-place ramification predicate
   `Subgroup.IsRamifiedAt` stating
   $\mathbb{R} \otimes_{k_\Gamma, \sigma} A_\Gamma \cong_{\mathbb{R}} \mathbb{H}$.
2. **Hilbert-symbol presentation and real-place ramification criterion**: given $g, h \in \Gamma$
   with $\mathrm{tr}(g)^2 \ne 4$ and $\mathrm{tr}[g, h] \ne 2$, we construct the explicit
   Hilbert-symbol isomorphism
   $A_\Gamma \cong_{k_\Gamma} (\mathrm{tr}(g)^2 - 4,\, \mathrm{tr}[g, h] - 2)_{k_\Gamma}$
   directly via the trace-orthogonal quaternion basis and its trace-coordinate inverse, and deduce
   the real-place ramification criterion: $A_\Gamma$ is ramified at a real embedding
   $\sigma \colon k_\Gamma \to \mathbb{R}$ if and only if $\sigma(\mathrm{tr}(g)^2) < 4$ and
   $\sigma(\mathrm{tr}[g, h]) < 2$.
3. **Concrete witnesses**: we exhibit a finite irreducible subgroup ramified at its real place
   ($Q_8 \le \mathrm{SU}(2)$), a split irreducible subgroup ($\mathrm{SL}(2, \mathbb{R})$), a
   nontrivial reducible subgroup (the upper-triangular Borel subgroup
   `Subgroup.upperTriangularSL2`), and the trivial subgroup $\{I\}$.

## Main declarations

* `Subgroup.commutatorElement_mem`: closure of subgroups under commutators.
* `Subgroup.traceField`, `Subgroup.traceOfMem`, `Subgroup.quaternionSubalgebra`,
  `Subgroup.trace_mem_traceField`: trace field $k_\Gamma$ and quaternion subalgebra $A_\Gamma$ of
  $\Gamma \le \mathrm{SL}(2, \mathbb{C})$.
* `Subgroup.IsIrreducibleSL2`, `Subgroup.isIrreducibleSL2_def`,
  `Subgroup.isIrreducibleSL2_of_trace_ne`, `Subgroup.IsRamifiedAt`, `Subgroup.isRamifiedAt_def`:
  algebraic irreducibility and real-place ramification predicates.
* `Subgroup.quaternionSubalgebraAlgEquiv`, `Subgroup.quaternionSubalgebraAlgEquiv_symm_coe`,
  `Subgroup.quaternionSubalgebraAlgEquiv_apply_re_coe`,
  `Subgroup.quaternionSubalgebraAlgEquiv_apply_imI_coe`,
  `Subgroup.quaternionSubalgebraAlgEquiv_apply_imJ_coe`,
  `Subgroup.quaternionSubalgebraAlgEquiv_apply_imK_coe`: explicit Hilbert-symbol isomorphism
  $A_\Gamma \cong_{k_\Gamma} (\mathrm{tr}(g)^2 - 4,\, \mathrm{tr}[g, h] - 2)_{k_\Gamma}$ and its
  forward and inverse coordinate formulas.
* `Subgroup.isRamifiedAt_iff`: real-place ramification criterion
  `Γ.IsRamifiedAt σ ↔ σ (traceOfMem hg ^ 2) < 4 ∧ σ (traceOfMem (commutatorElement_mem hg hh)) < 2`.
* `Subgroup.quaternionGroupSL2`, `Subgroup.quaternionGroupSL2_isIrreducibleSL2`,
  `Subgroup.quaternionGroupSL2_isRamifiedAt`, `Subgroup.realSL2`,
  `Subgroup.realSL2_isIrreducibleSL2`, `Subgroup.realSL2_not_isRamifiedAt`,
  `Subgroup.upperTriangularSL2`, `Subgroup.upperTriangularSL2_ne_bot`,
  `Subgroup.upperTriangularSL2_not_isIrreducibleSL2`, `Subgroup.bot_not_isIrreducibleSL2`:
  positive and negative witnesses.
-/

public section

open scoped Matrix Quaternion TensorProduct commutatorElement

/-- Entrywise constructor for $2 \times 2$ complex matrices. -/
private def mat2C (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp]
private theorem mat2C_zero_zero (a b c d : ℂ) : mat2C a b c d 0 0 = a := rfl

@[simp]
private theorem mat2C_zero_one (a b c d : ℂ) : mat2C a b c d 0 1 = b := rfl

@[simp]
private theorem mat2C_one_zero (a b c d : ℂ) : mat2C a b c d 1 0 = c := rfl

@[simp]
private theorem mat2C_one_one (a b c d : ℂ) : mat2C a b c d 1 1 = d := rfl

namespace Subgroup

/-! ### 1. Trace fields, quaternion subalgebras, and real-place ramification -/

/-- The commutator `⁅g, h⁆` of two elements of a subgroup belongs to the subgroup. -/
@[simp]
theorem commutatorElement_mem {G : Type*} [Group G] {H : Subgroup G} {g h : G}
    (hg : g ∈ H) (hh : h ∈ H) : ⁅g, h⁆ ∈ H := by
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)) (H.inv_mem hh)

/-- The trace field $k_\Gamma = \mathbb{Q}(\mathrm{tr}\,\Gamma) \le \mathbb{C}$ of a subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{C})$. -/
noncomputable def traceField (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Subfield ℂ :=
  Subfield.closure {z : ℂ | ∃ γ ∈ Γ, Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℂ) = z}

/-- Definitional unfolding of `Subgroup.traceField`. -/
theorem traceField_def (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) :
    Γ.traceField =
      Subfield.closure {z : ℂ | ∃ γ ∈ Γ, Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℂ) = z} := by
  rfl

/-- The trace of an element $\gamma \in \Gamma$ viewed as an element of `Γ.traceField`. -/
noncomputable def traceOfMem {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hγ : γ ∈ Γ) : Γ.traceField :=
  ⟨Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℂ), Subfield.subset_closure ⟨γ, hγ, rfl⟩⟩

/-- Coercion of `Subgroup.traceOfMem` back to $\mathbb{C}$ is the matrix trace. -/
@[simp, grind =]
theorem traceOfMem_coe {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hγ : γ ∈ Γ) :
    (traceOfMem hγ : ℂ) = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

/-- The quaternion subalgebra $A_\Gamma = k_\Gamma[\Gamma] \le M_2(\mathbb{C})$ generated by
$\Gamma$ over its trace field $k_\Gamma$. -/
noncomputable def quaternionSubalgebra (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) :
    Subalgebra Γ.traceField (Matrix (Fin 2) (Fin 2) ℂ) :=
  Algebra.adjoin Γ.traceField {(γ : Matrix (Fin 2) (Fin 2) ℂ) | γ ∈ Γ}

/-- Definitional unfolding of `Subgroup.quaternionSubalgebra`. -/
theorem quaternionSubalgebra_def (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) :
    Γ.quaternionSubalgebra =
      Algebra.adjoin Γ.traceField {(γ : Matrix (Fin 2) (Fin 2) ℂ) | γ ∈ Γ} := by
  rfl

/-- Every element of the quaternion subalgebra $A_\Gamma$ has trace in the trace field
$k_\Gamma$. -/
theorem trace_mem_traceField (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (x : Γ.quaternionSubalgebra) :
    Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ) ∈ Γ.traceField := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ → Prop :=
    fun y ↦ ∀ γ ∈ Γ, Matrix.trace (y * (γ : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Γ.traceField
  suffices h : ∀ y, Q y → Q ((x : Matrix (Fin 2) (Fin 2) ℂ) * y) by
    have hQ1 : Q 1 := fun γ hγ ↦ by
      rw [one_mul]
      exact Subfield.subset_closure ⟨γ, hγ, rfl⟩
    simpa using h 1 hQ1 1 Γ.one_mem
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ x.2
  · rintro z ⟨γ₀, hγ₀, rfl⟩ y hy γ hγ
    have hcomm :
        Matrix.trace ((γ₀ : Matrix (Fin 2) (Fin 2) ℂ) * y * (γ : Matrix (Fin 2) (Fin 2) ℂ)) =
          Matrix.trace (y * (↑(γ * γ₀) : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← mul_assoc,
        Matrix.trace_mul_comm]
    rw [hcomm]
    exact hy (γ * γ₀) (Γ.mul_mem hγ hγ₀)
  · intro c y hy γ hγ
    have hsmul :
        algebraMap Γ.traceField (Matrix (Fin 2) (Fin 2) ℂ) c * y *
          (γ : Matrix (Fin 2) (Fin 2) ℂ) =
        (c : ℂ) • (y * (γ : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
      rfl
    rw [hsmul, Matrix.trace_smul, smul_eq_mul]
    exact Γ.traceField.mul_mem c.2 (hy γ hγ)
  · intro z₁ z₂ _ _ hz₁ hz₂ y hy γ hγ
    rw [add_mul, add_mul, Matrix.trace_add]
    exact Γ.traceField.add_mem (hz₁ y hy γ hγ) (hz₂ y hy γ hγ)
  · intro z₁ z₂ _ _ hz₁ hz₂ y hy
    change Q ((z₁ * z₂) * y)
    rw [mul_assoc]
    exact hz₁ (z₂ * y) (hz₂ y hy)

/-- A subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{C})$ is *algebraically irreducible* on
$\mathbb{C}^2$ if it contains elements $g, h \in \Gamma$ with $\mathrm{tr}[g, h] \ne 2$ and
$\mathrm{tr}(g)^2 \ne 4$. This condition holds for every non-elementary Kleinian group as well as
for irreducible finite subgroups of $\mathrm{SU}(2)$ (such as $Q_8$), and ensures that $A_\Gamma$
is a quaternion algebra over $k_\Gamma$. -/
def IsIrreducibleSL2 (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ∃ g ∈ Γ, ∃ h ∈ Γ,
    Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) ≠ 2 ∧
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 ≠ 4

/-- Definitional unfolding of `Subgroup.IsIrreducibleSL2`. -/
theorem isIrreducibleSL2_def (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) :
    Γ.IsIrreducibleSL2 ↔
      ∃ g ∈ Γ, ∃ h ∈ Γ,
        Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) ≠ 2 ∧
        Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 ≠ 4 := by
  rfl

/-- Any pair $g, h \in \Gamma$ with $\mathrm{tr}[g, h] \ne 2$ and $\mathrm{tr}(g)^2 \ne 4$ in
`Γ.traceField` witnesses `Γ.IsIrreducibleSL2`. -/
theorem isIrreducibleSL2_of_trace_ne
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (htr_comm : traceOfMem (commutatorElement_mem hg hh) ≠ 2)
    (htr_sq : traceOfMem hg ^ 2 ≠ 4) :
    Γ.IsIrreducibleSL2 :=
  ⟨g, hg, h, hh,
    fun h1 ↦ htr_comm (Subtype.ext h1),
    fun h2 ↦ htr_sq (Subtype.ext (by push_cast; exact h2))⟩

/-- The quaternion subalgebra $A_\Gamma$ is *ramified* at a real embedding
$\sigma \colon k_\Gamma \to \mathbb{R}$ if $\mathbb{R} \otimes_{k_\Gamma, \sigma} A_\Gamma$ is
$\mathbb{R}$-isomorphic to Hamilton's quaternions $\mathbb{H}$. -/
def IsRamifiedAt (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (σ : Γ.traceField →+* ℝ) : Prop :=
  let _ : Algebra Γ.traceField ℝ := σ.toAlgebra
  Nonempty ((ℝ ⊗[Γ.traceField] Γ.quaternionSubalgebra) ≃ₐ[ℝ] ℍ[ℝ])

/-- Definitional unfolding of `Subgroup.IsRamifiedAt`. -/
theorem isRamifiedAt_def (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (σ : Γ.traceField →+* ℝ) :
    Γ.IsRamifiedAt σ ↔
      let _ : Algebra Γ.traceField ℝ := σ.toAlgebra
      Nonempty ((ℝ ⊗[Γ.traceField] Γ.quaternionSubalgebra) ≃ₐ[ℝ] ℍ[ℝ]) := by
  rfl

/-! ### 2. Quaternion basis and Hilbert-symbol presentation of $A_\Gamma$ -/

/-- Cayley--Hamilton identity for arbitrary $2 \times 2$ complex matrices. -/
private lemma cayley_hamilton_mat2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ^ 2 - Matrix.trace A • A + Matrix.det A • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp only [sq, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    ring

/-- The first traceless quaternion generator $I_0 = 2 g - \mathrm{tr}(g) I_2$. -/
private def quatI₀ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • 1

/-- The second traceless quaternion generator $J_0 = g h - h g$. -/
private def quatJ₀ (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) -
    (h : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)

/-- The third traceless quaternion generator $K_0 = I_0 J_0$. -/
private def quatK₀ (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  quatI₀ g * quatJ₀ g h

private lemma quatI₀_mem {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) :
    quatI₀ g ∈ Γ.quaternionSubalgebra := by
  have hg_mem : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Γ.quaternionSubalgebra :=
    Algebra.subset_adjoin ⟨g, hg, rfl⟩
  have h2g : (2 : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Γ.quaternionSubalgebra := by
    rw [two_smul]
    exact Γ.quaternionSubalgebra.add_mem hg_mem hg_mem
  have htr_mem :
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Γ.quaternionSubalgebra := by
    have heq :
        Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          algebraMap Γ.traceField (Matrix (Fin 2) (Fin 2) ℂ) (traceOfMem hg) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [heq]
    exact Γ.quaternionSubalgebra.algebraMap_mem _
  exact Γ.quaternionSubalgebra.sub_mem h2g htr_mem

private lemma quatJ₀_mem {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ) :
    quatJ₀ g h ∈ Γ.quaternionSubalgebra := by
  have hg_mem : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Γ.quaternionSubalgebra :=
    Algebra.subset_adjoin ⟨g, hg, rfl⟩
  have hh_mem : (h : Matrix (Fin 2) (Fin 2) ℂ) ∈ Γ.quaternionSubalgebra :=
    Algebra.subset_adjoin ⟨h, hh, rfl⟩
  exact Γ.quaternionSubalgebra.sub_mem
    (Γ.quaternionSubalgebra.mul_mem hg_mem hh_mem)
    (Γ.quaternionSubalgebra.mul_mem hh_mem hg_mem)

private lemma quatK₀_mem {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ) :
    quatK₀ g h ∈ Γ.quaternionSubalgebra :=
  Γ.quaternionSubalgebra.mul_mem (quatI₀_mem hg) (quatJ₀_mem hg hh)

private lemma trace_quatI₀ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.trace (quatI₀ g) = 0 := by
  simp only [quatI₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul]
  ring

private lemma trace_quatJ₀ (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.trace (quatJ₀ g h) = 0 := by
  simp only [quatJ₀, Matrix.trace_sub,
    Matrix.trace_mul_comm (g : Matrix (Fin 2) (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ), sub_self]

private lemma quatJ₀_mul_quatI₀ (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    quatJ₀ g h * quatI₀ g = -quatK₀ g h := by
  have hij : quatI₀ g * quatJ₀ g h = -(quatJ₀ g h * quatI₀ g) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp only [quatI₀, quatJ₀, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.trace_fin_two, Matrix.one_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one,
        mul_zero, sub_zero] <;>
      ring
  change quatJ₀ g h * quatI₀ g = -(quatI₀ g * quatJ₀ g h)
  rw [hij, neg_neg]

private lemma trace_quatK₀ (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.trace (quatK₀ g h) = 0 := by
  have h1 : Matrix.trace (quatK₀ g h) = -Matrix.trace (quatK₀ g h) := by
    calc Matrix.trace (quatK₀ g h) = Matrix.trace (quatI₀ g * quatJ₀ g h) := rfl
      _ = Matrix.trace (quatJ₀ g h * quatI₀ g) := Matrix.trace_mul_comm _ _
      _ = -Matrix.trace (quatK₀ g h) := by rw [quatJ₀_mul_quatI₀, Matrix.trace_neg]
  linear_combination h1 / 2

private lemma quatI₀_mul_self (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    quatI₀ g * quatI₀ g =
      (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdet : Matrix.det (quatI₀ g) = -(Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4) := by
    have hgd : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
      have h := g.prop
      rw [Matrix.det_fin_two] at h
      exact h
    simp only [quatI₀, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      smul_eq_mul, mul_one, mul_zero, sub_zero]
    linear_combination 4 * hgd
  have hch := cayley_hamilton_mat2 (quatI₀ g)
  rw [sq, trace_quatI₀, zero_smul, sub_zero, hdet, neg_smul] at hch
  exact eq_of_sub_eq_zero hch

private lemma quatJ₀_mul_self (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    quatJ₀ g h * quatJ₀ g h =
      (Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdet : Matrix.det (quatJ₀ g h) =
      -(Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2) := by
    let u : Matrix.SpecialLinearGroup (Fin 2) ℂ := g⁻¹ * h⁻¹
    have h1 : quatJ₀ g h * (u : Matrix (Fin 2) (Fin 2) ℂ) =
        (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 1 := by
      have hgh : (g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) *
          (u : Matrix (Fin 2) (Fin 2) ℂ) = (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) := by
        change (↑(g * h * (g⁻¹ * h⁻¹)) : Matrix (Fin 2) (Fin 2) ℂ) = ↑⁅g, h⁆
        rw [commutatorElement_def, mul_assoc (g * h)]
      have hhg : (h : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) *
          (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        have : h * g * u = 1 := by simp [u, mul_assoc]
        change (↑(h * g * u) : Matrix (Fin 2) (Fin 2) ℂ) = 1
        rw [this]
        rfl
      rw [show quatJ₀ g h = (g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) -
        (h : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) from rfl, sub_mul, hgh, hhg]
    have h2 : Matrix.det (quatJ₀ g h * (u : Matrix (Fin 2) (Fin 2) ℂ)) =
        Matrix.det (quatJ₀ g h) := by
      rw [Matrix.det_mul, u.prop, mul_one]
    rw [← h2, h1, Matrix.SpecialLinearGroup.det_sub_one_eq_two_sub_trace]
    ring
  have hch := cayley_hamilton_mat2 (quatJ₀ g h)
  rw [sq, trace_quatJ₀, zero_smul, sub_zero, hdet, neg_smul] at hch
  exact eq_of_sub_eq_zero hch

/-- Quaternion basis $(I_0, J_0, K_0)$ inside `Γ.quaternionSubalgebra`. -/
private noncomputable def quatBasis
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ) :
    QuaternionAlgebra.Basis Γ.quaternionSubalgebra
      (traceOfMem hg ^ 2 - 4) 0 (traceOfMem (commutatorElement_mem hg hh) - 2) where
  i := ⟨quatI₀ g, quatI₀_mem hg⟩
  j := ⟨quatJ₀ g h, quatJ₀_mem hg hh⟩
  k := ⟨quatK₀ g h, quatK₀_mem hg hh⟩
  i_mul_i := Subtype.ext (by
    change quatI₀ g * quatI₀ g =
      (((traceOfMem hg ^ 2 - 4 : Γ.traceField) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (0 : ℂ) • quatI₀ g
    rw [zero_smul, add_zero, quatI₀_mul_self]
    rfl)
  j_mul_j := Subtype.ext (by
    change quatJ₀ g h * quatJ₀ g h =
      (((traceOfMem (commutatorElement_mem hg hh) - 2 : Γ.traceField) : ℂ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [quatJ₀_mul_self]
    rfl)
  i_mul_j := Subtype.ext rfl
  j_mul_i := Subtype.ext (by
    change quatJ₀ g h * quatI₀ g = (0 : ℂ) • quatJ₀ g h - quatK₀ g h
    rw [zero_smul, zero_sub, quatJ₀_mul_quatI₀])

/-- The $\mathbb{C}$-linear coordinate map sending $(v_0, v_1, v_2, v_3)$ to
$v_0 I_2 + v_1 I_0 + v_2 J_0 + v_3 K_0$. -/
private def quatCoordMap (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (ℂ × ℂ × ℂ × ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v :=
    v.1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + v.2.1 • quatI₀ g +
      v.2.2.1 • quatJ₀ g h + v.2.2.2 • quatK₀ g h
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' c v := by simp [smul_add, smul_smul]

/-- Trace-orthogonality coordinate extraction inverse to `quatCoordMap`. -/
private noncomputable def quatCoordInv (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ × ℂ × ℂ × ℂ :=
  let a : ℂ := Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4
  let b : ℂ := Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2
  (Matrix.trace X / 2,
   Matrix.trace (X * quatI₀ g) / (2 * a),
   Matrix.trace (X * quatJ₀ g h) / (2 * b),
   Matrix.trace (X * quatK₀ g h) / (-2 * a * b))

private lemma quatCoordInv_leftInverse {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (ha : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4 ≠ 0)
    (hb : Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2 ≠ 0)
    (v : ℂ × ℂ × ℂ × ℂ) :
    quatCoordInv g h (quatCoordMap g h v) = v := by
  set a : ℂ := Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4
  set b : ℂ := Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2
  have hI₀_sq : quatI₀ g * quatI₀ g = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) := quatI₀_mul_self g
  have hJ₀_sq : quatJ₀ g h * quatJ₀ g h = b • (1 : Matrix (Fin 2) (Fin 2) ℂ) := quatJ₀_mul_self g h
  have hJI : quatJ₀ g h * quatI₀ g = -quatK₀ g h := quatJ₀_mul_quatI₀ g h
  have hIK : quatI₀ g * quatK₀ g h = a • quatJ₀ g h := by
    change quatI₀ g * (quatI₀ g * quatJ₀ g h) = a • quatJ₀ g h
    rw [← mul_assoc, hI₀_sq, smul_mul_assoc, one_mul]
  have hKI : quatK₀ g h * quatI₀ g = -(a • quatJ₀ g h) := by
    change (quatI₀ g * quatJ₀ g h) * quatI₀ g = -(a • quatJ₀ g h)
    rw [mul_assoc, hJI, mul_neg, hIK]
  have hKJ : quatK₀ g h * quatJ₀ g h = b • quatI₀ g := by
    change (quatI₀ g * quatJ₀ g h) * quatJ₀ g h = b • quatI₀ g
    rw [mul_assoc, hJ₀_sq, mul_smul_comm, mul_one]
  have hJK : quatJ₀ g h * quatK₀ g h = -(b • quatI₀ g) := by
    change quatJ₀ g h * (quatI₀ g * quatJ₀ g h) = -(b • quatI₀ g)
    rw [← mul_assoc, hJI, neg_mul, hKJ]
  have hKK : quatK₀ g h * quatK₀ g h = -((a * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    change (quatI₀ g * quatJ₀ g h) * quatK₀ g h = -((a * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [mul_assoc, hJK, mul_neg, mul_smul_comm, hI₀_sq, smul_smul, mul_comm b a]
  have htr_1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by simp
  have h1 : Matrix.trace (quatCoordMap g h v) / 2 = v.1 := by
    simp [quatCoordMap, htr_1, trace_quatI₀, trace_quatJ₀, trace_quatK₀]
  have h2 : Matrix.trace (quatCoordMap g h v * quatI₀ g) / (2 * a) = v.2.1 := by
    have hm : quatCoordMap g h v * quatI₀ g =
        v.1 • quatI₀ g + (v.2.1 * a) • 1 - v.2.2.1 • quatK₀ g h -
          (v.2.2.2 * a) • quatJ₀ g h := by
      simp only [quatCoordMap, LinearMap.coe_mk, AddHom.coe_mk, add_mul, smul_mul_assoc, one_mul,
        hI₀_sq, hJI, hKI, smul_neg, smul_smul]
      abel
    rw [hm, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr_1, trace_quatI₀, trace_quatJ₀,
      trace_quatK₀]
    simp only [smul_eq_mul, mul_zero, zero_add, sub_zero]
    field_simp [ha]
  have h3 : Matrix.trace (quatCoordMap g h v * quatJ₀ g h) / (2 * b) = v.2.2.1 := by
    have hm : quatCoordMap g h v * quatJ₀ g h =
        v.1 • quatJ₀ g h + v.2.1 • quatK₀ g h + (v.2.2.1 * b) • 1 +
          (v.2.2.2 * b) • quatI₀ g := by
      simp only [quatCoordMap, LinearMap.coe_mk, AddHom.coe_mk, add_mul, smul_mul_assoc, one_mul,
        hJ₀_sq, show quatI₀ g * quatJ₀ g h = quatK₀ g h from rfl, hKJ, smul_smul]
    rw [hm, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr_1, trace_quatI₀, trace_quatJ₀,
      trace_quatK₀]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
    field_simp [hb]
  have h4 : Matrix.trace (quatCoordMap g h v * quatK₀ g h) / (-2 * a * b) = v.2.2.2 := by
    have hm : quatCoordMap g h v * quatK₀ g h =
        v.1 • quatK₀ g h + (v.2.1 * a) • quatJ₀ g h - (v.2.2.1 * b) • quatI₀ g -
          (v.2.2.2 * (a * b)) • 1 := by
      simp only [quatCoordMap, LinearMap.coe_mk, AddHom.coe_mk, add_mul, smul_mul_assoc, one_mul,
        hIK, hJK, hKK, smul_neg, smul_smul]
      abel
    rw [hm, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr_1, trace_quatI₀, trace_quatJ₀,
      trace_quatK₀]
    simp only [smul_eq_mul, mul_zero, add_zero, sub_self, zero_sub]
    field_simp [ha, hb]
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

private lemma quatCoordMap_rightInverse {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (ha : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4 ≠ 0)
    (hb : Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2 ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    quatCoordMap g h (quatCoordInv g h X) = X := by
  have hlinv := quatCoordInv_leftInverse ha hb
  have hinj : Function.Injective (quatCoordMap g h) := Function.LeftInverse.injective hlinv
  have hfin : Module.finrank ℂ (ℂ × ℂ × ℂ × ℂ) = Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [Module.finrank_matrix]
  have hsurj : Function.Surjective (quatCoordMap g h) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨v, rfl⟩ := hsurj X
  rw [hlinv v]

/-- **Hilbert-symbol presentation of the quaternion algebra of a subgroup of
$\mathrm{SL}(2, \mathbb{C})$**: for any $g, h \in \Gamma$ with $\mathrm{tr}[g, h] \ne 2$ and
$\mathrm{tr}(g)^2 \ne 4$, the quaternion subalgebra $A_\Gamma$ is explicitly $k_\Gamma$-isomorphic
to $(\mathrm{tr}(g)^2 - 4,\, \mathrm{tr}[g, h] - 2)_{k_\Gamma}$, with forward map given by the
trace-orthogonality coordinates and inverse sending $(1, i, j, k)$ to $(I_2, I_0, J_0, K_0)$. -/
noncomputable def quaternionSubalgebraAlgEquiv
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (htr_comm : traceOfMem (commutatorElement_mem hg hh) ≠ 2)
    (htr_sq : traceOfMem hg ^ 2 ≠ 4) :
    Γ.quaternionSubalgebra ≃ₐ[Γ.traceField]
      ℍ[Γ.traceField,traceOfMem hg ^ 2 - 4,traceOfMem (commutatorElement_mem hg hh) - 2] :=
  let α : Γ.traceField := traceOfMem hg ^ 2 - 4
  let β : Γ.traceField := traceOfMem (commutatorElement_mem hg hh) - 2
  let φ : ℍ[Γ.traceField,α,β] →ₐ[Γ.traceField] Γ.quaternionSubalgebra :=
    (quatBasis Γ hg hh).liftHom
  let trK (x : Γ.quaternionSubalgebra) : Γ.traceField :=
    ⟨Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ), trace_mem_traceField Γ x⟩
  let ψ (x : Γ.quaternionSubalgebra) : ℍ[Γ.traceField,α,β] :=
    ⟨trK x / 2,
     trK ⟨(x : Matrix (Fin 2) (Fin 2) ℂ) * quatI₀ g,
       Γ.quaternionSubalgebra.mul_mem x.2 (quatI₀_mem hg)⟩ / (2 * α),
     trK ⟨(x : Matrix (Fin 2) (Fin 2) ℂ) * quatJ₀ g h,
       Γ.quaternionSubalgebra.mul_mem x.2 (quatJ₀_mem hg hh)⟩ / (2 * β),
     trK ⟨(x : Matrix (Fin 2) (Fin 2) ℂ) * quatK₀ g h,
       Γ.quaternionSubalgebra.mul_mem x.2 (quatK₀_mem hg hh)⟩ / (-2 * α * β)⟩
  have hα_coe : (α : ℂ) = Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4 := by
    have h4 : ((4 : Γ.traceField) : ℂ) = 4 := rfl
    simp only [α, Subfield.coe_sub, SubmonoidClass.coe_pow, traceOfMem_coe, h4]
  have hβ_coe : (β : ℂ) = Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2 := by
    have h2 : ((2 : Γ.traceField) : ℂ) = 2 := rfl
    simp only [β, Subfield.coe_sub, traceOfMem_coe, h2]
  have ha : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4 ≠ 0 := by
    rw [← hα_coe]
    exact fun h0 ↦ sub_ne_zero.mpr htr_sq (Subtype.ext h0)
  have hb : Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2 ≠ 0 := by
    rw [← hβ_coe]
    exact fun h0 ↦ sub_ne_zero.mpr htr_comm (Subtype.ext h0)
  have hφ_val : ∀ q : ℍ[Γ.traceField,α,β],
      (φ q : Matrix (Fin 2) (Fin 2) ℂ) = quatCoordMap g h (q.re, q.imI, q.imJ, q.imK) := by
    intro q
    change (((quatBasis Γ hg hh).liftHom q : Γ.quaternionSubalgebra) :
      Matrix (Fin 2) (Fin 2) ℂ) = _
    simp only [QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift,
      Subalgebra.coe_add, Subalgebra.coe_algebraMap, Subalgebra.coe_smul, quatBasis,
      quatCoordMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hψ_coe : ∀ x : Γ.quaternionSubalgebra,
      (((ψ x).re : ℂ), ((ψ x).imI : ℂ), ((ψ x).imJ : ℂ), ((ψ x).imK : ℂ)) =
        quatCoordInv g h (x : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro x
    have h2 : ((2 : Γ.traceField) : ℂ) = 2 := rfl
    simp [ψ, quatCoordInv, trK, h2, hα_coe, hβ_coe]
  AlgEquiv.symm
    { φ with
      invFun := ψ
      left_inv := fun q ↦ by
        have h := hψ_coe (φ q)
        rw [hφ_val q, quatCoordInv_leftInverse ha hb] at h
        simp only [Prod.mk.injEq] at h
        exact QuaternionAlgebra.ext (Subtype.ext h.1) (Subtype.ext h.2.1)
          (Subtype.ext h.2.2.1) (Subtype.ext h.2.2.2)
      right_inv := fun x ↦ by
        apply Subtype.ext
        change (φ (ψ x) : Matrix (Fin 2) (Fin 2) ℂ) = (x : Matrix (Fin 2) (Fin 2) ℂ)
        rw [hφ_val (ψ x), hψ_coe x, quatCoordMap_rightInverse ha hb] }

/-- Matrix formula for the inverse of `Subgroup.quaternionSubalgebraAlgEquiv`. -/
@[simp, grind =]
theorem quaternionSubalgebraAlgEquiv_symm_coe
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (htr_comm : traceOfMem (commutatorElement_mem hg hh) ≠ 2)
    (htr_sq : traceOfMem hg ^ 2 ≠ 4)
    (q : ℍ[Γ.traceField,traceOfMem hg ^ 2 - 4,traceOfMem (commutatorElement_mem hg hh) - 2]) :
    (((quaternionSubalgebraAlgEquiv Γ hg hh htr_comm htr_sq).symm q : Γ.quaternionSubalgebra) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      (q.re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (q.imI : ℂ) • ((2 : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • 1) +
        (q.imJ : ℂ) • ((g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) -
          (h : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)) +
        (q.imK : ℂ) • (((2 : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • 1) *
          ((g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) -
            (h : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ))) := by
  change (((quatBasis Γ hg hh).liftHom q : Γ.quaternionSubalgebra) :
    Matrix (Fin 2) (Fin 2) ℂ) = _
  simp only [QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift,
    Subalgebra.coe_add, Subalgebra.coe_algebraMap, Subalgebra.coe_smul, quatBasis,
    quatI₀, quatJ₀, quatK₀]
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- Real-part coordinate of `Subgroup.quaternionSubalgebraAlgEquiv`. -/
@[simp, grind =]
theorem quaternionSubalgebraAlgEquiv_apply_re_coe
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (htr_comm : traceOfMem (commutatorElement_mem hg hh) ≠ 2)
    (htr_sq : traceOfMem hg ^ 2 ≠ 4) (x : Γ.quaternionSubalgebra) :
    (((quaternionSubalgebraAlgEquiv Γ hg hh htr_comm htr_sq x).re : Γ.traceField) : ℂ) =
      Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ) / 2 := by
  have h2 : ((2 : Γ.traceField) : ℂ) = 2 := rfl
  change (((⟨Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ),
    trace_mem_traceField Γ x⟩ / 2 : Γ.traceField) : ℂ)) = _
  rw [Subfield.coe_div, h2]

/-- $i$-coordinate of `Subgroup.quaternionSubalgebraAlgEquiv`. -/
@[simp, grind =]
theorem quaternionSubalgebraAlgEquiv_apply_imI_coe
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (htr_comm : traceOfMem (commutatorElement_mem hg hh) ≠ 2)
    (htr_sq : traceOfMem hg ^ 2 ≠ 4) (x : Γ.quaternionSubalgebra) :
    (((quaternionSubalgebraAlgEquiv Γ hg hh htr_comm htr_sq x).imI : Γ.traceField) : ℂ) =
      Matrix.trace ((x : Matrix (Fin 2) (Fin 2) ℂ) *
        ((2 : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • 1)) /
        (2 * (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4)) := by
  have h2 : ((2 : Γ.traceField) : ℂ) = 2 := rfl
  have h4 : ((4 : Γ.traceField) : ℂ) = 4 := rfl
  change (((⟨Matrix.trace ((x : Matrix (Fin 2) (Fin 2) ℂ) * quatI₀ g), _⟩ /
    (2 * (traceOfMem hg ^ 2 - 4)) : Γ.traceField) : ℂ)) = _
  simp only [Subfield.coe_div, Subfield.coe_mul, Subfield.coe_sub, SubmonoidClass.coe_pow,
    traceOfMem_coe, h2, h4, quatI₀]

/-- $j$-coordinate of `Subgroup.quaternionSubalgebraAlgEquiv`. -/
@[simp, grind =]
theorem quaternionSubalgebraAlgEquiv_apply_imJ_coe
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (htr_comm : traceOfMem (commutatorElement_mem hg hh) ≠ 2)
    (htr_sq : traceOfMem hg ^ 2 ≠ 4) (x : Γ.quaternionSubalgebra) :
    (((quaternionSubalgebraAlgEquiv Γ hg hh htr_comm htr_sq x).imJ : Γ.traceField) : ℂ) =
      Matrix.trace ((x : Matrix (Fin 2) (Fin 2) ℂ) *
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) -
          (h : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ))) /
        (2 * (Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2)) := by
  have h2 : ((2 : Γ.traceField) : ℂ) = 2 := rfl
  change (((⟨Matrix.trace ((x : Matrix (Fin 2) (Fin 2) ℂ) * quatJ₀ g h), _⟩ /
    (2 * (traceOfMem (commutatorElement_mem hg hh) - 2)) : Γ.traceField) : ℂ)) = _
  simp only [Subfield.coe_div, Subfield.coe_mul, Subfield.coe_sub, traceOfMem_coe, h2, quatJ₀]

/-- $k$-coordinate of `Subgroup.quaternionSubalgebraAlgEquiv`. -/
@[simp, grind =]
theorem quaternionSubalgebraAlgEquiv_apply_imK_coe
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (htr_comm : traceOfMem (commutatorElement_mem hg hh) ≠ 2)
    (htr_sq : traceOfMem hg ^ 2 ≠ 4) (x : Γ.quaternionSubalgebra) :
    (((quaternionSubalgebraAlgEquiv Γ hg hh htr_comm htr_sq x).imK : Γ.traceField) : ℂ) =
      Matrix.trace ((x : Matrix (Fin 2) (Fin 2) ℂ) *
        (((2 : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • 1) *
          ((g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) -
            (h : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)))) /
        (-2 * (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 - 4) *
          (Matrix.trace (↑⁅g, h⁆ : Matrix (Fin 2) (Fin 2) ℂ) - 2)) := by
  have h2 : ((2 : Γ.traceField) : ℂ) = 2 := rfl
  have h4 : ((4 : Γ.traceField) : ℂ) = 4 := rfl
  change (((⟨Matrix.trace ((x : Matrix (Fin 2) (Fin 2) ℂ) * quatK₀ g h), _⟩ /
    (-2 * (traceOfMem hg ^ 2 - 4) *
      (traceOfMem (commutatorElement_mem hg hh) - 2)) : Γ.traceField) : ℂ)) = _
  simp only [Subfield.coe_div, Subfield.coe_mul, Subfield.coe_neg, Subfield.coe_sub,
    SubmonoidClass.coe_pow, traceOfMem_coe, h2, h4, quatK₀, quatI₀, quatJ₀]

/-- **Real-place ramification criterion for subgroups of $\mathrm{SL}(2, \mathbb{C})$**: if
$g, h \in \Gamma$ satisfy $\mathrm{tr}[g, h] \ne 2$ and $\mathrm{tr}(g)^2 \ne 4$, then for any
real embedding $\sigma \colon k_\Gamma \to \mathbb{R}$, the quaternion algebra $A_\Gamma$ is
ramified at $\sigma$ if and only if $\sigma(\mathrm{tr}(g)^2) < 4$ and
$\sigma(\mathrm{tr}[g, h]) < 2$. -/
theorem isRamifiedAt_iff
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (htr_comm : traceOfMem (commutatorElement_mem hg hh) ≠ 2)
    (htr_sq : traceOfMem hg ^ 2 ≠ 4)
    (σ : Γ.traceField →+* ℝ) :
    Γ.IsRamifiedAt σ ↔
      σ (traceOfMem hg ^ 2) < 4 ∧
        σ (traceOfMem (commutatorElement_mem hg hh)) < 2 := by
  let _ : Algebra Γ.traceField ℝ := σ.toAlgebra
  set α : Γ.traceField := traceOfMem hg ^ 2 - 4
  set β : Γ.traceField := traceOfMem (commutatorElement_mem hg hh) - 2
  have hα : α ≠ 0 := sub_ne_zero.mpr htr_sq
  have hβ : β ≠ 0 := sub_ne_zero.mpr htr_comm
  have hσα : σ α ≠ 0 := fun h ↦ hα (σ.injective (h.trans (map_zero σ).symm))
  have hσβ : σ β ≠ 0 := fun h ↦ hβ (σ.injective (h.trans (map_zero σ).symm))
  let e₁ : (ℝ ⊗[Γ.traceField] Γ.quaternionSubalgebra) ≃ₐ[ℝ]
      (ℝ ⊗[Γ.traceField] ℍ[Γ.traceField,α,β]) :=
    Algebra.TensorProduct.congr AlgEquiv.refl
      (quaternionSubalgebraAlgEquiv Γ hg hh htr_comm htr_sq)
  let e₂ : (ℝ ⊗[Γ.traceField] ℍ[Γ.traceField,α,β]) ≃ₐ[ℝ] ℍ[ℝ,σ α,σ β] :=
    TauCeti.QuaternionAlgebra.baseChangeTwoParams Γ.traceField ℝ α β
  let e := e₁.trans e₂
  have hiff : Γ.IsRamifiedAt σ ↔ Nonempty (ℍ[ℝ,σ α,σ β] ≃ₐ[ℝ] ℍ[ℝ]) :=
    ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨ψ⟩ ↦ ⟨e.trans ψ⟩⟩
  rw [hiff, QuaternionAlgebra.real_nonempty_algEquiv_hamilton_iff hσα hσβ]
  simp only [α, β, map_sub, map_ofNat, sub_lt_zero]

/-! ### 3. Concrete positive and negative witnesses -/

/-- The subfield of complex numbers with vanishing imaginary part (the embedded real line). -/
private def realSubfield : Subfield ℂ where
  carrier := {z : ℂ | z.im = 0}
  zero_mem' := Complex.zero_im
  one_mem' := Complex.one_im
  add_mem' {a b} ha hb := by
    change a.im = 0 at ha
    change b.im = 0 at hb
    change (a + b).im = 0
    rw [Complex.add_im, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change a.im = 0 at ha
    change (-a).im = 0
    rw [Complex.neg_im, ha, neg_zero]
  mul_mem' {a b} ha hb := by
    change a.im = 0 at ha
    change b.im = 0 at hb
    change (a * b).im = 0
    rw [Complex.mul_im, ha, hb, mul_zero, zero_mul, add_zero]
  inv_mem' {a} ha := by
    change a.im = 0 at ha
    change a⁻¹.im = 0
    rw [Complex.inv_im, ha, neg_zero, zero_div]

/-- Real embedding of any subfield $K \le \mathbb{C}$ contained in $\mathbb{R}$, given by the real
part. -/
private def realEmbeddingOfImEqZero (K : Subfield ℂ) (hK : ∀ z ∈ K, z.im = 0) : K →+* ℝ where
  toFun z := (z : ℂ).re
  map_one' := Complex.one_re
  map_mul' x y := by
    simp [Complex.mul_re, hK x x.2, hK y y.2]
  map_zero' := Complex.zero_re
  map_add' x y := Complex.add_re x y

/-- The special unitary subgroup $\mathrm{SU}(2) \le \mathrm{SL}(2, \mathbb{C})$, characterized by
$M_{00} = \overline{M_{11}}$ and $M_{10} = -\overline{M_{01}}$. -/
private def su2Subgroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {M | (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = star ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ∧
    (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1)}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA0, hA1⟩
    rcases hB with ⟨hB0, hB1⟩
    constructor
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, star_add, star_mul]
      rw [hA0, hB0, hB1, show (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        -star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) by rw [hA1, star_neg, star_star, neg_neg]]
      ring
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, star_add, star_mul]
      rw [hA1, hB0, hB1, show (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) by rw [hA0, star_star]]
      ring
  inv_mem' {A} hA := by
    rcases hA with ⟨hA0, hA1⟩
    constructor
    · simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [hA0, star_star]
    · simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, star_neg,
        neg_neg]
      rw [hA1, neg_neg]

/-- The diagonal generator $\mathrm{diag}(i, -i) \in \mathrm{SU}(2)$ of the quaternion group
$Q_8 \le \mathrm{SL}(2, \mathbb{C})$. -/
private def q8GenI : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨mat2C Complex.I 0 0 (-Complex.I), by simp [Matrix.det_fin_two]⟩

/-- The off-diagonal generator $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in \mathrm{SU}(2)$
of the quaternion group $Q_8 \le \mathrm{SL}(2, \mathbb{C})$. -/
private def q8GenJ : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨mat2C 0 1 (-1) 0, by simp [Matrix.det_fin_two]⟩

/-- The quaternion group $Q_8 \le \mathrm{SU}(2) \le \mathrm{SL}(2, \mathbb{C})$ generated by
$\mathrm{diag}(i, -i)$ and $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def quaternionGroupSL2 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  Subgroup.closure {q8GenI, q8GenJ}

private lemma trace_q8GenI : Matrix.trace (q8GenI : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp [q8GenI, Matrix.trace_fin_two]

private lemma trace_comm_q8GenI_q8GenJ :
    Matrix.trace (↑⁅q8GenI, q8GenJ⁆ : Matrix (Fin 2) (Fin 2) ℂ) = -2 := by
  rw [Matrix.SpecialLinearGroup.trace_commutator_eq, trace_q8GenI]
  have hJ : Matrix.trace (q8GenJ : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    simp [q8GenJ, Matrix.trace_fin_two]
  have hIJ : Matrix.trace (↑(q8GenI * q8GenJ) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [q8GenI, q8GenJ, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hJ, hIJ]
  norm_num

/-- The finite quaternion group $Q_8 \le \mathrm{SU}(2) \le \mathrm{SL}(2, \mathbb{C})$ is
algebraically irreducible on $\mathbb{C}^2$. -/
theorem quaternionGroupSL2_isIrreducibleSL2 : quaternionGroupSL2.IsIrreducibleSL2 :=
  ⟨q8GenI, Subgroup.subset_closure (by simp), q8GenJ, Subgroup.subset_closure (by simp),
    by rw [trace_comm_q8GenI_q8GenJ]; norm_num, by rw [trace_q8GenI]; norm_num⟩

/-- **Positive ramification witness**: the quaternion group $Q_8 \le \mathrm{SU}(2)$ has a
real embedding $\sigma \colon k_{Q_8} \to \mathbb{R}$ at which its quaternion algebra is
ramified ($\mathbb{R} \otimes_{k_{Q_8}, \sigma} A_{Q_8} \cong_{\mathbb{R}} \mathbb{H}$). -/
theorem quaternionGroupSL2_isRamifiedAt :
    ∃ σ : quaternionGroupSL2.traceField →+* ℝ, quaternionGroupSL2.IsRamifiedAt σ := by
  have hle : quaternionGroupSL2 ≤ su2Subgroup := by
    rw [quaternionGroupSL2, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨by simp [q8GenI], by simp [q8GenI]⟩
    · exact ⟨by simp [q8GenJ], by simp [q8GenJ]⟩
  have hreal : ∀ z ∈ quaternionGroupSL2.traceField, z.im = 0 := by
    have hsub : quaternionGroupSL2.traceField ≤ realSubfield := by
      rw [traceField_def, Subfield.closure_le]
      rintro z ⟨γ, hγ, rfl⟩
      have hsu := hle hγ
      change (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℂ)).im = 0
      rw [Matrix.trace_fin_two, Complex.add_im, hsu.1, Complex.star_def, Complex.conj_im]
      ring
    exact fun z hz ↦ hsub hz
  let σ : quaternionGroupSL2.traceField →+* ℝ :=
    realEmbeddingOfImEqZero quaternionGroupSL2.traceField hreal
  have hg : q8GenI ∈ quaternionGroupSL2 := Subgroup.subset_closure (by simp)
  have hh : q8GenJ ∈ quaternionGroupSL2 := Subgroup.subset_closure (by simp)
  have htrI : (traceOfMem hg : ℂ) = 0 := trace_q8GenI
  have htrComm : (traceOfMem (commutatorElement_mem hg hh) : ℂ) = -2 := trace_comm_q8GenI_q8GenJ
  have htr_comm_ne : traceOfMem (commutatorElement_mem hg hh) ≠ 2 := fun h ↦ by
    have h2 : ((2 : quaternionGroupSL2.traceField) : ℂ) = 2 := rfl
    have hc : (-2 : ℂ) = 2 := htrComm.symm.trans ((congr_arg Subtype.val h).trans h2)
    norm_num at hc
  have htr_sq_ne : traceOfMem hg ^ 2 ≠ 4 := fun h ↦ by
    have h4 : ((4 : quaternionGroupSL2.traceField) : ℂ) = 4 := rfl
    have hval := congr_arg Subtype.val h
    rw [SubmonoidClass.coe_pow, htrI, h4] at hval
    norm_num at hval
  refine ⟨σ, (isRamifiedAt_iff quaternionGroupSL2 hg hh htr_comm_ne htr_sq_ne σ).mpr ⟨?_, ?_⟩⟩
  · change (((traceOfMem hg ^ 2 : quaternionGroupSL2.traceField) : ℂ)).re < 4
    rw [SubmonoidClass.coe_pow, htrI]
    norm_num
  · change ((traceOfMem (commutatorElement_mem hg hh) : ℂ)).re < 2
    rw [htrComm]
    norm_num

/-- The subgroup $\mathrm{SL}(2, \mathbb{R}) \le \mathrm{SL}(2, \mathbb{C})$ consisting of
special linear matrices with real entries. -/
def realSL2 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {M | ∀ i j, ((M : Matrix (Fin 2) (Fin 2) ℂ) i j).im = 0}
  one_mem' i j := by
    fin_cases i <;> fin_cases j <;> simp
  mul_mem' {A B} hA hB i j := by
    change ∀ r s, ((A : Matrix (Fin 2) (Fin 2) ℂ) r s).im = 0 at hA
    change ∀ r s, ((B : Matrix (Fin 2) (Fin 2) ℂ) r s).im = 0 at hB
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_im, Complex.mul_im, hA, hB]
  inv_mem' {A} hA i j := by
    change ∀ r s, ((A : Matrix (Fin 2) (Fin 2) ℂ) r s).im = 0 at hA
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hA]

/-- The hyperbolic matrix $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ in
$\mathrm{SL}(2, \mathbb{R})$ with trace $3$. -/
private def hypMat : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨mat2C 2 1 1 1, by simp [Matrix.det_fin_two]; norm_num⟩

/-- The parabolic shear $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{SL}(2, \mathbb{R})$ with trace $2$. -/
private def shearMat : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨mat2C 1 1 0 1, by simp [Matrix.det_fin_two]⟩

private lemma trace_hypMat : Matrix.trace (hypMat : Matrix (Fin 2) (Fin 2) ℂ) = 3 := by
  simp [hypMat, Matrix.trace_fin_two]; norm_num

private lemma trace_comm_hypMat_shearMat :
    Matrix.trace (↑⁅hypMat, shearMat⁆ : Matrix (Fin 2) (Fin 2) ℂ) = 3 := by
  rw [Matrix.SpecialLinearGroup.trace_commutator_eq, trace_hypMat]
  have h2 : Matrix.trace (shearMat : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    simp [shearMat, Matrix.trace_fin_two]; norm_num
  have h12 : Matrix.trace (↑(hypMat * shearMat) : Matrix (Fin 2) (Fin 2) ℂ) = 4 := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [hypMat, shearMat, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  rw [h2, h12]
  norm_num

/-- The real special linear group $\mathrm{SL}(2, \mathbb{R}) \le \mathrm{SL}(2, \mathbb{C})$ is
algebraically irreducible on $\mathbb{C}^2$. -/
theorem realSL2_isIrreducibleSL2 : realSL2.IsIrreducibleSL2 :=
  ⟨hypMat, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hypMat],
    shearMat, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [shearMat],
    by rw [trace_comm_hypMat_shearMat]; norm_num, by rw [trace_hypMat]; norm_num⟩

/-- **Negative ramification witness**: $\mathrm{SL}(2, \mathbb{R}) \le \mathrm{SL}(2, \mathbb{C})$
admits a real embedding $\sigma \colon k_{\mathrm{SL}(2, \mathbb{R})} \to \mathbb{R}$ at which its
quaternion algebra is *not* ramified (it splits as $M_2(\mathbb{R})$). -/
theorem realSL2_not_isRamifiedAt :
    ∃ σ : realSL2.traceField →+* ℝ, ¬ realSL2.IsRamifiedAt σ := by
  have hreal : ∀ z ∈ realSL2.traceField, z.im = 0 := by
    have hsub : realSL2.traceField ≤ realSubfield := by
      rw [traceField_def, Subfield.closure_le]
      rintro z ⟨γ, hγ, rfl⟩
      change (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℂ)).im = 0
      rw [Matrix.trace_fin_two, Complex.add_im, hγ 0 0, hγ 1 1, add_zero]
    exact fun z hz ↦ hsub hz
  let σ : realSL2.traceField →+* ℝ := realEmbeddingOfImEqZero realSL2.traceField hreal
  have hg : hypMat ∈ realSL2 := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hypMat]
  have hh : shearMat ∈ realSL2 := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [shearMat]
  have htrG : (traceOfMem hg : ℂ) = 3 := trace_hypMat
  have htrComm : (traceOfMem (commutatorElement_mem hg hh) : ℂ) = 3 := trace_comm_hypMat_shearMat
  have htr_comm_ne : traceOfMem (commutatorElement_mem hg hh) ≠ 2 := fun h ↦ by
    have h2 : ((2 : realSL2.traceField) : ℂ) = 2 := rfl
    have hc : (3 : ℂ) = 2 := htrComm.symm.trans ((congr_arg Subtype.val h).trans h2)
    norm_num at hc
  have htr_sq_ne : traceOfMem hg ^ 2 ≠ 4 := fun h ↦ by
    have h4 : ((4 : realSL2.traceField) : ℂ) = 4 := rfl
    have hval := congr_arg Subtype.val h
    rw [SubmonoidClass.coe_pow, htrG, h4] at hval
    norm_num at hval
  refine ⟨σ, ?_⟩
  rw [isRamifiedAt_iff realSL2 hg hh htr_comm_ne htr_sq_ne σ]
  rintro ⟨h9, _⟩
  have heq : σ (traceOfMem hg ^ 2) = 9 := by
    change (((traceOfMem hg ^ 2 : realSL2.traceField) : ℂ)).re = 9
    rw [SubmonoidClass.coe_pow, htrG]
    norm_num
  linarith

/-- The upper-triangular Borel subgroup of $\mathrm{SL}(2, \mathbb{C})$ consisting of matrices
with vanishing $(1, 0)$-entry. -/
def upperTriangularSL2 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {M | (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 at hA
    change (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 at hB
    change ((A * B : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    ring
  inv_mem' {A} hA := by
    change (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 at hA
    change ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hA]

/-- The upper-triangular Borel subgroup of $\mathrm{SL}(2, \mathbb{C})$ is nontrivial. -/
theorem upperTriangularSL2_ne_bot : upperTriangularSL2 ≠ ⊥ := by
  intro hbot
  have hmem : shearMat ∈ upperTriangularSL2 := by
    change (shearMat : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    simp [shearMat]
  rw [hbot, Subgroup.mem_bot] at hmem
  have h01 := congr_arg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
    (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hmem
  simp [shearMat] at h01

/-- **Nontrivial negative witness for algebraic irreducibility**: every commutator of
upper-triangular matrices in $\mathrm{SL}(2, \mathbb{C})$ is unipotent with trace $2$, so the
Borel subgroup `Subgroup.upperTriangularSL2` is not irreducible. -/
theorem upperTriangularSL2_not_isIrreducibleSL2 : ¬ upperTriangularSL2.IsIrreducibleSL2 := by
  rintro ⟨g, hg, h, hh, hcomm, -⟩
  apply hcomm
  change (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 at hg
  change (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 at hh
  set a : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set d : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  set e : ℂ := (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set f : ℂ := (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hgd : a * d = 1 := by
    have hd := g.prop
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hd
    exact hd
  have hhd : e * f = 1 := by
    have hd := h.prop
    rw [Matrix.det_fin_two, hh, mul_zero, sub_zero] at hd
    exact hd
  rw [Matrix.SpecialLinearGroup.trace_commutator_eq, Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
  change (a + d) ^ 2 + (e + f) ^ 2 + (a * e + _ * 0 + (0 * _ + d * f)) ^ 2 -
    (a + d) * (e + f) * (a * e + _ * 0 + (0 * _ + d * f)) - 2 = 2
  linear_combination (2 - e ^ 2 - f ^ 2) * hgd + (2 - a ^ 2 - d ^ 2) * hhd

/-- **Trivial negative witness for algebraic irreducibility**: the trivial subgroup
$\{I\} \le \mathrm{SL}(2, \mathbb{C})$ is not irreducible. -/
theorem bot_not_isIrreducibleSL2 :
    ¬ (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)).IsIrreducibleSL2 := by
  rintro ⟨g, hg, _, _, _, hsq⟩
  rw [Subgroup.mem_bot] at hg
  subst hg
  apply hsq
  simp [Matrix.trace_one]
  norm_num

end Subgroup
