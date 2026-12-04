module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Instances.Matrix

import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# Haar Probability Measure on $U(d)$, Symmetries, and Sphere Action

This module develops the normalized Haar probability measure on the finite-dimensional complex
unitary group $U(d) = \mathrm{Matrix.unitaryGroup}\ (\mathrm{Fin}\ d)\ \mathbb{C}$, its
left/right/inversion/conjugate-transpose/permutation/torus/$2\times 2$-block symmetries, its
measure-preserving isometric action on the complex unit sphere, and the column and upper-left
stabilizer maps.

See `PaperLib.MeasureTheory.Group.UnitaryHaarDisintegration` for the quotient disintegration
over the sphere and `PaperLib.MeasureTheory.Group.UnitaryHaarMoments` for the Gaussian/Dirichlet
sphere representations and degree-2/degree-4 Haar matrix moments.

## Main declarations

* `Matrix.UnitaryGroup.haarProbMeasure`: normalized Haar probability measure on $U(d)$ via
  `TauCeti.haarProb`, with probability, Haar, left/right translation, and inversion invariances
  and uniqueness `Matrix.UnitaryGroup.eq_haarProbMeasure_of_isMulLeftInvariant`.
* `Matrix.UnitaryGroup.embedTwoByTwo`, `Matrix.UnitaryGroup.upperLeftEmb`: unitary block
  embeddings and Haar integral invariance under permutation, diagonal torus, and block shifts.
* `Matrix.UnitaryGroup.actSphere`, `Matrix.UnitaryGroup.measurePreserving_actSphere`,
  `Matrix.UnitaryGroup.northPole`, `Matrix.UnitaryGroup.colVec`: isometric $U(d)$-action on
  $S(\mathrm{EuclideanSpace}\ \mathbb{C}\ (\mathrm{Fin}\ d))$ preserving `uniformSphereMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace ComplexOrder Matrix

namespace Matrix.UnitaryGroup

/-! ### 1. Normalized Haar probability measure on $U(d)$ and symmetries -/

section HaarMeasure

scoped instance instSecondCountableTopology (d : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin d) (Fin d) ℂ) Subtype.val

scoped instance instBorelSpace (d : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) :=
  Subtype.borelSpace _

scoped instance instMeasurableMul₂ (d : ℕ) : MeasurableMul₂ (Matrix.unitaryGroup (Fin d) ℂ) :=
  ContinuousMul.measurableMul₂

scoped instance instMeasurableInv (d : ℕ) : MeasurableInv (Matrix.unitaryGroup (Fin d) ℂ) :=
  ⟨continuous_inv.measurable⟩

/-- Normalized Haar probability measure on `U(d) = Matrix.unitaryGroup (Fin d) ℂ`. -/
def haarProbMeasure (d : ℕ) : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
  TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)

/-- Definitional expansion of `Matrix.UnitaryGroup.haarProbMeasure`. -/
theorem haarProbMeasure_def (d : ℕ) :
    haarProbMeasure d = TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) := by
  rw [haarProbMeasure]

instance instIsProbabilityMeasureHaarProbMeasure (d : ℕ) :
    IsProbabilityMeasure (haarProbMeasure d) := by
  rw [haarProbMeasure_def]
  infer_instance

instance instIsHaarMeasureHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsHaarMeasure := by
  rw [haarProbMeasure_def]
  infer_instance

instance instIsMulLeftInvariantHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsMulLeftInvariant := by
  rw [haarProbMeasure_def]
  infer_instance

instance instIsMulRightInvariantHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsMulRightInvariant := by
  rw [haarProbMeasure_def]
  infer_instance

instance instIsInvInvariantHaarProbMeasure (d : ℕ) :
    (haarProbMeasure d).IsInvInvariant := by
  rw [haarProbMeasure_def]
  infer_instance

/-- Uniqueness of normalized Haar measure on `U(d)`: any left-invariant probability measure on
`U(d)` equals `haarProbMeasure d`. -/
theorem eq_haarProbMeasure_of_isMulLeftInvariant (d : ℕ)
    (ν : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] :
    ν = haarProbMeasure d :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (haarProbMeasure d) (by simp)

/-- Inversion preserves `haarProbMeasure d`. -/
theorem map_inv_haarProbMeasure (d : ℕ) :
    (haarProbMeasure d).map Inv.inv = haarProbMeasure d :=
  Measure.inv_eq_self (haarProbMeasure d)

/-- Conjugate transposition (`star`) preserves `haarProbMeasure d`. -/
theorem map_conjTranspose_haarProbMeasure (d : ℕ) :
    (haarProbMeasure d).map (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ star U) =
      haarProbMeasure d := by
  simp [Unitary.star_eq_inv]

/-- Bochner integral invariance under conjugate transposition (`star`) on `U(d)`. -/
theorem integral_conjTranspose_haarProbMeasure {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    ∫ U, f (star U) ∂haarProbMeasure d = ∫ U, f U ∂haarProbMeasure d := by
  simp_rw [Unitary.star_eq_inv]
  exact integral_inv_eq_self f (haarProbMeasure d)

/-- Left multiplication by a permutation unitary matrix preserves `haarProbMeasure d`. -/
theorem map_mul_left_permutationUnitary_haarProbMeasure (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (haarProbMeasure d).map (Matrix.permutationUnitary σ * ·) = haarProbMeasure d :=
  map_mul_left_eq_self (haarProbMeasure d) (Matrix.permutationUnitary σ)

/-- Right multiplication by a permutation unitary matrix preserves `haarProbMeasure d`. -/
theorem map_mul_right_permutationUnitary_haarProbMeasure (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (haarProbMeasure d).map (· * Matrix.permutationUnitary σ) = haarProbMeasure d :=
  map_mul_right_eq_self (haarProbMeasure d) (Matrix.permutationUnitary σ)

/-- Left multiplication by a diagonal unitary matrix preserves `haarProbMeasure d`. -/
theorem map_mul_left_unitaryTorusHom_haarProbMeasure (d : ℕ) (z : Fin d → Circle) :
    (haarProbMeasure d).map (TauCeti.unitaryTorusHom (Fin d) z * ·) = haarProbMeasure d :=
  map_mul_left_eq_self (haarProbMeasure d) (TauCeti.unitaryTorusHom (Fin d) z)

/-- Right multiplication by a diagonal unitary matrix preserves `haarProbMeasure d`. -/
theorem map_mul_right_unitaryTorusHom_haarProbMeasure (d : ℕ) (z : Fin d → Circle) :
    (haarProbMeasure d).map (· * TauCeti.unitaryTorusHom (Fin d) z) = haarProbMeasure d :=
  map_mul_right_eq_self (haarProbMeasure d) (TauCeti.unitaryTorusHom (Fin d) z)

/-- Bochner integral invariance under left multiplication by a permutation unitary matrix. -/
theorem integral_mul_left_permutationUnitary {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (σ : Equiv.Perm (Fin d)) (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    ∫ U, f (Matrix.permutationUnitary σ * U) ∂haarProbMeasure d =
      ∫ U, f U ∂haarProbMeasure d :=
  integral_mul_left_eq_self f (Matrix.permutationUnitary σ)

/-- Bochner integral invariance under right multiplication by a permutation unitary matrix. -/
theorem integral_mul_right_permutationUnitary {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (σ : Equiv.Perm (Fin d)) (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    ∫ U, f (U * Matrix.permutationUnitary σ) ∂haarProbMeasure d =
      ∫ U, f U ∂haarProbMeasure d :=
  integral_mul_right_eq_self f (Matrix.permutationUnitary σ)

/-- Bochner integral invariance under left multiplication by a diagonal unitary matrix. -/
theorem integral_mul_left_unitaryTorusHom {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : Fin d → Circle) (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    ∫ U, f (TauCeti.unitaryTorusHom (Fin d) z * U) ∂haarProbMeasure d =
      ∫ U, f U ∂haarProbMeasure d :=
  integral_mul_left_eq_self f (TauCeti.unitaryTorusHom (Fin d) z)

/-- Bochner integral invariance under right multiplication by a diagonal unitary matrix. -/
theorem integral_mul_right_unitaryTorusHom {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : Fin d → Circle) (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    ∫ U, f (U * TauCeti.unitaryTorusHom (Fin d) z) ∂haarProbMeasure d =
      ∫ U, f U ∂haarProbMeasure d :=
  integral_mul_right_eq_self f (TauCeti.unitaryTorusHom (Fin d) z)

/-- Entrywise formula for right multiplication by `Matrix.permutationUnitary σ`. -/
@[scoped simp]
theorem coe_mul_permutationUnitary_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (σ : Equiv.Perm (Fin d)) (i j : Fin d) :
    ((U * Matrix.permutationUnitary σ : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) i j =
      (U : Matrix (Fin d) (Fin d) ℂ) i (σ j) := by
  rw [Submonoid.coe_mul, Matrix.coe_permutationUnitary, Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro b _ hb
    have hne : (σ⁻¹ : Equiv.Perm (Fin d)) b ≠ j := fun h ↦
      hb (by rw [← h]; simp)
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.coe_inv, Option.mem_def,
      Option.some.injEq, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    intro h
    exact absurd (by simpa [Equiv.Perm.inv_def] using h) hne
  · intro hj
    exact absurd (Finset.mem_univ (σ j)) hj

/-- Entrywise formula for left multiplication by `Matrix.permutationUnitary σ`. -/
@[scoped simp]
theorem coe_permutationUnitary_mul_apply {d : ℕ} (σ : Equiv.Perm (Fin d))
    (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ((Matrix.permutationUnitary σ * U : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) i j =
      (U : Matrix (Fin d) (Fin d) ℂ) (σ⁻¹ i) j := by
  rw [Submonoid.coe_mul, Matrix.coe_permutationUnitary, Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro b _ hb
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.coe_inv, Option.mem_def,
      Option.some.injEq, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro h
    exact absurd (by simpa [← Equiv.Perm.inv_def] using h.symm) hb
  · intro hi
    exact absurd (Finset.mem_univ (σ⁻¹ i)) hi

/-- Entrywise formula for right multiplication by `TauCeti.unitaryTorusHom (Fin d) z`. -/
@[scoped simp]
theorem coe_mul_unitaryTorusHom_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (z : Fin d → Circle) (i j : Fin d) :
    ((U * TauCeti.unitaryTorusHom (Fin d) z : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) i j =
      (U : Matrix (Fin d) (Fin d) ℂ) i j * (z j : ℂ) := by
  rw [Submonoid.coe_mul, TauCeti.coe_unitaryTorusHom, Matrix.mul_diagonal]

/-- Entrywise formula for left multiplication by `TauCeti.unitaryTorusHom (Fin d) z`. -/
@[scoped simp]
theorem coe_unitaryTorusHom_mul_apply {d : ℕ} (z : Fin d → Circle)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ((TauCeti.unitaryTorusHom (Fin d) z * U : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) i j =
      (z i : ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) i j := by
  rw [Submonoid.coe_mul, TauCeti.coe_unitaryTorusHom, Matrix.diagonal_mul]

private def twoByTwoEquiv {d : ℕ} (j k : Fin d) (hjk : j ≠ k) :
    Fin 2 ⊕ {a : Fin d // a ≠ j ∧ a ≠ k} ≃ Fin d where
  toFun
  | Sum.inl 0 => j
  | Sum.inl 1 => k
  | Sum.inr x => x.1
  invFun a :=
    if h1 : a = j then Sum.inl 0
    else if h2 : a = k then Sum.inl 1
    else Sum.inr ⟨a, h1, h2⟩
  left_inv x := by
    rcases x with i | x
    · fin_cases i
      · simp
      · simp [hjk.symm]
    · simp [x.2.1, x.2.2]
  right_inv a := by
    by_cases h1 : a = j
    · simp [h1]
    · by_cases h2 : a = k
      · simp [h2, hjk.symm]
      · simp [h1, h2]

/-- Embedding of a `2 × 2` unitary matrix `W` into coordinates `(j, k)` (`j ≠ k`) of `U(d)`,
acting as the identity on all other coordinates. -/
def embedTwoByTwo {d : ℕ} (j k : Fin d) (hjk : j ≠ k) :
    Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin d) ℂ where
  toFun W :=
    ⟨Matrix.reindex (twoByTwoEquiv j k hjk) (twoByTwoEquiv j k hjk)
        (Matrix.fromBlocks (W : Matrix (Fin 2) (Fin 2) ℂ) 0 0 1),
      (Matrix.reindex_fromBlocks_zero_zero_mem_unitaryGroup_iff (twoByTwoEquiv j k hjk)).2
        ⟨W.2, one_mem _⟩⟩
  map_one' := Subtype.ext <| by simp [Matrix.fromBlocks_one]
  map_mul' W₁ W₂ := Subtype.ext <| by
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

/-- Entrywise formula for `embedTwoByTwo`. -/
@[simp]
theorem coe_embedTwoByTwo_apply {d : ℕ} (j k : Fin d) (hjk : j ≠ k)
    (W : Matrix.unitaryGroup (Fin 2) ℂ) (a b : Fin d) :
    (embedTwoByTwo j k hjk W : Matrix (Fin d) (Fin d) ℂ) a b =
      if a = j then (if b = j then W.1 0 0 else if b = k then W.1 0 1 else 0)
      else if a = k then (if b = j then W.1 1 0 else if b = k then W.1 1 1 else 0)
      else if a = b then 1 else 0 := by
  rw [embedTwoByTwo]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.reindex_apply, Matrix.submatrix_apply]
  have inv0 : ∀ x, x = j → (twoByTwoEquiv j k hjk).symm x = Sum.inl 0 := fun x hx ↦ by
    simp [twoByTwoEquiv, hx]
  have inv1 : ∀ x, x ≠ j → x = k → (twoByTwoEquiv j k hjk).symm x = Sum.inl 1 :=
    fun x _ h2 ↦ by simp [twoByTwoEquiv, h2, hjk.symm]
  have invR : ∀ x (h1 : x ≠ j) (h2 : x ≠ k),
      (twoByTwoEquiv j k hjk).symm x = Sum.inr ⟨x, h1, h2⟩ :=
    fun x h1 h2 ↦ by simp [twoByTwoEquiv, h1, h2]
  by_cases haj : a = j
  · rw [inv0 a haj, ite_eq_left_iff.mpr (fun h ↦ absurd haj h)]
    by_cases hbj : b = j
    · rw [inv0 b hbj, ite_eq_left_iff.mpr (fun h ↦ absurd hbj h)]; rfl
    · by_cases hbk : b = k
      · rw [inv1 b hbj hbk, ite_eq_right_iff.mpr (fun h ↦ absurd h hbj),
          ite_eq_left_iff.mpr (fun h ↦ absurd hbk h)]; rfl
      · rw [invR b hbj hbk, ite_eq_right_iff.mpr (fun h ↦ absurd h hbj),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hbk)]; rfl
  · by_cases hak : a = k
    · rw [inv1 a haj hak, ite_eq_right_iff.mpr (fun h ↦ absurd h haj),
        ite_eq_left_iff.mpr (fun h ↦ absurd hak h)]
      by_cases hbj : b = j
      · rw [inv0 b hbj, ite_eq_left_iff.mpr (fun h ↦ absurd hbj h)]; rfl
      · by_cases hbk : b = k
        · rw [inv1 b hbj hbk, ite_eq_right_iff.mpr (fun h ↦ absurd h hbj),
            ite_eq_left_iff.mpr (fun h ↦ absurd hbk h)]; rfl
        · rw [invR b hbj hbk, ite_eq_right_iff.mpr (fun h ↦ absurd h hbj),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hbk)]; rfl
    · rw [invR a haj hak, ite_eq_right_iff.mpr (fun h ↦ absurd h haj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hak)]
      by_cases hbj : b = j
      · rw [inv0 b hbj, Matrix.fromBlocks_apply₂₁]; simp [show a ≠ b from fun h ↦ haj (h ▸ hbj)]
      · by_cases hbk : b = k
        · rw [inv1 b hbj hbk, Matrix.fromBlocks_apply₂₁]
          simp [show a ≠ b from fun h ↦ hak (h ▸ hbk)]
        · rw [invR b hbj hbk, Matrix.fromBlocks_apply₂₂]; simp [Matrix.one_apply, Subtype.ext_iff]

/-- Right multiplication by `embedTwoByTwo j k hjk W` preserves `haarProbMeasure d`. -/
theorem map_mul_right_embedTwoByTwo_haarProbMeasure {d : ℕ} (j k : Fin d) (hjk : j ≠ k)
    (W : Matrix.unitaryGroup (Fin 2) ℂ) :
    (haarProbMeasure d).map (· * embedTwoByTwo j k hjk W) = haarProbMeasure d :=
  map_mul_right_eq_self (haarProbMeasure d) (embedTwoByTwo j k hjk W)

/-- Left multiplication by `embedTwoByTwo j k hjk W` preserves `haarProbMeasure d`. -/
theorem map_mul_left_embedTwoByTwo_haarProbMeasure {d : ℕ} (j k : Fin d) (hjk : j ≠ k)
    (W : Matrix.unitaryGroup (Fin 2) ℂ) :
    (haarProbMeasure d).map (embedTwoByTwo j k hjk W * ·) = haarProbMeasure d :=
  map_mul_left_eq_self (haarProbMeasure d) (embedTwoByTwo j k hjk W)

/-- Bochner integral invariance under right multiplication by `embedTwoByTwo j k hjk W`. -/
theorem integral_mul_right_embedTwoByTwo {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (j k : Fin d) (hjk : j ≠ k) (W : Matrix.unitaryGroup (Fin 2) ℂ)
    (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    ∫ U, f (U * embedTwoByTwo j k hjk W) ∂haarProbMeasure d =
      ∫ U, f U ∂haarProbMeasure d :=
  integral_mul_right_eq_self f (embedTwoByTwo j k hjk W)

/-- Entrywise column formula for `U * embedTwoByTwo j k hjk W` at column `j`. -/
@[simp]
theorem coe_mul_embedTwoByTwo_apply_left {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (j k : Fin d) (hjk : j ≠ k) (W : Matrix.unitaryGroup (Fin 2) ℂ) (m : Fin d) :
    ((U * embedTwoByTwo j k hjk W : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) m j =
      U.1 m j * W.1 0 0 + U.1 m k * W.1 1 0 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
    Finset.sum_eq_zero fun c hc ↦ by
      have h1 := Finset.mem_erase.mp hc; have h2 := Finset.mem_erase.mp h1.2
      simp [h1.1, h2.1]]
  simp [hjk.symm]

/-- Entrywise column formula for `U * embedTwoByTwo j k hjk W` at column `k`. -/
@[simp]
theorem coe_mul_embedTwoByTwo_apply_right {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (j k : Fin d) (hjk : j ≠ k) (W : Matrix.unitaryGroup (Fin 2) ℂ) (m : Fin d) :
    ((U * embedTwoByTwo j k hjk W : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) m k =
      U.1 m j * W.1 0 1 + U.1 m k * W.1 1 1 := by
  rw [Submonoid.coe_mul, Matrix.mul_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
    Finset.sum_eq_zero fun c hc ↦ by
      have h1 := Finset.mem_erase.mp hc; have h2 := Finset.mem_erase.mp h1.2
      simp [h1.1, h2.1]]
  simp [hjk.symm]

end HaarMeasure

/-! ### 2. Action on the complex unit sphere, stabilizer, section, and disintegration -/

section SphereAction

/-- Left action of `U(d)` on the complex unit sphere
`Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1`. -/
def actSphere {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
  toLinearIsometryEquiv g • η

/-- Definitional expansion of `Matrix.UnitaryGroup.actSphere`. -/
theorem actSphere_def {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    actSphere g η = toLinearIsometryEquiv g • η := by
  rw [actSphere]

/-- Underlying Euclidean vector of `actSphere g η`. -/
@[simp]
theorem coe_actSphere {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    ((actSphere g η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) =
      toLinearIsometryEquiv g (η : EuclideanSpace ℂ (Fin d)) := by
  rw [actSphere_def, LinearIsometryEquiv.coe_smul_unitSphere]

/-- Coordinatewise formula for `actSphere g η`. -/
theorem coe_actSphere_apply {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) (i : Fin d) :
    ((actSphere g η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) i =
      ∑ j : Fin d, (g : Matrix (Fin d) (Fin d) ℂ) i j * (η : EuclideanSpace ℂ (Fin d)) j := by
  rw [coe_actSphere, toLinearIsometryEquiv_apply]
  simp [Matrix.mulVec, dotProduct]

/-- Identity element acts trivially on the complex unit sphere. -/
@[simp]
theorem actSphere_one {d : ℕ} (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    actSphere (1 : Matrix.unitaryGroup (Fin d) ℂ) η = η :=
  Subtype.ext <| by simp [coe_actSphere]

/-- Multiplicativity of the `U(d)` action on the complex unit sphere. -/
@[simp]
theorem actSphere_mul {d : ℕ} (g₁ g₂ : Matrix.unitaryGroup (Fin d) ℂ)
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    actSphere (g₁ * g₂) η = actSphere g₁ (actSphere g₂ η) :=
  Subtype.ext <| by simp [coe_actSphere]

/-- Inverse cancellation on the left for `actSphere`. -/
@[simp]
theorem actSphere_inv_actSphere {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    actSphere g⁻¹ (actSphere g η) = η := by
  rw [← actSphere_mul, inv_mul_cancel, actSphere_one]

/-- Inverse cancellation on the right for `actSphere`. -/
@[simp]
theorem actSphere_actSphere_inv {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    actSphere g (actSphere g⁻¹ η) = η := by
  rw [← actSphere_mul, mul_inv_cancel, actSphere_one]

/-- `actSphere g η₁ = η₂` iff `η₁ = actSphere g⁻¹ η₂`. -/
theorem actSphere_eq_iff {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (η₁ η₂ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    actSphere g η₁ = η₂ ↔ η₁ = actSphere g⁻¹ η₂ :=
  ⟨fun h ↦ by rw [← h, actSphere_inv_actSphere], fun h ↦ by rw [h, actSphere_actSphere_inv]⟩

/-- The `U(d)` action on the complex unit sphere preserves Hermitian inner products. -/
theorem inner_actSphere {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (η₁ η₂ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    ⟪(actSphere g η₁ : EuclideanSpace ℂ (Fin d)),
        (actSphere g η₂ : EuclideanSpace ℂ (Fin d))⟫_ℂ =
      ⟪(η₁ : EuclideanSpace ℂ (Fin d)), (η₂ : EuclideanSpace ℂ (Fin d))⟫_ℂ := by
  simp only [coe_actSphere, LinearIsometryEquiv.inner_map_map]

/-- Joint continuity of `actSphere` on `U(d) × S_ℂ^{d-1}`. -/
@[continuity, fun_prop]
theorem continuous_actSphere {d : ℕ} :
    Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦ actSphere p.1 p.2) := by
  have hfun : (fun p : Matrix.unitaryGroup (Fin d) ℂ ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦ actSphere p.1 p.2) =
      fun p ↦ toLinearIsometryEquiv p.1 • p.2 := by
    funext p
    exact actSphere_def p.1 p.2
  rw [hfun]
  exact continuous_toLinearIsometryEquiv_smul_unitSphere

/-- Continuity of `actSphere g` for fixed `g ∈ U(d)`. -/
@[continuity, fun_prop]
theorem continuous_actSphere_right {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ) :
    Continuous (actSphere g) :=
  continuous_actSphere.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `g ↦ actSphere g η` for fixed `η ∈ S_ℂ^{d-1}`. -/
@[continuity, fun_prop]
theorem continuous_actSphere_left {d : ℕ}
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    Continuous (fun g : Matrix.unitaryGroup (Fin d) ℂ ↦ actSphere g η) :=
  continuous_actSphere.comp (continuous_id.prodMk continuous_const)

private def toRealLinearIsometryEquiv {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) where
  toLinearEquiv := (toLinearIsometryEquiv g).toLinearEquiv.restrictScalars ℝ
  norm_map' := (toLinearIsometryEquiv g).norm_map

/-- `actSphere g` preserves the uniform sphere measure on `EuclideanSpace ℂ (Fin d)`. -/
theorem measurePreserving_actSphere {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ) :
    MeasurePreserving (actSphere g)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin d))) where
  measurable := (continuous_actSphere_right g).measurable
  map_eq := by
    have h := (toRealLinearIsometryEquiv g).map_uniformSphereMeasure
    have hfun : (Subtype.map (toRealLinearIsometryEquiv g)
        fun x hx ↦ by simpa using hx) = actSphere g := by
      ext η i
      change (toLinearIsometryEquiv g (η : EuclideanSpace ℂ (Fin d))) i =
        ((actSphere g η : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
          EuclideanSpace ℂ (Fin d)) i
      rw [coe_actSphere]
    rwa [hfun] at h

end SphereAction

section NorthPoleAndColumns

/-- The zeroth standard basis vector `e₀` on the complex unit sphere `S_ℂ^{d-1}` for `d ≥ 1`. -/
def northPole (d : ℕ) [NeZero d] : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
  ⟨EuclideanSpace.single (0 : Fin d) (1 : ℂ), by simp⟩

/-- Underlying Euclidean vector of `northPole d`. -/
@[simp]
theorem coe_northPole (d : ℕ) [NeZero d] :
    ((northPole d : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) =
      EuclideanSpace.single (0 : Fin d) (1 : ℂ) := by
  rw [northPole]

/-- Zeroth coordinate of `northPole d` is `1`. -/
theorem northPole_apply_zero (d : ℕ) [NeZero d] :
    ((northPole d : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) 0 = 1 := by
  simp [coe_northPole]

/-- Positive-index coordinates of `northPole d` vanish. -/
theorem northPole_apply_of_ne_zero (d : ℕ) [NeZero d] {i : Fin d} (hi : i ≠ 0) :
    ((northPole d : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) i = 0 := by
  simp [coe_northPole, hi]

/-- The `j`-th column of a unitary matrix `U ∈ U(d)`, viewed as a point on the complex unit
sphere `Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1`. -/
def colVec {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
  actSphere U ⟨EuclideanSpace.single j (1 : ℂ), by simp⟩

/-- Definitional expansion of `colVec`. -/
theorem colVec_def {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    colVec U j = actSphere U ⟨EuclideanSpace.single j (1 : ℂ), by simp⟩ := by rw [colVec]

/-- Coordinate `i` of `colVec U j` is `U.1 i j`. -/
@[simp]
theorem coe_colVec_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ((colVec U j : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        EuclideanSpace ℂ (Fin d)) i = (U : Matrix (Fin d) (Fin d) ℂ) i j := by
  rw [colVec_def, coe_actSphere_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- `colVec U 0` is `actSphere U (northPole d)`. -/
@[simp]
theorem colVec_zero {d : ℕ} [NeZero d] (U : Matrix.unitaryGroup (Fin d) ℂ) :
    colVec U 0 = actSphere U (northPole d) := by rw [colVec_def, northPole]

/-- `colVec (U * permutationUnitary σ) j = colVec U (σ j)`. -/
@[simp]
theorem colVec_mul_permutationUnitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    colVec (U * Matrix.permutationUnitary σ) j = colVec U (σ j) := by ext i; simp

/-- `colVec U j` is continuous in `U`. -/
@[continuity, fun_prop]
theorem continuous_colVec {d : ℕ} (j : Fin d) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ colVec U j) :=
  continuous_actSphere_left _

/-- Upper-left stabilizer embedding `U(d - 1) →* U(d)` placing `U` in the first `d - 1` rows
and columns and `1` at `(d - 1, d - 1)`, fixing the `(d - 1)`-th row under left multiplication. -/
def upperLeftEmb (d : ℕ) [NeZero d] :
    Matrix.unitaryGroup (Fin (d - 1)) ℂ →* Matrix.unitaryGroup (Fin d) ℂ :=
  let e : Fin (d - 1) ⊕ Fin 1 ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel (NeZero.one_le (n := d))))
  { toFun U :=
      ⟨Matrix.reindex e e (Matrix.fromBlocks (U : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ) 0 0 1),
        (Matrix.reindex_fromBlocks_zero_zero_mem_unitaryGroup_iff e).2 ⟨U.2, one_mem _⟩⟩
    map_one' := Subtype.ext <| by simp [Matrix.fromBlocks_one]
    map_mul' U₁ U₂ := Subtype.ext <| by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply] }

/-- Left multiplication by `upperLeftEmb d U` preserves `haarProbMeasure d`. -/
theorem measurePreserving_mul_left_upperLeftEmb (d : ℕ) [NeZero d]
    (U : Matrix.unitaryGroup (Fin (d - 1)) ℂ) :
    MeasurePreserving (upperLeftEmb d U * ·) (haarProbMeasure d) (haarProbMeasure d) :=
  ⟨(continuous_const.mul continuous_id).measurable,
    map_mul_left_eq_self (haarProbMeasure d) (upperLeftEmb d U)⟩

/-- Bochner integral invariance under left multiplication by `upperLeftEmb d U`. -/
theorem integral_mul_left_upperLeftEmb {d : ℕ} [NeZero d] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : Matrix.unitaryGroup (Fin (d - 1)) ℂ)
    (f : Matrix.unitaryGroup (Fin d) ℂ → E) :
    ∫ P, f (upperLeftEmb d U * P) ∂haarProbMeasure d = ∫ P, f P ∂haarProbMeasure d :=
  integral_mul_left_eq_self f (upperLeftEmb d U)

/-- Left multiplication by `upperLeftEmb d U` fixes every entry of the `(d - 1)`-th row. -/
@[simp]
theorem coe_mul_left_upperLeftEmb_last_row {d : ℕ} [NeZero d]
    (U : Matrix.unitaryGroup (Fin (d - 1)) ℂ) (P : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    ((upperLeftEmb d U * P : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
        ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ j =
      (P : Matrix (Fin d) (Fin d) ℂ) ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ j := by
  let e : Fin (d - 1) ⊕ Fin 1 ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel (NeZero.one_le (n := d))))
  have he_last : e (Sum.inr 0) = ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := by
    ext; simp [e, finSumFinEquiv]
  rw [Submonoid.coe_mul, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type,
    Fin.sum_univ_one]
  have hrow_left : ∀ a : Fin (d - 1), (upperLeftEmb d U : Matrix (Fin d) (Fin d) ℂ)
      ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ (e (Sum.inl a)) = 0 := fun a ↦ by
    rw [upperLeftEmb, ← he_last]; simp [e, Matrix.reindex_apply]
  have hrow_last : (upperLeftEmb d U : Matrix (Fin d) (Fin d) ℂ)
      ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ (e (Sum.inr 0)) = 1 := by
    rw [upperLeftEmb, ← he_last]; simp [e, Matrix.reindex_apply]
  simp only [hrow_left, zero_mul, Finset.sum_const_zero, zero_add]
  rw [he_last] at hrow_last ⊢; rw [hrow_last, one_mul]

end NorthPoleAndColumns

end Matrix.UnitaryGroup
