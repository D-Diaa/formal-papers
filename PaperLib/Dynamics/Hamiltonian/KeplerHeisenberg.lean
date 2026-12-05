/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.SubRiemannian.HeisenbergCalculus
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sub-Riemannian Kepler–Heisenberg Hamiltonian Dynamics and Self-Similarity Conjectures

Canonical cotangent-bundle Hamiltonian dynamics of the Kepler problem on the three-dimensional
Heisenberg group in symmetric coordinates on `EuclideanSpace ℝ (Fin 3)`, together with the
universe-polymorphic oscillatory-function predicate `PaperLib.Dynamics.IsOscillatoryOn`, cotangent
parabolic dilations and `SO(2)` rotations, discrete-scale self-similarity of orbits, and the
three canonical zero-energy open conjectures of Montgomery–Shanbrom and Dods–Shanbrom.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`); open problems from the published sub-Riemannian celestial mechanics literature are
formulated strictly as `Prop` definitions.

## Main definitions

- `PaperLib.Dynamics.IsOscillatoryOn`: oscillatory real-parameter function predicate on `I ⊆ ℝ`.
- `PaperLib.Dynamics.heisenbergHorizMomX`, `PaperLib.Dynamics.heisenbergHorizMomY`,
  `PaperLib.Dynamics.heisenbergKineticEnergy`, `PaperLib.Dynamics.heisenbergKoranyiFourth`,
  `PaperLib.Dynamics.heisenbergFollandPotential`,
  `PaperLib.Dynamics.keplerHeisenbergHamiltonian`,
  `PaperLib.Dynamics.heisenbergAngularMomentum`,
  `PaperLib.Dynamics.heisenbergDilationalMomentum`: horizontal momenta, sub-Riemannian kinetic
  energy, fourth Korányi gauge, Folland potential, Kepler–Heisenberg Hamiltonian, vertical
  angular momentum, and dilational momentum on `ℝ³ × ℝ³`.
- `PaperLib.Dynamics.heisenbergPhaseDilation`, `PaperLib.Dynamics.heisenbergPhaseRotation`:
  cotangent parabolic dilation and vertical rotation symmetries.
- `PaperLib.Dynamics.IsKeplerHeisenbergOrbitOn`,
  `PaperLib.Dynamics.IsMaximalKeplerHeisenbergOrbit`, `PaperLib.Dynamics.heisenbergSelfSimDomain`,
  `PaperLib.Dynamics.heisenbergSelfSimIter`, `PaperLib.Dynamics.heisenbergSelfSimTau`,
  `PaperLib.Dynamics.IsSelfSimilarKeplerHeisenbergOrbit`: collision-free and maximal orbits and
  discrete-scale self-similarity on parabolic rescaling domains.
- `PaperLib.Dynamics.KeplerHeisenbergOscillatoryConjecture`,
  `PaperLib.Dynamics.KeplerHeisenbergSelfSimilarityConjecture`,
  `PaperLib.Dynamics.KeplerHeisenbergZAxisBifurcationConjecture`: canonical open conjectures for
  zero-energy Kepler–Heisenberg orbits.

## Main results

- `PaperLib.Dynamics.IsOscillatoryOn.exists_three_zeros`,
  `PaperLib.Dynamics.isOscillatoryOn_sin_univ`, `PaperLib.Dynamics.not_isOscillatoryOn_zero`,
  `PaperLib.Dynamics.not_isOscillatoryOn_exp`: ordered zero extraction and positive/negative
  benchmarks for `IsOscillatoryOn`.
- `PaperLib.Dynamics.heisenbergKoranyiFourth_pos_iff`,
  `PaperLib.Dynamics.heisenbergKoranyiFourth_eq_koranyiNormSymm_pow`,
  `PaperLib.Dynamics.heisenbergFollandPotential_neg_of_ne_zero`: positivity and Korányi-norm
  bridge for the Folland potential.
- `PaperLib.Dynamics.keplerHeisenbergHamiltonian_heisenbergPhaseDilation`,
  `PaperLib.Dynamics.heisenbergAngularMomentum_heisenbergPhaseDilation`,
  `PaperLib.Dynamics.heisenbergDilationalMomentum_heisenbergPhaseDilation`,
  `PaperLib.Dynamics.keplerHeisenbergHamiltonian_heisenbergPhaseRotation`,
  `PaperLib.Dynamics.heisenbergAngularMomentum_heisenbergPhaseRotation`,
  `PaperLib.Dynamics.heisenbergDilationalMomentum_heisenbergPhaseRotation`: parabolic scaling and
  `SO(2)` rotational invariance of `H`, `p_θ`, and `J`.
- `PaperLib.Dynamics.isMaximalKeplerHeisenbergOrbit_univ_of_orbit`,
  `PaperLib.Dynamics.heisenbergSelfSimDomain_eq_univ_iff`,
  `PaperLib.Dynamics.heisenbergSelfSimTau_one_mem_Icc`,
  `PaperLib.Dynamics.isSelfSimilarKeplerHeisenbergOrbit_of_periodic`,
  `PaperLib.Dynamics.not_isSelfSimilarKeplerHeisenbergOrbit_of_unbounded_pz`: maximality,
  periodic self-similarity, and obstruction from unbounded vertical momentum.
- `PaperLib.Dynamics.exists_three_zeros_of_oscillatoryConjecture`: conditional three-zero
  extraction under `KeplerHeisenbergOscillatoryConjecture`.

## References

- G. B. Folland (1973), "A fundamental solution to a subelliptic operator",
  *Bull. Amer. Math. Soc.* **79**, 373–376, DOI: `10.1090/s0002-9904-1973-13171-4`.
- R. Montgomery (2002), *A Tour of Subriemannian Geometries, Their Geodesics and Applications*,
  AMS Mathematical Surveys and Monographs **91**, DOI: `10.1090/surv/091`.
- C. Shanbrom (2014), "Periodic orbits in the Kepler–Heisenberg problem",
  *J. Geom. Mech.* **6**, 261–278, DOI: `10.3934/jgm.2014.6.261`.
- R. Montgomery and C. Shanbrom (2015), "Keplerian motion on the Heisenberg group and elsewhere",
  *Fields Inst. Comm.* **73**, 319–342, DOI: `10.1007/978-1-4939-2441-7_14`.
- V. Dods and C. Shanbrom (2019), "Numerical methods and closed orbits in the Kepler–Heisenberg
  problem", *Exp. Math.* **28**, 420–427, DOI: `10.1080/10586458.2017.1416709`.
- V. Dods and C. Shanbrom (2021), "Self-similarity in the Kepler–Heisenberg problem",
  *J. Nonlinear Sci.* **31**, Art. 50, DOI: `10.1007/s00332-021-09709-1`.

## Tags

Kepler-Heisenberg problem, sub-Riemannian geometry, Hamiltonian dynamics, self-similarity
-/

public section

open Filter Function Set
open scoped InnerProductSpace Topology

noncomputable section

namespace PaperLib.Dynamics

/-! ### 1. Oscillatory Real-Parameter Functions -/

section Oscillatory

/-- A function `f : ℝ → α` into a type with zero is oscillatory on a domain `I ⊆ ℝ` if `f` has
infinitely many zeros in `I` and is not identically zero on any nonempty open subinterval
`(a, b) ⊆ I`. -/
def IsOscillatoryOn {α : Type*} [Zero α] (f : ℝ → α) (I : Set ℝ) : Prop :=
  Set.Infinite {t ∈ I | f t = 0} ∧
    ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ I → ∃ t ∈ Set.Ioo a b, f t ≠ 0

lemma isOscillatoryOn_def {α : Type*} [Zero α] :
    IsOscillatoryOn (α := α) = fun f I ↦
      Set.Infinite {t ∈ I | f t = 0} ∧
        ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ I → ∃ t ∈ Set.Ioo a b, f t ≠ 0 := by rfl

@[grind =]
lemma isOscillatoryOn_iff {α : Type*} [Zero α] {f : ℝ → α} {I : Set ℝ} :
    IsOscillatoryOn f I ↔
      Set.Infinite {t ∈ I | f t = 0} ∧
        ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ I → ∃ t ∈ Set.Ioo a b, f t ≠ 0 := Iff.rfl

private lemma exists_three_strict_of_infinite {S : Set ℝ} (hS : S.Infinite) :
    ∃ t₀ t₁ t₂ : ℝ, t₀ ∈ S ∧ t₁ ∈ S ∧ t₂ ∈ S ∧ t₀ < t₁ ∧ t₁ < t₂ := by
  obtain ⟨a, ha⟩ := hS.nonempty
  have hS₁ : (S \ {a}).Infinite := hS.sdiff (Set.finite_singleton a)
  obtain ⟨b, hbS, hba⟩ := hS₁.nonempty
  have hS₂ : ((S \ {a}) \ {b}).Infinite := hS₁.sdiff (Set.finite_singleton b)
  obtain ⟨c, ⟨hcS, hca⟩, hcb⟩ := hS₂.nonempty
  simp only [Set.mem_singleton_iff] at hba hca hcb
  rcases lt_trichotomy a b with hab | rfl | hba'
  · rcases lt_trichotomy b c with hbc | rfl | hcb'
    · exact ⟨a, b, c, ha, hbS, hcS, hab, hbc⟩
    · exact (hcb rfl).elim
    · rcases lt_trichotomy a c with hac | rfl | hca'
      · exact ⟨a, c, b, ha, hcS, hbS, hac, hcb'⟩
      · exact (hca rfl).elim
      · exact ⟨c, a, b, hcS, ha, hbS, hca', hab⟩
  · exact (hba rfl).elim
  · rcases lt_trichotomy a c with hac | rfl | hca'
    · exact ⟨b, a, c, hbS, ha, hcS, hba', hac⟩
    · exact (hca rfl).elim
    · rcases lt_trichotomy b c with hbc | rfl | hcb'
      · exact ⟨b, c, a, hbS, hcS, ha, hbc, hca'⟩
      · exact (hcb rfl).elim
      · exact ⟨c, b, a, hcS, hbS, ha, hcb', hba'⟩

/-- Every function oscillatory on `I` admits at least three strictly ordered zeros in `I`. -/
theorem IsOscillatoryOn.exists_three_zeros {α : Type*} [Zero α] {f : ℝ → α} {I : Set ℝ}
    (hf : IsOscillatoryOn f I) :
    ∃ t₀ t₁ t₂ : ℝ,
      t₀ ∈ I ∧ t₁ ∈ I ∧ t₂ ∈ I ∧ t₀ < t₁ ∧ t₁ < t₂ ∧ f t₀ = 0 ∧ f t₁ = 0 ∧ f t₂ = 0 := by
  obtain ⟨t₀, t₁, t₂, h0, h1, h2, h01, h12⟩ := exists_three_strict_of_infinite hf.1
  exact ⟨t₀, t₁, t₂, h0.1, h1.1, h2.1, h01, h12, h0.2, h1.2, h2.2⟩

/-- `Real.sin` is oscillatory on `Set.univ`. -/
theorem isOscillatoryOn_sin_univ : IsOscillatoryOn Real.sin Set.univ := by
  refine ⟨?_, fun a b hab _ ↦ ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k : ℝ) * Real.pi) ?_ ?_
    · intro j k hjk
      exact Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hjk)
    · intro k
      exact ⟨Set.mem_univ _, Real.sin_nat_mul_pi k⟩
  · by_contra! hzero
    have ht₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hev : Real.sin =ᶠ[𝓝 ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht₀) fun t ht ↦ hzero t ht
    have hcos : Real.cos ((a + b) / 2) = 0 :=
      (Real.hasDerivAt_sin ((a + b) / 2)).unique
        ((hasDerivAt_const ((a + b) / 2) (0 : ℝ)).congr_of_eventuallyEq hev)
    have hsin : Real.sin ((a + b) / 2) = 0 := hzero ((a + b) / 2) ht₀
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    nlinarith

/-- The identically zero function is not oscillatory on any set containing a nonempty open
interval `(a, b)`. -/
theorem not_isOscillatoryOn_zero {α : Type*} [Zero α] {I : Set ℝ} {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ I) :
    ¬ IsOscillatoryOn (fun _ : ℝ ↦ (0 : α)) I := by
  rintro ⟨_, h⟩
  obtain ⟨_, _, hne⟩ := h a b hab hsub
  exact hne rfl

/-- `Real.exp` is never oscillatory on any subset `I ⊆ ℝ` since it has no real zeros. -/
theorem not_isOscillatoryOn_exp (I : Set ℝ) : ¬ IsOscillatoryOn Real.exp I := by
  rintro ⟨hinf, _⟩
  exact hinf (Set.Finite.subset Set.finite_empty fun t ht ↦ (Real.exp_ne_zero t ht.2).elim)

end Oscillatory

/-! ### 2. Canonical Kepler–Heisenberg Hamiltonian and Symmetries -/

section Hamiltonian

private lemma ext_euc3 {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  ext i
  fin_cases i <;> assumption

private def mkEuc3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp] private lemma mkEuc3_0 (x y z : ℝ) : mkEuc3 x y z 0 = x := rfl

@[simp] private lemma mkEuc3_1 (x y z : ℝ) : mkEuc3 x y z 1 = y := rfl

@[simp] private lemma mkEuc3_2 (x y z : ℝ) : mkEuc3 x y z 2 = z := rfl

/-- Horizontal dual momentum `P_X = p_x - (1/2) y p_z` paired with the left-invariant frame field
`X = ∂_x - (y/2) ∂_z` in symmetric Heisenberg coordinates on `ℝ³`. -/
def heisenbergHorizMomX (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  qp.2 0 - (1 / 2 : ℝ) * qp.1 1 * qp.2 2

lemma heisenbergHorizMomX_def :
    heisenbergHorizMomX = fun qp ↦ qp.2 0 - (1 / 2 : ℝ) * qp.1 1 * qp.2 2 := by rfl

@[grind =]
lemma heisenbergHorizMomX_apply (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergHorizMomX qp = qp.2 0 - (1 / 2 : ℝ) * qp.1 1 * qp.2 2 := by rfl

/-- Horizontal dual momentum `P_Y = p_y + (1/2) x p_z` paired with the left-invariant frame field
`Y = ∂_y + (x/2) ∂_z` in symmetric Heisenberg coordinates on `ℝ³`. -/
def heisenbergHorizMomY (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  qp.2 1 + (1 / 2 : ℝ) * qp.1 0 * qp.2 2

lemma heisenbergHorizMomY_def :
    heisenbergHorizMomY = fun qp ↦ qp.2 1 + (1 / 2 : ℝ) * qp.1 0 * qp.2 2 := by rfl

@[grind =]
lemma heisenbergHorizMomY_apply (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergHorizMomY qp = qp.2 1 + (1 / 2 : ℝ) * qp.1 0 * qp.2 2 := by rfl

/-- Sub-Riemannian kinetic Hamiltonian `K = (P_X^2 + P_Y^2) / 2` generating Carnot–Carathéodory
geodesic flow on the cotangent bundle of the three-dimensional Heisenberg group. -/
def heisenbergKineticEnergy (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (heisenbergHorizMomX qp ^ 2 + heisenbergHorizMomY qp ^ 2) / 2

lemma heisenbergKineticEnergy_def :
    heisenbergKineticEnergy =
      fun qp ↦ (heisenbergHorizMomX qp ^ 2 + heisenbergHorizMomY qp ^ 2) / 2 := by rfl

@[grind =]
lemma heisenbergKineticEnergy_apply (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergKineticEnergy qp =
      (heisenbergHorizMomX qp ^ 2 + heisenbergHorizMomY qp ^ 2) / 2 := by rfl

/-- The sub-Riemannian kinetic energy `heisenbergKineticEnergy` is everywhere nonnegative. -/
theorem heisenbergKineticEnergy_nonneg
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    0 ≤ heisenbergKineticEnergy qp := by
  rw [heisenbergKineticEnergy_apply]
  positivity

/-- Fourth power `(x^2 + y^2)^2 + 16 z^2` of the symmetric Korányi gauge on `ℝ³`. -/
def heisenbergKoranyiFourth (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q 0 ^ 2 + q 1 ^ 2) ^ 2 + 16 * q 2 ^ 2

lemma heisenbergKoranyiFourth_def :
    heisenbergKoranyiFourth = fun q ↦ (q 0 ^ 2 + q 1 ^ 2) ^ 2 + 16 * q 2 ^ 2 := by rfl

@[grind =]
lemma heisenbergKoranyiFourth_apply (q : EuclideanSpace ℝ (Fin 3)) :
    heisenbergKoranyiFourth q = (q 0 ^ 2 + q 1 ^ 2) ^ 2 + 16 * q 2 ^ 2 := by rfl

/-- The fourth Korányi gauge polynomial `heisenbergKoranyiFourth` is everywhere nonnegative. -/
theorem heisenbergKoranyiFourth_nonneg (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ heisenbergKoranyiFourth q := by
  rw [heisenbergKoranyiFourth_apply]
  positivity

/-- `heisenbergKoranyiFourth q` is strictly positive if and only if `q ≠ 0`. -/
theorem heisenbergKoranyiFourth_pos_iff {q : EuclideanSpace ℝ (Fin 3)} :
    0 < heisenbergKoranyiFourth q ↔ q ≠ 0 := by
  rw [heisenbergKoranyiFourth_apply]
  constructor
  · intro h hq
    subst hq
    simp at h
  · intro hq
    by_contra hle
    have ha : q 0 ^ 2 + q 1 ^ 2 = 0 :=
      by nlinarith [sq_nonneg (q 0 ^ 2 + q 1 ^ 2), sq_nonneg (q 2)]
    have hb : q 2 = 0 :=
      by nlinarith [sq_nonneg (q 0 ^ 2 + q 1 ^ 2), sq_nonneg (q 2)]
    have hq0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    exact hq (ext_euc3 hq0 hq1 hb)

/-- Bridge identifying `heisenbergKoranyiFourth q` with the fourth power of
`Heisenberg.koranyiNormSymm (q 0, q 1, q 2)`. -/
theorem heisenbergKoranyiFourth_eq_koranyiNormSymm_pow (q : EuclideanSpace ℝ (Fin 3)) :
    heisenbergKoranyiFourth q = Heisenberg.koranyiNormSymm (q 0, q 1, q 2) ^ 4 := by
  rw [heisenbergKoranyiFourth_apply, Heisenberg.koranyiNormSymm_def]
  have hnn : 0 ≤ (q 0 ^ 2 + q 1 ^ 2) ^ 2 + 16 * q 2 ^ 2 := by positivity
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn]
  norm_num

/-- Folland's fundamental-solution gravitational potential
`U(q) = -1 / (8 π √((x^2 + y^2)^2 + 16 z^2))` for the Heisenberg sub-Laplacian `X^2 + Y^2`. -/
def heisenbergFollandPotential (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -1 / (8 * Real.pi * √(heisenbergKoranyiFourth q))

lemma heisenbergFollandPotential_def :
    heisenbergFollandPotential =
      fun q ↦ -1 / (8 * Real.pi * √(heisenbergKoranyiFourth q)) := by rfl

@[grind =]
lemma heisenbergFollandPotential_apply (q : EuclideanSpace ℝ (Fin 3)) :
    heisenbergFollandPotential q = -1 / (8 * Real.pi * √(heisenbergKoranyiFourth q)) := by rfl

/-- Away from the collision locus `q = 0`, Folland's potential is strictly negative. -/
theorem heisenbergFollandPotential_neg_of_ne_zero {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0) :
    heisenbergFollandPotential q < 0 := by
  rw [heisenbergFollandPotential_apply]
  have hD : 0 < heisenbergKoranyiFourth q := heisenbergKoranyiFourth_pos_iff.mpr hq
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- Canonical Kepler–Heisenberg Hamiltonian `H(q, p) = K(q, p) + U(q)` on `T*ℝ³`. -/
def keplerHeisenbergHamiltonian
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  heisenbergKineticEnergy qp + heisenbergFollandPotential qp.1

lemma keplerHeisenbergHamiltonian_def :
    keplerHeisenbergHamiltonian =
      fun qp ↦ heisenbergKineticEnergy qp + heisenbergFollandPotential qp.1 := by rfl

@[grind =]
lemma keplerHeisenbergHamiltonian_apply
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    keplerHeisenbergHamiltonian qp =
      heisenbergKineticEnergy qp + heisenbergFollandPotential qp.1 := by rfl

/-- Vertical angular momentum `p_θ = x p_y - y p_x` about the `z`-axis, defined via
`TauCeti.angularMomentum` in the `(e₀, e₁)` coordinate plane. -/
def heisenbergAngularMomentum
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.angularMomentum (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) qp

lemma heisenbergAngularMomentum_def :
    heisenbergAngularMomentum =
      TauCeti.angularMomentum (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by rfl

@[simp, grind =]
lemma heisenbergAngularMomentum_apply
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergAngularMomentum qp = qp.1 0 * qp.2 1 - qp.1 1 * qp.2 0 := by
  rcases qp with ⟨q, p⟩
  rw [heisenbergAngularMomentum, TauCeti.angularMomentum_apply]
  simp [EuclideanSpace.inner_single_right]

/-- Heisenberg dilational momentum `J = x p_x + y p_y + 2 z p_z` generating cotangent parabolic
rescalings. -/
def heisenbergDilationalMomentum
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  qp.1 0 * qp.2 0 + qp.1 1 * qp.2 1 + 2 * qp.1 2 * qp.2 2

lemma heisenbergDilationalMomentum_def :
    heisenbergDilationalMomentum =
      fun qp ↦ qp.1 0 * qp.2 0 + qp.1 1 * qp.2 1 + 2 * qp.1 2 * qp.2 2 := by rfl

@[grind =]
lemma heisenbergDilationalMomentum_apply
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergDilationalMomentum qp =
      qp.1 0 * qp.2 0 + qp.1 1 * qp.2 1 + 2 * qp.1 2 * qp.2 2 := by rfl

/-- Symplectic lift `(x, y, z, p_x, p_y, p_z) ↦ (λ x, λ y, λ^2 z, λ⁻¹ p_x, λ⁻¹ p_y, λ⁻² p_z)`
of the parabolic Heisenberg dilation to cotangent phase space. -/
def heisenbergPhaseDilation (lam : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (mkEuc3 (lam * qp.1 0) (lam * qp.1 1) (lam ^ 2 * qp.1 2),
    mkEuc3 (lam⁻¹ * qp.2 0) (lam⁻¹ * qp.2 1) (lam⁻¹ ^ 2 * qp.2 2))

lemma heisenbergPhaseDilation_def (lam : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergPhaseDilation lam qp =
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![lam * qp.1 0, lam * qp.1 1, lam ^ 2 * qp.1 2],
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
          ![lam⁻¹ * qp.2 0, lam⁻¹ * qp.2 1, lam⁻¹ ^ 2 * qp.2 2]) := by rfl

@[simp, grind =]
lemma heisenbergPhaseDilation_fst_0 (lam : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseDilation lam qp).1 0 = lam * qp.1 0 := by rfl

@[simp, grind =]
lemma heisenbergPhaseDilation_fst_1 (lam : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseDilation lam qp).1 1 = lam * qp.1 1 := by rfl

@[simp, grind =]
lemma heisenbergPhaseDilation_fst_2 (lam : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseDilation lam qp).1 2 = lam ^ 2 * qp.1 2 := by rfl

@[simp, grind =]
lemma heisenbergPhaseDilation_snd_0 (lam : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseDilation lam qp).2 0 = lam⁻¹ * qp.2 0 := by rfl

@[simp, grind =]
lemma heisenbergPhaseDilation_snd_1 (lam : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseDilation lam qp).2 1 = lam⁻¹ * qp.2 1 := by rfl

@[simp, grind =]
lemma heisenbergPhaseDilation_snd_2 (lam : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseDilation lam qp).2 2 = lam⁻¹ ^ 2 * qp.2 2 := by rfl

@[simp]
theorem heisenbergPhaseDilation_one
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergPhaseDilation 1 qp = qp := by
  ext : 1 <;> apply ext_euc3 <;> simp

/-- Multiplicative group-action law for `heisenbergPhaseDilation`. -/
theorem heisenbergPhaseDilation_mul (lam₁ lam₂ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergPhaseDilation (lam₁ * lam₂) qp =
      heisenbergPhaseDilation lam₁ (heisenbergPhaseDilation lam₂ qp) := by
  ext : 1 <;> apply ext_euc3 <;> simp <;> ring

/-- Symplectic cotangent lift of counterclockwise rotation by angle `phi` about the vertical
`z`-axis on `ℝ³ × ℝ³`. -/
def heisenbergPhaseRotation (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (mkEuc3 (Real.cos phi * qp.1 0 - Real.sin phi * qp.1 1)
      (Real.sin phi * qp.1 0 + Real.cos phi * qp.1 1) (qp.1 2),
    mkEuc3 (Real.cos phi * qp.2 0 - Real.sin phi * qp.2 1)
      (Real.sin phi * qp.2 0 + Real.cos phi * qp.2 1) (qp.2 2))

lemma heisenbergPhaseRotation_def (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergPhaseRotation phi qp =
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm
          ![Real.cos phi * qp.1 0 - Real.sin phi * qp.1 1,
            Real.sin phi * qp.1 0 + Real.cos phi * qp.1 1, qp.1 2],
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
          ![Real.cos phi * qp.2 0 - Real.sin phi * qp.2 1,
            Real.sin phi * qp.2 0 + Real.cos phi * qp.2 1, qp.2 2]) := by rfl

@[simp, grind =]
lemma heisenbergPhaseRotation_fst_0 (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseRotation phi qp).1 0 = Real.cos phi * qp.1 0 - Real.sin phi * qp.1 1 := by rfl

@[simp, grind =]
lemma heisenbergPhaseRotation_fst_1 (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseRotation phi qp).1 1 = Real.sin phi * qp.1 0 + Real.cos phi * qp.1 1 := by rfl

@[simp, grind =]
lemma heisenbergPhaseRotation_fst_2 (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseRotation phi qp).1 2 = qp.1 2 := by rfl

@[simp, grind =]
lemma heisenbergPhaseRotation_snd_0 (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseRotation phi qp).2 0 = Real.cos phi * qp.2 0 - Real.sin phi * qp.2 1 := by rfl

@[simp, grind =]
lemma heisenbergPhaseRotation_snd_1 (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseRotation phi qp).2 1 = Real.sin phi * qp.2 0 + Real.cos phi * qp.2 1 := by rfl

@[simp, grind =]
lemma heisenbergPhaseRotation_snd_2 (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (heisenbergPhaseRotation phi qp).2 2 = qp.2 2 := by rfl

@[simp]
theorem heisenbergPhaseRotation_zero
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergPhaseRotation 0 qp = qp := by
  ext : 1 <;> apply ext_euc3 <;> simp

/-- Additive group-action law for `heisenbergPhaseRotation`. -/
theorem heisenbergPhaseRotation_add (phi₁ phi₂ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergPhaseRotation (phi₁ + phi₂) qp =
      heisenbergPhaseRotation phi₁ (heisenbergPhaseRotation phi₂ qp) := by
  ext : 1 <;> apply ext_euc3 <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Cotangent rotations about the `z`-axis commute with cotangent parabolic dilations. -/
theorem heisenbergPhaseRotation_heisenbergPhaseDilation (phi lam : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergPhaseRotation phi (heisenbergPhaseDilation lam qp) =
      heisenbergPhaseDilation lam (heisenbergPhaseRotation phi qp) := by
  ext : 1 <;> apply ext_euc3 <;> simp <;> ring

/-- Under cotangent parabolic dilation with `0 < lam`, the Kepler–Heisenberg Hamiltonian scales
with degree `-2`: `H(δ_λ(q, p)) = λ⁻² H(q, p)`. -/
theorem keplerHeisenbergHamiltonian_heisenbergPhaseDilation {lam : ℝ} (hlam : 0 < lam)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    keplerHeisenbergHamiltonian (heisenbergPhaseDilation lam qp) =
      lam⁻¹ ^ 2 * keplerHeisenbergHamiltonian qp := by
  have hne : lam ≠ 0 := hlam.ne'
  have hPX : heisenbergHorizMomX (heisenbergPhaseDilation lam qp) =
      lam⁻¹ * heisenbergHorizMomX qp := by
    simp only [heisenbergHorizMomX_apply, heisenbergPhaseDilation_snd_0,
      heisenbergPhaseDilation_fst_1, heisenbergPhaseDilation_snd_2]
    field_simp [hne]
  have hPY : heisenbergHorizMomY (heisenbergPhaseDilation lam qp) =
      lam⁻¹ * heisenbergHorizMomY qp := by
    simp only [heisenbergHorizMomY_apply, heisenbergPhaseDilation_snd_1,
      heisenbergPhaseDilation_fst_0, heisenbergPhaseDilation_snd_2]
    field_simp [hne]
  have hD : heisenbergKoranyiFourth (heisenbergPhaseDilation lam qp).1 =
      (lam ^ 2) ^ 2 * heisenbergKoranyiFourth qp.1 := by
    simp only [heisenbergKoranyiFourth_apply, heisenbergPhaseDilation_fst_0,
      heisenbergPhaseDilation_fst_1, heisenbergPhaseDilation_fst_2]
    ring
  have hsq : √(heisenbergKoranyiFourth (heisenbergPhaseDilation lam qp).1) =
      lam ^ 2 * √(heisenbergKoranyiFourth qp.1) := by
    rw [hD, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  simp only [keplerHeisenbergHamiltonian_apply, heisenbergKineticEnergy_apply,
    heisenbergFollandPotential_apply, hPX, hPY, hsq]
  field_simp [hne, Real.pi_ne_zero]

/-- Vertical angular momentum is invariant under nonzero cotangent parabolic dilations. -/
theorem heisenbergAngularMomentum_heisenbergPhaseDilation {lam : ℝ} (hlam : lam ≠ 0)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergAngularMomentum (heisenbergPhaseDilation lam qp) =
      heisenbergAngularMomentum qp := by
  simp only [heisenbergAngularMomentum_apply, heisenbergPhaseDilation_fst_0,
    heisenbergPhaseDilation_fst_1, heisenbergPhaseDilation_snd_0, heisenbergPhaseDilation_snd_1]
  field_simp [hlam]

/-- Dilational momentum is invariant under nonzero cotangent parabolic dilations. -/
theorem heisenbergDilationalMomentum_heisenbergPhaseDilation {lam : ℝ} (hlam : lam ≠ 0)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergDilationalMomentum (heisenbergPhaseDilation lam qp) =
      heisenbergDilationalMomentum qp := by
  simp only [heisenbergDilationalMomentum_apply, heisenbergPhaseDilation_fst_0,
    heisenbergPhaseDilation_fst_1, heisenbergPhaseDilation_fst_2, heisenbergPhaseDilation_snd_0,
    heisenbergPhaseDilation_snd_1, heisenbergPhaseDilation_snd_2]
  field_simp [hlam]

/-- The Kepler–Heisenberg Hamiltonian is invariant under cotangent rotations about the
`z`-axis. -/
theorem keplerHeisenbergHamiltonian_heisenbergPhaseRotation (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    keplerHeisenbergHamiltonian (heisenbergPhaseRotation phi qp) =
      keplerHeisenbergHamiltonian qp := by
  have hcs : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  have hK : heisenbergKineticEnergy (heisenbergPhaseRotation phi qp) =
      heisenbergKineticEnergy qp := by
    simp only [heisenbergKineticEnergy_apply, heisenbergHorizMomX_apply,
      heisenbergHorizMomY_apply, heisenbergPhaseRotation_fst_0, heisenbergPhaseRotation_fst_1,
      heisenbergPhaseRotation_snd_0, heisenbergPhaseRotation_snd_1, heisenbergPhaseRotation_snd_2]
    linear_combination ((qp.2 0 - 1 / 2 * qp.1 1 * qp.2 2) ^ 2 +
      (qp.2 1 + 1 / 2 * qp.1 0 * qp.2 2) ^ 2) / 2 * hcs
  have hD : heisenbergKoranyiFourth (heisenbergPhaseRotation phi qp).1 =
      heisenbergKoranyiFourth qp.1 := by
    simp only [heisenbergKoranyiFourth_apply, heisenbergPhaseRotation_fst_0,
      heisenbergPhaseRotation_fst_1, heisenbergPhaseRotation_fst_2]
    have hr : (Real.cos phi * qp.1 0 - Real.sin phi * qp.1 1) ^ 2 +
        (Real.sin phi * qp.1 0 + Real.cos phi * qp.1 1) ^ 2 = qp.1 0 ^ 2 + qp.1 1 ^ 2 := by
      linear_combination (qp.1 0 ^ 2 + qp.1 1 ^ 2) * hcs
    rw [hr]
  simp only [keplerHeisenbergHamiltonian_apply, heisenbergFollandPotential_apply, hK, hD]

/-- Vertical angular momentum is invariant under cotangent rotations about the `z`-axis. -/
theorem heisenbergAngularMomentum_heisenbergPhaseRotation (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergAngularMomentum (heisenbergPhaseRotation phi qp) =
      heisenbergAngularMomentum qp := by
  simp only [heisenbergAngularMomentum_apply, heisenbergPhaseRotation_fst_0,
    heisenbergPhaseRotation_fst_1, heisenbergPhaseRotation_snd_0, heisenbergPhaseRotation_snd_1]
  linear_combination (qp.1 0 * qp.2 1 - qp.1 1 * qp.2 0) * Real.cos_sq_add_sin_sq phi

/-- Dilational momentum is invariant under cotangent rotations about the `z`-axis. -/
theorem heisenbergDilationalMomentum_heisenbergPhaseRotation (phi : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    heisenbergDilationalMomentum (heisenbergPhaseRotation phi qp) =
      heisenbergDilationalMomentum qp := by
  simp only [heisenbergDilationalMomentum_apply, heisenbergPhaseRotation_fst_0,
    heisenbergPhaseRotation_fst_1, heisenbergPhaseRotation_fst_2, heisenbergPhaseRotation_snd_0,
    heisenbergPhaseRotation_snd_1, heisenbergPhaseRotation_snd_2]
  linear_combination (qp.1 0 * qp.2 0 + qp.1 1 * qp.2 1) * Real.cos_sq_add_sin_sq phi

end Hamiltonian

/-! ### 3. Orbit Predicates, Discrete-Scale Self-Similarity, and Canonical Open Conjectures -/

section OrbitsAndConjectures

/-- `γ` is a collision-free integral curve of the canonical Kepler–Heisenberg Hamiltonian vector
field on a time set `s ⊆ ℝ`. -/
def IsKeplerHeisenbergOrbitOn
    (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, (γ t).1 ≠ 0 ∧
    HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
        keplerHeisenbergHamiltonian (γ t)) t

lemma isKeplerHeisenbergOrbitOn_def :
    IsKeplerHeisenbergOrbitOn = fun γ s ↦
      ∀ t ∈ s, (γ t).1 ≠ 0 ∧
        HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
            keplerHeisenbergHamiltonian (γ t)) t := by rfl

@[grind =]
lemma isKeplerHeisenbergOrbitOn_iff
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} :
    IsKeplerHeisenbergOrbitOn γ s ↔
      ∀ t ∈ s, (γ t).1 ≠ 0 ∧
        HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
            keplerHeisenbergHamiltonian (γ t)) t := Iff.rfl

/-- `(γ, I)` is a maximal collision-free Kepler–Heisenberg orbit if `I` is a nonempty open
interval (`IsOpen I ∧ I.Nonempty ∧ I.OrdConnected`), `γ` solves Hamilton's equations on `I` away
from `q = 0`, and any collision-free solution `δ` on an open interval `J` agreeing with `γ` on a
nonempty overlap `I ∩ J` satisfies `J ⊆ I`. -/
def IsMaximalKeplerHeisenbergOrbit
    (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ I.OrdConnected ∧ IsKeplerHeisenbergOrbitOn γ I ∧
    ∀ (J : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      IsOpen J → J.OrdConnected → (I ∩ J).Nonempty →
        IsKeplerHeisenbergOrbitOn δ J → Set.EqOn δ γ (I ∩ J) → J ⊆ I

lemma isMaximalKeplerHeisenbergOrbit_def :
    IsMaximalKeplerHeisenbergOrbit = fun γ I ↦
      IsOpen I ∧ I.Nonempty ∧ I.OrdConnected ∧ IsKeplerHeisenbergOrbitOn γ I ∧
        ∀ (J : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
          IsOpen J → J.OrdConnected → (I ∩ J).Nonempty →
            IsKeplerHeisenbergOrbitOn δ J → Set.EqOn δ γ (I ∩ J) → J ⊆ I := by rfl

@[grind =]
lemma isMaximalKeplerHeisenbergOrbit_iff
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    IsMaximalKeplerHeisenbergOrbit γ I ↔
      IsOpen I ∧ I.Nonempty ∧ I.OrdConnected ∧ IsKeplerHeisenbergOrbitOn γ I ∧
        ∀ (J : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
          IsOpen J → J.OrdConnected → (I ∩ J).Nonempty →
            IsKeplerHeisenbergOrbitOn δ J → Set.EqOn δ γ (I ∩ J) → J ⊆ I := Iff.rfl

/-- Any globally defined collision-free Kepler–Heisenberg orbit on `Set.univ` is automatically
maximal. -/
theorem isMaximalKeplerHeisenbergOrbit_univ_of_orbit
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hγ : IsKeplerHeisenbergOrbitOn γ Set.univ) :
    IsMaximalKeplerHeisenbergOrbit γ Set.univ :=
  ⟨isOpen_univ, Set.univ_nonempty, Set.ordConnected_univ, hγ,
    fun J _ _ _ _ _ _ ↦ Set.subset_univ J⟩

/-- Maximal time domain generated by geometric rescaling of a fundamental interval `[t₀, t₂]`
with scale ratio `lam^2`: all of `ℝ` when `lam = 1`, `(-∞, t_col)` with
`t_col = t₀ + (t₂ - t₀) / (1 - lam^2)` when `lam < 1`, and `(t_col, ∞)` when `1 < lam`. -/
def heisenbergSelfSimDomain (t₀ t₂ lam : ℝ) : Set ℝ :=
  if lam = 1 then Set.univ
  else if lam < 1 then Set.Iio (t₀ + (t₂ - t₀) / (1 - lam ^ 2))
  else Set.Ioi (t₀ + (t₂ - t₀) / (1 - lam ^ 2))

lemma heisenbergSelfSimDomain_def (t₀ t₂ lam : ℝ) :
    heisenbergSelfSimDomain t₀ t₂ lam =
      if lam = 1 then Set.univ
      else if lam < 1 then Set.Iio (t₀ + (t₂ - t₀) / (1 - lam ^ 2))
      else Set.Ioi (t₀ + (t₂ - t₀) / (1 - lam ^ 2)) := by rfl

@[simp]
lemma heisenbergSelfSimDomain_one (t₀ t₂ : ℝ) :
    heisenbergSelfSimDomain t₀ t₂ 1 = Set.univ := by
  rw [heisenbergSelfSimDomain_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

lemma heisenbergSelfSimDomain_of_lt_one {lam : ℝ} (t₀ t₂ : ℝ) (h : lam < 1) :
    heisenbergSelfSimDomain t₀ t₂ lam = Set.Iio (t₀ + (t₂ - t₀) / (1 - lam ^ 2)) := by
  rw [heisenbergSelfSimDomain_def, ite_eq_right_iff.mpr (fun h1 ↦ (h.ne h1).elim),
    ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]

lemma heisenbergSelfSimDomain_of_one_lt {lam : ℝ} (t₀ t₂ : ℝ) (h : 1 < lam) :
    heisenbergSelfSimDomain t₀ t₂ lam = Set.Ioi (t₀ + (t₂ - t₀) / (1 - lam ^ 2)) := by
  rw [heisenbergSelfSimDomain_def, ite_eq_right_iff.mpr (fun h1 ↦ (h.ne' h1).elim),
    ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr h.le hlt).elim)]

/-- The self-similarity domain equals all of `ℝ` if and only if the scale factor is `lam = 1`. -/
theorem heisenbergSelfSimDomain_eq_univ_iff (t₀ t₂ lam : ℝ) :
    heisenbergSelfSimDomain t₀ t₂ lam = Set.univ ↔ lam = 1 := by
  constructor
  · intro h
    by_contra hne
    rw [heisenbergSelfSimDomain_def, ite_eq_right_iff.mpr (fun h1 ↦ (hne h1).elim)] at h
    split_ifs at h
    · have hmem : t₀ + (t₂ - t₀) / (1 - lam ^ 2) ∈ Set.Iio (t₀ + (t₂ - t₀) / (1 - lam ^ 2)) :=
        h.symm ▸ Set.mem_univ _
      exact lt_irrefl _ hmem
    · have hmem : t₀ + (t₂ - t₀) / (1 - lam ^ 2) ∈ Set.Ioi (t₀ + (t₂ - t₀) / (1 - lam ^ 2)) :=
        h.symm ▸ Set.mem_univ _
      exact lt_irrefl _ hmem
  · rintro rfl
    exact heisenbergSelfSimDomain_one t₀ t₂

/-- Integer iteration index `n = ⌊ξ(t)⌋` counting how many fundamental domains separate `t` from
`[t₀, t₂]` under geometric time scaling by `lam^2`. -/
def heisenbergSelfSimIter (t₀ t₂ lam t : ℝ) : ℤ :=
  if lam = 1 then ⌊(t - t₀) / (t₂ - t₀)⌋
  else ⌊Real.log (1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀)) / (2 * Real.log lam)⌋

lemma heisenbergSelfSimIter_def (t₀ t₂ lam t : ℝ) :
    heisenbergSelfSimIter t₀ t₂ lam t =
      if lam = 1 then ⌊(t - t₀) / (t₂ - t₀)⌋
      else ⌊Real.log (1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀)) / (2 * Real.log lam)⌋ := by rfl

@[simp]
lemma heisenbergSelfSimIter_one (t₀ t₂ t : ℝ) :
    heisenbergSelfSimIter t₀ t₂ 1 t = ⌊(t - t₀) / (t₂ - t₀)⌋ := by
  rw [heisenbergSelfSimIter_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

lemma heisenbergSelfSimIter_of_ne_one {lam : ℝ} (t₀ t₂ t : ℝ) (h : lam ≠ 1) :
    heisenbergSelfSimIter t₀ t₂ lam t =
      ⌊Real.log (1 - (t - t₀) * (1 - lam ^ 2) / (t₂ - t₀)) / (2 * Real.log lam)⌋ := by
  rw [heisenbergSelfSimIter_def, ite_eq_right_iff.mpr (fun h1 ↦ (h h1).elim)]

/-- Fundamental-domain time reparametrization `τ(t) ∈ [t₀, t₂]` pulling an arbitrary time
`t ∈ heisenbergSelfSimDomain t₀ t₂ lam` back by `n = heisenbergSelfSimIter t₀ t₂ lam t` dilated
fundamental intervals. -/
def heisenbergSelfSimTau (t₀ t₂ lam t : ℝ) : ℝ :=
  let n := heisenbergSelfSimIter t₀ t₂ lam t
  if lam = 1 then t - (n : ℝ) * (t₂ - t₀)
  else t₀ + ((lam ^ 2)⁻¹ ^ n) * ((t - t₀) - (t₂ - t₀) * (1 - (lam ^ 2) ^ n) / (1 - lam ^ 2))

lemma heisenbergSelfSimTau_def (t₀ t₂ lam t : ℝ) :
    heisenbergSelfSimTau t₀ t₂ lam t =
      let n := heisenbergSelfSimIter t₀ t₂ lam t
      if lam = 1 then t - (n : ℝ) * (t₂ - t₀)
      else t₀ + ((lam ^ 2)⁻¹ ^ n) *
        ((t - t₀) - (t₂ - t₀) * (1 - (lam ^ 2) ^ n) / (1 - lam ^ 2)) := by rfl

@[simp]
lemma heisenbergSelfSimTau_one (t₀ t₂ t : ℝ) :
    heisenbergSelfSimTau t₀ t₂ 1 t = t - (heisenbergSelfSimIter t₀ t₂ 1 t : ℝ) * (t₂ - t₀) := by
  rw [heisenbergSelfSimTau_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

lemma heisenbergSelfSimTau_of_ne_one {lam : ℝ} (t₀ t₂ t : ℝ) (h : lam ≠ 1) :
    heisenbergSelfSimTau t₀ t₂ lam t =
      t₀ + ((lam ^ 2)⁻¹ ^ heisenbergSelfSimIter t₀ t₂ lam t) *
        ((t - t₀) - (t₂ - t₀) *
          (1 - (lam ^ 2) ^ heisenbergSelfSimIter t₀ t₂ lam t) / (1 - lam ^ 2)) := by
  rw [heisenbergSelfSimTau_def, ite_eq_right_iff.mpr (fun h1 ↦ (h h1).elim)]

/-- When `lam = 1` and `t₀ < t₂`, the reparametrized time `heisenbergSelfSimTau t₀ t₂ 1 t` lies in
`[t₀, t₂]` for every `t : ℝ`. -/
theorem heisenbergSelfSimTau_one_mem_Icc {t₀ t₂ : ℝ} (ht : t₀ < t₂) (t : ℝ) :
    heisenbergSelfSimTau t₀ t₂ 1 t ∈ Set.Icc t₀ t₂ := by
  rw [heisenbergSelfSimTau_one, heisenbergSelfSimIter_one]
  have hd : 0 < t₂ - t₀ := sub_pos.mpr ht
  have hle := (le_div_iff₀ hd).mp (Int.floor_le ((t - t₀) / (t₂ - t₀)))
  have hlt := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((t - t₀) / (t₂ - t₀)))
  exact ⟨by linarith, by linarith⟩

/-- Discrete-scale self-similarity of a phase-space curve `γ` on its domain `I`: there exist a
fundamental domain `[t₀, t₂] ⊆ I` (`t₀ < t₂`), a positive dilation factor `lam > 0`, and a
rotation angle `φ` such that `I = heisenbergSelfSimDomain t₀ t₂ lam` and `γ(t)` is obtained from
`γ(τ(t))` by rotating by `n φ` and dilating by `lam^n` with
`n = heisenbergSelfSimIter t₀ t₂ lam t`. -/
def IsSelfSimilarKeplerHeisenbergOrbit
    (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop :=
  ∃ (t₀ t₂ lam φ : ℝ),
    t₀ < t₂ ∧ 0 < lam ∧ Set.Icc t₀ t₂ ⊆ I ∧ I = heisenbergSelfSimDomain t₀ t₂ lam ∧
      ∀ t ∈ I,
        let n := heisenbergSelfSimIter t₀ t₂ lam t
        γ t = heisenbergPhaseDilation (lam ^ n)
          (heisenbergPhaseRotation ((n : ℝ) * φ) (γ (heisenbergSelfSimTau t₀ t₂ lam t)))

lemma isSelfSimilarKeplerHeisenbergOrbit_def :
    IsSelfSimilarKeplerHeisenbergOrbit = fun γ I ↦
      ∃ (t₀ t₂ lam φ : ℝ),
        t₀ < t₂ ∧ 0 < lam ∧ Set.Icc t₀ t₂ ⊆ I ∧ I = heisenbergSelfSimDomain t₀ t₂ lam ∧
          ∀ t ∈ I,
            let n := heisenbergSelfSimIter t₀ t₂ lam t
            γ t = heisenbergPhaseDilation (lam ^ n)
              (heisenbergPhaseRotation ((n : ℝ) * φ) (γ (heisenbergSelfSimTau t₀ t₂ lam t))) := by
  rfl

@[grind =]
lemma isSelfSimilarKeplerHeisenbergOrbit_iff
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    IsSelfSimilarKeplerHeisenbergOrbit γ I ↔
      ∃ (t₀ t₂ lam φ : ℝ),
        t₀ < t₂ ∧ 0 < lam ∧ Set.Icc t₀ t₂ ⊆ I ∧ I = heisenbergSelfSimDomain t₀ t₂ lam ∧
          ∀ t ∈ I,
            let n := heisenbergSelfSimIter t₀ t₂ lam t
            γ t = heisenbergPhaseDilation (lam ^ n)
              (heisenbergPhaseRotation ((n : ℝ) * φ) (γ (heisenbergSelfSimTau t₀ t₂ lam t))) :=
  Iff.rfl

/-- Every periodic phase-space trajectory `γ` of positive period `T > 0` satisfies
`IsSelfSimilarKeplerHeisenbergOrbit γ Set.univ` with unit dilation factor `lam = 1` and zero
rotation angle `φ = 0`. -/
theorem isSelfSimilarKeplerHeisenbergOrbit_of_periodic
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic γ T) :
    IsSelfSimilarKeplerHeisenbergOrbit γ Set.univ := by
  refine ⟨0, T, 1, 0, hT, zero_lt_one, Set.subset_univ _, (heisenbergSelfSimDomain_one 0 T).symm,
    fun t _ ↦ ?_⟩
  simp only [one_zpow, mul_zero, heisenbergPhaseRotation_zero, heisenbergPhaseDilation_one,
    heisenbergSelfSimTau_one, sub_zero]
  simpa [zsmul_eq_mul] using (hper.sub_zsmul_eq (heisenbergSelfSimIter 0 T 1 t)).symm

/-- No global curve `γ` on `Set.univ` with continuous, unbounded vertical momentum `p_z(t)` can
be self-similar on `Set.univ`: global existence forces `lam = 1`, which restricts `p_z(t)` to its
values on a compact fundamental interval `[t₀, t₂]`. -/
theorem not_isSelfSimilarKeplerHeisenbergOrbit_of_unbounded_pz
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hcont : Continuous fun t ↦ (γ t).2 2)
    (hunb : ∀ M : ℝ, ∃ t : ℝ, M < |(γ t).2 2|) :
    ¬ IsSelfSimilarKeplerHeisenbergOrbit γ Set.univ := by
  rintro ⟨t₀, t₂, lam, φ, ht, _, _, hdom, hsim⟩
  have hlam : lam = 1 := (heisenbergSelfSimDomain_eq_univ_iff t₀ t₂ lam).mp hdom.symm
  subst hlam
  have hne : (Set.Icc t₀ t₂).Nonempty := ⟨t₀, Set.left_mem_Icc.mpr ht.le⟩
  obtain ⟨s₀, _, hs₀⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_abs.comp hcont).continuousOn
  obtain ⟨t, ht_gt⟩ := hunb |(γ s₀).2 2|
  have hτ : heisenbergSelfSimTau t₀ t₂ 1 t ∈ Set.Icc t₀ t₂ :=
    heisenbergSelfSimTau_one_mem_Icc ht t
  have hpz : (γ t).2 2 = (γ (heisenbergSelfSimTau t₀ t₂ 1 t)).2 2 := by
    have hgt := hsim t (Set.mem_univ t)
    have hproj :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.2 2) hgt
    simpa using hproj
  have hle : |(γ t).2 2| ≤ |(γ s₀).2 2| := by
    rw [hpz]
    exact hs₀ hτ
  linarith

/-- **Kepler–Heisenberg Oscillatory Conjecture** (Dods–Shanbrom 2021): every maximal
collision-free zero-energy Kepler–Heisenberg orbit `(γ, I)` avoiding the vertical `z`-axis
(`x(t)^2 + y(t)^2 ≠ 0` on `I`) and not identically confined to the horizontal plane `{z = 0}` has
oscillatory vertical coordinate `z(t)` on `I`. -/
def KeplerHeisenbergOscillatoryConjecture : Prop :=
  ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
    IsMaximalKeplerHeisenbergOrbit γ I →
    (∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0) →
    (∀ t ∈ I, (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 ≠ 0) →
    (∃ t ∈ I, (γ t).1 2 ≠ 0) →
    IsOscillatoryOn (fun t ↦ (γ t).1 2) I

lemma keplerHeisenbergOscillatoryConjecture_def :
    KeplerHeisenbergOscillatoryConjecture =
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
        IsMaximalKeplerHeisenbergOrbit γ I →
        (∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0) →
        (∀ t ∈ I, (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 ≠ 0) →
        (∃ t ∈ I, (γ t).1 2 ≠ 0) →
        IsOscillatoryOn (fun t ↦ (γ t).1 2) I := by rfl

@[grind =]
lemma keplerHeisenbergOscillatoryConjecture_iff :
    KeplerHeisenbergOscillatoryConjecture ↔
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
        IsMaximalKeplerHeisenbergOrbit γ I →
        (∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0) →
        (∀ t ∈ I, (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 ≠ 0) →
        (∃ t ∈ I, (γ t).1 2 ≠ 0) →
        IsOscillatoryOn (fun t ↦ (γ t).1 2) I := Iff.rfl

/-- Conditional on `KeplerHeisenbergOscillatoryConjecture`, every non-planar maximal zero-energy
orbit avoiding the `z`-axis admits at least three strictly ordered zeros `t₀ < t₁ < t₂` of `z(t)`
in `I`. -/
theorem exists_three_zeros_of_oscillatoryConjecture
    (hconj : KeplerHeisenbergOscillatoryConjecture)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hmax : IsMaximalKeplerHeisenbergOrbit γ I)
    (hH : ∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0)
    (hnoZ : ∀ t ∈ I, (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 ≠ 0)
    (hnonplanar : ∃ t ∈ I, (γ t).1 2 ≠ 0) :
    ∃ t₀ t₁ t₂ : ℝ,
      t₀ ∈ I ∧ t₁ ∈ I ∧ t₂ ∈ I ∧ t₀ < t₁ ∧ t₁ < t₂ ∧
        (γ t₀).1 2 = 0 ∧ (γ t₁).1 2 = 0 ∧ (γ t₂).1 2 = 0 :=
  (hconj γ I hmax hH hnoZ hnonplanar).exists_three_zeros

/-- **Kepler–Heisenberg Zero-Energy Self-Similarity Conjecture** (Montgomery–Shanbrom 2015,
Dods–Shanbrom 2021): every maximal collision-free zero-energy Kepler–Heisenberg orbit `(γ, I)` is
self-similar on `I`. -/
def KeplerHeisenbergSelfSimilarityConjecture : Prop :=
  ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
    IsMaximalKeplerHeisenbergOrbit γ I →
    (∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0) →
    IsSelfSimilarKeplerHeisenbergOrbit γ I

lemma keplerHeisenbergSelfSimilarityConjecture_def :
    KeplerHeisenbergSelfSimilarityConjecture =
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
        IsMaximalKeplerHeisenbergOrbit γ I →
        (∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0) →
        IsSelfSimilarKeplerHeisenbergOrbit γ I := by rfl

@[grind =]
lemma keplerHeisenbergSelfSimilarityConjecture_iff :
    KeplerHeisenbergSelfSimilarityConjecture ↔
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
        IsMaximalKeplerHeisenbergOrbit γ I →
        (∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0) →
        IsSelfSimilarKeplerHeisenbergOrbit γ I := Iff.rfl

/-- **Kepler–Heisenberg `z`-Axis Bifurcation Conjecture** (Dods–Shanbrom 2021): a maximal
collision-free zero-energy Kepler–Heisenberg orbit `(γ, I)` intersecting the vertical `z`-axis at
some `t₀ ∈ I` bifurcates at `|J| = 1 / (2 √π)`: if `|J| < 1 / (2 √π)`, `z(t)` is oscillatory and
`γ` is self-similar on `I`; if `|J| > 1 / (2 √π)`, `z(t)` is strictly monotone and `γ` is
self-similar on `I`. -/
def KeplerHeisenbergZAxisBifurcationConjecture : Prop :=
  ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) (t₀ : ℝ),
    IsMaximalKeplerHeisenbergOrbit γ I →
    (∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0) →
    t₀ ∈ I →
    (γ t₀).1 0 = 0 ∧ (γ t₀).1 1 = 0 →
    ((|heisenbergDilationalMomentum (γ t₀)| < 1 / (2 * √Real.pi) →
        IsOscillatoryOn (fun t ↦ (γ t).1 2) I ∧ IsSelfSimilarKeplerHeisenbergOrbit γ I) ∧
     (1 / (2 * √Real.pi) < |heisenbergDilationalMomentum (γ t₀)| →
        (StrictMonoOn (fun t ↦ (γ t).1 2) I ∨ StrictAntiOn (fun t ↦ (γ t).1 2) I) ∧
          IsSelfSimilarKeplerHeisenbergOrbit γ I))

lemma keplerHeisenbergZAxisBifurcationConjecture_def :
    KeplerHeisenbergZAxisBifurcationConjecture =
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) (t₀ : ℝ),
        IsMaximalKeplerHeisenbergOrbit γ I →
        (∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0) →
        t₀ ∈ I →
        (γ t₀).1 0 = 0 ∧ (γ t₀).1 1 = 0 →
        ((|heisenbergDilationalMomentum (γ t₀)| < 1 / (2 * √Real.pi) →
            IsOscillatoryOn (fun t ↦ (γ t).1 2) I ∧ IsSelfSimilarKeplerHeisenbergOrbit γ I) ∧
         (1 / (2 * √Real.pi) < |heisenbergDilationalMomentum (γ t₀)| →
            (StrictMonoOn (fun t ↦ (γ t).1 2) I ∨ StrictAntiOn (fun t ↦ (γ t).1 2) I) ∧
              IsSelfSimilarKeplerHeisenbergOrbit γ I)) := by rfl

@[grind =]
lemma keplerHeisenbergZAxisBifurcationConjecture_iff :
    KeplerHeisenbergZAxisBifurcationConjecture ↔
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) (t₀ : ℝ),
        IsMaximalKeplerHeisenbergOrbit γ I →
        (∀ t ∈ I, keplerHeisenbergHamiltonian (γ t) = 0) →
        t₀ ∈ I →
        (γ t₀).1 0 = 0 ∧ (γ t₀).1 1 = 0 →
        ((|heisenbergDilationalMomentum (γ t₀)| < 1 / (2 * √Real.pi) →
            IsOscillatoryOn (fun t ↦ (γ t).1 2) I ∧ IsSelfSimilarKeplerHeisenbergOrbit γ I) ∧
         (1 / (2 * √Real.pi) < |heisenbergDilationalMomentum (γ t₀)| →
            (StrictMonoOn (fun t ↦ (γ t).1 2) I ∨ StrictAntiOn (fun t ↦ (γ t).1 2) I) ∧
              IsSelfSimilarKeplerHeisenbergOrbit γ I)) := Iff.rfl

end OrbitsAndConjectures

end PaperLib.Dynamics
