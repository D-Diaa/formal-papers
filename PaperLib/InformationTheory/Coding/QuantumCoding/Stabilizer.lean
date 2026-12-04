module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.Coding.QuantumCoding.Basic
public import PaperLib.InformationTheory.Coding.QuantumCoding.Subspace
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.FieldTheory.Finite.Four
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Hermitian Stabilizer Construction, Quantum Singleton and Hamming Bounds, and Propagation Rules

This module builds on `PaperLib.InformationTheory.Coding.QuantumCoding.Basic` and
`PaperLib.InformationTheory.Coding.QuantumCoding.Subspace` to establish the Ketkar Hermitian
stabilizer construction, the Hermitian quantum Singleton and pure quantum Hamming bounds, QECC
propagation rules, and concrete `ZMod 2` stabilizer witnesses under standard Lean axioms:

1. **Ketkar Hermitian construction (`PaperLib.QuantumCoding.exists_isotropic_of_galoisDual_le`,
   `PaperLib.QuantumCoding.exists_isQECC_of_galoisDual_le`,
   `PaperLib.QuantumCoding.exists_isPureQECC_of_galoisDual_le`,
   `PaperLib.QuantumCoding.exists_isQECC_and_not_isPureQECC_of_galoisDual_le`)**: lifting a
   Hermitian dual-containing `E`-linear code `(σ : E ≃+* E).galoisDual C ≤ C` over a quadratic
   extension `E / F` to an isotropic `ZMod p`-subspace `S₀ ≤ symplecticTraceOrth p S₀` whose
   stabilizer code is an `[[n, 2 * finrank E C - n, d]]_q` QECC (pure when `d ≤ wt(C)`, and
   impure when `(σ : E ≃+* E).galoisDual C` contains a nonzero word of weight `< d`).
2. **Hermitian Singleton and Pure Hamming Bounds
   (`PaperLib.QuantumCoding.hermitian_quantum_singleton_bound`,
   `PaperLib.QuantumCoding.pure_quantum_hamming_bound`)**:
   `(2 * Module.finrank E C - n) + 2 * d - 2 ≤ n` for Hermitian dual-containing linear codes
   (`1 ≤ n`), and the sphere-packing bound
   `|F| ^ k * |{ab | symplecticWeight ab.1 ab.2 ≤ t}| ≤ |F| ^ n` for pure `[[n, k, d]]_q` QECCs
   when `2 * t < d`.
3. **Propagation rules (`PaperLib.QuantumCoding.exists_isQECC_sub_one`,
   `PaperLib.QuantumCoding.exists_isPureQECC_sub_one`,
   `PaperLib.QuantumCoding.exists_isQECC_length_succ`,
   `PaperLib.QuantumCoding.exists_stabilizer_isQECC_length_succ`)**: dimension reduction
   `[[n, k - 1, d]]_q` by passing to a subspace, and length extension `[[n + 1, k, d]]_q` both
   generally via appending `|0⟩` and at the isotropic stabilizer level via a phase-only
   stabilizer generator.
4. **Concrete `ZMod 2` witnesses (`PaperLib.QuantumCoding.exists_five_qubit_pure_qecc`,
   `PaperLib.QuantumCoding.exists_seven_qubit_impure_qecc`,
   `PaperLib.QuantumCoding.not_exists_two_qubit_pure_qecc_zero_three`)**: the pure `[[5, 1, 3]]_2`
   five-qubit code, an impure `[[7, 1, 3]]_2` stabilizer QECC separating `IsQECC` from
   `IsPureQECC`, and impossibility of a pure `[[2, 0, 3]]_2` QECC via the pure Hamming bound.

## Main declarations

- `PaperLib.QuantumCoding.exists_isotropic_of_galoisDual_le`,
  `PaperLib.QuantumCoding.exists_isQECC_of_galoisDual_le`,
  `PaperLib.QuantumCoding.exists_isPureQECC_of_galoisDual_le`,
  `PaperLib.QuantumCoding.exists_isQECC_and_not_isPureQECC_of_galoisDual_le`.
- `PaperLib.QuantumCoding.hermitian_quantum_singleton_bound`,
  `PaperLib.QuantumCoding.pure_quantum_hamming_bound`.
- `PaperLib.QuantumCoding.exists_isQECC_sub_one`,
  `PaperLib.QuantumCoding.exists_isPureQECC_sub_one`,
  `PaperLib.QuantumCoding.exists_isQECC_length_succ`,
  `PaperLib.QuantumCoding.exists_stabilizer_isQECC_length_succ`.
- `PaperLib.QuantumCoding.exists_five_qubit_pure_qecc`,
  `PaperLib.QuantumCoding.exists_seven_qubit_impure_qecc`,
  `PaperLib.QuantumCoding.not_exists_two_qubit_pure_qecc_zero_three`.
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.QuantumCoding

/-! ### Ketkar Hermitian Construction -/

section HermitianConstruction

private lemma exists_trace_F_ne_zero {p : ℕ} [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] :
    ∃ y : F, Algebra.trace (ZMod p) F y ≠ 0 := by
  obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := ZMod p) (L := F) 1
  exact ⟨y, by simp [hy]⟩

private noncomputable def ketkarCoordEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (n : ℕ)
    {θ : E} (hθ : θ ∉ Set.range (algebraMap F E)) :
    (Fin n → E) ≃ₗ[F] ((Fin n → F) × (Fin n → F)) :=
  let Δ : E := θ - σ θ
  have hΔ : Δ ≠ 0 := fun h ↦
    Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ (by linear_combination -h)
  have hσ2 : ∀ z : E, σ (σ z) = z := fun z ↦
    congrArg (fun f : E ≃ₐ[F] E ↦ f z) (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ)
  have hσΔ : σ Δ = -Δ := by simp only [Δ, map_sub, hσ2]; ring
  have hb_mem : ∀ z : E, (z - σ z) / Δ ∈ Set.range (algebraMap F E) := fun z ↦ by
    rw [Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F E hσ]
    rw [map_div₀, map_sub, hσ2, hσΔ, div_neg, ← neg_div, neg_sub]
  have ha_mem : ∀ z : E, z - ((z - σ z) / Δ) * θ ∈ Set.range (algebraMap F E) := fun z ↦ by
    rw [Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F E hσ]
    have hfix : σ ((z - σ z) / Δ) = (z - σ z) / Δ :=
      (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F E hσ).mp (hb_mem z)
    rw [map_sub, map_mul, hfix]
    have hdiff : σ θ = θ - Δ := by simp [Δ]
    rw [hdiff]
    field_simp [hΔ]
    ring
  let bFun : E →ₗ[F] F :=
    { toFun := fun z ↦ Classical.choose (hb_mem z)
      map_add' := fun z₁ z₂ ↦ by
        apply FaithfulSMul.algebraMap_injective F E
        calc algebraMap F E (Classical.choose (hb_mem (z₁ + z₂)))
            = (z₁ + z₂ - σ (z₁ + z₂)) / Δ := Classical.choose_spec (hb_mem (z₁ + z₂))
          _ = (z₁ - σ z₁) / Δ + (z₂ - σ z₂) / Δ := by rw [map_add]; ring
          _ = algebraMap F E (Classical.choose (hb_mem z₁)) +
                algebraMap F E (Classical.choose (hb_mem z₂)) := by
              rw [Classical.choose_spec (hb_mem z₁), Classical.choose_spec (hb_mem z₂)]
          _ = algebraMap F E (Classical.choose (hb_mem z₁) + Classical.choose (hb_mem z₂)) :=
              (map_add _ _ _).symm
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, smul_eq_mul]
        apply FaithfulSMul.algebraMap_injective F E
        calc algebraMap F E (Classical.choose (hb_mem (c • z)))
            = (c • z - σ (c • z)) / Δ := Classical.choose_spec (hb_mem (c • z))
          _ = algebraMap F E c * ((z - σ z) / Δ) := by
              rw [Algebra.smul_def, map_mul, σ.commutes c]; ring
          _ = algebraMap F E c * algebraMap F E (Classical.choose (hb_mem z)) := by
              rw [Classical.choose_spec (hb_mem z)]
          _ = algebraMap F E (c * Classical.choose (hb_mem z)) := (map_mul _ _ _).symm }
  let aFun : E →ₗ[F] F :=
    { toFun := fun z ↦ Classical.choose (ha_mem z)
      map_add' := fun z₁ z₂ ↦ by
        apply FaithfulSMul.algebraMap_injective F E
        calc algebraMap F E (Classical.choose (ha_mem (z₁ + z₂)))
            = z₁ + z₂ - ((z₁ + z₂ - σ (z₁ + z₂)) / Δ) * θ :=
              Classical.choose_spec (ha_mem (z₁ + z₂))
          _ = (z₁ - ((z₁ - σ z₁) / Δ) * θ) + (z₂ - ((z₂ - σ z₂) / Δ) * θ) := by
              rw [map_add]; ring
          _ = algebraMap F E (Classical.choose (ha_mem z₁)) +
                algebraMap F E (Classical.choose (ha_mem z₂)) := by
              rw [Classical.choose_spec (ha_mem z₁), Classical.choose_spec (ha_mem z₂)]
          _ = algebraMap F E (Classical.choose (ha_mem z₁) + Classical.choose (ha_mem z₂)) :=
              (map_add _ _ _).symm
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, smul_eq_mul]
        apply FaithfulSMul.algebraMap_injective F E
        calc algebraMap F E (Classical.choose (ha_mem (c • z)))
            = c • z - ((c • z - σ (c • z)) / Δ) * θ := Classical.choose_spec (ha_mem (c • z))
          _ = algebraMap F E c * (z - ((z - σ z) / Δ) * θ) := by
              rw [Algebra.smul_def, map_mul, σ.commutes c]; ring
          _ = algebraMap F E c * algebraMap F E (Classical.choose (ha_mem z)) := by
              rw [Classical.choose_spec (ha_mem z)]
          _ = algebraMap F E (c * Classical.choose (ha_mem z)) := (map_mul _ _ _).symm }
  { toFun := fun u ↦ (fun j ↦ aFun (u j), fun j ↦ bFun (u j))
    map_add' := fun u v ↦ by ext j <;> simp
    map_smul' := fun c u ↦ by ext j <;> simp
    invFun := fun ab j ↦ algebraMap F E (ab.1 j) + algebraMap F E (ab.2 j) * θ
    left_inv := fun u ↦ by
      ext j
      change algebraMap F E (aFun (u j)) + algebraMap F E (bFun (u j)) * θ = u j
      have ha : algebraMap F E (aFun (u j)) = u j - ((u j - σ (u j)) / Δ) * θ :=
        Classical.choose_spec (ha_mem (u j))
      have hb : algebraMap F E (bFun (u j)) = (u j - σ (u j)) / Δ :=
        Classical.choose_spec (hb_mem (u j))
      rw [ha, hb]
      ring
    right_inv := fun ab ↦ by
      ext j
      · let z : E := algebraMap F E (ab.1 j) + algebraMap F E (ab.2 j) * θ
        change aFun z = ab.1 j
        apply FaithfulSMul.algebraMap_injective F E
        have ha : algebraMap F E (aFun z) = z - ((z - σ z) / Δ) * θ :=
          Classical.choose_spec (ha_mem z)
        rw [ha]
        simp only [z, map_add, map_mul, σ.commutes]
        have hdiff : θ - σ θ = Δ := rfl
        calc algebraMap F E (ab.1 j) + algebraMap F E (ab.2 j) * θ -
              ((algebraMap F E (ab.1 j) + algebraMap F E (ab.2 j) * θ -
                (algebraMap F E (ab.1 j) + algebraMap F E (ab.2 j) * σ θ)) / Δ) * θ
            = algebraMap F E (ab.1 j) + algebraMap F E (ab.2 j) * θ -
                ((algebraMap F E (ab.2 j) * (θ - σ θ)) / Δ) * θ := by ring
          _ = algebraMap F E (ab.1 j) := by rw [hdiff, mul_div_cancel_right₀ _ hΔ]; ring
      · let z : E := algebraMap F E (ab.1 j) + algebraMap F E (ab.2 j) * θ
        change bFun z = ab.2 j
        apply FaithfulSMul.algebraMap_injective F E
        have hb : algebraMap F E (bFun z) = (z - σ z) / Δ :=
          Classical.choose_spec (hb_mem z)
        rw [hb]
        simp only [z, map_add, map_mul, σ.commutes]
        have hdiff : θ - σ θ = Δ := rfl
        calc (algebraMap F E (ab.1 j) + algebraMap F E (ab.2 j) * θ -
              (algebraMap F E (ab.1 j) + algebraMap F E (ab.2 j) * σ θ)) / Δ
            = (algebraMap F E (ab.2 j) * (θ - σ θ)) / Δ := by ring
          _ = algebraMap F E (ab.2 j) := by rw [hdiff, mul_div_cancel_right₀ _ hΔ] }

private lemma symplecticWeight_ketkarCoordEquiv {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) {n : ℕ} {θ : E} (hθ : θ ∉ Set.range (algebraMap F E))
    (u : Fin n → E) :
    symplecticWeight (ketkarCoordEquiv σ hσ n hθ u).1 (ketkarCoordEquiv σ hσ n hθ u).2 =
      hammingNorm u := by
  let φ := ketkarCoordEquiv σ hσ n hθ
  have hΔ : θ - σ θ ≠ 0 := by
    intro h
    exact Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ
      (by linear_combination -h)
  rw [symplecticWeight_def, hammingNorm]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  have hcoord : u j = algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * θ :=
    (congrFun (φ.left_inv u) j).symm
  rw [← not_iff_not]
  push Not
  constructor
  · rintro ⟨ha, hb⟩
    rw [hcoord, ha, hb, map_zero, zero_mul, add_zero]
  · intro hu0
    rw [hu0] at hcoord
    have hσu : 0 = algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * σ θ := by
      have hmap := congrArg σ hcoord
      simpa [σ.commutes] using hmap
    have hdiff : algebraMap F E ((φ u).2 j) * (θ - σ θ) = 0 := by
      linear_combination hσu - hcoord
    have hb0 : (φ u).2 j = 0 :=
      FaithfulSMul.algebraMap_injective F E (by
        rw [map_zero]
        exact (mul_eq_zero.mp hdiff).resolve_right hΔ)
    have ha0 : (φ u).1 j = 0 :=
      FaithfulSMul.algebraMap_injective F E (by
        rw [map_zero]
        simpa [hb0] using hcoord.symm)
    exact ⟨ha0, hb0⟩

private lemma quditSymplecticTrace_ketkarCoordEquiv {p : ℕ} [Fact p.Prime] {F E : Type*}
    [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra (ZMod p) F]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) {n : ℕ} {θ : E} (hθ : θ ∉ Set.range (algebraMap F E))
    (u v : Fin n → E) :
    Matrix.quditSymplecticTrace p (ketkarCoordEquiv σ hσ n hθ v).1
        (ketkarCoordEquiv σ hσ n hθ u).2 -
      Matrix.quditSymplecticTrace p (ketkarCoordEquiv σ hσ n hθ u).1
        (ketkarCoordEquiv σ hσ n hθ v).2 =
      Algebra.trace (ZMod p) F (Algebra.trace F E ((θ - σ θ)⁻¹ * ∑ j : Fin n, u j * σ (v j))) := by
  let φ := ketkarCoordEquiv σ hσ n hθ
  let Δ := θ - σ θ
  have hΔ : Δ ≠ 0 := by
    intro h
    exact Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ
      (by linear_combination -h)
  have hσ2 : ∀ z : E, σ (σ z) = z := fun z ↦
    congrArg (fun f : E ≃ₐ[F] E ↦ f z) (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ)
  have hσΔ : σ Δ = -Δ := by simp only [Δ, map_sub, hσ2]; ring
  have hterm : ∀ j : Fin n,
      Δ⁻¹ * (u j * σ (v j)) + -(Δ⁻¹) * (σ (u j) * v j) =
        algebraMap F E ((φ v).1 j) * algebraMap F E ((φ u).2 j) -
          algebraMap F E ((φ u).1 j) * algebraMap F E ((φ v).2 j) := fun j ↦ by
    have hu : u j = algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * θ :=
      (congrFun (φ.left_inv u) j).symm
    have hv : v j = algebraMap F E ((φ v).1 j) + algebraMap F E ((φ v).2 j) * θ :=
      (congrFun (φ.left_inv v) j).symm
    have hσu : σ (u j) = algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * σ θ := by
      rw [hu, map_add, map_mul, σ.commutes, σ.commutes]
    have hσv : σ (v j) = algebraMap F E ((φ v).1 j) + algebraMap F E ((φ v).2 j) * σ θ := by
      rw [hv, map_add, map_mul, σ.commutes, σ.commutes]
    rw [hσu, hσv, hu, hv]
    have hnum :
        (algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * θ) *
            (algebraMap F E ((φ v).1 j) + algebraMap F E ((φ v).2 j) * σ θ) -
          (algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * σ θ) *
            (algebraMap F E ((φ v).1 j) + algebraMap F E ((φ v).2 j) * θ) =
          (algebraMap F E ((φ v).1 j) * algebraMap F E ((φ u).2 j) -
            algebraMap F E ((φ u).1 j) * algebraMap F E ((φ v).2 j)) * Δ := by
      simp only [Δ]; ring
    calc Δ⁻¹ * ((algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * θ) *
            (algebraMap F E ((φ v).1 j) + algebraMap F E ((φ v).2 j) * σ θ)) +
          -(Δ⁻¹) * ((algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * σ θ) *
            (algebraMap F E ((φ v).1 j) + algebraMap F E ((φ v).2 j) * θ))
        = Δ⁻¹ * ((algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * θ) *
            (algebraMap F E ((φ v).1 j) + algebraMap F E ((φ v).2 j) * σ θ) -
          (algebraMap F E ((φ u).1 j) + algebraMap F E ((φ u).2 j) * σ θ) *
            (algebraMap F E ((φ v).1 j) + algebraMap F E ((φ v).2 j) * θ)) := by ring
      _ = Δ⁻¹ * ((algebraMap F E ((φ v).1 j) * algebraMap F E ((φ u).2 j) -
            algebraMap F E ((φ u).1 j) * algebraMap F E ((φ v).2 j)) * Δ) := by rw [hnum]
      _ = algebraMap F E ((φ v).1 j) * algebraMap F E ((φ u).2 j) -
            algebraMap F E ((φ u).1 j) * algebraMap F E ((φ v).2 j) := by
          rw [← mul_assoc, mul_comm Δ⁻¹ _, mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
  have htrE : algebraMap F E (Algebra.trace F E (Δ⁻¹ * ∑ j : Fin n, u j * σ (v j))) =
      algebraMap F E (∑ j : Fin n,
        ((φ v).1 j * (φ u).2 j - (φ u).1 j * (φ v).2 j)) := by
    calc algebraMap F E (Algebra.trace F E (Δ⁻¹ * ∑ j : Fin n, u j * σ (v j)))
        = Δ⁻¹ * ∑ j : Fin n, u j * σ (v j) + σ (Δ⁻¹ * ∑ j : Fin n, u j * σ (v j)) :=
          Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ _
      _ = Δ⁻¹ * ∑ j : Fin n, u j * σ (v j) + -(Δ⁻¹) * ∑ j : Fin n, σ (u j) * v j := by
          rw [map_mul, map_inv₀, hσΔ, inv_neg, map_sum]
          congr 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, hσ2]
      _ = ∑ j : Fin n, (Δ⁻¹ * (u j * σ (v j)) + -(Δ⁻¹) * (σ (u j) * v j)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ j : Fin n, (algebraMap F E ((φ v).1 j) * algebraMap F E ((φ u).2 j) -
            algebraMap F E ((φ u).1 j) * algebraMap F E ((φ v).2 j)) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = algebraMap F E (∑ j : Fin n, ((φ v).1 j * (φ u).2 j - (φ u).1 j * (φ v).2 j)) := by
          simp [map_sum, map_sub, map_mul]
  have htrF := FaithfulSMul.algebraMap_injective F E htrE
  rw [htrF, map_sum]
  simp only [map_sub, Finset.sum_sub_distrib, Matrix.quditSymplecticTrace_def]
  rfl

/-- **Isotropic Ketkar lifting theorem**: given a quadratic extension `E / F` with nontrivial
automorphism `σ : E ≃ₐ[F] E` and a Hermitian dual-containing code `C ≤ Fin n → E`
(`(σ : E ≃+* E).galoisDual C ≤ C`), there exists an isotropic `ZMod p`-subspace
`S₀ ≤ symplecticTraceOrth p S₀` such that:
- `Fintype.card F ^ n / Nat.card S₀ = Fintype.card F ^ (2 * Module.finrank E C - n)`;
- every `(a, b) ∈ symplecticTraceOrth p S₀ \ S₀` satisfies `d ≤ symplecticWeight a b` whenever
  every `x ∈ C \ (σ : E ≃+* E).galoisDual C` has `d ≤ hammingNorm x`;
- every nonzero `(a, b) ∈ symplecticTraceOrth p S₀` satisfies `d ≤ symplecticWeight a b` whenever
  every nonzero `x ∈ C` has `d ≤ hammingNorm x`; and
- `S₀` contains a nonzero element of symplectic weight `< d` whenever `(σ : E ≃+* E).galoisDual C`
  contains a nonzero word of Hamming norm `< d`. -/
theorem exists_isotropic_of_galoisDual_le
    {p : ℕ} [Fact p.Prime] {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra (ZMod p) F] (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) {n d : ℕ}
    (C : Submodule E (Fin n → E)) (hdual : (σ : E ≃+* E).galoisDual C ≤ C) :
    ∃ S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F)),
      S₀ ≤ symplecticTraceOrth p S₀ ∧
      Fintype.card F ^ n / Nat.card S₀ = Fintype.card F ^ (2 * Module.finrank E C - n) ∧
      ((∀ x ∈ C, x ∉ (σ : E ≃+* E).galoisDual C → d ≤ hammingNorm x) →
        ∀ a b : Fin n → F, (a, b) ∈ symplecticTraceOrth p S₀ → (a, b) ∉ S₀ →
          d ≤ symplecticWeight a b) ∧
      ((∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) →
        ∀ a b : Fin n → F, (a, b) ∈ symplecticTraceOrth p S₀ → (a, b) ≠ 0 →
          d ≤ symplecticWeight a b) ∧
      ((∃ x ∈ (σ : E ≃+* E).galoisDual C, 0 < hammingNorm x ∧ hammingNorm x < d) →
        ∃ ab ∈ S₀, 0 < symplecticWeight ab.1 ab.2 ∧ symplecticWeight ab.1 ab.2 < d) := by
  classical
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
  let φ := ketkarCoordEquiv σ hσ n hθ
  let D : Submodule E (Fin n → E) := (σ : E ≃+* E).galoisDual C
  let S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F)) :=
    ((D.restrictScalars F).map φ.toLinearMap).restrictScalars (ZMod p)
  let C₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F)) :=
    ((C.restrictScalars F).map φ.toLinearMap).restrictScalars (ZMod p)
  have hmemS₀ : ∀ u : Fin n → E, φ u ∈ S₀ ↔ u ∈ D := fun u ↦ by
    change φ u ∈ (D.restrictScalars F).map φ.toLinearMap ↔ u ∈ D
    rw [Submodule.mem_map]
    exact ⟨fun ⟨w, hw, hweq⟩ ↦ (φ.injective hweq) ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
  have hmemC₀ : ∀ u : Fin n → E, φ u ∈ C₀ ↔ u ∈ C := fun u ↦ by
    change φ u ∈ (C.restrictScalars F).map φ.toLinearMap ↔ u ∈ C
    rw [Submodule.mem_map]
    exact ⟨fun ⟨w, hw, hweq⟩ ↦ (φ.injective hweq) ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
  let Δ := θ - σ θ
  have hΔ : Δ ≠ 0 := by
    intro h
    exact Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ
      (by linear_combination -h)
  have hσ2 : ∀ z : E, σ (σ z) = z := fun z ↦
    congrArg (fun f : E ≃ₐ[F] E ↦ f z) (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ)
  have htrθ : Algebra.trace F E (θ * Δ⁻¹) = 1 := by
    apply FaithfulSMul.algebraMap_injective F E
    rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ, map_one, map_mul, map_inv₀]
    have hσΔ : σ Δ = -Δ := by simp only [Δ, map_sub, hσ2]; ring
    rw [hσΔ, inv_neg]
    calc θ * Δ⁻¹ + σ θ * -(Δ⁻¹) = (θ - σ θ) * Δ⁻¹ := by ring
      _ = Δ * Δ⁻¹ := rfl
      _ = 1 := mul_inv_cancel₀ hΔ
  have hσ_invol : Function.Involutive (σ : E ≃+* E) := hσ2
  have horth_eq : symplecticTraceOrth p S₀ = C₀ := by
    ext xy
    obtain ⟨v, rfl⟩ := φ.surjective xy
    rw [mem_symplecticTraceOrth_iff, hmemC₀]
    have hDD : C = (σ : E ≃+* E).galoisDual D :=
      (RingEquiv.galoisDual_galoisDual (σ : E ≃+* E) hσ_invol C).symm
    rw [hDD, RingEquiv.mem_galoisDual]
    constructor
    · intro horth u huD
      by_contra hz0
      obtain ⟨y, hy⟩ := exists_trace_F_ne_zero (p := p) F
      let z : E := ∑ j : Fin n, u j * σ (v j)
      let c : E := Δ * algebraMap F E y * (θ * Δ⁻¹) * z⁻¹
      have hcuD : c • u ∈ D := D.smul_mem c huD
      have hpair := horth (φ (c • u)) ((hmemS₀ (c • u)).mpr hcuD)
      have hsub : Matrix.quditSymplecticTrace p (φ v).1 (φ (c • u)).2 -
          Matrix.quditSymplecticTrace p (φ (c • u)).1 (φ v).2 = 0 := sub_eq_zero.mpr hpair
      rw [quditSymplecticTrace_ketkarCoordEquiv σ hσ hθ (c • u) v] at hsub
      have hsum : ∑ j : Fin n, (c • u) j * σ (v j) = c * z := by
        simp only [z, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      rw [hsum] at hsub
      have hprod : Δ⁻¹ * (c * z) = algebraMap F E y * (θ * Δ⁻¹) := by
        calc Δ⁻¹ * (c * z)
            = Δ⁻¹ * (Δ * algebraMap F E y * (θ * Δ⁻¹) * z⁻¹ * z) := rfl
          _ = (Δ⁻¹ * Δ) * (algebraMap F E y * (θ * Δ⁻¹)) * (z⁻¹ * z) := by ring
          _ = algebraMap F E y * (θ * Δ⁻¹) := by
              have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
              rw [inv_mul_cancel₀ hΔ, hzz, one_mul, mul_one]
      rw [hprod, ← Algebra.smul_def, map_smul, smul_eq_mul, htrθ, mul_one] at hsub
      exact hy hsub
    · intro hv ab habS₀
      obtain ⟨u, rfl⟩ := φ.surjective ab
      have huD : u ∈ D := (hmemS₀ u).mp habS₀
      have huv0 : ∑ j : Fin n, u j * σ (v j) = 0 := hv u huD
      have hsub := quditSymplecticTrace_ketkarCoordEquiv (p := p) σ hσ hθ u v
      rw [huv0, mul_zero, map_zero, map_zero] at hsub
      exact sub_eq_zero.mp hsub
  have hiso : S₀ ≤ symplecticTraceOrth p S₀ := by
    rw [horth_eq]
    rintro _ ⟨u, huD, rfl⟩
    exact (hmemC₀ u).mpr (hdual huD)
  have hfinE : Finite E := by
    let e := ketkarCoordEquiv σ hσ 1 hθ
    exact Finite.of_injective (fun x : E ↦ e (fun _ ↦ x)) fun x y hxy ↦
      congrFun (e.injective hxy) 0
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E),
      Algebra.IsQuadraticExtension.finrank_eq_two F E]
  have hdim_add := RingEquiv.finrank_add_finrank_galoisDual (σ : E ≃+* E) C
  rw [Fintype.card_fin] at hdim_add
  change Module.finrank E C + Module.finrank E D = n at hdim_add
  have hdimD : Module.finrank E D = n - Module.finrank E C := by omega
  have hle_kn : n ≤ 2 * Module.finrank E C := by
    have hle := Submodule.finrank_mono hdual
    change Module.finrank E D ≤ Module.finrank E C at hle
    omega
  have hcardS₀ : Nat.card S₀ = Fintype.card F ^ (2 * (n - Module.finrank E C)) := by
    have hbij : Function.Bijective (fun x : D ↦ (⟨φ x.1, (hmemS₀ x.1).mpr x.2⟩ : S₀)) := by
      constructor
      · intro x y hxy
        exact Subtype.ext (φ.injective (congrArg Subtype.val hxy))
      · rintro ⟨xy, hxy⟩
        obtain ⟨u, rfl⟩ := φ.surjective xy
        exact ⟨⟨u, (hmemS₀ u).mp hxy⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := E) (V := D), hdimD, hcardE, ← pow_mul]
  have hdiv : Fintype.card F ^ n / Nat.card S₀ =
      Fintype.card F ^ (2 * Module.finrank E C - n) := by
    rw [hcardS₀]
    have hexp : n = 2 * (n - Module.finrank E C) + (2 * Module.finrank E C - n) := by omega
    conv_lhs => arg 1; rw [hexp, pow_add]
    rw [Nat.mul_div_cancel_left _ (pow_pos Fintype.card_pos _)]
  refine ⟨S₀, hiso, hdiv, ?_, ?_, ?_⟩
  · intro hdist a b horth hnotS₀
    rw [horth_eq] at horth
    obtain ⟨v, hv⟩ := φ.surjective (a, b)
    have hvC : v ∈ C := (hmemC₀ v).mp (hv ▸ horth)
    have hvnotD : v ∉ D := fun hvD ↦ hnotS₀ (hv ▸ (hmemS₀ v).mpr hvD)
    have hwt := symplecticWeight_ketkarCoordEquiv σ hσ hθ v
    rw [hv] at hwt
    exact hwt ▸ hdist v hvC hvnotD
  · intro hdist a b horth hne0
    rw [horth_eq] at horth
    obtain ⟨v, hv⟩ := φ.surjective (a, b)
    have hvC : v ∈ C := (hmemC₀ v).mp (hv ▸ horth)
    have hv0 : v ≠ 0 := fun hv0 ↦ hne0 (by rw [← hv, hv0, map_zero])
    have hwt := symplecticWeight_ketkarCoordEquiv σ hσ hθ v
    rw [hv] at hwt
    exact hwt ▸ hdist v hvC hv0
  · rintro ⟨x, hxD, hpos, hlt⟩
    refine ⟨φ x, (hmemS₀ x).mpr hxD, ?_⟩
    rw [symplecticWeight_ketkarCoordEquiv σ hσ hθ x]
    exact ⟨hpos, hlt⟩

/-- **Ketkar Hermitian construction**: any Hermitian dual-containing code
`(σ : E ≃+* E).galoisDual C ≤ C` over a quadratic extension `E / F` with minimum distance `d` on
`C \ (σ : E ≃+* E).galoisDual C` yields an `[[n, 2 * finrank E C - n, d]]_q` stabilizer QECC
over `F`. -/
theorem exists_isQECC_of_galoisDual_le
    {p : ℕ} [Fact p.Prime] {F E I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) {n d : ℕ}
    (C : Submodule E (Fin n → E)) (hdual : (σ : E ≃+* E).galoisDual C ≤ C)
    (hdist : ∀ x ∈ C, x ∉ (σ : E ≃+* E).galoisDual C → d ≤ hammingNorm x) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsQECC α β Q (2 * Module.finrank E C - n) d := by
  obtain ⟨S₀, hiso, hcard, hdistS₀, -, -⟩ :=
    exists_isotropic_of_galoisDual_le (p := p) σ hσ C hdual
  exact ⟨stabilizerSubspace (isotropicStabilizer α β S₀),
    isQECC_stabilizerSubspace_of_card_eq hαβ hiso hcard (hdistS₀ hdist)⟩

/-- **Pure Ketkar Hermitian construction**: if `(σ : E ≃+* E).galoisDual C ≤ C` and every nonzero
word of `C` has Hamming norm at least `d`, the resulting `[[n, 2 * finrank E C - n, d]]_q`
stabilizer QECC is pure. -/
theorem exists_isPureQECC_of_galoisDual_le
    {p : ℕ} [Fact p.Prime] {F E I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) {n d : ℕ}
    (C : Submodule E (Fin n → E)) (hdual : (σ : E ≃+* E).galoisDual C ≤ C)
    (hdist : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsPureQECC α β Q (2 * Module.finrank E C - n) d := by
  obtain ⟨S₀, hiso, hcard, -, hpureS₀, -⟩ :=
    exists_isotropic_of_galoisDual_le (p := p) σ hσ C hdual
  exact ⟨stabilizerSubspace (isotropicStabilizer α β S₀),
    isPureQECC_stabilizerSubspace_of_card_eq hαβ hiso hcard (hpureS₀ hdist)⟩

/-- **Impure Ketkar Hermitian construction**: if `(σ : E ≃+* E).galoisDual C ≤ C` satisfies `d` on
`C \ (σ : E ≃+* E).galoisDual C` while `(σ : E ≃+* E).galoisDual C` contains a nonzero word of
Hamming norm strictly below `d`, the resulting `[[n, 2 * finrank E C - n, d]]_q` stabilizer QECC is
impure. -/
theorem exists_isQECC_and_not_isPureQECC_of_galoisDual_le
    {p : ℕ} [Fact p.Prime] {F E I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) {n d : ℕ}
    (C : Submodule E (Fin n → E)) (hdual : (σ : E ≃+* E).galoisDual C ≤ C)
    (hdist : ∀ x ∈ C, x ∉ (σ : E ≃+* E).galoisDual C → d ≤ hammingNorm x)
    (hw : ∃ x ∈ (σ : E ≃+* E).galoisDual C, 0 < hammingNorm x ∧ hammingNorm x < d) :
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)),
      IsQECC α β Q (2 * Module.finrank E C - n) d ∧
        ¬ IsPureQECC α β Q (2 * Module.finrank E C - n) d := by
  obtain ⟨S₀, hiso, hcard, hdistS₀, -, hwS₀⟩ :=
    exists_isotropic_of_galoisDual_le (p := p) σ hσ C hdual
  exact ⟨stabilizerSubspace (isotropicStabilizer α β S₀),
    isQECC_stabilizerSubspace_of_card_eq hαβ hiso hcard (hdistS₀ hdist),
    not_isPureQECC_stabilizerSubspace_of_exists_mem hαβ hiso (hwS₀ hw)⟩

end HermitianConstruction

/-! ### 4. Hermitian Quantum Singleton Bound -/

section HermitianSingleton

private def coordSub (E : Type*) [Field E] {n : ℕ} (S : Finset (Fin n)) :
    Submodule E (Fin n → E) where
  carrier := { v | ∀ i, i ∉ S → v i = 0 }
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c x hx i hi := by simp [hx i hi]

private lemma galoisDual_coordSub {E : Type*} [Field E] (σ : E ≃+* E)
    {n : ℕ} (S : Finset (Fin n)) :
    σ.galoisDual (coordSub E S) = coordSub E Sᶜ := by
  ext v
  simp only [RingEquiv.mem_galoisDual, Submodule.mem_mk, AddSubmonoid.mem_mk, coordSub,
    Finset.mem_compl, not_not]
  constructor
  · intro hv i hi
    have h0 := hv (Pi.single (M := fun _ : Fin n ↦ E) i 1) fun j hj ↦
      Pi.single_eq_of_ne (M := fun _ : Fin n ↦ E) (fun (hji : j = i) ↦ hj (hji.symm ▸ hi)) 1
    rw [Finset.sum_eq_single i] at h0
    · simpa only [Pi.single_eq_same, one_mul, map_eq_zero_iff σ σ.injective] using h0
    · intro j _ hji; simp [Pi.single_eq_of_ne (M := fun _ : Fin n ↦ E) hji]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro hv u hu
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp [hv i hi]
    · simp [hu i hi]

private lemma hammingNorm_le_of_mem_coordSub {E : Type*} [Field E] [DecidableEq E] {n : ℕ}
    {S : Finset (Fin n)} {v : Fin n → E} (hv : v ∈ coordSub E S) :
    hammingNorm v ≤ S.card := by
  rw [hammingNorm]
  refine Finset.card_le_card fun i hi ↦ ?_
  by_contra hni; exact (Finset.mem_filter.mp hi).2 (hv i hni)

/-- **Hermitian quantum Singleton bound**: for any involutive automorphism `σ : E ≃+* E`, any
length `n ≥ 1`, and any Hermitian dual-containing code `C ≤ Fin n → E`
(`σ.galoisDual C ≤ C`) whose distance on `C \ σ.galoisDual C` (when `2 * k - n ≥ 1`) or on
`C \ {0}` (pure case) is at least `d`,
`(2 * Module.finrank E C - n) + 2 * d - 2 ≤ n`. -/
theorem hermitian_quantum_singleton_bound
    {E : Type*} [Field E] [DecidableEq E] {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {n d : ℕ} (hn : 1 ≤ n) (C : Submodule E (Fin n → E))
    (hdual : σ.galoisDual C ≤ C)
    (hdist : (1 ≤ 2 * Module.finrank E C - n ∧
        ∀ x ∈ C, x ∉ σ.galoisDual C → d ≤ hammingNorm x) ∨
      (∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)) :
    (2 * Module.finrank E C - n) + 2 * d - 2 ≤ n := by
  let D := σ.galoisDual C
  have hadd := RingEquiv.finrank_add_finrank_galoisDual σ C
  rw [Fintype.card_fin] at hadd
  change Module.finrank E C + Module.finrank E D = n at hadd
  have hk_le_n : Module.finrank E C ≤ n := by omega
  have hn_le_2k : n ≤ 2 * Module.finrank E C := by
    have hle := Submodule.finrank_mono hdual
    change Module.finrank E D ≤ Module.finrank E C at hle; omega
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
  · omega
  rcases hdist with ⟨hkQ, hdist⟩ | hpure
  · have hDD : σ.galoisDual D = C := RingEquiv.galoisDual_galoisDual σ hσ C
    have hsup_of_le : ∀ A : Finset (Fin n), A.card ≤ d - 1 → C ≤ D ⊔ coordSub E Aᶜ :=
      fun A hAc ↦ by
        have hCA : C ⊓ coordSub E A ≤ D := fun v ⟨hvC, hvA⟩ ↦ by
          by_contra hvnotD
          have hwt := hdist v hvC hvnotD
          have hle := hammingNorm_le_of_mem_coordSub hvA; omega
        have h1 := RingEquiv.galoisDual_antitone σ hCA
        rwa [hDD, RingEquiv.galoisDual_inf, galoisDual_coordSub σ A] at h1
    by_cases hn_lt : n < 2 * (d - 1)
    · exfalso
      have hmin : min n (d - 1) ≤ (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_fin]; exact min_le_left n (d - 1)
      obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq hmin
      have hC_le_sup := hsup_of_le A (by omega)
      have hC_le_D : C ≤ D := by
        intro v hvC
        obtain ⟨s, hsD, w, hwAc, rfl⟩ := Submodule.mem_sup.mp (hC_le_sup hvC)
        have hwC : w ∈ C := by simpa using C.sub_mem hvC (hdual hsD)
        have hwD : w ∈ D := by
          by_contra hwnotD
          have hwt := hdist w hwC hwnotD
          have hle := hammingNorm_le_of_mem_coordSub hwAc
          have hAc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
          rw [hAcard] at hAc; omega
        exact D.add_mem hsD hwD
      have hfin := Submodule.finrank_mono hC_le_D
      change Module.finrank E C ≤ Module.finrank E D at hfin; omega
    · have h2d_le_n : 2 * (d - 1) ≤ n := Nat.not_lt.mp hn_lt
      obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
        (show d - 1 ≤ (Finset.univ : Finset (Fin n)).card by rw [Finset.card_fin]; omega)
      have hAc_card : Aᶜ.card = n - (d - 1) := by rw [Finset.card_compl, Fintype.card_fin, hAcard]
      obtain ⟨B, hBAc, hBcard⟩ :=
        Finset.exists_subset_card_eq (s := Aᶜ) (by omega : d - 1 ≤ Aᶜ.card)
      let R : Finset (Fin n) := (A ∪ B)ᶜ
      have hAB_disj : Disjoint A B := disjoint_compl_right.mono_right (by simpa using hBAc)
      have hRcard : R.card = n - (2 * d - 2) := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hAB_disj,
          hAcard, hBcard]; omega
      have hC_le_sup := hsup_of_le A (by omega)
      let Dsub : Submodule E C := D.comap C.subtype
      let q : C →ₗ[E] (C ⧸ Dsub) := Dsub.mkQ
      let M : Submodule E C := (C ⊓ coordSub E Aᶜ).comap C.subtype
      let qM : M →ₗ[E] (C ⧸ Dsub) :=
        { toFun := fun x ↦ q x.1
          map_add' := fun x y ↦ q.map_add x.1 y.1
          map_smul' := fun c x ↦ q.map_smul c x.1 }
      have hqM : Function.Surjective qM := by
        rintro ⟨v, hvC⟩
        obtain ⟨s, hsD, w, hwAc, hsw⟩ := Submodule.mem_sup.mp (hC_le_sup hvC)
        have hwC : w ∈ C := by
          have : v - s = w := by rw [← hsw]; simp
          exact this ▸ C.sub_mem hvC (hdual hsD)
        refine ⟨⟨⟨w, hwC⟩, ⟨hwC, hwAc⟩⟩, ?_⟩
        change Dsub.mkQ ⟨w, hwC⟩ = Dsub.mkQ ⟨v, hvC⟩
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        have hvw : w - v = -s := by rw [← hsw]; ring
        change w - v ∈ D; rw [hvw]; exact D.neg_mem hsD
      let resR : M →ₗ[E] (R → E) :=
        { toFun := fun w i ↦ w.1.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hker : LinearMap.ker resR ≤ LinearMap.ker qM := by
        intro w hw; rw [LinearMap.mem_ker] at hw ⊢
        change Dsub.mkQ w.1 = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change w.1.1 ∈ D; by_contra hwnotD
        have hwB : w.1.1 ∈ coordSub E B := fun i hiB ↦ by
          by_cases hiA : i ∈ A
          · exact w.2.2 i (Finset.notMem_compl.mpr hiA)
          · exact congrFun hw ⟨i, Finset.mem_compl.mpr (Finset.notMem_union.mpr ⟨hiA, hiB⟩)⟩
        have hwt := hdist w.1.1 w.2.1 hwnotD
        have hle := hammingNorm_le_of_mem_coordSub hwB; omega
      have hdim_q : Module.finrank E (C ⧸ Dsub) ≤ Module.finrank E (LinearMap.range resR) := by
        have hsurj_range : LinearMap.range qM = ⊤ := LinearMap.range_eq_top.mpr hqM
        have hr1 := qM.finrank_range_add_finrank_ker
        have hr2 := resR.finrank_range_add_finrank_ker
        rw [hsurj_range, finrank_top] at hr1
        have hker_le := Submodule.finrank_mono hker; omega
      have hdim_R : Module.finrank E (LinearMap.range resR) ≤ R.card := by
        simpa [Module.finrank_fintype_fun_eq_card] using
          Submodule.finrank_le (LinearMap.range resR)
      have hdim_quot : Module.finrank E (C ⧸ Dsub) = 2 * Module.finrank E C - n := by
        have hfin_Dsub : Module.finrank E Dsub = Module.finrank E D := by
          let e : Dsub ≃ₗ[E] D := LinearEquiv.ofBijective
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
            ⟨fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : D ↦ (z.1 : Fin n → E)) hxy)),
              fun y ↦ ⟨⟨⟨y.1, hdual y.2⟩, y.2⟩, rfl⟩⟩
          exact e.finrank_eq
        have hqadd := Submodule.finrank_quotient_add_finrank Dsub; omega
      omega
  · have hk_pos : 1 ≤ Module.finrank E C := by omega
    have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk_pos; omega
    have hsb := TauCeti.finrank_add_hammingMinDist_le_card_add_one hCne
    rw [Fintype.card_fin] at hsb
    have hCadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hCne (Submodule.toAddSubgroup_injective h)
    have hd_le : d ≤ (C : Set (Fin n → E)).hammingMinDist := by
      simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
        (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hCadd).mpr hpure
    omega

end HermitianSingleton

section PureHammingBound

private lemma inner_toEuclideanLin_left_right {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (u w : EuclideanSpace ℂ m) :
    ⟪A.toEuclideanLin u, B.toEuclideanLin w⟫_ℂ = ⟪u, (Aᴴ * B).toEuclideanLin w⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- **Pure quantum Hamming (sphere-packing) bound**: for any pure `[[n, k, d]]_q` QECC `Q` over `F`
and any packing radius `t` satisfying `2 * t < d`, the product of `|F| ^ k` and the cardinality of
the symplectic Hamming ball of radius `t` in `(Fin n → F) × (Fin n → F)` is at most `|F| ^ n`. -/
theorem pure_quantum_hamming_bound {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) {n k d t : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))}
    (hQ : IsPureQECC α β Q k d) (ht : 2 * t < d) :
    Fintype.card F ^ k *
        (Finset.univ.filter fun ab : (Fin n → F) × (Fin n → F) ↦
          symplecticWeight ab.1 ab.2 ≤ t).card ≤
      Fintype.card F ^ n := by
  rw [isPureQECC_def, isQECC_def] at hQ
  have hcardF : Fintype.card (I → ZMod p) = Fintype.card F := by
    rw [Fintype.card_fun, Module.card_eq_pow_finrank (K := ZMod p) (V := F),
      Module.finrank_eq_card_basis α]
  have hfinH : Module.finrank ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)) =
      Fintype.card F ^ n := by
    rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, hcardF]
  let B : Finset ((Fin n → F) × (Fin n → F)) :=
    Finset.univ.filter fun ab ↦ symplecticWeight ab.1 ab.2 ≤ t
  let b := stdOrthonormalBasis ℂ Q
  let v : Fin (Module.finrank ℂ Q) × B → EuclideanSpace ℂ (Fin n → I → ZMod p) :=
    fun q ↦ (Matrix.quditPauli α β q.2.1.1 q.2.1.2).toEuclideanLin (b q.1 : _)
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i₁, ab₁, hab₁⟩ ⟨i₂, ab₂, hab₂⟩
    dsimp only [v]; rw [inner_toEuclideanLin_left_right]
    by_cases hab : ab₁ = ab₂
    · subst hab
      have h1 : ((Matrix.quditPauli α β ab₁.1 ab₁.2)ᴴ *
          Matrix.quditPauli α β ab₁.1 ab₁.2).toEuclideanLin (b i₂ : _) = (b i₂ : _) := by
        rw [Matrix.quditPauli_conjTranspose_mul_self]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      rw [h1, ← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal i₁ i₂]
      simp [Prod.mk.injEq]
    · have hne : (⟨i₁, ab₁, hab₁⟩ : Fin (Module.finrank ℂ Q) × B) ≠ ⟨i₂, ab₂, hab₂⟩ :=
        fun h ↦ hab (Subtype.ext_iff.mp (Prod.mk.inj h).2)
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, Matrix.quditPauli_conjTranspose hαβ,
        smul_mul_assoc, Matrix.quditPauli_mul hαβ, smul_smul, map_smul, LinearMap.smul_apply,
        inner_smul_right, neg_add_eq_sub, neg_add_eq_sub]
      have hpos : 0 < symplecticWeight (ab₂.1 - ab₁.1) (ab₂.2 - ab₁.2) := by
        rw [symplecticWeight_pos_iff]; by_contra h0; push Not at h0
        exact hab (Prod.ext (sub_eq_zero.mp h0.1).symm (sub_eq_zero.mp h0.2).symm)
      have hw₁ : symplecticWeight ab₁.1 ab₁.2 ≤ t := (Finset.mem_filter.mp hab₁).2
      have hw₂ : symplecticWeight ab₂.1 ab₂.2 ≤ t := (Finset.mem_filter.mp hab₂).2
      have hlt : symplecticWeight (ab₂.1 - ab₁.1) (ab₂.2 - ab₁.2) < d :=
        lt_of_le_of_lt (symplecticWeight_sub_le ab₂.1 ab₂.2 ab₁.1 ab₁.2) (by omega)
      rw [hQ.2 _ _ hpos hlt (b i₁ : _) (b i₁).2 (b i₂ : _) (b i₂).2, mul_zero]
  have hcard := horth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hQ.1.1, hfinH] at hcard
  exact hcard

end PureHammingBound

/-! ### 5. Propagation Rules and Concrete `ZMod 2` Witnesses -/

section PropagationRules

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [DecidableEq F]

private lemma exists_submodule_finrank_eq_of_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (Q : Submodule ℂ V) {m : ℕ} (hm : m ≤ Module.finrank ℂ Q) :
    ∃ Q' : Submodule ℂ V, Q' ≤ Q ∧ Module.finrank ℂ Q' = m := by
  classical
  let _ : Module.Finite ℂ Q := FiniteDimensional.of_injective Q.subtype Subtype.coe_injective
  let B := Module.finBasis ℂ Q
  let f : Fin m → V := fun j ↦ (B (Fin.castLE hm j) : V)
  refine ⟨Submodule.span ℂ (Set.range f), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (B (Fin.castLE hm j)).2
  · have hliQ : LinearIndependent ℂ (fun j : Fin m ↦ B (Fin.castLE hm j)) :=
      B.linearIndependent.comp (Fin.castLE hm) (Fin.castLE_injective hm)
    have hli : LinearIndependent ℂ f := hliQ.map' Q.subtype Q.ker_subtype
    rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- **Dimension-reduction propagation rule**: any `[[n, k, d]]_q` QECC with `k ≥ 1` contains a
subspace that is an `[[n, k - 1, d]]_q` QECC. -/
theorem exists_isQECC_sub_one {α β : Module.Basis I (ZMod p) F} {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d : ℕ}
    (hQ : IsQECC α β Q k d) (hk : 1 ≤ k) :
    ∃ Q' ≤ Q, IsQECC α β Q' (k - 1) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [isQECC_def] at hQ
  have hm : Fintype.card F ^ m ≤ Module.finrank ℂ Q := by
    rw [hQ.1]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_succ m)
  obtain ⟨Q', hQ'le, hdim⟩ := exists_submodule_finrank_eq_of_le Q hm
  exact ⟨Q', hQ'le, (isQECC_def α β Q' _ d).mpr ⟨by simpa using hdim, fun a b hw ↦ by
    obtain ⟨c, hc⟩ := hQ.2 a b hw
    exact ⟨c, fun u hu v hv ↦ hc u (hQ'le hu) v (hQ'le hv)⟩⟩⟩

/-- **Pure dimension-reduction propagation rule**: any pure `[[n, k, d]]_q` QECC with `k ≥ 1`
contains a subspace that is a pure `[[n, k - 1, d]]_q` QECC. -/
theorem exists_isPureQECC_sub_one {α β : Module.Basis I (ZMod p) F} {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d : ℕ}
    (hQ : IsPureQECC α β Q k d) (hk : 1 ≤ k) :
    ∃ Q' ≤ Q, IsPureQECC α β Q' (k - 1) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [isPureQECC_def, isQECC_def] at hQ
  have hm : Fintype.card F ^ m ≤ Module.finrank ℂ Q := by
    rw [hQ.1.1]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_succ m)
  obtain ⟨Q', hQ'le, hdim⟩ := exists_submodule_finrank_eq_of_le Q hm
  refine ⟨Q', hQ'le, (isPureQECC_def α β Q' _ d).mpr
    ⟨(isQECC_def α β Q' _ d).mpr ⟨by simpa using hdim, fun a b hw ↦ ?_⟩,
      fun a b hpos hw u hu v hv ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := hQ.1.2 a b hw
    exact ⟨c, fun u hu v hv ↦ hc u (hQ'le hu) v (hQ'le hv)⟩
  · exact hQ.2 a b hpos hw u (hQ'le hu) v (hQ'le hv)

private def snocEquiv (α : Type*) (n : ℕ) :
    ((Fin n → α) × α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (x ∘ Fin.castSucc, x (Fin.last n))
  left_inv p := by
    ext j
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv x := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc_last]
    · intro k; simp [Fin.snoc_castSucc]

omit [Fintype F] [DecidableEq I] in
private lemma singleQuditPauli_zero_zero_entry {α β : Module.Basis I (ZMod p) F} (a b : F) :
    Matrix.singleQuditPauli α β a b 0 0 = if a = 0 then 1 else 0 := by
  rw [Matrix.singleQuditPauli_apply]
  by_cases ha : a = 0
  · subst ha
    simp [Matrix.weylHeisenberg_apply, WeylHeisenberg.rootOfUnity_zero]
  · have hex : ∃ i : I, α.repr a i ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : α.repr a = 0 := Finsupp.ext fun i ↦ h i
      exact ha (α.repr.injective (by simpa using h0))
    obtain ⟨i, hi⟩ := hex
    have hzero : Matrix.weylHeisenberg (α.repr a i) (β.repr b i) 0 0 = 0 := by
      rw [Matrix.weylHeisenberg_apply, zero_add]
      exact ite_eq_right_iff.mpr fun h ↦ (hi h.symm).elim
    simp only [ha, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

private lemma snoc_comp_castSucc {α : Type*} {n : ℕ} (y : Fin n → α) (z : α) :
    Fin.snoc (α := fun _ ↦ α) y z ∘ Fin.castSucc = y :=
  funext (Fin.snoc_castSucc (α := fun _ ↦ α) z y)

private lemma appendZero_inner {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n → I → ZMod p) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (n + 1) → I → ZMod p))
    (hT : ∀ ψ x, (T ψ) x = if x (Fin.last n) = 0 then ψ (x ∘ Fin.castSucc) else 0)
    (u v : EuclideanSpace ℂ (Fin n → I → ZMod p)) :
    ⟪T u, T v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← (snocEquiv (I → ZMod p) n).sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ y : Fin n → I → ZMod p,
      (∑ z : I → ZMod p,
        (T v) (snocEquiv (I → ZMod p) n (y, z)) *
          star ((T u) (snocEquiv (I → ZMod p) n (y, z)))) =
        v y * star (u y) := fun y ↦ by
    rw [Finset.sum_eq_single (0 : I → ZMod p)]
    · change (T v) (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0) *
          star ((T u) (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0)) = v y * star (u y)
      rw [hT v (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0),
        hT u (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0)]
      have hlast : Fin.snoc (α := fun _ ↦ I → ZMod p) y 0 (Fin.last n) = 0 :=
        Fin.snoc_last (α := fun _ ↦ I → ZMod p) 0 y
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlast).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hlast).elim), snoc_comp_castSucc]
    · intro z _ hz
      change (T v) (Fin.snoc (α := fun _ ↦ I → ZMod p) y z) *
        star ((T u) (Fin.snoc (α := fun _ ↦ I → ZMod p) y z)) = 0
      have hlast : Fin.snoc (α := fun _ ↦ I → ZMod p) y z (Fin.last n) = z :=
        Fin.snoc_last (α := fun _ ↦ I → ZMod p) z y
      rw [hT v (Fin.snoc (α := fun _ ↦ I → ZMod p) y z), hlast,
        ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact Finset.sum_congr rfl fun y _ ↦ hterm y

/-- **Length-extension propagation rule**: tensoring any `[[n, k, d]]_q` QECC `Q` with `|0⟩`
produces an `[[n + 1, k, d]]_q` QECC. -/
theorem exists_isQECC_length_succ {α β : Module.Basis I (ZMod p) F} {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d : ℕ}
    (hQ : IsQECC α β Q k d) :
    ∃ Q' : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1) → I → ZMod p)), IsQECC α β Q' k d := by
  classical
  rw [isQECC_def] at hQ
  let T : EuclideanSpace ℂ (Fin n → I → ZMod p) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (n + 1) → I → ZMod p) :=
    { toFun := fun ψ ↦ WithLp.equiv 2 ((Fin (n + 1) → I → ZMod p) → ℂ) |>.symm
        fun x ↦ if x (Fin.last n) = 0 then ψ (x ∘ Fin.castSucc) else 0
      map_add' := fun u v ↦ by
        ext x
        change (if x (Fin.last n) = 0 then u (x ∘ Fin.castSucc) + v (x ∘ Fin.castSucc) else 0) =
          (if x (Fin.last n) = 0 then u (x ∘ Fin.castSucc) else 0) +
            (if x (Fin.last n) = 0 then v (x ∘ Fin.castSucc) else 0)
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext x
        change (if x (Fin.last n) = 0 then c * u (x ∘ Fin.castSucc) else 0) =
          c * (if x (Fin.last n) = 0 then u (x ∘ Fin.castSucc) else 0)
        split_ifs <;> simp }
  have hT_apply : ∀ ψ x, (T ψ) x = if x (Fin.last n) = 0 then ψ (x ∘ Fin.castSucc) else 0 :=
    fun _ _ ↦ rfl
  have hT_inner : ∀ u v, ⟪T u, T v⟫_ℂ = ⟪u, v⟫_ℂ := appendZero_inner T hT_apply
  have hT_inj : Function.Injective T := fun u v huv ↦ by
    rw [← sub_eq_zero]
    have h0 : ⟪T (u - v), T (u - v)⟫_ℂ = 0 := by rw [map_sub, huv, sub_self, inner_zero_left]
    rwa [hT_inner, inner_self_eq_zero] at h0
  let e : Q ≃ₗ[ℂ] (Q.map T) := LinearEquiv.ofBijective
    (T.domRestrict Q |>.codRestrict (Q.map T) fun x ↦ Submodule.mem_map_of_mem x.2)
    ⟨fun x y h ↦ Subtype.ext (hT_inj (congrArg Subtype.val h)),
      fun ⟨_, hx, hxu, rfl⟩ ↦ ⟨⟨hx, hxu⟩, rfl⟩⟩
  refine ⟨Q.map T, (isQECC_def α β (Q.map T) k d).mpr
    ⟨by rw [← e.finrank_eq, hQ.1], fun a b hw ↦ ?_⟩⟩
  have hE_inner : ∀ u v : EuclideanSpace ℂ (Fin n → I → ZMod p),
      ⟪T u, (Matrix.quditPauli α β a b).toEuclideanLin (T v)⟫_ℂ =
        (if a (Fin.last n) = 0 then
          ⟪u, (Matrix.quditPauli α β (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).toEuclideanLin v⟫_ℂ
        else 0) := fun u v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    rw [← (snocEquiv (I → ZMod p) n).sum_comp, Fintype.sum_prod_type]
    have hterm_y : ∀ y : Fin n → I → ZMod p,
        (∑ z : I → ZMod p,
          ((Matrix.quditPauli α β a b).toEuclideanLin (T v))
            (snocEquiv (I → ZMod p) n (y, z)) *
            star ((T u) (snocEquiv (I → ZMod p) n (y, z)))) =
          (if a (Fin.last n) = 0 then
            ((Matrix.quditPauli α β (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).toEuclideanLin v) y *
              star (u y)
          else 0) := fun y ↦ by
      rw [Finset.sum_eq_single (0 : I → ZMod p)]
      · change ((Matrix.quditPauli α β a b).toEuclideanLin (T v))
            (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0) *
            star ((T u) (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0)) = _
        have hlast_y : Fin.snoc (α := fun _ ↦ I → ZMod p) y 0 (Fin.last n) = 0 :=
          Fin.snoc_last (α := fun _ ↦ I → ZMod p) 0 y
        rw [hT_apply u (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0),
          ite_eq_left_iff.mpr (fun h ↦ (h hlast_y).elim), snoc_comp_castSucc]
        change (∑ x' : Fin (n + 1) → I → ZMod p,
            Matrix.quditPauli α β a b (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0) x' *
              (T v) x') * star (u y) = _
        rw [← (snocEquiv (I → ZMod p) n).sum_comp, Fintype.sum_prod_type]
        have hsum_x : ∀ x : Fin n → I → ZMod p,
            (∑ z : I → ZMod p, Matrix.quditPauli α β a b
                (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0)
                (snocEquiv (I → ZMod p) n (x, z)) *
              (T v) (snocEquiv (I → ZMod p) n (x, z))) =
              (if a (Fin.last n) = 0 then
                Matrix.quditPauli α β (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) y x * v x
              else 0) := fun x ↦ by
          rw [Finset.sum_eq_single (0 : I → ZMod p)]
          · change Matrix.quditPauli α β a b
                (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0)
                (Fin.snoc (α := fun _ ↦ I → ZMod p) x 0) *
                (T v) (Fin.snoc (α := fun _ ↦ I → ZMod p) x 0) = _
            have hlast_x : Fin.snoc (α := fun _ ↦ I → ZMod p) x 0 (Fin.last n) = 0 :=
              Fin.snoc_last (α := fun _ ↦ I → ZMod p) 0 x
            rw [hT_apply v (Fin.snoc (α := fun _ ↦ I → ZMod p) x 0),
              ite_eq_left_iff.mpr (fun h ↦ (h hlast_x).elim), snoc_comp_castSucc,
              Matrix.quditPauli_apply, Fin.prod_univ_castSucc]
            have hcast : (∏ j : Fin n, Matrix.singleQuditPauli α β (a j.castSucc) (b j.castSucc)
                (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0 j.castSucc)
                (Fin.snoc (α := fun _ ↦ I → ZMod p) x 0 j.castSucc)) =
                Matrix.quditPauli α β (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) y x := by
              rw [Matrix.quditPauli_apply]
              exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.snoc_castSucc]
            have hlast : Matrix.singleQuditPauli α β (a (Fin.last n)) (b (Fin.last n))
                (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0 (Fin.last n))
                (Fin.snoc (α := fun _ ↦ I → ZMod p) x 0 (Fin.last n)) =
                if a (Fin.last n) = 0 then 1 else 0 := by
              simp only [Fin.snoc_last]; exact singleQuditPauli_zero_zero_entry _ _
            rw [hcast, hlast]; split_ifs <;> simp
          · intro z _ hz
            change Matrix.quditPauli α β a b
              (Fin.snoc (α := fun _ ↦ I → ZMod p) y 0)
              (Fin.snoc (α := fun _ ↦ I → ZMod p) x z) *
              (T v) (Fin.snoc (α := fun _ ↦ I → ZMod p) x z) = 0
            have hlast_xz : Fin.snoc (α := fun _ ↦ I → ZMod p) x z (Fin.last n) = z :=
              Fin.snoc_last (α := fun _ ↦ I → ZMod p) z x
            rw [hT_apply v (Fin.snoc (α := fun _ ↦ I → ZMod p) x z), hlast_xz,
              ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        by_cases ha0 : a (Fin.last n) = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h ha0).elim)]
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦
            (hsum_x x).trans (ite_eq_left_iff.mpr (fun h ↦ (h ha0).elim))
        · rw [ite_eq_right_iff.mpr (fun h ↦ (ha0 h).elim), Finset.sum_eq_zero, zero_mul]
          exact fun x _ ↦ (hsum_x x).trans (ite_eq_right_iff.mpr (fun h ↦ (ha0 h).elim))
      · intro z _ hz
        change ((Matrix.quditPauli α β a b).toEuclideanLin (T v))
          (Fin.snoc (α := fun _ ↦ I → ZMod p) y z) *
          star ((T u) (Fin.snoc (α := fun _ ↦ I → ZMod p) y z)) = 0
        have hlast_yz : Fin.snoc (α := fun _ ↦ I → ZMod p) y z (Fin.last n) = z :=
          Fin.snoc_last (α := fun _ ↦ I → ZMod p) z y
        rw [hT_apply u (Fin.snoc (α := fun _ ↦ I → ZMod p) y z), hlast_yz,
          ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    by_cases ha0 : a (Fin.last n) = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h ha0).elim)]
      exact Finset.sum_congr rfl fun y _ ↦
        (hterm_y y).trans (ite_eq_left_iff.mpr (fun h ↦ (h ha0).elim))
    · rw [ite_eq_right_iff.mpr (fun h ↦ (ha0 h).elim)]
      exact Finset.sum_eq_zero fun y _ ↦
        (hterm_y y).trans (ite_eq_right_iff.mpr (fun h ↦ (ha0 h).elim))
  by_cases ha0 : a (Fin.last n) = 0
  · obtain ⟨c, hc⟩ := hQ.2 (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
      (lt_of_le_of_lt (symplecticWeight_castSucc_le a b) hw)
    refine ⟨c, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [hE_inner, ite_eq_left_iff.mpr (fun h ↦ (h ha0).elim), hc u hu v hv, hT_inner]
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩
    rw [hE_inner, ite_eq_right_iff.mpr (fun h ↦ (ha0 h).elim), zero_mul]

/-- **Stabilizer length-extension propagation rule**: given an isotropic `ZMod p`-subspace
`S₀ ≤ symplecticTraceOrth p S₀` realizing an `[[n, k, d]]_q` stabilizer QECC, extending `S₀` by
a phase-only stabilizer generator on coordinate `Fin.last n` produces an isotropic subspace
`S₀' ≤ symplecticTraceOrth p S₀'` in length `n + 1` realizing an `[[n + 1, k, d]]_q` stabilizer
QECC containing a weight-`1` stabilizer element. -/
theorem exists_stabilizer_isQECC_length_succ {α β : Module.Basis I (ZMod p) F} {n k d : ℕ}
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S₀ : Submodule (ZMod p) ((Fin n → F) × (Fin n → F))}
    (hiso : S₀ ≤ symplecticTraceOrth p S₀)
    (hcard : Fintype.card F ^ n / Nat.card S₀ = Fintype.card F ^ k)
    (hdist : ∀ a b : Fin n → F,
      (a, b) ∈ symplecticTraceOrth p S₀ → (a, b) ∉ S₀ → d ≤ symplecticWeight a b) :
    ∃ S₀' : Submodule (ZMod p) ((Fin (n + 1) → F) × (Fin (n + 1) → F)),
      S₀' ≤ symplecticTraceOrth p S₀' ∧
      Fintype.card F ^ (n + 1) / Nat.card S₀' = Fintype.card F ^ k ∧
      (∀ a b : Fin (n + 1) → F,
        (a, b) ∈ symplecticTraceOrth p S₀' → (a, b) ∉ S₀' → d ≤ symplecticWeight a b) ∧
      (∃ ab ∈ S₀', symplecticWeight ab.1 ab.2 = 1) ∧
      IsQECC α β (stabilizerSubspace (isotropicStabilizer α β S₀')) k d := by
  classical
  have _ : Finite S₀ := Subtype.finite
  let _ : Fintype S₀ := Fintype.ofFinite S₀
  let S₀' : Submodule (ZMod p) ((Fin (n + 1) → F) × (Fin (n + 1) → F)) :=
    { carrier := { ab | (ab.1 ∘ Fin.castSucc, ab.2 ∘ Fin.castSucc) ∈ S₀ ∧ ab.1 (Fin.last n) = 0 }
      zero_mem' := ⟨S₀.zero_mem, rfl⟩
      add_mem' := fun {x y} hx hy ↦ ⟨S₀.add_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
      smul_mem' := fun c {x} hx ↦ ⟨S₀.smul_mem c hx.1, by simp [hx.2]⟩ }
  have hiso' : S₀' ≤ symplecticTraceOrth p S₀' := by
    intro xy hxy; rw [mem_symplecticTraceOrth_iff]; intro ab hab
    have horth := mem_symplecticTraceOrth_iff.mp (hiso hxy.1)
      (ab.1 ∘ Fin.castSucc, ab.2 ∘ Fin.castSucc) hab.1
    simp only [Matrix.quditSymplecticTrace_def, Fin.sum_univ_castSucc, Function.comp_apply]
      at horth ⊢
    rw [hxy.2, hab.2, zero_mul, zero_mul, map_zero, add_zero, add_zero]; exact horth
  let e : S₀' ≃ (S₀ × F) :=
    { toFun := fun ⟨ab, hab⟩ ↦ (⟨(ab.1 ∘ Fin.castSucc, ab.2 ∘ Fin.castSucc), hab.1⟩,
        ab.2 (Fin.last n))
      invFun := fun ⟨⟨ab, hab⟩, c⟩ ↦ ⟨(Fin.snoc ab.1 0, Fin.snoc ab.2 c),
        ⟨by rwa [snoc_comp_castSucc, snoc_comp_castSucc], by simp [Fin.snoc_last]⟩⟩
      left_inv := fun ⟨ab, hab⟩ ↦ by
        ext j
        · refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last, hab.2]
          · intro i; simp [Fin.snoc_castSucc]
        · refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last]
          · intro i; simp [Fin.snoc_castSucc]
      right_inv := fun ⟨⟨ab, hab⟩, c⟩ ↦ by
        ext j
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last] }
  have hcardS₀' : Nat.card S₀' = Nat.card S₀ * Fintype.card F := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := F)]
  have hdiv' : Fintype.card F ^ (n + 1) / Nat.card S₀' = Fintype.card F ^ k := by
    rw [hcardS₀', pow_succ, Nat.mul_div_mul_right _ _ Fintype.card_pos, hcard]
  have hdist' : ∀ a b : Fin (n + 1) → F,
      (a, b) ∈ symplecticTraceOrth p S₀' → (a, b) ∉ S₀' → d ≤ symplecticWeight a b := by
    intro a b horth hnot
    have ha_last : a (Fin.last n) = 0 := by
      by_contra ha0
      obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := ZMod p) (L := F) 1
      let c : F := y * (a (Fin.last n))⁻¹
      let cd : (Fin (n + 1) → F) × (Fin (n + 1) → F) :=
        (0, Pi.single (M := fun _ : Fin (n + 1) ↦ F) (Fin.last n) c)
      have hcd_mem : cd ∈ S₀' := by
        refine ⟨?_, rfl⟩
        have h2 : Pi.single (M := fun _ : Fin (n + 1) ↦ F) (Fin.last n) c ∘ Fin.castSucc = 0 :=
          funext fun j ↦
            Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) ↦ F) (Fin.castSucc_ne_last j) c
        change (0, Pi.single (M := fun _ : Fin (n + 1) ↦ F) (Fin.last n) c ∘ Fin.castSucc) ∈ S₀
        rw [h2]; exact S₀.zero_mem
      have hpair := mem_symplecticTraceOrth_iff.mp horth cd hcd_mem
      rw [Matrix.quditSymplecticTrace_zero_left, Matrix.quditSymplecticTrace_def,
        Finset.sum_eq_single (Fin.last n)] at hpair
      · simp only [cd, Pi.single_eq_same] at hpair
        have hac : a (Fin.last n) * c = y := by
          calc a (Fin.last n) * (y * (a (Fin.last n))⁻¹)
              = (a (Fin.last n) * (a (Fin.last n))⁻¹) * y := by ring
            _ = y := by rw [mul_inv_cancel₀ ha0, one_mul]
        rw [hac, hy] at hpair; exact one_ne_zero hpair
      · intro j _ hj; simp [cd, Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) ↦ F) hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have horth₀ : (a ∘ Fin.castSucc, b ∘ Fin.castSucc) ∈ symplecticTraceOrth p S₀ := by
      rw [mem_symplecticTraceOrth_iff]; intro uv huv
      have huv' : (Fin.snoc uv.1 0, Fin.snoc uv.2 0) ∈ S₀' :=
        ⟨by rwa [snoc_comp_castSucc, snoc_comp_castSucc], by simp [Fin.snoc_last]⟩
      have hpair := mem_symplecticTraceOrth_iff.mp horth _ huv'
      simp only [Matrix.quditSymplecticTrace_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, mul_zero, zero_mul, map_zero, add_zero] at hpair ⊢
      exact hpair
    exact (hdist _ _ horth₀ fun hmem ↦ hnot ⟨hmem, ha_last⟩).trans
      (symplecticWeight_castSucc_le a b)
  have hw1 : ∃ ab ∈ S₀', symplecticWeight ab.1 ab.2 = 1 := by
    let ab : (Fin (n + 1) → F) × (Fin (n + 1) → F) :=
      (0, Pi.single (M := fun _ : Fin (n + 1) ↦ F) (Fin.last n) 1)
    refine ⟨ab, ⟨?_, rfl⟩, ?_⟩
    · have h2 : Pi.single (M := fun _ : Fin (n + 1) ↦ F) (Fin.last n) 1 ∘ Fin.castSucc = 0 := by
        ext j
        change Pi.single (M := fun _ : Fin (n + 1) ↦ F) (Fin.last n) 1 j.castSucc = 0
        exact Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) ↦ F) (Fin.castSucc_ne_last j) 1
      change (0, Pi.single (M := fun _ : Fin (n + 1) ↦ F) (Fin.last n) 1 ∘ Fin.castSucc) ∈ S₀
      rw [h2]
      exact S₀.zero_mem
    · rw [symplecticWeight_def]
      have hflt : (Finset.univ.filter fun j : Fin (n + 1) ↦ ab.1 j ≠ 0 ∨ ab.2 j ≠ 0) =
          {Fin.last n} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ab,
          Pi.zero_apply, ne_eq, not_true_eq_false, false_or]
        by_cases hj : j = Fin.last n
        · subst hj; simp
        · simp [hj]
      rw [hflt, Finset.card_singleton]
  exact ⟨S₀', hiso', hdiv', hdist', hw1,
    isQECC_stabilizerSubspace_of_card_eq hαβ hiso' hdiv' hdist'⟩

end PropagationRules

section ConcreteWitnesses

private lemma isTraceDualBasis_singleton_zmod (p : ℕ) [Fact p.Prime] :
    FiniteField.IsTraceDualBasis p (Module.Basis.singleton Unit (ZMod p))
      (Module.Basis.singleton Unit (ZMod p)) := by
  rw [FiniteField.isTraceDualBasis_def]
  intro i j
  simp [Module.Basis.singleton_apply]

private noncomputable def gf4FiveGenMatrix (ω : GaloisField 2 2) :
    Matrix (Fin 3) (Fin 5) (GaloisField 2 2) :=
  ![![1, ω, 1, 0, 0], ![0, 1, ω, 1, 0], ![0, 0, 1, ω, 1]]

private lemma galoisField_two_two_card' : Nat.card (GaloisField 2 2) = 4 := by
  rw [GaloisField.card 2 2 (by decide)]
  norm_num

private lemma gf4_algebra_setup :
    let _ : Algebra.IsQuadraticExtension (ZMod 2) (GaloisField 2 2) :=
      { toFree := Module.Free.of_divisionRing _ _
        finrank_eq_two' := GaloisField.finrank 2 (by decide) }
    ∃ σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2,
      σ ≠ 1 ∧
        ∀ x : GaloisField 2 2, σ x = iterateFrobenius (GaloisField 2 2) 2 1 x := by
  let σ0 := iterateFrobenius (GaloisField 2 2) 2 1
  have hσ0 := (FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two).involutive
  let σe : GaloisField 2 2 ≃+* GaloisField 2 2 :=
    { toFun := σ0, invFun := σ0, left_inv := hσ0, right_inv := hσ0,
      map_mul' := σ0.map_mul, map_add' := σ0.map_add }
  let σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2 :=
    { toRingEquiv := σe
      commutes' := fun z ↦ by
        change σ0 (algebraMap (ZMod 2) (GaloisField 2 2) z) =
          algebraMap (ZMod 2) (GaloisField 2 2) z
        have h : RingHom.comp σ0 (algebraMap (ZMod 2) (GaloisField 2 2)) =
            algebraMap (ZMod 2) (GaloisField 2 2) := RingHom.ext_zmod _ _
        exact DFunLike.congr_fun h z }
  refine ⟨σ, fun h1 ↦ ?_, fun _ ↦ rfl⟩
  exact FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two.ne_id
    (RingHom.ext fun x ↦ DFunLike.congr_fun h1 x)

private lemma gf4FiveCode_props [DecidableEq (GaloisField 2 2)]
    (ω : GaloisField 2 2) (hω : ω ^ 2 + ω + 1 = 0)
    (σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2)
    (hσ_eq : ∀ x, σ x = iterateFrobenius (GaloisField 2 2) 2 1 x) :
    Module.finrank (GaloisField 2 2) (LinearMap.range (gf4FiveGenMatrix ω).vecMulLinear) = 3 ∧
      σ.toRingEquiv.galoisDual (LinearMap.range (gf4FiveGenMatrix ω).vecMulLinear) ≤
        LinearMap.range (gf4FiveGenMatrix ω).vecMulLinear ∧
      (∀ v ∈ LinearMap.range (gf4FiveGenMatrix ω).vecMulLinear, v ≠ 0 →
        3 ≤ hammingNorm v) := by
  have h2 : (2 : GaloisField 2 2) = 0 :=
    TauCeti.two_eq_zero_of_natCard_eq_four galoisField_two_two_card'
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hω_ne : ω ≠ 0 ∧ ω ≠ 1 :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four galoisField_two_two_card').mp hω
  have hσω : σ ω = ω ^ 2 := by rw [hσ_eq, iterateFrobenius_def, pow_one]
  let G := gf4FiveGenMatrix ω
  let C₅ := LinearMap.range G.vecMulLinear
  have hvec : ∀ q : Fin 3 → GaloisField 2 2,
      G.vecMul q 0 = q 0 ∧ G.vecMul q 1 = q 1 + ω * q 0 ∧
        G.vecMul q 2 = q 2 + ω * q 1 + q 0 ∧ G.vecMul q 3 = ω * q 2 + q 1 ∧
        G.vecMul q 4 = q 2 := fun q ↦
    ⟨by simp [G, gf4FiveGenMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three],
      by simp [G, gf4FiveGenMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring,
      by simp [G, gf4FiveGenMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring,
      by simp [G, gf4FiveGenMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring,
      by simp [G, gf4FiveGenMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]⟩
  have hinjG : Function.Injective G.vecMulLinear := by
    rw [injective_iff_map_eq_zero]; intro c hc
    obtain ⟨vg0, -, -, vg3, vg4⟩ := hvec c
    have hc0 : c 0 = 0 := by simpa [vg0] using congrFun hc 0
    have hc2 : c 2 = 0 := by simpa [vg4] using congrFun hc 4
    have hc1 : c 1 = 0 := by simpa [vg3, hc2] using congrFun hc 3
    ext i; fin_cases i <;> assumption
  have hfinC₅ : Module.finrank (GaloisField 2 2) C₅ = 3 := by
    rw [← (LinearEquiv.ofInjective G.vecMulLinear hinjG).finrank_eq, Module.finrank_fin_fun]
  let h₀ : Fin 5 → GaloisField 2 2 := G.vecMul ![1, 1, 0]
  let h₁ : Fin 5 → GaloisField 2 2 := G.vecMul ![0, 1, 1]
  have hh₀_vals : h₀ = ![1, ω ^ 2, ω ^ 2, 1, 0] := by
    ext j; fin_cases j <;>
      simp [h₀, G, gf4FiveGenMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
      linear_combination hω - ω ^ 2 * h2
  have hh₁_vals : h₁ = ![0, 1, ω ^ 2, ω ^ 2, 1] := by
    ext j; fin_cases j <;>
      simp [h₁, G, gf4FiveGenMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
      linear_combination hω - ω ^ 2 * h2
  let Dspan : Submodule (GaloisField 2 2) (Fin 5 → GaloisField 2 2) :=
    Submodule.span (GaloisField 2 2) {h₀, h₁}
  have hDspan_le_C₅ : Dspan ≤ C₅ := by
    rw [Submodule.span_le]; rintro x (rfl | rfl)
    · exact ⟨![1, 1, 0], rfl⟩
    · exact ⟨![0, 1, 1], rfl⟩
  have hσω2 : σ (ω ^ 2) = ω := by rw [map_pow, hσω]; linear_combination ω * hω3
  have hDspan_le_dual : Dspan ≤ σ.toRingEquiv.galoisDual C₅ := by
    have hh₀ : h₀ 0 = 1 ∧ h₀ 1 = ω ^ 2 ∧ h₀ 2 = ω ^ 2 ∧ h₀ 3 = 1 ∧ h₀ 4 = 0 := by simp [hh₀_vals]
    have hh₁ : h₁ 0 = 0 ∧ h₁ 1 = 1 ∧ h₁ 2 = ω ^ 2 ∧ h₁ 3 = ω ^ 2 ∧ h₁ 4 = 1 := by simp [hh₁_vals]
    rw [Submodule.span_le]; rintro x (rfl | rfl) <;>
      rw [SetLike.mem_coe, RingEquiv.mem_galoisDual] <;> rintro _ ⟨c, rfl⟩ <;>
      obtain ⟨vg0, vg1, vg2, vg3, vg4⟩ := hvec c
    · change ∑ i : Fin 5, G.vecMul c i * σ (h₀ i) = 0
      rw [Fin.sum_univ_five, vg0, vg1, vg2, vg3, vg4,
        hh₀.1, hh₀.2.1, hh₀.2.2.1, hh₀.2.2.2.1, hh₀.2.2.2.2, map_one, map_zero, hσω2]
      linear_combination (c 0 + c 1) * hω + c 2 * ω * h2
    · change ∑ i : Fin 5, G.vecMul c i * σ (h₁ i) = 0
      rw [Fin.sum_univ_five, vg0, vg1, vg2, vg3, vg4,
        hh₁.1, hh₁.2.1, hh₁.2.2.1, hh₁.2.2.2.1, hh₁.2.2.2.2, map_one, map_zero, hσω2]
      linear_combination (c 1 + c 2) * hω + c 0 * ω * h2
  have hliD : LinearIndependent (GaloisField 2 2) ![h₀, h₁] := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have ha0 : a 0 = 0 := by simpa [hh₀_vals, hh₁_vals] using congrFun ha 0
    have ha1 : a 1 = 0 := by simpa [hh₀_vals, hh₁_vals] using congrFun ha 4
    fin_cases i <;> assumption
  have hfinD : Module.finrank (GaloisField 2 2) Dspan = 2 := by
    have hrg : Set.range ![h₀, h₁] = {h₀, h₁} := by
      ext x
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.range_cons, Matrix.range_empty,
        Set.subset_singleton_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true,
        sup_of_le_left, Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.comm
    rw [show Dspan = Submodule.span (GaloisField 2 2) (Set.range ![h₀, h₁]) by rw [hrg],
      finrank_span_eq_card hliD, Fintype.card_fin]
  have hdual_eq : σ.toRingEquiv.galoisDual C₅ = Dspan := by
    apply (Submodule.eq_of_le_of_finrank_le hDspan_le_dual ?_).symm
    have hadd := RingEquiv.finrank_add_finrank_galoisDual σ.toRingEquiv C₅
    rw [Fintype.card_fin, hfinC₅] at hadd; omega
  refine ⟨hfinC₅, hdual_eq ▸ hDspan_le_C₅, fun v hv hv0 ↦ ?_⟩
  obtain ⟨q, rfl⟩ := hv
  let q₀ := q 0; let q₁ := q 1; let q₂ := q 2
  have hc0 : G.vecMul q 0 = q₀ := (hvec q).1
  have hc1 : G.vecMul q 1 = q₁ + ω * q₀ := (hvec q).2.1
  have hc2 : G.vecMul q 2 = q₂ + ω * q₁ + q₀ := (hvec q).2.2.1
  have hc3 : G.vecMul q 3 = ω * q₂ + q₁ := (hvec q).2.2.2.1
  have hc4 : G.vecMul q 4 = q₂ := (hvec q).2.2.2.2
  have htri : ∀ (i j k : Fin 5), i ≠ j → i ≠ k → j ≠ k →
      G.vecMul q i ≠ 0 → G.vecMul q j ≠ 0 → G.vecMul q k ≠ 0 →
      3 ≤ hammingNorm (G.vecMul q) := fun i j k hij hik hjk hi hj hk ↦ by
    rw [hammingNorm]
    have hsub : ({i, j, k} : Finset (Fin 5)) ⊆ Finset.univ.filter fun m ↦ G.vecMul q m ≠ 0 := by
      intro m hm; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hi
      · rcases Finset.mem_insert.mp hm' with rfl | hm''
        · exact hj
        · exact (Finset.mem_singleton.mp hm'') ▸ hk
    have hcard3 : ({i, j, k} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]; simp [hij, hik]
    exact hcard3.symm.trans_le (Finset.card_le_card hsub)
  have hω21 : ω ^ 2 + 1 ≠ 0 := fun h ↦ hω_ne.1 (by linear_combination hω - h)
  by_cases hq0 : q₀ = 0 <;> by_cases hq2 : q₂ = 0 <;> by_cases hq1 : q₁ = 0
  · exfalso; apply hv0
    have hq0_fn : q = 0 := by ext i; fin_cases i <;> assumption
    simp [hq0_fn]
  · exact htri 1 2 3 (by decide) (by decide) (by decide)
      (by simp [hc1, hq0, hq1]) (by simp [hc2, hq0, hq2, hω_ne.1, hq1]) (by simp [hc3, hq2, hq1])
  · exact htri 2 3 4 (by decide) (by decide) (by decide)
      (by simp [hc2, hq0, hq1, hq2]) (by simp [hc3, hq1, hω_ne.1, hq2]) (hc4 ▸ hq2)
  · by_cases hc2z : G.vecMul q 2 = 0
    · refine htri 1 3 4 (by decide) (by decide) (by decide) (by simp [hc1, hq0, hq1]) ?_ (hc4 ▸ hq2)
      intro h3; rw [hc2, hq0, add_zero] at hc2z; rw [hc3] at h3
      have hmul : (ω ^ 2 + 1) * q₁ = 0 := by linear_combination ω * hc2z - h3 + q₁ * h2
      exact hq1 ((mul_eq_zero.mp hmul).resolve_left hω21)
    · exact htri 1 2 4 (by decide) (by decide) (by decide)
        (by simp [hc1, hq0, hq1]) hc2z (hc4 ▸ hq2)
  · exact htri 0 1 2 (by decide) (by decide) (by decide)
      (hc0 ▸ hq0) (by simp [hc1, hq1, hω_ne.1, hq0]) (by simp [hc2, hq2, hq1, hq0])
  · by_cases hc2z : G.vecMul q 2 = 0
    · refine htri 0 1 3 (by decide) (by decide) (by decide) (hc0 ▸ hq0) ?_ (by simp [hc3, hq2, hq1])
      intro h1; rw [hc2, hq2, zero_add] at hc2z; rw [hc1] at h1
      have hmul : (ω ^ 2 + 1) * q₁ = 0 := by linear_combination ω * hc2z - h1 + q₁ * h2
      exact hq1 ((mul_eq_zero.mp hmul).resolve_left hω21)
    · exact htri 0 2 3 (by decide) (by decide) (by decide)
        (hc0 ▸ hq0) hc2z (by simp [hc3, hq2, hq1])
  · by_cases hc2z : G.vecMul q 2 = 0
    · exact htri 0 1 4 (by decide) (by decide) (by decide)
        (hc0 ▸ hq0) (by simp [hc1, hq1, hω_ne.1, hq0]) (hc4 ▸ hq2)
    · exact htri 0 2 4 (by decide) (by decide) (by decide) (hc0 ▸ hq0) hc2z (hc4 ▸ hq2)
  · by_cases hc1z : G.vecMul q 1 = 0
    · by_cases hc2z : G.vecMul q 2 = 0
      · refine htri 0 3 4 (by decide) (by decide) (by decide) (hc0 ▸ hq0) ?_ (hc4 ▸ hq2)
        intro h3; rw [hc1] at hc1z; rw [hc2] at hc2z; rw [hc3] at h3
        have h02 : ω * (q₀ - q₂) = 0 := by linear_combination hc1z - h3
        have hq02 : q₀ = q₂ := sub_eq_zero.mp ((mul_eq_zero.mp h02).resolve_left hω_ne.1)
        have hq1_eq : q₁ = -(ω * q₀) := by linear_combination hc1z
        have hω2 : ω ^ 2 * q₀ = 0 := by
          calc ω ^ 2 * q₀ = -(q₀ + ω * -(ω * q₀) + q₀) + q₀ * 2 := by ring
            _ = -(q₀ + ω * q₁ + q₀) + q₀ * 2 := by rw [← hq1_eq]
            _ = -(q₂ + ω * q₁ + q₀) + q₀ * 2 := by rw [← hq02]
            _ = 0 := by rw [hc2z, h2, mul_zero, neg_zero, add_zero]
        exact hq0 ((mul_eq_zero.mp hω2).resolve_left (pow_ne_zero 2 hω_ne.1))
      · exact htri 0 2 4 (by decide) (by decide) (by decide) (hc0 ▸ hq0) hc2z (hc4 ▸ hq2)
    · exact htri 0 1 4 (by decide) (by decide) (by decide) (hc0 ▸ hq0) hc1z (hc4 ▸ hq2)

private lemma exists_five_qubit_isotropic :
    ∃ S₅ : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)),
      S₅ ≤ symplecticTraceOrth 2 S₅ ∧
      Fintype.card (ZMod 2) ^ 5 / Nat.card S₅ = Fintype.card (ZMod 2) ^ 1 ∧
      (∀ a b : Fin 5 → ZMod 2, (a, b) ∈ symplecticTraceOrth 2 S₅ → (a, b) ≠ 0 →
        3 ≤ symplecticWeight a b) := by
  classical
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  let _ : Algebra.IsQuadraticExtension (ZMod 2) (GaloisField 2 2) :=
    { toFree := Module.Free.of_divisionRing _ _
      finrank_eq_two' := GaloisField.finrank 2 (by decide) }
  obtain ⟨σ, hσ, hσ_eq⟩ := gf4_algebra_setup
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four
    galoisField_two_two_card'
  obtain ⟨hfin, hdual, hdist⟩ := gf4FiveCode_props ω hω σ hσ_eq
  obtain ⟨S₅, hiso₅, hcard₅, -, hpure₅, -⟩ :=
    exists_isotropic_of_galoisDual_le (p := 2) σ hσ _ hdual
  rw [hfin] at hcard₅
  exact ⟨S₅, hiso₅, hcard₅, hpure₅ hdist⟩

/-- **Five-qubit pure stabilizer code witness**: there exists a pure `[[5, 1, 3]]_2` QECC on
`EuclideanSpace ℂ (Fin 5 → Unit → ZMod 2)`, constructed from the Hermitian dual-containing
`[5, 3, 3]_4` code over `GaloisField 2 2`. -/
theorem exists_five_qubit_pure_qecc :
    let α₂ := Module.Basis.singleton Unit (ZMod 2)
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 5 → Unit → ZMod 2)),
      IsPureQECC α₂ α₂ Q 1 3 := by
  obtain ⟨S₅, hiso₅, hcard₅, hpure₅⟩ := exists_five_qubit_isotropic
  exact ⟨stabilizerSubspace (isotropicStabilizer _ _ S₅),
    isPureQECC_stabilizerSubspace_of_card_eq (isTraceDualBasis_singleton_zmod 2) hiso₅ hcard₅
      hpure₅⟩

/-- **Seven-qubit impure stabilizer code witness**: there exists a `[[7, 1, 3]]_2` QECC on
`EuclideanSpace ℂ (Fin 7 → Unit → ZMod 2)` that is NOT pure, obtained by applying the stabilizer
length-extension rule twice to the five-qubit stabilizer subspace. -/
theorem exists_seven_qubit_impure_qecc :
    let α₂ := Module.Basis.singleton Unit (ZMod 2)
    ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 7 → Unit → ZMod 2)),
      IsQECC α₂ α₂ Q 1 3 ∧ ¬ IsPureQECC α₂ α₂ Q 1 3 := by
  let α₂ := Module.Basis.singleton Unit (ZMod 2)
  have hαβ := isTraceDualBasis_singleton_zmod 2
  obtain ⟨S₅, hiso₅, hcard₅, hpure₅⟩ := exists_five_qubit_isotropic
  have hdist₅ : ∀ a b : Fin 5 → ZMod 2,
      (a, b) ∈ symplecticTraceOrth 2 S₅ → (a, b) ∉ S₅ → 3 ≤ symplecticWeight a b :=
    fun a b horth hnot ↦ hpure₅ a b horth fun h0 ↦ hnot (h0 ▸ S₅.zero_mem)
  obtain ⟨S₆, hiso₆, hcard₆, hdist₆, -, -⟩ :=
    exists_stabilizer_isQECC_length_succ (n := 5) (k := 1) (d := 3) hαβ hiso₅ hcard₅ hdist₅
  obtain ⟨S₇, hiso₇, _, _, ⟨ab, habS₇, habw⟩, hqecc₇⟩ :=
    exists_stabilizer_isQECC_length_succ (n := 6) (k := 1) (d := 3) hαβ hiso₆ hcard₆ hdist₆
  exact ⟨stabilizerSubspace (isotropicStabilizer α₂ α₂ S₇), hqecc₇,
    not_isPureQECC_stabilizerSubspace_of_exists_mem hαβ hiso₇ ⟨ab, habS₇, by omega, by omega⟩⟩

/-- **Two-qubit pure distance-`3` impossibility witness**: no pure `[[2, 0, 3]]_2` QECC exists on
`EuclideanSpace ℂ (Fin 2 → Unit → ZMod 2)`, by the pure quantum Hamming bound at `t = 1`
(`7 ≤ 4` fails). -/
theorem not_exists_two_qubit_pure_qecc_zero_three :
    let α₂ := Module.Basis.singleton Unit (ZMod 2)
    ¬ ∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin 2 → Unit → ZMod 2)),
      IsPureQECC α₂ α₂ Q 0 3 := by
  rintro α₂ ⟨Q, hQ⟩
  have hbound := pure_quantum_hamming_bound (isTraceDualBasis_singleton_zmod 2) hQ (t := 1)
    (by decide)
  have hcardF : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hball : (Finset.univ.filter fun ab : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) ↦
      symplecticWeight ab.1 ab.2 ≤ 1).card = 7 := by
    have hflt : (Finset.univ.filter fun ab : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) ↦
        symplecticWeight ab.1 ab.2 ≤ 1) =
        (Finset.univ.filter fun ab : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) ↦
          (Finset.univ.filter fun j : Fin 2 ↦ ab.1 j ≠ 0 ∨ ab.2 j ≠ 0).card ≤ 1) := by
      ext ab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, symplecticWeight_def]
    rw [hflt]
    decide
  rw [hcardF, hball] at hbound
  omega

end ConcreteWitnesses

end PaperLib.QuantumCoding
