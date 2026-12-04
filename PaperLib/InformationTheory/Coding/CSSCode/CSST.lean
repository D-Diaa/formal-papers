module

public import PaperLib.InformationTheory.Coding.SchurProduct.RelativeHull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Quantum CSS Codes, Extended Minimum Distance, and Binary CSS-T Pairs

This module defines the `ℕ∞`-valued Hamming minimum distance `Set.hammingMinDistENat`,
multi-qubit Pauli `X` and `Z` operators on the complex Hilbert space
`EuclideanSpace ℂ (ι → ZMod 2)`, the Calderbank–Shor–Steane stabilizer code
`QuantumCoding.cssStabilizerCode C₁ C₂`, exact CSS minimum distances `cssDistENat` and `cssDist`,
and binary CSS-T pairs `QuantumCoding.IsCSSTPair` and their poset `QuantumCoding.CSSTPair`.

## Main declarations

* `Set.hammingMinDistENat`: `ℕ∞`-valued minimum Hamming distance (`⊤` on subsingletons).
* `QuantumCoding.pauliXOn`, `QuantumCoding.pauliZOn`: unitary bit-flip and phase-flip Pauli
  operators on `EuclideanSpace ℂ (ι → ZMod 2)`.
* `QuantumCoding.cssStabilizerCode`, `QuantumCoding.finrank_cssStabilizerCode`: the stabilizer
  quantum code `Q(C₁, C₂)` of complex dimension `2 ^ (dim C₁ - dim C₂)`.
* `QuantumCoding.cssDistX`, `QuantumCoding.cssDistZ`, `QuantumCoding.cssDistENat`,
  `QuantumCoding.cssDist`, `QuantumCoding.cssDistENat_eq_supportWeight_sInf`: exact CSS quantum
  minimum distance and its equivalence to minimum support weight in `N(S) \ S`.
* `QuantumCoding.IsCSSTPair`, `QuantumCoding.CSSTPair`,
  `QuantumCoding.cssDistENat_ge_of_isCSSTPair`, `QuantumCoding.CSSTPair.isMaxSecond_iff`,
  `QuantumCoding.witness_eight_three_two_csst`:
  algebraic characterization, distance bound, and `[[8, 3, 2]]` witness for binary CSS-T pairs.

## References

* A. R. Calderbank and P. W. Shor, "Good quantum error-correcting codes exist",
  *Phys. Rev. A* 54 (1996), 1098–1105.
* A. Steane, "Multiple-particle interference and quantum error correction",
  *Proc. R. Soc. Lond. A* 452 (1996), 2551–2577.
* N. Rengaswamy, R. Calderbank, M. Newman, and H. D. Pfister, "On optimality of CSS codes for
  transversal T", *IEEE J. Sel. Areas Inf. Theory* 1(2) (2020), 499–514.
* E. Camps-Moreno, H. H. López, G. L. Matthews, D. Ruano, R. San-José, and I. Soprunov,
  "An algebraic characterization of binary CSS-T codes and cyclic CSS-T codes for quantum fault
  tolerance", *Quantum Inf. Process.* 23(6) (2024).
-/

public section

/-! ### Extended-natural Hamming minimum distance -/
namespace Set

section HammingMinDistENat

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- The extended-natural Hamming minimum distance of a set of words (`⊤` on subsingletons). -/
noncomputable def hammingMinDistENat (C : Set (∀ i, β i)) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (hammingDist x y : ℕ∞) = d}

/-- Definitional expansion of `Set.hammingMinDistENat`. -/
theorem hammingMinDistENat_def (C : Set (∀ i, β i)) :
    hammingMinDistENat C =
      sInf {d : ℕ∞ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (hammingDist x y : ℕ∞) = d} := by rfl

/-- `hammingMinDistENat C = ⊤` iff `C` is a subsingleton. -/
theorem hammingMinDistENat_eq_top_iff {C : Set (∀ i, β i)} :
    hammingMinDistENat C = ⊤ ↔ C.Subsingleton := by
  rw [hammingMinDistENat_def, sInf_eq_top]
  constructor
  · intro h x hx y hy
    by_contra hxy
    have htop := h (hammingDist x y : ℕ∞) ⟨x, hx, y, hy, hxy, rfl⟩
    exact absurd htop (ENat.natCast_ne_top _)
  · intro h d hd
    rcases hd with ⟨x, hx, y, hy, hxy, _⟩
    exact absurd (h hx hy) hxy

@[simp]
theorem hammingMinDistENat_empty : hammingMinDistENat (∅ : Set (∀ i, β i)) = ⊤ :=
  hammingMinDistENat_eq_top_iff.mpr Set.subsingleton_empty

@[simp]
theorem hammingMinDistENat_singleton (x : ∀ i, β i) :
    hammingMinDistENat ({x} : Set (∀ i, β i)) = ⊤ :=
  hammingMinDistENat_eq_top_iff.mpr Set.subsingleton_singleton

/-- Every pair of distinct elements of `C` upper-bounds `hammingMinDistENat C`. -/
theorem hammingMinDistENat_le {C : Set (∀ i, β i)} {x y : ∀ i, β i}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    hammingMinDistENat C ≤ hammingDist x y :=
  sInf_le ⟨x, hx, y, hy, hxy, rfl⟩

/-- Lower-bound characterization of `hammingMinDistENat C` without nontriviality hypotheses. -/
theorem le_hammingMinDistENat_iff {C : Set (∀ i, β i)} {d : ℕ∞} :
    d ≤ hammingMinDistENat C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  rw [hammingMinDistENat_def, le_sInf_iff]
  constructor
  · intro h x hx y hy hxy
    exact h (hammingDist x y : ℕ∞) ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro h _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact h x hx y hy hxy

/-- Monotonicity of `hammingMinDistENat` under set inclusion (reversed). -/
theorem hammingMinDistENat_antitone {C D : Set (∀ i, β i)} (hCD : C ⊆ D) :
    hammingMinDistENat D ≤ hammingMinDistENat C := by
  rw [le_hammingMinDistENat_iff]
  intro x hx y hy hxy
  exact hammingMinDistENat_le (hCD hx) (hCD hy) hxy

/-- On nontrivial codes, `hammingMinDistENat` agrees with `(hammingMinDist C : ℕ∞)`. -/
theorem hammingMinDistENat_eq_coe {C : Set (∀ i, β i)} (hC : C.Nontrivial) :
    hammingMinDistENat C = (hammingMinDist C : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_hammingDist_eq_hammingMinDist hC
    rw [← hdist]
    exact hammingMinDistENat_le hx hy hxy
  · rw [le_hammingMinDistENat_iff]
    intro x hx y hy hxy
    exact Nat.cast_le.mpr (hammingMinDist_le hx hy hxy)

/-- For linear codes, `hammingMinDistENat` is the infimum of nonzero codeword weights. -/
theorem hammingMinDistENat_eq_sInf_hammingNorm {R : Type*} [Ring R] [DecidableEq R]
    (E : Submodule R (ι → R)) :
    hammingMinDistENat (E : Set (ι → R)) =
      sInf {d : ℕ∞ | ∃ x ∈ E, x ≠ 0 ∧ (hammingNorm x : ℕ∞) = d} := by
  apply le_antisymm
  · rw [le_sInf_iff]
    rintro _ ⟨x, hx, hx0, rfl⟩
    have hle := hammingMinDistENat_le (C := (E : Set (ι → R))) hx E.zero_mem hx0
    simpa [hammingDist_zero_right] using hle
  · rw [le_hammingMinDistENat_iff]
    intro x hx y hy hxy
    refine sInf_le ⟨y - x, E.sub_mem hy hx, sub_ne_zero.mpr hxy.symm, ?_⟩
    rw [hammingDist_eq_hammingNorm, sub_eq_neg_add]

/-- Lower bound for `hammingMinDistENat` of a linear code via nonzero codeword weights. -/
theorem le_hammingMinDistENat_iff_hammingNorm {R : Type*} [Ring R] [DecidableEq R]
    {E : Submodule R (ι → R)} {d : ℕ∞} :
    d ≤ hammingMinDistENat (E : Set (ι → R)) ↔
      ∀ x ∈ E, x ≠ 0 → d ≤ hammingNorm x := by
  rw [hammingMinDistENat_eq_sInf_hammingNorm, le_sInf_iff]
  constructor
  · intro h x hx hx0
    exact h (hammingNorm x : ℕ∞) ⟨x, hx, hx0, rfl⟩
  · rintro h _ ⟨x, hx, hx0, rfl⟩
    exact h x hx hx0

end HammingMinDistENat

end Set

/-! ### Quantum CSS and CSS-T codes -/
namespace QuantumCoding

open Matrix Submodule TauCeti

section PauliOperators

variable {ι : Type*}

private lemma neg_one_pow_zmod_two_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have h0 : ZMod.val (0 : ZMod 2) = 0 := by decide
  have h1 : ZMod.val (1 : ZMod 2) = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b with rfl | rfl <;>
    simp [h0, h1, h11]

/-- Multi-qubit Pauli `X^a` operator acting on `EuclideanSpace ℂ (ι → ZMod 2)`. -/
noncomputable def pauliXOn (a : ι → ZMod 2) :
    EuclideanSpace ℂ (ι → ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod 2) where
  toFun ψ := (EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm fun v ↦ ψ (v + a)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Evaluation of `pauliXOn a ψ` at computational basis index `v`. -/
@[simp]
theorem pauliXOn_apply (a : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2))
    (v : ι → ZMod 2) :
    pauliXOn a ψ v = ψ (v + a) := by rfl

@[simp]
theorem pauliXOn_zero :
    (pauliXOn (0 : ι → ZMod 2)) = LinearMap.id := by
  ext1 ψ
  ext v
  simp

/-- Composition of bit-flip Pauli operators `X^{a₁}` and `X^{a₂}` equals `X^{a₁ + a₂}`. -/
theorem pauliXOn_comp (a₁ a₂ : ι → ZMod 2) :
    pauliXOn a₁ ∘ₗ pauliXOn a₂ = pauliXOn (a₁ + a₂) := by
  ext1 ψ
  ext v
  simp [add_assoc, add_comm a₁ a₂]

section FintypePauli

variable [Fintype ι]

/-- Multi-qubit Pauli `Z^b` operator acting on `EuclideanSpace ℂ (ι → ZMod 2)`. -/
noncomputable def pauliZOn (b : ι → ZMod 2) :
    EuclideanSpace ℂ (ι → ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod 2) where
  toFun ψ := (EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm fun v ↦
    ((-1 : ℂ) ^ (b ⬝ᵥ v).val) * ψ v
  map_add' _ _ := by
    ext v
    simp [mul_add]
  map_smul' _ _ := by
    ext v
    simp [mul_left_comm]

/-- Evaluation of `pauliZOn b ψ` at computational basis index `v`. -/
@[simp]
theorem pauliZOn_apply (b : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2))
    (v : ι → ZMod 2) :
    pauliZOn b ψ v = ((-1 : ℂ) ^ (b ⬝ᵥ v).val) * ψ v := by rfl

@[simp]
theorem pauliZOn_zero :
    (pauliZOn (0 : ι → ZMod 2)) = LinearMap.id := by
  ext1 ψ
  ext v
  simp

/-- Composition of phase-flip Pauli operators `Z^{b₁}` and `Z^{b₂}` equals `Z^{b₁ + b₂}`. -/
theorem pauliZOn_comp (b₁ b₂ : ι → ZMod 2) :
    pauliZOn b₁ ∘ₗ pauliZOn b₂ = pauliZOn (b₁ + b₂) := by
  ext1 ψ
  ext v
  simp [neg_one_pow_zmod_two_val_add, mul_assoc]

/-- `pauliXOn a` is unitary on `EuclideanSpace ℂ (ι → ZMod 2)`. -/
theorem inner_pauliXOn [DecidableEq ι] (a : ι → ZMod 2)
    (φ ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    inner ℂ (pauliXOn a φ) (pauliXOn a ψ) = inner ℂ φ ψ := by
  simp only [PiLp.inner_apply, pauliXOn_apply]
  exact Equiv.sum_comp (Equiv.addRight a) fun w ↦ inner ℂ (φ w) (ψ w)

/-- `pauliZOn b` is unitary on `EuclideanSpace ℂ (ι → ZMod 2)`. -/
theorem inner_pauliZOn [DecidableEq ι] (b : ι → ZMod 2)
    (φ ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    inner ℂ (pauliZOn b φ) (pauliZOn b ψ) = inner ℂ φ ψ := by
  simp only [PiLp.inner_apply, pauliZOn_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h0 : ZMod.val (0 : ZMod 2) = 0 := by decide
  have h1 : ZMod.val (1 : ZMod 2) = 1 := by decide
  have hunit : starRingEnd ℂ ((-1 : ℂ) ^ (b ⬝ᵥ v).val) * (-1 : ℂ) ^ (b ⬝ᵥ v).val = 1 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (b ⬝ᵥ v) with h | h <;>
      simp [h, h0, h1]
  calc
    ((-1 : ℂ) ^ (b ⬝ᵥ v).val * ψ v) * starRingEnd ℂ ((-1 : ℂ) ^ (b ⬝ᵥ v).val * φ v)
      = (starRingEnd ℂ ((-1 : ℂ) ^ (b ⬝ᵥ v).val) * (-1 : ℂ) ^ (b ⬝ᵥ v).val) *
          (ψ v * starRingEnd ℂ (φ v)) := by
        rw [map_mul]
        ring
    _ = ψ v * starRingEnd ℂ (φ v) := by rw [hunit, one_mul]

/-- Pauli commutation relation `X^a Z^b = (-1)^{a · b} Z^b X^a`. -/
theorem pauliXOn_comp_pauliZOn (a b : ι → ZMod 2) :
    pauliXOn a ∘ₗ pauliZOn b =
      ((-1 : ℂ) ^ (a ⬝ᵥ b).val) • (pauliZOn b ∘ₗ pauliXOn a) := by
  ext1 ψ
  ext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, pauliXOn_apply, pauliZOn_apply,
    PiLp.smul_apply, smul_eq_mul, dotProduct_add, dotProduct_comm b a]
  rw [neg_one_pow_zmod_two_val_add]
  ring

/-- `pauliXOn a` and `pauliZOn b` commute iff `a ⬝ᵥ b = 0`. -/
theorem commute_pauliXOn_pauliZOn_iff (a b : ι → ZMod 2) :
    pauliXOn a ∘ₗ pauliZOn b = pauliZOn b ∘ₗ pauliXOn a ↔ a ⬝ᵥ b = 0 := by
  rw [pauliXOn_comp_pauliZOn]
  constructor
  · intro h
    classical
    let e0 : EuclideanSpace ℂ (ι → ZMod 2) :=
      (EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm fun v ↦ if v = 0 then 1 else 0
    have hev := congrFun (congrArg (fun f ↦ f e0) h) a
    have hadd : a + a = 0 :=
      funext fun i ↦ (by decide : ∀ x : ZMod 2, x + x = 0) (a i)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, pauliZOn_apply, pauliXOn_apply,
      PiLp.smul_apply, smul_eq_mul] at hev
    change ((-1 : ℂ) ^ (a ⬝ᵥ b).val) * ((-1 : ℂ) ^ (b ⬝ᵥ a).val * (e0 (a + a))) =
      ((-1 : ℂ) ^ (b ⬝ᵥ a).val) * (e0 (a + a)) at hev
    have he0 : e0 (a + a) = 1 := by simp [e0, hadd]
    rw [he0, mul_one] at hev
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (a ⬝ᵥ b) with hab | hab
    · exact hab
    · exfalso
      rw [hab, ZMod.val_one, pow_one, neg_one_mul] at hev
      have hnz : (-1 : ℂ) ^ (b ⬝ᵥ a).val ≠ 0 := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (b ⬝ᵥ a) with hba | hba <;>
          simp [hba]
      have heq : (-1 : ℂ) = 1 := by
        have h' : (-1 : ℂ) * ((-1 : ℂ) ^ (b ⬝ᵥ a).val) =
            1 * ((-1 : ℂ) ^ (b ⬝ᵥ a).val) := by
          simpa [one_mul, neg_one_mul] using hev
        exact mul_right_cancel₀ hnz h'
      norm_num at heq
  · intro hab
    simp [hab]

end FintypePauli

end PauliOperators

/-! ### CSS stabilizer subspace and Hilbert space dimension -/
section CSSStabilizer

variable {ι : Type*} [Fintype ι]

/-- The quantum CSS stabilizer code `Q(C₁, C₂)` with `X`-stabilizers in `C₂` and
`Z`-stabilizers in `C₁^⊥`, realized as the joint `+1`-eigenspace inside
`EuclideanSpace ℂ (ι → ZMod 2)`. -/
noncomputable def cssStabilizerCode (C₁ C₂ : LinearCode (ZMod 2) ι) :
    Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)) where
  carrier := {ψ | (∀ a ∈ C₂, pauliXOn a ψ = ψ) ∧
                  (∀ b ∈ C₁.euclideanDual, pauliZOn b ψ = ψ)}
  add_mem' := by
    rintro φ ψ ⟨hφX, hφZ⟩ ⟨hψX, hψZ⟩
    exact ⟨fun a ha ↦ by rw [map_add, hφX a ha, hψX a ha],
           fun b hb ↦ by rw [map_add, hφZ b hb, hψZ b hb]⟩
  zero_mem' := ⟨fun _ _ ↦ map_zero _, fun _ _ ↦ map_zero _⟩
  smul_mem' := by
    rintro c ψ ⟨hX, hZ⟩
    exact ⟨fun a ha ↦ by rw [map_smul, hX a ha],
           fun b hb ↦ by rw [map_smul, hZ b hb]⟩

/-- Membership in `cssStabilizerCode C₁ C₂`. -/
@[simp]
theorem mem_cssStabilizerCode {C₁ C₂ : LinearCode (ZMod 2) ι}
    {ψ : EuclideanSpace ℂ (ι → ZMod 2)} :
    ψ ∈ cssStabilizerCode C₁ C₂ ↔
      (∀ a ∈ C₂, pauliXOn a ψ = ψ) ∧
      (∀ b ∈ C₁.euclideanDual, pauliZOn b ψ = ψ) := by rfl

private theorem eq_zero_of_notMem_of_mem_cssStabilizerCode
    {C₁ C₂ : LinearCode (ZMod 2) ι} {ψ : EuclideanSpace ℂ (ι → ZMod 2)}
    (hψ : ψ ∈ cssStabilizerCode C₁ C₂) {v : ι → ZMod 2} (hv : v ∉ C₁) :
    ψ v = 0 := by
  have hv' : v ∉ C₁.euclideanDual.euclideanDual := by
    simpa [euclideanDual_euclideanDual] using hv
  rw [mem_euclideanDual] at hv'
  push Not at hv'
  obtain ⟨b, hb, hbv⟩ := hv'
  have hbv1 : b ⬝ᵥ v = 1 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (b ⬝ᵥ v) with h | h
    · exact absurd h hbv
    · exact h
  have hZ := congrFun (congrArg (⇑) (hψ.2 b hb)) v
  simp only [pauliZOn_apply, hbv1, ZMod.val_one, pow_one, neg_one_mul] at hZ
  have hmul : (2 : ℂ) * ψ v = 0 := by
    calc
      (2 : ℂ) * ψ v = ψ v + ψ v := two_mul _
      _ = -ψ v + ψ v := by nth_rw 1 [← hZ]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

/-- Linear equivalence between functions on `C₁ ⧸ (C₂.comap C₁.subtype)` and
`cssStabilizerCode C₁ C₂` when `C₂ ≤ C₁`. -/
noncomputable def cssStabilizerCodeEquiv {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁) :
    ((C₁ ⧸ C₂.comap C₁.subtype) → ℂ) ≃ₗ[ℂ] cssStabilizerCode C₁ C₂ where
  toFun g :=
    ⟨(EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm fun v ↦
        @dite ℂ (v ∈ C₁) (Classical.propDecidable _)
          (fun hv ↦ g (Submodule.Quotient.mk ⟨v, hv⟩)) (fun _ ↦ 0), by
      classical
      rw [mem_cssStabilizerCode]
      constructor
      · intro a ha
        ext v
        simp only [pauliXOn_apply]
        change (@dite ℂ (v + a ∈ C₁) (Classical.propDecidable _)
            (fun hv ↦ g (Submodule.Quotient.mk ⟨v + a, hv⟩)) (fun _ ↦ 0)) =
          @dite ℂ (v ∈ C₁) (Classical.propDecidable _)
            (fun hv ↦ g (Submodule.Quotient.mk ⟨v, hv⟩)) (fun _ ↦ 0)
        by_cases hv : v ∈ C₁
        · have hva : v + a ∈ C₁ := C₁.add_mem hv (h ha)
          have hq : Submodule.Quotient.mk (p := C₂.comap C₁.subtype) ⟨v + a, hva⟩ =
              Submodule.Quotient.mk ⟨v, hv⟩ := by
            rw [Submodule.Quotient.eq]
            change (⟨v + a, hva⟩ - ⟨v, hv⟩ : C₁).1 ∈ C₂
            simpa [add_sub_cancel_left] using ha
          simp [hva, hv, hq]
        · have hva : v + a ∉ C₁ := fun hmem ↦ hv (by simpa using C₁.sub_mem hmem (h ha))
          simp [hva, hv]
      · intro b hb
        ext v
        simp only [pauliZOn_apply]
        change ((-1 : ℂ) ^ (b ⬝ᵥ v).val) *
            (@dite ℂ (v ∈ C₁) (Classical.propDecidable _)
              (fun hv ↦ g (Submodule.Quotient.mk ⟨v, hv⟩)) (fun _ ↦ 0)) =
          @dite ℂ (v ∈ C₁) (Classical.propDecidable _)
            (fun hv ↦ g (Submodule.Quotient.mk ⟨v, hv⟩)) (fun _ ↦ 0)
        by_cases hv : v ∈ C₁
        · have hbv : b ⬝ᵥ v = 0 := (mem_euclideanDual'.mp hb) v hv
          simp [hv, hbv]
        · simp [hv]⟩
  map_add' g₁ g₂ := by
    classical
    ext v
    by_cases hv : v ∈ C₁ <;> simp [hv]
  map_smul' c g := by
    classical
    ext v
    by_cases hv : v ∈ C₁ <;> simp [hv]
  invFun ψ :=
    Quotient.lift (fun x : C₁ ↦ (ψ : EuclideanSpace ℂ (ι → ZMod 2)) x.1) fun x y hxy ↦ by
      have hq : Submodule.Quotient.mk (p := C₂.comap C₁.subtype) x =
          Submodule.Quotient.mk y := Quotient.sound hxy
      rw [Submodule.Quotient.eq] at hq
      have hsub : y.1 - x.1 ∈ C₂ := by
        have hm := C₂.neg_mem hq
        simpa [neg_sub] using hm
      have hX := congrFun (congrArg (⇑) (ψ.2.1 (y.1 - x.1) hsub)) x.1
      have hadd : x.1 + (y.1 - x.1) = y.1 := by simp
      simpa [pauliXOn_apply, hadd] using hX.symm
  left_inv g := by
    classical
    ext q
    induction q using Submodule.Quotient.induction_on with | _ x =>
    change (@dite ℂ (x.1 ∈ C₁) (Classical.propDecidable _)
        (fun hv ↦ g (Submodule.Quotient.mk ⟨x.1, hv⟩)) (fun _ ↦ 0)) =
      g (Submodule.Quotient.mk x)
    simp [x.2]
  right_inv ψ := by
    classical
    ext v
    by_cases hv : v ∈ C₁
    · change (@dite ℂ (v ∈ C₁) (Classical.propDecidable _)
          (fun hv' ↦ (ψ : EuclideanSpace ℂ (ι → ZMod 2)) v) (fun _ ↦ 0)) =
        (ψ : EuclideanSpace ℂ (ι → ZMod 2)) v
      simp [hv]
    · change (@dite ℂ (v ∈ C₁) (Classical.propDecidable _)
          (fun hv' ↦ (ψ : EuclideanSpace ℂ (ι → ZMod 2)) v) (fun _ ↦ 0)) =
        (ψ : EuclideanSpace ℂ (ι → ZMod 2)) v
      simp [hv, eq_zero_of_notMem_of_mem_cssStabilizerCode ψ.2 hv]

/-- Forward evaluation of `cssStabilizerCodeEquiv` at a codeword `v ∈ C₁`. -/
@[simp]
theorem cssStabilizerCodeEquiv_apply_of_mem {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁)
    (g : (C₁ ⧸ C₂.comap C₁.subtype) → ℂ) {v : ι → ZMod 2} (hv : v ∈ C₁) :
    (cssStabilizerCodeEquiv h g : EuclideanSpace ℂ (ι → ZMod 2)) v =
      g (Submodule.Quotient.mk ⟨v, hv⟩) := by
  classical
  change @dite ℂ (v ∈ C₁) (Classical.propDecidable _)
      (fun hv' ↦ g (Submodule.Quotient.mk ⟨v, hv'⟩)) (fun _ ↦ 0) = _
  simp [hv]

/-- Forward evaluation of `cssStabilizerCodeEquiv` outside `C₁` (`v ∉ C₁`). -/
@[simp]
theorem cssStabilizerCodeEquiv_apply_of_notMem {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁)
    (g : (C₁ ⧸ C₂.comap C₁.subtype) → ℂ) {v : ι → ZMod 2} (hv : v ∉ C₁) :
    (cssStabilizerCodeEquiv h g : EuclideanSpace ℂ (ι → ZMod 2)) v = 0 := by
  classical
  change @dite ℂ (v ∈ C₁) (Classical.propDecidable _)
      (fun hv' ↦ g (Submodule.Quotient.mk ⟨v, hv'⟩)) (fun _ ↦ 0) = 0
  simp [hv]

/-- Inverse evaluation of `cssStabilizerCodeEquiv` on a coset `Submodule.Quotient.mk x`. -/
@[simp]
theorem cssStabilizerCodeEquiv_symm_apply_mk {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁)
    (ψ : cssStabilizerCode C₁ C₂) (x : C₁) :
    (cssStabilizerCodeEquiv h).symm ψ (Submodule.Quotient.mk x) =
      (ψ : EuclideanSpace ℂ (ι → ZMod 2)) (x : ι → ZMod 2) := by rfl

/-- Complex dimension of `cssStabilizerCode C₁ C₂`: `dim_ℂ Q(C₁, C₂) = 2 ^ (dim C₁ - dim C₂)`
when `C₂ ≤ C₁`. -/
theorem finrank_cssStabilizerCode {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ ≤ C₁) :
    Module.finrank ℂ (cssStabilizerCode C₁ C₂) =
      2 ^ (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂) := by
  have : Finite C₁ := inferInstance
  have : Finite (C₁ ⧸ C₂.comap C₁.subtype) := Quotient.finite _
  cases nonempty_fintype (C₁ ⧸ C₂.comap C₁.subtype)
  rw [← (cssStabilizerCodeEquiv h).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C₁ ⧸ C₂.comap C₁.subtype), Nat.card_zmod]
  have hsum := Submodule.finrank_quotient_add_finrank (C₂.comap C₁.subtype)
  have hcomap : Module.finrank (ZMod 2) (C₂.comap C₁.subtype) = Module.finrank (ZMod 2) C₂ := by
    have heq : (C₂.comap C₁.subtype).map C₁.subtype = C₂ :=
      Submodule.map_comap_eq_of_le (by simpa using h)
    conv_rhs => rw [← heq]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective C₁.subtype Subtype.val_injective (C₂.comap C₁.subtype))
  rw [hcomap] at hsum
  congr 1
  omega

end CSSStabilizer

/-! ### CSS quantum distances and support weight characterization -/
section CSSDistance

variable {ι : Type*} [Fintype ι]

/-- Joint support weight `|supp(x) ∪ supp(z)|` of a pair `(x, z)` representing `X^x Z^z`. -/
def supportWeight (x z : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ 0 ∨ z i ≠ 0).card

/-- Definitional expansion of `QuantumCoding.supportWeight`. -/
theorem supportWeight_def (x z : ι → ZMod 2) :
    supportWeight x z = (Finset.univ.filter fun i ↦ x i ≠ 0 ∨ z i ≠ 0).card := by rfl

@[simp]
theorem supportWeight_zero_right (x : ι → ZMod 2) :
    supportWeight x 0 = hammingNorm x := by
  simp [supportWeight_def, hammingNorm]

@[simp]
theorem supportWeight_zero_left (z : ι → ZMod 2) :
    supportWeight 0 z = hammingNorm z := by
  simp [supportWeight_def, hammingNorm]

/-- The Hamming weight of the `X`-component is at most `supportWeight x z`. -/
theorem hammingNorm_left_le_supportWeight (x z : ι → ZMod 2) :
    hammingNorm x ≤ supportWeight x z := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inl hi

/-- The Hamming weight of the `Z`-component is at most `supportWeight x z`. -/
theorem hammingNorm_right_le_supportWeight (x z : ι → ZMod 2) :
    hammingNorm z ≤ supportWeight x z := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inr hi

/-- Extended-natural CSS `X`-distance: minimum weight in `C₁ \ C₂` (`⊤` if `C₁ ≤ C₂`). -/
noncomputable def cssDistX (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ x ∈ C₁, x ∉ C₂ ∧ (hammingNorm x : ℕ∞) = d}

/-- Definitional expansion of `QuantumCoding.cssDistX`. -/
theorem cssDistX_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDistX C₁ C₂ = sInf {d : ℕ∞ | ∃ x ∈ C₁, x ∉ C₂ ∧ (hammingNorm x : ℕ∞) = d} := by rfl

/-- Extended-natural CSS `Z`-distance: minimum weight in `C₂^⊥ \ C₁^⊥`. -/
noncomputable def cssDistZ (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ∞ :=
  cssDistX C₂.euclideanDual C₁.euclideanDual

/-- Definitional expansion of `QuantumCoding.cssDistZ`. -/
theorem cssDistZ_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDistZ C₁ C₂ =
      sInf {d : ℕ∞ | ∃ z ∈ C₂.euclideanDual, z ∉ C₁.euclideanDual ∧ (hammingNorm z : ℕ∞) = d} := by
  rfl

/-- Extended-natural quantum CSS minimum distance `min(d_X, d_Z)`. -/
noncomputable def cssDistENat (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ∞ :=
  min (cssDistX C₁ C₂) (cssDistZ C₁ C₂)

/-- Definitional expansion of `QuantumCoding.cssDistENat`. -/
theorem cssDistENat_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDistENat C₁ C₂ = min (cssDistX C₁ C₂) (cssDistZ C₁ C₂) := by rfl

/-- Natural-number quantum CSS minimum distance (`0` when `cssDistENat C₁ C₂ = ⊤`). -/
noncomputable def cssDist (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ :=
  (cssDistENat C₁ C₂).toNat

/-- Definitional expansion of `QuantumCoding.cssDist`. -/
theorem cssDist_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDist C₁ C₂ = (cssDistENat C₁ C₂).toNat := by rfl

/-- Every logical `X`-representative `x ∈ C₁ \ C₂` upper-bounds `cssDistX C₁ C₂`. -/
theorem cssDistX_le {C₁ C₂ : LinearCode (ZMod 2) ι} {x : ι → ZMod 2}
    (hx₁ : x ∈ C₁) (hx₂ : x ∉ C₂) :
    cssDistX C₁ C₂ ≤ hammingNorm x :=
  sInf_le ⟨x, hx₁, hx₂, rfl⟩

/-- Every logical `Z`-representative `z ∈ C₂^⊥ \ C₁^⊥` upper-bounds `cssDistZ C₁ C₂`. -/
theorem cssDistZ_le {C₁ C₂ : LinearCode (ZMod 2) ι} {z : ι → ZMod 2}
    (hz₂ : z ∈ C₂.euclideanDual) (hz₁ : z ∉ C₁.euclideanDual) :
    cssDistZ C₁ C₂ ≤ hammingNorm z :=
  sInf_le ⟨z, hz₂, hz₁, rfl⟩

theorem le_cssDistX_iff {C₁ C₂ : LinearCode (ZMod 2) ι} {d : ℕ∞} :
    d ≤ cssDistX C₁ C₂ ↔ ∀ x ∈ C₁, x ∉ C₂ → d ≤ hammingNorm x := by
  rw [cssDistX_def, le_sInf_iff]
  constructor
  · intro h x hx₁ hx₂
    exact h (hammingNorm x : ℕ∞) ⟨x, hx₁, hx₂, rfl⟩
  · rintro h _ ⟨x, hx₁, hx₂, rfl⟩
    exact h x hx₁ hx₂

theorem le_cssDistZ_iff {C₁ C₂ : LinearCode (ZMod 2) ι} {d : ℕ∞} :
    d ≤ cssDistZ C₁ C₂ ↔
      ∀ z ∈ C₂.euclideanDual, z ∉ C₁.euclideanDual → d ≤ hammingNorm z :=
  le_cssDistX_iff

theorem le_cssDistENat_iff {C₁ C₂ : LinearCode (ZMod 2) ι} {d : ℕ∞} :
    d ≤ cssDistENat C₁ C₂ ↔
      (∀ x ∈ C₁, x ∉ C₂ → d ≤ hammingNorm x) ∧
      (∀ z ∈ C₂.euclideanDual, z ∉ C₁.euclideanDual → d ≤ hammingNorm z) := by
  rw [cssDistENat_def, le_min_iff, le_cssDistX_iff, le_cssDistZ_iff]

/-- Equivalence of `cssDistENat C₁ C₂` with the minimum support weight in
`N(S) \ S = (C₁ × C₂^⊥) \ (C₂ × C₁^⊥)`. -/
theorem cssDistENat_eq_supportWeight_sInf (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssDistENat C₁ C₂ = sInf {d : ℕ∞ | ∃ x z,
      x ∈ C₁ ∧ z ∈ C₂.euclideanDual ∧ ¬(x ∈ C₂ ∧ z ∈ C₁.euclideanDual) ∧
      (supportWeight x z : ℕ∞) = d} := by
  apply le_antisymm
  · rw [le_sInf_iff]
    rintro _ ⟨x, z, hx, hz, hnot, rfl⟩
    rw [cssDistENat_def]
    by_cases hx₂ : x ∈ C₂
    · have hz₁ : z ∉ C₁.euclideanDual := fun hz₁ ↦ hnot ⟨hx₂, hz₁⟩
      exact le_trans (min_le_right _ _)
        (le_trans (cssDistZ_le hz hz₁) (Nat.cast_le.mpr (hammingNorm_right_le_supportWeight x z)))
    · exact le_trans (min_le_left _ _)
        (le_trans (cssDistX_le hx hx₂) (Nat.cast_le.mpr (hammingNorm_left_le_supportWeight x z)))
  · rw [le_cssDistENat_iff]
    constructor
    · intro x hx₁ hx₂
      refine sInf_le ⟨x, 0, hx₁, Submodule.zero_mem _, fun ⟨h, _⟩ ↦ hx₂ h, ?_⟩
      simp
    · intro z hz₂ hz₁
      refine sInf_le ⟨0, z, Submodule.zero_mem _, hz₂, fun ⟨_, h⟩ ↦ hz₁ h, ?_⟩
      simp

/-- Classical lower bound on `cssDistX`: `d(C₁) ≤ d_X`. -/
theorem hammingMinDistENat_le_cssDistX (C₁ C₂ : LinearCode (ZMod 2) ι) :
    Set.hammingMinDistENat (C₁ : Set (ι → ZMod 2)) ≤ cssDistX C₁ C₂ := by
  rw [le_cssDistX_iff]
  intro x hx₁ hx₂
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    exact hx₂ C₂.zero_mem
  exact (Set.le_hammingMinDistENat_iff_hammingNorm).mp le_rfl x hx₁ hx0

/-- Classical lower bound on `cssDistZ`: `d(C₂^⊥) ≤ d_Z`. -/
theorem hammingMinDistENat_euclideanDual_le_cssDistZ (C₁ C₂ : LinearCode (ZMod 2) ι) :
    Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDistZ C₁ C₂ :=
  hammingMinDistENat_le_cssDistX C₂.euclideanDual C₁.euclideanDual

/-- Classical CSS minimum distance lower bound `min(d(C₁), d(C₂^⊥)) ≤ d(Q(C₁, C₂))`. -/
theorem min_hammingMinDistENat_le_cssDistENat (C₁ C₂ : LinearCode (ZMod 2) ι) :
    min (Set.hammingMinDistENat (C₁ : Set (ι → ZMod 2)))
        (Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2))) ≤
      cssDistENat C₁ C₂ :=
  min_le_min (hammingMinDistENat_le_cssDistX C₁ C₂)
    (hammingMinDistENat_euclideanDual_le_cssDistZ C₁ C₂)

/-- When `C₂ < C₁`, `cssDistENat C₁ C₂` is finite and coerces from `cssDist C₁ C₂`. -/
theorem cssDistENat_lt_top_of_lt {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ < C₁) :
    cssDistENat C₁ C₂ < ⊤ := by
  have hnot : ¬(C₁ ≤ C₂) := not_le_of_gt h
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨x, hx₁, hx₂⟩ := hnot
  calc
    cssDistENat C₁ C₂ ≤ cssDistX C₁ C₂ := min_le_left _ _
    _ ≤ hammingNorm x := cssDistX_le hx₁ hx₂
    _ < ⊤ := WithTop.coe_lt_top _

/-- When `C₂ < C₁`, the coercion of `cssDist C₁ C₂` to `ℕ∞` equals `cssDistENat C₁ C₂`. -/
theorem coe_cssDist_of_lt {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ < C₁) :
    (cssDist C₁ C₂ : ℕ∞) = cssDistENat C₁ C₂ :=
  ENat.natCast_toNat (cssDistENat_lt_top_of_lt h).ne

/-- Exact `cssDist` upper bound from any logical `X`-error `x ∈ C₁ \ C₂` when `C₂ < C₁`. -/
theorem cssDist_le_hammingNorm_left {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ < C₁)
    {x : ι → ZMod 2} (hx₁ : x ∈ C₁) (hx₂ : x ∉ C₂) :
    cssDist C₁ C₂ ≤ hammingNorm x := by
  rw [← Nat.cast_le (α := ℕ∞), coe_cssDist_of_lt h]
  exact le_trans (min_le_left _ _) (cssDistX_le hx₁ hx₂)

/-- Exact `cssDist` upper bound from any logical `Z`-error `z ∈ C₂^⊥ \ C₁^⊥` when `C₂ < C₁`. -/
theorem cssDist_le_hammingNorm_right {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₂ < C₁)
    {z : ι → ZMod 2} (hz₂ : z ∈ C₂.euclideanDual) (hz₁ : z ∉ C₁.euclideanDual) :
    cssDist C₁ C₂ ≤ hammingNorm z := by
  rw [← Nat.cast_le (α := ℕ∞), coe_cssDist_of_lt h]
  exact le_trans (min_le_right _ _) (cssDistZ_le hz₂ hz₁)

end CSSDistance

/-! ### Binary CSS-T pairs and poset -/
section CSSTPairs

variable {ι : Type*} [Fintype ι]

/-- A pair `(C₁, C₂)` of binary linear codes is a *CSS-T pair* when `C₂ ≤ C₁` and
`C₂ ≤ (C₁^{⋆ 2})^⊥` (equivalently `C₂ ≤ Hull_{C₁^{⋆ 2}}(C₁)`). -/
def IsCSSTPair (C₁ C₂ : LinearCode (ZMod 2) ι) : Prop :=
  C₂ ≤ C₁ ∧ C₂ ≤ C₁.schurSquare.euclideanDual

/-- Definitional expansion of `QuantumCoding.IsCSSTPair`. -/
theorem isCSSTPair_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    IsCSSTPair C₁ C₂ = (C₂ ≤ C₁ ∧ C₂ ≤ C₁.schurSquare.euclideanDual) := by rfl

/-- Characterization of binary CSS-T pairs via the relative hull `Hull_{C₁^{⋆ 2}}(C₁)`. -/
@[simp]
theorem isCSSTPair_iff_le_relativeHull {C₁ C₂ : LinearCode (ZMod 2) ι} :
    IsCSSTPair C₁ C₂ ↔ C₂ ≤ C₁.relativeHull C₁.schurSquare := by
  rw [isCSSTPair_def, relativeHull_def, le_inf_iff]

/-- In a binary CSS-T pair `(C₁, C₂)`, one always has `C₁ ≤ C₂^⊥`. -/
theorem IsCSSTPair.le_euclideanDual {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : IsCSSTPair C₁ C₂) : C₁ ≤ C₂.euclideanDual := by
  calc
    C₁ ≤ C₁.schurSquare := le_schurSquare_of_zmod_two C₁
    _ = C₁.schurSquare.euclideanDual.euclideanDual := (euclideanDual_euclideanDual _).symm
    _ ≤ C₂.euclideanDual := euclideanDual_antitone h.2

/-- CSS-T `X`-distance bound: `d(C₂^⊥) ≤ d_X(Q(C₁, C₂))`. -/
theorem cssDistX_ge_of_isCSSTPair {C₁ C₂ : LinearCode (ZMod 2) ι} (h : IsCSSTPair C₁ C₂) :
    Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDistX C₁ C₂ := by
  calc
    Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2))
        ≤ Set.hammingMinDistENat (C₁ : Set (ι → ZMod 2)) :=
          Set.hammingMinDistENat_antitone h.le_euclideanDual
    _ ≤ cssDistX C₁ C₂ := hammingMinDistENat_le_cssDistX C₁ C₂

/-- Extended-natural CSS-T minimum distance lower bound:
if `(C₁, C₂)` is a binary CSS-T pair, then `d_∞(C₂^⊥) ≤ d_∞(Q(C₁, C₂))`. -/
theorem cssDistENat_ge_of_isCSSTPair {C₁ C₂ : LinearCode (ZMod 2) ι} (h : IsCSSTPair C₁ C₂) :
    Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDistENat C₁ C₂ :=
  le_min (cssDistX_ge_of_isCSSTPair h) (hammingMinDistENat_euclideanDual_le_cssDistZ C₁ C₂)

/-- Natural-number CSS-T minimum distance lower bound for nondegenerate dimension `C₂ < C₁`:
`d(C₂^⊥) ≤ cssDist C₁ C₂`. -/
theorem cssDist_ge_of_isCSSTPair {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : IsCSSTPair C₁ C₂) (hlt : C₂ < C₁) :
    Set.hammingMinDist (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDist C₁ C₂ := by
  by_cases hbot : C₂.euclideanDual = ⊥
  · simp [hbot]
  · have hnt : (C₂.euclideanDual : Set (ι → ZMod 2)).Nontrivial :=
      Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hbot)
    have hle := cssDistENat_ge_of_isCSSTPair h
    rw [Set.hammingMinDistENat_eq_coe hnt, ← coe_cssDist_of_lt hlt] at hle
    exact Nat.cast_le.mp hle

/-- A binary CSS-T pair `(C₁, C₂)` is maximal in its second component iff
`C₂ = Hull_{C₁^{⋆ 2}}(C₁)`. -/
theorem IsCSSTPair.maximal_second_iff {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : IsCSSTPair C₁ C₂) :
    (∀ C₂', IsCSSTPair C₁ C₂' → C₂ ≤ C₂' → C₂ = C₂') ↔
      C₂ = C₁.relativeHull C₁.schurSquare := by
  constructor
  · intro hmax
    have hrel : IsCSSTPair C₁ (C₁.relativeHull C₁.schurSquare) :=
      isCSSTPair_iff_le_relativeHull.mpr le_rfl
    exact hmax _ hrel (isCSSTPair_iff_le_relativeHull.mp h)
  · rintro rfl C₂' h' hle
    exact le_antisymm hle (isCSSTPair_iff_le_relativeHull.mp h')

end CSSTPairs

/-- Bundled binary CSS-T pair `(C₁, C₂)` forming the CSS-T poset ordered componentwise. -/
@[ext]
structure CSSTPair (ι : Type*) [Fintype ι] where
  /-- Outer binary code `C₁`. -/
  code₁ : LinearCode (ZMod 2) ι
  /-- Inner binary code `C₂ ≤ C₁ ∩ (C₁^{⋆ 2})^⊥`. -/
  code₂ : LinearCode (ZMod 2) ι
  /-- Witness that `(code₁, code₂)` is a binary CSS-T pair. -/
  isCSST : IsCSSTPair code₁ code₂

section CSSTPoset

variable {ι : Type*} [Fintype ι]

/-- Entrywise partial order on binary CSS-T pairs: `(C₁, C₂) ≤ (C₁', C₂')` iff
`C₁ ≤ C₁'` and `C₂ ≤ C₂'`. -/
instance instPartialOrderCSSTPair : PartialOrder (CSSTPair ι) where
  le P Q := P.code₁ ≤ Q.code₁ ∧ P.code₂ ≤ Q.code₂
  le_refl P := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hPQ hQR := ⟨le_trans hPQ.1 hQR.1, le_trans hPQ.2 hQR.2⟩
  le_antisymm _ _ hPQ hQP :=
    CSSTPair.ext (le_antisymm hPQ.1 hQP.1) (le_antisymm hPQ.2 hQP.2)

/-- Characterization of `≤` on `CSSTPair`. -/
@[simp]
theorem CSSTPair.le_iff (P Q : CSSTPair ι) :
    P ≤ Q ↔ P.code₁ ≤ Q.code₁ ∧ P.code₂ ≤ Q.code₂ := by rfl

/-- Characterization of `<` on `CSSTPair`. -/
theorem CSSTPair.lt_iff (P Q : CSSTPair ι) :
    P < Q ↔ P.code₁ ≤ Q.code₁ ∧ P.code₂ ≤ Q.code₂ ∧ (P.code₁ ≠ Q.code₁ ∨ P.code₂ ≠ Q.code₂) := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hboth
    push Not at hboth
    exact hne (CSSTPair.ext hboth.1 hboth.2)
  · rintro ⟨h1, h2, hne⟩
    refine ⟨⟨h1, h2⟩, fun heq ↦ ?_⟩
    subst heq
    rcases hne with h | h <;> exact h rfl

/-- A CSS-T pair `P` is maximal in the second component if no CSS-T pair `(P.code₁, C₂')`
strictly enlarges `P.code₂`. -/
def CSSTPair.IsMaxSecond (P : CSSTPair ι) : Prop :=
  ∀ Q : CSSTPair ι, Q.code₁ = P.code₁ → P ≤ Q → P = Q

/-- Characterization of maximality in the second component of the CSS-T poset. -/
theorem CSSTPair.isMaxSecond_iff (P : CSSTPair ι) :
    P.IsMaxSecond ↔ P.code₂ = P.code₁.relativeHull P.code₁.schurSquare := by
  rw [CSSTPair.IsMaxSecond, ← P.isCSST.maximal_second_iff]
  constructor
  · intro h C₂' hcsst hle
    have heq := h ⟨P.code₁, C₂', hcsst⟩ rfl ((P.le_iff _).mpr ⟨le_rfl, hle⟩)
    exact congrArg CSSTPair.code₂ heq
  · rintro h Q hQ1 ⟨_, hle2⟩
    have hq2 : P.code₂ = Q.code₂ := h Q.code₂ (hQ1 ▸ Q.isCSST) hle2
    exact CSSTPair.ext hQ1.symm hq2

/-! ### Non-degenerate `[[8, 3, 2]]` CSS-T witness -/

private lemma dotProduct_fin8 (x y : Fin 8 → ZMod 2) :
    x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 +
      x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7 := by
  rw [dotProduct, Fin.sum_univ_eight]

private lemma hammingNorm_fin8 (x : Fin 8 → ZMod 2) :
    hammingNorm x =
      (if x 0 = 0 then 0 else 1) + (if x 1 = 0 then 0 else 1) +
      (if x 2 = 0 then 0 else 1) + (if x 3 = 0 then 0 else 1) +
      (if x 4 = 0 then 0 else 1) + (if x 5 = 0 then 0 else 1) +
      (if x 6 = 0 then 0 else 1) + (if x 7 = 0 then 0 else 1) := by
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_eight]
  simp only [ite_not, add_assoc]

private def rm13Vecs : Fin 4 → (Fin 8 → ZMod 2) :=
  ![ ![1, 1, 1, 1, 1, 1, 1, 1],
     ![0, 0, 0, 0, 1, 1, 1, 1],
     ![0, 0, 1, 1, 0, 0, 1, 1],
     ![0, 1, 0, 1, 0, 1, 0, 1] ]

private def rm13Code : LinearCode (ZMod 2) (Fin 8) :=
  Submodule.span (ZMod 2) (Set.range rm13Vecs)

private def rep8Code : LinearCode (ZMod 2) (Fin 8) :=
  Submodule.span (ZMod 2) {rm13Vecs 0}

private lemma rm13_span_elim :
    ∀ a0 a1 a2 a3 : ZMod 2,
      (rm13Vecs 1 * rm13Vecs 2) ⬝ᵥ
        (a0 • rm13Vecs 0 + a1 • rm13Vecs 1 + a2 • rm13Vecs 2 + a3 • rm13Vecs 3) = 0 →
      (rm13Vecs 1 * rm13Vecs 3) ⬝ᵥ
        (a0 • rm13Vecs 0 + a1 • rm13Vecs 1 + a2 • rm13Vecs 2 + a3 • rm13Vecs 3) = 0 →
      (rm13Vecs 2 * rm13Vecs 3) ⬝ᵥ
        (a0 • rm13Vecs 0 + a1 • rm13Vecs 1 + a2 • rm13Vecs 2 + a3 • rm13Vecs 3) = 0 →
      a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  decide

/-- Concrete `[[8, 3, 2]]` CSS-T witness `(RM(1,3), Span{1})` verifying joint consistency of
`IsCSSTPair`, `finrank_cssStabilizerCode`, `cssDist`, and `CSSTPair.IsMaxSecond`. -/
theorem witness_eight_three_two_csst :
    ∃ P : CSSTPair (Fin 8),
      Module.finrank ℂ (cssStabilizerCode P.code₁ P.code₂) = 2 ^ 3 ∧
      cssDist P.code₁ P.code₂ = 2 ∧
      P.IsMaxSecond := by
  have hCSST : IsCSSTPair rm13Code rep8Code := by
    rw [isCSSTPair_def]
    refine ⟨Submodule.span_mono (by simp), ?_⟩
    rw [rep8Code, Submodule.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, rm13Code, Submodule.schurSquare_span, Submodule.mem_euclideanDual_span]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    fin_cases i <;> fin_cases j <;>
      dsimp only [rm13Vecs] <;> decide
  let P : CSSTPair (Fin 8) := ⟨rm13Code, rep8Code, hCSST⟩
  have hlt : P.code₂ < P.code₁ := by
    rw [lt_iff_le_not_ge]
    refine ⟨hCSST.1, ?_⟩
    intro hle
    have hmem : rm13Vecs 1 ∈ rep8Code := hle (Submodule.subset_span ⟨1, rfl⟩)
    rw [rep8Code, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h0 : a * rm13Vecs 0 0 = rm13Vecs 1 0 := by simpa using congrFun ha 0
    have h4 : a * rm13Vecs 0 4 = rm13Vecs 1 4 := by simpa using congrFun ha 4
    have h0' : a = 0 := by simpa [rm13Vecs] using h0
    have h4' : a = 1 := by simpa [rm13Vecs] using h4
    exact absurd (h0'.symm.trans h4') (by decide)
  have hk2 : Module.finrank (ZMod 2) rep8Code = 1 := by
    have hnz : rm13Vecs 0 ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp [rm13Vecs] at h00
    rw [rep8Code, finrank_span_singleton hnz]
  have hk1 : Module.finrank (ZMod 2) rm13Code = 4 := by
    have hli : LinearIndependent (ZMod 2) rm13Vecs := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : c 0 = 0 := by
        simpa [Fin.sum_univ_four, rm13Vecs] using congrFun hc 0
      have h1 : c 0 + c 3 = 0 := by
        simpa [Fin.sum_univ_four, rm13Vecs] using congrFun hc 1
      have h2 : c 0 + c 2 = 0 := by
        simpa [Fin.sum_univ_four, rm13Vecs] using congrFun hc 2
      have h4 : c 0 + c 1 = 0 := by
        simpa [Fin.sum_univ_four, rm13Vecs] using congrFun hc 4
      fin_cases i
      · exact h0
      · simpa [h0] using h4
      · simpa [h0] using h2
      · simpa [h0] using h1
    rw [rm13Code, finrank_span_eq_card hli, Fintype.card_fin]
  have hfin : Module.finrank ℂ (cssStabilizerCode P.code₁ P.code₂) = 2 ^ 3 := by
    rw [finrank_cssStabilizerCode hCSST.1, hk1, hk2]
  have hwt_dual : ∀ z ∈ rep8Code.euclideanDual, z ≠ 0 → 2 ≤ hammingNorm z := by
    intro z hz hz0
    have hone : (1 : Fin 8 → ZMod 2) ∈ rep8Code := by
      rw [rep8Code, Submodule.mem_span_singleton]
      refine ⟨1, ?_⟩
      ext i
      fin_cases i <;> rfl
    have heven_code : BinaryCode.IsEven rep8Code.euclideanDual :=
      BinaryCode.isEven_iff_one_mem_euclideanDual.mpr
        (by simpa [euclideanDual_euclideanDual] using hone)
    have heven : Even (hammingNorm z) := BinaryCode.isEven_iff.mp heven_code z hz
    have hpos : 0 < hammingNorm z := hammingNorm_pos_iff.mpr hz0
    obtain ⟨m, hm⟩ := heven
    omega
  have hd_ge : 2 ≤ cssDist P.code₁ P.code₂ := by
    have h1 := cssDistENat_ge_of_isCSSTPair hCSST
    rw [← coe_cssDist_of_lt hlt] at h1
    have h2 : (2 : ℕ∞) ≤ Set.hammingMinDistENat (rep8Code.euclideanDual : Set (Fin 8 → ZMod 2)) :=
      (Set.le_hammingMinDistENat_iff_hammingNorm).mpr (fun z hz hz0 ↦ by
        exact_mod_cast hwt_dual z hz hz0)
    exact Nat.cast_le.mp (le_trans h2 h1)
  have hd_le : cssDist P.code₁ P.code₂ ≤ 2 := by
    let z0 : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 0, 0]
    have hz0_2 : z0 ∈ rep8Code.euclideanDual := by
      rw [rep8Code, Submodule.mem_euclideanDual_span]
      rintro _ rfl
      rw [dotProduct_fin8]
      dsimp only [z0, rm13Vecs]
      decide
    have hz0_1 : z0 ∉ rm13Code.euclideanDual := by
      rw [rm13Code, Submodule.mem_euclideanDual_span]
      intro hmem
      have h3 := hmem (Set.mem_range_self 3)
      rw [dotProduct_fin8] at h3
      simp [z0, rm13Vecs] at h3
    have hwtz0 : hammingNorm z0 = 2 := by
      simp [z0, hammingNorm_fin8]
    exact le_trans (cssDist_le_hammingNorm_right hlt hz0_2 hz0_1) (le_of_eq hwtz0)
  have hmax : P.IsMaxSecond := by
    rw [CSSTPair.isMaxSecond_iff]
    apply le_antisymm (isCSSTPair_iff_le_relativeHull.mp hCSST)
    intro x hx
    rw [Submodule.mem_relativeHull, rm13Code, Submodule.schurSquare_span,
      Submodule.mem_euclideanDual_span] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hx1
    obtain ⟨c, rfl⟩ := hx1
    have h12 : (rm13Vecs 1 * rm13Vecs 2) ⬝ᵥ
        (c 0 • rm13Vecs 0 + c 1 • rm13Vecs 1 + c 2 • rm13Vecs 2 + c 3 • rm13Vecs 3) = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using
        hx2 ⟨rm13Vecs 1, ⟨1, rfl⟩, rm13Vecs 2, ⟨2, rfl⟩, rfl⟩
    have h13 : (rm13Vecs 1 * rm13Vecs 3) ⬝ᵥ
        (c 0 • rm13Vecs 0 + c 1 • rm13Vecs 1 + c 2 • rm13Vecs 2 + c 3 • rm13Vecs 3) = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using
        hx2 ⟨rm13Vecs 1, ⟨1, rfl⟩, rm13Vecs 3, ⟨3, rfl⟩, rfl⟩
    have h23 : (rm13Vecs 2 * rm13Vecs 3) ⬝ᵥ
        (c 0 • rm13Vecs 0 + c 1 • rm13Vecs 1 + c 2 • rm13Vecs 2 + c 3 • rm13Vecs 3) = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using
        hx2 ⟨rm13Vecs 2, ⟨2, rfl⟩, rm13Vecs 3, ⟨3, rfl⟩, rfl⟩
    obtain ⟨hc1, hc2, hc3⟩ := rm13_span_elim (c 0) (c 1) (c 2) (c 3) h12 h13 h23
    rw [rep8Code, Submodule.mem_span_singleton]
    refine ⟨c 0, ?_⟩
    simp [Fin.sum_univ_four, hc1, hc2, hc3]
  exact ⟨P, hfin, le_antisymm hd_le hd_ge, hmax⟩

end CSSTPoset

end QuantumCoding
