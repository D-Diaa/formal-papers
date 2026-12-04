module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.LegendreSymbol.Complex
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Qudit Quantum Error-Correcting Codes and the Calderbank–Shor–Steane Construction

This module develops Hilbert-space foundations for $q$-ary qudit quantum error-correcting codes
and the Calderbank–Shor–Steane (CSS) construction over finite fields:
1. **Minimum Hamming weight** (`Set.hammingMinWeight`): infimum weight `sInf (hammingNorm '' E)`
   with attainment, anti-monotonicity, and subcode-difference bounds/equalities.
2. **Qudit spaces, generalized Pauli operators, and local site support** (`namespace Coding`):
   `QuditSpace F ι = EuclideanSpace ℂ (ι → F)`, symplectic Pauli support/weight, Weyl–Heisenberg
   operators `quditPauli` / `stdQuditPauli`, local site support `IsSupportedOnSites`, and finite
   Fourier inversion equating local operators on $S$ with the complex span of Pauli operators
   supported in $S$.
3. **Knill–Laflamme error detection and $\llbracket n, k, d \rrbracket_q$ qudit codes**:
   `IsQuantumErrorDetecting`, its Pauli reduction `isQuantumErrorDetecting_iff_stdQuditPauli`,
   `IsQuditQuantumCode`, and `IsExactQuditQuantumCode`.
4. **Calderbank–Shor–Steane (CSS) construction and sharpness**: `cssCosetVector`, `cssQuantumCode`,
   `cssDistance`, `IsDegenerateCSS`, `finrank_cssQuantumCode`, exact Knill–Laflamme detection and
   $(d + 1)$-sharpness for $C_1 < C_2$, orthogonal-pair corollaries, and non-degenerate
   $\llbracket 4, 2, 2 \rrbracket_2$ and degenerate $\llbracket 5, 2, 2 \rrbracket_2$ benchmarks.

## Main declarations

* `Set.hammingMinWeight`, `Set.hammingMinWeight_def`, `Set.hammingMinWeight_empty`,
  `Set.exists_mem_hammingNorm_eq_hammingMinWeight`, `Set.le_hammingMinWeight_iff`,
  `Set.hammingMinWeight_anti`, `Set.hammingMinWeight_diff_singleton_zero`,
  `Set.hammingMinDist_le_hammingMinWeight_diff`,
  `Set.hammingMinWeight_diff_eq_hammingMinDist_of_lt`.
* `Submodule.euclideanDual_lt_euclideanDual_iff`, `Submodule.coe_diff_nonempty_of_lt`,
  `Submodule.coe_euclideanDual_diff_nonempty_of_lt`.
* `Coding.QuditSpace`, `Coding.pauliSupport`, `Coding.pauliWeight`, `Coding.quditPauli`,
  `Coding.stdQuditPauli`, `Coding.quditPauli_comp_quditPauli`, `Coding.IsSupportedOnSites`,
  `Coding.isSupportedOnSites_iff_mem_span_quditPauli`,
  `Coding.isSupportedOnSites_iff_mem_span_stdQuditPauli`.
* `Coding.IsQuantumErrorDetecting`, `Coding.isQuantumErrorDetecting_iff_stdQuditPauli`,
  `Coding.IsQuditQuantumCode`, `Coding.IsExactQuditQuantumCode`.
* `Coding.cssCosetVector`, `Coding.cssQuantumCode`, `Coding.cssDistance`,
  `Coding.IsDegenerateCSS`, `Coding.inner_cssCosetVector_quditPauli`,
  `Coding.finrank_cssQuantumCode`, `Coding.min_hammingMinDist_le_cssDistance`,
  `Coding.isExactQuditQuantumCode_cssQuantumCode`, `Coding.isQuditQuantumCode_cssQuantumCode`,
  `Coding.isExactQuditQuantumCode_cssQuantumCode_euclideanDual_right`.
* `Coding.binaryCSSRep4`, `Coding.binaryCSSParity4`, `Coding.not_isDegenerateCSS_binaryCSS4`,
  `Coding.isExactQuditQuantumCode_binaryCSS4`, `Coding.binaryDegenerateCSSSub5`,
  `Coding.binaryDegenerateCSSSuper5`, `Coding.isDegenerateCSS_binaryCSS5`,
  `Coding.isExactQuditQuantumCode_binaryCSS5`.
-/

public section

open Finset
open scoped BigOperators InnerProductSpace

/-! ### 1. Minimum Hamming weight of arbitrary codeword sets and subcode differences -/

namespace Submodule

section SubcodeDiff

variable {R ι : Type*} [Semiring R]

/-- For any strict inclusion `C₁ < C₂` of submodules, `(C₂ : Set (ι → R)) \ C₁` is nonempty. -/
theorem coe_diff_nonempty_of_lt {C₁ C₂ : Submodule R (ι → R)} (h : C₁ < C₂) :
    ((C₂ : Set (ι → R)) \ C₁).Nonempty := by
  obtain ⟨x, hx₂, hx₁⟩ := IsConcreteLE.exists_of_lt h; exact ⟨x, hx₂, hx₁⟩

end SubcodeDiff

section DualDiff

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Over a field, Euclidean duality strictly reverses strict inclusion of linear codes. -/
theorem euclideanDual_lt_euclideanDual_iff {C₁ C₂ : Submodule F (ι → F)} :
    C₁.euclideanDual < C₂.euclideanDual ↔ C₂ < C₁ := by
  simp only [lt_iff_le_not_ge, euclideanDual_le_euclideanDual_iff]

/-- Whenever `C₁ < C₂` over a field, `(C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual` is
nonempty. -/
theorem coe_euclideanDual_diff_nonempty_of_lt {C₁ C₂ : Submodule F (ι → F)} (h : C₁ < C₂) :
    ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).Nonempty :=
  coe_diff_nonempty_of_lt (euclideanDual_lt_euclideanDual_iff.mpr h)

end DualDiff

end Submodule

namespace Set

section General

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)] [∀ i, Zero (β i)]

/-- The minimum Hamming weight of a set of words `E`, defined as `sInf (hammingNorm '' E)`. -/
noncomputable def hammingMinWeight (E : Set (∀ i, β i)) : ℕ := sInf (hammingNorm '' E)

/-- Definitional expansion of `Set.hammingMinWeight` as `sInf (hammingNorm '' E)`. -/
theorem hammingMinWeight_def (E : Set (∀ i, β i)) :
    E.hammingMinWeight = sInf (hammingNorm '' E) := by rfl

/-- The minimum Hamming weight of the empty word set is `0`. -/
@[simp]
theorem hammingMinWeight_empty : (∅ : Set (∀ i, β i)).hammingMinWeight = 0 := by
  simp [hammingMinWeight_def]

variable {E E₁ E₂ : Set (∀ i, β i)}

/-- `E.hammingMinWeight` is bounded above by the Hamming weight of any element of `E`. -/
theorem hammingMinWeight_le {x : ∀ i, β i} (hx : x ∈ E) : E.hammingMinWeight ≤ hammingNorm x :=
  Nat.sInf_le ⟨x, hx, rfl⟩

/-- Every nonempty set of words attains its minimum Hamming weight at some word in the set. -/
theorem exists_mem_hammingNorm_eq_hammingMinWeight (hE : E.Nonempty) :
    ∃ x ∈ E, hammingNorm x = E.hammingMinWeight := by
  obtain ⟨x, hx, hw⟩ := Nat.sInf_mem (hE.image hammingNorm); exact ⟨x, hx, hw⟩

/-- Lower bounds on `E.hammingMinWeight` for nonempty `E` coincide with uniform lower bounds on
`hammingNorm x` across `x ∈ E`. -/
theorem le_hammingMinWeight_iff (hE : E.Nonempty) {d : ℕ} :
    d ≤ E.hammingMinWeight ↔ ∀ x ∈ E, d ≤ hammingNorm x := by
  refine ⟨fun hd x hx ↦ hd.trans (hammingMinWeight_le hx), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hw⟩ := exists_mem_hammingNorm_eq_hammingMinWeight hE; exact hw ▸ hd x hx

/-- `E.hammingMinWeight` is positive iff `E` is nonempty and avoids `0`. -/
@[simp]
theorem hammingMinWeight_pos_iff : 0 < E.hammingMinWeight ↔ E.Nonempty ∧ 0 ∉ E := by
  refine ⟨fun hpos ↦ ⟨?_, fun h0 ↦ absurd (hammingMinWeight_le h0) (by simp [hpos.ne'])⟩, ?_⟩
  · rcases E.eq_empty_or_nonempty with rfl | hne
    · simp at hpos
    · exact hne
  · rintro ⟨hne, h0⟩; rw [Nat.pos_iff_ne_zero]; intro hz
    obtain ⟨x, hx, hw⟩ := exists_mem_hammingNorm_eq_hammingMinWeight hne
    rw [hz, hammingNorm_eq_zero] at hw; exact h0 (hw ▸ hx)

/-- Anti-monotonicity of minimum Hamming weight: if `∅ ≠ E₁ ⊆ E₂`, then
`E₂.hammingMinWeight ≤ E₁.hammingMinWeight`. -/
theorem hammingMinWeight_anti (hE₁ : E₁.Nonempty) (hSub : E₁ ⊆ E₂) :
    E₂.hammingMinWeight ≤ E₁.hammingMinWeight := by
  obtain ⟨x, hx, hw⟩ := exists_mem_hammingNorm_eq_hammingMinWeight hE₁
  exact hw ▸ hammingMinWeight_le (hSub hx)

end General

section AdditiveAndLinear

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)] [∀ i, AddGroup (β i)]

/-- For any additive code `C`, the minimum Hamming weight of its nonzero words equals its minimum
Hamming distance `hammingMinDist`. -/
@[simp]
theorem hammingMinWeight_diff_singleton_zero_addSubgroup (C : AddSubgroup (∀ i, β i)) :
    ((C : Set (∀ i, β i)) \ {0}).hammingMinWeight = (C : Set (∀ i, β i)).hammingMinDist := by
  rw [hammingMinWeight_def, hammingMinDist_eq_sInf_hammingNorm]; congr 1; ext d; simp [and_assoc]

end AdditiveAndLinear

section LinearCode

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq R]

/-- For any linear code `C`, `((C : Set (ι → R)) \ {0}).hammingMinWeight` equals
`(C : Set (ι → R)).hammingMinDist`. -/
@[simp]
theorem hammingMinWeight_diff_singleton_zero (C : TauCeti.LinearCode R ι) :
    ((C : Set (ι → R)) \ {0}).hammingMinWeight = (C : Set (ι → R)).hammingMinDist :=
  hammingMinWeight_diff_singleton_zero_addSubgroup C.toAddSubgroup

/-- For `C₁ < C₂`, `1 ≤ ((C₂ : Set (ι → R)) \ C₁).hammingMinWeight`. -/
theorem one_le_hammingMinWeight_diff_of_lt {C₁ C₂ : TauCeti.LinearCode R ι} (h : C₁ < C₂) :
    1 ≤ ((C₂ : Set (ι → R)) \ C₁).hammingMinWeight :=
  Nat.succ_le_of_lt <| hammingMinWeight_pos_iff.mpr
    ⟨Submodule.coe_diff_nonempty_of_lt h, fun h0 ↦ h0.2 C₁.zero_mem⟩

/-- For `C₁ < C₂`, the minimum distance of `C₂` is at most
`((C₂ : Set (ι → R)) \ C₁).hammingMinWeight`. -/
theorem hammingMinDist_le_hammingMinWeight_diff {C₁ C₂ : TauCeti.LinearCode R ι} (h : C₁ < C₂) :
    (C₂ : Set (ι → R)).hammingMinDist ≤ ((C₂ : Set (ι → R)) \ C₁).hammingMinWeight := by
  rw [← hammingMinWeight_diff_singleton_zero C₂]
  exact hammingMinWeight_anti (Submodule.coe_diff_nonempty_of_lt h) fun x ⟨hx₂, hx₁⟩ ↦
    ⟨hx₂, fun hx0 ↦ hx₁ ((mem_singleton_iff.mp hx0) ▸ C₁.zero_mem)⟩

/-- Whenever `C₁ = ⊥` or `(C₂ : Set (ι → R)).hammingMinDist < (C₁ : Set (ι → R)).hammingMinDist`,
`((C₂ : Set (ι → R)) \ C₁).hammingMinWeight = (C₂ : Set (ι → R)).hammingMinDist`. -/
theorem hammingMinWeight_diff_eq_hammingMinDist_of_lt {C₁ C₂ : TauCeti.LinearCode R ι}
    (hDist : C₁ = ⊥ ∨
      (C₂ : Set (ι → R)).hammingMinDist < (C₁ : Set (ι → R)).hammingMinDist) :
    ((C₂ : Set (ι → R)) \ C₁).hammingMinWeight = (C₂ : Set (ι → R)).hammingMinDist := by
  rcases eq_or_ne C₂ ⊥ with rfl | hC₂
  · have hEmpty : ({0} : Set (ι → R)) \ C₁ = ∅ := by
      ext x; simp only [mem_sdiff, mem_singleton_iff, SetLike.mem_coe, mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl; exact not_not.mpr C₁.zero_mem
    simp [hEmpty]
  · rcases hDist with rfl | hlt
    · simp
    · have hC₂Add : C₂.toAddSubgroup ≠ ⊥ := fun hbot ↦
        hC₂ (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp hbot x)
      obtain ⟨x, hx₂, hx0, hw⟩ :=
        exists_hammingNorm_eq_hammingMinDist (E := C₂.toAddSubgroup) hC₂Add
      have hw' : hammingNorm x = (C₂ : Set (ι → R)).hammingMinDist := hw
      have hx₁ : x ∉ C₁ := fun hx₁ ↦ by
        have hle := hammingMinDist_le_hammingNorm (C := (C₁ : Set (ι → R))) C₁.zero_mem hx₁ hx0
        omega
      have hmem : x ∈ (C₂ : Set (ι → R)) \ C₁ := ⟨hx₂, hx₁⟩
      apply le_antisymm (hw' ▸ hammingMinWeight_le hmem)
      rw [← hammingMinWeight_diff_singleton_zero C₂]
      exact hammingMinWeight_anti ⟨x, hmem⟩ fun y ⟨hy₂, hy₁⟩ ↦
        ⟨hy₂, fun hy0 ↦ hy₁ ((mem_singleton_iff.mp hy0) ▸ C₁.zero_mem)⟩

end LinearCode

end Set

/-! ### 2. Qudit Hilbert space, Weyl–Heisenberg Pauli operators, and local site support -/

namespace Coding

open TauCeti

/-- The $n$-qudit complex Hilbert space $\ell^2(\iota \to F, \mathbb{C})$ over alphabet `F` and
coordinate index type `ι`. -/
abbrev QuditSpace (F ι : Type*) : Type _ := EuclideanSpace ℂ (ι → F)

section PauliSupportAndWeight

variable {F ι : Type*} [Zero F] [Fintype ι] [DecidableEq F]

/-- The symplectic support of `(a, b)`, consisting of all sites `i` with `a i ≠ 0` or `b i ≠ 0`. -/
def pauliSupport (a b : ι → F) : Finset ι := Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0

/-- Definitional expansion of `Coding.pauliSupport`. -/
theorem pauliSupport_def (a b : ι → F) :
    pauliSupport a b = Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0 := by rfl

/-- Site membership characterization of `Coding.pauliSupport`. -/
@[simp, grind =]
theorem mem_pauliSupport_iff {a b : ι → F} {i : ι} :
    i ∈ pauliSupport a b ↔ a i ≠ 0 ∨ b i ≠ 0 := by simp [pauliSupport_def]

/-- Symmetry of `Coding.pauliSupport` in its two arguments. -/
theorem pauliSupport_comm (a b : ι → F) : pauliSupport a b = pauliSupport b a := by
  ext i; simp [or_comm]

/-- The Pauli support of `(0, 0)` is empty. -/
@[simp]
theorem pauliSupport_zero_zero : pauliSupport (0 : ι → F) 0 = ∅ := by ext i; simp

/-- The symplectic Pauli weight `#(pauliSupport a b)`. -/
def pauliWeight (a b : ι → F) : ℕ := #(pauliSupport a b)

/-- Definitional expansion of `Coding.pauliWeight`. -/
theorem pauliWeight_def (a b : ι → F) : pauliWeight a b = #(pauliSupport a b) := by rfl

/-- Evaluating `pauliWeight` with `b = 0` recovers `hammingNorm a`. -/
@[simp]
theorem pauliWeight_zero_right (a : ι → F) : pauliWeight a 0 = hammingNorm a := by
  rw [pauliWeight_def, hammingNorm]; congr 1; ext i; simp

/-- Evaluating `pauliWeight` with `a = 0` recovers `hammingNorm b`. -/
@[simp]
theorem pauliWeight_zero_left (b : ι → F) : pauliWeight 0 b = hammingNorm b := by
  rw [pauliWeight_def, hammingNorm]; congr 1; ext i; simp

/-- The symplectic Pauli weight of `(0, 0)` is `0`. -/
theorem pauliWeight_zero_zero : pauliWeight (0 : ι → F) 0 = 0 := by simp

/-- `pauliWeight a b = 0` iff `a = 0` and `b = 0`. -/
@[simp]
theorem pauliWeight_eq_zero_iff {a b : ι → F} : pauliWeight a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [pauliWeight_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [funext_iff, forall_and]

/-- Symmetry of `Coding.pauliWeight` in its two arguments. -/
theorem pauliWeight_comm (a b : ι → F) : pauliWeight a b = pauliWeight b a := by
  rw [pauliWeight_def, pauliWeight_def, pauliSupport_comm]

/-- `hammingNorm a` never exceeds `pauliWeight a b`. -/
@[simp]
theorem hammingNorm_le_pauliWeight_left (a b : ι → F) : hammingNorm a ≤ pauliWeight a b := by
  rw [hammingNorm, pauliWeight_def]
  exact Finset.card_le_card fun i hi ↦ mem_pauliSupport_iff.mpr (Or.inl (by simpa using hi))

/-- `hammingNorm b` never exceeds `pauliWeight a b`. -/
@[simp]
theorem hammingNorm_le_pauliWeight_right (a b : ι → F) : hammingNorm b ≤ pauliWeight a b := by
  rw [pauliWeight_comm]; exact hammingNorm_le_pauliWeight_left b a

/-- `pauliWeight a b` never exceeds `Fintype.card ι`. -/
theorem pauliWeight_le_card (a b : ι → F) : pauliWeight a b ≤ Fintype.card ι :=
  Finset.card_filter_le _ _

end PauliSupportAndWeight

section QuditPauli

variable {F ι : Type*} [Ring F] [Fintype ι]

/-- The Weyl–Heisenberg (generalized Pauli) operator $P_\psi(a, b)$ on `QuditSpace F ι`, acting by
$(P_\psi(a, b) u)(x) = \psi(b \cdot x)\, u(x - a)$. -/
noncomputable def quditPauli (ψ : AddChar F ℂ) (a b : ι → F) :
    QuditSpace F ι →ₗ[ℂ] QuditSpace F ι where
  toFun u := WithLp.toLp 2 fun x ↦ ψ (b ⬝ᵥ x) * u.ofLp (x - a)
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c u := by ext x; simp [mul_left_comm]

/-- Definitional action of `Coding.quditPauli` on a vector `u`. -/
theorem quditPauli_def (ψ : AddChar F ℂ) (a b : ι → F) (u : QuditSpace F ι) :
    quditPauli ψ a b u = WithLp.toLp 2 fun x ↦ ψ (b ⬝ᵥ x) * u.ofLp (x - a) := by rfl

/-- Coordinate evaluation of `Coding.quditPauli`. -/
@[simp, grind =]
theorem quditPauli_apply (ψ : AddChar F ℂ) (a b : ι → F) (u : QuditSpace F ι) (x : ι → F) :
    (quditPauli ψ a b u).ofLp x = ψ (b ⬝ᵥ x) * u.ofLp (x - a) := by rfl

/-- At `(0, 0)`, the generalized Pauli operator is the identity map. -/
@[simp]
theorem quditPauli_zero_zero (ψ : AddChar F ℂ) :
    quditPauli ψ (0 : ι → F) 0 = LinearMap.id := by ext u x; simp

/-- Action of `quditPauli ψ a b` on a computational basis ket `EuclideanSpace.single z 1`. -/
theorem quditPauli_single [DecidableEq F] (ψ : AddChar F ℂ) (a b z : ι → F) :
    quditPauli ψ a b (EuclideanSpace.single z (1 : ℂ)) =
      ψ (b ⬝ᵥ (z + a)) • EuclideanSpace.single (z + a) (1 : ℂ) := by
  ext x; simp only [quditPauli_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases h : x - a = z
  · have hx := sub_eq_iff_eq_add.mp h; subst hx; simp [h]
  · have hx : x ≠ z + a := fun heq ↦ h (by rw [heq, add_sub_cancel_right])
    simp [h, hx]

/-- Weyl–Heisenberg composition law:
$P_\psi(a_1, b_1) \circ P_\psi(a_2, b_2) = \psi(- b_2 \cdot a_1)\, P_\psi(a_1 + a_2, b_1 + b_2)$. -/
theorem quditPauli_comp_quditPauli (ψ : AddChar F ℂ) (a₁ b₁ a₂ b₂ : ι → F) :
    (quditPauli ψ a₁ b₁).comp (quditPauli ψ a₂ b₂) =
      ψ (-(b₂ ⬝ᵥ a₁)) • quditPauli ψ (a₁ + a₂) (b₁ + b₂) := by
  ext u x
  simp only [LinearMap.comp_apply, quditPauli_apply, LinearMap.smul_apply, PiLp.smul_apply,
    smul_eq_mul, sub_sub]
  have hdot : -(b₂ ⬝ᵥ a₁) + (b₁ + b₂) ⬝ᵥ x = b₁ ⬝ᵥ x + b₂ ⬝ᵥ (x - a₁) := by
    rw [add_dotProduct, dotProduct_sub]; abel
  rw [← mul_assoc, ← ψ.map_add_eq_mul, ← hdot, ψ.map_add_eq_mul, mul_assoc]

end QuditPauli

section QuditPauliComm

variable {F ι : Type*} [CommRing F] [Fintype ι]

/-- Twisted symplectic commutation law for generalized Pauli operators over a commutative ring. -/
theorem quditPauli_comm_quditPauli (ψ : AddChar F ℂ) (a₁ b₁ a₂ b₂ : ι → F) :
    (quditPauli ψ a₁ b₁).comp (quditPauli ψ a₂ b₂) =
      ψ (b₁ ⬝ᵥ a₂ - b₂ ⬝ᵥ a₁) • (quditPauli ψ a₂ b₂).comp (quditPauli ψ a₁ b₁) := by
  rw [quditPauli_comp_quditPauli, quditPauli_comp_quditPauli, add_comm a₂ a₁, add_comm b₂ b₁,
    smul_smul, ← ψ.map_add_eq_mul, show b₁ ⬝ᵥ a₂ - b₂ ⬝ᵥ a₁ + -(b₁ ⬝ᵥ a₂) = -(b₂ ⬝ᵥ a₁) by abel]

end QuditPauliComm

section StdQuditPauli

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι]

/-- The standard generalized Pauli operator on `QuditSpace F ι` over a finite field `F`, defined via
`AddChar.FiniteField.primitiveChar_to_Complex F`. -/
noncomputable def stdQuditPauli (a b : ι → F) : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι :=
  quditPauli (AddChar.FiniteField.primitiveChar_to_Complex F) a b

/-- Definitional expansion of `Coding.stdQuditPauli`. -/
theorem stdQuditPauli_def (a b : ι → F) :
    stdQuditPauli a b = quditPauli (AddChar.FiniteField.primitiveChar_to_Complex F) a b := by rfl

/-- Coordinate evaluation of `Coding.stdQuditPauli`. -/
@[simp, grind =]
theorem stdQuditPauli_apply (a b : ι → F) (u : QuditSpace F ι) (x : ι → F) :
    (stdQuditPauli a b u).ofLp x =
      AddChar.FiniteField.primitiveChar_to_Complex F (b ⬝ᵥ x) * u.ofLp (x - a) := by rfl

/-- At `(0, 0)`, `stdQuditPauli` is the identity operator. -/
@[simp]
theorem stdQuditPauli_zero_zero : stdQuditPauli (0 : ι → F) 0 = LinearMap.id :=
  quditPauli_zero_zero _

end StdQuditPauli

section LocalSiteSupport

variable {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- A linear operator `E` on `QuditSpace F ι` is *supported on the site subset* `S` if its
computational-basis matrix entries vanish when input and output differ outside `S` and depend only
on the restrictions to `S` when they agree outside `S`. -/
def IsSupportedOnSites (S : Finset ι) (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) : Prop :=
  (∀ x y : ι → F, (∃ i ∉ S, x i ≠ y i) →
    ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ = 0) ∧
  (∀ x x' y y' : ι → F,
    (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
    (∀ i ∉ S, x i = y i ∧ x' i = y' i) →
    ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ =
      ⟪EuclideanSpace.single y' (1 : ℂ), E (EuclideanSpace.single x' (1 : ℂ))⟫_ℂ)

/-- Unfolding characterization of `Coding.IsSupportedOnSites`. -/
theorem isSupportedOnSites_iff {S : Finset ι} {E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι} :
    IsSupportedOnSites S E ↔
      (∀ x y : ι → F, (∃ i ∉ S, x i ≠ y i) →
        ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ = 0) ∧
      (∀ x x' y y' : ι → F,
        (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
        (∀ i ∉ S, x i = y i ∧ x' i = y' i) →
        ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ =
          ⟪EuclideanSpace.single y' (1 : ℂ), E (EuclideanSpace.single x' (1 : ℂ))⟫_ℂ) := by rfl

private lemma inner_single_map_single (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) (x y : ι → F) :
    ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ =
      (E (EuclideanSpace.single x (1 : ℂ))).ofLp y := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The zero operator is supported on any site set `S`. -/
@[simp]
theorem isSupportedOnSites_zero (S : Finset ι) :
    IsSupportedOnSites S (0 : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Site support is closed under operator addition. -/
theorem IsSupportedOnSites.add {S : Finset ι} {E₁ E₂ : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι}
    (h₁ : IsSupportedOnSites S E₁) (h₂ : IsSupportedOnSites S E₂) :
    IsSupportedOnSites S (E₁ + E₂) := by
  refine ⟨fun x y hxy ↦ ?_, fun x x' y y' hin hout ↦ ?_⟩
  · simp [LinearMap.add_apply, inner_add_right, h₁.1 x y hxy, h₂.1 x y hxy]
  · simp [LinearMap.add_apply, inner_add_right, h₁.2 x x' y y' hin hout,
      h₂.2 x x' y y' hin hout]

/-- Site support is closed under complex scalar multiplication. -/
theorem IsSupportedOnSites.smul {S : Finset ι} {E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι}
    (c : ℂ) (h : IsSupportedOnSites S E) :
    IsSupportedOnSites S (c • E) := by
  refine ⟨fun x y hxy ↦ ?_, fun x x' y y' hin hout ↦ ?_⟩
  · simp [LinearMap.smul_apply, inner_smul_right, h.1 x y hxy]
  · simp [LinearMap.smul_apply, inner_smul_right, h.2 x x' y y' hin hout]

/-- Site support is monotone with respect to enlarging the site subset. -/
theorem IsSupportedOnSites.mono {S₁ S₂ : Finset ι} {E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι}
    (hSub : S₁ ⊆ S₂) (hE : IsSupportedOnSites S₁ E) :
    IsSupportedOnSites S₂ E := by
  refine ⟨fun x y ⟨i, hi, hne⟩ ↦ hE.1 x y ⟨i, fun hi₁ ↦ hi (hSub hi₁), hne⟩,
    fun x x' y y' hin hout ↦ ?_⟩
  by_cases hdiff : ∃ i ∈ S₂, i ∉ S₁ ∧ x i ≠ y i
  · obtain ⟨i, hi₂, hi₁, hne⟩ := hdiff
    rcases hin i hi₂ with ⟨hx, hy⟩
    have hne' : x' i ≠ y' i := by rw [← hx, ← hy]; exact hne
    rw [hE.1 x y ⟨i, hi₁, hne⟩, hE.1 x' y' ⟨i, hi₁, hne'⟩]
  · push Not at hdiff
    refine hE.2 x x' y y' (fun i hi₁ ↦ hin i (hSub hi₁)) fun i hi₁ ↦ ?_
    by_cases hi₂ : i ∈ S₂
    · rcases hin i hi₂ with ⟨hx, hy⟩
      exact ⟨hdiff i hi₂ hi₁, hx.symm.trans ((hdiff i hi₂ hi₁).trans hy)⟩
    · exact hout i hi₂

end LocalSiteSupport

section FourierLocalSpan

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- Every `quditPauli ψ a b` with `pauliSupport a b ⊆ S` is supported on `S`. -/
theorem isSupportedOnSites_quditPauli (ψ : AddChar F ℂ) {S : Finset ι} {a b : ι → F}
    (hS : pauliSupport a b ⊆ S) :
    IsSupportedOnSites S (quditPauli ψ a b) := by
  have ha0 : ∀ i ∉ S, a i = 0 := fun i hi ↦ by
    by_contra hne; exact hi (hS (mem_pauliSupport_iff.mpr (Or.inl hne)))
  have hb0 : ∀ i ∉ S, b i = 0 := fun i hi ↦ by
    by_contra hne; exact hi (hS (mem_pauliSupport_iff.mpr (Or.inr hne)))
  refine ⟨fun x y ⟨i, hi, hne⟩ ↦ ?_, fun x x' y y' hin hout ↦ ?_⟩
  · rw [inner_single_map_single, quditPauli_apply, PiLp.single_apply]
    have hne' : y - a ≠ x := fun heq ↦ hne <| by
      have hcoord := congr_fun heq i; simp [ha0 i hi] at hcoord; exact hcoord.symm
    simp [hne']
  · rw [inner_single_map_single, inner_single_map_single, quditPauli_apply, quditPauli_apply,
      PiLp.single_apply, PiLp.single_apply]
    have heq_cond : (y - a = x) ↔ (y' - a = x') := by
      simp only [funext_iff, Pi.sub_apply]; refine forall_congr' fun i ↦ ?_
      by_cases hi : i ∈ S
      · rw [(hin i hi).1, (hin i hi).2]
      · simp [ha0 i hi, (hout i hi).1, (hout i hi).2]
    have hbdot : b ⬝ᵥ y = b ⬝ᵥ y' := Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i ∈ S
      · rw [(hin i hi).2]
      · simp [hb0 i hi]
    by_cases hyx : y - a = x
    · simp [hyx, heq_cond.mp hyx, hbdot]
    · simp [hyx, mt heq_cond.mpr hyx]

/-- Every `stdQuditPauli a b` is supported on `pauliSupport a b`. -/
theorem isSupportedOnSites_stdQuditPauli (a b : ι → F) :
    IsSupportedOnSites (pauliSupport a b) (stdQuditPauli a b) :=
  isSupportedOnSites_quditPauli _ Finset.Subset.rfl

private noncomputable def pauliFourierCoeff (ψ : AddChar F ℂ)
    (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) (a b : ι → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ *
    ∑ z : ι → F, ψ (-(b ⬝ᵥ z)) *
      ⟪EuclideanSpace.single z (1 : ℂ), E (EuclideanSpace.single (z - a) (1 : ℂ))⟫_ℂ

private lemma sum_pauliFourierCoeff_mul {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) (a y : ι → F) :
    ∑ b : ι → F, pauliFourierCoeff ψ E a b * ψ (b ⬝ᵥ y) =
      ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single (y - a) (1 : ℂ))⟫_ℂ := by
  have hcard : ((Fintype.card F : ℂ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  unfold pauliFourierCoeff; simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ z : ι → F,
      (∑ b : ι → F, ψ (-(b ⬝ᵥ z)) *
          ⟪EuclideanSpace.single z (1 : ℂ), E (EuclideanSpace.single (z - a) (1 : ℂ))⟫_ℂ *
          ψ (b ⬝ᵥ y)) =
        ⟪EuclideanSpace.single z (1 : ℂ), E (EuclideanSpace.single (z - a) (1 : ℂ))⟫_ℂ *
          ∑ b : ι → F, ψ ((y - z) ⬝ᵥ b) := fun z ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdot : (y - z) ⬝ᵥ b = -(b ⬝ᵥ z) + b ⬝ᵥ y := by rw [dotProduct_comm, dotProduct_sub]; abel
    rw [hdot, ψ.map_add_eq_mul]; ring
  simp_rw [hinner, AddChar.sum_apply_dotProduct hψ, mul_ite, mul_zero, sub_eq_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm _ ((Fintype.card F : ℂ) ^ Fintype.card ι), inv_mul_cancel_left₀ hcard]

private lemma eq_sum_pauliFourierCoeff {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) :
    E = ∑ a : ι → F, ∑ b : ι → F, pauliFourierCoeff ψ E a b • quditPauli ψ a b := by
  ext u y
  have hu : u = ∑ x : ι → F, u.ofLp x • EuclideanSpace.single x (1 : ℂ) := by
    ext z; change (EuclideanSpace.projₗ z) u = (EuclideanSpace.projₗ z) _
    rw [map_sum]; simp [EuclideanSpace.projₗ]
  have hlhs : (E u).ofLp y =
      ∑ x : ι → F, u.ofLp x *
        ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ := by
    conv_lhs => rw [hu, map_sum]
    change (EuclideanSpace.projₗ y) _ = _; rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [LinearMap.map_smul, EuclideanSpace.projₗ, PiLp.projₗ_apply, PiLp.smul_apply, smul_eq_mul,
      inner_single_map_single]
  have hrhs :
      ((∑ a : ι → F, ∑ b : ι → F, pauliFourierCoeff ψ E a b • quditPauli ψ a b) u).ofLp y =
        ∑ a : ι → F,
          (∑ b : ι → F, pauliFourierCoeff ψ E a b * ψ (b ⬝ᵥ y)) * u.ofLp (y - a) := by
    rw [LinearMap.sum_apply]; change (EuclideanSpace.projₗ y) _ = _; rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.sum_apply, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [LinearMap.smul_apply, EuclideanSpace.projₗ, PiLp.projₗ_apply, PiLp.smul_apply,
      quditPauli_apply, smul_eq_mul]; ring
  rw [hlhs, hrhs]; simp_rw [sum_pauliFourierCoeff_mul hψ]; rw [← (Equiv.subLeft y).sum_comp]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [Equiv.subLeft_apply, mul_comm]

private lemma pauliFourierCoeff_eq_zero_of_not_subset {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {S : Finset ι} {E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι} (hE : IsSupportedOnSites S E)
    {a b : ι → F} (hnot : ¬ pauliSupport a b ⊆ S) :
    pauliFourierCoeff ψ E a b = 0 := by
  unfold pauliFourierCoeff
  let M : (ι → F) → ℂ := fun z ↦
    ⟪EuclideanSpace.single z (1 : ℂ), E (EuclideanSpace.single (z - a) (1 : ℂ))⟫_ℂ
  change ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ * ∑ z : ι → F, ψ (-(b ⬝ᵥ z)) * M z = 0
  by_cases ha : ∃ i₀ ∉ S, a i₀ ≠ 0
  · obtain ⟨i₀, hi₀, hai₀⟩ := ha
    have hzero : ∀ z : ι → F, M z = 0 :=
      fun z ↦ hE.1 (z - a) z ⟨i₀, hi₀, fun h ↦ hai₀ (sub_eq_self.mp h)⟩
    simp [hzero]
  · push Not at ha
    obtain ⟨i₀, hi₀_supp, hi₀S⟩ := Finset.not_subset.mp hnot
    have hb : b i₀ ≠ 0 :=
      (mem_pauliSupport_iff.mp hi₀_supp).resolve_left (not_not.mpr (ha i₀ hi₀S))
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (hψ (neg_ne_zero.mpr hb))
    rw [AddChar.mulShift_apply] at ht; let w : ι → F := Pi.single i₀ t
    have hshift : ∀ z : ι → F, M z = M (z + w) := fun z ↦ by
      refine hE.2 (z - a) (z + w - a) z (z + w) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hne : i ≠ i₀ := fun heq ↦ hi₀S (heq ▸ hi)
        simp [w, Pi.single_eq_of_ne hne]
      · simp [ha i hi]
    have hT : (∑ z : ι → F, ψ (-(b ⬝ᵥ z)) * M z) =
        ψ (-b i₀ * t) * ∑ z : ι → F, ψ (-(b ⬝ᵥ z)) * M z := by
      conv_lhs =>
        rw [← Fintype.sum_equiv (Equiv.addRight w)
          (fun z ↦ ψ (-(b ⬝ᵥ (z + w))) * M (z + w)) (fun z ↦ ψ (-(b ⬝ᵥ z)) * M z) (fun _ ↦ rfl)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hdot : -(b ⬝ᵥ (z + w)) = -b i₀ * t + -(b ⬝ᵥ z) := by
        rw [dotProduct_add, dotProduct_single]; ring
      rw [← hshift z, hdot, ψ.map_add_eq_mul, mul_assoc]
    have hT0 : (∑ z : ι → F, ψ (-(b ⬝ᵥ z)) * M z) = 0 := by
      have hmul : (ψ (-b i₀ * t) - 1) * ∑ z : ι → F, ψ (-(b ⬝ᵥ z)) * M z = 0 := by
        linear_combination hT.symm
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht)
    rw [hT0, mul_zero]

/-- **Finite Fourier characterization of locally supported operators**: for any primitive additive
character `ψ` on a finite field `F`, `IsSupportedOnSites S E` holds iff `E` lies in the complex
span of `{quditPauli ψ a b | pauliSupport a b ⊆ S}`. -/
theorem isSupportedOnSites_iff_mem_span_quditPauli {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (S : Finset ι) (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) :
    IsSupportedOnSites S E ↔
      E ∈ Submodule.span ℂ
        {P | ∃ a b : ι → F, pauliSupport a b ⊆ S ∧ quditPauli ψ a b = P} := by
  refine ⟨fun hE ↦ ?_, fun hmem ↦ ?_⟩
  · rw [eq_sum_pauliFourierCoeff hψ E]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    by_cases hsub : pauliSupport a b ⊆ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, hsub, rfl⟩)
    · rw [pauliFourierCoeff_eq_zero_of_not_subset hψ hE hsub, zero_smul]
      exact Submodule.zero_mem _
  · refine Submodule.span_induction ?_ (isSupportedOnSites_zero S)
      (fun _ _ _ _ ↦ IsSupportedOnSites.add) (fun c _ _ ↦ IsSupportedOnSites.smul c) hmem
    rintro P ⟨a, b, hsub, rfl⟩; exact isSupportedOnSites_quditPauli ψ hsub

/-- **Standard Pauli span characterization of local operators**: over a finite field `F`,
`IsSupportedOnSites S E` holds iff `E` belongs to the complex span of
`{stdQuditPauli a b | pauliSupport a b ⊆ S}`. -/
theorem isSupportedOnSites_iff_mem_span_stdQuditPauli (S : Finset ι)
    (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) :
    IsSupportedOnSites S E ↔
      E ∈ Submodule.span ℂ
        {P | ∃ a b : ι → F, pauliSupport a b ⊆ S ∧ stdQuditPauli a b = P} :=
  isSupportedOnSites_iff_mem_span_quditPauli
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) S E

end FourierLocalSpan

/-! ### 3. Knill–Laflamme qudit quantum error-correcting codes -/

section KnillLaflammeDefs

variable {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- A complex subspace `Q` of `QuditSpace F ι` is *$d$-error-detecting* (satisfies the
Knill–Laflamme $d$-criterion) if every operator `E` supported on fewer than `d` sites acts as a
scalar multiple of the identity when compressed to `Q`. -/
def IsQuantumErrorDetecting (Q : Submodule ℂ (QuditSpace F ι)) (d : ℕ) : Prop :=
  ∀ S : Finset ι, #S < d →
    ∀ E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι, IsSupportedOnSites S E →
      ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, E v⟫_ℂ = c * ⟪u, v⟫_ℂ

/-- Unfolding characterization of `Coding.IsQuantumErrorDetecting`. -/
theorem isQuantumErrorDetecting_iff {Q : Submodule ℂ (QuditSpace F ι)} {d : ℕ} :
    IsQuantumErrorDetecting Q d ↔
      ∀ S : Finset ι, #S < d →
        ∀ E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι, IsSupportedOnSites S E →
          ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, E v⟫_ℂ = c * ⟪u, v⟫_ℂ := by rfl

/-- Anti-monotonicity of `IsQuantumErrorDetecting` in the distance threshold `d`. -/
theorem IsQuantumErrorDetecting.mono {Q : Submodule ℂ (QuditSpace F ι)} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hQ : IsQuantumErrorDetecting Q d₂) :
    IsQuantumErrorDetecting Q d₁ :=
  fun S hS E hE ↦ hQ S (hS.trans_le hd) E hE

/-- Every subspace `Q` is vacuously `0`-error-detecting. -/
@[simp]
theorem isQuantumErrorDetecting_zero (Q : Submodule ℂ (QuditSpace F ι)) :
    IsQuantumErrorDetecting Q 0 := by simp [IsQuantumErrorDetecting]

/-- `Q` is an $\llbracket \lvert\iota\rvert, k, d \rrbracket_{\lvert F\rvert}$ qudit quantum code
if $\dim_{\mathbb{C}} Q = \lvert F\rvert^k$, $1 \le d$, and `Q` is $d$-error-detecting. -/
def IsQuditQuantumCode (Q : Submodule ℂ (QuditSpace F ι)) (k d : ℕ) : Prop :=
  Module.finrank ℂ Q = Fintype.card F ^ k ∧ 1 ≤ d ∧ IsQuantumErrorDetecting Q d

/-- Unfolding characterization of `Coding.IsQuditQuantumCode`. -/
theorem isQuditQuantumCode_iff {Q : Submodule ℂ (QuditSpace F ι)} {k d : ℕ} :
    IsQuditQuantumCode Q k d ↔
      Module.finrank ℂ Q = Fintype.card F ^ k ∧ 1 ≤ d ∧ IsQuantumErrorDetecting Q d := by rfl

/-- Lowering `d' ≤ d` (with `1 ≤ d'`) preserves `IsQuditQuantumCode`. -/
theorem IsQuditQuantumCode.of_le {Q : Submodule ℂ (QuditSpace F ι)} {k d d' : ℕ}
    (hd' : 1 ≤ d') (hle : d' ≤ d) (hQ : IsQuditQuantumCode Q k d) :
    IsQuditQuantumCode Q k d' :=
  ⟨hQ.1, hd', hQ.2.2.mono hle⟩

/-- `Q` is an *exact* $\llbracket \lvert\iota\rvert, k, d \rrbracket_{\lvert F\rvert}$ qudit quantum
code if `IsQuditQuantumCode Q k d` holds and `Q` fails $(d + 1)$-error detection. -/
def IsExactQuditQuantumCode (Q : Submodule ℂ (QuditSpace F ι)) (k d : ℕ) : Prop :=
  IsQuditQuantumCode Q k d ∧ ¬ IsQuantumErrorDetecting Q (d + 1)

/-- Unfolding characterization of `Coding.IsExactQuditQuantumCode`. -/
theorem isExactQuditQuantumCode_iff {Q : Submodule ℂ (QuditSpace F ι)} {k d : ℕ} :
    IsExactQuditQuantumCode Q k d ↔
      IsQuditQuantumCode Q k d ∧ ¬ IsQuantumErrorDetecting Q (d + 1) := by rfl

end KnillLaflammeDefs

section KnillLaflammePauli

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- Equivalence between Knill–Laflamme $d$-error detection for arbitrary local operators and
conformal compression of all standard generalized Pauli operators of symplectic weight `< d`. -/
theorem isQuantumErrorDetecting_iff_stdQuditPauli {Q : Submodule ℂ (QuditSpace F ι)} {d : ℕ} :
    IsQuantumErrorDetecting Q d ↔
      ∀ a b : ι → F, pauliWeight a b < d →
        ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, stdQuditPauli a b v⟫_ℂ = c * ⟪u, v⟫_ℂ := by
  refine ⟨fun hQ a b hw ↦
    hQ (pauliSupport a b) hw (stdQuditPauli a b) (isSupportedOnSites_stdQuditPauli a b),
    fun hPauli S hS E hE ↦ ?_⟩
  have hmem := (isSupportedOnSites_iff_mem_span_stdQuditPauli S E).mp hE
  refine Submodule.span_induction ?_ ⟨0, fun u _ v _ ↦ by simp⟩ ?_ ?_ hmem
  · rintro P ⟨a, b, hsub, rfl⟩; exact hPauli a b ((Finset.card_le_card hsub).trans_lt hS)
  · rintro E₁ E₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, fun u hu v hv ↦ by
      rw [LinearMap.add_apply, inner_add_right, hc₁ u hu v hv, hc₂ u hu v hv, add_mul]⟩
  · rintro α E₁ _ ⟨c₁, hc₁⟩
    exact ⟨α * c₁, fun u hu v hv ↦ by
      rw [LinearMap.smul_apply, inner_smul_right, hc₁ u hu v hv, mul_assoc]⟩

/-- Every subspace `Q` is `1`-error-detecting, as weight-`0` errors are scalar multiples of the
identity. -/
@[simp]
theorem isQuantumErrorDetecting_one (Q : Submodule ℂ (QuditSpace F ι)) :
    IsQuantumErrorDetecting Q 1 := by
  rw [isQuantumErrorDetecting_iff_stdQuditPauli]; intro a b hw
  rcases pauliWeight_eq_zero_iff.mp (Nat.lt_one_iff.mp hw) with ⟨rfl, rfl⟩
  exact ⟨1, fun u _ v _ ↦ by simp⟩

end KnillLaflammePauli

/-! ### 4. Calderbank–Shor–Steane (CSS) construction and exact distance theorem -/

section CSSCosetAndCode

variable {F ι : Type*} [Ring F]

/-- The normalized CSS coset state $|x + C_1\rangle \in \mathrm{QuditSpace}\; F\; \iota$ associated
with a linear code `C₁` and representative word `x : ι → F`, having amplitude
$\lvert C_1\rvert^{-1/2}$ on `x + C₁` and `0` elsewhere. -/
noncomputable def cssCosetVector (C₁ : LinearCode F ι) (x : ι → F) : QuditSpace F ι := by
  classical
  exact WithLp.toLp 2 fun y ↦
    if y - x ∈ C₁ then ((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹ else 0

/-- Coordinate evaluation of `cssCosetVector` when `y - x ∈ C₁`. -/
@[simp]
theorem cssCosetVector_apply_of_mem {C₁ : LinearCode F ι} {x y : ι → F} (h : y - x ∈ C₁) :
    (cssCosetVector C₁ x).ofLp y = ((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹ := by
  unfold cssCosetVector; simp [h]

/-- Coordinate evaluation of `cssCosetVector` when `y - x ∉ C₁`. -/
@[simp]
theorem cssCosetVector_apply_of_notMem {C₁ : LinearCode F ι} {x y : ι → F} (h : y - x ∉ C₁) :
    (cssCosetVector C₁ x).ofLp y = 0 := by
  unfold cssCosetVector; simp [h]

/-- Piecewise coordinate expansion of `Coding.cssCosetVector`. -/
theorem cssCosetVector_def (C₁ : LinearCode F ι) [DecidablePred (· ∈ C₁)] (x y : ι → F) :
    (cssCosetVector C₁ x).ofLp y =
      if y - x ∈ C₁ then ((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹ else 0 := by
  split_ifs with h
  · exact cssCosetVector_apply_of_mem h
  · exact cssCosetVector_apply_of_notMem h

/-- `cssCosetVector C₁ x` depends only on the coset of `x` modulo `C₁`. -/
theorem cssCosetVector_eq_of_sub_mem {C₁ : LinearCode F ι} {x x' : ι → F}
    (h : x' - x ∈ C₁) : cssCosetVector C₁ x' = cssCosetVector C₁ x := by
  ext y
  have hiff : y - x' ∈ C₁ ↔ y - x ∈ C₁ :=
    ⟨fun h1 ↦ by simpa using C₁.add_mem h1 h, fun h1 ↦ by
      have heq : y - x' = (y - x) - (x' - x) := by abel
      rw [heq]; exact C₁.sub_mem h1 h⟩
  by_cases hy : y - x ∈ C₁
  · rw [cssCosetVector_apply_of_mem (hiff.mpr hy), cssCosetVector_apply_of_mem hy]
  · rw [cssCosetVector_apply_of_notMem (mt hiff.mp hy), cssCosetVector_apply_of_notMem hy]

/-- The Calderbank–Shor–Steane (CSS) quantum code space $\mathrm{CSS}(C_1, C_2)$, defined as the
complex linear span of the coset states `cssCosetVector C₁ x` for `x ∈ C₂`. -/
noncomputable def cssQuantumCode (C₁ C₂ : LinearCode F ι) : Submodule ℂ (QuditSpace F ι) :=
  Submodule.span ℂ (cssCosetVector C₁ '' (C₂ : Set (ι → F)))

/-- Definitional expansion of `Coding.cssQuantumCode`. -/
theorem cssQuantumCode_def (C₁ C₂ : LinearCode F ι) :
    cssQuantumCode C₁ C₂ = Submodule.span ℂ (cssCosetVector C₁ '' (C₂ : Set (ι → F))) := by rfl

/-- Every coset vector `cssCosetVector C₁ x` with `x ∈ C₂` belongs to `cssQuantumCode C₁ C₂`. -/
theorem cssCosetVector_mem_cssQuantumCode {C₁ C₂ : LinearCode F ι} {x : ι → F} (hx : x ∈ C₂) :
    cssCosetVector C₁ x ∈ cssQuantumCode C₁ C₂ :=
  Submodule.subset_span ⟨x, hx, rfl⟩

end CSSCosetAndCode

section CSSDistanceAndDegeneracy

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- The CSS distance of `(C₁, C₂)`, equal to the minimum of the minimum Hamming weights of
`C₂ \ C₁` and `C₁⊥ \ C₂⊥`. -/
noncomputable def cssDistance (C₁ C₂ : LinearCode F ι) : ℕ :=
  min ((C₂ : Set (ι → F)) \ C₁).hammingMinWeight
    ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).hammingMinWeight

/-- Definitional expansion of `Coding.cssDistance`. -/
theorem cssDistance_def (C₁ C₂ : LinearCode F ι) :
    cssDistance C₁ C₂ =
      min ((C₂ : Set (ι → F)) \ C₁).hammingMinWeight
        ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).hammingMinWeight := by rfl

/-- Orthogonal-pair CSS distance formula: replacing `C₂` by `C₂.euclideanDual` simplifies
`(C₂.euclideanDual).euclideanDual` to `C₂`. -/
@[simp]
theorem cssDistance_euclideanDual_right (C₁ C₂ : LinearCode F ι) :
    cssDistance C₁ C₂.euclideanDual =
      min ((C₂.euclideanDual : Set (ι → F)) \ C₁).hammingMinWeight
        ((C₁.euclideanDual : Set (ι → F)) \ C₂).hammingMinWeight := by simp [cssDistance_def]

/-- A CSS code pair `(C₁, C₂)` is *degenerate* when `cssDistance C₁ C₂` strictly exceeds
`min d(C₂) d(C₁⊥)`. -/
def IsDegenerateCSS (C₁ C₂ : LinearCode F ι) : Prop :=
  min (C₂ : Set (ι → F)).hammingMinDist (C₁.euclideanDual : Set (ι → F)).hammingMinDist <
    cssDistance C₁ C₂

/-- Unfolding characterization of `Coding.IsDegenerateCSS`. -/
theorem isDegenerateCSS_iff {C₁ C₂ : LinearCode F ι} :
    IsDegenerateCSS C₁ C₂ ↔
      min (C₂ : Set (ι → F)).hammingMinDist (C₁.euclideanDual : Set (ι → F)).hammingMinDist <
        cssDistance C₁ C₂ := by rfl

/-- Whenever `C₁ < C₂`, `1 ≤ cssDistance C₁ C₂`. -/
theorem one_le_cssDistance {C₁ C₂ : LinearCode F ι} (h : C₁ < C₂) :
    1 ≤ cssDistance C₁ C₂ :=
  le_min (Set.one_le_hammingMinWeight_diff_of_lt h)
    (Set.one_le_hammingMinWeight_diff_of_lt (Submodule.euclideanDual_lt_euclideanDual_iff.mpr h))

/-- Whenever `C₁ < C₂`, `min d(C₂) d(C₁⊥) ≤ cssDistance C₁ C₂`. -/
theorem min_hammingMinDist_le_cssDistance {C₁ C₂ : LinearCode F ι} (h : C₁ < C₂) :
    min (C₂ : Set (ι → F)).hammingMinDist (C₁.euclideanDual : Set (ι → F)).hammingMinDist ≤
      cssDistance C₁ C₂ :=
  min_le_min (Set.hammingMinDist_le_hammingMinWeight_diff h)
    (Set.hammingMinDist_le_hammingMinWeight_diff
      (Submodule.euclideanDual_lt_euclideanDual_iff.mpr h))

/-- For `C₁ < C₂`, `(C₁, C₂)` is non-degenerate iff `cssDistance C₁ C₂ = min d(C₂) d(C₁⊥)`. -/
theorem not_isDegenerateCSS_iff_cssDistance_eq {C₁ C₂ : LinearCode F ι} (h : C₁ < C₂) :
    ¬ IsDegenerateCSS C₁ C₂ ↔
      cssDistance C₁ C₂ =
        min (C₂ : Set (ι → F)).hammingMinDist (C₁.euclideanDual : Set (ι → F)).hammingMinDist := by
  rw [isDegenerateCSS_iff, not_lt]
  exact ⟨fun hle ↦ le_antisymm hle (min_hammingMinDist_le_cssDistance h), fun heq ↦ heq.le⟩

end CSSDistanceAndDegeneracy

section CSSMatrixElements

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]

private lemma inv_sqrt_natCard_mul_self {R κ : Type*} [Ring R] [Finite R] [Finite κ]
    (C₁ : LinearCode R κ) :
    starRingEnd ℂ (((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹) =
      (Nat.card C₁ : ℂ)⁻¹ := by
  have hpos : (0 : ℝ) < Nat.card C₁ := Nat.cast_pos.mpr Nat.card_pos
  rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]

/-- Master matrix-element identity for generalized Pauli operators between CSS coset states:
for any primitive character `ψ`,
$\langle x + C_1 | P_\psi(a, b) | y + C_1 \rangle = \psi(b \cdot x)$ if $y + a - x \in C_1$ and
$b \in C_1^\perp$, and $0$ otherwise. -/
theorem inner_cssCosetVector_quditPauli {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (C₁ : LinearCode F ι) [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₁.euclideanDual)]
    (x y a b : ι → F) :
    ⟪cssCosetVector C₁ x, quditPauli ψ a b (cssCosetVector C₁ y)⟫_ℂ =
      if y + a - x ∈ C₁ ∧ b ∈ C₁.euclideanDual then ψ (b ⬝ᵥ x) else 0 := by
  classical
  let fC : Fintype C₁ := Fintype.ofFinite C₁; rw [PiLp.inner_apply]
  by_cases hcoset : y + a - x ∈ C₁
  · have hiff : ∀ z : ι → F, z - a - y ∈ C₁ ↔ z - x ∈ C₁ := fun z ↦
      ⟨fun h1 ↦ by
         have heq : z - x = (z - a - y) + (y + a - x) := by abel
         rw [heq]; exact C₁.add_mem h1 hcoset,
       fun h1 ↦ by
         have heq : z - a - y = (z - x) - (y + a - x) := by abel
         rw [heq]; exact C₁.sub_mem h1 hcoset⟩
    have hterm : ∀ z : ι → F,
        ⟪(cssCosetVector C₁ x).ofLp z, (quditPauli ψ a b (cssCosetVector C₁ y)).ofLp z⟫_ℂ =
          if z - x ∈ C₁ then (Nat.card C₁ : ℂ)⁻¹ * ψ (b ⬝ᵥ z) else 0 := fun z ↦ by
      rw [quditPauli_apply, RCLike.inner_apply]
      split_ifs with hz
      · rw [cssCosetVector_apply_of_mem hz, cssCosetVector_apply_of_mem ((hiff z).mpr hz)]
        linear_combination ψ (b ⬝ᵥ z) * inv_sqrt_natCard_mul_self C₁
      · rw [cssCosetVector_apply_of_notMem hz, cssCosetVector_apply_of_notMem (mt (hiff z).mp hz)]
        simp
    simp_rw [hterm]; rw [← Finset.sum_filter]
    let e : C₁ ≃ {z : ι → F // z ∈ Finset.univ.filter fun z : ι → F ↦ z - x ∈ C₁} :=
      { toFun := fun c ↦ ⟨x + (c : ι → F), by simp [c.2]⟩
        invFun := fun z ↦ ⟨(z : ι → F) - x, (Finset.mem_filter.mp z.2).2⟩
        left_inv := fun c ↦ by ext; simp
        right_inv := fun z ↦ by ext; simp }
    rw [← Finset.sum_attach, ← Finset.univ_eq_attach, ← e.sum_comp]
    simp only [e, Equiv.coe_fn_mk, ← Finset.mul_sum]
    have hsum_char :
        (∑ c : C₁, ψ (b ⬝ᵥ (x + (c : ι → F)))) =
          ψ (b ⬝ᵥ x) * ∑ c : C₁, ψ ((c : ι → F) ⬝ᵥ b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [dotProduct_add, dotProduct_comm b (c : ι → F), ψ.map_add_eq_mul]
    rw [hsum_char, Submodule.sum_addChar_dotProduct hψ b]
    have hcard_eq : (Fintype.card C₁ : ℂ) = (Nat.card C₁ : ℂ) := by rw [Nat.card_eq_fintype_card]
    have hcard_ne : (Nat.card C₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    by_cases hb : b ∈ C₁.euclideanDual
    · simp only [eq_true hb, eq_true hcoset, and_self, ↓reduceIte]
      rw [hcard_eq, mul_comm (ψ (b ⬝ᵥ x)), inv_mul_cancel_left₀ hcard_ne]
    · simp only [eq_false hb, and_false, ↓reduceIte, mul_zero]
  · have hzero : ∀ z : ι → F,
        ⟪(cssCosetVector C₁ x).ofLp z, (quditPauli ψ a b (cssCosetVector C₁ y)).ofLp z⟫_ℂ = 0 :=
        fun z ↦ by
      rw [quditPauli_apply, RCLike.inner_apply]
      by_cases hz : z - x ∈ C₁
      · have hzy : z - a - y ∉ C₁ := fun hzy ↦ hcoset <| by
          have heq : y + a - x = (z - x) - (z - a - y) := by abel
          rw [heq]; exact C₁.sub_mem hz hzy
        rw [cssCosetVector_apply_of_notMem hzy]; simp
      · rw [cssCosetVector_apply_of_notMem hz]; simp
    simp_rw [hzero]; simp [hcoset]

/-- Orthonormality of CSS coset states: $\langle x + C_1 | y + C_1 \rangle = 1$ if $y - x \in C_1$
and $0$ otherwise. -/
theorem inner_cssCosetVector (C₁ : LinearCode F ι) [DecidablePred (· ∈ C₁)] (x y : ι → F) :
    ⟪cssCosetVector C₁ x, cssCosetVector C₁ y⟫_ℂ = if y - x ∈ C₁ then 1 else 0 := by
  classical
  have h := inner_cssCosetVector_quditPauli
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) C₁ x y 0 0
  simpa [C₁.euclideanDual.zero_mem] using h

end CSSMatrixElements

section CSSFinrank

variable {F ι : Type*} [Field F] [Fintype F] [Finite ι]

/-- **CSS dimension formula**: for any nested pair of linear codes `C₁ ≤ C₂`, the complex dimension
of `cssQuantumCode C₁ C₂` is `|F| ^ (finrank F C₂ - finrank F C₁)`. -/
theorem finrank_cssQuantumCode {C₁ C₂ : LinearCode F ι} (hSub : C₁ ≤ C₂) :
    Module.finrank ℂ (cssQuantumCode C₁ C₂) =
      Fintype.card F ^ (Module.finrank F C₂ - Module.finrank F C₁) := by
  classical
  let fI : Fintype ι := Fintype.ofFinite ι; let K : Submodule F C₂ := C₁.comap C₂.subtype
  let f : C₂ ⧸ K → QuditSpace F ι := fun q ↦
    Quotient.liftOn' q (fun x : C₂ ↦ cssCosetVector C₁ (x : ι → F)) fun x y hxy ↦ by
      have hk : x - y ∈ K := (Submodule.Quotient.eq K).mp (Quotient.sound hxy)
      exact (cssCosetVector_eq_of_sub_mem (by simpa [K] using K.neg_mem hk)).symm
  have hrange : Set.range f = cssCosetVector C₁ '' (C₂ : Set (ι → F)) := by
    ext v; refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩; exact Quotient.inductionOn' q fun x ↦ ⟨(x : ι → F), x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
  have horth : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]; intro q₁ q₂; refine Quotient.inductionOn₂' q₁ q₂ fun x y ↦ ?_
    change ⟪cssCosetVector C₁ (x : ι → F), cssCosetVector C₁ (y : ι → F)⟫_ℂ =
      if (Submodule.Quotient.mk x : C₂ ⧸ K) = Submodule.Quotient.mk y then 1 else 0
    rw [inner_cssCosetVector, Submodule.Quotient.eq]
    have hiff : ((y : ι → F) - (x : ι → F) ∈ C₁) ↔ x - y ∈ K := by
      simp only [K, Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub]
      rw [← C₁.neg_mem_iff, neg_sub]
    by_cases h : (y : ι → F) - (x : ι → F) ∈ C₁
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  let fQ : Fintype (C₂ ⧸ K) := Fintype.ofFinite (C₂ ⧸ K)
  rw [cssQuantumCode_def, ← hrange, finrank_span_eq_card horth.linearIndependent,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := C₂ ⧸ K),
    Nat.card_eq_fintype_card]
  congr 1
  let eK : C₁ ≃ₗ[F] K :=
    { toFun := fun x ↦ ⟨⟨x.1, hSub x.2⟩, x.2⟩, invFun := fun x ↦ ⟨x.1.1, x.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfinK : Module.finrank F K = Module.finrank F C₁ := eK.symm.finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank K; omega

end CSSFinrank

section CSSMainTheorem

private lemma inner_map_eq_mul_inner_of_mem_span {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Set H} {E : H →ₗ[ℂ] H} {c : ℂ}
    (hS : ∀ u ∈ S, ∀ v ∈ S, ⟪u, E v⟫_ℂ = c * ⟪u, v⟫_ℂ)
    {u v : H} (hu : u ∈ Submodule.span ℂ S) (hv : v ∈ Submodule.span ℂ S) :
    ⟪u, E v⟫_ℂ = c * ⟪u, v⟫_ℂ := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
  · intro u₀ hu₀; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hv
    · exact fun v₀ hv₀ ↦ hS u₀ hu₀ v₀ hv₀
    · intro v₁ v₂ _ _ ih₁ ih₂; rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂, mul_add]
    · intro α v₁ _ ih; rw [map_smul, inner_smul_right, inner_smul_right, ih, mul_left_comm]
  · intro u₁ u₂ _ _ ih₁ ih₂; rw [inner_add_left, inner_add_left, ih₁, ih₂, mul_add]
  · intro α u₁ _ ih; rw [inner_smul_left, inner_smul_left, ih, mul_left_comm]

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- For any strict inclusion `C₁ < C₂`, `cssQuantumCode C₁ C₂` satisfies the Knill–Laflamme
error-detection condition at `cssDistance C₁ C₂`. -/
theorem isQuantumErrorDetecting_cssQuantumCode {C₁ C₂ : LinearCode F ι} (hLt : C₁ < C₂) :
    IsQuantumErrorDetecting (cssQuantumCode C₁ C₂) (cssDistance C₁ C₂) := by
  classical
  rw [isQuantumErrorDetecting_iff_stdQuditPauli]; intro a b hw
  have ha_not : a ∉ (C₂ : Set (ι → F)) \ C₁ := fun ha_mem ↦
    (Set.hammingMinWeight_le ha_mem).not_gt
      ((hammingNorm_le_pauliWeight_left a b).trans_lt (hw.trans_le (min_le_left _ _)))
  have hb_not : b ∉ (C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual := fun hb_mem ↦
    (Set.hammingMinWeight_le hb_mem).not_gt
      ((hammingNorm_le_pauliWeight_right a b).trans_lt (hw.trans_le (min_le_right _ _)))
  let hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  by_cases hgood : a ∈ C₁ ∧ b ∈ C₁.euclideanDual
  · rcases hgood with ⟨ha₁, hb₁⟩
    have hb₂ : b ∈ C₂.euclideanDual := by by_contra hb₂; exact hb_not ⟨hb₁, hb₂⟩
    refine ⟨1, fun u hu v hv ↦ inner_map_eq_mul_inner_of_mem_span ?_ hu hv⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, inner_cssCosetVector, one_mul]
    have hiff : y + a - x ∈ C₁ ↔ y - x ∈ C₁ := by
      have heq : y + a - x = (y - x) + a := by abel
      rw [heq, C₁.add_mem_iff_left ha₁]
    rw [Submodule.mem_euclideanDual'.mp hb₂ x hx, AddChar.map_zero_eq_one]
    have hcond : (y + a - x ∈ C₁ ∧ b ∈ C₁.euclideanDual) ↔ y - x ∈ C₁ :=
      ⟨fun h ↦ hiff.mp h.1, fun h ↦ ⟨hiff.mpr h, hb₁⟩⟩
    exact ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · refine ⟨0, fun u hu v hv ↦ inner_map_eq_mul_inner_of_mem_span ?_ hu hv⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, zero_mul]
    have hfalse : ¬ (y + a - x ∈ C₁ ∧ b ∈ C₁.euclideanDual) := fun ⟨hyax, hb₁⟩ ↦
      hgood ⟨by
        by_contra ha₁
        refine ha_not ⟨?_, ha₁⟩
        have heq : a = (y + a - x) + x - y := by abel
        rw [heq]; exact C₂.sub_mem (C₂.add_mem (hLt.le hyax) hx) hy, hb₁⟩
    simp only [eq_false hfalse, ↓reduceIte]

/-- **CSS distance sharpness**: for any strict inclusion `C₁ < C₂`, `cssQuantumCode C₁ C₂` fails
the Knill–Laflamme error-detection criterion at `cssDistance C₁ C₂ + 1`. -/
theorem not_isQuantumErrorDetecting_cssQuantumCode_succ {C₁ C₂ : LinearCode F ι} (hLt : C₁ < C₂) :
    ¬ IsQuantumErrorDetecting (cssQuantumCode C₁ C₂) (cssDistance C₁ C₂ + 1) := by
  classical
  intro hDet; rw [isQuantumErrorDetecting_iff_stdQuditPauli] at hDet
  let hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  set d := cssDistance C₁ C₂
  have h0_mem : cssCosetVector C₁ 0 ∈ cssQuantumCode C₁ C₂ :=
    cssCosetVector_mem_cssQuantumCode C₂.zero_mem
  rcases min_choice ((C₂ : Set (ι → F)) \ C₁).hammingMinWeight
      ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).hammingMinWeight with
    hd_primal | hd_dual
  · obtain ⟨a, ⟨ha₂, ha₁⟩, hwa⟩ :=
      Set.exists_mem_hammingNorm_eq_hammingMinWeight (Submodule.coe_diff_nonempty_of_lt hLt)
    obtain ⟨c, hc⟩ := hDet a 0
      (by rw [pauliWeight_zero_right, hwa]; exact Nat.lt_succ_of_le hd_primal.ge)
    have hc0 : c = 0 := by
      have h00 := hc _ h0_mem _ h0_mem
      rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, inner_cssCosetVector] at h00
      have hno : ¬ ((0 : ι → F) + a - 0 ∈ C₁ ∧ (0 : ι → F) ∈ C₁.euclideanDual) :=
        fun h ↦ ha₁ (by simpa using h.1)
      have hyes0 : (0 : ι → F) - 0 ∈ C₁ := by simp [C₁.zero_mem]
      simp only [eq_false hno, eq_true hyes0, ↓reduceIte, mul_one] at h00
      exact h00.symm
    have ha0 := hc _ (cssCosetVector_mem_cssQuantumCode ha₂) _ h0_mem
    rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, hc0, zero_mul] at ha0
    have hyes : (0 : ι → F) + a - a ∈ C₁ ∧ (0 : ι → F) ∈ C₁.euclideanDual :=
      ⟨by simp [C₁.zero_mem], C₁.euclideanDual.zero_mem⟩
    simp only [eq_true hyes, ↓reduceIte, zero_dotProduct, AddChar.map_zero_eq_one] at ha0
    exact one_ne_zero ha0
  · obtain ⟨b, ⟨hb₁, hb₂⟩, hwb⟩ :=
      Set.exists_mem_hammingNorm_eq_hammingMinWeight
        (Submodule.coe_euclideanDual_diff_nonempty_of_lt hLt)
    obtain ⟨c, hc⟩ := hDet 0 b
      (by rw [pauliWeight_zero_left, hwb]; exact Nat.lt_succ_of_le hd_dual.ge)
    have hc1 : c = 1 := by
      have h00 := hc _ h0_mem _ h0_mem
      rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, inner_cssCosetVector] at h00
      have hyes : (0 : ι → F) + 0 - 0 ∈ C₁ ∧ b ∈ C₁.euclideanDual :=
        ⟨by simp [C₁.zero_mem], hb₁⟩
      have hyes0 : (0 : ι → F) - 0 ∈ C₁ := by simp [C₁.zero_mem]
      simp only [eq_true hyes, eq_true hyes0, ↓reduceIte, dotProduct_zero,
        AddChar.map_zero_eq_one, mul_one] at h00
      exact h00.symm
    have hnot_orth : ∃ w ∈ C₂, w ⬝ᵥ b ≠ 0 := by
      by_contra hall; push Not at hall; exact hb₂ (Submodule.mem_euclideanDual.mpr hall)
    obtain ⟨w, hw₂, hwb_ne⟩ := hnot_orth
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (hψ hwb_ne)
    rw [AddChar.mulShift_apply] at ht; let x : ι → F := t • w
    have hx_mem : cssCosetVector C₁ x ∈ cssQuantumCode C₁ C₂ :=
      cssCosetVector_mem_cssQuantumCode (C₂.smul_mem t hw₂)
    have hxx := hc _ hx_mem _ hx_mem
    rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, inner_cssCosetVector,
      hc1, one_mul] at hxx
    have hyes : x + 0 - x ∈ C₁ ∧ b ∈ C₁.euclideanDual := ⟨by simp [C₁.zero_mem], hb₁⟩
    have hyes0 : x - x ∈ C₁ := by simp [C₁.zero_mem]
    have hbx : b ⬝ᵥ x = (w ⬝ᵥ b) * t := by
      simp [x, dotProduct_smul, dotProduct_comm b w, smul_eq_mul, mul_comm]
    simp only [eq_true hyes, eq_true hyes0, ↓reduceIte, hbx] at hxx
    exact ht hxx

/-- **Calderbank–Shor–Steane (CSS) exact quantum code theorem**: for every strict inclusion
`C₁ < C₂` of linear codes over a finite field `F`, `cssQuantumCode C₁ C₂` is an exact qudit
quantum code of logical dimension `finrank F C₂ - finrank F C₁` and distance `cssDistance C₁ C₂`. -/
theorem isExactQuditQuantumCode_cssQuantumCode {C₁ C₂ : LinearCode F ι} (hLt : C₁ < C₂) :
    IsExactQuditQuantumCode (cssQuantumCode C₁ C₂)
      (Module.finrank F C₂ - Module.finrank F C₁) (cssDistance C₁ C₂) :=
  ⟨⟨finrank_cssQuantumCode hLt.le, one_le_cssDistance hLt,
      isQuantumErrorDetecting_cssQuantumCode hLt⟩,
    not_isQuantumErrorDetecting_cssQuantumCode_succ hLt⟩

/-- **Calderbank–Shor–Steane (CSS) quantum code theorem**: for every strict inclusion `C₁ < C₂` of
linear codes over a finite field `F`, `cssQuantumCode C₁ C₂` is a qudit quantum code of logical
dimension `finrank F C₂ - finrank F C₁` and distance `cssDistance C₁ C₂`. -/
theorem isQuditQuantumCode_cssQuantumCode {C₁ C₂ : LinearCode F ι} (hLt : C₁ < C₂) :
    IsQuditQuantumCode (cssQuantumCode C₁ C₂)
      (Module.finrank F C₂ - Module.finrank F C₁) (cssDistance C₁ C₂) :=
  (isExactQuditQuantumCode_cssQuantumCode hLt).1

/-- Orthogonal-pair CSS theorem: if `C₁ ≤ C₂.euclideanDual` and
`finrank F C₁ + finrank F C₂ < Fintype.card ι`, then `cssQuantumCode C₁ C₂.euclideanDual` is an
exact qudit quantum code of logical dimension `Fintype.card ι - finrank F C₁ - finrank F C₂`. -/
theorem isExactQuditQuantumCode_cssQuantumCode_euclideanDual_right {C₁ C₂ : LinearCode F ι}
    (hOrth : C₁ ≤ C₂.euclideanDual)
    (hDim : Module.finrank F C₁ + Module.finrank F C₂ < Fintype.card ι) :
    IsExactQuditQuantumCode (cssQuantumCode C₁ C₂.euclideanDual)
      (Fintype.card ι - Module.finrank F C₁ - Module.finrank F C₂)
      (cssDistance C₁ C₂.euclideanDual) := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual C₂
  have hLt : C₁ < C₂.euclideanDual := lt_of_le_of_ne hOrth fun heq ↦ by rw [← heq] at hsum; omega
  have hk : Module.finrank F C₂.euclideanDual - Module.finrank F C₁ =
      Fintype.card ι - Module.finrank F C₁ - Module.finrank F C₂ := by omega
  rw [← hk]; exact isExactQuditQuantumCode_cssQuantumCode hLt

end CSSMainTheorem

/-! ### 5. Concrete non-degenerate and degenerate binary CSS benchmarks -/

section Benchmarks

private lemma eq_zero_of_hammingNorm_le_one {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {v x : ι → F} (hdot : v ⬝ᵥ x = 0) (hw : hammingNorm x ≤ 1)
    (hsupp : ∀ j, x j ≠ 0 → v j ≠ 0) : x = 0 := by
  ext j; rw [Pi.zero_apply]; by_contra hxj
  have hall : ∀ k, k ≠ j → x k = 0 := fun k hkj ↦ by
    by_contra hxk
    have h2 : 2 ≤ hammingNorm x :=
      Finset.one_lt_card_iff.mpr ⟨j, k, by simp [hxj], by simp [hxk], hkj.symm⟩
    omega
  have hd : v ⬝ᵥ x = v j * x j :=
    Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hall k hkj]) (by simp)
  exact mul_ne_zero (hsupp j hxj) hxj (hd ▸ hdot)

/-- The $4$-bit binary repetition code $\mathrm{span}_{\mathbb{F}_2}\{(1, 1, 1, 1)\}$. -/
def binaryCSSRep4 : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {fun _ ↦ 1}

/-- The $4$-bit binary single-parity-check code $C_1^\perp$. -/
def binaryCSSParity4 : LinearCode (ZMod 2) (Fin 4) := binaryCSSRep4.euclideanDual

private lemma finrank_binaryCSSRep4 : Module.finrank (ZMod 2) binaryCSSRep4 = 1 :=
  finrank_span_singleton fun h ↦ absurd (congr_fun h 0) (by decide)

private lemma binaryCSSRep4_lt_parity4 : binaryCSSRep4 < binaryCSSParity4 := by
  have hle : binaryCSSRep4 ≤ binaryCSSParity4 := by
    rw [binaryCSSParity4]; nth_rw 1 [binaryCSSRep4]
    rw [Submodule.span_singleton_le_iff_mem, binaryCSSRep4, Submodule.mem_euclideanDual_span]
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; decide
  have hr1 := finrank_binaryCSSRep4
  have hr_sum := Submodule.finrank_add_finrank_euclideanDual binaryCSSRep4
  rw [Fintype.card_fin] at hr_sum
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hr_eq := congr_arg (fun C : LinearCode (ZMod 2) (Fin 4) ↦ Module.finrank (ZMod 2) C) heq
  change Module.finrank (ZMod 2) binaryCSSRep4 =
    Module.finrank (ZMod 2) binaryCSSRep4.euclideanDual at hr_eq
  omega

private lemma hammingMinDist_binaryCSSRep4 :
    (binaryCSSRep4 : Set (Fin 4 → ZMod 2)).hammingMinDist = 4 := by
  have hne0 : (fun _ : Fin 4 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ absurd (congr_fun h 0) (by decide)
  have hadd_ne : binaryCSSRep4.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne0 (AddSubgroup.mem_bot.mp ((AddSubgroup.ext_iff.mp hbot _).mp (Submodule.subset_span rfl)))
  refine le_antisymm ((Set.hammingMinDist_le_hammingNorm binaryCSSRep4.zero_mem
      (Submodule.subset_span rfl) hne0).trans (by decide)) ?_
  change 4 ≤ (binaryCSSRep4.toAddSubgroup : Set (Fin 4 → ZMod 2)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm hadd_ne]
  intro x hx hx0
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  have hc0 : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
  have hc1 : c = 1 := by clear hx hx0; revert c hc0; decide
  rw [hc1, one_smul]; decide

private lemma hammingMinDist_binaryCSSParity4 :
    (binaryCSSParity4 : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := by
  let w : Fin 4 → ZMod 2 := fun i ↦ if i.val < 2 then 1 else 0
  have hw_mem : w ∈ binaryCSSParity4 := by
    rw [binaryCSSParity4, binaryCSSRep4, Submodule.mem_euclideanDual_span]
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; decide
  have hw_ne : w ≠ 0 := fun h ↦ absurd (congr_fun h 0) (by decide)
  have hadd_ne : binaryCSSParity4.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hw_ne (AddSubgroup.mem_bot.mp ((AddSubgroup.ext_iff.mp hbot _).mp hw_mem))
  refine le_antisymm ((Set.hammingMinDist_le_hammingNorm binaryCSSParity4.zero_mem
      hw_mem hw_ne).trans (by decide)) ?_
  change 2 ≤ (binaryCSSParity4.toAddSubgroup : Set (Fin 4 → ZMod 2)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm hadd_ne]
  intro x hx hx0; by_contra hlt
  have horth : (fun _ : Fin 4 ↦ (1 : ZMod 2)) ⬝ᵥ x = 0 :=
    Submodule.mem_euclideanDual.mp hx _ (Submodule.subset_span rfl)
  exact hx0 (eq_zero_of_hammingNorm_le_one horth (by omega) fun _ _ ↦ by decide)

/-- Concrete non-degeneracy witness: `(binaryCSSRep4, binaryCSSParity4)` is non-degenerate
(`cssDistance = 2 = min d(C₂) d(C₁⊥)`). -/
theorem not_isDegenerateCSS_binaryCSS4 : ¬ IsDegenerateCSS binaryCSSRep4 binaryCSSParity4 := by
  rw [not_isDegenerateCSS_iff_cssDistance_eq binaryCSSRep4_lt_parity4]
  have hd_diff :
      ((binaryCSSParity4 : Set (Fin 4 → ZMod 2)) \ binaryCSSRep4).hammingMinWeight = 2 := by
    rw [Set.hammingMinWeight_diff_eq_hammingMinDist_of_lt
      (Or.inr (by rw [hammingMinDist_binaryCSSParity4, hammingMinDist_binaryCSSRep4]; omega)),
      hammingMinDist_binaryCSSParity4]
  have hdual_eq : binaryCSSParity4.euclideanDual = binaryCSSRep4 := by simp [binaryCSSParity4]
  rw [cssDistance_def, show binaryCSSRep4.euclideanDual = binaryCSSParity4 from rfl, hdual_eq,
    hd_diff, hammingMinDist_binaryCSSParity4, min_self]

/-- Concrete non-vacuity witness: `cssQuantumCode binaryCSSRep4 binaryCSSParity4` is an exact
$\llbracket 4, 2, 2 \rrbracket_2$ qubit quantum error-correcting code. -/
theorem isExactQuditQuantumCode_binaryCSS4 :
    IsExactQuditQuantumCode (cssQuantumCode binaryCSSRep4 binaryCSSParity4) 2 2 := by
  have hr1 := finrank_binaryCSSRep4
  have hr_sum := Submodule.finrank_add_finrank_euclideanDual binaryCSSRep4
  rw [Fintype.card_fin] at hr_sum
  have hk :
      Module.finrank (ZMod 2) binaryCSSParity4 - Module.finrank (ZMod 2) binaryCSSRep4 = 2 := by
    change Module.finrank (ZMod 2) binaryCSSRep4.euclideanDual - _ = 2; omega
  have hd : cssDistance binaryCSSRep4 binaryCSSParity4 = 2 := by
    rw [(not_isDegenerateCSS_iff_cssDistance_eq binaryCSSRep4_lt_parity4).mp
      not_isDegenerateCSS_binaryCSS4]
    change min (binaryCSSParity4 : Set (Fin 4 → ZMod 2)).hammingMinDist
      (binaryCSSParity4 : Set (Fin 4 → ZMod 2)).hammingMinDist = 2
    simp [hammingMinDist_binaryCSSParity4]
  simpa [hk, hd] using isExactQuditQuantumCode_cssQuantumCode binaryCSSRep4_lt_parity4

/-- The $2$-dimensional subcode
$\mathrm{span}_{\mathbb{F}_2}\{(1, 0, 0, 0, 0), (0, 1, 1, 1, 1)\} \le \mathbb{F}_2^5$. -/
def binaryDegenerateCSSSub5 : LinearCode (ZMod 2) (Fin 5) :=
  Submodule.span (ZMod 2) {Pi.single 0 1, fun i ↦ if i = 0 then 0 else 1}

/-- The $4$-dimensional supercode $\{x \in \mathbb{F}_2^5 : x_1 + x_2 + x_3 + x_4 = 0\}$. -/
def binaryDegenerateCSSSuper5 : LinearCode (ZMod 2) (Fin 5) :=
  (Submodule.span (ZMod 2) {fun i : Fin 5 ↦ if i = 0 then (0 : ZMod 2) else 1}).euclideanDual

private lemma finrank_binaryDegenerateCSSSub5 :
    Module.finrank (ZMod 2) binaryDegenerateCSSSub5 = 2 := by
  let v₀ : Fin 5 → ZMod 2 := Pi.single 0 1
  let v₁ : Fin 5 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  have hli : LinearIndependent (ZMod 2) ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congr_fun hg 0; have h1 := congr_fun hg 1
    simp [Fin.sum_univ_two, v₀, v₁] at h0 h1
    fin_cases i <;> assumption
  have hrange : Set.range ![v₀, v₁] = {v₀, v₁} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [binaryDegenerateCSSSub5, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_binaryDegenerateCSSSuper5 :
    Module.finrank (ZMod 2) binaryDegenerateCSSSuper5 = 4 := by
  let v₁ : Fin 5 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  have hv₁ : v₁ ≠ 0 := fun h ↦ absurd (congr_fun h 1) (by decide)
  have hr1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₁}) = 1 :=
    finrank_span_singleton hv₁
  have hsum := Submodule.finrank_add_finrank_euclideanDual (Submodule.span (ZMod 2) {v₁})
  rw [Fintype.card_fin] at hsum
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₁}).euclideanDual = 4; omega

private lemma binaryDegenerateCSSSub5_lt_super5 :
    binaryDegenerateCSSSub5 < binaryDegenerateCSSSuper5 := by
  have hle : binaryDegenerateCSSSub5 ≤ binaryDegenerateCSSSuper5 := by
    rw [binaryDegenerateCSSSub5, Submodule.span_le]
    rintro x (rfl | rfl) <;>
      · rw [SetLike.mem_coe, binaryDegenerateCSSSuper5, Submodule.mem_euclideanDual_span]
        intro y hy; rw [Set.mem_singleton_iff.mp hy]; decide
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hr := congr_arg (fun C : LinearCode (ZMod 2) (Fin 5) ↦ Module.finrank (ZMod 2) C) heq
  rw [finrank_binaryDegenerateCSSSub5, finrank_binaryDegenerateCSSSuper5] at hr; omega

private lemma cssDistance_binaryCSS5_eq_two :
    cssDistance binaryDegenerateCSSSub5 binaryDegenerateCSSSuper5 = 2 := by
  let v₀ : Fin 5 → ZMod 2 := Pi.single 0 1
  let v₁ : Fin 5 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  let w : Fin 5 → ZMod 2 := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0
  have hw_norm : hammingNorm w = 2 := by decide
  have hw_super : w ∈ binaryDegenerateCSSSuper5 := by
    rw [binaryDegenerateCSSSuper5, Submodule.mem_euclideanDual_span]
    intro y hy; rw [Set.mem_singleton_iff.mp hy]; decide
  have hw_not_sub : w ∉ binaryDegenerateCSSSub5 := fun hw_mem ↦ by
    rcases Submodule.mem_span_pair.mp hw_mem with ⟨a, b, hab⟩
    have hb1 : b = 1 := by simpa [v₀, v₁, w] using congr_fun hab 1
    have hb0 : b = 0 := by simpa [v₀, v₁, w] using congr_fun hab 3
    exact absurd (hb1.symm.trans hb0) (by decide)
  have hw_dual1 : w ∈ binaryDegenerateCSSSub5.euclideanDual := by
    rw [binaryDegenerateCSSSub5, Submodule.mem_euclideanDual_span]
    rintro y (rfl | rfl) <;> decide
  have hw_not_dual2 : w ∉ binaryDegenerateCSSSuper5.euclideanDual := fun hw_mem ↦ by
    rw [binaryDegenerateCSSSuper5, Submodule.euclideanDual_euclideanDual] at hw_mem
    rcases Submodule.mem_span_singleton.mp hw_mem with ⟨a, ha⟩
    have ha1 : a = 1 := by simpa [v₁, w] using congr_fun ha 1
    have ha0 : a = 0 := by simpa [v₁, w] using congr_fun ha 3
    exact absurd (ha1.symm.trans ha0) (by decide)
  have hw1 : w ∈ (binaryDegenerateCSSSuper5 : Set (Fin 5 → ZMod 2)) \ binaryDegenerateCSSSub5 :=
    ⟨hw_super, hw_not_sub⟩
  have hwt1 : ((binaryDegenerateCSSSuper5 : Set (Fin 5 → ZMod 2)) \
      binaryDegenerateCSSSub5).hammingMinWeight = 2 := by
    apply le_antisymm ((Set.hammingMinWeight_le hw1).trans hw_norm.le)
    rw [Set.le_hammingMinWeight_iff
      (Submodule.coe_diff_nonempty_of_lt binaryDegenerateCSSSub5_lt_super5)]
    rintro x ⟨hx_sup, hx_not_sub⟩; by_contra hlt
    have hv₁x : v₁ ⬝ᵥ x = 0 :=
      Submodule.mem_euclideanDual.mp hx_sup v₁ (Submodule.subset_span rfl)
    by_cases hx0 : x 0 = 0
    · have hzero := eq_zero_of_hammingNorm_le_one hv₁x (by omega) fun j hxj ↦ by
        have hj : j ≠ 0 := fun h ↦ hxj (h ▸ hx0)
        simp [v₁, hj]
      exact hx_not_sub (hzero ▸ binaryDegenerateCSSSub5.zero_mem)
    · have hx_eq : x = x 0 • v₀ := by
        ext j; by_cases hj : j = 0
        · subst hj; simp [v₀]
        · simp only [v₀, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]; by_contra hxj
          have h2 : 2 ≤ hammingNorm x :=
            Finset.one_lt_card_iff.mpr ⟨0, j, by simp [hx0], by simp [hxj], Ne.symm hj⟩
          omega
      exact hx_not_sub (hx_eq ▸ binaryDegenerateCSSSub5.smul_mem (x 0)
        (Submodule.subset_span (Or.inl rfl)))
  have hw2 : w ∈ (binaryDegenerateCSSSub5.euclideanDual : Set (Fin 5 → ZMod 2)) \
      binaryDegenerateCSSSuper5.euclideanDual := ⟨hw_dual1, hw_not_dual2⟩
  have hwt2 : ((binaryDegenerateCSSSub5.euclideanDual : Set (Fin 5 → ZMod 2)) \
      binaryDegenerateCSSSuper5.euclideanDual).hammingMinWeight = 2 := by
    apply le_antisymm ((Set.hammingMinWeight_le hw2).trans hw_norm.le)
    rw [Set.le_hammingMinWeight_iff
      (Submodule.coe_euclideanDual_diff_nonempty_of_lt binaryDegenerateCSSSub5_lt_super5)]
    rintro z ⟨hz_dual1, hz_not_dual2⟩
    have hz_sup : z ∈ binaryDegenerateCSSSuper5 := by
      refine Submodule.euclideanDual_antitone ?_ hz_dual1
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (Or.inr rfl)
    have hz_not_sub : z ∉ binaryDegenerateCSSSub5 := fun hz_sub ↦ by
      rcases Submodule.mem_span_pair.mp hz_sub with ⟨a, b, hab⟩
      have hz0 : v₀ ⬝ᵥ z = 0 :=
        Submodule.mem_euclideanDual.mp hz_dual1 v₀ (Submodule.subset_span (Or.inl rfl))
      have ha0 : a = 0 := by
        have h0 := congr_fun hab 0; have hv0z : v₀ ⬝ᵥ z = z 0 := by simp [v₀]
        rw [hv0z] at hz0; simpa [v₀, v₁, hz0] using h0
      subst ha0; rw [zero_smul, zero_add] at hab; apply hz_not_dual2
      rw [binaryDegenerateCSSSuper5, Submodule.euclideanDual_euclideanDual]
      exact hab ▸ Submodule.smul_mem _ b (Submodule.subset_span rfl)
    exact (Set.le_hammingMinWeight_iff
      (Submodule.coe_diff_nonempty_of_lt binaryDegenerateCSSSub5_lt_super5)).mp hwt1.ge z
      ⟨hz_sup, hz_not_sub⟩
  rw [cssDistance_def, hwt1, hwt2, min_self]

/-- Concrete degeneracy witness: `(binaryDegenerateCSSSub5, binaryDegenerateCSSSuper5)` is a
genuinely degenerate binary CSS code (`min d(C₂) d(C₁⊥) = 1 < 2 = cssDistance`). -/
theorem isDegenerateCSS_binaryCSS5 :
    IsDegenerateCSS binaryDegenerateCSSSub5 binaryDegenerateCSSSuper5 := by
  rw [isDegenerateCSS_iff, cssDistance_binaryCSS5_eq_two]
  let v₀ : Fin 5 → ZMod 2 := Pi.single 0 1
  have hv₀_mem : v₀ ∈ binaryDegenerateCSSSuper5 :=
    binaryDegenerateCSSSub5_lt_super5.le (Submodule.subset_span (Or.inl rfl))
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ absurd (congr_fun h 0) (by decide)
  have hd_le : (binaryDegenerateCSSSuper5 : Set (Fin 5 → ZMod 2)).hammingMinDist ≤ 1 :=
    (Set.hammingMinDist_le_hammingNorm binaryDegenerateCSSSuper5.zero_mem hv₀_mem hv₀_ne).trans
      (by decide)
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.lt_of_le_of_lt hd_le (by omega))

/-- Concrete degenerate quantum-code witness:
`cssQuantumCode binaryDegenerateCSSSub5 binaryDegenerateCSSSuper5` is an exact
$\llbracket 5, 2, 2 \rrbracket_2$ qubit quantum error-correcting code. -/
theorem isExactQuditQuantumCode_binaryCSS5 :
    IsExactQuditQuantumCode
      (cssQuantumCode binaryDegenerateCSSSub5 binaryDegenerateCSSSuper5) 2 2 := by
  have hk : Module.finrank (ZMod 2) binaryDegenerateCSSSuper5 -
      Module.finrank (ZMod 2) binaryDegenerateCSSSub5 = 2 := by
    rw [finrank_binaryDegenerateCSSSuper5, finrank_binaryDegenerateCSSSub5]
  simpa [hk, cssDistance_binaryCSS5_eq_two] using
    isExactQuditQuantumCode_cssQuantumCode binaryDegenerateCSSSub5_lt_super5

end Benchmarks

end Coding
