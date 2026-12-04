module

public import PaperLib.LinearAlgebra.RootSystem.ParabolicWeyl
public import PaperLib.LinearAlgebra.RootSystem.QuantumBruhat
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent

import TauCeti.LinearAlgebra.RootSystem.LongestElement

/-!
# Semi-Infinite Flag Manifolds: $K$-Group Basis, Twist-Shift Operators, and Quantum Walks

Under standard Lean axioms, foundational algebraic and combinatorial structures for the
$(H \times \mathbb{C}^*)$-equivariant
$K$-group $\mathbf{K} \subset K_{H \times \mathbb{C}^*}(\mathbf{Q}_G^{\mathrm{rat}})$ of the
semi-infinite flag manifold associated with a finite crystallographic reduced root system `(P, b)`:

1. **Integral pairing & root-to-coroot bilinear form**: `intPairing`, `weylGroup_smul_mem_rootSpan`,
   `rootToCorootEquiv`, `intForm`, symmetry `intForm_comm`, evenness `even_intForm_self`, and Weyl
   invariance `intForm_weylGroup_smul` in simply-laced types.
2. **Quantum walks in the quantum Bruhat graph**: `walkEnd`, `IsQuantumWalk`, `QuantumWalk`, and
   `downStepSet`.
3. **Free $\mathbb{Z}[q^{\pm 1}]$-module $\mathbf{K}$ and equivariant weight algebra**:
   `SemiInfKGroup`, canonical twisted Schubert line-bundle basis `schubertLineBundle` and untwisted
   Schubert classes `schubertClass`, the equivariant weight group algebra `WeightGroupAlgebra` with
   formal exponentials `weightChar`, and the `ℤ[q^{±1}]`-linear shift-and-twist operators
   `twistShift` satisfying the cocycle law `twistShift_comp`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.intPairing`, `cast_intPairing`, `intPairing_weylGroup_smul`,
  `intPairing_root_coroot`, `intPairing_add_left`, `intPairing_add_right`
* `RootPairing.SemiInfiniteFlag.weylGroup_smul_mem_rootSpan`, `rootToCorootEquiv`,
  `rootToCorootEquiv_mem_corootSpan`, `rootToCorootEquiv_root`, `intForm`, `intForm_comm`,
  `even_intForm_self`, `intForm_weylGroup_smul`
* `RootPairing.SemiInfiniteFlag.walkEnd`, `IsQuantumWalk`, `QuantumWalk`, `downStepSet`
* `RootPairing.SemiInfiniteFlag.SemiInfKGroup`, `schubertLineBundle`, `schubertClass`,
  `WeightGroupAlgebra`, `weightChar`, `twistShift`, `twistShift_schubertLineBundle`,
  `twistShift_schubertClass`, `twistShift_zero`, `twistShift_comp`
-/

public section

namespace RootPairing.SemiInfiniteFlag

/-! ### 1. Integral pairing on `weightLattice × corootSpan ℤ` -/

section IntPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Integer-valued canonical pairing `⟨x, y⟩ ∈ ℤ` whenever `P.toLinearMap x y` is an integer cast
in `R`, and `0` otherwise. -/
noncomputable def intPairing (x : M) (y : N) : ℤ :=
  @dite _ (∃ z : ℤ, (z : R) = P.toLinearMap x y) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `intPairing`. -/
lemma intPairing_def (x : M) (y : N) :
    intPairing P x y = @dite _ (∃ z : ℤ, (z : R) = P.toLinearMap x y) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := (rfl)

/-- Every weight in `P.weightLattice` pairs integrally with every element of `P.corootSpan ℤ`. -/
theorem exists_intCast_eq_toLinearMap {x : M} (hx : x ∈ P.weightLattice)
    {y : N} (hy : y ∈ P.corootSpan ℤ) : ∃ z : ℤ, (z : R) = P.toLinearMap x y := by
  refine Submodule.span_induction (p := fun y _ ↦ ∃ z : ℤ, (z : R) = P.toLinearMap x y)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩; obtain ⟨z, hz⟩ := P.mem_weightLattice.mp hx i; exact ⟨z, hz.symm⟩
  · exact ⟨0, by simp⟩
  · rintro _ _ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩; exact ⟨z₁ + z₂, by rw [map_add, Int.cast_add, hz₁, hz₂]⟩
  · rintro a _ _ ⟨z, hz⟩; exact ⟨a * z, by rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, hz]⟩

/-- Casting `intPairing P x y` to `R` recovers `P.toLinearMap x y` on lattices. -/
theorem cast_intPairing {x : M} (hx : x ∈ P.weightLattice) {y : N} (hy : y ∈ P.corootSpan ℤ) :
    (intPairing P x y : R) = P.toLinearMap x y := by
  have hex := exists_intCast_eq_toLinearMap P hx hy
  rw [intPairing_def, dite_eq_left hex]; exact hex.choose_spec

/-- Weyl-group invariance of `intPairing` against coroots. -/
theorem intPairing_weylGroup_smul (w : P.weylGroup) (x : M) (i : ι) :
    intPairing P (w • x) (P.coroot (P.weylGroupToPerm w i)) = intPairing P x (P.coroot i) := by
  have h : P.toLinearMap (w • x) (P.coroot (P.weylGroupToPerm w i)) =
      P.toLinearMap x (P.coroot i) :=
    P.coroot'_weylGroupToPerm_smul w i x
  simp only [intPairing_def]; rw [h]

/-- The Weyl group action preserves the integer root lattice `P.rootSpan ℤ`. -/
theorem weylGroup_smul_mem_rootSpan (w : P.weylGroup) {x : M} (hx : x ∈ P.rootSpan ℤ) :
    w • x ∈ P.rootSpan ℤ :=
  Submodule.span_induction
    (by rintro _ ⟨i, rfl⟩; rw [P.weylGroup_apply_root]; exact Submodule.subset_span ⟨_, rfl⟩)
    (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [smul_add]; exact add_mem h1 h2)
    (fun _ _ _ h1 ↦ by rw [smul_comm]; exact Submodule.smul_mem _ _ h1) hx

section CharZero

variable [CharZero R]

/-- Over a characteristic-zero ring, `(z : R) = P.toLinearMap x y` implies `intPairing = z`. -/
theorem intPairing_eq_of_eq {x : M} {y : N} {z : ℤ} (hz : (z : R) = P.toLinearMap x y) :
    intPairing P x y = z :=
  Int.cast_injective <| by
    have hex : ∃ w : ℤ, (w : R) = P.toLinearMap x y := ⟨z, hz⟩
    rw [intPairing_def, dite_eq_left hex]; exact hex.choose_spec.trans hz.symm

@[simp] theorem intPairing_root_coroot [P.IsCrystallographic] (i j : ι) :
    intPairing P (P.root i) (P.coroot j) = P.pairingIn ℤ i j :=
  intPairing_eq_of_eq P <| by rw [P.root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ]; rfl

@[simp] theorem intPairing_zero_left (y : N) : intPairing P 0 y = 0 :=
  intPairing_eq_of_eq P (by simp)

@[simp] theorem intPairing_zero_right (x : M) : intPairing P x 0 = 0 :=
  intPairing_eq_of_eq P (by simp)

theorem intPairing_add_left {x₁ x₂ : M} (hx₁ : x₁ ∈ P.weightLattice) (hx₂ : x₂ ∈ P.weightLattice)
    {y : N} (hy : y ∈ P.corootSpan ℤ) :
    intPairing P (x₁ + x₂) y = intPairing P x₁ y + intPairing P x₂ y :=
  intPairing_eq_of_eq P <| by
    rw [map_add, LinearMap.add_apply, ← cast_intPairing P hx₁ hy, ← cast_intPairing P hx₂ hy,
      Int.cast_add]

theorem intPairing_add_right {x : M} (hx : x ∈ P.weightLattice) {y₁ y₂ : N}
    (hy₁ : y₁ ∈ P.corootSpan ℤ) (hy₂ : y₂ ∈ P.corootSpan ℤ) :
    intPairing P x (y₁ + y₂) = intPairing P x y₁ + intPairing P x y₂ :=
  intPairing_eq_of_eq P <| by
    rw [map_add, ← cast_intPairing P hx hy₁, ← cast_intPairing P hx hy₂, Int.cast_add]

theorem intPairing_sub_left {x₁ x₂ : M} (hx₁ : x₁ ∈ P.weightLattice) (hx₂ : x₂ ∈ P.weightLattice)
    {y : N} (hy : y ∈ P.corootSpan ℤ) :
    intPairing P (x₁ - x₂) y = intPairing P x₁ y - intPairing P x₂ y :=
  intPairing_eq_of_eq P <| by
    rw [map_sub, LinearMap.sub_apply, ← cast_intPairing P hx₁ hy, ← cast_intPairing P hx₂ hy,
      Int.cast_sub]

theorem intPairing_sub_right {x : M} (hx : x ∈ P.weightLattice) {y₁ y₂ : N}
    (hy₁ : y₁ ∈ P.corootSpan ℤ) (hy₂ : y₂ ∈ P.corootSpan ℤ) :
    intPairing P x (y₁ - y₂) = intPairing P x y₁ - intPairing P x y₂ :=
  intPairing_eq_of_eq P <| by
    rw [map_sub, ← cast_intPairing P hx hy₁, ← cast_intPairing P hx hy₂, Int.cast_sub]

theorem intPairing_neg_left {x : M} (hx : x ∈ P.weightLattice) {y : N} (hy : y ∈ P.corootSpan ℤ) :
    intPairing P (-x) y = -intPairing P x y :=
  intPairing_eq_of_eq P <| by
    rw [map_neg, LinearMap.neg_apply, ← cast_intPairing P hx hy, Int.cast_neg]

theorem intPairing_neg_right {x : M} (hx : x ∈ P.weightLattice) {y : N} (hy : y ∈ P.corootSpan ℤ) :
    intPairing P x (-y) = -intPairing P x y :=
  intPairing_eq_of_eq P <| by rw [map_neg, ← cast_intPairing P hx hy, Int.cast_neg]

theorem intPairing_zsmul_left (a : ℤ) {x : M} (hx : x ∈ P.weightLattice) {y : N}
    (hy : y ∈ P.corootSpan ℤ) : intPairing P (a • x) y = a * intPairing P x y :=
  intPairing_eq_of_eq P <| by
    rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, ← cast_intPairing P hx hy, Int.cast_mul]

theorem intPairing_zsmul_right (a : ℤ) {x : M} (hx : x ∈ P.weightLattice) {y : N}
    (hy : y ∈ P.corootSpan ℤ) : intPairing P x (a • y) = a * intPairing P x y :=
  intPairing_eq_of_eq P <| by
    rw [map_zsmul, zsmul_eq_mul, ← cast_intPairing P hx hy, Int.cast_mul]

end CharZero

end IntPairing

/-! ### 2. Root-to-coroot equivalence and integral bilinear form -/

section RootCorootForm

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsRootSystem] (b : P.Base)

/-- The canonical `R`-linear equivalence `M ≃ₗ[R] N` mapping simple roots `P.root i`
(`i ∈ b.support`) to simple coroots `P.coroot i`. -/
noncomputable def rootToCorootEquiv : M ≃ₗ[R] N :=
  b.toWeightBasis.equiv b.toCoweightBasis (Equiv.refl _)

/-- Definitional unfolding of `rootToCorootEquiv`. -/
lemma rootToCorootEquiv_def :
    rootToCorootEquiv P b = b.toWeightBasis.equiv b.toCoweightBasis (Equiv.refl _) := (rfl)

@[simp] theorem rootToCorootEquiv_root_of_mem_support {i : ι} (hi : i ∈ b.support) :
    rootToCorootEquiv P b (P.root i) = P.coroot i := by
  rw [← b.toWeightBasis_apply ⟨i, hi⟩, rootToCorootEquiv_def, Module.Basis.equiv_apply,
    Equiv.refl_apply, b.toCoweightBasis_apply]

/-- For every `x ∈ P.rootSpan ℤ`, `rootToCorootEquiv P b x` lies in `P.corootSpan ℤ`. -/
theorem rootToCorootEquiv_mem_corootSpan [CharZero R] {x : M} (hx : x ∈ P.rootSpan ℤ) :
    rootToCorootEquiv P b x ∈ P.corootSpan ℤ := by
  have hrep := congrArg Subtype.val (b.toWeightBasisInt.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul, RootPairing.Base.coe_toWeightBasisInt_apply]
    at hrep
  rw [← hrep, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_zsmul, rootToCorootEquiv_root_of_mem_support P b i.2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)

/-- When `P.pairingIn ℤ` is symmetric, `rootToCorootEquiv P b (P.root j) = P.coroot j` for every
root `j`. -/
theorem rootToCorootEquiv_root [CharZero R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (j : ι) :
    rootToCorootEquiv P b (P.root j) = P.coroot j := by
  refine b.induction_reflect (p := fun j ↦ rootToCorootEquiv P b (P.root j) = P.coroot j) j
    (fun _ hk ↦ by rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, hk,
      P.coroot_reflectionPerm, P.coreflection_apply_self])
    (fun _ hk ↦ rootToCorootEquiv_root_of_mem_support P b hk) fun k m hk hm ↦ ?_
  have hp : P.pairing k m = P.pairing m k := by
    rw [← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ, hcomm k m]
  rw [P.root_reflectionPerm, P.reflection_apply_root, map_sub, map_smul, hk,
    rootToCorootEquiv_root_of_mem_support P b hm, hp, P.coroot_reflectionPerm,
    P.coreflection_apply_coroot]

/-- The integer-valued bilinear form `(x, y) := ⟨x, rootToCorootEquiv P b y⟩` on `M`. -/
noncomputable def intForm (x y : M) : ℤ := intPairing P x (rootToCorootEquiv P b y)

/-- Definitional unfolding of `intForm`. -/
lemma intForm_def (x y : M) : intForm P b x y = intPairing P x (rootToCorootEquiv P b y) := (rfl)

section CharZero

variable [CharZero R]

@[simp] theorem intForm_zero_left (y : M) : intForm P b 0 y = 0 := intPairing_zero_left P _

@[simp] theorem intForm_zero_right (x : M) : intForm P b x 0 = 0 := by
  rw [intForm_def, map_zero, intPairing_zero_right]

theorem intForm_add_left {x₁ x₂ : M} (hx₁ : x₁ ∈ P.weightLattice) (hx₂ : x₂ ∈ P.weightLattice)
    {y : M} (hy : y ∈ P.rootSpan ℤ) :
    intForm P b (x₁ + x₂) y = intForm P b x₁ y + intForm P b x₂ y :=
  intPairing_add_left P hx₁ hx₂ (rootToCorootEquiv_mem_corootSpan P b hy)

theorem intForm_add_right {x : M} (hx : x ∈ P.weightLattice) {y₁ y₂ : M}
    (hy₁ : y₁ ∈ P.rootSpan ℤ) (hy₂ : y₂ ∈ P.rootSpan ℤ) :
    intForm P b x (y₁ + y₂) = intForm P b x y₁ + intForm P b x y₂ := by
  rw [intForm_def, map_add, intPairing_add_right P hx (rootToCorootEquiv_mem_corootSpan P b hy₁)
    (rootToCorootEquiv_mem_corootSpan P b hy₂), ← intForm_def, ← intForm_def]

theorem intForm_neg_left {x : M} (hx : x ∈ P.weightLattice) {y : M} (hy : y ∈ P.rootSpan ℤ) :
    intForm P b (-x) y = -intForm P b x y :=
  intPairing_neg_left P hx (rootToCorootEquiv_mem_corootSpan P b hy)

theorem intForm_neg_right {x : M} (hx : x ∈ P.weightLattice) {y : M} (hy : y ∈ P.rootSpan ℤ) :
    intForm P b x (-y) = -intForm P b x y := by
  rw [intForm_def, map_neg, intPairing_neg_right P hx (rootToCorootEquiv_mem_corootSpan P b hy),
    ← intForm_def]

theorem intForm_zsmul_left (c : ℤ) {x : M} (hx : x ∈ P.weightLattice)
    {y : M} (hy : y ∈ P.rootSpan ℤ) : intForm P b (c • x) y = c * intForm P b x y :=
  intPairing_zsmul_left P c hx (rootToCorootEquiv_mem_corootSpan P b hy)

theorem intForm_zsmul_right (c : ℤ) {x : M} (hx : x ∈ P.weightLattice)
    {y : M} (hy : y ∈ P.rootSpan ℤ) : intForm P b x (c • y) = c * intForm P b x y := by
  rw [intForm_def, map_zsmul,
    intPairing_zsmul_right P c hx (rootToCorootEquiv_mem_corootSpan P b hy), ← intForm_def]

section Symm

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced]

theorem intForm_root_right (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (x : M) (j : ι) : intForm P b x (P.root j) = intPairing P x (P.coroot j) := by
  rw [intForm_def, rootToCorootEquiv_root P b hcomm j]

/-- Symmetry of `intForm P b` on `P.rootSpan ℤ` when `P.pairingIn ℤ` is symmetric. -/
theorem intForm_comm (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {x y : M} (hx : x ∈ P.rootSpan ℤ) (hy : y ∈ P.rootSpan ℤ) :
    intForm P b x y = intForm P b y x := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨i, rfl⟩
    refine Submodule.span_induction
      (by rintro _ ⟨j, rfl⟩
          simp only [intForm_root_right P b hcomm, intPairing_root_coroot, hcomm]) (by simp)
      (fun _ _ h1 h2 ih1 ih2 ↦ by
        rw [intForm_add_right P b (P.root_mem_weightLattice i) h1 h2, intForm_add_left P b
          (P.rootSpan_le_weightLattice h1) (P.rootSpan_le_weightLattice h2)
          (Submodule.subset_span ⟨i, rfl⟩), ih1, ih2])
      (fun c _ h1 ih ↦ by
        rw [intForm_zsmul_right P b c (P.root_mem_weightLattice i) h1, intForm_zsmul_left P b c
          (P.rootSpan_le_weightLattice h1) (Submodule.subset_span ⟨i, rfl⟩), ih]) hy
  | zero => simp
  | add _ _ h1 h2 ih1 ih2 =>
    rw [intForm_add_left P b (P.rootSpan_le_weightLattice h1) (P.rootSpan_le_weightLattice h2) hy,
      intForm_add_right P b (P.rootSpan_le_weightLattice hy) h1 h2, ih1, ih2]
  | smul c _ h1 ih =>
    rw [intForm_zsmul_left P b c (P.rootSpan_le_weightLattice h1) hy,
      intForm_zsmul_right P b c (P.rootSpan_le_weightLattice hy) h1, ih]

/-- Evenness of `(x, x)` on `P.rootSpan ℤ` when `P.pairingIn ℤ` is symmetric. -/
theorem even_intForm_self (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {x : M} (hx : x ∈ P.rootSpan ℤ) : 2 ∣ intForm P b x x := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨i, rfl⟩
    rw [intForm_root_right P b hcomm, intPairing_root_coroot, P.pairingIn_same]
  | zero => simp
  | add x₁ x₂ h1 h2 ih1 ih2 =>
    rcases ih1 with ⟨k₁, hk₁⟩; rcases ih2 with ⟨k₂, hk₂⟩
    have hw₁ := P.rootSpan_le_weightLattice h1; have hw₂ := P.rootSpan_le_weightLattice h2
    rw [intForm_add_left P b hw₁ hw₂ (add_mem h1 h2), intForm_add_right P b hw₁ h1 h2,
      intForm_add_right P b hw₂ h1 h2, intForm_comm P b hcomm h2 h1, hk₁, hk₂]
    exact ⟨k₁ + intForm P b x₁ x₂ + k₂, by ring⟩
  | smul c _ h1 ih =>
    rcases ih with ⟨k, hk⟩; have hw₁ := P.rootSpan_le_weightLattice h1
    rw [intForm_zsmul_left P b c hw₁ (Submodule.smul_mem _ _ h1),
      intForm_zsmul_right P b c hw₁ h1, hk]
    exact ⟨c * c * k, by ring⟩

/-- Weyl-group invariance of `intForm P b` on `P.weightLattice × P.rootSpan ℤ`. -/
theorem intForm_weylGroup_smul (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    (w : P.weylGroup) {x : M} (hx : x ∈ P.weightLattice) {y : M} (hy : y ∈ P.rootSpan ℤ) :
    intForm P b (w • x) (w • y) = intForm P b x y :=
  Submodule.span_induction
    (by rintro _ ⟨i, rfl⟩; rw [P.weylGroup_apply_root, intForm_root_right P b hcomm,
      intForm_root_right P b hcomm, intPairing_weylGroup_smul]) (by simp)
    (fun _ _ h1 h2 ih1 ih2 ↦ by
      rw [smul_add, intForm_add_right P b (P.weylGroup_smul_mem_weightLattice w hx)
        (weylGroup_smul_mem_rootSpan P w h1) (weylGroup_smul_mem_rootSpan P w h2),
        intForm_add_right P b hx h1 h2, ih1, ih2])
    (fun c _ h1 ih ↦ by
      rw [smul_comm, intForm_zsmul_right P b c (P.weylGroup_smul_mem_weightLattice w hx)
        (weylGroup_smul_mem_rootSpan P w h1), intForm_zsmul_right P b c hx h1, ih]) hy

end Symm

end CharZero

end RootCorootForm

/-! ### 3. Quantum walks in the quantum Bruhat graph -/

section QuantumWalks

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Endpoint `end(w) := w_m` of a walk sequence `ws = (w₀, …, wₘ)`. -/
@[expose] def walkEnd {Γ : List ι} (ws : Fin (Γ.length + 1) → P.weylGroup) : P.weylGroup :=
  ws (Fin.last Γ.length)

/-- Definitional unfolding of `walkEnd`. -/
lemma walkEnd_def {Γ : List ι} (ws : Fin (Γ.length + 1) → P.weylGroup) :
    walkEnd P ws = ws (Fin.last Γ.length) := (rfl)

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- A sequence `ws = (w₀, …, wₘ)` is a **quantum walk** along a root list `Γ` starting at `w`
if `w₀ = w` and each step either stays (`w_t = w_{t-1}`) or multiplies on the left by `s_{γ_t}`
along a directed edge in the quantum Bruhat graph $\mathrm{QBG}(W)$. -/
@[expose] def IsQuantumWalk (Γ : List ι) (w : P.weylGroup)
    (ws : Fin (Γ.length + 1) → P.weylGroup) : Prop :=
  ws 0 = w ∧ ∀ t : Fin Γ.length,
    ws t.succ = ws t.castSucc ∨
      (ws t.succ = RootPairing.weylGroup.ofIdx P Γ[t] * ws t.castSucc ∧
        TauCeti.QBGEdge P b (ws t.castSucc)
          (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])))

/-- Definitional unfolding of `IsQuantumWalk`. -/
lemma isQuantumWalk_def (Γ : List ι) (w : P.weylGroup)
    (ws : Fin (Γ.length + 1) → P.weylGroup) :
    IsQuantumWalk P b Γ w ws = (ws 0 = w ∧ ∀ t : Fin Γ.length, ws t.succ = ws t.castSucc ∨
      (ws t.succ = RootPairing.weylGroup.ofIdx P Γ[t] * ws t.castSucc ∧
        TauCeti.QBGEdge P b (ws t.castSucc)
          (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t])))) := (rfl)

@[simp, grind =] theorem isQuantumWalk_iff (Γ : List ι) (w : P.weylGroup)
    (ws : Fin (Γ.length + 1) → P.weylGroup) :
    IsQuantumWalk P b Γ w ws ↔ ws 0 = w ∧ ∀ t : Fin Γ.length, ws t.succ = ws t.castSucc ∨
      (ws t.succ = RootPairing.weylGroup.ofIdx P Γ[t] * ws t.castSucc ∧
        TauCeti.QBGEdge P b (ws t.castSucc)
          (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))) := Iff.rfl

/-- The subtype of quantum walks along `Γ` starting at `w`. -/
abbrev QuantumWalk (Γ : List ι) (w : P.weylGroup) :=
  { ws : Fin (Γ.length + 1) → P.weylGroup // IsQuantumWalk P b Γ w ws }

/-- The down-step set `T^-(w) := {t | ℓ(w_t) < ℓ(w_{t-1})}` of quantum-edge steps. -/
noncomputable def downStepSet (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    Finset (Fin Γ.length) :=
  @Finset.filter _ (fun t : Fin Γ.length ↦
    (TauCeti.weylCoxeterSystem P b).length (ws t.succ) <
      (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `downStepSet`. -/
lemma downStepSet_def (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup) :
    downStepSet P b Γ ws = @Finset.filter _ (fun t : Fin Γ.length ↦
      (TauCeti.weylCoxeterSystem P b).length (ws t.succ) <
        (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc))
      (Classical.decPred _) Finset.univ := (rfl)

@[simp, grind =] theorem mem_downStepSet {Γ : List ι} {ws : Fin (Γ.length + 1) → P.weylGroup}
    {t : Fin Γ.length} :
    t ∈ downStepSet P b Γ ws ↔
      (TauCeti.weylCoxeterSystem P b).length (ws t.succ) <
        (TauCeti.weylCoxeterSystem P b).length (ws t.castSucc) := by
  simp only [downStepSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

end QuantumWalks

/-! ### 4. Equivariant $K$-group $\mathbf{K}$, weight group algebra, and twist-shift operators -/

section SemiInfK

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The free `ℤ[q^{±1}]`-module `\mathbf{K} ⊂ K_{H × ℂ^*}(Q_G^{rat})` with canonical basis the
twisted semi-infinite Schubert line-bundle classes `[O_{Q_G(w t_ξ)}(ν)]` indexed by
`W × Q^∨ × P` (`[KNS, Prop. 5.8, Sec. 6]`, `[Orr, Thm. 5.1]`). -/
abbrev SemiInfKGroup :=
  (P.weylGroup × P.corootSpan ℤ × P.weightLattice) →₀ LaurentPolynomial ℤ

/-- Basis element `[O_{Q_G(w t_ξ)}(ν)]` in `SemiInfKGroup P`. -/
noncomputable def schubertLineBundle (w : P.weylGroup) (ξ : P.corootSpan ℤ) (ν : P.weightLattice) :
    SemiInfKGroup P := Finsupp.single (w, ξ, ν) 1

/-- Definitional unfolding of `schubertLineBundle`. -/
lemma schubertLineBundle_def (w : P.weylGroup) (ξ : P.corootSpan ℤ) (ν : P.weightLattice) :
    schubertLineBundle P w ξ ν = Finsupp.single (w, ξ, ν) 1 := (rfl)

/-- Untwisted Schubert class `[O_{Q_G(w)}] = [O_{Q_G(w t_0)}(0)]` in `SemiInfKGroup P`. -/
noncomputable def schubertClass (w : P.weylGroup) : SemiInfKGroup P :=
  schubertLineBundle P w 0 0

/-- Definitional unfolding of `schubertClass`. -/
lemma schubertClass_def (w : P.weylGroup) :
    schubertClass P w = schubertLineBundle P w 0 0 := (rfl)

/-- The equivariant weight group algebra `ℤ[q^{±1}][P] ≅ K_{H × ℂ^*}(pt)`. -/
abbrev WeightGroupAlgebra := AddMonoidAlgebra (LaurentPolynomial ℤ) P.weightLattice

/-- The formal character `e^λ ∈ ℤ[q^{±1}][P]` of a weight `λ ∈ P`. -/
noncomputable def weightChar (lam : P.weightLattice) : WeightGroupAlgebra P :=
  AddMonoidAlgebra.single lam (1 : LaurentPolynomial ℤ)

/-- Definitional unfolding of `weightChar`. -/
lemma weightChar_def (lam : P.weightLattice) :
    weightChar P lam = AddMonoidAlgebra.single lam (1 : LaurentPolynomial ℤ) := (rfl)

@[simp] theorem weightChar_zero : weightChar P 0 = 1 := by
  rw [weightChar_def, ← AddMonoidAlgebra.one_def]

theorem weightChar_add (lam mu : P.weightLattice) :
    weightChar P (lam + mu) = weightChar P lam * weightChar P mu := by
  rw [weightChar_def, weightChar_def, weightChar_def, AddMonoidAlgebra.single_mul_single, mul_one]

section TwistShift

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

/-- The `ℤ[q^{±1}]`-linear shift-and-twist operator on `SemiInfKGroup P` translating the coweight
index by `ξ` and twisting the equivariant line bundle by `ν`, with loop-rotation cocycle scalar
`q^{⟨-w_∘ ζ, ξ⟩}`. -/
noncomputable def twistShift (ξ : P.corootSpan ℤ) (ν : P.weightLattice) :
    SemiInfKGroup P →ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
  Finsupp.lsum (LaurentPolynomial ℤ)
    fun p : P.weylGroup × P.corootSpan ℤ × P.weightLattice ↦
      LinearMap.toSpanSingleton (LaurentPolynomial ℤ) (SemiInfKGroup P)
        ((LaurentPolynomial.T
          (intPairing P (-(TauCeti.longestElement P b • (p.2.2 : M))) (ξ : N)) :
            LaurentPolynomial ℤ) • schubertLineBundle P p.1 (ξ + p.2.1) (ν + p.2.2))

/-- Definitional unfolding of `twistShift`. -/
lemma twistShift_def (ξ : P.corootSpan ℤ) (ν : P.weightLattice) :
    twistShift P b ξ ν = Finsupp.lsum (LaurentPolynomial ℤ)
      (fun p : P.weylGroup × P.corootSpan ℤ × P.weightLattice ↦
        LinearMap.toSpanSingleton (LaurentPolynomial ℤ) (SemiInfKGroup P)
          ((LaurentPolynomial.T
            (intPairing P (-(TauCeti.longestElement P b • (p.2.2 : M))) (ξ : N)) :
              LaurentPolynomial ℤ) • schubertLineBundle P p.1 (ξ + p.2.1) (ν + p.2.2))) := (rfl)

@[simp] theorem twistShift_schubertLineBundle (ξ : P.corootSpan ℤ) (ν : P.weightLattice)
    (u : P.weylGroup) (η : P.corootSpan ℤ) (ζ : P.weightLattice) :
    twistShift P b ξ ν (schubertLineBundle P u η ζ) =
      (LaurentPolynomial.T (intPairing P (-(TauCeti.longestElement P b • (ζ : M))) (ξ : N)) :
          LaurentPolynomial ℤ) • schubertLineBundle P u (ξ + η) (ν + ζ) := by
  rw [twistShift_def, schubertLineBundle_def, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, one_smul]

@[simp] theorem twistShift_schubertClass (ξ : P.corootSpan ℤ) (ν : P.weightLattice)
    (u : P.weylGroup) : twistShift P b ξ ν (schubertClass P u) = schubertLineBundle P u ξ ν := by
  rw [schubertClass_def, twistShift_schubertLineBundle]; simp [LaurentPolynomial.T_zero]

@[simp] theorem twistShift_zero : twistShift P b 0 0 = LinearMap.id := by
  refine Finsupp.lhom_ext fun p c ↦ ?_
  have hsingle : Finsupp.single p c = c • schubertLineBundle P p.1 p.2.1 p.2.2 := by
    rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, twistShift_schubertLineBundle, LinearMap.id_apply]
  simp [LaurentPolynomial.T_zero]

/-- **Cocycle law for `twistShift`**: composing two shifts adds their coweight and weight
parameters and produces the explicit `q`-scalar `T ⟨-w_∘ ν₂, ξ₁⟩`. -/
theorem twistShift_comp (ξ₁ ξ₂ : P.corootSpan ℤ) (ν₁ ν₂ : P.weightLattice) :
    (twistShift P b ξ₁ ν₁).comp (twistShift P b ξ₂ ν₂) =
      (LaurentPolynomial.T (intPairing P (-(TauCeti.longestElement P b • (ν₂ : M))) (ξ₁ : N)) :
          LaurentPolynomial ℤ) • twistShift P b (ξ₁ + ξ₂) (ν₁ + ν₂) := by
  refine Finsupp.lhom_ext fun p c ↦ ?_
  have hsingle : Finsupp.single p c = c • schubertLineBundle P p.1 p.2.1 p.2.2 := by
    rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, LinearMap.comp_apply, map_smul, map_smul, LinearMap.smul_apply, map_smul,
    twistShift_schubertLineBundle, map_smul, twistShift_schubertLineBundle,
    twistShift_schubertLineBundle, smul_comm _ c]
  congr 1
  rw [smul_smul, smul_smul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
    add_assoc, add_assoc]
  have hν₂ : -(TauCeti.longestElement P b • (ν₂ : M)) ∈ P.weightLattice :=
    neg_mem (P.weylGroup_smul_mem_weightLattice _ ν₂.2)
  have hζ : -(TauCeti.longestElement P b • (p.2.2 : M)) ∈ P.weightLattice :=
    neg_mem (P.weylGroup_smul_mem_weightLattice _ p.2.2.2)
  have hsum : -(TauCeti.longestElement P b • ((ν₂ + p.2.2 : P.weightLattice) : M)) =
      -(TauCeti.longestElement P b • (ν₂ : M)) + -(TauCeti.longestElement P b • (p.2.2 : M)) := by
    rw [Submodule.coe_add, smul_add, neg_add]
  have hexp : intPairing P (-(TauCeti.longestElement P b • (p.2.2 : M))) (ξ₂ : N) +
        intPairing P (-(TauCeti.longestElement P b • ((ν₂ + p.2.2 : P.weightLattice) : M)))
          (ξ₁ : N) =
      intPairing P (-(TauCeti.longestElement P b • (ν₂ : M))) (ξ₁ : N) +
        intPairing P (-(TauCeti.longestElement P b • (p.2.2 : M)))
          ((ξ₁ + ξ₂ : P.corootSpan ℤ) : N) := by
    rw [hsum, Submodule.coe_add, intPairing_add_left P hν₂ hζ ξ₁.2,
      intPairing_add_right P hζ ξ₁.2 ξ₂.2]
    ring
  rw [hexp]

end TwistShift

end SemiInfK

end RootPairing.SemiInfiniteFlag
