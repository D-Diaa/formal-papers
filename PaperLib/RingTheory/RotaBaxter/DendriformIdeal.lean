module

public import PaperLib.RingTheory.RotaBaxter.Dendriform
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Bilinear Operation Ideals and Dendriform Ideals

This module develops the ideal theory for $R$-bilinear operations and dendriform algebras over
commutative semirings and commutative rings:

- **Bilinear operation ideals via `Submodule.map₂`**: left, right, and two-sided operation ideals
  `RotaBaxter.IsLeftOpIdeal`, `RotaBaxter.IsRightOpIdeal`, and `RotaBaxter.IsOpIdeal` for any
  $R$-bilinear operation $\ast : A \to_R A \to_R A$, closed under complete lattice operations on
  `Submodule R A`, comap/map along intertwining linear maps, scalar multiples, operation addition,
  and additive cancellation over additive groups (if $M$ is both an $(\ast_1 + \ast_2)$-ideal and
  an $\ast_1$-ideal, then $M$ is an $\ast_2$-ideal).
- **Quotient bilinear operations**: `RotaBaxter.IsOpIdeal.quotOp` descending $\ast$ to $A / M$ via
  `Submodule.liftQ` whenever `RotaBaxter.IsOpIdeal op M`.
- **Dendriform ideals and associative-ideal bridges**: `RotaBaxter.IsDendriformIdeal` and bundled
  `RotaBaxter.DendriformIdeal D` with a `CompleteLattice` structure; whenever
  `D.totalMul = LinearMap.mul R A` on an associative $R$-algebra $A$, every dendriform ideal is
  closed under left and right $A$-multiplication and induces a two-sided `Ideal A`, and conversely
  any two-sided ideal of $A$ closed under either `D.prec` or `D.succ` is a dendriform ideal.

## Main declarations

- `RotaBaxter.IsLeftOpIdeal`, `RotaBaxter.IsRightOpIdeal`, `RotaBaxter.IsOpIdeal`,
  `RotaBaxter.IsOpIdeal.add`, `RotaBaxter.IsOpIdeal.of_add_left`,
  `RotaBaxter.IsOpIdeal.of_add_right`, `RotaBaxter.IsOpIdeal.quotOp`.
- `RotaBaxter.IsDendriformIdeal`, `RotaBaxter.DendriformIdeal`,
  `RotaBaxter.IsDendriformIdeal.isOpIdeal_totalMul`,
  `RotaBaxter.IsDendriformIdeal.of_totalMul_of_prec`,
  `RotaBaxter.IsDendriformIdeal.of_totalMul_of_succ`.
- `RotaBaxter.IsDendriformIdeal.mul_mem_left`, `RotaBaxter.IsDendriformIdeal.mul_mem_right`,
  `RotaBaxter.IsDendriformIdeal.toIdeal`, `RotaBaxter.IsDendriformIdeal.of_ideal_of_prec`,
  `RotaBaxter.IsDendriformIdeal.of_ideal_of_succ`.
-/

@[expose] public section

namespace RotaBaxter

/-! ### 1. Bilinear operation ideals via `Submodule.map₂` -/

section BilinearOpIdealSemiring

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- A submodule $M \le A$ is a left ideal for an $R$-bilinear operation
$\ast : A \to_R A \to_R A$ if $\mathrm{map}_2(\ast, \top, M) \le M$. -/
def IsLeftOpIdeal (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) : Prop :=
  Submodule.map₂ op ⊤ M ≤ M

theorem isLeftOpIdeal_def (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsLeftOpIdeal op M = (Submodule.map₂ op ⊤ M ≤ M) := rfl

/-- Elementwise characterization of `IsLeftOpIdeal`. -/
@[grind =]
theorem isLeftOpIdeal_iff (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsLeftOpIdeal op M ↔ ∀ a : A, ∀ m ∈ M, op a m ∈ M := by
  rw [isLeftOpIdeal_def, Submodule.map₂_le]
  exact ⟨fun h a m hm ↦ h a Submodule.mem_top m hm, fun h a _ m hm ↦ h a m hm⟩

/-- A submodule $M \le A$ is a right ideal for an $R$-bilinear operation
$\ast : A \to_R A \to_R A$ if $\mathrm{map}_2(\ast, M, \top) \le M$. -/
def IsRightOpIdeal (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) : Prop :=
  Submodule.map₂ op M ⊤ ≤ M

theorem isRightOpIdeal_def (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsRightOpIdeal op M = (Submodule.map₂ op M ⊤ ≤ M) := rfl

/-- Elementwise characterization of `IsRightOpIdeal`. -/
@[grind =]
theorem isRightOpIdeal_iff (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsRightOpIdeal op M ↔ ∀ m ∈ M, ∀ a : A, op m a ∈ M := by
  rw [isRightOpIdeal_def, Submodule.map₂_le]
  exact ⟨fun h m hm a ↦ h m hm a Submodule.mem_top, fun h m hm a _ ↦ h m hm a⟩

/-- A submodule $M \le A$ is a two-sided ideal for an $R$-bilinear operation
$\ast : A \to_R A \to_R A$ if it is both a left $\ast$-ideal and a right $\ast$-ideal. -/
def IsOpIdeal (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) : Prop :=
  IsLeftOpIdeal op M ∧ IsRightOpIdeal op M

theorem isOpIdeal_def (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsOpIdeal op M = (IsLeftOpIdeal op M ∧ IsRightOpIdeal op M) := rfl

theorem isOpIdeal_iff_and (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsOpIdeal op M ↔ IsLeftOpIdeal op M ∧ IsRightOpIdeal op M := Iff.rfl

/-- Elementwise characterization of `IsOpIdeal`. -/
@[grind =]
theorem isOpIdeal_iff (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsOpIdeal op M ↔ (∀ a : A, ∀ m ∈ M, op a m ∈ M) ∧ ∀ m ∈ M, ∀ a : A, op m a ∈ M := by
  rw [isOpIdeal_def, isLeftOpIdeal_iff, isRightOpIdeal_iff]

namespace IsLeftOpIdeal

theorem op_mem {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (hM : IsLeftOpIdeal op M) (a : A) {m : A} (hm : m ∈ M) : op a m ∈ M :=
  (isLeftOpIdeal_iff op M).mp hM a m hm

theorem smul {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (hM : IsLeftOpIdeal op M) (c : R) : IsLeftOpIdeal (c • op) M :=
  (isLeftOpIdeal_iff (c • op) M).mpr fun a _ hm ↦ M.smul_mem c (hM.op_mem a hm)

theorem inf {op : A →ₗ[R] A →ₗ[R] A} {M₁ M₂ : Submodule R A}
    (h₁ : IsLeftOpIdeal op M₁) (h₂ : IsLeftOpIdeal op M₂) : IsLeftOpIdeal op (M₁ ⊓ M₂) :=
  le_inf ((Submodule.map₂_le_map₂_right inf_le_left).trans h₁)
    ((Submodule.map₂_le_map₂_right inf_le_right).trans h₂)

theorem sup {op : A →ₗ[R] A →ₗ[R] A} {M₁ M₂ : Submodule R A}
    (h₁ : IsLeftOpIdeal op M₁) (h₂ : IsLeftOpIdeal op M₂) : IsLeftOpIdeal op (M₁ ⊔ M₂) := by
  rw [isLeftOpIdeal_def, Submodule.map₂_sup_right]
  exact sup_le (h₁.trans le_sup_left) (h₂.trans le_sup_right)

theorem add {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁ : IsLeftOpIdeal op₁ M) (h₂ : IsLeftOpIdeal op₂ M) : IsLeftOpIdeal (op₁ + op₂) M :=
  (isLeftOpIdeal_iff (op₁ + op₂) M).mpr fun a _ hm ↦ M.add_mem (h₁.op_mem a hm) (h₂.op_mem a hm)

end IsLeftOpIdeal

namespace IsRightOpIdeal

theorem op_mem {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (hM : IsRightOpIdeal op M) {m : A} (hm : m ∈ M) (a : A) : op m a ∈ M :=
  (isRightOpIdeal_iff op M).mp hM m hm a

theorem smul {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (hM : IsRightOpIdeal op M) (c : R) : IsRightOpIdeal (c • op) M :=
  (isRightOpIdeal_iff (c • op) M).mpr fun _ hm a ↦ M.smul_mem c (hM.op_mem hm a)

theorem inf {op : A →ₗ[R] A →ₗ[R] A} {M₁ M₂ : Submodule R A}
    (h₁ : IsRightOpIdeal op M₁) (h₂ : IsRightOpIdeal op M₂) : IsRightOpIdeal op (M₁ ⊓ M₂) :=
  le_inf ((Submodule.map₂_le_map₂_left inf_le_left).trans h₁)
    ((Submodule.map₂_le_map₂_left inf_le_right).trans h₂)

theorem sup {op : A →ₗ[R] A →ₗ[R] A} {M₁ M₂ : Submodule R A}
    (h₁ : IsRightOpIdeal op M₁) (h₂ : IsRightOpIdeal op M₂) : IsRightOpIdeal op (M₁ ⊔ M₂) := by
  rw [isRightOpIdeal_def, Submodule.map₂_sup_left]
  exact sup_le (h₁.trans le_sup_left) (h₂.trans le_sup_right)

theorem add {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁ : IsRightOpIdeal op₁ M) (h₂ : IsRightOpIdeal op₂ M) : IsRightOpIdeal (op₁ + op₂) M :=
  (isRightOpIdeal_iff (op₁ + op₂) M).mpr fun _ hm a ↦ M.add_mem (h₁.op_mem hm a) (h₂.op_mem hm a)

end IsRightOpIdeal

namespace IsOpIdeal

theorem left {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A} (hM : IsOpIdeal op M) :
    IsLeftOpIdeal op M := hM.1

theorem right {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A} (hM : IsOpIdeal op M) :
    IsRightOpIdeal op M := hM.2

theorem left_mem {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (hM : IsOpIdeal op M) (a : A) {m : A} (hm : m ∈ M) : op a m ∈ M := hM.1.op_mem a hm

theorem right_mem {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (hM : IsOpIdeal op M) {m : A} (hm : m ∈ M) (a : A) : op m a ∈ M := hM.2.op_mem hm a

theorem smul {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (hM : IsOpIdeal op M) (c : R) : IsOpIdeal (c • op) M := ⟨hM.1.smul c, hM.2.smul c⟩

theorem inf {op : A →ₗ[R] A →ₗ[R] A} {M₁ M₂ : Submodule R A}
    (h₁ : IsOpIdeal op M₁) (h₂ : IsOpIdeal op M₂) : IsOpIdeal op (M₁ ⊓ M₂) :=
  ⟨h₁.1.inf h₂.1, h₁.2.inf h₂.2⟩

theorem sup {op : A →ₗ[R] A →ₗ[R] A} {M₁ M₂ : Submodule R A}
    (h₁ : IsOpIdeal op M₁) (h₂ : IsOpIdeal op M₂) : IsOpIdeal op (M₁ ⊔ M₂) :=
  ⟨h₁.1.sup h₂.1, h₁.2.sup h₂.2⟩

/-- If $M$ is an $\ast_1$-ideal and an $\ast_2$-ideal, then $M$ is an $(\ast_1 + \ast_2)$-ideal.
-/
theorem add {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁ : IsOpIdeal op₁ M) (h₂ : IsOpIdeal op₂ M) : IsOpIdeal (op₁ + op₂) M :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

end IsOpIdeal

@[simp, grind =]
theorem isLeftOpIdeal_flip_iff (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsLeftOpIdeal op.flip M ↔ IsRightOpIdeal op M := by
  rw [isLeftOpIdeal_def, Submodule.map₂_flip, isRightOpIdeal_def]

@[simp, grind =]
theorem isRightOpIdeal_flip_iff (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsRightOpIdeal op.flip M ↔ IsLeftOpIdeal op M := by
  rw [isRightOpIdeal_def, Submodule.map₂_flip, isLeftOpIdeal_def]

@[simp, grind =]
theorem isOpIdeal_flip_iff (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsOpIdeal op.flip M ↔ IsOpIdeal op M := by
  rw [isOpIdeal_def, isLeftOpIdeal_flip_iff, isRightOpIdeal_flip_iff, isOpIdeal_def, and_comm]

@[simp] theorem isLeftOpIdeal_zero (M : Submodule R A) :
    IsLeftOpIdeal (0 : A →ₗ[R] A →ₗ[R] A) M :=
  (isLeftOpIdeal_iff 0 M).mpr fun _ _ _ ↦ M.zero_mem

@[simp] theorem isRightOpIdeal_zero (M : Submodule R A) :
    IsRightOpIdeal (0 : A →ₗ[R] A →ₗ[R] A) M :=
  (isRightOpIdeal_iff 0 M).mpr fun _ _ _ ↦ M.zero_mem

@[simp] theorem isOpIdeal_zero (M : Submodule R A) : IsOpIdeal (0 : A →ₗ[R] A →ₗ[R] A) M :=
  ⟨isLeftOpIdeal_zero M, isRightOpIdeal_zero M⟩

@[simp] theorem isLeftOpIdeal_bot (op : A →ₗ[R] A →ₗ[R] A) :
    IsLeftOpIdeal op (⊥ : Submodule R A) := by
  rw [isLeftOpIdeal_def, Submodule.map₂_bot_right]

@[simp] theorem isRightOpIdeal_bot (op : A →ₗ[R] A →ₗ[R] A) :
    IsRightOpIdeal op (⊥ : Submodule R A) := by
  rw [isRightOpIdeal_def, Submodule.map₂_bot_left]

@[simp] theorem isOpIdeal_bot (op : A →ₗ[R] A →ₗ[R] A) : IsOpIdeal op (⊥ : Submodule R A) :=
  ⟨isLeftOpIdeal_bot op, isRightOpIdeal_bot op⟩

@[simp] theorem isLeftOpIdeal_top (op : A →ₗ[R] A →ₗ[R] A) :
    IsLeftOpIdeal op (⊤ : Submodule R A) := le_top

@[simp] theorem isRightOpIdeal_top (op : A →ₗ[R] A →ₗ[R] A) :
    IsRightOpIdeal op (⊤ : Submodule R A) := le_top

@[simp] theorem isOpIdeal_top (op : A →ₗ[R] A →ₗ[R] A) : IsOpIdeal op (⊤ : Submodule R A) :=
  ⟨le_top, le_top⟩

theorem isLeftOpIdeal_sInf {op : A →ₗ[R] A →ₗ[R] A} {S : Set (Submodule R A)}
    (hS : ∀ M ∈ S, IsLeftOpIdeal op M) : IsLeftOpIdeal op (sInf S) :=
  le_sInf fun M hM ↦ (Submodule.map₂_le_map₂_right (sInf_le hM)).trans (hS M hM)

theorem isRightOpIdeal_sInf {op : A →ₗ[R] A →ₗ[R] A} {S : Set (Submodule R A)}
    (hS : ∀ M ∈ S, IsRightOpIdeal op M) : IsRightOpIdeal op (sInf S) :=
  le_sInf fun M hM ↦ (Submodule.map₂_le_map₂_left (sInf_le hM)).trans (hS M hM)

theorem isOpIdeal_sInf {op : A →ₗ[R] A →ₗ[R] A} {S : Set (Submodule R A)}
    (hS : ∀ M ∈ S, IsOpIdeal op M) : IsOpIdeal op (sInf S) :=
  ⟨isLeftOpIdeal_sInf fun M hM ↦ (hS M hM).1, isRightOpIdeal_sInf fun M hM ↦ (hS M hM).2⟩

theorem isLeftOpIdeal_iInf {ι : Sort*} {op : A →ₗ[R] A →ₗ[R] A} {M : ι → Submodule R A}
    (hM : ∀ i, IsLeftOpIdeal op (M i)) : IsLeftOpIdeal op (⨅ i, M i) :=
  isLeftOpIdeal_sInf <| Set.forall_mem_range.mpr hM

theorem isRightOpIdeal_iInf {ι : Sort*} {op : A →ₗ[R] A →ₗ[R] A} {M : ι → Submodule R A}
    (hM : ∀ i, IsRightOpIdeal op (M i)) : IsRightOpIdeal op (⨅ i, M i) :=
  isRightOpIdeal_sInf <| Set.forall_mem_range.mpr hM

theorem isOpIdeal_iInf {ι : Sort*} {op : A →ₗ[R] A →ₗ[R] A} {M : ι → Submodule R A}
    (hM : ∀ i, IsOpIdeal op (M i)) : IsOpIdeal op (⨅ i, M i) :=
  ⟨isLeftOpIdeal_iInf fun i ↦ (hM i).1, isRightOpIdeal_iInf fun i ↦ (hM i).2⟩

theorem isLeftOpIdeal_iSup {ι : Sort*} {op : A →ₗ[R] A →ₗ[R] A} {M : ι → Submodule R A}
    (hM : ∀ i, IsLeftOpIdeal op (M i)) : IsLeftOpIdeal op (⨆ i, M i) := by
  rw [isLeftOpIdeal_def, Submodule.map₂_iSup_right]
  exact iSup_le fun i ↦ (hM i).trans (le_iSup M i)

theorem isRightOpIdeal_iSup {ι : Sort*} {op : A →ₗ[R] A →ₗ[R] A} {M : ι → Submodule R A}
    (hM : ∀ i, IsRightOpIdeal op (M i)) : IsRightOpIdeal op (⨆ i, M i) := by
  rw [isRightOpIdeal_def, Submodule.map₂_iSup_left]
  exact iSup_le fun i ↦ (hM i).trans (le_iSup M i)

theorem isOpIdeal_iSup {ι : Sort*} {op : A →ₗ[R] A →ₗ[R] A} {M : ι → Submodule R A}
    (hM : ∀ i, IsOpIdeal op (M i)) : IsOpIdeal op (⨆ i, M i) :=
  ⟨isLeftOpIdeal_iSup fun i ↦ (hM i).1, isRightOpIdeal_iSup fun i ↦ (hM i).2⟩

theorem isOpIdeal_sSup {op : A →ₗ[R] A →ₗ[R] A} {S : Set (Submodule R A)}
    (hS : ∀ M ∈ S, IsOpIdeal op M) : IsOpIdeal op (sSup S) := by
  rw [sSup_eq_iSup]
  exact isOpIdeal_iSup fun M ↦ isOpIdeal_iSup fun hM ↦ hS M hM

section BilinearHom

variable {B : Type*} [AddCommMonoid B] [Module R B]

theorem IsLeftOpIdeal.comap {op₁ : A →ₗ[R] A →ₗ[R] A} {op₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : ∀ x y : A, f (op₁ x y) = op₂ (f x) (f y))
    {N : Submodule R B} (hN : IsLeftOpIdeal op₂ N) : IsLeftOpIdeal op₁ (N.comap f) :=
  (isLeftOpIdeal_iff op₁ (N.comap f)).mpr fun a m hm ↦ by
    rw [Submodule.mem_comap, hf]; exact hN.op_mem (f a) hm

theorem IsRightOpIdeal.comap {op₁ : A →ₗ[R] A →ₗ[R] A} {op₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : ∀ x y : A, f (op₁ x y) = op₂ (f x) (f y))
    {N : Submodule R B} (hN : IsRightOpIdeal op₂ N) : IsRightOpIdeal op₁ (N.comap f) :=
  (isRightOpIdeal_iff op₁ (N.comap f)).mpr fun m hm a ↦ by
    rw [Submodule.mem_comap, hf]; exact hN.op_mem hm (f a)

theorem IsOpIdeal.comap {op₁ : A →ₗ[R] A →ₗ[R] A} {op₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : ∀ x y : A, f (op₁ x y) = op₂ (f x) (f y))
    {N : Submodule R B} (hN : IsOpIdeal op₂ N) : IsOpIdeal op₁ (N.comap f) :=
  ⟨hN.1.comap hf, hN.2.comap hf⟩

theorem isLeftOpIdeal_ker {op₁ : A →ₗ[R] A →ₗ[R] A} {op₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : ∀ x y : A, f (op₁ x y) = op₂ (f x) (f y)) :
    IsLeftOpIdeal op₁ (LinearMap.ker f) := (isLeftOpIdeal_bot op₂).comap hf

theorem isRightOpIdeal_ker {op₁ : A →ₗ[R] A →ₗ[R] A} {op₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : ∀ x y : A, f (op₁ x y) = op₂ (f x) (f y)) :
    IsRightOpIdeal op₁ (LinearMap.ker f) := (isRightOpIdeal_bot op₂).comap hf

theorem isOpIdeal_ker {op₁ : A →ₗ[R] A →ₗ[R] A} {op₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : ∀ x y : A, f (op₁ x y) = op₂ (f x) (f y)) :
    IsOpIdeal op₁ (LinearMap.ker f) := ⟨isLeftOpIdeal_ker hf, isRightOpIdeal_ker hf⟩

theorem IsLeftOpIdeal.map {op₁ : A →ₗ[R] A →ₗ[R] A} {op₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : ∀ x y : A, f (op₁ x y) = op₂ (f x) (f y))
    (hsurj : Function.Surjective f) {M : Submodule R A} (hM : IsLeftOpIdeal op₁ M) :
    IsLeftOpIdeal op₂ (M.map f) :=
  (isLeftOpIdeal_iff op₂ (M.map f)).mpr fun b y hy ↦ by
    rcases hsurj b with ⟨a, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨m, hm, rfl⟩
    exact Submodule.mem_map.mpr ⟨op₁ a m, hM.op_mem a hm, hf a m⟩

theorem IsRightOpIdeal.map {op₁ : A →ₗ[R] A →ₗ[R] A} {op₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : ∀ x y : A, f (op₁ x y) = op₂ (f x) (f y))
    (hsurj : Function.Surjective f) {M : Submodule R A} (hM : IsRightOpIdeal op₁ M) :
    IsRightOpIdeal op₂ (M.map f) :=
  (isRightOpIdeal_iff op₂ (M.map f)).mpr fun y hy b ↦ by
    rcases Submodule.mem_map.mp hy with ⟨m, hm, rfl⟩
    rcases hsurj b with ⟨a, rfl⟩
    exact Submodule.mem_map.mpr ⟨op₁ m a, hM.op_mem hm a, hf m a⟩

theorem IsOpIdeal.map {op₁ : A →ₗ[R] A →ₗ[R] A} {op₂ : B →ₗ[R] B →ₗ[R] B}
    {f : A →ₗ[R] B} (hf : ∀ x y : A, f (op₁ x y) = op₂ (f x) (f y))
    (hsurj : Function.Surjective f) {M : Submodule R A} (hM : IsOpIdeal op₁ M) :
    IsOpIdeal op₂ (M.map f) := ⟨hM.1.map hf hsurj, hM.2.map hf hsurj⟩

end BilinearHom

end BilinearOpIdealSemiring

section BilinearOpIdealGroup

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

@[simp, grind =]
theorem isLeftOpIdeal_neg_iff (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsLeftOpIdeal (-op) M ↔ IsLeftOpIdeal op M := by
  simp only [isLeftOpIdeal_iff, LinearMap.neg_apply]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ neg_mem_iff

@[simp, grind =]
theorem isRightOpIdeal_neg_iff (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsRightOpIdeal (-op) M ↔ IsRightOpIdeal op M := by
  simp only [isRightOpIdeal_iff, LinearMap.neg_apply]
  exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ neg_mem_iff

@[simp, grind =]
theorem isOpIdeal_neg_iff (op : A →ₗ[R] A →ₗ[R] A) (M : Submodule R A) :
    IsOpIdeal (-op) M ↔ IsOpIdeal op M := by
  simp only [isOpIdeal_def, isLeftOpIdeal_neg_iff, isRightOpIdeal_neg_iff]

namespace IsLeftOpIdeal

theorem sub {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁ : IsLeftOpIdeal op₁ M) (h₂ : IsLeftOpIdeal op₂ M) : IsLeftOpIdeal (op₁ - op₂) M := by
  rw [sub_eq_add_neg]; exact h₁.add ((isLeftOpIdeal_neg_iff op₂ M).mpr h₂)

/-- If $M$ is a left $(\ast_1 + \ast_2)$-ideal and a left $\ast_1$-ideal, then it is a left
$\ast_2$-ideal. -/
theorem of_add_left {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁₂ : IsLeftOpIdeal (op₁ + op₂) M) (h₁ : IsLeftOpIdeal op₁ M) : IsLeftOpIdeal op₂ M := by
  simpa only [add_sub_cancel_left] using h₁₂.sub h₁

/-- If $M$ is a left $(\ast_1 + \ast_2)$-ideal and a left $\ast_2$-ideal, then it is a left
$\ast_1$-ideal. -/
theorem of_add_right {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁₂ : IsLeftOpIdeal (op₁ + op₂) M) (h₂ : IsLeftOpIdeal op₂ M) : IsLeftOpIdeal op₁ M := by
  simpa only [add_sub_cancel_right] using h₁₂.sub h₂

end IsLeftOpIdeal

namespace IsRightOpIdeal

theorem sub {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁ : IsRightOpIdeal op₁ M) (h₂ : IsRightOpIdeal op₂ M) : IsRightOpIdeal (op₁ - op₂) M := by
  rw [sub_eq_add_neg]; exact h₁.add ((isRightOpIdeal_neg_iff op₂ M).mpr h₂)

/-- If $M$ is a right $(\ast_1 + \ast_2)$-ideal and a right $\ast_1$-ideal, then it is a right
$\ast_2$-ideal. -/
theorem of_add_left {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁₂ : IsRightOpIdeal (op₁ + op₂) M) (h₁ : IsRightOpIdeal op₁ M) : IsRightOpIdeal op₂ M := by
  simpa only [add_sub_cancel_left] using h₁₂.sub h₁

/-- If $M$ is a right $(\ast_1 + \ast_2)$-ideal and a right $\ast_2$-ideal, then it is a right
$\ast_1$-ideal. -/
theorem of_add_right {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁₂ : IsRightOpIdeal (op₁ + op₂) M) (h₂ : IsRightOpIdeal op₂ M) : IsRightOpIdeal op₁ M := by
  simpa only [add_sub_cancel_right] using h₁₂.sub h₂

end IsRightOpIdeal

namespace IsOpIdeal

theorem sub {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁ : IsOpIdeal op₁ M) (h₂ : IsOpIdeal op₂ M) : IsOpIdeal (op₁ - op₂) M :=
  ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩

/-- Additive cancellation on the left for operation ideals: if $M$ is both an
$(\ast_1 + \ast_2)$-ideal and an $\ast_1$-ideal, then $M$ is an $\ast_2$-ideal. -/
theorem of_add_left {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁₂ : IsOpIdeal (op₁ + op₂) M) (h₁ : IsOpIdeal op₁ M) : IsOpIdeal op₂ M :=
  ⟨h₁₂.1.of_add_left h₁.1, h₁₂.2.of_add_left h₁.2⟩

/-- Additive cancellation on the right for operation ideals: if $M$ is both an
$(\ast_1 + \ast_2)$-ideal and an $\ast_2$-ideal, then $M$ is an $\ast_1$-ideal. -/
theorem of_add_right {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁₂ : IsOpIdeal (op₁ + op₂) M) (h₂ : IsOpIdeal op₂ M) : IsOpIdeal op₁ M :=
  ⟨h₁₂.1.of_add_right h₂.1, h₁₂.2.of_add_right h₂.2⟩

end IsOpIdeal

end BilinearOpIdealGroup

section BilinearQuotientOp

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

namespace IsOpIdeal

/-- Descent of an $R$-bilinear operation $\ast$ to $A / M$ via `Submodule.liftQ` when
`IsOpIdeal op M`. -/
def quotOp {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A} (hM : IsOpIdeal op M) :
    (A ⧸ M) →ₗ[R] (A ⧸ M) →ₗ[R] (A ⧸ M) :=
  M.liftQ
    ((M.liftQ (op.compr₂ M.mkQ).flip fun m hm ↦ by
      ext a
      simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.zero_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hM.left_mem a hm).flip)
    fun m hm ↦ by
      ext b
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.flip_apply,
        Submodule.liftQ_apply, LinearMap.compr₂_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hM.right_mem hm b

theorem quotOp_def {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A} (hM : IsOpIdeal op M) :
    hM.quotOp =
      M.liftQ
        ((M.liftQ (op.compr₂ M.mkQ).flip fun m hm ↦ by
          ext a
          simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.zero_apply,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hM.left_mem a hm).flip)
        fun m hm ↦ by
          ext b
          simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.flip_apply,
            Submodule.liftQ_apply, LinearMap.compr₂_apply, LinearMap.zero_apply,
            Submodule.Quotient.mk_eq_zero]
          exact hM.right_mem hm b :=
  rfl

@[simp, grind =]
theorem quotOp_mk {op : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A} (hM : IsOpIdeal op M)
    (x y : A) :
    hM.quotOp (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (op x y) :=
  rfl

theorem quotOp_add {op₁ op₂ : A →ₗ[R] A →ₗ[R] A} {M : Submodule R A}
    (h₁ : IsOpIdeal op₁ M) (h₂ : IsOpIdeal op₂ M) :
    (h₁.add h₂).quotOp = h₁.quotOp + h₂.quotOp := by
  ext a b
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.add_apply, quotOp_mk,
    Submodule.Quotient.mk_add]

end IsOpIdeal

end BilinearQuotientOp

/-! ### 2. Dendriform ideals (`IsDendriformIdeal` and `DendriformIdeal`) -/

section DendriformIdealSemiring

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- A submodule $M \le A$ is a *dendriform ideal* of $D = (A, \prec, \succ)$ if it is both a
$\prec$-ideal and a $\succ$-ideal. -/
def IsDendriformIdeal (D : DendriformAlgebra R A) (M : Submodule R A) : Prop :=
  IsOpIdeal D.prec M ∧ IsOpIdeal D.succ M

theorem isDendriformIdeal_def (D : DendriformAlgebra R A) (M : Submodule R A) :
    IsDendriformIdeal D M = (IsOpIdeal D.prec M ∧ IsOpIdeal D.succ M) := rfl

theorem isDendriformIdeal_iff_and (D : DendriformAlgebra R A) (M : Submodule R A) :
    IsDendriformIdeal D M ↔ IsOpIdeal D.prec M ∧ IsOpIdeal D.succ M := Iff.rfl

/-- Elementwise characterization of `IsDendriformIdeal`. -/
@[grind =]
theorem isDendriformIdeal_iff (D : DendriformAlgebra R A) (M : Submodule R A) :
    IsDendriformIdeal D M ↔
      (∀ a : A, ∀ m ∈ M, D.prec a m ∈ M) ∧
      (∀ m ∈ M, ∀ a : A, D.prec m a ∈ M) ∧
      (∀ a : A, ∀ m ∈ M, D.succ a m ∈ M) ∧
      (∀ m ∈ M, ∀ a : A, D.succ m a ∈ M) := by
  rw [isDendriformIdeal_def, isOpIdeal_iff, isOpIdeal_iff, and_assoc]

namespace IsDendriformIdeal

theorem isOpIdeal_prec {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) : IsOpIdeal D.prec M := hM.1

theorem isOpIdeal_succ {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) : IsOpIdeal D.succ M := hM.2

theorem prec_mem_left {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) (a : A) {m : A} (hm : m ∈ M) : D.prec a m ∈ M :=
  hM.1.left_mem a hm

theorem prec_mem_right {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) {m : A} (hm : m ∈ M) (a : A) : D.prec m a ∈ M :=
  hM.1.right_mem hm a

theorem succ_mem_left {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) (a : A) {m : A} (hm : m ∈ M) : D.succ a m ∈ M :=
  hM.2.left_mem a hm

theorem succ_mem_right {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) {m : A} (hm : m ∈ M) (a : A) : D.succ m a ∈ M :=
  hM.2.right_mem hm a

/-- Any dendriform ideal of $D$ is an operation ideal for `D.totalMul = D.prec + D.succ`. -/
theorem isOpIdeal_totalMul {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) : IsOpIdeal D.totalMul M := by
  rw [DendriformAlgebra.totalMul_def]; exact hM.1.add hM.2

theorem totalMul_mem_left {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) (a : A) {m : A} (hm : m ∈ M) : D.totalMul a m ∈ M :=
  hM.isOpIdeal_totalMul.left_mem a hm

theorem totalMul_mem_right {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) {m : A} (hm : m ∈ M) (a : A) : D.totalMul m a ∈ M :=
  hM.isOpIdeal_totalMul.right_mem hm a

theorem smul {D : DendriformAlgebra R A} {M : Submodule R A}
    (hM : IsDendriformIdeal D M) (r : R) : IsDendriformIdeal (r • D) M :=
  (isDendriformIdeal_iff (r • D) M).mpr
    ⟨fun a _ hm ↦ by
        rw [DendriformAlgebra.smul_prec_apply]; exact M.smul_mem r (hM.prec_mem_left a hm),
     fun _ hm a ↦ by
        rw [DendriformAlgebra.smul_prec_apply]; exact M.smul_mem r (hM.prec_mem_right hm a),
     fun a _ hm ↦ by
        rw [DendriformAlgebra.smul_succ_apply]; exact M.smul_mem r (hM.succ_mem_left a hm),
     fun _ hm a ↦ by
        rw [DendriformAlgebra.smul_succ_apply]; exact M.smul_mem r (hM.succ_mem_right hm a)⟩

theorem inf {D : DendriformAlgebra R A} {M₁ M₂ : Submodule R A}
    (h₁ : IsDendriformIdeal D M₁) (h₂ : IsDendriformIdeal D M₂) :
    IsDendriformIdeal D (M₁ ⊓ M₂) := ⟨h₁.1.inf h₂.1, h₁.2.inf h₂.2⟩

theorem sup {D : DendriformAlgebra R A} {M₁ M₂ : Submodule R A}
    (h₁ : IsDendriformIdeal D M₁) (h₂ : IsDendriformIdeal D M₂) :
    IsDendriformIdeal D (M₁ ⊔ M₂) := ⟨h₁.1.sup h₂.1, h₁.2.sup h₂.2⟩

theorem comap {B : Type*} [AddCommMonoid B] [Module R B] {D₁ : DendriformAlgebra R A}
    {D₂ : DendriformAlgebra R B} (f : DendriformHom D₁ D₂) {N : Submodule R B}
    (hN : IsDendriformIdeal D₂ N) : IsDendriformIdeal D₁ (N.comap f.toLinearMap) :=
  ⟨hN.1.comap f.map_prec, hN.2.comap f.map_succ⟩

theorem map {B : Type*} [AddCommMonoid B] [Module R B] {D₁ : DendriformAlgebra R A}
    {D₂ : DendriformAlgebra R B} (f : DendriformHom D₁ D₂) (hf : Function.Surjective f)
    {M : Submodule R A} (hM : IsDendriformIdeal D₁ M) :
    IsDendriformIdeal D₂ (M.map f.toLinearMap) := ⟨hM.1.map f.map_prec hf, hM.2.map f.map_succ hf⟩

end IsDendriformIdeal

@[simp, grind =]
theorem isDendriformIdeal_op_iff (D : DendriformAlgebra R A) (M : Submodule R A) :
    IsDendriformIdeal D.op M ↔ IsDendriformIdeal D M := by
  simp only [isDendriformIdeal_iff, DendriformAlgebra.op_prec_apply,
    DendriformAlgebra.op_succ_apply]
  tauto

@[simp]
theorem isDendriformIdeal_zero (M : Submodule R A) :
    IsDendriformIdeal (0 : DendriformAlgebra R A) M := by
  simp only [isDendriformIdeal_iff, DendriformAlgebra.zero_prec_apply,
    DendriformAlgebra.zero_succ_apply, Submodule.zero_mem, implies_true, and_self]

@[simp] theorem isDendriformIdeal_bot (D : DendriformAlgebra R A) :
    IsDendriformIdeal D (⊥ : Submodule R A) := ⟨isOpIdeal_bot D.prec, isOpIdeal_bot D.succ⟩

@[simp] theorem isDendriformIdeal_top (D : DendriformAlgebra R A) :
    IsDendriformIdeal D (⊤ : Submodule R A) := ⟨isOpIdeal_top D.prec, isOpIdeal_top D.succ⟩

theorem isDendriformIdeal_sInf {D : DendriformAlgebra R A} {S : Set (Submodule R A)}
    (hS : ∀ M ∈ S, IsDendriformIdeal D M) : IsDendriformIdeal D (sInf S) :=
  ⟨isOpIdeal_sInf fun M hM ↦ (hS M hM).1, isOpIdeal_sInf fun M hM ↦ (hS M hM).2⟩

theorem isDendriformIdeal_iInf {ι : Sort*} {D : DendriformAlgebra R A} {M : ι → Submodule R A}
    (hM : ∀ i, IsDendriformIdeal D (M i)) : IsDendriformIdeal D (⨅ i, M i) :=
  ⟨isOpIdeal_iInf fun i ↦ (hM i).1, isOpIdeal_iInf fun i ↦ (hM i).2⟩

theorem isDendriformIdeal_sSup {D : DendriformAlgebra R A} {S : Set (Submodule R A)}
    (hS : ∀ M ∈ S, IsDendriformIdeal D M) : IsDendriformIdeal D (sSup S) :=
  ⟨isOpIdeal_sSup fun M hM ↦ (hS M hM).1, isOpIdeal_sSup fun M hM ↦ (hS M hM).2⟩

/-- Bundled dendriform ideal of a dendriform algebra `D : DendriformAlgebra R A`. -/
structure DendriformIdeal (D : DendriformAlgebra R A) extends Submodule R A where
  /-- Closure under left and right `D.prec` and `D.succ` actions. -/
  isDendriformIdeal' : IsDendriformIdeal D toSubmodule

namespace DendriformIdeal

variable {D : DendriformAlgebra R A}

lemma toSubmodule_injective :
    Function.Injective (toSubmodule : DendriformIdeal D → Submodule R A)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance instSetLike : SetLike (DendriformIdeal D) A where
  coe I := I.toSubmodule
  coe_injective _ _ h := toSubmodule_injective (SetLike.coe_injective h)

instance instPartialOrder : PartialOrder (DendriformIdeal D) :=
  .ofSetLike (DendriformIdeal D)

instance instCoeOutSubmodule : CoeOut (DendriformIdeal D) (Submodule R A) where
  coe := toSubmodule

@[ext]
theorem ext {I J : DendriformIdeal D} (h : ∀ x : A, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

@[simp, grind =]
theorem mem_toSubmodule (I : DendriformIdeal D) (x : A) : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

theorem isDendriformIdeal (I : DendriformIdeal D) : IsDendriformIdeal D I.toSubmodule :=
  I.isDendriformIdeal'

/-- Bundles a submodule satisfying `IsDendriformIdeal D M` as a `DendriformIdeal D`. -/
def ofIsDendriformIdeal (M : Submodule R A) (hM : IsDendriformIdeal D M) : DendriformIdeal D :=
  ⟨M, hM⟩

theorem ofIsDendriformIdeal_def (M : Submodule R A) (hM : IsDendriformIdeal D M) :
    ofIsDendriformIdeal M hM = ⟨M, hM⟩ := rfl

@[simp, grind =]
theorem toSubmodule_ofIsDendriformIdeal (M : Submodule R A) (hM : IsDendriformIdeal D M) :
    (ofIsDendriformIdeal M hM).toSubmodule = M := rfl

@[simp, grind =]
theorem mem_ofIsDendriformIdeal (M : Submodule R A) (hM : IsDendriformIdeal D M) (x : A) :
    x ∈ ofIsDendriformIdeal M hM ↔ x ∈ M := Iff.rfl

theorem prec_mem_left (I : DendriformIdeal D) (a : A) {m : A} (hm : m ∈ I) :
    D.prec a m ∈ I := I.isDendriformIdeal.prec_mem_left a hm

theorem prec_mem_right (I : DendriformIdeal D) {m : A} (hm : m ∈ I) (a : A) :
    D.prec m a ∈ I := I.isDendriformIdeal.prec_mem_right hm a

theorem succ_mem_left (I : DendriformIdeal D) (a : A) {m : A} (hm : m ∈ I) :
    D.succ a m ∈ I := I.isDendriformIdeal.succ_mem_left a hm

theorem succ_mem_right (I : DendriformIdeal D) {m : A} (hm : m ∈ I) (a : A) :
    D.succ m a ∈ I := I.isDendriformIdeal.succ_mem_right hm a

instance instBot : Bot (DendriformIdeal D) where
  bot := ofIsDendriformIdeal ⊥ (isDendriformIdeal_bot D)

instance instTop : Top (DendriformIdeal D) where
  top := ofIsDendriformIdeal ⊤ (isDendriformIdeal_top D)

instance instInhabited : Inhabited (DendriformIdeal D) where
  default := ⊥

instance instMin : Min (DendriformIdeal D) where
  min I J := ofIsDendriformIdeal (I.toSubmodule ⊓ J.toSubmodule)
    (I.isDendriformIdeal.inf J.isDendriformIdeal)

instance instMax : Max (DendriformIdeal D) where
  max I J := ofIsDendriformIdeal (I.toSubmodule ⊔ J.toSubmodule)
    (I.isDendriformIdeal.sup J.isDendriformIdeal)

instance instInfSet : InfSet (DendriformIdeal D) where
  sInf S := ofIsDendriformIdeal (sInf (toSubmodule '' S))
    (isDendriformIdeal_sInf fun _ ⟨I, _, hI⟩ ↦ hI ▸ I.isDendriformIdeal)

instance instSupSet : SupSet (DendriformIdeal D) where
  sSup S := ofIsDendriformIdeal (sSup (toSubmodule '' S))
    (isDendriformIdeal_sSup fun _ ⟨I, _, hI⟩ ↦ hI ▸ I.isDendriformIdeal)

@[simp] theorem bot_toSubmodule : ((⊥ : DendriformIdeal D) : Submodule R A) = ⊥ := rfl

@[simp] theorem top_toSubmodule : ((⊤ : DendriformIdeal D) : Submodule R A) = ⊤ := rfl

@[simp] theorem inf_toSubmodule (I J : DendriformIdeal D) :
    ((I ⊓ J : DendriformIdeal D) : Submodule R A) = I.toSubmodule ⊓ J.toSubmodule := rfl

@[simp] theorem sup_toSubmodule (I J : DendriformIdeal D) :
    ((I ⊔ J : DendriformIdeal D) : Submodule R A) = I.toSubmodule ⊔ J.toSubmodule := rfl

theorem sInf_toSubmodule_eq_iInf (S : Set (DendriformIdeal D)) :
    ((sInf S : DendriformIdeal D) : Submodule R A) = ⨅ I ∈ S, I.toSubmodule := by
  change sInf (toSubmodule '' S) = _; rw [sInf_image]

theorem sSup_toSubmodule_eq_iSup (S : Set (DendriformIdeal D)) :
    ((sSup S : DendriformIdeal D) : Submodule R A) = ⨆ I ∈ S, I.toSubmodule := by
  change sSup (toSubmodule '' S) = _; rw [sSup_image]

instance instCompleteLattice : CompleteLattice (DendriformIdeal D) :=
  toSubmodule_injective.completeLattice toSubmodule .rfl .rfl sup_toSubmodule inf_toSubmodule
    sSup_toSubmodule_eq_iSup sInf_toSubmodule_eq_iInf rfl rfl

end DendriformIdeal

end DendriformIdealSemiring

section DendriformIdealGroup

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

namespace IsDendriformIdeal

/-- If $M$ is an ideal for $D.\mathrm{totalMul}$ and for $D.\mathrm{prec}$, then $M$ is a
dendriform ideal of $D$. -/
theorem of_totalMul_of_prec {D : DendriformAlgebra R A} {M : Submodule R A}
    (ht : IsOpIdeal D.totalMul M) (hp : IsOpIdeal D.prec M) : IsDendriformIdeal D M := by
  rw [DendriformAlgebra.totalMul_def] at ht; exact ⟨hp, ht.of_add_left hp⟩

/-- If $M$ is an ideal for $D.\mathrm{totalMul}$ and for $D.\mathrm{succ}$, then $M$ is a
dendriform ideal of $D$. -/
theorem of_totalMul_of_succ {D : DendriformAlgebra R A} {M : Submodule R A}
    (ht : IsOpIdeal D.totalMul M) (hs : IsOpIdeal D.succ M) : IsDendriformIdeal D M := by
  rw [DendriformAlgebra.totalMul_def] at ht; exact ⟨ht.of_add_right hs, hs⟩

end IsDendriformIdeal

end DendriformIdealGroup

/-! ### 3. Associative algebra multiplication and `Ideal A` bridge -/

section AssocIdealBridge

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

@[simp, grind =]
theorem isLeftOpIdeal_mul_iff (M : Submodule R A) :
    IsLeftOpIdeal (LinearMap.mul R A) M ↔ ∀ a : A, ∀ m ∈ M, a * m ∈ M := by
  simp only [isLeftOpIdeal_iff, LinearMap.mul_apply']

@[simp, grind =]
theorem isRightOpIdeal_mul_iff (M : Submodule R A) :
    IsRightOpIdeal (LinearMap.mul R A) M ↔ ∀ m ∈ M, ∀ a : A, m * a ∈ M := by
  simp only [isRightOpIdeal_iff, LinearMap.mul_apply']

@[simp, grind =]
theorem isOpIdeal_mul_iff (M : Submodule R A) :
    IsOpIdeal (LinearMap.mul R A) M ↔
      (∀ a : A, ∀ m ∈ M, a * m ∈ M) ∧ ∀ m ∈ M, ∀ a : A, m * a ∈ M := by
  simp only [isOpIdeal_iff, LinearMap.mul_apply']

namespace IsDendriformIdeal

theorem isOpIdeal_mul {D : DendriformAlgebra R A} (hD : D.totalMul = LinearMap.mul R A)
    {M : Submodule R A} (hM : IsDendriformIdeal D M) : IsOpIdeal (LinearMap.mul R A) M :=
  hD ▸ hM.isOpIdeal_totalMul

theorem mul_mem_left {D : DendriformAlgebra R A} (hD : D.totalMul = LinearMap.mul R A)
    {M : Submodule R A} (hM : IsDendriformIdeal D M) (a : A) {m : A} (hm : m ∈ M) :
    a * m ∈ M := (hM.isOpIdeal_mul hD).left_mem a hm

theorem mul_mem_right {D : DendriformAlgebra R A} (hD : D.totalMul = LinearMap.mul R A)
    {M : Submodule R A} (hM : IsDendriformIdeal D M) {m : A} (hm : m ∈ M) (a : A) :
    m * a ∈ M := (hM.isOpIdeal_mul hD).right_mem hm a

end IsDendriformIdeal

end AssocIdealBridge

section RingIdealBridge

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Promotes a left `LinearMap.mul R A`-ideal submodule $M \le A$ to a left `Ideal A`. -/
def IsLeftOpIdeal.toIdeal {M : Submodule R A}
    (hM : IsLeftOpIdeal (LinearMap.mul R A) M) : Ideal A where
  toAddSubmonoid := M.toAddSubmonoid
  smul_mem' a _ hx := (isLeftOpIdeal_mul_iff M).mp hM a _ hx

theorem IsLeftOpIdeal.toIdeal_def {M : Submodule R A}
    (hM : IsLeftOpIdeal (LinearMap.mul R A) M) :
    hM.toIdeal = ⟨M.toAddSubmonoid, fun {a _} hx ↦ (isLeftOpIdeal_mul_iff M).mp hM a _ hx⟩ :=
  rfl

@[simp, grind =]
theorem IsLeftOpIdeal.mem_toIdeal {M : Submodule R A}
    (hM : IsLeftOpIdeal (LinearMap.mul R A) M) (x : A) : x ∈ hM.toIdeal ↔ x ∈ M := Iff.rfl

@[simp, grind =]
theorem IsLeftOpIdeal.toIdeal_restrictScalars {M : Submodule R A}
    (hM : IsLeftOpIdeal (LinearMap.mul R A) M) : hM.toIdeal.restrictScalars R = M := rfl

theorem IsOpIdeal.isTwoSided_toIdeal {M : Submodule R A}
    (hM : IsOpIdeal (LinearMap.mul R A) M) : hM.1.toIdeal.IsTwoSided :=
  ⟨fun {a} b ha ↦ (isRightOpIdeal_mul_iff M).mp hM.2 a ha b⟩

theorem isLeftOpIdeal_mul_restrictScalars (I : Ideal A) :
    IsLeftOpIdeal (LinearMap.mul R A) (I.restrictScalars R) :=
  (isLeftOpIdeal_mul_iff (I.restrictScalars R)).mpr fun a _ hm ↦ I.mul_mem_left a hm

theorem isOpIdeal_mul_restrictScalars (I : Ideal A) [I.IsTwoSided] :
    IsOpIdeal (LinearMap.mul R A) (I.restrictScalars R) :=
  (isOpIdeal_mul_iff (I.restrictScalars R)).mpr
    ⟨fun a _ hm ↦ I.mul_mem_left a hm, fun _ hm a ↦ I.mul_mem_right a hm⟩

namespace IsDendriformIdeal

/-- When `D.totalMul = LinearMap.mul R A` on an associative $R$-algebra $A$, a dendriform ideal
$M$ induces an `Ideal A`. -/
def toIdeal {D : DendriformAlgebra R A} (hD : D.totalMul = LinearMap.mul R A)
    {M : Submodule R A} (hM : IsDendriformIdeal D M) : Ideal A :=
  (hM.isOpIdeal_mul hD).1.toIdeal

theorem toIdeal_def {D : DendriformAlgebra R A} (hD : D.totalMul = LinearMap.mul R A)
    {M : Submodule R A} (hM : IsDendriformIdeal D M) :
    hM.toIdeal hD = (hM.isOpIdeal_mul hD).1.toIdeal := rfl

@[simp, grind =]
theorem mem_toIdeal {D : DendriformAlgebra R A} (hD : D.totalMul = LinearMap.mul R A)
    {M : Submodule R A} (hM : IsDendriformIdeal D M) (x : A) :
    x ∈ hM.toIdeal hD ↔ x ∈ M := Iff.rfl

@[simp, grind =]
theorem toIdeal_restrictScalars {D : DendriformAlgebra R A} (hD : D.totalMul = LinearMap.mul R A)
    {M : Submodule R A} (hM : IsDendriformIdeal D M) :
    (hM.toIdeal hD).restrictScalars R = M := rfl

theorem isTwoSided_toIdeal {D : DendriformAlgebra R A} (hD : D.totalMul = LinearMap.mul R A)
    {M : Submodule R A} (hM : IsDendriformIdeal D M) :
    (hM.toIdeal hD).IsTwoSided := (hM.isOpIdeal_mul hD).isTwoSided_toIdeal

end IsDendriformIdeal

end RingIdealBridge

section RingIdealCancellation

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- If `D.totalMul = LinearMap.mul R A` and a two-sided ideal $I \le A$ is a `D.prec`-ideal,
then $I$ is a dendriform ideal of $D$. -/
theorem IsDendriformIdeal.of_ideal_of_prec {D : DendriformAlgebra R A}
    (hD : D.totalMul = LinearMap.mul R A) (I : Ideal A) [I.IsTwoSided]
    (hp : IsOpIdeal D.prec (I.restrictScalars R)) :
    IsDendriformIdeal D (I.restrictScalars R) :=
  IsDendriformIdeal.of_totalMul_of_prec (hD.symm ▸ isOpIdeal_mul_restrictScalars (R := R) I) hp

/-- If `D.totalMul = LinearMap.mul R A` and a two-sided ideal $I \le A$ is a `D.succ`-ideal,
then $I$ is a dendriform ideal of $D$. -/
theorem IsDendriformIdeal.of_ideal_of_succ {D : DendriformAlgebra R A}
    (hD : D.totalMul = LinearMap.mul R A) (I : Ideal A) [I.IsTwoSided]
    (hs : IsOpIdeal D.succ (I.restrictScalars R)) :
    IsDendriformIdeal D (I.restrictScalars R) :=
  IsDendriformIdeal.of_totalMul_of_succ (hD.symm ▸ isOpIdeal_mul_restrictScalars (R := R) I) hs

end RingIdealCancellation

end RotaBaxter
