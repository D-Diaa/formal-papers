module

public import PaperLib.RingTheory.Etale.Separable
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension

/-!
# Separable, Quasi-Separable, Weakly Separable, and Weakly Quasi-Separable Ring Extensions

Foundational theory of separable noncommutative ring extensions `ι : B →+* A` (Hirata--Sugano),
quasi-separable, weakly separable, and weakly quasi-separable extensions (Hamaguchi--Nakajima),
Elliger's derivation characterization of separability, the commutative bridge to
`Algebra.IsSeparableAlgebra` and `Derivation`, Yamanaka's Casimir non-zero-divisor criterion,
group-ring extensions `B[G]`, and separation witnesses.

## Main declarations

* `PaperLib.RingExtension.centralizerSubring`, `PaperLib.RingExtension.BimoduleDerivation`,
  `PaperLib.RingExtension.BDerivation`, `PaperLib.RingExtension.bDerivationEquivBimodule`
* `PaperLib.RingExtension.LeftScalar`, `PaperLib.RingExtension.ExtTensor`,
  `PaperLib.RingExtension.extMul`, `PaperLib.RingExtension.IsSeparabilityElement`,
  `PaperLib.RingExtension.IsSeparable`, `PaperLib.RingExtension.IsQuasiSeparable`,
  `PaperLib.RingExtension.IsWeaklySeparable`, `PaperLib.RingExtension.IsWeaklyQuasiSeparable`
* `PaperLib.RingExtension.isSeparable_iff_forall_bimoduleDerivation_isInner`,
  `PaperLib.RingExtension.IsSeparable.isWeaklySeparable`,
  `PaperLib.RingExtension.IsQuasiSeparable.isWeaklyQuasiSeparable`
* `PaperLib.RingExtension.bDerivationEquivDerivation`,
  `PaperLib.RingExtension.extTensorEquivTensorProduct`,
  `PaperLib.RingExtension.isSeparable_algebraMap_iff`,
  `PaperLib.RingExtension.isWeaklySeparable_algebraMap_iff`,
  `PaperLib.RingExtension.isWeaklyQuasiSeparable_algebraMap_iff`,
  `PaperLib.RingExtension.isWeaklySeparable_iff_isWeaklyQuasiSeparable`,
  `PaperLib.RingExtension.isWeaklySeparable_of_casimir_nonZeroDivisor`
* `PaperLib.RingExtension.isSeparable_monoidAlgebra_of_isUnit_card`,
  `PaperLib.RingExtension.centralizerSubring_monoidAlgebra_eq_center`,
  `PaperLib.RingExtension.bDerivation_eq_zero_of_monoidAlgebra_mem_nonZeroDivisors`,
  `PaperLib.RingExtension.isWeaklySeparable_monoidAlgebra_of_mem_nonZeroDivisors`,
  `PaperLib.RingExtension.natCast_mem_nonZeroDivisors_monoidAlgebra_of_mem`,
  `PaperLib.RingExtension.isWeaklySeparable_monoidAlgebra_int_zmodTwo`,
  `PaperLib.RingExtension.not_isSeparable_monoidAlgebra_int_zmodTwo`,
  `PaperLib.RingExtension.not_isWeaklySeparable_polynomial_int`

## Source correspondence

* `def:centralizer-and-relative-derivations`: `PaperLib.RingExtension.centralizerSubring`,
  `PaperLib.RingExtension.BimoduleDerivation`, `PaperLib.RingExtension.BDerivation`,
  `PaperLib.RingExtension.bDerivationEquivBimodule`.
* `def:extension-tensor-and-separability-classes`: `PaperLib.RingExtension.LeftScalar`,
  `PaperLib.RingExtension.ExtTensor`, `PaperLib.RingExtension.extMul`,
  `PaperLib.RingExtension.IsSeparabilityElement`, `PaperLib.RingExtension.IsSeparable`,
  `PaperLib.RingExtension.isSeparable_iff_exists_bimoduleSection`,
  `PaperLib.RingExtension.IsQuasiSeparable`, `PaperLib.RingExtension.IsWeaklySeparable`,
  `PaperLib.RingExtension.IsWeaklyQuasiSeparable`.
* `thm:elliger-derivation-characterization`:
  `PaperLib.RingExtension.IsSeparable.isInner_bimoduleDerivation`,
  `PaperLib.RingExtension.isSeparable_of_forall_bimoduleDerivation_isInner`,
  `PaperLib.RingExtension.isSeparable_iff_forall_bimoduleDerivation_isInner`,
  `PaperLib.RingExtension.IsSeparable.isWeaklySeparable`,
  `PaperLib.RingExtension.IsQuasiSeparable.isWeaklyQuasiSeparable`.
* `prop:commutative-bridge-and-casimir`: `PaperLib.RingExtension.bDerivationEquivDerivation`,
  `PaperLib.RingExtension.extTensorEquivTensorProduct`,
  `PaperLib.RingExtension.isSeparable_algebraMap_iff`,
  `PaperLib.RingExtension.isWeaklySeparable_algebraMap_iff`,
  `PaperLib.RingExtension.isWeaklyQuasiSeparable_algebraMap_iff`,
  `PaperLib.RingExtension.isWeaklySeparable_iff_isWeaklyQuasiSeparable`,
  `PaperLib.RingExtension.isWeaklySeparable_of_casimir_nonZeroDivisor`.
* `thm:group-ring-separability`:
  `PaperLib.RingExtension.isSeparable_monoidAlgebra_of_isUnit_card`,
  `PaperLib.RingExtension.centralizerSubring_monoidAlgebra_eq_center`,
  `PaperLib.RingExtension.bDerivation_eq_zero_of_monoidAlgebra_mem_nonZeroDivisors`,
  `PaperLib.RingExtension.isWeaklySeparable_monoidAlgebra_of_mem_nonZeroDivisors`,
  `PaperLib.RingExtension.natCast_mem_nonZeroDivisors_monoidAlgebra_of_mem`,
  `PaperLib.RingExtension.isWeaklySeparable_monoidAlgebra_of_card_mem_nonZeroDivisors`.
* `prop:separability-separation-witnesses`: `PaperLib.RingExtension.isSeparable_id`,
  `PaperLib.RingExtension.isQuasiSeparable_id`,
  `PaperLib.RingExtension.isSeparable_monoidAlgebra_rat_zmodTwo`,
  `PaperLib.RingExtension.isWeaklySeparable_monoidAlgebra_int_zmodTwo`,
  `PaperLib.RingExtension.not_isSeparable_monoidAlgebra_int_zmodTwo`,
  `PaperLib.RingExtension.not_isWeaklySeparable_polynomial_int`,
  `PaperLib.RingExtension.not_isWeaklyQuasiSeparable_polynomial_int`,
  `PaperLib.RingExtension.not_isSeparable_polynomial_int`,
  `PaperLib.RingExtension.not_isQuasiSeparable_polynomial_int`,
  `PaperLib.RingExtension.nontrivial_and_isWeaklySeparable_and_not_isSeparable_int_zmodTwo`.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace PaperLib.RingExtension

universe u v w

/-! ### 1. Centralizer Subring and Relative Derivations -/

section Centralizer

variable {B : Type v} {A : Type u} [Ring B] [Ring A]

/-- The centralizer subring `V_A(B) = {a ∈ A | ∀ b ∈ B, a * ι b = ι b * a}` of `ι : B →+* A`. -/
def centralizerSubring (ι : B →+* A) : Subring A where
  carrier := {a : A | ∀ b : B, a * ι b = ι b * a}
  mul_mem' {a c} ha hc b := by rw [mul_assoc, hc b, ← mul_assoc, ha b, mul_assoc]
  one_mem' b := by rw [one_mul, mul_one]
  add_mem' {a c} ha hc b := by rw [add_mul, mul_add, ha b, hc b]
  zero_mem' b := by rw [zero_mul, mul_zero]
  neg_mem' {a} ha b := by rw [neg_mul, mul_neg, ha b]

@[grind =]
theorem mem_centralizerSubring_iff (ι : B →+* A) {a : A} :
    a ∈ centralizerSubring ι ↔ ∀ b : B, a * ι b = ι b * a := Iff.rfl

/-- The center of `A` is contained in `V_A(B)` for any extension `ι : B →+* A`. -/
theorem center_le_centralizerSubring (ι : B →+* A) :
    Subring.center A ≤ centralizerSubring ι :=
  fun _ ha b ↦ (Subring.mem_center_iff.mp ha (ι b)).symm

end Centralizer

/-- For a commutative ring `A`, the centralizer subring of any `ι : B →+* A` is all of `A`. -/
@[simp]
theorem centralizerSubring_eq_top {B : Type v} {A : Type u} [Ring B] [CommRing A]
    (ι : B →+* A) : centralizerSubring ι = ⊤ :=
  eq_top_iff.mpr fun a _ b ↦ mul_comm a (ι b)

section BimoduleDerivation

variable {B : Type v} {A : Type u} [Ring B] [Ring A]

/-- A `B`-relative derivation from `A` into an `(A, A)`-bimodule `M` along `ι : B →+* A`: an
additive map `D : A →+ M` with `D (x * y) = op y • D x + x • D y` and `D (ι b) = 0`. -/
structure BimoduleDerivation (ι : B →+* A) (M : Type w)
    [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    extends A →+ M where
  /-- Leibniz rule: `D (x * y) = MulOpposite.op y • D x + x • D y`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = op y • toFun x + x • toFun y
  /-- Vanishing on the image of the base ring homomorphism `ι`. -/
  map_base' : ∀ b : B, toFun (ι b) = 0

namespace BimoduleDerivation

variable {ι : B →+* A} {M : Type w} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

instance : FunLike (BimoduleDerivation ι M) A M where
  coe D := D.toAddMonoidHom
  coe_injective := by rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h; congr; exact DFunLike.coe_injective h

instance : AddMonoidHomClass (BimoduleDerivation ι M) A M where
  map_add D := D.toAddMonoidHom.map_add'
  map_zero D := D.toAddMonoidHom.map_zero'

@[ext]
theorem ext {D₁ D₂ : BimoduleDerivation ι M} (h : ∀ a : A, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

protected theorem map_zero (D : BimoduleDerivation ι M) : D 0 = 0 := _root_.map_zero D

protected theorem map_add (D : BimoduleDerivation ι M) (x y : A) : D (x + y) = D x + D y :=
  _root_.map_add D x y

protected theorem map_neg (D : BimoduleDerivation ι M) (x : A) : D (-x) = -D x := _root_.map_neg D x

protected theorem map_sub (D : BimoduleDerivation ι M) (x y : A) : D (x - y) = D x - D y :=
  _root_.map_sub D x y

@[simp] theorem map_mul (D : BimoduleDerivation ι M) (x y : A) :
    D (x * y) = op y • D x + x • D y := D.map_mul' x y

@[simp] theorem map_base (D : BimoduleDerivation ι M) (b : B) : D (ι b) = 0 := D.map_base' b

@[simp] theorem map_one (D : BimoduleDerivation ι M) : D 1 = 0 := by simpa using D.map_base 1

/-- Left `B`-linearity of a `B`-relative bimodule derivation. -/
theorem map_base_mul (D : BimoduleDerivation ι M) (b : B) (x : A) : D (ι b * x) = ι b • D x := by
  simp

/-- Right `B`-linearity of a `B`-relative bimodule derivation. -/
theorem map_mul_base (D : BimoduleDerivation ι M) (x : A) (b : B) :
    D (x * ι b) = op (ι b) • D x := by simp

instance : Zero (BimoduleDerivation ι M) := ⟨⟨0, fun _ _ ↦ by simp, fun _ ↦ rfl⟩⟩

instance : Add (BimoduleDerivation ι M) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toAddMonoidHom + D₂.toAddMonoidHom, fun x y ↦ by
    change D₁ (x * y) + D₂ (x * y) = op y • (D₁ x + D₂ x) + x • (D₁ y + D₂ y)
    rw [D₁.map_mul, D₂.map_mul, smul_add, smul_add]; abel,
    fun b ↦ by change D₁ (ι b) + D₂ (ι b) = 0; rw [D₁.map_base, D₂.map_base, add_zero]⟩⟩

instance : Neg (BimoduleDerivation ι M) :=
  ⟨fun D ↦ ⟨-D.toAddMonoidHom, fun x y ↦ by
    change -(D (x * y)) = op y • (-D x) + x • (-D y); rw [D.map_mul, smul_neg, smul_neg, neg_add],
    fun b ↦ by change -(D (ι b)) = 0; rw [D.map_base, neg_zero]⟩⟩

instance : Sub (BimoduleDerivation ι M) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toAddMonoidHom - D₂.toAddMonoidHom, fun x y ↦ by
    change D₁ (x * y) - D₂ (x * y) = op y • (D₁ x - D₂ x) + x • (D₁ y - D₂ y)
    rw [D₁.map_mul, D₂.map_mul, smul_sub, smul_sub]; abel,
    fun b ↦ by change D₁ (ι b) - D₂ (ι b) = 0; rw [D₁.map_base, D₂.map_base, sub_self]⟩⟩

instance : SMul ℕ (BimoduleDerivation ι M) :=
  ⟨fun n D ↦ ⟨n • D.toAddMonoidHom, fun x y ↦ by
    change n • D (x * y) = op y • (n • D x) + x • (n • D y)
    rw [D.map_mul, smul_add, smul_comm n (op y), smul_comm n x],
    fun b ↦ by change n • D (ι b) = 0; rw [D.map_base, smul_zero]⟩⟩

instance : SMul ℤ (BimoduleDerivation ι M) :=
  ⟨fun z D ↦ ⟨z • D.toAddMonoidHom, fun x y ↦ by
    change z • D (x * y) = op y • (z • D x) + x • (z • D y)
    rw [D.map_mul, smul_add, smul_comm z (op y), smul_comm z x],
    fun b ↦ by change z • D (ι b) = 0; rw [D.map_base, smul_zero]⟩⟩

@[simp] theorem zero_apply (a : A) : (0 : BimoduleDerivation ι M) a = 0 := by rfl

@[simp] theorem add_apply (D₁ D₂ : BimoduleDerivation ι M) (a : A) :
    (D₁ + D₂) a = D₁ a + D₂ a := by rfl

@[simp] theorem neg_apply (D : BimoduleDerivation ι M) (a : A) : (-D) a = -D a := by rfl

@[simp] theorem sub_apply (D₁ D₂ : BimoduleDerivation ι M) (a : A) :
    (D₁ - D₂) a = D₁ a - D₂ a := by rfl

instance : AddCommGroup (BimoduleDerivation ι M) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable (ι) in
/-- The inner `B`-relative bimodule derivation `a ↦ op a • m - a • m` for `B`-central `m : M`. -/
def inner (m : M) (hm : ∀ b : B, ι b • m = op (ι b) • m) : BimoduleDerivation ι M where
  toFun a := op a • m - a • m
  map_zero' := by simp
  map_add' x y := by rw [op_add, add_smul, add_smul]; abel
  map_mul' x y := by rw [op_mul, mul_smul, mul_smul, smul_sub, smul_sub, smul_comm x (op y) m]; abel
  map_base' b := by rw [hm b, sub_self]

@[simp]
theorem inner_apply (m : M) (hm : ∀ b : B, ι b • m = op (ι b) • m) (a : A) :
    inner ι m hm a = op a • m - a • m := by rfl

/-- A `B`-relative bimodule derivation `D` is *inner* if `∃ m : M, ∀ a, D a = op a • m - a • m`. -/
def IsInner (D : BimoduleDerivation ι M) : Prop :=
  ∃ m : M, ∀ a : A, D a = op a • m - a • m

theorem isInner_def (D : BimoduleDerivation ι M) :
    D.IsInner = ∃ m : M, ∀ a : A, D a = op a • m - a • m := by rfl

@[grind =]
theorem isInner_iff (D : BimoduleDerivation ι M) :
    D.IsInner ↔ ∃ m : M, ∀ a : A, D a = op a • m - a • m := Iff.rfl

/-- An inner bimodule derivation equals `inner ι m hm` for some `B`-central `m : M`. -/
theorem isInner_iff_eq_inner (D : BimoduleDerivation ι M) :
    D.IsInner ↔ ∃ (m : M) (hm : ∀ b : B, ι b • m = op (ι b) • m), D = inner ι m hm := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, _, hD⟩ ↦ ⟨m, fun a ↦ by simp [hD]⟩⟩
  exact ⟨m, fun b ↦ (sub_eq_zero.mp (by rw [← hm (ι b), D.map_base])).symm, ext hm⟩

/-- A `B`-relative bimodule derivation `D` is *central* if `op x • D a = x • D a` for all
`a, x : A`. -/
def IsCentral (D : BimoduleDerivation ι M) : Prop :=
  ∀ a x : A, op x • D a = x • D a

theorem isCentral_def (D : BimoduleDerivation ι M) :
    D.IsCentral = ∀ a x : A, op x • D a = x • D a := by rfl

@[grind =]
theorem isCentral_iff (D : BimoduleDerivation ι M) :
    D.IsCentral ↔ ∀ a x : A, op x • D a = x • D a := Iff.rfl

end BimoduleDerivation

end BimoduleDerivation

section BDerivation

variable {B : Type v} {A : Type u} [Ring B] [Ring A]

/-- A `B`-relative derivation `A → A` along `ι : B →+* A`: an additive map `D : A →+ A` with
`D (x * y) = D x * y + x * D y` and `D (ι b) = 0` for all `b : B`. -/
structure BDerivation (ι : B →+* A) extends A →+ A where
  /-- Leibniz rule: `D (x * y) = D x * y + x * D y`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * y + x * toFun y
  /-- Vanishing on the image of the base ring homomorphism `ι`. -/
  map_base' : ∀ b : B, toFun (ι b) = 0

namespace BDerivation

variable {ι : B →+* A}

instance : FunLike (BDerivation ι) A A where
  coe D := D.toAddMonoidHom
  coe_injective := by rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h; congr; exact DFunLike.coe_injective h

instance : AddMonoidHomClass (BDerivation ι) A A where
  map_add D := D.toAddMonoidHom.map_add'
  map_zero D := D.toAddMonoidHom.map_zero'

@[ext]
theorem ext {D₁ D₂ : BDerivation ι} (h : ∀ a : A, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

protected theorem map_zero (D : BDerivation ι) : D 0 = 0 := _root_.map_zero D

protected theorem map_add (D : BDerivation ι) (x y : A) : D (x + y) = D x + D y :=
  _root_.map_add D x y

protected theorem map_neg (D : BDerivation ι) (x : A) : D (-x) = -D x := _root_.map_neg D x

protected theorem map_sub (D : BDerivation ι) (x y : A) : D (x - y) = D x - D y :=
  _root_.map_sub D x y

@[simp] theorem map_mul (D : BDerivation ι) (x y : A) : D (x * y) = D x * y + x * D y :=
  D.map_mul' x y

@[simp] theorem map_base (D : BDerivation ι) (b : B) : D (ι b) = 0 := D.map_base' b

@[simp] theorem map_one (D : BDerivation ι) : D 1 = 0 := by simpa using D.map_base 1

@[simp] theorem map_natCast (D : BDerivation ι) (n : ℕ) : D (n : A) = 0 := by
  simpa using D.map_base (n : B)

@[simp] theorem map_intCast (D : BDerivation ι) (z : ℤ) : D (z : A) = 0 := by
  simpa using D.map_base (z : B)

/-- Left `B`-linearity of a `B`-relative derivation `A → A`. -/
theorem map_base_mul (D : BDerivation ι) (b : B) (x : A) : D (ι b * x) = ι b * D x := by simp

/-- Right `B`-linearity of a `B`-relative derivation `A → A`. -/
theorem map_mul_base (D : BDerivation ι) (x : A) (b : B) : D (x * ι b) = D x * ι b := by simp

/-- Noncommutative power rule for a `B`-relative derivation `A → A`. -/
theorem map_pow (D : BDerivation ι) (a : A) (n : ℕ) :
    D (a ^ n) = ∑ k ∈ Finset.range n, a ^ k * D a * a ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.map_mul, ih, Finset.sum_mul, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : n - 1 - k + 1 = n - k := by have := Finset.mem_range.mp hk; omega
      simp only [Nat.add_sub_cancel, mul_assoc, ← pow_succ, hsub]
    · simp

instance : Zero (BDerivation ι) := ⟨⟨0, fun _ _ ↦ by simp, fun _ ↦ rfl⟩⟩

instance : Add (BDerivation ι) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toAddMonoidHom + D₂.toAddMonoidHom, fun x y ↦ by
    change D₁ (x * y) + D₂ (x * y) = (D₁ x + D₂ x) * y + x * (D₁ y + D₂ y)
    rw [D₁.map_mul, D₂.map_mul, add_mul, mul_add]; abel,
    fun b ↦ by change D₁ (ι b) + D₂ (ι b) = 0; rw [D₁.map_base, D₂.map_base, add_zero]⟩⟩

instance : Neg (BDerivation ι) :=
  ⟨fun D ↦ ⟨-D.toAddMonoidHom, fun x y ↦ by
    change -(D (x * y)) = (-D x) * y + x * (-D y); rw [D.map_mul, neg_mul, mul_neg, neg_add],
    fun b ↦ by change -(D (ι b)) = 0; rw [D.map_base, neg_zero]⟩⟩

instance : Sub (BDerivation ι) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toAddMonoidHom - D₂.toAddMonoidHom, fun x y ↦ by
    change D₁ (x * y) - D₂ (x * y) = (D₁ x - D₂ x) * y + x * (D₁ y - D₂ y)
    rw [D₁.map_mul, D₂.map_mul, sub_mul, mul_sub]; abel,
    fun b ↦ by change D₁ (ι b) - D₂ (ι b) = 0; rw [D₁.map_base, D₂.map_base, sub_self]⟩⟩

instance : SMul ℕ (BDerivation ι) :=
  ⟨fun n D ↦ ⟨n • D.toAddMonoidHom, fun x y ↦ by
    change n • D (x * y) = (n • D x) * y + x * (n • D y)
    rw [D.map_mul, nsmul_add, smul_mul_assoc, mul_smul_comm],
    fun b ↦ by change n • D (ι b) = 0; rw [D.map_base, smul_zero]⟩⟩

instance : SMul ℤ (BDerivation ι) :=
  ⟨fun z D ↦ ⟨z • D.toAddMonoidHom, fun x y ↦ by
    change z • D (x * y) = (z • D x) * y + x * (z • D y)
    rw [D.map_mul, zsmul_add, smul_mul_assoc, mul_smul_comm],
    fun b ↦ by change z • D (ι b) = 0; rw [D.map_base, smul_zero]⟩⟩

@[simp] theorem zero_apply (a : A) : (0 : BDerivation ι) a = 0 := by rfl

@[simp] theorem add_apply (D₁ D₂ : BDerivation ι) (a : A) : (D₁ + D₂) a = D₁ a + D₂ a := by rfl

@[simp] theorem neg_apply (D : BDerivation ι) (a : A) : (-D) a = -D a := by rfl

@[simp] theorem sub_apply (D₁ D₂ : BDerivation ι) (a : A) : (D₁ - D₂) a = D₁ a - D₂ a := by rfl

instance : AddCommGroup (BDerivation ι) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable (ι) in
/-- The inner `B`-relative derivation `a ↦ v * a - a * v` induced by `v ∈ V_A(B)`. -/
def inner (v : centralizerSubring ι) : BDerivation ι where
  toFun a := (v : A) * a - a * (v : A)
  map_zero' := by simp
  map_add' x y := by rw [mul_add, add_mul]; abel
  map_mul' x y := by rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]; abel
  map_base' b := by rw [v.2 b, sub_self]

@[simp]
theorem inner_apply (v : centralizerSubring ι) (a : A) :
    inner ι v a = (v : A) * a - a * (v : A) := by rfl

/-- A `B`-relative derivation `D` is *inner* if `D = inner ι v` for some `v ∈ V_A(B)`. -/
def IsInner (D : BDerivation ι) : Prop :=
  ∃ v : centralizerSubring ι, D = inner ι v

theorem isInner_def (D : BDerivation ι) :
    D.IsInner = ∃ v : centralizerSubring ι, D = inner ι v := by rfl

/-- `D : BDerivation ι` is inner iff `∃ v : A, ∀ a, D a = v * a - a * v` (`v` automatically
belongs to `V_A(B)`). -/
theorem isInner_iff_exists (D : BDerivation ι) :
    D.IsInner ↔ ∃ v : A, ∀ a : A, D a = v * a - a * v := by
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun a ↦ by simp [hv]⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  exact ⟨⟨v, fun b ↦ sub_eq_zero.mp (by rw [← hv (ι b), D.map_base])⟩, ext hv⟩

/-- A `B`-relative derivation `D` is *central* if every `D a` lies in `Subring.center A`. -/
def IsCentral (D : BDerivation ι) : Prop :=
  ∀ a : A, D a ∈ Subring.center A

theorem isCentral_def (D : BDerivation ι) :
    D.IsCentral = ∀ a : A, D a ∈ Subring.center A := by rfl

@[grind =]
theorem isCentral_iff (D : BDerivation ι) :
    D.IsCentral ↔ ∀ a x : A, D a * x = x * D a := by
  simp only [IsCentral, Subring.mem_center_iff]
  exact ⟨fun h a x ↦ (h a x).symm, fun h a x ↦ (h a x).symm⟩

end BDerivation

/-- Canonical additive equivalence identifying `BDerivation ι` with `BimoduleDerivation ι A`. -/
def bDerivationEquivBimodule (ι : B →+* A) : BDerivation ι ≃+ BimoduleDerivation ι A where
  toFun D := ⟨D.toAddMonoidHom, fun x y ↦ D.map_mul x y, D.map_base⟩
  invFun D := ⟨D.toAddMonoidHom, fun x y ↦ D.map_mul x y, D.map_base⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem bDerivationEquivBimodule_apply (ι : B →+* A) (D : BDerivation ι) (a : A) :
    bDerivationEquivBimodule ι D a = D a := by rfl

@[simp] theorem bDerivationEquivBimodule_symm_apply (ι : B →+* A) (D : BimoduleDerivation ι A)
    (a : A) : (bDerivationEquivBimodule ι).symm D a = D a := by rfl

/-- `bDerivationEquivBimodule` preserves and reflects innerness. -/
theorem bDerivationEquivBimodule_isInner_iff (ι : B →+* A) (D : BDerivation ι) :
    (bDerivationEquivBimodule ι D).IsInner ↔ D.IsInner := by
  rw [BimoduleDerivation.isInner_iff, BDerivation.isInner_iff_exists]; rfl

/-- `bDerivationEquivBimodule` preserves and reflects centrality. -/
theorem bDerivationEquivBimodule_isCentral_iff (ι : B →+* A) (D : BDerivation ι) :
    (bDerivationEquivBimodule ι D).IsCentral ↔ D.IsCentral := by
  rw [BimoduleDerivation.isCentral_iff, BDerivation.isCentral_iff]; rfl

end BDerivation

/-! ### 2. Balanced Tensor Product, Separability Classes, and Elliger's Theorem -/

section ExtTensor

variable {B : Type v} {A : Type u} [Ring B] [Ring A]

/-- One-field wrapper around `A` carrying the left `B`-module structure via `ι : B →+* A` and
the right `A`-module structure by multiplication, avoiding typeclass diamonds when `B = A`. -/
@[ext]
structure LeftScalar (_ι : B →+* A) : Type u where
  /-- Underlying element of `A`. -/
  val : A

namespace LeftScalar

variable (ι : B →+* A)

instance : Zero (LeftScalar ι) := ⟨⟨0⟩⟩

instance : Add (LeftScalar ι) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (LeftScalar ι) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (LeftScalar ι) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : SMul ℕ (LeftScalar ι) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (LeftScalar ι) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance : AddCommGroup (LeftScalar ι) :=
  Function.Injective.addCommGroup LeftScalar.val (fun _ _ h ↦ LeftScalar.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module B (LeftScalar ι) where
  smul b x := ⟨ι b * x.val⟩
  one_smul x := by ext; change ι 1 * x.val = x.val; rw [map_one, one_mul]
  mul_smul b₁ b₂ x := by
    ext; change ι (b₁ * b₂) * x.val = ι b₁ * (ι b₂ * x.val); rw [map_mul, mul_assoc]
  smul_zero b := by ext; exact mul_zero (ι b)
  smul_add b x y := by ext; exact mul_add (ι b) x.val y.val
  add_smul b₁ b₂ x := by
    ext; change ι (b₁ + b₂) * x.val = ι b₁ * x.val + ι b₂ * x.val; rw [map_add, add_mul]
  zero_smul x := by ext; change ι 0 * x.val = 0; rw [map_zero, zero_mul]

instance : Module Aᵐᵒᵖ (LeftScalar ι) where
  smul a x := ⟨x.val * unop a⟩
  one_smul x := by ext; exact mul_one x.val
  mul_smul a₁ a₂ x := by
    ext
    change x.val * (unop a₂ * unop a₁) = (x.val * unop a₂) * unop a₁
    exact (mul_assoc _ _ _).symm
  smul_zero a := by ext; exact zero_mul (unop a)
  smul_add a x y := by ext; exact add_mul x.val y.val (unop a)
  add_smul a₁ a₂ x := by
    ext; change x.val * (unop a₁ + unop a₂) = x.val * unop a₁ + x.val * unop a₂; exact mul_add _ _ _
  zero_smul x := by ext; exact mul_zero x.val

instance : SMulCommClass B Aᵐᵒᵖ (LeftScalar ι) where
  smul_comm b a x := by
    ext; change ι b * (x.val * unop a) = (ι b * x.val) * unop a; exact (mul_assoc _ _ _).symm

end LeftScalar

/-- The balanced tensor product `A ⊗_B A` of a noncommutative ring extension `ι : B →+* A`,
constructed via `TauCeti.BalancedTensorProduct` without typeclass diamonds. -/
abbrev ExtTensor (ι : B →+* A) : Type u :=
  TauCeti.BalancedTensorProduct ℤ B (TauCeti.BalancedExtension.Scalars ι) (LeftScalar ι)

namespace ExtTensor

variable (ι : B →+* A)

instance : Module A (ExtTensor ι) :=
  TauCeti.BalancedTensorProduct.leftModule
    (k := ℤ) (A := B) (M := TauCeti.BalancedExtension.Scalars ι) (N := LeftScalar ι) A

instance : Module Aᵐᵒᵖ (ExtTensor ι) :=
  TauCeti.BalancedTensorProduct.rightModule
    (k := ℤ) (A := B) (M := TauCeti.BalancedExtension.Scalars ι) (N := LeftScalar ι) Aᵐᵒᵖ

instance : SMulCommClass A Aᵐᵒᵖ (ExtTensor ι) :=
  TauCeti.BalancedTensorProduct.outerSMulCommClass
    (k := ℤ) (A := B) (M := TauCeti.BalancedExtension.Scalars ι) (N := LeftScalar ι) A Aᵐᵒᵖ

/-- Pure tensor `a ⊗_B b` in `ExtTensor ι`. -/
def tmul (a b : A) : ExtTensor ι :=
  TauCeti.BalancedTensorProduct.tmul ℤ B (TauCeti.BalancedExtension.Scalars.of ι a) ⟨b⟩

theorem tmul_def (a b : A) :
    tmul ι a b =
      TauCeti.BalancedTensorProduct.tmul ℤ B (TauCeti.BalancedExtension.Scalars.of ι a) ⟨b⟩ := by
  rfl

@[simp]
theorem zero_tmul (b : A) : tmul ι 0 b = 0 := by
  rw [tmul_def, map_zero, TauCeti.BalancedTensorProduct.zero_tmul]

@[simp]
theorem tmul_zero (a : A) : tmul ι a 0 = 0 :=
  TauCeti.BalancedTensorProduct.tmul_zero ℤ B (TauCeti.BalancedExtension.Scalars.of ι a)

/-- Additivity of `ExtTensor.tmul` in the first factor. -/
theorem add_tmul (a₁ a₂ b : A) : tmul ι (a₁ + a₂) b = tmul ι a₁ b + tmul ι a₂ b := by
  rw [tmul_def, _root_.map_add, TauCeti.BalancedTensorProduct.add_tmul, tmul_def, tmul_def]

/-- Additivity of `ExtTensor.tmul` in the second factor. -/
theorem tmul_add (a b₁ b₂ : A) : tmul ι a (b₁ + b₂) = tmul ι a b₁ + tmul ι a b₂ :=
  TauCeti.BalancedTensorProduct.tmul_add ℤ B
    (TauCeti.BalancedExtension.Scalars.of ι a) (⟨b₁⟩ : LeftScalar ι) ⟨b₂⟩

/-- Balancing relation `(a * ι c) ⊗_B b = a ⊗_B (ι c * b)` in `ExtTensor ι`. -/
theorem tmul_mul_base (a b : A) (c : B) : tmul ι (a * ι c) b = tmul ι a (ι c * b) := by
  rw [tmul_def, tmul_def, ← TauCeti.BalancedExtension.Scalars.op_smul_of]
  exact TauCeti.BalancedTensorProduct.balance ℤ B c
    (TauCeti.BalancedExtension.Scalars.of ι a) (⟨b⟩ : LeftScalar ι)

@[simp]
theorem smul_tmul (x a b : A) : x • tmul ι a b = tmul ι (x * a) b := by
  rw [tmul_def, tmul_def, ← TauCeti.BalancedExtension.Scalars.smul_of]
  exact TauCeti.BalancedTensorProduct.smul_tmul_left
    (k := ℤ) (A := B) (M := TauCeti.BalancedExtension.Scalars ι) (N := LeftScalar ι)
    A x (TauCeti.BalancedExtension.Scalars.of ι a) ⟨b⟩

@[simp]
theorem op_smul_tmul (x a b : A) : op x • tmul ι a b = tmul ι a (b * x) :=
  TauCeti.BalancedTensorProduct.smul_tmul_right
    (k := ℤ) (A := B) (M := TauCeti.BalancedExtension.Scalars ι) (N := LeftScalar ι)
    Aᵐᵒᵖ (op x) (TauCeti.BalancedExtension.Scalars.of ι a) ⟨b⟩

/-- Induction principle on `ExtTensor ι` by pure tensors and addition. -/
@[elab_as_elim]
theorem induction_on {P : ExtTensor ι → Prop} (z : ExtTensor ι)
    (tmul : ∀ a b : A, P (tmul ι a b)) (add : ∀ x y, P x → P y → P (x + y)) : P z :=
  TauCeti.BalancedTensorProduct.induction_on ℤ B z
    (fun a b ↦ by
      obtain ⟨a, rfl⟩ := (TauCeti.BalancedExtension.Scalars.of ι).surjective a
      exact tmul a b.val)
    add

/-- Universal property of `ExtTensor ι`: lift a `B`-balanced biadditive map `A →+ A →+ P` to a
`ℤ`-linear map `ExtTensor ι →ₗ[ℤ] P`. -/
def lift {P : Type*} [AddCommGroup P] (f : A →+ A →+ P)
    (hf : ∀ (a b : A) (c : B), f (a * ι c) b = f a (ι c * b)) : ExtTensor ι →ₗ[ℤ] P :=
  TauCeti.BalancedTensorProduct.lift
    (LinearMap.mk₂ ℤ
      (fun (a : TauCeti.BalancedExtension.Scalars ι) (b : LeftScalar ι) ↦
        f ((TauCeti.BalancedExtension.Scalars.of ι).symm a) b.val)
      (fun _ _ _ ↦ by rw [_root_.map_add, _root_.map_add, AddMonoidHom.add_apply])
      (fun _ _ _ ↦ by rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply])
      (fun a b₁ b₂ ↦ _root_.map_add (f ((TauCeti.BalancedExtension.Scalars.of ι).symm a))
        b₁.val b₂.val)
      (fun z a b ↦ map_zsmul (f ((TauCeti.BalancedExtension.Scalars.of ι).symm a)) z b.val))
    (fun c a b ↦ by
      obtain ⟨a, rfl⟩ := (TauCeti.BalancedExtension.Scalars.of ι).surjective a
      simp only [LinearMap.mk₂_apply, TauCeti.BalancedExtension.Scalars.op_smul_of,
        AddEquiv.symm_apply_apply]
      exact hf a b.val c)

@[simp]
theorem lift_tmul {P : Type*} [AddCommGroup P] (f : A →+ A →+ P)
    (hf : ∀ (a b : A) (c : B), f (a * ι c) b = f a (ι c * b)) (a b : A) :
    lift ι f hf (tmul ι a b) = f a b :=
  (TauCeti.BalancedTensorProduct.lift_tmul _ _
    (TauCeti.BalancedExtension.Scalars.of ι a) (⟨b⟩ : LeftScalar ι)).trans (by simp)

/-- Two `ℤ`-linear maps out of `ExtTensor ι` agree if they agree on all pure tensors. -/
@[ext]
theorem hom_ext {P : Type*} [AddCommGroup P] {f g : ExtTensor ι →ₗ[ℤ] P}
    (h : ∀ a b : A, f (tmul ι a b) = g (tmul ι a b)) : f = g :=
  TauCeti.BalancedTensorProduct.hom_ext fun a b ↦ by
    obtain ⟨a, rfl⟩ := (TauCeti.BalancedExtension.Scalars.of ι).surjective a
    exact h a b.val

end ExtTensor

/-- The multiplication map `A ⊗_B A → A` sending `a ⊗_B b` to `a * b`. -/
def extMul (ι : B →+* A) : ExtTensor ι →ₗ[ℤ] A :=
  ExtTensor.lift ι (AddMonoidHom.mul (R := A)) (fun a b c ↦ mul_assoc a (ι c) b)

@[simp] theorem extMul_tmul (ι : B →+* A) (a b : A) : extMul ι (ExtTensor.tmul ι a b) = a * b :=
  ExtTensor.lift_tmul ι _ _ a b

@[simp]
theorem extMul_smul (ι : B →+* A) (a : A) (z : ExtTensor ι) :
    extMul ι (a • z) = a * extMul ι z := by
  induction z using ExtTensor.induction_on with
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, mul_add, hx, hy]

@[simp]
theorem extMul_op_smul (ι : B →+* A) (a : A) (z : ExtTensor ι) :
    extMul ι (op a • z) = extMul ι z * a := by
  induction z using ExtTensor.induction_on with
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, add_mul, hx, hy]

/-- The multiplication map `extMul ι : ExtTensor ι →ₗ[ℤ] A` is surjective. -/
theorem extMul_surjective (ι : B →+* A) : Function.Surjective (extMul ι) :=
  fun a ↦ ⟨ExtTensor.tmul ι a 1, by simp⟩

/-- `e ∈ A ⊗_B A` is a *separability element* for `ι : B →+* A` if `extMul ι e = 1` and
`a • e = op a • e` for all `a : A`. -/
def IsSeparabilityElement (ι : B →+* A) (e : ExtTensor ι) : Prop :=
  extMul ι e = 1 ∧ ∀ a : A, a • e = op a • e

theorem isSeparabilityElement_def (ι : B →+* A) (e : ExtTensor ι) :
    IsSeparabilityElement ι e = (extMul ι e = 1 ∧ ∀ a : A, a • e = op a • e) := by rfl

@[grind =]
theorem isSeparabilityElement_iff (ι : B →+* A) (e : ExtTensor ι) :
    IsSeparabilityElement ι e ↔ extMul ι e = 1 ∧ ∀ a : A, a • e = op a • e := Iff.rfl

/-- A ring extension `ι : B →+* A` is *separable* (Hirata--Sugano) if `A ⊗_B A` admits a
separability element. -/
def IsSeparable (ι : B →+* A) : Prop :=
  ∃ e : ExtTensor ι, IsSeparabilityElement ι e

theorem isSeparable_def (ι : B →+* A) :
    IsSeparable ι = ∃ e : ExtTensor ι, IsSeparabilityElement ι e := by rfl

@[grind =]
theorem isSeparable_iff (ι : B →+* A) :
    IsSeparable ι ↔ ∃ e : ExtTensor ι, IsSeparabilityElement ι e := Iff.rfl

/-- A ring extension `ι : B →+* A` is separable iff `extMul ι` admits an `(A, A)`-bimodule
section. -/
theorem isSeparable_iff_exists_bimoduleSection (ι : B →+* A) :
    IsSeparable ι ↔
      ∃ s : A →+ ExtTensor ι,
        (∀ a x : A, s (a * x) = a • s x) ∧
        (∀ a x : A, s (x * a) = op a • s x) ∧
        ∀ x : A, extMul ι (s x) = x := by
  refine ⟨fun ⟨e, hmul, hcomm⟩ ↦ ?_, fun ⟨s, hleft, hright, hsec⟩ ↦ ?_⟩
  · refine ⟨⟨⟨fun x ↦ x • e, zero_smul A e⟩, fun x y ↦ add_smul x y e⟩,
      fun a x ↦ mul_smul a x e, fun a x ↦ ?_, fun x ↦ ?_⟩
    · change (x * a) • e = op a • (x • e); rw [mul_smul, hcomm a, smul_comm]
    · change extMul ι (x • e) = x; rw [extMul_smul, hmul, mul_one]
  · exact ⟨s 1, hsec 1, fun a ↦ by rw [← hleft a 1, mul_one, ← hright a 1, one_mul]⟩

/-- A ring extension `ι : B →+* A` is *quasi-separable* if every central `B`-relative derivation
from `A` into any `(A, A)`-bimodule vanishes. -/
def IsQuasiSeparable (ι : B →+* A) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (D : BimoduleDerivation ι M), D.IsCentral → D = 0

theorem isQuasiSeparable_def (ι : B →+* A) :
    IsQuasiSeparable ι =
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
        (D : BimoduleDerivation ι M), D.IsCentral → D = 0 := by rfl

theorem isQuasiSeparable_iff (ι : B →+* A) :
    IsQuasiSeparable ι ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
        (D : BimoduleDerivation ι M), D.IsCentral → D = 0 := Iff.rfl

/-- A ring extension `ι : B →+* A` is *weakly separable* (Hamaguchi--Nakajima) if every
`B`-relative derivation `A → A` is inner. -/
def IsWeaklySeparable (ι : B →+* A) : Prop :=
  ∀ D : BDerivation ι, D.IsInner

theorem isWeaklySeparable_def (ι : B →+* A) :
    IsWeaklySeparable ι = ∀ D : BDerivation ι, D.IsInner := by rfl

theorem isWeaklySeparable_iff (ι : B →+* A) :
    IsWeaklySeparable ι ↔ ∀ D : BDerivation ι, D.IsInner := Iff.rfl

/-- A ring extension `ι : B →+* A` is *weakly quasi-separable* (Hamaguchi--Nakajima) if every
central `B`-relative derivation `A → A` is zero. -/
def IsWeaklyQuasiSeparable (ι : B →+* A) : Prop :=
  ∀ D : BDerivation ι, D.IsCentral → D = 0

theorem isWeaklyQuasiSeparable_def (ι : B →+* A) :
    IsWeaklyQuasiSeparable ι = ∀ D : BDerivation ι, D.IsCentral → D = 0 := by rfl

theorem isWeaklyQuasiSeparable_iff (ι : B →+* A) :
    IsWeaklyQuasiSeparable ι ↔ ∀ D : BDerivation ι, D.IsCentral → D = 0 := Iff.rfl

/-- **Elliger's theorem (forward direction, universe-polymorphic)**: for a separable ring
extension `ι : B →+* A`, every `B`-relative derivation into any `(A, A)`-bimodule `M` is inner. -/
theorem IsSeparable.isInner_bimoduleDerivation {M : Type w}
    [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    {ι : B →+* A} (hsep : IsSeparable ι) (D : BimoduleDerivation ι M) : D.IsInner := by
  obtain ⟨e, hmul, hcomm⟩ := hsep
  let f : A →+ A →+ M :=
    { toFun := fun x ↦
        { toFun := fun y ↦ x • D y
          map_zero' := by rw [D.map_zero, smul_zero]
          map_add' := fun y₁ y₂ ↦ by rw [D.map_add, smul_add] }
      map_zero' := by ext y; exact zero_smul A (D y)
      map_add' := fun x₁ x₂ ↦ by ext y; exact add_smul x₁ x₂ (D y) }
  let Φ : ExtTensor ι →ₗ[ℤ] M := ExtTensor.lift ι f fun a b c ↦ by
    change (a * ι c) • D b = a • D (ι c * b); rw [D.map_base_mul, mul_smul]
  have hΦ_left (a : A) (z : ExtTensor ι) : Φ (a • z) = a • Φ z := by
    induction z using ExtTensor.induction_on with
    | tmul x y => simp only [ExtTensor.smul_tmul, Φ, ExtTensor.lift_tmul]; exact mul_smul a x (D y)
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  have hΦ_right (a : A) (z : ExtTensor ι) : Φ (op a • z) = op a • Φ z + extMul ι z • D a := by
    induction z using ExtTensor.induction_on with
    | tmul x y =>
      simp only [ExtTensor.op_smul_tmul, Φ, ExtTensor.lift_tmul, extMul_tmul]
      change x • D (y * a) = op a • (x • D y) + (x * y) • D a
      rw [D.map_mul, smul_add, smul_comm x (op a) (D y), mul_smul]
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, smul_add, map_add, add_smul, hx, hy]; abel
  refine ⟨-Φ e, fun a ↦ ?_⟩
  have hrel : a • Φ e = op a • Φ e + D a := by
    calc a • Φ e = Φ (a • e) := (hΦ_left a e).symm
      _ = Φ (op a • e) := congrArg Φ (hcomm a)
      _ = op a • Φ e + extMul ι e • D a := hΦ_right a e
      _ = op a • Φ e + D a := by rw [hmul, one_smul]
  rw [smul_neg, smul_neg]
  calc D a = a • Φ e - op a • Φ e := eq_sub_of_add_eq' hrel.symm
    _ = -(op a • Φ e) - -(a • Φ e) := by abel

/-- Every separable ring extension is weakly separable. -/
theorem IsSeparable.isWeaklySeparable {ι : B →+* A} (hsep : IsSeparable ι) :
    IsWeaklySeparable ι := fun D ↦
  (bDerivationEquivBimodule_isInner_iff ι D).mp
    (hsep.isInner_bimoduleDerivation (bDerivationEquivBimodule ι D))

/-- **Elliger's theorem (converse)**: if every `B`-relative derivation into every `(A, A)`-bimodule
in the same universe as `A` is inner, then `ι : B →+* A` is separable. -/
theorem isSeparable_of_forall_bimoduleDerivation_isInner {ι : B →+* A}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
      (D : BimoduleDerivation ι M), D.IsInner) : IsSeparable ι := by
  let K : Submodule ℤ (ExtTensor ι) := LinearMap.ker (extMul ι)
  let _ : Module A K :=
    { smul := fun a x ↦
        ⟨a • x.1, by rw [LinearMap.mem_ker, extMul_smul, LinearMap.mem_ker.mp x.2, mul_zero]⟩
      one_smul := fun x ↦ Subtype.ext (one_smul A x.1)
      mul_smul := fun a b x ↦ Subtype.ext (mul_smul a b x.1)
      smul_zero := fun a ↦ Subtype.ext (smul_zero a)
      smul_add := fun a x y ↦ Subtype.ext (smul_add a x.1 y.1)
      add_smul := fun a b x ↦ Subtype.ext (add_smul a b x.1)
      zero_smul := fun x ↦ Subtype.ext (zero_smul A x.1) }
  let _ : Module Aᵐᵒᵖ K :=
    { smul := fun a x ↦
        ⟨a • x.1, by
          induction a using MulOpposite.rec'
          rw [LinearMap.mem_ker, extMul_op_smul, LinearMap.mem_ker.mp x.2, zero_mul]⟩
      one_smul := fun x ↦ Subtype.ext (one_smul Aᵐᵒᵖ x.1)
      mul_smul := fun a b x ↦ Subtype.ext (mul_smul a b x.1)
      smul_zero := fun a ↦ Subtype.ext (smul_zero a)
      smul_add := fun a x y ↦ Subtype.ext (smul_add a x.1 y.1)
      add_smul := fun a b x ↦ Subtype.ext (add_smul a b x.1)
      zero_smul := fun x ↦ Subtype.ext (zero_smul Aᵐᵒᵖ x.1) }
  have _ : SMulCommClass A Aᵐᵒᵖ K := ⟨fun a b x ↦ Subtype.ext (smul_comm a b x.1)⟩
  let d : BimoduleDerivation ι K :=
    { toFun := fun a ↦
        ⟨ExtTensor.tmul ι a 1 - ExtTensor.tmul ι 1 a, by
          rw [LinearMap.mem_ker, map_sub, extMul_tmul, extMul_tmul, mul_one, one_mul, sub_self]⟩
      map_zero' := Subtype.ext (by change ExtTensor.tmul ι 0 1 - ExtTensor.tmul ι 1 0 = 0; simp)
      map_add' := fun x y ↦ Subtype.ext (by
        change ExtTensor.tmul ι (x + y) 1 - ExtTensor.tmul ι 1 (x + y) =
          (ExtTensor.tmul ι x 1 - ExtTensor.tmul ι 1 x) +
            (ExtTensor.tmul ι y 1 - ExtTensor.tmul ι 1 y)
        rw [ExtTensor.add_tmul, ExtTensor.tmul_add]; abel)
      map_mul' := fun x y ↦ Subtype.ext (by
        change ExtTensor.tmul ι (x * y) 1 - ExtTensor.tmul ι 1 (x * y) =
          op y • (ExtTensor.tmul ι x 1 - ExtTensor.tmul ι 1 x) +
            x • (ExtTensor.tmul ι y 1 - ExtTensor.tmul ι 1 y)
        rw [smul_sub, smul_sub, ExtTensor.op_smul_tmul, ExtTensor.op_smul_tmul,
          ExtTensor.smul_tmul, ExtTensor.smul_tmul, one_mul, mul_one]; abel)
      map_base' := fun b ↦ Subtype.ext (by
        change ExtTensor.tmul ι (ι b) 1 - ExtTensor.tmul ι 1 (ι b) = 0
        have hbal : ExtTensor.tmul ι (ι b) 1 = ExtTensor.tmul ι 1 (ι b) := by
          simpa using ExtTensor.tmul_mul_base ι 1 1 b
        rw [hbal, sub_self]) }
  obtain ⟨ω, hω⟩ := h K d
  refine ⟨ExtTensor.tmul ι 1 1 + ω.1, ?_, fun a ↦ ?_⟩
  · rw [map_add, extMul_tmul, one_mul, LinearMap.mem_ker.mp ω.2, add_zero]
  · have hval : ExtTensor.tmul ι a 1 - ExtTensor.tmul ι 1 a = op a • ω.1 - a • ω.1 :=
      congrArg Subtype.val (hω a)
    rw [smul_add, smul_add, ExtTensor.smul_tmul, ExtTensor.op_smul_tmul, mul_one, one_mul]
    exact eq_of_sub_eq_zero (by
      calc ExtTensor.tmul ι a 1 + a • ω.1 - (ExtTensor.tmul ι 1 a + op a • ω.1)
            = (ExtTensor.tmul ι a 1 - ExtTensor.tmul ι 1 a) - (op a • ω.1 - a • ω.1) := by abel
        _ = 0 := sub_eq_zero.mpr hval)

/-- **Elliger's theorem**: a ring extension `ι : B →+* A` is separable if and only if every
`B`-relative derivation from `A` into every `(A, A)`-bimodule is inner. -/
theorem isSeparable_iff_forall_bimoduleDerivation_isInner (ι : B →+* A) :
    IsSeparable ι ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
        (D : BimoduleDerivation ι M), D.IsInner :=
  ⟨fun hsep _ _ _ _ _ D ↦ hsep.isInner_bimoduleDerivation D,
    isSeparable_of_forall_bimoduleDerivation_isInner⟩

/-- Every quasi-separable ring extension is weakly quasi-separable. -/
theorem IsQuasiSeparable.isWeaklyQuasiSeparable {ι : B →+* A} (hq : IsQuasiSeparable ι) :
    IsWeaklyQuasiSeparable ι := fun D hD ↦ by
  have hzero : bDerivationEquivBimodule ι D = 0 :=
    hq A (bDerivationEquivBimodule ι D) ((bDerivationEquivBimodule_isCentral_iff ι D).mpr hD)
  exact (bDerivationEquivBimodule ι).injective (by simpa using hzero)

end ExtTensor

/-! ### 3. Commutative Bridge and Casimir Criterion -/

section CommRingTarget

variable {B : Type v} {A : Type u} [Ring B] [CommRing A]

/-- For a commutative target ring `A` (with arbitrary base ring `B`), weak separability and weak
quasi-separability coincide. -/
theorem isWeaklySeparable_iff_isWeaklyQuasiSeparable (ι : B →+* A) :
    IsWeaklySeparable ι ↔ IsWeaklyQuasiSeparable ι := by
  have hinner (D : BDerivation ι) : D.IsInner ↔ D = 0 := by
    rw [BDerivation.isInner_iff_exists]
    refine ⟨fun ⟨v, hv⟩ ↦ BDerivation.ext fun a ↦ ?_, fun h ↦ ⟨0, fun a ↦ by simp [h]⟩⟩
    rw [hv a, mul_comm v a, sub_self, BDerivation.zero_apply]
  have hcentral (D : BDerivation ι) : D.IsCentral :=
    (BDerivation.isCentral_iff D).mpr fun a x ↦ mul_comm (D a) x
  exact ⟨fun h D _ ↦ (hinner D).mp (h D), fun h D ↦ (hinner D).mpr (h D (hcentral D))⟩

end CommRingTarget

section CommutativeBridge

variable {B : Type v} {A : Type u} [CommRing B] [CommRing A] [Algebra B A]

/-- Canonical additive equivalence identifying `BDerivation (algebraMap B A)` with Mathlib's
commutative `Derivation B A A`. -/
def bDerivationEquivDerivation : BDerivation (algebraMap B A) ≃+ Derivation B A A where
  toFun D :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun b a ↦ by simp only [Algebra.smul_def, RingHom.id_apply, D.map_base_mul]
      map_one_eq_zero' := D.map_one
      leibniz' := fun x y ↦ by
        change D (x * y) = x • D y + y • D x
        rw [D.map_mul, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (D x) y] }
  invFun D :=
    { toFun := D
      map_zero' := D.map_zero
      map_add' := D.map_add
      map_mul' := fun x y ↦ by simp only [D.leibniz, smul_eq_mul]; rw [add_comm, mul_comm y (D x)]
      map_base' := D.map_algebraMap }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem bDerivationEquivDerivation_apply (D : BDerivation (algebraMap B A)) (a : A) :
    bDerivationEquivDerivation D a = D a := by rfl

@[simp] theorem bDerivationEquivDerivation_symm_apply (D : Derivation B A A) (a : A) :
    bDerivationEquivDerivation.symm D a = D a := by rfl

/-- Canonical `ℤ`-linear equivalence identifying `ExtTensor (algebraMap B A)` with `A ⊗[B] A`. -/
noncomputable def extTensorEquivTensorProduct :
    ExtTensor (algebraMap B A) ≃ₗ[ℤ] (A ⊗[B] A) := by
  let toFun : ExtTensor (algebraMap B A) →ₗ[ℤ] (A ⊗[B] A) :=
    ExtTensor.lift (algebraMap B A)
      { toFun := fun a ↦ ⟨⟨fun b ↦ a ⊗ₜ[B] b, TensorProduct.tmul_zero A a⟩,
          TensorProduct.tmul_add a⟩
        map_zero' := by ext b; exact TensorProduct.zero_tmul A b
        map_add' := fun a₁ a₂ ↦ by ext b; exact TensorProduct.add_tmul a₁ a₂ b }
      fun a b c ↦ by
        change (a * algebraMap B A c) ⊗ₜ[B] b = a ⊗ₜ[B] (algebraMap B A c * b)
        rw [mul_comm a (algebraMap B A c), ← Algebra.smul_def, ← Algebra.smul_def,
          TensorProduct.smul_tmul]
  let invAdd : (A ⊗[B] A) →+ ExtTensor (algebraMap B A) :=
    TensorProduct.liftAddHom
      { toFun := fun a ↦ ⟨⟨fun b ↦ ExtTensor.tmul (algebraMap B A) a b,
          ExtTensor.tmul_zero (algebraMap B A) a⟩, ExtTensor.tmul_add (algebraMap B A) a⟩
        map_zero' := by ext b; exact ExtTensor.zero_tmul (algebraMap B A) b
        map_add' := fun a₁ a₂ ↦ by ext b; exact ExtTensor.add_tmul (algebraMap B A) a₁ a₂ b }
      fun c a b ↦ by
        change ExtTensor.tmul (algebraMap B A) (c • a) b =
          ExtTensor.tmul (algebraMap B A) a (c • b)
        rw [Algebra.smul_def, Algebra.smul_def, mul_comm (algebraMap B A c) a,
          ExtTensor.tmul_mul_base]
  refine LinearEquiv.ofLinearMap toFun invAdd.toIntLinearMap ?_ ?_
  · ext z
    induction z using TensorProduct.inductionOn with
    | tmul a b => change toFun (invAdd (a ⊗ₜ[B] b)) = a ⊗ₜ[B] b; simp [invAdd, toFun]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · apply ExtTensor.hom_ext; intro a b
    change invAdd (toFun (ExtTensor.tmul (algebraMap B A) a b)) =
      ExtTensor.tmul (algebraMap B A) a b
    simp [toFun, invAdd]

@[simp]
theorem extTensorEquivTensorProduct_tmul (a b : A) :
    extTensorEquivTensorProduct (ExtTensor.tmul (algebraMap B A) a b) = a ⊗ₜ[B] b := by
  simp [extTensorEquivTensorProduct]

@[simp]
theorem extTensorEquivTensorProduct_symm_tmul (a b : A) :
    (extTensorEquivTensorProduct (B := B) (A := A)).symm (a ⊗ₜ[B] b) =
      ExtTensor.tmul (algebraMap B A) a b := by
  apply extTensorEquivTensorProduct.injective; simp

@[simp]
theorem lmul'_extTensorEquivTensorProduct (z : ExtTensor (algebraMap B A)) :
    Algebra.TensorProduct.lmul' B (extTensorEquivTensorProduct z) =
      extMul (algebraMap B A) z := by
  induction z using ExtTensor.induction_on with
  | tmul a b => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

@[simp]
theorem extMul_extTensorEquivTensorProduct_symm (z : A ⊗[B] A) :
    extMul (algebraMap B A) (extTensorEquivTensorProduct.symm z) =
      Algebra.TensorProduct.lmul' B z := by
  rw [← lmul'_extTensorEquivTensorProduct, LinearEquiv.apply_symm_apply]

@[simp]
theorem extTensorEquivTensorProduct_smul (a : A) (z : ExtTensor (algebraMap B A)) :
    extTensorEquivTensorProduct (a • z) =
      (a ⊗ₜ[B] (1 : A)) * extTensorEquivTensorProduct z := by
  induction z using ExtTensor.induction_on with
  | tmul x y => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, mul_add, hx, hy]

@[simp]
theorem extTensorEquivTensorProduct_op_smul (a : A) (z : ExtTensor (algebraMap B A)) :
    extTensorEquivTensorProduct (op a • z) =
      ((1 : A) ⊗ₜ[B] a) * extTensorEquivTensorProduct z := by
  induction z using ExtTensor.induction_on with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => rw [smul_add, map_add, map_add, mul_add, hx, hy]

/-- For a commutative `B`-algebra `A`, `PaperLib.RingExtension.IsSeparable (algebraMap B A)`
coincides with `Algebra.IsSeparableAlgebra B A`. -/
theorem isSeparable_algebraMap_iff :
    IsSeparable (algebraMap B A) ↔ Algebra.IsSeparableAlgebra B A := by
  rw [isSeparable_iff, Algebra.isSeparableAlgebra_iff]
  refine ⟨fun ⟨e, hmul, hcomm⟩ ↦ ⟨extTensorEquivTensorProduct e,
      (Algebra.isSeparabilityIdempotent_iff _ _).mpr ⟨?_, fun a ↦ ?_⟩⟩,
    fun ⟨e, he⟩ ↦ ?_⟩
  · rw [lmul'_extTensorEquivTensorProduct, hmul]
  · rw [← extTensorEquivTensorProduct_smul, ← extTensorEquivTensorProduct_op_smul, hcomm a]
  · obtain ⟨hmul, hcomm⟩ := (Algebra.isSeparabilityIdempotent_iff B e).mp he
    refine ⟨extTensorEquivTensorProduct.symm e, ?_, fun a ↦ ?_⟩
    · rw [extMul_extTensorEquivTensorProduct_symm, hmul]
    · apply extTensorEquivTensorProduct.injective; simp [hcomm a]

/-- For a commutative `B`-algebra `A`, `algebraMap B A` is weakly separable iff every
`B`-derivation `A → A` vanishes. -/
theorem isWeaklySeparable_algebraMap_iff :
    IsWeaklySeparable (algebraMap B A) ↔ ∀ D : Derivation B A A, D = 0 := by
  refine ⟨fun h D ↦ ?_, fun h D ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (BDerivation.isInner_iff_exists _).mp (h (bDerivationEquivDerivation.symm D))
    ext a
    have ha := hv a
    simp only [bDerivationEquivDerivation_symm_apply, mul_comm v a, sub_self] at ha
    exact ha
  · refine (BDerivation.isInner_iff_exists D).mpr ⟨0, fun a ↦ ?_⟩
    simpa using congrArg (fun f : Derivation B A A ↦ f a) (h (bDerivationEquivDerivation D))

/-- For a commutative `B`-algebra `A`, `algebraMap B A` is weakly quasi-separable iff every
`B`-derivation `A → A` vanishes. -/
theorem isWeaklyQuasiSeparable_algebraMap_iff :
    IsWeaklyQuasiSeparable (algebraMap B A) ↔ ∀ D : Derivation B A A, D = 0 :=
  (isWeaklySeparable_iff_isWeaklyQuasiSeparable (algebraMap B A)).symm.trans
    isWeaklySeparable_algebraMap_iff

/-- **Casimir non-zero-divisor criterion** (Yamanaka): if `e : A ⊗[B] A` satisfies
`(a ⊗ₜ 1) * e = (1 ⊗ₜ a) * e` for all `a : A` and `lmul' B e ∈ nonZeroDivisors A`, then
`algebraMap B A` is weakly separable. -/
theorem isWeaklySeparable_of_casimir_nonZeroDivisor (e : A ⊗[B] A)
    (hcomm : ∀ a : A, (a ⊗ₜ[B] (1 : A)) * e = ((1 : A) ⊗ₜ[B] a) * e)
    (hreg : Algebra.TensorProduct.lmul' B e ∈ nonZeroDivisors A) :
    IsWeaklySeparable (algebraMap B A) := by
  rw [isWeaklySeparable_algebraMap_iff]
  intro D
  let Φ : A ⊗[B] A →ₗ[B] A :=
    TensorProduct.lift (LinearMap.mk₂ B (fun x y : A ↦ x * D y)
      (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ smul_mul_assoc _ _ _)
      (fun _ _ _ ↦ by rw [D.map_add, mul_add]) (fun _ _ _ ↦ by rw [D.map_smul, mul_smul_comm]))
  have hleft (a : A) (z : A ⊗[B] A) : Φ ((a ⊗ₜ[B] (1 : A)) * z) = a * Φ z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Φ, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, mul_assoc]
    | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
  have hright (a : A) (z : A ⊗[B] A) :
      Φ (((1 : A) ⊗ₜ[B] a) * z) = a * Φ z + Algebra.TensorProduct.lmul' B z * D a := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Φ, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, Algebra.TensorProduct.lmul'_apply_tmul, D.leibniz, smul_eq_mul]
      ring
    | add x y hx hy =>
      rw [mul_add, map_add, map_add, mul_add, map_add, add_mul, hx, hy]; ring
  ext a
  have heq : a * Φ e = a * Φ e + Algebra.TensorProduct.lmul' B e * D a :=
    (hleft a e).symm.trans ((congrArg Φ (hcomm a)).trans (hright a e))
  have hmul0 : Algebra.TensorProduct.lmul' B e * D a = 0 :=
    add_left_cancel (a := a * Φ e) (heq.symm.trans (add_zero _).symm)
  exact (mem_nonZeroDivisors_iff.mp hreg).1 (D a) hmul0

end CommutativeBridge

/-! ### 4. Group Rings -/

section GroupRings

private theorem monoidAlgebra_induction {B G : Type*} [Semiring B]
    {P : MonoidAlgebra B G → Prop} (α : MonoidAlgebra B G) (h0 : P 0)
    (hsingle : ∀ g b, P (MonoidAlgebra.single g b))
    (hadd : ∀ x y, P x → P y → P (x + y)) : P α := by
  simpa only [MonoidAlgebra.ofCoeff_coeff] using
    Finsupp.induction_linear (motive := fun f ↦ P (MonoidAlgebra.ofCoeff f)) α.coeff
      (by simpa using h0) (fun f₁ f₂ h₁ h₂ ↦ by simpa using hadd _ _ h₁ h₂)
      (fun g b ↦ by simpa using hsingle g b)

/-- **Maschke--Hirata--Sugano separability for group rings**: for any ring `B` and finite group
`G`, if `|G|` is a unit in `B`, then `B →+* B[G]` is separable. -/
theorem isSeparable_monoidAlgebra_of_isUnit_card {B : Type v} {G : Type u}
    [Ring B] [Group G] [Fintype G] (hu : IsUnit ((Fintype.card G : ℕ) : B)) :
    IsSeparable (MonoidAlgebra.singleOneRingHom : B →+* MonoidAlgebra B G) := by
  obtain ⟨u, hu_eq⟩ := hu
  have hu_inv_comm (b : B) : b * ((u⁻¹ : Bˣ) : B) = ((u⁻¹ : Bˣ) : B) * b := by
    apply u.isUnit.mul_left_cancel
    calc (u : B) * (b * ((u⁻¹ : Bˣ) : B))
        = ((u : B) * b) * ((u⁻¹ : Bˣ) : B) := (mul_assoc _ _ _).symm
      _ = (b * (u : B)) * ((u⁻¹ : Bˣ) : B) := by rw [hu_eq, Nat.cast_comm]
      _ = b := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (u : B) * (((u⁻¹ : Bˣ) : B) * b) := by rw [← mul_assoc, Units.mul_inv, one_mul]
  let e : ExtTensor (MonoidAlgebra.singleOneRingHom : B →+* MonoidAlgebra B G) :=
    ∑ g : G, ExtTensor.tmul MonoidAlgebra.singleOneRingHom
      (MonoidAlgebra.single g ((u⁻¹ : Bˣ) : B)) (MonoidAlgebra.single g⁻¹ 1)
  refine ⟨e, ?_, fun α ↦ ?_⟩
  · simp only [e, map_sum, extMul_tmul, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : ((Fintype.card G : ℕ) : MonoidAlgebra B G) =
        MonoidAlgebra.single 1 ((Fintype.card G : ℕ) : B) :=
      (map_natCast (MonoidAlgebra.singleOneRingHom : B →+* MonoidAlgebra B G) _).symm
    rw [hcard, MonoidAlgebra.single_mul_single, one_mul, ← hu_eq, Units.mul_inv,
      MonoidAlgebra.one_def]
  · induction α using monoidAlgebra_induction with
    | h0 => simp
    | hsingle h b =>
      simp only [e, Finset.smul_sum, ExtTensor.smul_tmul, ExtTensor.op_smul_tmul,
        MonoidAlgebra.single_mul_single, one_mul]
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
      have hsplit : MonoidAlgebra.single (h * g) (b * ((u⁻¹ : Bˣ) : B)) =
          MonoidAlgebra.single (h * g) ((u⁻¹ : Bˣ) : B) * MonoidAlgebra.singleOneRingHom b := by
        change MonoidAlgebra.single (h * g) (b * ((u⁻¹ : Bˣ) : B)) =
          MonoidAlgebra.single (h * g) ((u⁻¹ : Bˣ) : B) * MonoidAlgebra.single 1 b
        rw [MonoidAlgebra.single_mul_single, mul_one, hu_inv_comm]
      rw [hsplit, ExtTensor.tmul_mul_base]
      congr 1
      change MonoidAlgebra.single 1 b * MonoidAlgebra.single g⁻¹ 1 =
        MonoidAlgebra.single ((h * g)⁻¹ * h) b
      simp [MonoidAlgebra.single_mul_single]
    | hadd x y hx hy => rw [add_smul, op_add, add_smul, hx, hy]

/-- For an arbitrary ring `B` and commutative group `G`, the centralizer of `B` in `B[G]`
coincides with the center of `B[G]`. -/
theorem centralizerSubring_monoidAlgebra_eq_center {B : Type v} {G : Type u}
    [Ring B] [CommGroup G] :
    centralizerSubring (MonoidAlgebra.singleOneRingHom : B →+* MonoidAlgebra B G) =
      Subring.center (MonoidAlgebra B G) := by
  refine le_antisymm (fun x hx ↦ Subring.mem_center_iff.mpr fun y ↦ ?_)
    (center_le_centralizerSubring _)
  have hcoeff (g : G) (b : B) : x.coeff g * b = b * x.coeff g := by
    have h1 := congrArg (fun f : MonoidAlgebra B G ↦ f.coeff g) (hx b)
    simpa [MonoidAlgebra.singleOneRingHom, MonoidAlgebra.coeff_mul_single_one,
      MonoidAlgebra.coeff_single_one_mul] using h1
  induction y using monoidAlgebra_induction with
  | h0 => simp
  | hsingle h b =>
    ext k
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      mul_comm k h⁻¹]
    exact (hcoeff (h⁻¹ * k) b).symm
  | hadd y₁ y₂ hy₁ hy₂ => rw [add_mul, mul_add, hy₁, hy₂]

/-- If `(n : B)` is a non-zero-divisor in `B`, then `(n : B[G])` is a non-zero-divisor in
`B[G]`. -/
theorem natCast_mem_nonZeroDivisors_monoidAlgebra_of_mem {B : Type v} {G : Type u}
    [Ring B] [Monoid G] {n : ℕ} (hn : (n : B) ∈ nonZeroDivisors B) :
    ((n : ℕ) : MonoidAlgebra B G) ∈ nonZeroDivisors (MonoidAlgebra B G) := by
  have hcast : ((n : ℕ) : MonoidAlgebra B G) = MonoidAlgebra.single 1 (n : B) :=
    (map_natCast (MonoidAlgebra.singleOneRingHom : B →+* MonoidAlgebra B G) n).symm
  rw [mem_nonZeroDivisors_iff] at hn ⊢
  refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · ext g
    have hg := congrArg (fun f : MonoidAlgebra B G ↦ f.coeff g) hα
    rw [hcast, MonoidAlgebra.coeff_single_one_mul] at hg
    exact hn.1 (α.coeff g) (by simpa using hg)
  · ext g
    have hg := congrArg (fun f : MonoidAlgebra B G ↦ f.coeff g) hα
    rw [hcast, MonoidAlgebra.coeff_mul_single_one] at hg
    exact hn.2 (α.coeff g) (by simpa using hg)

/-- **Yamanaka vanishing theorem for abelian group rings**: for any ring `B` and finite
commutative group `G`, if `|G|` is a non-zero-divisor in `B[G]`, then every `B`-relative
derivation `B[G] → B[G]` is identically zero. -/
theorem bDerivation_eq_zero_of_monoidAlgebra_mem_nonZeroDivisors {B : Type v} {G : Type u}
    [Ring B] [CommGroup G] [Fintype G]
    (hreg : ((Fintype.card G : ℕ) : MonoidAlgebra B G) ∈ nonZeroDivisors (MonoidAlgebra B G))
    (D : BDerivation (MonoidAlgebra.singleOneRingHom : B →+* MonoidAlgebra B G)) : D = 0 := by
  have hD_center (g : G) : D (MonoidAlgebra.single g 1) ∈ Subring.center (MonoidAlgebra B G) := by
    rw [← centralizerSubring_monoidAlgebra_eq_center]
    intro b
    have hcomm : MonoidAlgebra.single g 1 * MonoidAlgebra.singleOneRingHom b =
        MonoidAlgebra.singleOneRingHom b * MonoidAlgebra.single g 1 := by
      change MonoidAlgebra.single g 1 * MonoidAlgebra.single 1 b =
        MonoidAlgebra.single 1 b * MonoidAlgebra.single g 1
      simp [MonoidAlgebra.single_mul_single]
    have hD := congrArg D hcomm
    rw [D.map_mul_base, D.map_base_mul] at hD
    exact hD
  have hsingle_center (g : G) :
      MonoidAlgebra.single g (1 : B) ∈ Subring.center (MonoidAlgebra B G) :=
    Subring.mem_center_iff.mpr fun y ↦
      (MonoidAlgebra.single_commute (fun _ ↦ Commute.all _ _) (fun _ ↦ Commute.one_left _) y).symm
  let v : MonoidAlgebra B G := ∑ g : G, MonoidAlgebra.single g 1 * D (MonoidAlgebra.single g⁻¹ 1)
  have hv_center : v ∈ Subring.center (MonoidAlgebra B G) :=
    Subring.sum_mem _ fun g _ ↦ Subring.mul_mem _ (hsingle_center g) (hD_center g⁻¹)
  have hD_single (h : G) : D (MonoidAlgebra.single h 1) = 0 := by
    have hstep (g : G) :
        MonoidAlgebra.single h 1 *
          (MonoidAlgebra.single (h⁻¹ * g) 1 * D (MonoidAlgebra.single (h⁻¹ * g)⁻¹ 1)) =
        MonoidAlgebra.single g 1 * D (MonoidAlgebra.single g⁻¹ 1) * MonoidAlgebra.single h 1 +
          D (MonoidAlgebra.single h 1) := by
      have hprod : MonoidAlgebra.single (h⁻¹ * g)⁻¹ (1 : B) =
          MonoidAlgebra.single g⁻¹ 1 * MonoidAlgebra.single h 1 := by
        simp [MonoidAlgebra.single_mul_single, mul_comm]
      rw [hprod, D.map_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      simp only [MonoidAlgebra.single_mul_single, mul_one, mul_inv_cancel_left]
      rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
        ← MonoidAlgebra.one_def, one_mul]
    have hident : MonoidAlgebra.single h 1 * v =
        v * MonoidAlgebra.single h 1 +
          ((Fintype.card G : ℕ) : MonoidAlgebra B G) * D (MonoidAlgebra.single h 1) := by
      calc MonoidAlgebra.single h 1 * v
            = MonoidAlgebra.single h 1 *
                ∑ g : G, MonoidAlgebra.single (h⁻¹ * g) 1 *
                  D (MonoidAlgebra.single (h⁻¹ * g)⁻¹ 1) := by
              congr 1; exact (Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun _ ↦ rfl).symm
        _ = ∑ g : G, MonoidAlgebra.single h 1 *
              (MonoidAlgebra.single (h⁻¹ * g) 1 * D (MonoidAlgebra.single (h⁻¹ * g)⁻¹ 1)) :=
            Finset.mul_sum _ _ _
        _ = ∑ g : G, (MonoidAlgebra.single g 1 * D (MonoidAlgebra.single g⁻¹ 1) *
              MonoidAlgebra.single h 1 + D (MonoidAlgebra.single h 1)) :=
            Finset.sum_congr rfl fun g _ ↦ hstep g
        _ = v * MonoidAlgebra.single h 1 +
              ((Fintype.card G : ℕ) : MonoidAlgebra B G) * D (MonoidAlgebra.single h 1) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
    have hcomm : MonoidAlgebra.single h 1 * v = v * MonoidAlgebra.single h 1 :=
      Subring.mem_center_iff.mp hv_center (MonoidAlgebra.single h 1)
    have hmul0 : ((Fintype.card G : ℕ) : MonoidAlgebra B G) * D (MonoidAlgebra.single h 1) = 0 :=
      add_left_cancel (a := v * MonoidAlgebra.single h 1)
        ((hident.symm.trans hcomm).trans (add_zero _).symm)
    exact (mem_nonZeroDivisors_iff.mp hreg).1 _ hmul0
  refine BDerivation.ext fun α ↦ ?_
  induction α using monoidAlgebra_induction with
  | h0 => exact D.map_zero
  | hsingle h b =>
    have hsplit : MonoidAlgebra.single h b =
        MonoidAlgebra.singleOneRingHom b * MonoidAlgebra.single h 1 := by
      change MonoidAlgebra.single h b = MonoidAlgebra.single 1 b * MonoidAlgebra.single h 1
      simp [MonoidAlgebra.single_mul_single]
    rw [hsplit, D.map_base_mul, hD_single h, mul_zero]; rfl
  | hadd x y hx hy => simp [hx, hy]

/-- For any ring `B` and finite commutative group `G`, if `|G|` is a non-zero-divisor in `B[G]`,
then `B →+* B[G]` is weakly separable. -/
theorem isWeaklySeparable_monoidAlgebra_of_mem_nonZeroDivisors {B : Type v} {G : Type u}
    [Ring B] [CommGroup G] [Fintype G]
    (hreg : ((Fintype.card G : ℕ) : MonoidAlgebra B G) ∈ nonZeroDivisors (MonoidAlgebra B G)) :
    IsWeaklySeparable (MonoidAlgebra.singleOneRingHom : B →+* MonoidAlgebra B G) := fun D ↦
  ⟨0, by rw [bDerivation_eq_zero_of_monoidAlgebra_mem_nonZeroDivisors hreg D]; ext a; simp⟩

/-- For any ring `B` and finite commutative group `G`, if `|G|` is a non-zero-divisor in `B`,
then `B →+* B[G]` is weakly separable. -/
theorem isWeaklySeparable_monoidAlgebra_of_card_mem_nonZeroDivisors {B : Type v} {G : Type u}
    [Ring B] [CommGroup G] [Fintype G] (hreg : ((Fintype.card G : ℕ) : B) ∈ nonZeroDivisors B) :
    IsWeaklySeparable (MonoidAlgebra.singleOneRingHom : B →+* MonoidAlgebra B G) :=
  isWeaklySeparable_monoidAlgebra_of_mem_nonZeroDivisors
    (natCast_mem_nonZeroDivisors_monoidAlgebra_of_mem hreg)

end GroupRings

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

variable {A : Type u} [Ring A]

/-- The identity ring homomorphism `A →+* A` is separable. -/
theorem isSeparable_id : IsSeparable (RingHom.id A) :=
  ⟨ExtTensor.tmul (RingHom.id A) 1 1, by simp, fun a ↦ by
    simp only [ExtTensor.smul_tmul, ExtTensor.op_smul_tmul, mul_one, one_mul]
    simpa using ExtTensor.tmul_mul_base (RingHom.id A) 1 1 a⟩

/-- The identity ring homomorphism `A →+* A` is quasi-separable. -/
theorem isQuasiSeparable_id : IsQuasiSeparable (RingHom.id A) :=
  fun _ _ _ _ _ D _ ↦ BimoduleDerivation.ext fun a ↦ D.map_base a

/-- `ℚ[C₂]` is a nontrivial separable extension of `ℚ`. -/
theorem isSeparable_monoidAlgebra_rat_zmodTwo :
    IsSeparable (MonoidAlgebra.singleOneRingHom :
      ℚ →+* MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  apply isSeparable_monoidAlgebra_of_isUnit_card
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]
  rw [hcard]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- `ℤ[C₂]` is a weakly separable extension of `ℤ`. -/
theorem isWeaklySeparable_monoidAlgebra_int_zmodTwo :
    IsWeaklySeparable (MonoidAlgebra.singleOneRingHom :
      ℤ →+* MonoidAlgebra ℤ (Multiplicative (ZMod 2))) := by
  apply isWeaklySeparable_monoidAlgebra_of_card_mem_nonZeroDivisors
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]
  rw [hcard]; exact mem_nonZeroDivisors_of_ne_zero (by norm_num)

private def ZModTwoAugMod : Type := ZMod 2

private instance : AddCommGroup ZModTwoAugMod := inferInstanceAs (AddCommGroup (ZMod 2))

private noncomputable def zmodTwoAugHom : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) →+* ZMod 2 :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (ZMod 2))
    (1 : Multiplicative (ZMod 2) →* ZMod 2) (fun _ _ ↦ Commute.all _ _)

private theorem zmodTwoAugHom_single (g : Multiplicative (ZMod 2)) (a : ℤ) :
    zmodTwoAugHom (MonoidAlgebra.single g a) = (a : ZMod 2) := by
  simp [zmodTwoAugHom]

/-- `ℤ[C₂]` is not separable over `ℤ`, separating weak separability from separability on a
nontrivial commutative ring extension. -/
theorem not_isSeparable_monoidAlgebra_int_zmodTwo :
    ¬ IsSeparable (MonoidAlgebra.singleOneRingHom :
      ℤ →+* MonoidAlgebra ℤ (Multiplicative (ZMod 2))) := by
  intro hsep
  let G := Multiplicative (ZMod 2)
  let R := MonoidAlgebra ℤ G
  let _ : Module R ZModTwoAugMod := Module.compHom (ZMod 2) zmodTwoAugHom
  let _ : Module Rᵐᵒᵖ ZModTwoAugMod := Module.compHom (ZMod 2) zmodTwoAugHom.op
  have _ : SMulCommClass R Rᵐᵒᵖ ZModTwoAugMod :=
    ⟨fun α β (x : ZMod 2) ↦ by
      change zmodTwoAugHom α * (x * zmodTwoAugHom (unop β)) =
        (zmodTwoAugHom α * x) * zmodTwoAugHom (unop β)
      exact (mul_assoc _ _ _).symm⟩
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  let dFun (α : R) : ZMod 2 := (α.coeff g₁ : ZMod 2)
  have hd_zero : dFun 0 = 0 := by simp [dFun]
  have hd_add (α β : R) : dFun (α + β) = dFun α + dFun β := by
    change ((α.coeff g₁ + β.coeff g₁ : ℤ) : ZMod 2) = _
    exact Int.cast_add _ _
  have hd_single (g : G) (a : ℤ) :
      dFun (MonoidAlgebra.single g a) = (a : ZMod 2) * Multiplicative.toAdd g := by
    have hcases (x : ZMod 2) : x = 0 ∨ x = 1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases (Multiplicative.toAdd g) with h0 | h1
    · have hg : g = Multiplicative.ofAdd (0 : ZMod 2) := by
        simpa using congrArg Multiplicative.ofAdd h0
      have hne : g ≠ g₁ := by rw [hg]; decide
      simp [dFun, h0, MonoidAlgebra.coeff_single, hne]
    · have hg : g = g₁ := by simpa [g₁] using congrArg Multiplicative.ofAdd h1
      rw [h1, hg]; simp [dFun, g₁]
  have hd_mul (α β : R) : dFun (α * β) = zmodTwoAugHom β * dFun α + zmodTwoAugHom α * dFun β := by
    induction α using monoidAlgebra_induction with
    | h0 => simp [hd_zero]
    | hsingle g a =>
      induction β using monoidAlgebra_induction with
      | h0 => simp [hd_zero]
      | hsingle h b =>
        rw [MonoidAlgebra.single_mul_single, hd_single, hd_single, hd_single,
          zmodTwoAugHom_single, zmodTwoAugHom_single, toAdd_mul, Int.cast_mul]; ring
      | hadd y₁ y₂ hy₁ hy₂ => rw [mul_add, hd_add, map_add, hd_add, hy₁, hy₂]; ring
    | hadd x₁ x₂ hx₁ hx₂ => rw [add_mul, hd_add, map_add, hd_add, hx₁, hx₂]; ring
  let D : BimoduleDerivation (MonoidAlgebra.singleOneRingHom : ℤ →+* R) ZModTwoAugMod :=
    { toFun := fun α ↦ (dFun α : ZMod 2)
      map_zero' := hd_zero
      map_add' := hd_add
      map_mul' := fun α β ↦ by
        change dFun (α * β) = dFun α * zmodTwoAugHom β + zmodTwoAugHom α * dFun β
        rw [hd_mul, mul_comm (dFun α)]
      map_base' := fun z ↦ by
        change dFun (MonoidAlgebra.single 1 z) = 0; rw [hd_single, toAdd_one, mul_zero] }
  obtain ⟨m, hm⟩ := hsep.isInner_bimoduleDerivation D
  let x₁ : R := MonoidAlgebra.single g₁ 1
  let m' : ZMod 2 := m
  have h1 : dFun x₁ = m' * zmodTwoAugHom x₁ - zmodTwoAugHom x₁ * m' := hm x₁
  have hleft : dFun x₁ = 1 := by simp [x₁, hd_single, g₁]
  rw [hleft, mul_comm m', sub_self] at h1
  exact one_ne_zero h1

/-- The polynomial extension `ℤ →+* ℤ[X]` is not weakly separable, witnessed by
`Polynomial.derivative`. -/
theorem not_isWeaklySeparable_polynomial_int :
    ¬ IsWeaklySeparable (Polynomial.C : ℤ →+* Polynomial ℤ) := by
  intro hws
  let D : BDerivation (Polynomial.C : ℤ →+* Polynomial ℤ) :=
    { toFun := Polynomial.derivative
      map_zero' := map_zero _
      map_add' := map_add _
      map_mul' := fun _ _ ↦ Polynomial.derivative_mul
      map_base' := fun _ ↦ Polynomial.derivative_C }
  obtain ⟨v, hv⟩ := (BDerivation.isInner_iff_exists D).mp (hws D)
  have hX := hv Polynomial.X
  have hleft : D Polynomial.X = 1 := Polynomial.derivative_X
  rw [hleft, mul_comm v Polynomial.X, sub_self] at hX
  exact one_ne_zero hX

/-- The polynomial extension `ℤ →+* ℤ[X]` is not weakly quasi-separable. -/
theorem not_isWeaklyQuasiSeparable_polynomial_int :
    ¬ IsWeaklyQuasiSeparable (Polynomial.C : ℤ →+* Polynomial ℤ) :=
  fun h ↦ not_isWeaklySeparable_polynomial_int
    ((isWeaklySeparable_iff_isWeaklyQuasiSeparable (Polynomial.C : ℤ →+* Polynomial ℤ)).mpr h)

/-- The polynomial extension `ℤ →+* ℤ[X]` is not separable. -/
theorem not_isSeparable_polynomial_int :
    ¬ IsSeparable (Polynomial.C : ℤ →+* Polynomial ℤ) :=
  fun h ↦ not_isWeaklySeparable_polynomial_int h.isWeaklySeparable

/-- The polynomial extension `ℤ →+* ℤ[X]` is not quasi-separable. -/
theorem not_isQuasiSeparable_polynomial_int :
    ¬ IsQuasiSeparable (Polynomial.C : ℤ →+* Polynomial ℤ) :=
  fun h ↦ not_isWeaklyQuasiSeparable_polynomial_int h.isWeaklyQuasiSeparable

/-- `ℤ[C₂]` is a nontrivial commutative ring extension of `ℤ` that is weakly separable but not
separable. -/
theorem nontrivial_and_isWeaklySeparable_and_not_isSeparable_int_zmodTwo :
    Nontrivial (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ∧
      IsWeaklySeparable (MonoidAlgebra.singleOneRingHom :
        ℤ →+* MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ∧
      ¬ IsSeparable (MonoidAlgebra.singleOneRingHom :
        ℤ →+* MonoidAlgebra ℤ (Multiplicative (ZMod 2))) :=
  ⟨inferInstance, isWeaklySeparable_monoidAlgebra_int_zmodTwo,
    not_isSeparable_monoidAlgebra_int_zmodTwo⟩

end Witnesses

end PaperLib.RingExtension
