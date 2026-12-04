module

public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.Algebra.OreExtension.Noetherian
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import PaperLib.RingTheory.OreLocalization.ConductorIdeal
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.SimpleRing.Congr

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.SimpleRing.Field

/-!
# Skew-Laurent Polynomial Rings, Simplicity Criteria, Jordan's Theorem, and Cozzens–Osofsky
Constructs the skew-Laurent polynomial algebra `OreExtension.SkewLaurent eτ`
($R[y^{\pm 1}; \tau]$) for `eτ : R ≃ₐ[k] R` and develops its ring theory, Goldie localization,
simplicity criteria, Jordan's fixed-unit conjugation theorem, and the Cozzens–Osofsky uniqueness
theorem for simple right modules under standard Lean axioms.
-/

@[expose] public section
noncomputable section
open scoped nonZeroDivisors
namespace OreExtension

/-! ### 1. Skew-Laurent polynomial rings, localization, and opposite presentation -/
/-- The skew-Laurent polynomial ring $R[y^{\pm 1}; \tau]$ associated to a $k$-algebra automorphism
`eτ : R ≃ₐ[k] R`, represented by finitely supported left-coefficient functions `ℤ →₀ R`. -/
structure SkewLaurent {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] (eτ : R ≃ₐ[k] R) where
  /-- Construct a skew-Laurent polynomial from its finitely supported left coefficients. -/
  ofFinsupp ::
  /-- The finitely supported $\mathbb{Z}$-indexed sequence of left coefficients. -/
  toFinsupp : ℤ →₀ R
namespace SkewLaurent
section RingAndAlgebra
variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {eτ : R ≃ₐ[k] R}
theorem toFinsupp_injective : Function.Injective (toFinsupp : SkewLaurent eτ → (ℤ →₀ R)) := by
  rintro ⟨p⟩ ⟨q⟩ h; cases h; rfl
/-- The left coefficient of $y^n$ ($n \in \mathbb{Z}$) in a skew-Laurent polynomial. -/
def coeff (p : SkewLaurent eτ) (n : ℤ) : R := p.toFinsupp n
theorem coeff_def (p : SkewLaurent eτ) (n : ℤ) : coeff p n = p.toFinsupp n := rfl
@[ext] theorem ext {p q : SkewLaurent eτ} (h : ∀ n : ℤ, p.coeff n = q.coeff n) : p = q :=
  toFinsupp_injective (Finsupp.ext h)
/-- The finite support `{n : ℤ | p.coeff n ≠ 0}` of a skew-Laurent polynomial. -/
def support (p : SkewLaurent eτ) : Finset ℤ := p.toFinsupp.support
theorem support_def (p : SkewLaurent eτ) : p.support = p.toFinsupp.support := rfl
@[simp, grind =] theorem mem_support_iff {p : SkewLaurent eτ} {n : ℤ} :
    n ∈ p.support ↔ p.coeff n ≠ 0 := Finsupp.mem_support_iff
instance instZero : Zero (SkewLaurent eτ) := ⟨⟨0⟩⟩
instance instAdd : Add (SkewLaurent eτ) := ⟨fun p q ↦ ⟨p.toFinsupp + q.toFinsupp⟩⟩
instance instNeg : Neg (SkewLaurent eτ) := ⟨fun p ↦ ⟨-p.toFinsupp⟩⟩
instance instSub : Sub (SkewLaurent eτ) := ⟨fun p q ↦ ⟨p.toFinsupp - q.toFinsupp⟩⟩
instance instSMul {S : Type*} [SMulZeroClass S R] : SMul S (SkewLaurent eτ) :=
  ⟨fun s p ↦ ⟨s • p.toFinsupp⟩⟩
@[simp] theorem toFinsupp_zero : (0 : SkewLaurent eτ).toFinsupp = 0 := rfl
@[simp] theorem ofFinsupp_zero : (⟨0⟩ : SkewLaurent eτ) = 0 := rfl
@[simp] theorem toFinsupp_add (p q : SkewLaurent eτ) :
    (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := rfl
@[simp] theorem toFinsupp_neg (p : SkewLaurent eτ) : (-p).toFinsupp = -p.toFinsupp := rfl
@[simp] theorem toFinsupp_sub (p q : SkewLaurent eτ) :
    (p - q).toFinsupp = p.toFinsupp - q.toFinsupp := rfl
@[simp] theorem toFinsupp_smul {S : Type*} [SMulZeroClass S R] (s : S) (p : SkewLaurent eτ) :
    (s • p).toFinsupp = s • p.toFinsupp := rfl
instance instAddCommGroup : AddCommGroup (SkewLaurent eτ) :=
  Function.Injective.addCommGroup toFinsupp toFinsupp_injective toFinsupp_zero toFinsupp_add
    toFinsupp_neg toFinsupp_sub (fun p n ↦ toFinsupp_smul n p) (fun p z ↦ toFinsupp_smul z p)
instance instModule {S : Type*} [Semiring S] [Module S R] : Module S (SkewLaurent eτ) :=
  Function.Injective.module S ⟨⟨toFinsupp, toFinsupp_zero⟩, toFinsupp_add⟩ toFinsupp_injective
    toFinsupp_smul
instance instSMulCommClass {S₁ S₂ : Type*} [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
    [SMulCommClass S₁ S₂ R] : SMulCommClass S₁ S₂ (SkewLaurent eτ) :=
  ⟨fun s₁ s₂ p ↦ toFinsupp_injective (smul_comm s₁ s₂ p.toFinsupp)⟩
instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂] [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
    [IsScalarTower S₁ S₂ R] : IsScalarTower S₁ S₂ (SkewLaurent eτ) :=
  ⟨fun s₁ s₂ p ↦ toFinsupp_injective (smul_assoc s₁ s₂ p.toFinsupp)⟩
/-- Linear equivalence identifying `SkewLaurent eτ` with its left-coefficient module `ℤ →₀ R`. -/
def leftCoeffLinearEquiv : SkewLaurent eτ ≃ₗ[R] (ℤ →₀ R) :=
  { toFun := toFinsupp, invFun := ofFinsupp, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := toFinsupp_add, map_smul' := toFinsupp_smul }
@[simp, grind =] theorem leftCoeffLinearEquiv_apply (p : SkewLaurent eτ) :
    leftCoeffLinearEquiv p = p.toFinsupp := rfl
@[simp, grind =] theorem leftCoeffLinearEquiv_symm_apply (f : ℤ →₀ R) :
    (leftCoeffLinearEquiv (eτ := eτ)).symm f = ⟨f⟩ := rfl
instance instNontrivial [Nontrivial R] : Nontrivial (SkewLaurent eτ) :=
  (leftCoeffLinearEquiv (eτ := eτ)).nontrivial
@[simp, grind =] theorem support_zero : (0 : SkewLaurent eτ).support = ∅ := Finsupp.support_zero
@[simp, grind =] theorem support_eq_empty {p : SkewLaurent eτ} : p.support = ∅ ↔ p = 0 := by
  rw [support_def, Finsupp.support_eq_empty, ← toFinsupp_zero (eτ := eτ),
    toFinsupp_injective.eq_iff]
theorem support_nonempty_iff {p : SkewLaurent eτ} : p.support.Nonempty ↔ p ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
@[simp, grind =] theorem coeff_zero (n : ℤ) : (0 : SkewLaurent eτ).coeff n = 0 := rfl
@[simp, grind =] theorem coeff_add (p q : SkewLaurent eτ) (n : ℤ) :
    (p + q).coeff n = p.coeff n + q.coeff n := rfl
@[simp, grind =] theorem coeff_neg (p : SkewLaurent eτ) (n : ℤ) : (-p).coeff n = -p.coeff n := rfl
@[simp, grind =] theorem coeff_sub (p q : SkewLaurent eτ) (n : ℤ) :
    (p - q).coeff n = p.coeff n - q.coeff n := rfl
@[simp, grind =] theorem coeff_smul {S : Type*} [SMulZeroClass S R] (s : S) (p : SkewLaurent eτ)
    (n : ℤ) : (s • p).coeff n = s • p.coeff n := rfl
@[simp, grind =] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SkewLaurent eτ) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp only [coeff_def, ← leftCoeffLinearEquiv_apply, map_sum, Finset.sum_apply']
/-- The $k$-linear left-coefficient monomial map `a ↦ a y^n` (`n : ℤ`). -/
def monomial (n : ℤ) : R →ₗ[k] SkewLaurent eτ where
  toFun a := ⟨Finsupp.single n a⟩; map_add' _ _ := by ext; simp [coeff_def]
  map_smul' _ _ := by ext; simp [coeff_def]
@[simp, grind =] theorem toFinsupp_monomial (n : ℤ) (a : R) :
    (monomial (eτ := eτ) n a).toFinsupp = Finsupp.single n a := rfl
@[simp, grind =] theorem coeff_monomial (m : ℤ) (a : R) (n : ℤ) :
    (monomial (eτ := eτ) m a).coeff n = if m = n then a else 0 := by
  by_cases h : m = n <;> simp [coeff_def, h, Ne.symm]
theorem monomial_injective (n : ℤ) : Function.Injective (monomial (eτ := eτ) n) :=
  fun _ _ h ↦ by simpa using congr_arg (fun p ↦ p.coeff n) h
@[simp, grind =] theorem monomial_eq_zero_iff {n : ℤ} {a : R} :
    monomial (eτ := eτ) n a = 0 ↔ a = 0 :=
  ⟨fun h ↦ monomial_injective n (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
@[simp, grind =] theorem smul_monomial {S : Type*} [SMulZeroClass S R] (s : S) (n : ℤ) (a : R) :
    s • monomial (eτ := eτ) n a = monomial n (s • a) := by ext m; by_cases h : n = m <;> simp [h]
/-- Induction principle on `SkewLaurent eτ` adjoining one nonzero monomial at a time. -/
@[elab_as_elim] theorem induction_on {P : SkewLaurent eτ → Prop} (p : SkewLaurent eτ) (zero : P 0)
    (add : ∀ (n : ℤ) (a : R) (q : SkewLaurent eτ),
      n ∉ q.support → a ≠ 0 → P q → P (monomial n a + q)) : P p := by
  rcases p with ⟨p⟩; induction p using Finsupp.induction with
  | zero => exact zero | @single_add n a q hn ha ih => exact add n a ⟨q⟩ hn ha ih
theorem sum_monomial_eq (p : SkewLaurent eτ) : ∑ n ∈ p.support, monomial n (p.coeff n) = p := by
  ext m; rw [coeff_sum]; by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm]) (fun h ↦ (h hm).elim)]; simp
  · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ m from fun h ↦ hm (h ▸ hk)],
      not_not.mp (mt mem_support_iff.mpr hm)]
private def mulMonomialLeft (m : ℤ) (a : R) : SkewLaurent eτ →ₗ[k] SkewLaurent eτ :=
  (Finsupp.lsum k fun n : ℤ ↦
    (monomial (eτ := eτ) (m + n)).comp ((LinearMap.mulLeft k a).comp (eτ ^ m).toLinearMap)).comp
    (leftCoeffLinearEquiv.toLinearMap.restrictScalars k)
@[simp] private theorem mulMonomialLeft_monomial (m n : ℤ) (a b : R) :
    mulMonomialLeft m a (monomial (eτ := eτ) n b) = monomial (m + n) (a * (eτ ^ m) b) := by
  simp [mulMonomialLeft]
private def mulBilin : SkewLaurent eτ →ₗ[k] SkewLaurent eτ →ₗ[k] SkewLaurent eτ :=
  (Finsupp.lsum k fun m : ℤ ↦
    { toFun := mulMonomialLeft m
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun p ↦ by
        induction p using induction_on with | zero => simp | add n b q _ _ ih =>
          simp only [map_add, LinearMap.add_apply, mulMonomialLeft_monomial] at ih ⊢
          rw [ih, add_mul, map_add, add_add_add_comm]
      map_smul' := fun c a ↦ LinearMap.ext fun p ↦ by
        induction p using induction_on with | zero => simp | add n b q _ _ ih =>
          simp only [map_add, LinearMap.smul_apply, mulMonomialLeft_monomial] at ih ⊢
          rw [ih, RingHom.id_apply, smul_monomial, smul_mul_assoc] }).comp
    (leftCoeffLinearEquiv.toLinearMap.restrictScalars k)
/-- Twisted multiplication $(a y^m)(b y^n) = a \tau^m(b) y^{m + n}$ on `SkewLaurent eτ`. -/
@[no_expose] instance instMul : Mul (SkewLaurent eτ) := ⟨fun p q ↦ mulBilin p q⟩
private theorem mul_def' (p q : SkewLaurent eτ) : p * q = mulBilin p q := rfl
@[simp, grind =] theorem monomial_mul_monomial (m n : ℤ) (a b : R) :
    monomial (eτ := eτ) m a * monomial n b = monomial (m + n) (a * (eτ ^ m) b) := by
  simp [mul_def', mulBilin]
instance instOne : One (SkewLaurent eτ) := ⟨monomial 0 1⟩
theorem one_def : (1 : SkewLaurent eτ) = monomial 0 1 := rfl
@[simp, grind =] theorem coeff_one (n : ℤ) :
    (1 : SkewLaurent eτ).coeff n = if 0 = n then 1 else 0 := coeff_monomial 0 1 n
/-- Associative ring structure on `SkewLaurent eτ`. -/
instance instRing : Ring (SkewLaurent eτ) where
  __ := instAddCommGroup; __ := instMul; __ := instOne
  left_distrib _ _ _ := (by simp [mul_def']); right_distrib _ _ _ := by simp [mul_def']
  zero_mul _ := (by simp [mul_def']); mul_zero _ := by simp [mul_def']
  one_mul p := by
    induction p using induction_on with | zero => simp [mul_def'] | add n b q _ _ ih =>
      simp only [one_def, mul_def', map_add] at ih ⊢
      rw [ih, ← mul_def', monomial_mul_monomial, zero_add, zpow_zero, AlgEquiv.one_apply, one_mul]
  mul_one p := by
    induction p using induction_on with | zero => simp [mul_def'] | add m a q _ _ ih =>
      simp only [one_def, mul_def', map_add, LinearMap.add_apply] at ih ⊢
      rw [ih, ← mul_def', monomial_mul_monomial, add_zero, map_one, mul_one]
  mul_assoc p q r := by simp only [mul_def']; induction p using induction_on generalizing q r with
    | zero => simp | add l a p' _ _ ihp =>
      simp only [map_add, LinearMap.add_apply]; rw [ihp q r, add_left_inj]
      induction q using induction_on generalizing r with | zero => simp | add m b q' _ _ ihq =>
        simp only [map_add, LinearMap.add_apply]; rw [ihq r, add_left_inj]
        induction r using induction_on with | zero => simp | add n c r' _ _ ihr =>
          simp only [map_add]; rw [ihr, add_left_inj]
          simp only [← mul_def', monomial_mul_monomial, add_assoc, map_mul, mul_assoc,
            zpow_add, AlgEquiv.mul_apply]
/-- Constant embedding `a ↦ a y^0` as a $k$-linear map. -/
def C : R →ₗ[k] SkewLaurent eτ := monomial 0
theorem C_def : (C (eτ := eτ) : R →ₗ[k] SkewLaurent eτ) = monomial 0 := rfl
@[simp, grind =] theorem monomial_zero_left (a : R) : monomial (eτ := eτ) 0 a = C a := rfl
@[simp, grind =] theorem C_one : C (eτ := eτ) 1 = 1 := rfl
@[simp, grind =] theorem C_mul (a b : R) : C (eτ := eτ) (a * b) = C a * C b := by
  rw [← monomial_zero_left, ← monomial_zero_left, ← monomial_zero_left, monomial_mul_monomial,
    add_zero, zpow_zero, AlgEquiv.one_apply]
@[simp, grind =] theorem coeff_C (a : R) (n : ℤ) :
    (C (eτ := eτ) a).coeff n = if 0 = n then a else 0 := coeff_monomial 0 a n
theorem C_injective : Function.Injective (C (eτ := eτ)) := monomial_injective 0
@[simp, grind =] theorem C_eq_zero_iff {a : R} : C (eτ := eτ) a = 0 ↔ a = 0 :=
  monomial_eq_zero_iff
/-- Constant embedding `a ↦ C a` as a ring homomorphism `R →+* SkewLaurent eτ`. -/
def CRingHom : R →+* SkewLaurent eτ :=
  { toFun := C, map_one' := C_one, map_mul' := C_mul, map_zero' := map_zero C,
    map_add' := map_add C }
@[simp, grind =] theorem CRingHom_apply (a : R) : CRingHom (eτ := eτ) a = C a := rfl
/-- Canonical $k$-algebra structure on `SkewLaurent eτ`. -/
instance instAlgebra : Algebra k (SkewLaurent eτ) where
  algebraMap := CRingHom.comp (algebraMap k R)
  commutes' c p := by induction p using induction_on with | zero => simp | add n b q _ _ ih =>
      simp only [RingHom.comp_apply, CRingHom_apply] at ih ⊢
      rw [mul_add, add_mul, ih, add_left_inj, ← monomial_zero_left, monomial_mul_monomial,
        monomial_mul_monomial, zero_add, add_zero, zpow_zero, AlgEquiv.one_apply,
        AlgEquiv.commutes, Algebra.commutes]
  smul_def' c p := by induction p using induction_on with | zero => simp | add n b q _ _ ih =>
      simp only [RingHom.comp_apply, CRingHom_apply] at ih ⊢
      rw [smul_add, mul_add, ih, add_left_inj, smul_monomial, ← monomial_zero_left,
        monomial_mul_monomial, zero_add, zpow_zero, AlgEquiv.one_apply, Algebra.smul_def]
@[simp, grind =] theorem algebraMap_apply (c : k) :
    algebraMap k (SkewLaurent eτ) c = C (algebraMap k R c) := rfl
/-- Constant embedding `a ↦ C a` as a $k$-algebra homomorphism `R →ₐ[k] SkewLaurent eτ`. -/
def CAlgHom : R →ₐ[k] SkewLaurent eτ := { CRingHom with commutes' := fun _ ↦ rfl }
@[simp, grind =] theorem CAlgHom_apply (a : R) : CAlgHom (eτ := eτ) a = C a := rfl
/-- The positive indeterminate $y = 1 \cdot y^1$ of `SkewLaurent eτ`. -/
def y : SkewLaurent eτ := monomial 1 1
theorem y_def : (y : SkewLaurent eτ) = monomial 1 1 := rfl
/-- The inverse indeterminate $y^{-1} = 1 \cdot y^{-1}$ of `SkewLaurent eτ`. -/
def yInv : SkewLaurent eτ := monomial (-1) 1
theorem yInv_def : (yInv : SkewLaurent eτ) = monomial (-1) 1 := rfl
theorem y_mul_C (a : R) : (y : SkewLaurent eτ) * C a = C (eτ a) * y := by
  simp [y_def, ← monomial_zero_left]
theorem yInv_mul_C (a : R) : (yInv : SkewLaurent eτ) * C a = C (eτ.symm a) * yInv := by
  simp [yInv_def, ← monomial_zero_left]
@[simp, grind =] theorem y_mul_yInv : (y : SkewLaurent eτ) * yInv = 1 := by
  rw [y_def, yInv_def, monomial_mul_monomial, add_neg_cancel, map_one, mul_one, one_def]
@[simp, grind =] theorem yInv_mul_y : (yInv : SkewLaurent eτ) * y = 1 := by
  rw [yInv_def, y_def, monomial_mul_monomial, neg_add_cancel, map_one, mul_one, one_def]
/-- Bundled unit $(y, y^{-1})$ in `(SkewLaurent eτ)ˣ`. -/
def yUnit : (SkewLaurent eτ)ˣ := ⟨y, yInv, y_mul_yInv, yInv_mul_y⟩
@[simp, grind =] theorem val_yUnit : ((yUnit : (SkewLaurent eτ)ˣ) : SkewLaurent eτ) = y := rfl
@[simp, grind =] theorem val_inv_yUnit :
    ((↑(yUnit : (SkewLaurent eτ)ˣ)⁻¹ : SkewLaurent eτ)) = yInv := rfl
@[simp, grind =] theorem y_pow_eq_monomial (n : ℕ) :
    (y : SkewLaurent eτ) ^ n = monomial (n : ℤ) 1 := by
  induction n with | zero => rw [pow_zero, Nat.cast_zero, one_def] | succ n ih =>
    rw [pow_succ, ih, y_def, monomial_mul_monomial, map_one, mul_one, Nat.cast_add, Nat.cast_one]
@[simp, grind =] theorem yInv_pow_eq_monomial (n : ℕ) :
    (yInv : SkewLaurent eτ) ^ n = monomial (-(n : ℤ)) 1 := by
  induction n with | zero => rw [pow_zero, Nat.cast_zero, neg_zero, one_def] | succ n ih =>
    rw [pow_succ, ih, yInv_def, monomial_mul_monomial, map_one, mul_one, Nat.cast_add,
      Nat.cast_one, neg_add]
@[simp, grind =] theorem val_yUnit_zpow (n : ℤ) :
    ((yUnit ^ n : (SkewLaurent eτ)ˣ) : SkewLaurent eτ) = monomial n 1 := by cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, val_yUnit,
      y_pow_eq_monomial]
  | negSucc m => rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_yUnit,
      yInv_pow_eq_monomial]; rfl
theorem C_mul_yUnit_zpow (a : R) (n : ℤ) :
    C (eτ := eτ) a * ((yUnit ^ n : (SkewLaurent eτ)ˣ) : SkewLaurent eτ) = monomial n a := by
  simp [← monomial_zero_left]
theorem C_mul_y_pow (a : R) (n : ℕ) : C (eτ := eτ) a * y ^ n = monomial (n : ℤ) a := by
  simp [← monomial_zero_left]
@[simp, grind =] theorem coeff_C_mul (a : R) (p : SkewLaurent eτ) (n : ℤ) :
    (C a * p).coeff n = a * p.coeff n := by
  induction p using induction_on with | zero => simp | add m b q _ _ ih =>
    rw [mul_add, coeff_add, coeff_add, ih, ← monomial_zero_left, monomial_mul_monomial, zero_add,
      zpow_zero, AlgEquiv.one_apply, mul_add]; by_cases h : m = n <;> simp [h]
@[simp, grind =] theorem coeff_mul_C (p : SkewLaurent eτ) (a : R) (n : ℤ) :
    (p * C a).coeff n = p.coeff n * (eτ ^ n) a := by
  induction p using induction_on with | zero => simp | add m b q _ _ ih =>
    rw [add_mul, coeff_add, coeff_add, ih, ← monomial_zero_left, monomial_mul_monomial, add_zero,
      add_mul]; by_cases h : m = n <;> simp [h]
@[simp, grind =] theorem coeff_mul_monomial_one (p : SkewLaurent eτ) (m n : ℤ) :
    (p * monomial m 1).coeff n = p.coeff (n - m) := by
  induction p using induction_on with | zero => simp | add k b q _ _ ih =>
    rw [add_mul, coeff_add, coeff_add, ih, monomial_mul_monomial, map_one, mul_one]
    by_cases h : k + m = n; · obtain rfl : k = n - m := eq_sub_of_add_eq h; simp
    · simp [h, show k ≠ n - m by omega]
@[simp, grind =] theorem coeff_monomial_one_mul (m : ℤ) (p : SkewLaurent eτ) (n : ℤ) :
    (monomial m 1 * p).coeff n = (eτ ^ m) (p.coeff (n - m)) := by
  induction p using induction_on with | zero => simp | add k b q _ _ ih =>
    rw [mul_add, coeff_add, coeff_add, ih, monomial_mul_monomial, one_mul, map_add]
    by_cases h : m + k = n; · obtain rfl : k = n - m := (by omega); simp
    · simp [h, show k ≠ n - m by omega]
theorem coeff_mul (p q : SkewLaurent eτ) (k : ℤ) :
    (p * q).coeff k = ∑ m ∈ p.support, p.coeff m * (eτ ^ m) (q.coeff (k - m)) := by
  conv_lhs => rw [← sum_monomial_eq p]
  rw [Finset.sum_mul, coeff_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← C_mul_yUnit_zpow, mul_assoc, coeff_C_mul, val_yUnit_zpow, coeff_monomial_one_mul]
end RingAndAlgebra
section UniversalAndLocalization
variable {k R S : Type*} [CommSemiring k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  {eτ : R ≃ₐ[k] R}
private theorem zpow_unit_mul_map_eq (f : R →ₐ[k] S) (u : Sˣ)
    (hu : ∀ a : R, (u : S) * f a = f (eτ a) * (u : S)) (m : ℤ) : ∀ a : R,
    ((u ^ m : Sˣ) : S) * f a = f ((eτ ^ m) a) * ((u ^ m : Sˣ) : S) := by
  induction m using Int.induction_on with
  | zero => intro a; simp
  | succ n ih => intro a; rw [zpow_add_one, Units.val_mul, mul_assoc, hu, ← mul_assoc, ih (eτ a),
      mul_assoc, zpow_add_one, AlgEquiv.mul_apply]
  | pred n ih =>
    have hinv : ∀ b : R, (↑u⁻¹ : S) * f b = f (eτ.symm b) * (↑u⁻¹ : S) := fun b ↦ by
      have h1 := hu (eτ.symm b); rw [eτ.apply_symm_apply] at h1
      simpa [mul_assoc] using congr_arg (fun x ↦ (↑u⁻¹ : S) * x * (↑u⁻¹ : S)) h1.symm
    intro a; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, mul_assoc, hinv,
      ← mul_assoc, ih (eτ.symm a), mul_assoc, zpow_add, zpow_neg_one, AlgEquiv.mul_apply]; rfl
/-- Universal $k$-algebra homomorphism `SkewLaurent eτ →ₐ[k] S` induced by `f : R →ₐ[k] S` and
`u : Sˣ` satisfying $u \cdot f(a) = f(\tau(a)) \cdot u$. -/
def liftAlgHom (f : R →ₐ[k] S) (u : Sˣ)
    (hu : ∀ a : R, (u : S) * f a = f (eτ a) * (u : S)) : SkewLaurent eτ →ₐ[k] S :=
  let φ : SkewLaurent eτ →ₗ[k] S := (Finsupp.lsum k fun n : ℤ ↦
      (LinearMap.mulRight k ((u ^ n : Sˣ) : S)).comp f.toLinearMap).comp
      (leftCoeffLinearEquiv.toLinearMap.restrictScalars k)
  have hmono : ∀ (n : ℤ) (a : R), φ (monomial n a) = f a * ((u ^ n : Sˣ) : S) := fun _ _ ↦ by
    simp [φ]
  { toFun := φ, map_zero' := map_zero φ, map_add' := map_add φ
    map_one' := by rw [one_def, hmono, map_one, zpow_zero, Units.val_one, mul_one]
    commutes' := fun c ↦ by
      rw [algebraMap_apply, ← monomial_zero_left, hmono, zpow_zero, Units.val_one, mul_one,
        AlgHom.commutes]
    map_mul' := fun p q ↦ by
      induction p using induction_on generalizing q with | zero => simp | add m a p' _ _ ihp =>
        rw [add_mul, map_add, map_add, add_mul, ihp q, add_left_inj]
        induction q using induction_on with | zero => simp | add n b q' _ _ ihq =>
          rw [mul_add, map_add, map_add, mul_add, ihq, add_left_inj, monomial_mul_monomial, hmono,
            hmono, hmono, map_mul, zpow_add, Units.val_mul, mul_assoc (f a),
            ← mul_assoc (f ((eτ ^ m) b)), ← zpow_unit_mul_map_eq f u hu m b]
          simp only [mul_assoc] }
@[simp, grind =] theorem liftAlgHom_monomial (f : R →ₐ[k] S) (u : Sˣ)
    (hu : ∀ a : R, (u : S) * f a = f (eτ a) * (u : S)) (n : ℤ) (a : R) :
    liftAlgHom f u hu (monomial n a) = f a * ((u ^ n : Sˣ) : S) := by simp [liftAlgHom]
@[simp, grind =] theorem liftAlgHom_C (f : R →ₐ[k] S) (u : Sˣ)
    (hu : ∀ a : R, (u : S) * f a = f (eτ a) * (u : S)) (a : R) :
    liftAlgHom f u hu (C a) = f a := by
  rw [← monomial_zero_left, liftAlgHom_monomial, zpow_zero, Units.val_one, mul_one]
@[simp, grind =] theorem liftAlgHom_y (f : R →ₐ[k] S) (u : Sˣ)
    (hu : ∀ a : R, (u : S) * f a = f (eτ a) * (u : S)) : liftAlgHom f u hu y = (u : S) := by
  rw [y_def, liftAlgHom_monomial, map_one, one_mul, zpow_one]
@[simp, grind =] theorem liftAlgHom_yInv (f : R →ₐ[k] S) (u : Sˣ)
    (hu : ∀ a : R, (u : S) * f a = f (eτ a) * (u : S)) : liftAlgHom f u hu yInv = (↑u⁻¹ : S) := by
  rw [yInv_def, liftAlgHom_monomial, map_one, one_mul, zpow_neg_one]
theorem algHom_ext {φ ψ : SkewLaurent eτ →ₐ[k] S}
    (hC : ∀ a : R, φ (C a) = ψ (C a)) (hy : φ y = ψ y) : φ = ψ := by
  have hyInv : φ yInv = ψ yInv := left_inv_eq_right_inv
    (by rw [← map_mul, yInv_mul_y, map_one]) (by rw [hy, ← map_mul, y_mul_yInv, map_one])
  refine AlgHom.ext fun p ↦ ?_; induction p using induction_on with
  | zero => simp
  | add n a q _ _ ih =>
    rw [map_add, map_add, ih, add_left_inj, ← C_mul_yUnit_zpow, map_mul, map_mul, hC]; congr 1
    cases n with
    | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, val_yUnit,
        map_pow, map_pow, hy]
    | negSucc m => rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_yUnit,
        map_pow, map_pow, hyInv]
variable (eτ) in
/-- Canonical $k$-algebra embedding `R[X; τ, 0] →ₐ[k] R[y^{± 1}; τ]` sending `C a ↦ C a`, `X ↦ y`.
-/
def toLaurentAlgHom : TauCeti.OreExtension eτ.toAlgHom 0 →ₐ[k] SkewLaurent eτ :=
  TauCeti.OreExtension.liftAlgHom CAlgHom y fun a ↦ by simp [y_mul_C]
@[simp, grind =] theorem toLaurentAlgHom_C (a : R) :
    toLaurentAlgHom eτ (TauCeti.OreExtension.C a) = C a := by simp [toLaurentAlgHom]
@[simp, grind =] theorem toLaurentAlgHom_X : toLaurentAlgHom eτ TauCeti.OreExtension.X = y := by
  simp [toLaurentAlgHom]
@[simp, grind =] theorem toLaurentAlgHom_monomial (n : ℕ) (a : R) :
    toLaurentAlgHom eτ (TauCeti.OreExtension.monomial n a) = monomial (n : ℤ) a := by
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, toLaurentAlgHom_C,
    toLaurentAlgHom_X, C_mul_y_pow]
@[simp, grind =] theorem coeff_toLaurentAlgHom_natCast (p : TauCeti.OreExtension eτ.toAlgHom 0)
    (n : ℕ) : (toLaurentAlgHom eτ p).coeff (n : ℤ) = TauCeti.OreExtension.coeff p n := by
  induction p using TauCeti.OreExtension.induction_on with | zero => simp | add m a q _ _ ih =>
    rw [map_add, coeff_add, TauCeti.OreExtension.coeff_add, ih, toLaurentAlgHom_monomial,
      coeff_monomial, TauCeti.OreExtension.coeff_monomial]
    by_cases h : m = n; · subst h; simp
    · simp [h, Nat.cast_injective.ne h]
theorem coeff_toLaurentAlgHom_of_neg (p : TauCeti.OreExtension eτ.toAlgHom 0) {z : ℤ}
    (hz : z < 0) : (toLaurentAlgHom eτ p).coeff z = 0 := by
  induction p using TauCeti.OreExtension.induction_on with | zero => simp | add m a q _ _ ih =>
    rw [map_add, coeff_add, ih, toLaurentAlgHom_monomial, coeff_monomial, add_zero,
      ite_eq_right_iff]; omega
theorem toLaurentAlgHom_injective : Function.Injective (toLaurentAlgHom eτ) := fun p q h ↦ by
  ext n; rw [← coeff_toLaurentAlgHom_natCast p n, ← coeff_toLaurentAlgHom_natCast q n, h]
theorem exists_toLaurentAlgHom_of_neg_coeff_eq_zero {t : SkewLaurent eτ}
    (ht : ∀ z : ℤ, z < 0 → t.coeff z = 0) :
    ∃ p : TauCeti.OreExtension eτ.toAlgHom 0, toLaurentAlgHom eτ p = t := by
  refine ⟨⟨t.toFinsupp.comapDomain (Nat.cast : ℕ → ℤ) Nat.cast_injective.injOn⟩, ?_⟩
  ext z; by_cases hz : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [coeff_toLaurentAlgHom_natCast, TauCeti.OreExtension.coeff_def, Finsupp.comapDomain_apply,
      coeff_def]
  · rw [coeff_toLaurentAlgHom_of_neg _ (lt_of_not_ge hz), ht z (lt_of_not_ge hz)]
theorem exists_mul_y_pow_eq_toLaurentAlgHom (t : SkewLaurent eτ) :
    ∃ (N : ℕ) (p : TauCeti.OreExtension eτ.toAlgHom 0), t * y ^ N = toLaurentAlgHom eτ p := by
  by_cases ht : t = 0; · subst ht; exact ⟨0, 0, by simp⟩
  · let N : ℕ := (-t.support.min' (support_nonempty_iff.mpr ht)).toNat
    obtain ⟨p, hp⟩ := exists_toLaurentAlgHom_of_neg_coeff_eq_zero (t := t * y ^ N) fun z hz ↦ by
      rw [y_pow_eq_monomial, coeff_mul_monomial_one]; by_contra hcz
      have := Finset.min'_le t.support (z - (N : ℤ)) (mem_support_iff.mpr hcz); omega
    exact ⟨N, p, hp.symm⟩
theorem exists_y_pow_mul_eq_toLaurentAlgHom (t : SkewLaurent eτ) :
    ∃ (N : ℕ) (p : TauCeti.OreExtension eτ.toAlgHom 0), y ^ N * t = toLaurentAlgHom eτ p := by
  by_cases ht : t = 0; · subst ht; exact ⟨0, 0, by simp⟩
  · let N : ℕ := (-t.support.min' (support_nonempty_iff.mpr ht)).toNat
    obtain ⟨p, hp⟩ := exists_toLaurentAlgHom_of_neg_coeff_eq_zero (t := y ^ N * t) fun z hz ↦ by
      rw [y_pow_eq_monomial, coeff_monomial_one_mul]; by_contra hcz
      have := Finset.min'_le t.support (z - (N : ℤ))
        (mem_support_iff.mpr fun h0 ↦ hcz (by rw [h0, map_zero])); omega
    exact ⟨N, p, hp.symm⟩
theorem isRightOreLocalization_toLaurentAlgHom : OreLocalization.IsRightOreLocalization
    (Submonoid.powers (TauCeti.OreExtension.X : TauCeti.OreExtension eτ.toAlgHom 0))
    (toLaurentAlgHom eτ).toRingHom := ⟨toLaurentAlgHom_injective,
  fun ⟨_, n, rfl⟩ ↦ by simpa [toLaurentAlgHom_X] using (yUnit (eτ := eτ)).isUnit.pow n,
  fun t ↦ let ⟨N, p, hp⟩ := exists_mul_y_pow_eq_toLaurentAlgHom t
    ⟨p, ⟨_, N, rfl⟩, by simpa [toLaurentAlgHom_X] using hp⟩⟩
theorem isLeftOreLocalization_toLaurentAlgHom : OreLocalization.IsLeftOreLocalization
    (Submonoid.powers (TauCeti.OreExtension.X : TauCeti.OreExtension eτ.toAlgHom 0))
    (toLaurentAlgHom eτ).toRingHom := ⟨toLaurentAlgHom_injective,
  fun ⟨_, n, rfl⟩ ↦ by simpa [toLaurentAlgHom_X] using (yUnit (eτ := eτ)).isUnit.pow n,
  fun t ↦ let ⟨N, p, hp⟩ := exists_y_pow_mul_eq_toLaurentAlgHom t
    ⟨p, ⟨_, N, rfl⟩, by simpa [toLaurentAlgHom_X] using hp⟩⟩
end UniversalAndLocalization
end SkewLaurent
/-- The opposite $k$-algebra automorphism `Rᵐᵒᵖ ≃ₐ[k] Rᵐᵒᵖ` sending `op a ↦ op (eτ.symm a)`. -/
def oppositeTwistEquiv {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (eτ : R ≃ₐ[k] R) : Rᵐᵒᵖ ≃ₐ[k] Rᵐᵒᵖ where
  toFun x := MulOpposite.op (eτ.symm x.unop); invFun x := MulOpposite.op (eτ x.unop)
  left_inv _ := MulOpposite.unop_injective (by simp)
  right_inv _ := MulOpposite.unop_injective (by simp)
  map_mul' _ _ := MulOpposite.unop_injective (by simp)
  map_add' _ _ := MulOpposite.unop_injective (by simp)
  commutes' _ := MulOpposite.unop_injective (by simp [MulOpposite.algebraMap_apply])
@[simp, grind =] theorem oppositeTwistEquiv_op {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] (eτ : R ≃ₐ[k] R) (a : R) :
    oppositeTwistEquiv eτ (MulOpposite.op a) = MulOpposite.op (eτ.symm a) := rfl
@[simp, grind =] theorem oppositeTwistEquiv_symm_op {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] (eτ : R ≃ₐ[k] R) (a : R) :
    (oppositeTwistEquiv eτ).symm (MulOpposite.op a) = MulOpposite.op (eτ a) := rfl
namespace SkewLaurent
section Opposite
variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] (eτ : R ≃ₐ[k] R)
/-- Canonical $k$-algebra isomorphism identifying `(SkewLaurent eτ)ᵐᵒᵖ` with
`SkewLaurent (oppositeTwistEquiv eτ)`, sending `op (C a) ↦ C (op a)` and `op y ↦ y`. -/
def mulOppositeAlgEquiv : (SkewLaurent eτ)ᵐᵒᵖ ≃ₐ[k] SkewLaurent (oppositeTwistEquiv eτ) :=
  let cFwd : R →ₐ[k] (SkewLaurent (oppositeTwistEquiv eτ))ᵐᵒᵖ :=
    { toFun := fun a ↦ MulOpposite.op (C (MulOpposite.op a)), map_one' := by simp
      map_mul' := fun _ _ ↦ by rw [MulOpposite.op_mul, C_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [MulOpposite.op_add, map_add, MulOpposite.op_add]
      commutes' := fun _ ↦ by simp [MulOpposite.algebraMap_apply] }
  let uFwd : ((SkewLaurent (oppositeTwistEquiv eτ))ᵐᵒᵖ)ˣ := ⟨MulOpposite.op y,
    MulOpposite.op yInv, by rw [← MulOpposite.op_mul, yInv_mul_y, MulOpposite.op_one],
    by rw [← MulOpposite.op_mul, y_mul_yInv, MulOpposite.op_one]⟩
  let φ : SkewLaurent eτ →ₐ[k] (SkewLaurent (oppositeTwistEquiv eτ))ᵐᵒᵖ :=
    liftAlgHom cFwd uFwd fun a ↦ MulOpposite.unop_injective <| by
      change C (MulOpposite.op a) * y = y * C (MulOpposite.op (eτ a))
      have h := y_mul_C (eτ := oppositeTwistEquiv eτ) (MulOpposite.op (eτ a))
      rw [oppositeTwistEquiv_op, eτ.symm_apply_apply] at h; exact h.symm
  let cBwd : Rᵐᵒᵖ →ₐ[k] (SkewLaurent eτ)ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (C x.unop), map_one' := by simp
      map_mul' := fun _ _ ↦ by rw [MulOpposite.unop_mul, C_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [MulOpposite.unop_add, map_add, MulOpposite.op_add]
      commutes' := fun _ ↦ by simp [MulOpposite.algebraMap_apply] }
  let uBwd : ((SkewLaurent eτ)ᵐᵒᵖ)ˣ := ⟨MulOpposite.op y, MulOpposite.op yInv,
    by rw [← MulOpposite.op_mul, yInv_mul_y, MulOpposite.op_one],
    by rw [← MulOpposite.op_mul, y_mul_yInv, MulOpposite.op_one]⟩
  let bwd : SkewLaurent (oppositeTwistEquiv eτ) →ₐ[k] (SkewLaurent eτ)ᵐᵒᵖ :=
    liftAlgHom cBwd uBwd fun x ↦ MulOpposite.unop_injective <| by
      change C x.unop * y = y * C (eτ.symm x.unop)
      have h := y_mul_C (eτ := eτ) (eτ.symm x.unop); rw [eτ.apply_symm_apply] at h; exact h.symm
  let fwd : (SkewLaurent eτ)ᵐᵒᵖ →ₐ[k] SkewLaurent (oppositeTwistEquiv eτ) :=
    { toFun := fun z ↦ (φ z.unop).unop, map_one' := by simp, map_zero' := by simp
      map_mul' := fun _ _ ↦ by rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
      map_add' := fun _ _ ↦ by rw [MulOpposite.unop_add, map_add, MulOpposite.unop_add]
      commutes' := fun _ ↦ by
        rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op, AlgHom.commutes,
          MulOpposite.algebraMap_apply, MulOpposite.unop_op] }
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext
      (fun x ↦ by
        change (φ (bwd (C x)).unop).unop = C x; rw [liftAlgHom_C]
        change (φ (C x.unop)).unop = C x; rw [liftAlgHom_C]; exact congr_arg C x.op_unop)
      (by change (φ (bwd y).unop).unop = y; rw [liftAlgHom_y]
          change (φ y).unop = y; rw [liftAlgHom_y]; rfl))
    (AlgHom.ext <| MulOpposite.rec' fun p ↦ MulOpposite.unop_injective <| by
      let bwdOp : SkewLaurent eτ →ₐ[k] SkewLaurent eτ :=
        { toFun := fun z ↦ (bwd (φ z).unop).unop, map_one' := by simp, map_zero' := by simp
          map_mul' := fun _ _ ↦ by
            rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
          map_add' := fun _ _ ↦ by
            rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add]
          commutes' := fun _ ↦ by
            rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
              AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op] }
      have hcomp : bwdOp = AlgHom.id k (SkewLaurent eτ) := algHom_ext
        (fun a ↦ by change (bwd (φ (C a)).unop).unop = C a; rw [liftAlgHom_C]
                    change (bwd (C (MulOpposite.op a))).unop = C a; rw [liftAlgHom_C]; rfl)
        (by change (bwd (φ y).unop).unop = y; rw [liftAlgHom_y]
            change (bwd y).unop = y; rw [liftAlgHom_y]; rfl)
      exact AlgHom.congr_fun hcomp p)
@[simp, grind =] theorem mulOppositeAlgEquiv_op_C (a : R) :
    mulOppositeAlgEquiv eτ (MulOpposite.op (C a)) = C (MulOpposite.op a) := by
  simp [mulOppositeAlgEquiv]
@[simp, grind =] theorem mulOppositeAlgEquiv_op_y :
    mulOppositeAlgEquiv eτ (MulOpposite.op y) = y := by simp [mulOppositeAlgEquiv]
@[simp, grind =] theorem mulOppositeAlgEquiv_symm_C (x : Rᵐᵒᵖ) :
    (mulOppositeAlgEquiv eτ).symm (C x) = MulOpposite.op (C x.unop) := by
  rw [AlgEquiv.symm_apply_eq, mulOppositeAlgEquiv_op_C, MulOpposite.op_unop]
@[simp, grind =] theorem mulOppositeAlgEquiv_symm_y :
    (mulOppositeAlgEquiv eτ).symm y = MulOpposite.op y := by
  rw [AlgEquiv.symm_apply_eq, mulOppositeAlgEquiv_op_y]
end Opposite

/-! ### 2. Support bounds, domain, units, Noetherianity, PID, and Goldie quotient -/
section DomainAndUnits
variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {eτ : R ≃ₐ[k] R}
theorem support_mul_subset (p q : SkewLaurent eτ) :
    ∀ k ∈ (p * q).support, ∃ m ∈ p.support, ∃ n ∈ q.support, m + n = k := fun k hk ↦ by
  rw [mem_support_iff, coeff_mul] at hk
  obtain ⟨m, hm, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact ⟨m, hm, k - m, mem_support_iff.mpr fun h0 ↦ hterm (by rw [h0, map_zero, mul_zero]),
    by omega⟩
theorem coeff_mul_max_add_max {p q : SkewLaurent eτ} (hp : p.support.Nonempty)
    (hq : q.support.Nonempty) : (p * q).coeff (p.support.max' hp + q.support.max' hq) = p.coeff
    (p.support.max' hp) * (eτ ^ p.support.max' hp) (q.coeff (q.support.max' hq)) := by
  rw [coeff_mul, Finset.sum_eq_single (p.support.max' hp)]; · rw [add_sub_cancel_left]
  · intro m hm hne; have hlt : m < p.support.max' hp := lt_of_le_of_ne (Finset.le_max' _ m hm) hne
    have hq0 : q.coeff (p.support.max' hp + q.support.max' hq - m) = 0 := by
      by_contra hnz; have := Finset.le_max' _ _ (mem_support_iff.mpr hnz); omega
    rw [hq0, map_zero, mul_zero]
  · exact fun habs ↦ (habs (Finset.max'_mem _ hp)).elim
theorem coeff_mul_min_add_min {p q : SkewLaurent eτ} (hp : p.support.Nonempty)
    (hq : q.support.Nonempty) : (p * q).coeff (p.support.min' hp + q.support.min' hq) = p.coeff
    (p.support.min' hp) * (eτ ^ p.support.min' hp) (q.coeff (q.support.min' hq)) := by
  rw [coeff_mul, Finset.sum_eq_single (p.support.min' hp)]; · rw [add_sub_cancel_left]
  · intro m hm hne; have hgt := lt_of_le_of_ne (Finset.min'_le _ m hm) hne.symm
    have hq0 : q.coeff (p.support.min' hp + q.support.min' hq - m) = 0 := by
      by_contra hnz; have := Finset.min'_le _ _ (mem_support_iff.mpr hnz); omega
    rw [hq0, map_zero, mul_zero]
  · exact fun habs ↦ (habs (Finset.min'_mem _ hp)).elim
private lemma mul_extreme_ne_zero [NoZeroDivisors R] {p q : SkewLaurent eτ} (i j : ℤ)
    (hi : i ∈ p.support) (hj : j ∈ q.support) : p.coeff i * (eτ ^ i) (q.coeff j) ≠ 0 :=
  mul_ne_zero (mem_support_iff.mp hi) fun h0 ↦
    mem_support_iff.mp hj ((eτ ^ i).injective (h0.trans (map_zero _).symm))
instance instNoZeroDivisors [NoZeroDivisors R] : NoZeroDivisors (SkewLaurent eτ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {p q} hpq := by
    by_contra h; push Not at h; rcases h with ⟨hp0, hq0⟩
    have hp := support_nonempty_iff.mpr hp0; have hq := support_nonempty_iff.mpr hq0
    have hprod : (p * q).coeff (p.support.max' hp + q.support.max' hq) ≠ 0 := by
      rw [coeff_mul_max_add_max hp hq]
      exact mul_extreme_ne_zero _ _ (Finset.max'_mem _ hp) (Finset.max'_mem _ hq)
    rw [hpq, coeff_zero] at hprod; exact hprod rfl
instance instIsDomain [IsDomain R] : IsDomain (SkewLaurent eτ) := NoZeroDivisors.to_isDomain _
theorem max_support_mul [NoZeroDivisors R] {p q : SkewLaurent eτ} (hp : p.support.Nonempty)
    (hq : q.support.Nonempty) (hpq : (p * q).support.Nonempty) :
    (p * q).support.max' hpq = p.support.max' hp + q.support.max' hq := by
  refine le_antisymm (Finset.max'_le _ _ _ fun k hk ↦ ?_) (Finset.le_max' _ _ ?_)
  · obtain ⟨m, hm, n, hn, rfl⟩ := support_mul_subset p q k hk
    exact add_le_add (Finset.le_max' _ m hm) (Finset.le_max' _ n hn)
  · rw [mem_support_iff, coeff_mul_max_add_max hp hq]
    exact mul_extreme_ne_zero _ _ (Finset.max'_mem _ hp) (Finset.max'_mem _ hq)
theorem min_support_mul [NoZeroDivisors R] {p q : SkewLaurent eτ} (hp : p.support.Nonempty)
    (hq : q.support.Nonempty) (hpq : (p * q).support.Nonempty) :
    (p * q).support.min' hpq = p.support.min' hp + q.support.min' hq := by
  refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun k hk ↦ ?_)
  · rw [mem_support_iff, coeff_mul_min_add_min hp hq]
    exact mul_extreme_ne_zero _ _ (Finset.min'_mem _ hp) (Finset.min'_mem _ hq)
  · obtain ⟨m, hm, n, hn, rfl⟩ := support_mul_subset p q k hk
    exact add_le_add (Finset.min'_le _ m hm) (Finset.min'_le _ n hn)
theorem eq_monomial_of_max_eq_min {t : SkewLaurent eτ} (ht : t.support.Nonempty)
    (h : t.support.max' ht = t.support.min' ht) :
    t = monomial (t.support.min' ht) (t.coeff (t.support.min' ht)) := by
  ext k; rw [coeff_monomial]; by_cases hk : t.support.min' ht = k; · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun habs ↦ (hk habs).elim]
    by_contra hnz; have hmem := mem_support_iff.mpr hnz
    have := Finset.min'_le _ k hmem; have := Finset.le_max' _ k hmem; omega
private lemma mul_support_bounds [NoZeroDivisors R] {p q r : SkewLaurent eτ} (hpq : p * q = r)
    (hr : r.support.Nonempty) : ∃ (hp : p.support.Nonempty) (hq : q.support.Nonempty),
    r.support.max' hr = p.support.max' hp + q.support.max' hq ∧ r.support.min' hr = p.support.min'
    hp + q.support.min' hq := by
  have hp : p.support.Nonempty := support_nonempty_iff.mpr fun h0 ↦
    support_nonempty_iff.mp hr (by rw [← hpq, h0, zero_mul])
  have hq : q.support.Nonempty := support_nonempty_iff.mpr fun h0 ↦
    support_nonempty_iff.mp hr (by rw [← hpq, h0, mul_zero])
  subst hpq; exact ⟨hp, hq, max_support_mul hp hq hr, min_support_mul hp hq hr⟩
/-- Over a domain `R`, `t : SkewLaurent eτ` is a unit iff `t = monomial n u` for some `u : Rˣ` and
`n : ℤ`. -/
theorem isUnit_iff [IsDomain R] {t : SkewLaurent eτ} :
    IsUnit t ↔ ∃ (u : Rˣ) (n : ℤ), t = monomial n (u : R) := by
  refine ⟨?_, fun ⟨u, n, hu⟩ ↦ ?_⟩
  · rintro ⟨⟨t, s, hts, hst⟩, rfl⟩
    have h1 : (1 : SkewLaurent eτ).support.Nonempty := support_nonempty_iff.mpr one_ne_zero
    have h1_sub : ∀ k ∈ (1 : SkewLaurent eτ).support, k = 0 := fun k hk ↦ by
      rw [mem_support_iff, coeff_one] at hk
      by_contra hk0; exact hk (ite_eq_right_iff.mpr fun h0 ↦ (hk0 h0.symm).elim)
    obtain ⟨ht, hs, hmax, hmin⟩ := mul_support_bounds hts h1
    rw [h1_sub _ (Finset.max'_mem _ h1)] at hmax; rw [h1_sub _ (Finset.min'_mem _ h1)] at hmin
    have := Finset.min'_le _ _ (Finset.max'_mem _ ht)
    have := Finset.min'_le _ _ (Finset.max'_mem _ hs)
    let n : ℤ := t.support.min' ht; have hsn : s.support.min' hs = -n := by omega
    have ht_mon : t = monomial n (t.coeff n) := eq_monomial_of_max_eq_min ht (by omega)
    have hs_mon : s = monomial (-n) (s.coeff (-n)) := by
      simpa [hsn] using eq_monomial_of_max_eq_min hs (by omega)
    have hmul1 : t.coeff n * (eτ ^ n) (s.coeff (-n)) = 1 := by
      have hc := congr_arg (fun x ↦ x.coeff 0) hts
      rw [ht_mon, hs_mon, monomial_mul_monomial, add_neg_cancel, coeff_monomial, coeff_one] at hc
      simpa using hc
    have hmul2 : (eτ ^ n) (s.coeff (-n)) * t.coeff n = 1 := by
      have hc := congr_arg (fun x ↦ x.coeff 0) hst
      rw [hs_mon, ht_mon, monomial_mul_monomial, neg_add_cancel, coeff_monomial, coeff_one] at hc
      have hmap := congr_arg (eτ ^ n) (show s.coeff (-n) * (eτ ^ (-n)) (t.coeff n) = 1 by
        simpa using hc)
      rwa [map_mul, map_one, ← AlgEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        AlgEquiv.one_apply] at hmap
    exact ⟨⟨t.coeff n, (eτ ^ n) (s.coeff (-n)), hmul1, hmul2⟩, n, ht_mon⟩
  · subst hu; rw [← C_mul_yUnit_zpow]; exact (CRingHom.isUnit_map u.isUnit).mul (yUnit ^ n).isUnit
end DomainAndUnits
section NoetherianAndPID
instance instIsNoetherianRing {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [IsNoetherianRing R] (eτ : R ≃ₐ[k] R) : IsNoetherianRing (SkewLaurent eτ) :=
  have : IsNoetherianRing (TauCeti.OreExtension eτ.toAlgHom 0) :=
    TauCeti.OreExtension.isNoetherianRing_of_bijective eτ.bijective
  isLeftOreLocalization_toLaurentAlgHom.isNoetherianRing
instance instIsNoetherianRingMulOpposite {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [IsNoetherianRing Rᵐᵒᵖ] (eτ : R ≃ₐ[k] R) : IsNoetherianRing (SkewLaurent eτ)ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv (SkewLaurent (oppositeTwistEquiv eτ))
    (mulOppositeAlgEquiv eτ).toRingEquiv.symm
instance instIsPrincipalIdealRing {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
    (eτ : D ≃ₐ[k] D) : IsPrincipalIdealRing (SkewLaurent eτ) where
  principal I := by
    let J := Ideal.comap (toLaurentAlgHom eτ).toRingHom I
    obtain ⟨f, hf⟩ := IsPrincipalIdealRing.principal J
    refine ⟨⟨toLaurentAlgHom eτ f, le_antisymm (fun t ht ↦ ?_) ?_⟩⟩
    · obtain ⟨N, p, hp⟩ := exists_y_pow_mul_eq_toLaurentAlgHom t
      have hpJ : p ∈ J := by change toLaurentAlgHom eτ p ∈ I; rw [← hp]; exact I.mul_mem_left _ ht
      rw [hf, Ideal.mem_span_singleton'] at hpJ; obtain ⟨s, rfl⟩ := hpJ
      rw [Ideal.mem_span_singleton']
      have hyInv_mul : (yInv : SkewLaurent eτ) ^ N * y ^ N = 1 := by
        rw [yInv_pow_eq_monomial, y_pow_eq_monomial, monomial_mul_monomial, neg_add_cancel,
          map_one, mul_one, one_def]
      exact ⟨yInv ^ N * toLaurentAlgHom eτ s, by
        rw [mul_assoc, ← map_mul, ← hp, ← mul_assoc, hyInv_mul, one_mul]⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      change f ∈ J; rw [hf]; exact Ideal.subset_span (Set.mem_singleton f)
instance instIsPrincipalIdealRingMulOpposite {k D : Type*} [CommSemiring k] [DivisionRing D]
    [Algebra k D] (eτ : D ≃ₐ[k] D) : IsPrincipalIdealRing (SkewLaurent eτ)ᵐᵒᵖ := by
  let e := (mulOppositeAlgEquiv eτ).toRingEquiv.symm; refine ⟨fun I ↦ ?_⟩
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.comap e.toRingHom I)
  refine ⟨⟨e g, le_antisymm (fun x hx ↦ ?_) ?_⟩⟩
  · have hx' : e.symm x ∈ Ideal.comap e.toRingHom I := by
      change e (e.symm x) ∈ I; rwa [e.apply_symm_apply]
    rw [hg, Ideal.mem_span_singleton'] at hx'; obtain ⟨s, hs⟩ := hx'
    rw [Ideal.mem_span_singleton']; exact ⟨e s, by rw [← map_mul, hs, e.apply_symm_apply]⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (hg ▸ Ideal.subset_span (Set.mem_singleton g) : g ∈ Ideal.comap e.toRingHom I)
instance instOreSetNonZeroDivisors {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
    (eτ : D ≃ₐ[k] D) : OreLocalization.OreSet (SkewLaurent eτ)⁰ := oreSetOfIsNoetherianDomain
end NoetherianAndPID
end SkewLaurent
section GoldieAndCenter
open OreLocalization SkewLaurent
variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
theorem isLeftOreLocalization_toGoldieQuotientSkewLaurent (eτ : D ≃ₐ[k] D)
    [OreSet (SkewLaurent eτ)⁰] : IsLeftOreLocalization (TauCeti.OreExtension eτ.toAlgHom 0)⁰
    ((numeratorRingHom : SkewLaurent eτ →+* GoldieQuotient (SkewLaurent eτ)).comp
    (toLaurentAlgHom eτ).toRingHom) := by
  let h := (numeratorRingHom : SkewLaurent eτ →+* GoldieQuotient (SkewLaurent eτ)).comp
      (toLaurentAlgHom eτ).toRingHom
  have hinj : Function.Injective h :=
    GoldieQuotient.numeratorRingHom_injective.comp toLaurentAlgHom_injective
  refine ⟨hinj, fun s ↦ IsUnit.mk0 (h s) fun hs0 ↦
      nonZeroDivisors.coe_ne_zero s (hinj (hs0.trans h.map_zero.symm)), fun q ↦ ?_⟩
  induction q using OreLocalization.ind with | _ t₁ t₂ =>
  obtain ⟨N₁, p₁, hp₁⟩ := exists_y_pow_mul_eq_toLaurentAlgHom t₁
  obtain ⟨N₂, p₂, hp₂⟩ := exists_y_pow_mul_eq_toLaurentAlgHom (t₂ : SkewLaurent eτ)
  let q₁ := TauCeti.OreExtension.X ^ N₂ * p₁; let q₂ := TauCeti.OreExtension.X ^ N₁ * p₂
  have hq₁ : (y : SkewLaurent eτ) ^ (N₁ + N₂) * t₁ = toLaurentAlgHom eτ q₁ := by
    rw [add_comm, pow_add, mul_assoc, hp₁]; simp [q₁]
  have hq₂ : (y : SkewLaurent eτ) ^ (N₁ + N₂) * (t₂ : SkewLaurent eτ) =
      toLaurentAlgHom eτ q₂ := by rw [pow_add, mul_assoc, hp₂]; simp [q₂]
  have hq₂_ne : q₂ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hq₂; exact nonZeroDivisors.coe_ne_zero t₂
      (((yUnit (eτ := eτ)).isUnit.pow (N₁ + N₂)).mul_right_eq_zero.mp hq₂)
  refine ⟨q₁, ⟨q₂, mem_nonZeroDivisors_of_ne_zero hq₂_ne⟩, ?_⟩
  change numeratorRingHom (toLaurentAlgHom eτ q₂) * (t₁ /ₒ t₂) =
    numeratorRingHom (toLaurentAlgHom eτ q₁)
  rw [← hq₂, ← hq₁, map_mul, map_mul, mul_assoc, GoldieQuotient.numeratorRingHom_mul_oreDiv]
/-- Canonical $k$-algebra isomorphism identifying the Goldie division ring of `D[X; τ, 0]` with
that of `SkewLaurent eτ`. -/
def goldieQuotientOreEquivSkewLaurent (eτ : D ≃ₐ[k] D)
    [OreSet (TauCeti.OreExtension eτ.toAlgHom 0)⁰] [OreSet (SkewLaurent eτ)⁰] : GoldieQuotient
    (TauCeti.OreExtension eτ.toAlgHom 0) ≃ₐ[k] GoldieQuotient (SkewLaurent eτ) :=
  let hh := isLeftOreLocalization_toGoldieQuotientSkewLaurent eτ
  AlgEquiv.ofRingEquiv (f := hh.ringEquiv) fun c ↦ by
    change hh.ringEquiv (numeratorRingHom (algebraMap k _ c)) =
      numeratorRingHom (algebraMap k (SkewLaurent eτ) c)
    rw [hh.ringEquiv_numeratorRingHom, RingHom.comp_apply]
    exact congr_arg _ ((toLaurentAlgHom eτ).commutes c)
@[grind =] theorem goldieQuotientOreEquivSkewLaurent_numeratorRingHom (eτ : D ≃ₐ[k] D)
    [OreSet (TauCeti.OreExtension eτ.toAlgHom 0)⁰] [OreSet (SkewLaurent eτ)⁰]
    (p : TauCeti.OreExtension eτ.toAlgHom 0) : goldieQuotientOreEquivSkewLaurent eτ
    (numeratorRingHom p) = numeratorRingHom (toLaurentAlgHom eτ p) :=
  (isLeftOreLocalization_toGoldieQuotientSkewLaurent eτ).ringEquiv_numeratorRingHom p
theorem center_skewLaurent_eq_fixed_of_no_pow_inner (eτ : D ≃ₐ[k] D)
    (hno : ∀ n : ℤ, n ≠ 0 → ∀ u : Dˣ, ∃ d : D, (eτ ^ n) d ≠ (u : D)⁻¹ * d * (u : D))
    (t : SkewLaurent eτ) : t ∈ Subalgebra.center k (SkewLaurent eτ) ↔ ∃ c ∈ Subalgebra.center k D,
    eτ c = c ∧ t = C c := by
  rw [Subalgebra.mem_center_iff]; constructor
  · intro ht
    have hfix : ∀ m : ℤ, eτ (t.coeff m) = t.coeff m := fun m ↦ by
      have hy := congr_arg (fun x : SkewLaurent eτ ↦ x.coeff (m + 1)) (ht y)
      rwa [y_def, coeff_monomial_one_mul, coeff_mul_monomial_one, add_sub_cancel_right,
        zpow_one] at hy
    have hconj : ∀ (m : ℤ) (d : D), d * t.coeff m = t.coeff m * (eτ ^ m) d := fun m d ↦ by
      have hd := congr_arg (fun x : SkewLaurent eτ ↦ x.coeff m) (ht (C d))
      rwa [coeff_C_mul, coeff_mul_C] at hd
    have hzero : ∀ m : ℤ, m ≠ 0 → t.coeff m = 0 := fun m hm ↦ by
      by_contra hnz; obtain ⟨d, hd⟩ := hno m hm (Units.mk0 (t.coeff m) hnz); exact hd <| by
        change (eτ ^ m) d = (t.coeff m)⁻¹ * d * t.coeff m
        rw [mul_assoc, hconj m d, inv_mul_cancel_left₀ hnz]
    refine ⟨t.coeff 0, Subalgebra.mem_center_iff.mpr fun d ↦ by simpa using hconj 0 d, hfix 0, ?_⟩
    ext m; rw [coeff_C]; by_cases hm : 0 = m; · subst hm; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, hzero m (Ne.symm hm)]
  · rintro ⟨c, hc, hfix, rfl⟩
    have hc' := Subalgebra.mem_center_iff.mp hc
    have hsymm : eτ.symm c = c := eτ.injective (by rw [eτ.apply_symm_apply, hfix])
    have hzpow : ∀ m : ℤ, (eτ ^ m) c = c := fun m ↦ by induction m using Int.induction_on with
      | zero => simp | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix, ih]
      | pred n ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply,
          show (eτ⁻¹ : D ≃ₐ[k] D) c = eτ.symm c from rfl, hsymm, ih]
    intro p; induction p using induction_on with | zero => simp | add m a q _ _ ih =>
      rw [add_mul, mul_add, ih, add_left_inj, ← monomial_zero_left, monomial_mul_monomial,
        monomial_mul_monomial, add_zero, zero_add, zpow_zero, AlgEquiv.one_apply, hzpow m, hc' a]
end GoldieAndCenter

/-! ### 3. Simplicity criteria and centers of Goldie quotients -/
section DiffSimplicity
open OreLocalization TauCeti TauCeti.OreExtension
theorem mem_center_goldieQuotient_iff_of_isSimpleRing {R : Type*} [Ring R] [IsDomain R]
    [IsSimpleRing R] [OreSet R⁰] (z : GoldieQuotient R) : z ∈ Subring.center (GoldieQuotient R) ↔
    ∃ c ∈ Subring.center R, z = numeratorRingHom c := by
  constructor
  · intro hz
    let J : Ideal R :=
      { carrier := {b : R | ∃ a : R, numeratorRingHom b * z = numeratorRingHom a}
        add_mem' := fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦
          ⟨a₁ + a₂, by rw [map_add, add_mul, ha₁, ha₂, map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun {r _} ⟨a, ha⟩ ↦
          ⟨r * a, by rw [smul_eq_mul, map_mul, mul_assoc, ha, map_mul]⟩ }
    have hJ_two : J.IsTwoSided := ⟨fun {b} r ⟨a, ha⟩ ↦ ⟨a * r, by
      rw [map_mul, mul_assoc, Subring.mem_center_iff.mp hz (numeratorRingHom r), ← mul_assoc, ha,
        map_mul]⟩⟩
    have hJ_ne_bot : J ≠ ⊥ := by induction z using OreLocalization.ind with | _ a s =>
      have hsJ : (s : R) ∈ J := ⟨a, GoldieQuotient.numeratorRingHom_mul_oreDiv a s⟩
      intro hbot; rw [hbot, Ideal.mem_bot] at hsJ; exact nonZeroDivisors.coe_ne_zero s hsJ
    have hJ_top : J = ⊤ :=
      ((isSimpleRing_iff_isTwoSided_imp.mp inferInstance).2 J hJ_two).resolve_left hJ_ne_bot
    obtain ⟨c, hc⟩ : (1 : R) ∈ J := hJ_top ▸ Submodule.mem_top
    rw [map_one, one_mul] at hc; subst hc; refine ⟨c, Subring.mem_center_iff.mpr fun r ↦ ?_, rfl⟩
    exact GoldieQuotient.numeratorRingHom_injective <| by
      rw [map_mul, map_mul]; exact Subring.mem_center_iff.mp hz (numeratorRingHom r)
  · rintro ⟨c, hc, rfl⟩; exact GoldieQuotient.numeratorRingHom_mem_center hc
private lemma coeff_X_pow_mul_C_sub_one {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (δ : SigmaDerivation (AlgHom.id k R)) {m : ℕ} (hm : 0 < m) (d : R) : coeff
    ((X : TauCeti.OreExtension (AlgHom.id k R) δ) ^ m * C d) (m - 1) = m • δ d := by
  rw [X_pow_mul_C_id, finsetSum_coeff, Finset.sum_eq_single (m - 1)]
  · rw [coeff_smul, C_mul_X_pow_eq_monomial, coeff_monomial,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ← Nat.choose_symm (Nat.sub_le m 1),
      show m - (m - 1) = 1 by omega, Nat.choose_one_right, Function.iterate_one]
  · intro j _ hne; rw [coeff_smul, C_mul_X_pow_eq_monomial, coeff_monomial,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, smul_zero]
  · exact fun habs ↦ (habs (Finset.mem_range.mpr (by omega))).elim
private lemma coeff_oreExt_mul_C_sub_one {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]
    {δ : SigmaDerivation (AlgHom.id k D)} {q : TauCeti.OreExtension (AlgHom.id k D) δ}
    (hm_pos : 0 < q.natDegree) (hq1 : coeff q q.natDegree = 1) (d : D) : coeff (q * C d)
    (q.natDegree - 1) = coeff q (q.natDegree - 1) * d + q.natDegree • δ d := by
  set m := q.natDegree; have hsupp : q = ∑ i ∈ Finset.range (m + 1),
      monomial (σ := AlgHom.id k D) (δ := δ) i (coeff q i) := by
    ext n; rw [finsetSum_coeff]; by_cases hn : n ≤ m
    · rw [Finset.sum_eq_single n (fun i _ hin ↦ by simp [hin])
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim)]; simp
    · rw [Finset.sum_eq_zero fun i hi ↦ by
          simp [show i ≠ n from by have := Finset.mem_range.mp hi; omega],
        coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hn)]
  conv_lhs => rw [hsupp, Finset.sum_mul, finsetSum_coeff, Finset.sum_range_succ,
      show Finset.range m = insert (m - 1) (Finset.range (m - 1)) by
        ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
  have hlow : ∀ i ∈ Finset.range (m - 1), coeff (monomial (σ := AlgHom.id k D) (δ := δ) i
          (coeff q i) * C d) (m - 1) = 0 :=
    fun i hi ↦ coeff_eq_zero_of_natDegree_lt <| (natDegree_mul_le _ _).trans_lt <| by
      have := natDegree_monomial_le (σ := AlgHom.id k D) (δ := δ) i (coeff q i)
      have := Finset.mem_range.mp hi; simp only [natDegree_C, add_zero]; omega
  have hmid : coeff (monomial (σ := AlgHom.id k D) (δ := δ) (m - 1)
        (coeff q (m - 1)) * C d) (m - 1) = coeff q (m - 1) * d := by
    simpa using coeff_mul_add_eq_of_natDegree_le
      (p := monomial (σ := AlgHom.id k D) (δ := δ) (m - 1) (coeff q (m - 1)))
      (q := C d) (m := m - 1) (n := 0) (natDegree_monomial_le _ _) (by simp)
  rw [Finset.sum_eq_zero hlow, add_zero, hmid, hq1, ← X_pow_eq_monomial,
    coeff_X_pow_mul_C_sub_one δ hm_pos d]
/-- Over a division ring `D` over a characteristic-zero field `k`, `D[X; id, δ]` is simple
whenever the derivation `δ` is not inner. -/
theorem isSimpleRing_oreExtension_id_of_not_isInner {k D : Type*} [Field k] [CharZero k]
    [DivisionRing D] [Algebra k D] {δ : SigmaDerivation (AlgHom.id k D)}
    (hδ : ¬ δ.IsInner) : IsSimpleRing (TauCeti.OreExtension (AlgHom.id k D) δ) := by
  let R := TauCeti.OreExtension (AlgHom.id k D) δ
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI_two ↦ ?_⟩
  by_cases hI : I = ⊥; · exact Or.inl hI
  · right; obtain ⟨q, hq_monic, hIq⟩ := exists_monic_span_singleton_of_ne_bot hI
    have hqI : q ∈ I := hIq ▸ Ideal.subset_span (Set.mem_singleton q)
    by_cases hdeg0 : q.natDegree = 0
    · have hc0 : coeff q 0 = 1 := by rw [← hdeg0, ← leadingCoeff_def]; exact monic_iff.mp hq_monic
      rw [eq_C_coeff_zero_of_natDegree_eq_zero hdeg0, hc0, C_one] at hIq
      rw [hIq, Ideal.span_singleton_one]
    · exfalso; let m : ℕ := q.natDegree; have hm_pos : 0 < m := Nat.pos_of_ne_zero hdeg0
      have hqm1 : coeff q m = 1 := (by rw [← leadingCoeff_def]; exact monic_iff.mp hq_monic)
      have hmin : ∀ r : R, r ∈ I → r ≠ 0 → m ≤ r.natDegree := fun r hrI hr0 ↦ by
        rw [hIq, Ideal.mem_span_singleton'] at hrI; obtain ⟨s, rfl⟩ := hrI
        rw [hq_monic.natDegree_mul (left_ne_zero_of_mul hr0)]; exact Nat.le_add_left m s.natDegree
      have hcomm : ∀ d : D, q * C d = C d * q := fun d ↦ by
        let r : R := q * C d - C d * q
        have hrI : r ∈ I :=
          I.sub_mem (Ideal.IsTwoSided.mul_mem_of_left _ hqI) (I.mul_mem_left _ hqI)
        have hdeg_lt : ∀ n : ℕ, m ≤ n → coeff r n = 0 := fun n hn ↦ by
          rw [coeff_sub]; by_cases hnm : n = m
          · subst hnm; have h1 : coeff (q * C d) m = coeff q m * d := by
              simpa [m] using coeff_mul_add_eq_of_natDegree_le
                (p := q) (q := C d) (m := q.natDegree) (n := 0) le_rfl (by simp)
            rw [h1, coeff_C_mul, hqm1, one_mul, mul_one, sub_self]
          · have hgt : q.natDegree < n := lt_of_le_of_ne hn (Ne.symm hnm)
            rw [coeff_eq_zero_of_natDegree_lt
                ((natDegree_mul_le q _).trans_lt (by simpa using hgt)),
              coeff_eq_zero_of_natDegree_lt
                ((natDegree_mul_le _ q).trans_lt (by simpa using hgt)), sub_self]
        have hr_deg : r.natDegree < m := lt_of_le_of_lt
          (natDegree_le_iff.mpr fun n hn ↦ hdeg_lt n (by omega))
          (Nat.sub_lt hm_pos Nat.zero_lt_one)
        exact sub_eq_zero.mp (by by_contra hr_ne; exact not_le_of_gt hr_deg (hmin r hrI hr_ne))
      let a : D := -((m : k)⁻¹ • coeff q (m - 1))
      refine hδ (SigmaDerivation.isInner_iff.mpr ⟨a, ?_⟩)
      ext d; rw [SigmaDerivation.inner_id_apply]
      have hcd := congr_arg (fun x : R ↦ coeff x (m - 1)) (hcomm d)
      rw [coeff_oreExt_mul_C_sub_one hm_pos hqm1 d, coeff_C_mul] at hcd
      have hsmul : (m : k)⁻¹ • ((m : k) • δ d) = δ d :=
        inv_smul_smul₀ (Nat.cast_ne_zero.mpr hdeg0) (δ d)
      rw [Nat.cast_smul_eq_nsmul k m (δ d), eq_sub_of_add_eq' hcd, smul_sub] at hsmul
      calc a * d - d * a = (m : k)⁻¹ • (d * coeff q (m - 1)) -
              (m : k)⁻¹ • (coeff q (m - 1) * d) := by
            simp only [a, neg_mul, mul_neg, sub_neg_eq_add, smul_mul_assoc, mul_smul_comm]; abel
        _ = δ d := hsmul
theorem center_oreExtension_id_of_not_isInner {k D : Type*} [Field k] [CharZero k]
    [DivisionRing D] [Algebra k D] {δ : SigmaDerivation (AlgHom.id k D)} (hδ : ¬ δ.IsInner)
    (p : TauCeti.OreExtension (AlgHom.id k D) δ) : p ∈ Subring.center
    (TauCeti.OreExtension (AlgHom.id k D) δ) ↔ ∃ c ∈ Subring.center D, δ c = 0 ∧ p = C c := by
  constructor
  · intro hp
    have : IsSimpleRing (TauCeti.OreExtension (AlgHom.id k D) δ) :=
      isSimpleRing_oreExtension_id_of_not_isInner hδ
    by_cases hp0 : p = 0
    · subst hp0; exact ⟨0, Subring.zero_mem _, map_zero δ, (map_zero _).symm⟩
    · obtain ⟨⟨q, _⟩, hpq⟩ := (IsSimpleRing.isField_center
        (TauCeti.OreExtension (AlgHom.id k D) δ)).mul_inv_cancel
        (show (⟨p, hp⟩ : Subring.center (TauCeti.OreExtension (AlgHom.id k D) δ)) ≠ 0 from
          fun h0 ↦ hp0 (congr_arg Subtype.val h0))
      have hpq_val : p * q = 1 := congr_arg Subtype.val hpq
      have hdeg0 : p.natDegree = 0 := natDegree_eq_zero_of_isUnit (AlgHom.id k D).injective
        ⟨⟨p, q, hpq_val, (Subring.mem_center_iff.mp hp q).trans hpq_val⟩, rfl⟩
      let c := coeff p 0; have hc_eq := eq_C_coeff_zero_of_natDegree_eq_zero hdeg0
      refine ⟨c, Subring.mem_center_iff.mpr fun d ↦ ?_, ?_, hc_eq⟩
      · have hd := Subring.mem_center_iff.mp hp (C d)
        rw [hc_eq, ← C_mul, ← C_mul] at hd; exact C_injective hd
      · have hX := Subring.mem_center_iff.mp hp X; rw [hc_eq, X_mul_C_id] at hX
        exact C_injective ((add_left_cancel (hX.trans (add_zero _).symm)).trans (map_zero _).symm)
  · rintro ⟨c, hc, hδc, rfl⟩; rw [Subring.mem_center_iff]; intro q
    induction q using induction_on with | zero => simp | add n a r _ _ ih =>
      rw [add_mul, mul_add, ih, add_left_inj, ← C_mul_X_pow_eq_monomial]
      have hXc : ∀ m : ℕ, (X : TauCeti.OreExtension (AlgHom.id k D) δ) ^ m * C c =
          C c * X ^ m := fun m ↦ by induction m with | zero => simp | succ m ihm =>
          rw [pow_succ, mul_assoc, X_mul_C_id, hδc, map_zero, add_zero, ← mul_assoc, ihm,
            mul_assoc]
      rw [mul_assoc, hXc n, ← mul_assoc, ← C_mul, Subring.mem_center_iff.mp hc a, C_mul,
        mul_assoc]
theorem center_goldieQuotient_oreExtension_id {k D : Type*} [Field k] [CharZero k]
    [DivisionRing D] [Algebra k D] {δ : SigmaDerivation (AlgHom.id k D)} (hδ : ¬ δ.IsInner)
    [OreSet (TauCeti.OreExtension (AlgHom.id k D) δ)⁰]
    (z : GoldieQuotient (TauCeti.OreExtension (AlgHom.id k D) δ)) : z ∈ Subring.center
    (GoldieQuotient (TauCeti.OreExtension (AlgHom.id k D) δ)) ↔ ∃ c ∈ Subring.center D, δ c = 0 ∧
    z = numeratorRingHom (C c) := by
  have : IsSimpleRing (TauCeti.OreExtension (AlgHom.id k D) δ) :=
    isSimpleRing_oreExtension_id_of_not_isInner hδ
  rw [mem_center_goldieQuotient_iff_of_isSimpleRing]
  exact ⟨fun ⟨p, hp, hzp⟩ ↦ by
      obtain ⟨c, hc, hδc, rfl⟩ := (center_oreExtension_id_of_not_isInner hδ p).mp hp
      exact ⟨c, hc, hδc, hzp⟩,
    fun ⟨c, hc, hδc, hzc⟩ ↦ ⟨C c, (center_oreExtension_id_of_not_isInner hδ _).mpr
      ⟨c, hc, hδc, rfl⟩, hzc⟩⟩
end DiffSimplicity
section SkewSimplicity
open OreLocalization SkewLaurent
/-- Over a division ring `D`, `SkewLaurent eτ` is simple if no nonzero power of `eτ` is inner. -/
theorem isSimpleRing_skewLaurent_of_no_pow_inner {k D : Type*} [Field k] [DivisionRing D]
    [Algebra k D] (eτ : D ≃ₐ[k] D)
    (hno : ∀ n : ℤ, n ≠ 0 → ∀ u : Dˣ, ∃ d : D, (eτ ^ n) d ≠ (u : D)⁻¹ * d * (u : D)) :
    IsSimpleRing (SkewLaurent eτ) := by classical
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI_two ↦ ?_⟩
  by_cases hI : I = ⊥; · exact Or.inl hI
  · right; obtain ⟨t₀, ht₀I, ht₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    let P : ℕ → Prop := fun w ↦ ∃ (t : SkewLaurent eτ) (ht : t.support.Nonempty),
      t ∈ I ∧ (t.support.max' ht - t.support.min' ht).toNat = w
    have hP : ∃ w, P w := ⟨_, t₀, support_nonempty_iff.mpr ht₀0, ht₀I, rfl⟩
    let m : ℕ := Nat.find hP; obtain ⟨p₀, hp₀_ne, hp₀I, hp₀_w⟩ : P m := Nat.find_spec hP
    have hle_p₀ := Finset.min'_le _ _ (Finset.max'_mem _ hp₀_ne)
    let n₀ : ℤ := p₀.support.min' hp₀_ne
    have hc_min_ne : p₀.coeff n₀ ≠ 0 := mem_support_iff.mp (Finset.min'_mem _ hp₀_ne)
    by_cases hm0 : m = 0
    · exact Ideal.eq_top_of_isUnit_mem I hp₀I (isUnit_iff.mpr
        ⟨Units.mk0 (p₀.coeff n₀) hc_min_ne, n₀, eq_monomial_of_max_eq_min hp₀_ne (by omega)⟩)
    · exfalso; let q : SkewLaurent eτ := C (p₀.coeff n₀)⁻¹ * (p₀ * monomial (-n₀) 1)
      have hqI : q ∈ I := I.mul_mem_left _ (Ideal.IsTwoSided.mul_mem_of_left _ hp₀I)
      have hq_coeff : ∀ z : ℤ, q.coeff z = (p₀.coeff n₀)⁻¹ * p₀.coeff (z + n₀) := fun z ↦ by
        simp [q, sub_neg_eq_add]
      have hq0_eq_one : q.coeff 0 = 1 := by rw [hq_coeff, zero_add, inv_mul_cancel₀ hc_min_ne]
      have hmax_p₀ : p₀.support.max' hp₀_ne = n₀ + (m : ℤ) := by omega
      have hq_out : ∀ z : ℤ, (z < 0 ∨ (m : ℤ) < z) → q.coeff z = 0 := fun z hz ↦ by
        rw [hq_coeff]; have hpz : p₀.coeff (z + n₀) = 0 := by
          by_contra hnz; have hmem := mem_support_iff.mpr hnz
          have := Finset.min'_le _ _ hmem; have := Finset.le_max' _ _ hmem; omega
        rw [hpz, mul_zero]
      have hqm_ne : q.coeff (m : ℤ) ≠ 0 := by
        rw [hq_coeff, add_comm, ← hmax_p₀]
        exact mul_ne_zero (inv_ne_zero hc_min_ne) (mem_support_iff.mp (Finset.max'_mem _ hp₀_ne))
      obtain ⟨d, hd⟩ := hno (m : ℤ) (Nat.cast_ne_zero.mpr hm0)
        (Units.mk0 (q.coeff (m : ℤ)) hqm_ne)
      let r : SkewLaurent eτ := q * C d - C d * q
      have hrI : r ∈ I :=
        I.sub_mem (Ideal.IsTwoSided.mul_mem_of_left _ hqI) (I.mul_mem_left _ hqI)
      have hr_coeff : ∀ z : ℤ, r.coeff z = q.coeff z * (eτ ^ z) d - d * q.coeff z := fun z ↦ by
        simp [r]
      have hr_supp : ∀ z ∈ r.support, 1 ≤ z ∧ z ≤ (m : ℤ) := fun z hz ↦ by
        have hrz := mem_support_iff.mp hz; refine ⟨?_, ?_⟩
        · by_contra hlt; rcases lt_or_eq_of_le (show z ≤ 0 by omega) with hzneg | rfl
          · rw [hr_coeff, hq_out z (Or.inl hzneg), zero_mul, mul_zero, sub_self] at hrz
            exact hrz rfl
          · rw [hr_coeff, hq0_eq_one, zpow_zero, AlgEquiv.one_apply, one_mul, mul_one,
              sub_self] at hrz; exact hrz rfl
        · by_contra hgt
          rw [hr_coeff, hq_out z (Or.inr (lt_of_not_ge hgt)), zero_mul, mul_zero, sub_self] at hrz
          exact hrz rfl
      have hr_ne : r ≠ 0 := fun hr0 ↦ by
        have hrm := congr_arg (fun x : SkewLaurent eτ ↦ x.coeff (m : ℤ)) hr0
        rw [coeff_zero, hr_coeff] at hrm; exact hd <| by
          change (eτ ^ (m : ℤ)) d = (q.coeff (m : ℤ))⁻¹ * d * q.coeff (m : ℤ)
          rw [mul_assoc, ← sub_eq_zero.mp hrm, inv_mul_cancel_left₀ hqm_ne]
      have hr_s_ne := support_nonempty_iff.mpr hr_ne
      have := (hr_supp _ (Finset.min'_mem _ hr_s_ne)).1
      have := (hr_supp _ (Finset.max'_mem _ hr_s_ne)).2; exact not_le_of_gt
        (show (r.support.max' hr_s_ne - r.support.min' hr_s_ne).toNat < m by omega)
        (Nat.find_min' hP ⟨r, hr_s_ne, hrI, rfl⟩)
theorem center_goldieQuotient_skewLaurent {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]
    (eτ : D ≃ₐ[k] D)
    (hno : ∀ n : ℤ, n ≠ 0 → ∀ u : Dˣ, ∃ d : D, (eτ ^ n) d ≠ (u : D)⁻¹ * d * (u : D))
    [OreSet (SkewLaurent eτ)⁰] (z : GoldieQuotient (SkewLaurent eτ)) : z ∈ Subring.center
    (GoldieQuotient (SkewLaurent eτ)) ↔ ∃ c ∈ Subring.center D, eτ c = c ∧ z = numeratorRingHom
    (C c) := by
  have : IsSimpleRing (SkewLaurent eτ) := isSimpleRing_skewLaurent_of_no_pow_inner eτ hno
  rw [mem_center_goldieQuotient_iff_of_isSimpleRing]; constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨c, hc, hfix, rfl⟩ := (center_skewLaurent_eq_fixed_of_no_pow_inner eτ hno t).mp
      (Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp ht))
    exact ⟨c, Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hc), hfix, rfl⟩
  · rintro ⟨c, hc, hfix, rfl⟩
    have ht' := (center_skewLaurent_eq_fixed_of_no_pow_inner eτ hno (C c)).mpr
      ⟨c, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp hc), hfix, rfl⟩
    exact ⟨C c, Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp ht'), rfl⟩
theorem center_goldieQuotient_oreExtension_zero {k D : Type*} [Field k] [DivisionRing D]
    [Algebra k D] (eτ : D ≃ₐ[k] D)
    (hno : ∀ n : ℤ, n ≠ 0 → ∀ u : Dˣ, ∃ d : D, (eτ ^ n) d ≠ (u : D)⁻¹ * d * (u : D))
    [OreSet (TauCeti.OreExtension eτ.toAlgHom 0)⁰] [OreSet (SkewLaurent eτ)⁰]
    (z : GoldieQuotient (TauCeti.OreExtension eτ.toAlgHom 0)) : z ∈ Subring.center
    (GoldieQuotient (TauCeti.OreExtension eτ.toAlgHom 0)) ↔ ∃ c ∈ Subring.center D, eτ c = c ∧ z =
    numeratorRingHom (TauCeti.OreExtension.C c) := by
  let φ := goldieQuotientOreEquivSkewLaurent eτ
  have hz_iff : z ∈ Subring.center (GoldieQuotient (TauCeti.OreExtension eτ.toAlgHom 0)) ↔
      φ z ∈ Subring.center (GoldieQuotient (SkewLaurent eτ)) := by
    simp only [Subring.mem_center_iff]
    refine ⟨fun hz y ↦ ?_, fun hφz x ↦ φ.injective (by rw [map_mul, map_mul, hφz (φ x)])⟩
    obtain ⟨x, rfl⟩ := φ.surjective y; rw [← map_mul, ← map_mul, hz x]
  rw [hz_iff, center_goldieQuotient_skewLaurent eτ hno]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← toLaurentAlgHom_C (eτ := eτ) c,
    ← goldieQuotientOreEquivSkewLaurent_numeratorRingHom eτ (TauCeti.OreExtension.C c)]
  exact φ.injective.eq_iff
end SkewSimplicity

/-! ### 4. Jordan's fixed-unit conjugation theorem and simplicity characterization -/
section JordanTheorem
open SkewLaurent
private lemma exists_fixed_unit_conj_of_pos_pow_inner {k E : Type*} [Field k] [DivisionRing E]
    [Algebra k E] (eτ : E ≃ₐ[k] E) {m : ℕ} (hm : 0 < m) {w : Eˣ}
    (hw : ∀ d : E, (eτ ^ (m : ℤ)) d = (w : E)⁻¹ * d * (w : E)) : ∃ (u : Eˣ) (n : ℕ), 0 < n ∧ eτ
    (u : E) = (u : E) ∧ ∀ d : E, (eτ ^ (n : ℤ)) d = (u : E)⁻¹ * d * (u : E) := by classical
  have hw_nat : ∀ d : E, (eτ ^ m) d = (w : E)⁻¹ * d * (w : E) := fun d ↦ by
    simpa only [zpow_natCast] using hw d
  have hw_ne : (w : E) ≠ 0 := w.ne_zero
  have heτw_ne : eτ (w : E) ≠ 0 := fun h0 ↦ hw_ne (eτ.injective (h0.trans (map_zero _).symm))
  let c : E := eτ (w : E) * (w : E)⁻¹
  have hc_center : c ∈ Subring.center E := Subring.mem_center_iff.mpr fun d ↦ by
    have h1 := congr_arg eτ (hw_nat (eτ.symm d))
    rw [← AlgEquiv.mul_apply, ← pow_succ', pow_succ, AlgEquiv.mul_apply, eτ.apply_symm_apply,
      hw_nat d, map_mul, map_mul, map_inv₀, eτ.apply_symm_apply] at h1
    have h2 : d * eτ (w : E) = eτ (w : E) * (w : E)⁻¹ * d * (w : E) := by
      simpa [mul_assoc, mul_inv_cancel_left₀ heτw_ne] using congr_arg (eτ (w : E) * ·) h1.symm
    simpa [c, mul_assoc, mul_inv_cancel_right₀ hw_ne] using congr_arg (· * (w : E)⁻¹) h2
  have hcent : ∀ x ∈ Subring.center E, eτ x ∈ Subring.center E := fun x hx ↦
    Subring.mem_center_iff.mpr fun d ↦ by
      simpa [eτ.apply_symm_apply] using congr_arg eτ (Subring.mem_center_iff.mp hx (eτ.symm d))
  have hsymm_cent : ∀ x ∈ Subring.center E, eτ.symm x ∈ Subring.center E := fun x hx ↦
    Subring.mem_center_iff.mpr fun d ↦ by
      simpa [eτ.symm_apply_apply] using congr_arg eτ.symm (Subring.mem_center_iff.mp hx (eτ d))
  let _ : Field (Subring.center E) := (IsSimpleRing.isField_center E).toField
  let σ : Subring.center E ≃+* Subring.center E :=
    { toFun := fun x ↦ ⟨eτ x.1, hcent x.1 x.2⟩
      invFun := fun x ↦ ⟨eτ.symm x.1, hsymm_cent x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext (eτ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eτ.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul eτ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eτ x.1 y.1) }
  have hσ_mul : ∀ (f g : Subring.center E ≃+* Subring.center E) (x : Subring.center E),
      (f * g) x = f (g x) := fun _ _ _ ↦ rfl
  have hσ_one : ∀ x : Subring.center E, (1 : Subring.center E ≃+* Subring.center E) x = x :=
    fun _ ↦ rfl
  have hσ_pow : ∀ (j : ℕ) (x : Subring.center E), ((σ ^ j) x : E) = (eτ ^ j) x.1 := fun j x ↦ by
    induction j with | zero => rfl | succ j ih =>
      rw [pow_succ', pow_succ', hσ_mul, AlgEquiv.mul_apply]; exact congr_arg eτ ih
  let cZ : Subring.center E := ⟨c, hc_center⟩
  have hprod_mul : ∀ j : ℕ,
      ((∏ i ∈ Finset.range j, (σ ^ i) cZ : Subring.center E) : E) * (w : E) =
        (eτ ^ j) (w : E) := fun j ↦ by induction j with | zero => simp | succ j ih =>
      rw [Finset.prod_range_succ, Subring.coe_mul,
        Subring.mem_center_iff.mp ((σ ^ j) cZ).2 _, mul_assoc, ih, hσ_pow]
      change (eτ ^ j) (eτ (w : E) * (w : E)⁻¹) * (eτ ^ j) (w : E) = (eτ ^ (j + 1)) (w : E)
      rw [map_mul, map_inv₀, mul_assoc, inv_mul_cancel₀, mul_one, ← AlgEquiv.mul_apply,
        ← pow_succ]
      exact fun h0 ↦ hw_ne ((eτ ^ j).injective (h0.trans (map_zero _).symm))
  have hprod_m : ∏ i ∈ Finset.range m, (σ ^ i) cZ = 1 := Subtype.ext <| by
    have h1 := hprod_mul m; rw [hw_nat (w : E), inv_mul_cancel₀ hw_ne, one_mul] at h1
    exact mul_right_cancel₀ hw_ne (h1.trans (one_mul _).symm)
  have hσm : σ ^ m = 1 := RingEquiv.ext fun x ↦ Subtype.ext <| by
    rw [hσ_pow, hσ_one, hw_nat x.1, mul_assoc,
      ← Subring.mem_center_iff.mp x.2 (w : E), inv_mul_cancel_left₀ hw_ne]
  have hex_r : ∃ r : ℕ, 0 < r ∧ σ ^ r = 1 := ⟨m, hm, hσm⟩
  let r : ℕ := Nat.find hex_r; have hr_pos : 0 < r := (Nat.find_spec hex_r).1
  have hσr : σ ^ r = 1 := (Nat.find_spec hex_r).2
  have hr_dvd : r ∣ m := Nat.dvd_of_mod_eq_zero <| by
    have hrem : σ ^ (m % r) = 1 := by
      have h1 : σ ^ (r * (m / r)) * σ ^ (m % r) = 1 := by
        rw [← pow_add, Nat.div_add_mod m r]; exact hσm
      rwa [pow_mul, hσr, one_pow, one_mul] at h1
    by_contra hne; exact Nat.find_min hex_r (Nat.mod_lt m hr_pos) ⟨Nat.pos_of_ne_zero hne, hrem⟩
  obtain ⟨s, hs_eq⟩ := hr_dvd
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by rw [hs0, mul_zero] at hs_eq; omega
  let b : Subring.center E := cZ ^ s; have hb_prod : ∏ i ∈ Finset.range r, (σ ^ i) b = 1 := by
    have hblock : ∀ t : ℕ, ∏ k ∈ Finset.range (r * t), (σ ^ k) cZ =
        (∏ i ∈ Finset.range r, (σ ^ i) cZ) ^ t := fun t ↦ by
      induction t with | zero => simp | succ t iht =>
        rw [Nat.mul_succ, Finset.prod_range_add, iht, pow_succ]; congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_add, pow_mul, hσr, one_pow, one_mul]
    have hpow : (∏ i ∈ Finset.range r, (σ ^ i) cZ) ^ s = 1 := by
      rw [← hblock s, ← hs_eq]; exact hprod_m
    simpa only [b, map_pow, Finset.prod_pow] using hpow
  let β : ℕ → Subring.center E := fun i ↦ ∏ j ∈ Finset.range i, (σ ^ j) b
  have hβ0 : β 0 = 1 := by simp [β]
  have hβ_step : ∀ i : ℕ, b * σ (β i) = β (i + 1) := fun i ↦ by
    simp only [β, map_prod, Finset.prod_range_succ']; rw [pow_zero, hσ_one, mul_comm]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ', hσ_mul]
  let χ : Fin r → (Subring.center E →* Subring.center E) := fun i ↦ (σ ^ (i : ℕ)).toMonoidHom
  have hχ_inj : Function.Injective χ := fun i j hij ↦ by
    have hσeq : σ ^ (i : ℕ) = σ ^ (j : ℕ) := RingEquiv.ext fun x ↦ DFunLike.congr_fun hij x
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Nat.find_min hex_r (show (j : ℕ) - (i : ℕ) < r by omega) ⟨by omega, mul_left_cancel
        (by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one]; exact hσeq.symm)⟩
    · exact Nat.find_min hex_r (show (i : ℕ) - (j : ℕ) < r by omega) ⟨by omega, mul_left_cancel
        (by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one]; exact hσeq)⟩
  have hlin := (linearIndependent_monoidHom (Subring.center E) (Subring.center E)).comp χ hχ_inj
  have hex_a : ∃ a : Subring.center E, ∑ i : Fin r, β i * (σ ^ (i : ℕ)) a ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := (Fintype.linearIndependent_iff.mp hlin) (fun i : Fin r ↦ β i)
      (funext fun a ↦ by simpa [Finset.sum_apply, χ] using hall a) ⟨0, hr_pos⟩
    rw [hβ0] at h0; exact one_ne_zero h0
  obtain ⟨a, ha_ne⟩ := hex_a; let z : Subring.center E := ∑ i : Fin r, β i * (σ ^ (i : ℕ)) a
  have hbz : b * σ z = z := by
    have h1 : b * σ z = ∑ i ∈ Finset.range r, β (i + 1) * (σ ^ (i + 1)) a := by
      simp only [z, map_sum, Finset.mul_sum, map_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ b * (σ (β i) * σ ((σ ^ i) a))) r]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hβ_step i, ← hσ_mul, ← pow_succ']
    have hsucc := Finset.sum_range_succ' (fun i ↦ β i * (σ ^ i) a) r
    have hsucc2 := Finset.sum_range_succ (fun i ↦ β i * (σ ^ i) a) r
    have htop : β r * (σ ^ r) a = β 0 * (σ ^ 0) a := by
      rw [show β r = 1 from hb_prod, hβ0, hσr, pow_zero]
    rw [htop] at hsucc2; rw [h1, add_right_cancel (hsucc.symm.trans hsucc2),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ β i * (σ ^ i) a) r]
  have hz_E_ne : (z : E) ≠ 0 := fun h0 ↦ ha_ne (Subtype.ext h0)
  let u : Eˣ := Units.mk0 ((z : E) * ((w ^ s : Eˣ) : E)) (mul_ne_zero hz_E_ne (w ^ s).ne_zero)
  have heτ_ws : eτ (((w ^ s : Eˣ) : E)) = c ^ s * ((w ^ s : Eˣ) : E) := by
    have heτw : eτ (w : E) = c * (w : E) := by
      simp only [c, mul_assoc, inv_mul_cancel₀ hw_ne, mul_one]
    rw [Units.val_pow_eq_pow_val, map_pow, heτw,
      Commute.mul_pow (Subring.mem_center_iff.mp hc_center (w : E)).symm s]
  have heτ_u : eτ (u : E) = (u : E) := by
    have hbz_E : c ^ s * eτ (z : E) = (z : E) := by
      simpa [b, cZ, σ] using congr_arg Subtype.val hbz
    change eτ ((z : E) * ((w ^ s : Eˣ) : E)) = (z : E) * ((w ^ s : Eˣ) : E)
    rw [map_mul, heτ_ws, ← mul_assoc,
      Subring.mem_center_iff.mp (Subring.pow_mem _ hc_center s) (eτ (z : E)), hbz_E]
  refine ⟨u, m * s, Nat.mul_pos hm hs_pos, heτ_u, fun d ↦ ?_⟩
  have hpow_ms : ∀ t : ℕ, (eτ ^ (m * t)) d = ((w ^ t : Eˣ) : E)⁻¹ * d * ((w ^ t : Eˣ) : E) :=
    fun t ↦ by induction t with | zero => simp | succ t iht =>
      rw [Nat.mul_succ, add_comm, pow_add, AlgEquiv.mul_apply, hw_nat, iht, pow_succ,
        Units.val_mul, mul_inv_rev]; simp only [mul_assoc]
  rw [zpow_natCast, hpow_ms s]
  change ((w ^ s : Eˣ) : E)⁻¹ * d * ((w ^ s : Eˣ) : E) =
    ((z : E) * ((w ^ s : Eˣ) : E))⁻¹ * d * ((z : E) * ((w ^ s : Eˣ) : E))
  have hz_conj : (z : E)⁻¹ * d * (z : E) = d := by
    rw [mul_assoc, Subring.mem_center_iff.mp z.2 d, ← mul_assoc, inv_mul_cancel₀ hz_E_ne, one_mul]
  calc ((w ^ s : Eˣ) : E)⁻¹ * d * ((w ^ s : Eˣ) : E)
      = ((w ^ s : Eˣ) : E)⁻¹ * ((z : E)⁻¹ * d * (z : E)) * ((w ^ s : Eˣ) : E) := by rw [hz_conj]
    _ = ((z : E) * ((w ^ s : Eˣ) : E))⁻¹ * d * ((z : E) * ((w ^ s : Eˣ) : E)) := by
        rw [mul_inv_rev]; simp only [mul_assoc]
/-- **Jordan's Fixed-Unit Conjugation Theorem**: if `eτ ^ m` ($m \neq 0$) is inner on a division
ring `E`, then some positive power `eτ ^ n` ($n > 0$) is conjugation by a $\tau$-fixed unit `u`.
-/
theorem exists_fixed_unit_conj_of_pow_inner {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
    (eτ : E ≃ₐ[k] E) {m : ℤ} (hm : m ≠ 0) {w : Eˣ}
    (hw : ∀ d : E, (eτ ^ m) d = (w : E)⁻¹ * d * (w : E)) : ∃ (u : Eˣ) (n : ℕ), 0 < n ∧ eτ (u : E)
    = (u : E) ∧ ∀ d : E, (eτ ^ (n : ℤ)) d = (u : E)⁻¹ * d * (u : E) := by
  rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
  · obtain ⟨m', hm'_eq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    refine exists_fixed_unit_conj_of_pos_pow_inner eτ (m := m') (by omega) (w := w⁻¹) fun d ↦ ?_
    have h2 := hw ((eτ ^ (-m)) d)
    rw [← AlgEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, AlgEquiv.one_apply] at h2
    rw [← hm'_eq, Units.val_inv_eq_inv_val, inv_inv]
    simpa [mul_assoc, mul_inv_cancel_left₀ w.ne_zero, mul_inv_cancel_right₀ w.ne_zero] using
      congr_arg (fun x ↦ (w : E) * x * (w : E)⁻¹) h2.symm
  · obtain ⟨m', hm'_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm_pos)
    rw [hm'_eq] at hw; exact exists_fixed_unit_conj_of_pos_pow_inner eτ (by omega) hw
theorem not_isSimpleRing_skewLaurent_of_pow_inner {k E : Type*} [Field k] [DivisionRing E]
    [Algebra k E] (eτ : E ≃ₐ[k] E) {m : ℤ} (hm : m ≠ 0) {w : Eˣ}
    (hw : ∀ d : E, (eτ ^ m) d = (w : E)⁻¹ * d * (w : E)) : ¬ IsSimpleRing (SkewLaurent eτ) := by
  obtain ⟨u, n, hn_pos, hu_fix, hu_conj⟩ := exists_fixed_unit_conj_of_pow_inner eτ hm hw
  let z : SkewLaurent eτ := 1 - monomial (n : ℤ) (u : E)
  have hz_center : z ∈ Subring.center (SkewLaurent eτ) := Subring.mem_center_iff.mpr fun p ↦ by
    have hz_y : y * z = z * y := by simp [z, mul_sub, sub_mul, y_def, hu_fix, add_comm]
    have hz_yInv : yInv * z = z * yInv := by
      have hu_symm : eτ.symm (u : E) = (u : E) :=
        eτ.injective (by rw [eτ.apply_symm_apply, hu_fix])
      simp [z, mul_sub, sub_mul, yInv_def,
        show (eτ⁻¹ : E ≃ₐ[k] E) (u : E) = eτ.symm (u : E) from rfl, hu_symm, add_comm]
    have hz_C : ∀ a : E, C a * z = z * C a := fun a ↦ by
      simp only [z, mul_sub, sub_mul, mul_one, one_mul, ← monomial_zero_left,
        monomial_mul_monomial, zero_add, add_zero, zpow_zero, AlgEquiv.one_apply, hu_conj a]
      congr 2; simp only [mul_assoc, mul_inv_cancel_left₀ u.ne_zero]
    induction p using induction_on with | zero => simp | add l a q _ _ ih =>
      rw [add_mul, mul_add, ih, add_left_inj, ← C_mul_yUnit_zpow, mul_assoc]
      have hz_ypow : ∀ l' : ℤ, ((yUnit ^ l' : (SkewLaurent eτ)ˣ) : SkewLaurent eτ) * z =
          z * ((yUnit ^ l' : (SkewLaurent eτ)ˣ) : SkewLaurent eτ) := fun l' ↦ by
        induction l' using Int.induction_on with
        | zero => simp
        | succ t iht => rw [zpow_add_one, Units.val_mul, mul_assoc, val_yUnit, hz_y, ← mul_assoc,
            iht, mul_assoc]
        | pred t iht => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, mul_assoc,
            val_inv_yUnit, hz_yInv, ← mul_assoc, iht, mul_assoc]
      rw [hz_ypow l, ← mul_assoc, hz_C a, mul_assoc]
  let I : Ideal (SkewLaurent eτ) := Ideal.span {z}
  have hI_two : I.IsTwoSided := ⟨fun {x} r hx ↦ by
    rw [Ideal.mem_span_singleton'] at hx ⊢; obtain ⟨s, rfl⟩ := hx
    exact ⟨s * r, by rw [mul_assoc, Subring.mem_center_iff.mp hz_center r, ← mul_assoc]⟩⟩
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos; have h0n : (0 : ℤ) ≠ (n : ℤ) := (by omega)
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ by
    have hz0 : z = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton z))
    have hc := congr_arg (fun x : SkewLaurent eτ ↦ x.coeff 0) hz0; simp [z, hn_ne] at hc
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : _) ∈ I)
    obtain ⟨v, k, hzk⟩ := isUnit_iff.mp
      ⟨⟨z, s, (Subring.mem_center_iff.mp hz_center s).symm.trans hs, hs⟩, rfl⟩
    have h0 := congr_arg (fun x : SkewLaurent eτ ↦ x.coeff 0) hzk
    have hn := congr_arg (fun x : SkewLaurent eτ ↦ x.coeff (n : ℤ)) hzk; by_cases hk0 : k = 0
    · subst hk0; simp [z, h0n] at hn
    · simp [z, hn_ne, hk0] at h0
  intro hsimple; rcases (isSimpleRing_iff_isTwoSided_imp.mp hsimple).2 I hI_two with hbot | htop
  · exact hI_ne_bot hbot
  · exact hI_ne_top htop
/-- **Jordan's Simplicity Criterion**: `SkewLaurent eτ` over a division ring `E` is simple iff no
nonzero integer power of `eτ` is inner on `E`. -/
theorem isSimpleRing_skewLaurent_iff {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
    (eτ : E ≃ₐ[k] E) : IsSimpleRing (SkewLaurent eτ) ↔ ∀ n : ℤ, n ≠ 0 → ∀ u : Eˣ, ∃ d : E,
    (eτ ^ n) d ≠ (u : E)⁻¹ * d * (u : E) := ⟨fun h n hn u ↦ by
    by_contra hp; push Not at hp; exact not_isSimpleRing_skewLaurent_of_pow_inner eτ hn hp h,
  isSimpleRing_skewLaurent_of_no_pow_inner eτ⟩
end JordanTheorem

/-! ### 5. The Cozzens–Osofsky theorem on simple right modules -/
section CozzensOsofsky
open SkewLaurent MulOpposite
/-- The Frobenius `ZMod p`-algebra automorphism `x ↦ x ^ p` on an algebraically closed field `K`
of prime characteristic `p`. -/
def frobeniusAlgEquiv (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] [IsAlgClosed K] : K ≃ₐ[ZMod p] K :=
  let _ : ExpChar K p := ExpChar.prime (Fact.out : p.Prime); let f : K →+* K := frobenius K p
  AlgEquiv.ofBijective
    ({ toFun := f, map_one' := f.map_one, map_mul' := f.map_mul, map_zero' := f.map_zero
       map_add' := f.map_add, commutes' := fun c ↦ by
         change (algebraMap (ZMod p) K c) ^ p = algebraMap (ZMod p) K c
         rw [← map_pow, ZMod.pow_card] } : K →ₐ[ZMod p] K)
    ⟨f.injective, fun x ↦ IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos⟩
@[simp, grind =] theorem frobeniusAlgEquiv_apply (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] (x : K) :
    frobeniusAlgEquiv K p x = x ^ p := by
  let _ : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  dsimp [frobeniusAlgEquiv]; exact frobenius_def p x
@[simp, grind =] theorem frobeniusAlgEquiv_pow_apply (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] (n : ℕ) (x : K) :
    ((frobeniusAlgEquiv K p ^ n) : K ≃ₐ[ZMod p] K) x = x ^ (p ^ n) := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, frobeniusAlgEquiv_apply, ← pow_mul, ← pow_succ]
private lemma mem_rightSpan_singleton_iff {R : Type*} [Ring R] (a x : R) :
    x ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) ↔ ∃ r : R, a * r = x := by
  rw [Submodule.mem_span_singleton]; exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.unop, hr⟩, fun ⟨r, hr⟩ ↦ ⟨op r, hr⟩⟩
private lemma exists_rightSpan_singleton_of_skewLaurent {k D : Type*} [CommSemiring k]
    [DivisionRing D] [Algebra k D] (eτ : D ≃ₐ[k] D)
    (J : Submodule (SkewLaurent eτ)ᵐᵒᵖ (SkewLaurent eτ)) : ∃ g : SkewLaurent eτ, J =
    Submodule.span (SkewLaurent eτ)ᵐᵒᵖ ({g} : Set (SkewLaurent eτ)) := by
  let J' : Ideal (SkewLaurent eτ)ᵐᵒᵖ :=
    J.comap (opLinearEquiv (SkewLaurent eτ)ᵐᵒᵖ).symm.toLinearMap
  obtain ⟨g', hg'⟩ := IsPrincipalIdealRing.principal J'
  refine ⟨g'.unop, ?_⟩; ext x; rw [mem_rightSpan_singleton_iff]
  change op x ∈ J' ↔ _; rw [hg', Ideal.mem_span_singleton']
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.unop, congr_arg unop hs⟩, fun ⟨r, hr⟩ ↦ ⟨op r, congr_arg op hr⟩⟩
private lemma eq_top_of_rightSpan_unit {k D : Type*} [CommSemiring k] [DivisionRing D]
    [Algebra k D] {eτ : D ≃ₐ[k] D} {J : Submodule (SkewLaurent eτ)ᵐᵒᵖ (SkewLaurent eτ)}
    {g : SkewLaurent eτ} (hJ : J = Submodule.span (SkewLaurent eτ)ᵐᵒᵖ ({g} : Set _))
    (hg : g.support.Nonempty) (hw : g.support.max' hg = g.support.min' hg) : J = ⊤ := by
  let n := g.support.min' hg
  obtain ⟨u, hu⟩ := isUnit_iff.mpr ⟨Units.mk0 (g.coeff n)
    (mem_support_iff.mp (Finset.min'_mem _ hg)), n, eq_monomial_of_max_eq_min hg hw⟩
  rw [eq_top_iff]; intro x _; rw [hJ, mem_rightSpan_singleton_iff]
  exact ⟨(↑u⁻¹ : SkewLaurent eτ) * x, by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]⟩
private lemma y_sub_one_bounds {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
    (eτ : D ≃ₐ[k] D) : ∃ hy1 : (y - 1 : SkewLaurent eτ).support.Nonempty,
    (y - 1 : SkewLaurent eτ).support.min' hy1 = 0 ∧
      (y - 1 : SkewLaurent eτ).support.max' hy1 = 1 := by
  have hsupp : ∀ z ∈ (y - 1 : SkewLaurent eτ).support, z = 0 ∨ z = 1 := fun z hz ↦ by
    rw [mem_support_iff, coeff_sub, y_def, coeff_monomial, coeff_one] at hz
    by_contra h; push Not at h; rw [ite_eq_right_iff.mpr fun h1 ↦ (h.2 h1.symm).elim,
      ite_eq_right_iff.mpr fun h0 ↦ (h.1 h0.symm).elim, sub_self] at hz; exact hz rfl
  have h0 : (0 : ℤ) ∈ (y - 1 : SkewLaurent eτ).support := by simp [y_def]
  have h1 : (1 : ℤ) ∈ (y - 1 : SkewLaurent eτ).support := by simp [y_def]
  refine ⟨⟨0, h0⟩, le_antisymm (Finset.min'_le _ 0 h0) (Finset.le_min' _ _ _ fun z hz ↦ ?_),
    le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_) (Finset.le_max' _ 1 h1)⟩ <;>
    · rcases hsupp z hz with rfl | rfl <;> omega
private lemma isCoatom_rightSpan_y_sub_one {k D : Type*} [CommSemiring k] [DivisionRing D]
    [Algebra k D] (eτ : D ≃ₐ[k] D) : IsCoatom
    (Submodule.span (SkewLaurent eτ)ᵐᵒᵖ ({y - 1} : Set (SkewLaurent eτ))) := by
  let R := SkewLaurent eτ; let N : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ ({y - 1} : Set R)
  obtain ⟨hy1_ne, hy1_min, hy1_max⟩ := y_sub_one_bounds eτ
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ by
    obtain ⟨r, hr⟩ := (mem_rightSpan_singleton_iff _ _).mp
      (htop ▸ Submodule.mem_top : (1 : R) ∈ N)
    have h1_ne : (1 : R).support.Nonempty := support_nonempty_iff.mpr one_ne_zero
    have h1_eq : ∀ z ∈ (1 : R).support, z = 0 := fun z hz ↦ by
      rw [mem_support_iff, coeff_one] at hz
      by_contra h0; exact hz (ite_eq_right_iff.mpr fun h ↦ (h0 h.symm).elim)
    obtain ⟨_, hr_ne, hmax, hmin⟩ := mul_support_bounds hr h1_ne
    rw [h1_eq _ (Finset.max'_mem _ h1_ne), hy1_max] at hmax
    rw [h1_eq _ (Finset.min'_mem _ h1_ne), hy1_min] at hmin
    have := Finset.min'_le _ _ (Finset.max'_mem _ hr_ne); omega
  refine ⟨hN_ne_top, fun J hNJ ↦ ?_⟩
  obtain ⟨g, hJ_eq⟩ := exists_rightSpan_singleton_of_skewLaurent eτ J
  obtain ⟨h, hgh⟩ := (mem_rightSpan_singleton_iff _ _).mp
    (hJ_eq ▸ hNJ.le (Submodule.subset_span (Set.mem_singleton _)) : (y - 1 : R) ∈ _)
  obtain ⟨hg_ne, hh_ne, hmax, hmin⟩ := mul_support_bounds hgh hy1_ne
  rw [hy1_max] at hmax; rw [hy1_min] at hmin
  have := Finset.min'_le _ _ (Finset.max'_mem _ hg_ne)
  have := Finset.min'_le _ _ (Finset.max'_mem _ hh_ne)
  rcases (show g.support.max' hg_ne = g.support.min' hg_ne ∨
      h.support.max' hh_ne = h.support.min' hh_ne by omega) with hg_w | hh_w
  · exact eq_top_of_rightSpan_unit hJ_eq hg_ne hg_w
  · exfalso; let n := h.support.min' hh_ne
    obtain ⟨u, hu⟩ := isUnit_iff.mpr ⟨Units.mk0 (h.coeff n)
      (mem_support_iff.mp (Finset.min'_mem _ hh_ne)), n, eq_monomial_of_max_eq_min hh_ne hh_w⟩
    exact not_le_of_gt hNJ <| by
      rw [hJ_eq, Submodule.span_singleton_le_iff_mem, mem_rightSpan_singleton_iff]
      exact ⟨(↑u⁻¹ : R), by rw [← hgh, mul_assoc, ← hu, Units.mul_inv, mul_one]⟩
private lemma exists_shift_left_mem_rightSpan {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]
    (m : MaximalRightIdeal (SkewLaurent (frobeniusAlgEquiv K p))) :
    ∃ (f : SkewLaurent (frobeniusAlgEquiv K p)) (hf : f.support.Nonempty) (d : ℕ),
      0 < d ∧ m.1 = Submodule.span (SkewLaurent (frobeniusAlgEquiv K p))ᵐᵒᵖ ({f} : Set _) ∧
      f.support.min' hf = 0 ∧ (d : ℤ) = f.support.max' hf := by
  let eτ := frobeniusAlgEquiv K p; let R := SkewLaurent eτ
  obtain ⟨g, hm_eq⟩ := exists_rightSpan_singleton_of_skewLaurent eτ m.1
  have hm_coat : IsCoatom m.1 := (isSimpleModule_quotient_iff_isCoatom m.1).mp m.2
  have hg0 : g ≠ 0 := fun h0 ↦ by
    have hm_bot : m.1 = ⊥ := by rw [hm_eq, h0, Submodule.span_singleton_eq_bot]
    obtain ⟨hy1_ne, _, _⟩ := y_sub_one_bounds eτ
    exact (isCoatom_rightSpan_y_sub_one eτ).1 <| hm_coat.2 _ <| hm_bot ▸ bot_lt_iff_ne_bot.mpr
      fun hbot ↦ (support_nonempty_iff.mp hy1_ne) <| (Submodule.mem_bot Rᵐᵒᵖ).mp
        (hbot ▸ Submodule.subset_span (Set.mem_singleton _))
  have hg_ne := support_nonempty_iff.mpr hg0
  let k₀ : ℤ := g.support.min' hg_ne; let f : R := g * monomial (-k₀) 1
  have hf_span : m.1 = Submodule.span Rᵐᵒᵖ ({f} : Set R) := by
    rw [hm_eq]; ext x; rw [mem_rightSpan_singleton_iff, mem_rightSpan_singleton_iff]
    have hinv : (monomial (-k₀) 1 : R) * monomial k₀ 1 = 1 := by
      rw [monomial_mul_monomial, neg_add_cancel, map_one, mul_one, one_def]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨monomial k₀ 1 * r, by
        change g * monomial (-k₀) 1 * (monomial k₀ 1 * r) = x
        rw [mul_assoc, ← mul_assoc (monomial (-k₀) 1), hinv, one_mul, hr]⟩,
      fun ⟨r, hr⟩ ↦ ⟨monomial (-k₀) 1 * r, by rw [← mul_assoc]; exact hr⟩⟩
  have hf_coeff : ∀ z : ℤ, f.coeff z = g.coeff (z + k₀) := fun z ↦ by
    dsimp [f]; rw [coeff_mul_monomial_one, sub_neg_eq_add]
  have hf0_ne : f.coeff 0 ≠ 0 := by
    rw [hf_coeff, zero_add]; exact mem_support_iff.mp (Finset.min'_mem _ hg_ne)
  have hf_ne : f.support.Nonempty := ⟨0, mem_support_iff.mpr hf0_ne⟩
  have hf_min : f.support.min' hf_ne = 0 :=
    le_antisymm (Finset.min'_le _ 0 (mem_support_iff.mpr hf0_ne))
      (Finset.le_min' _ _ _ fun z hz ↦ by
        rw [mem_support_iff, hf_coeff] at hz
        have := Finset.min'_le _ _ (mem_support_iff.mpr hz); omega)
  let d : ℕ := (f.support.max' hf_ne).toNat
  have hd_eq : (d : ℤ) = f.support.max' hf_ne :=
    Int.toNat_of_nonneg (hf_min ▸ Finset.min'_le _ _ (Finset.max'_mem _ hf_ne))
  have hd_pos : 0 < d :=
    by_contra fun hd0 ↦ hm_coat.1 (eq_top_of_rightSpan_unit hf_span hf_ne (by omega))
  exact ⟨f, hf_ne, d, hd_pos, hf_span, hf_min, hd_eq⟩
/-- **Cozzens–Osofsky Uniqueness Theorem (algebraically closed characteristic-$p$ field)**: for a
prime $p$ and any algebraically closed field $K$ of characteristic $p$, all simple right modules
over `SkewLaurent (frobeniusAlgEquiv K p)` are mutually isomorphic. -/
instance instSubsingletonSimpleRightModuleClassSkewLaurentFrobenius (K : Type*) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] :
    Subsingleton (SimpleRightModuleClass (SkewLaurent (frobeniusAlgEquiv K p))) := by
  let eτ := frobeniusAlgEquiv K p; let R := SkewLaurent eτ
  let N : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ ({y - 1} : Set R)
  have hN_simple : IsSimpleModule Rᵐᵒᵖ (R ⧸ N) :=
    (isSimpleModule_quotient_iff_isCoatom N).mpr (isCoatom_rightSpan_y_sub_one eτ)
  have hall : ∀ m : MaximalRightIdeal R,
      SimpleRightModuleClass.mk m = SimpleRightModuleClass.mk ⟨N, hN_simple⟩ := by
    intro m; rw [SimpleRightModuleClass.mk_eq_mk_iff]
    obtain ⟨f, hf_ne, d, hd_pos, hf_span, hf_min, hd_eq⟩ := exists_shift_left_mem_rightSpan p m
    have hf0_ne : f.coeff 0 ≠ 0 := mem_support_iff.mp (hf_min ▸ Finset.min'_mem _ hf_ne)
    let Q : Polynomial K :=
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (f.coeff (i : ℤ)) * Polynomial.X ^ (p ^ i - 1)
    have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hpow_strict : StrictMono (fun i : ℕ ↦ p ^ i - 1) := fun i j hij ↦ by
      have := Nat.pow_lt_pow_right hp_gt1 hij; have := Nat.one_le_pow i p (Fact.out : p.Prime).pos
      change p ^ i - 1 < p ^ j - 1; omega
    have hQ_coeff_top : Q.coeff (p ^ d - 1) = f.coeff (d : ℤ) := by
      dsimp [Q]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]; · simp
      · intro i _ hid
        have hne : p ^ d - 1 ≠ p ^ i - 1 := fun heq ↦ hid (hpow_strict.injective heq.symm)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
      · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
    have hQ_deg_pos : (0 : WithBot ℕ) < Q.degree := by
      have hpd_pos : 0 < p ^ d - 1 := by
        have : p ^ 0 < p ^ d := Nat.pow_lt_pow_right hp_gt1 hd_pos; simp at this; omega
      exact lt_of_lt_of_le (WithBot.coe_lt_coe.mpr hpd_pos) (Polynomial.le_degree_of_ne_zero
        (hQ_coeff_top ▸ (hd_eq ▸ mem_support_iff.mp (Finset.max'_mem _ hf_ne))))
    obtain ⟨v, hv_root⟩ := IsAlgClosed.exists_root Q (ne_of_gt hQ_deg_pos)
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hQ_eval0 : Q.eval 0 = f.coeff 0 := by
        dsimp [Q]; rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]; · simp
        · intro i _ hi0; have hpi : 0 < p ^ i - 1 := by
            have : p ^ 0 < p ^ i := Nat.pow_lt_pow_right hp_gt1 (Nat.pos_of_ne_zero hi0)
            simp at this; omega
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            zero_pow (Nat.ne_of_gt hpi), mul_zero]
        · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.zero_lt_succ d))).elim
      rw [Polynomial.IsRoot.def, hv0, hQ_eval0] at hv_root; exact hf0_ne hv_root
    have hsum_fv : ∑ i ∈ Finset.range (d + 1), f.coeff (i : ℤ) * v ^ (p ^ i) = 0 := by
      have h1 : v * Q.eval v = 0 := by rw [Polynomial.IsRoot.def.mp hv_root, mul_zero]
      dsimp [Q] at h1; rw [Polynomial.eval_finsetSum, Finset.mul_sum] at h1
      rw [← h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hpi : 1 ≤ p ^ i := Nat.one_le_pow i p (Fact.out : p.Prime).pos
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hpi]
    let h_c : ℕ → K := fun i ↦ f.coeff (i : ℤ) * v ^ (p ^ i)
    let u_c : ℕ → K := fun j ↦ -(∑ i ∈ Finset.range (j + 1), h_c i)
    let u : R := ∑ j ∈ Finset.range d, monomial (j : ℤ) (u_c j)
    have hu_mul : u * (y - 1) = f * C v := by
      ext z
      have hfz : ∀ w : ℤ, ¬ (0 ≤ w ∧ w ≤ (d : ℤ)) → f.coeff w = 0 := fun w hw ↦ by
        by_contra hnz; have hmem := mem_support_iff.mpr hnz
        exact hw ⟨hf_min ▸ Finset.min'_le _ w hmem, hd_eq ▸ Finset.le_max' _ w hmem⟩
      have hu_c_at : ∀ w : ℤ, u.coeff w =
          if 0 ≤ w ∧ w < (d : ℤ) then u_c w.toNat else 0 := fun w ↦ by
        dsimp [u]; rw [coeff_sum]; by_cases hw : 0 ≤ w ∧ w < (d : ℤ)
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hw).elim, Finset.sum_eq_single w.toNat]
          · rw [coeff_monomial, Int.toNat_of_nonneg hw.1]; simp
          · intro j _ hne
            rw [coeff_monomial]; exact ite_eq_right_iff.mpr fun hjeq ↦ (hne (by omega)).elim
          · exact fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim
        · rw [ite_eq_right_iff.mpr fun h ↦ (hw h).elim]; refine Finset.sum_eq_zero fun j hj ↦ ?_
          have := Finset.mem_range.mp hj; rw [coeff_monomial]
          exact ite_eq_right_iff.mpr fun hjeq ↦ (hw ⟨by omega, by omega⟩).elim
      rw [mul_sub, mul_one, coeff_sub, y_def,
        coeff_mul_monomial_one, coeff_mul_C, hu_c_at (z - 1), hu_c_at z]
      by_cases hz_in : 0 ≤ z ∧ z ≤ (d : ℤ)
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hz_in.1; have hi_le : i ≤ d := (by omega)
        rw [show (eτ ^ (i : ℤ)) v = v ^ (p ^ i) by
          rw [zpow_natCast]; exact frobeniusAlgEquiv_pow_apply K p i v]
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; simp [u_c, h_c]
        · rcases eq_or_lt_of_le hi_le with rfl | hi_lt
          · rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_zero,
              show ((i : ℤ) - 1).toNat = i - 1 by omega]
            simp only [u_c, Nat.sub_add_cancel hd_pos]
            have hsplit := Finset.sum_range_succ h_c i; rw [hsum_fv] at hsplit
            exact neg_eq_iff_add_eq_zero.mpr hsplit.symm
          · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
              show ((i : ℤ) - 1).toNat = i - 1 by omega, show (i : ℤ).toNat = i by omega]
            change -(∑ j ∈ Finset.range (i - 1 + 1), h_c j) -
              -(∑ j ∈ Finset.range (i + 1), h_c j) = h_c i
            rw [Nat.sub_add_cancel hi_pos, Finset.sum_range_succ]; ring
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_self,
          hfz z hz_in, zero_mul]
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      rw [hu0, zero_mul] at hu_mul; exact mul_ne_zero (support_nonempty_iff.mp hf_ne)
        (fun h0 ↦ hv_ne (C_eq_zero_iff.mp h0)) hu_mul.symm
    have hu_not_mem : u ∉ m.1 := fun huM ↦ by
      obtain ⟨t, ht⟩ := (mem_rightSpan_singleton_iff _ _).mp (hf_span ▸ huM)
      have hu_ne_s := support_nonempty_iff.mpr hu_ne
      obtain ⟨_, ht_ne_s, hmax, hmin⟩ := mul_support_bounds ht hu_ne_s
      rw [← hd_eq] at hmax; rw [hf_min] at hmin
      have hu_supp : ∀ w ∈ u.support, 0 ≤ w ∧ w ≤ (d : ℤ) - 1 := fun w hw ↦ by
        rw [mem_support_iff] at hw; by_contra hbad; apply hw
        dsimp [u]; rw [coeff_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
        have := Finset.mem_range.mp hj; rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun heq ↦ (hbad ⟨by omega, by omega⟩).elim
      have := (hu_supp _ (Finset.min'_mem _ hu_ne_s)).1
      have := (hu_supp _ (Finset.max'_mem _ hu_ne_s)).2
      have := Finset.min'_le _ _ (Finset.max'_mem _ ht_ne_s); omega
    let φ : R →ₗ[Rᵐᵒᵖ] (R ⧸ m.1) :=
      { toFun := fun r ↦ Submodule.Quotient.mk (u * r)
        map_add' := fun _ _ ↦ by rw [mul_add, Submodule.Quotient.mk_add]
        map_smul' := fun s r ↦ by
          change Submodule.Quotient.mk (u * (r * s.unop)) = s • Submodule.Quotient.mk (u * r)
          rw [← mul_assoc]; rfl }
    have hN_le_ker : N ≤ LinearMap.ker φ := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change Submodule.Quotient.mk (u * (y - 1)) = (0 : R ⧸ m.1)
      rw [Submodule.Quotient.mk_eq_zero, hu_mul, hf_span, mem_rightSpan_singleton_iff]
      exact ⟨C v, rfl⟩
    have hker_ne_top : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : R) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at h1; change Submodule.Quotient.mk (u * 1) = (0 : R ⧸ m.1) at h1
      rw [mul_one, Submodule.Quotient.mk_eq_zero] at h1; exact hu_not_mem h1
    have hker_eq : LinearMap.ker φ = N := (eq_of_le_of_not_lt hN_le_ker fun hlt ↦
        hker_ne_top ((isCoatom_rightSpan_y_sub_one eτ).2 _ hlt)).symm
    have hrange_ne_bot : LinearMap.range φ ≠ ⊥ := fun hbot ↦ by
      have hu_in : Submodule.Quotient.mk (p := m.1) u ∈ LinearMap.range φ := ⟨1, by simp [φ]⟩
      rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hu_in; exact hu_not_mem hu_in
    have hsurj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top]
      have : IsSimpleOrder (Submodule Rᵐᵒᵖ (R ⧸ m.1)) := m.2.toIsSimpleOrder
      exact (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range φ)).resolve_left hrange_ne_bot
    exact ⟨((LinearMap.quotKerEquivOfSurjective φ hsurj).symm.trans
      (Submodule.quotEquivOfEq (LinearMap.ker φ) N hker_eq))⟩
  exact ⟨fun a b ↦ Quotient.inductionOn₂ a b fun m₁ m₂ ↦ by
    change SimpleRightModuleClass.mk m₁ = SimpleRightModuleClass.mk m₂; rw [hall m₁, hall m₂]⟩
/-- **Cozzens–Osofsky Theorem**: for every prime $p$, the skew-Laurent polynomial ring
$\overline{\mathbb{F}_p}[y^{\pm 1}; \mathrm{Frob}_p]$ has a unique isomorphism class of simple
right modules. -/
theorem subsingleton_simpleRightModuleClass_skewLaurent_frobenius (p : ℕ) [Fact p.Prime] :
    Subsingleton (SimpleRightModuleClass
      (SkewLaurent (frobeniusAlgEquiv (AlgebraicClosure (ZMod p)) p))) :=
  instSubsingletonSimpleRightModuleClassSkewLaurentFrobenius (AlgebraicClosure (ZMod p)) p
end CozzensOsofsky
end OreExtension
