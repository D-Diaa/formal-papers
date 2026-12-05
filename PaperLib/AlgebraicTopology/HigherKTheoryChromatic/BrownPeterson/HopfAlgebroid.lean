module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.BrownPeterson.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.FormalGroup.Hazewinkel.Basic
public import TauCeti.RingTheory.FormalGroup.Hazewinkel.Integral

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.FormalGroup.FunctionalEquation
import TauCeti.RingTheory.FormalGroup.Hazewinkel.FunctionalEquation
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.MvPolynomial.Expand

/-!
# The Brown–Peterson Cooperation Algebra, Right Unit, and Linearized Congruence

Constructs $BP_* BP = BP_*[t_1, t_2, \dots]$, Ravenel's rational and integral right units
$\eta_{R, \mathbb{Q}}^{BP}$ and $\eta_R^{BP} \colon BP_* \to BP_* BP$ (formalized as `RingHom`s
fixing the base scalars, with `bpRightUnitAlgHom` giving the $\mathbb{Z}_{(p)}$-algebra
homomorphism), and the linearized congruence
$\eta_R^{BP}(v_n) \equiv \eta_L^{BP}(v_n) + p t_n \pmod{I^2}$ for
$I = \ker(BP_* BP \to \mathbb{Z}_{(p)})$. Integrality of the right unit is proved via Hazewinkel's
functional equation lemma together with strong induction on the degree-$p^{n+1}$ coefficient of
the one-variable $p$-series `nsmulSeries p`.

## Main declarations

- `BrownPetersonCoopRing`, `BrownPetersonRatRing`, `BrownPetersonRatCoopRing`, `bpLeftUnit`,
  `bpCounit`, `bpAugmentation`, `bpAugIdeal`, `bpLogCoeff`, `bpRightLogCoeff`.
- `bpRatRightUnit`, `map_bpRatRightUnit_bpLogCoeff`, `bpRatRightUnit_unique`,
  `bpRatRightUnit_X_mem_range`, `bpRightUnit`, `bpRightUnitAlgHom`, `bpCounit_comp_bpRightUnit`,
  `bpRightUnit_X_one`.
- `bpRightUnit_X_sub_mem_sq`, `bpRightUnitCotangent`, `bpRightUnitCotangent_toCotangent_X`,
  `bpRightUnit_X_two_ne_linear`.
-/

public section

namespace BrownPeterson

open MvPolynomial

/-! ### Carriers, unit, counit, augmentation, and rational embeddings -/

/-- The **Brown–Peterson cooperation algebra** $BP_* BP = BP_*[t_1, t_2, \dots]$. -/
abbrev BrownPetersonCoopRing (p : ℕ) [Fact p.Prime] : Type := MvPolynomial ℕ+ (BrownPetersonRing p)

/-- The **rational Brown–Peterson coefficient algebra** $BP_* \otimes \mathbb{Q}$. -/
abbrev BrownPetersonRatRing : Type := MvPolynomial ℕ+ ℚ

/-- The **rational Brown–Peterson cooperation algebra** $(BP_* BP) \otimes \mathbb{Q}$. -/
abbrev BrownPetersonRatCoopRing : Type := MvPolynomial ℕ+ BrownPetersonRatRing

section BasicStructure
variable (p : ℕ) [Fact p.Prime]

/-- `BrownPetersonCoopRing p` is nontrivial for every prime $p$. -/
theorem nontrivial_brownPetersonCoopRing : Nontrivial (BrownPetersonCoopRing p) := inferInstance

/-- The **left unit** $\eta_L^{BP} \colon BP_* \to BP_* BP$, embedding $BP_*$ as constants. -/
noncomputable def bpLeftUnit : BrownPetersonRing p →+* BrownPetersonCoopRing p := C

theorem bpLeftUnit_def :
    bpLeftUnit p = (C : BrownPetersonRing p →+* BrownPetersonCoopRing p) := by rw [bpLeftUnit]

@[simp, grind =] theorem bpLeftUnit_apply (x) : bpLeftUnit p x = C x := by rw [bpLeftUnit_def]

/-- The **counit** $\varepsilon^{BP} \colon BP_* BP \to BP_*$, sending $t_j \mapsto 0$. -/
noncomputable def bpCounit : BrownPetersonCoopRing p →+* BrownPetersonRing p :=
  eval₂Hom (RingHom.id (BrownPetersonRing p)) (fun _ ↦ 0)

theorem bpCounit_def :
    bpCounit p = eval₂Hom (RingHom.id (BrownPetersonRing p)) (fun _ ↦ 0) := by rw [bpCounit]

@[simp, grind =] theorem bpCounit_C (x) : bpCounit p (C x) = x := by simp [bpCounit_def]

@[simp, grind =] theorem bpCounit_X (j : ℕ+) : bpCounit p (X j) = 0 := by simp [bpCounit_def]

/-- The counit retracts the left unit: $\varepsilon^{BP} \circ \eta_L^{BP} = \mathrm{id}_{BP_*}$. -/
@[simp, grind =] theorem bpCounit_comp_bpLeftUnit :
    (bpCounit p).comp (bpLeftUnit p) = RingHom.id (BrownPetersonRing p) :=
  RingHom.ext fun _ ↦ by simp

/-- The **base augmentation** $BP_* \to \mathbb{Z}_{(p)}$ sending every $v_i \mapsto 0$. -/
noncomputable def bpBaseAugmentation : BrownPetersonRing p →+* IntLocalAtPrime p :=
  eval (fun _ ↦ (0 : IntLocalAtPrime p))

theorem bpBaseAugmentation_def :
    bpBaseAugmentation p = eval (fun _ ↦ (0 : IntLocalAtPrime p)) := by rw [bpBaseAugmentation]

@[simp, grind =] theorem bpBaseAugmentation_C (r) :
    bpBaseAugmentation p (C r) = r := by simp [bpBaseAugmentation_def]

@[simp, grind =] theorem bpBaseAugmentation_X (i : ℕ+) :
    bpBaseAugmentation p (X i) = 0 := by simp [bpBaseAugmentation_def]

/-- The **augmentation** $BP_* BP \to \mathbb{Z}_{(p)}$ sending $v_i, t_j \mapsto 0$. -/
noncomputable def bpAugmentation : BrownPetersonCoopRing p →+* IntLocalAtPrime p :=
  eval₂Hom (bpBaseAugmentation p) (fun _ ↦ 0)

theorem bpAugmentation_def :
    bpAugmentation p = eval₂Hom (bpBaseAugmentation p) (fun _ ↦ 0) := by rw [bpAugmentation]

@[simp, grind =] theorem bpAugmentation_C (x) :
    bpAugmentation p (C x) = bpBaseAugmentation p x := by simp [bpAugmentation_def]

@[simp, grind =] theorem bpAugmentation_X (j : ℕ+) :
    bpAugmentation p (X j) = 0 := by simp [bpAugmentation_def]

/-- The **augmentation ideal** $I = \ker(BP_* BP \to \mathbb{Z}_{(p)}) \trianglelefteq BP_* BP$. -/
noncomputable def bpAugIdeal : Ideal (BrownPetersonCoopRing p) := RingHom.ker (bpAugmentation p)

theorem bpAugIdeal_def : bpAugIdeal p = RingHom.ker (bpAugmentation p) := by rw [bpAugIdeal]

@[simp, grind =] theorem mem_bpAugIdeal_iff {x : BrownPetersonCoopRing p} :
    x ∈ bpAugIdeal p ↔ bpAugmentation p x = 0 := by rw [bpAugIdeal_def, RingHom.mem_ker]

theorem bpLeftUnit_X_mem_bpAugIdeal (n : ℕ+) : bpLeftUnit p (X n) ∈ bpAugIdeal p := by simp

theorem X_mem_bpAugIdeal (n : ℕ+) : (X n : BrownPetersonCoopRing p) ∈ bpAugIdeal p := by simp

/-- The **base augmentation ideal** $I_{BP} = \ker(BP_* \to \mathbb{Z}_{(p)})$. -/
noncomputable def bpBaseAugIdeal : Ideal (BrownPetersonRing p) :=
  RingHom.ker (bpBaseAugmentation p)

theorem bpBaseAugIdeal_def :
    bpBaseAugIdeal p = RingHom.ker (bpBaseAugmentation p) := by rw [bpBaseAugIdeal]

@[simp, grind =] theorem mem_bpBaseAugIdeal_iff {x : BrownPetersonRing p} :
    x ∈ bpBaseAugIdeal p ↔ bpBaseAugmentation p x = 0 := by rw [bpBaseAugIdeal_def, RingHom.mem_ker]

/-- Canonical embedding $\mathbb{Z}_{(p)} \hookrightarrow \mathbb{Q}$. -/
noncomputable def intLocalAtPrimeToRat : IntLocalAtPrime p →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom ℚ)
    fun ⟨_, hy⟩ ↦ isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr fun h0 ↦ hy (h0 ▸ Ideal.zero_mem _))

@[grind =] theorem intLocalAtPrimeToRat_algebraMap (a : ℤ) :
    intLocalAtPrimeToRat p (algebraMap ℤ (IntLocalAtPrime p) a) = (a : ℚ) := by
  simp [intLocalAtPrimeToRat]

theorem intLocalAtPrimeToRat_injective : Function.Injective (intLocalAtPrimeToRat p) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl x
  have hq : (a : ℚ) = 0 := by
    have := congrArg (intLocalAtPrimeToRat p) h; simp [hx] at this; exact this.symm
  exact (IsLocalization.map_units (IntLocalAtPrime p) b).mul_left_eq_zero.mp
    (by simpa [Int.cast_eq_zero.mp hq] using h)

/-- Canonical embedding $BP_* \hookrightarrow BP_* \otimes \mathbb{Q}$. -/
noncomputable def bpToRat : BrownPetersonRing p →+* BrownPetersonRatRing :=
  map (intLocalAtPrimeToRat p)

theorem bpToRat_def : bpToRat p = map (intLocalAtPrimeToRat p) := by rw [bpToRat]

theorem bpToRat_injective : Function.Injective (bpToRat p) := by
  rw [bpToRat_def]; exact map_injective _ (intLocalAtPrimeToRat_injective p)

@[simp, grind =] theorem bpToRat_X (i : ℕ+) : bpToRat p (X i) = X i := by simp [bpToRat_def]

@[simp, grind =] theorem bpToRat_C (r) :
    bpToRat p (C r) = C (intLocalAtPrimeToRat p r) := by simp [bpToRat_def]

/-- Canonical embedding $BP_* BP \hookrightarrow (BP_* BP) \otimes \mathbb{Q}$. -/
noncomputable def bpCoopToRat : BrownPetersonCoopRing p →+* BrownPetersonRatCoopRing :=
  map (bpToRat p)

theorem bpCoopToRat_def : bpCoopToRat p = map (bpToRat p) := by rw [bpCoopToRat]

theorem bpCoopToRat_injective : Function.Injective (bpCoopToRat p) := by
  rw [bpCoopToRat_def]; exact map_injective _ (bpToRat_injective p)

@[simp, grind =] theorem bpCoopToRat_X (j : ℕ+) : bpCoopToRat p (X j) = X j := by
  simp [bpCoopToRat_def]

@[simp, grind =] theorem bpCoopToRat_C (x) :
    bpCoopToRat p (C x) = C (bpToRat p x) := by simp [bpCoopToRat_def]

end BasicStructure

/-! ### Rational logarithm coefficients and Ravenel's rational right unit -/

/-- Hazewinkel's $n$-th rational logarithm coefficient $\ell_n \in \mathbb{Q}[v_1, v_2, \dots]$. -/
noncomputable def bpLogCoeff (p n : ℕ) : BrownPetersonRatRing :=
  TauCeti.hazewinkelLogCoeff p (X : ℕ+ → BrownPetersonRatRing) n

theorem bpLogCoeff_def (p n : ℕ) :
    bpLogCoeff p n = TauCeti.hazewinkelLogCoeff p (X : ℕ+ → BrownPetersonRatRing) n := by
  rw [bpLogCoeff]

@[simp, grind =] theorem bpLogCoeff_zero (p : ℕ) : bpLogCoeff p 0 = 1 := by simp [bpLogCoeff_def]

@[simp, grind =] theorem bpLogCoeff_one (p : ℕ) :
    bpLogCoeff p 1 = (p : ℚ)⁻¹ • (X 1 : BrownPetersonRatRing) := by simp [bpLogCoeff_def]

/-- **Ravenel–Hazewinkel logarithm recursion**:
$p \ell_{n + 1} = \sum_{i = 0}^{n} \ell_i v_{n + 1 - i}^{p^i}$. -/
theorem natCast_mul_bpLogCoeff_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (p : BrownPetersonRatRing) * bpLogCoeff p (n + 1) =
      ∑ i ∈ Finset.range (n + 1), bpLogCoeff p i * X (n - i).succPNat ^ p ^ i := by
  simpa only [bpLogCoeff_def] using TauCeti.natCast_mul_hazewinkelLogCoeff_succ
    (X : ℕ+ → BrownPetersonRatRing) (Fact.out : p.Prime).ne_zero n

/-- Cooperation monomial generator $t_k \in (BP_* BP) \otimes \mathbb{Q}$ with $t_0 = 1$. -/
noncomputable def bpRatCoopGen (k : ℕ) : BrownPetersonRatCoopRing :=
  if h : 0 < k then X ⟨k, h⟩ else 1

theorem bpRatCoopGen_def (k : ℕ) :
    bpRatCoopGen k = if h : 0 < k then X ⟨k, h⟩ else 1 := by rw [bpRatCoopGen]

@[simp, grind =] theorem bpRatCoopGen_zero : bpRatCoopGen 0 = 1 := by simp [bpRatCoopGen_def]

@[simp, grind =] theorem bpRatCoopGen_pnat (k : ℕ+) : bpRatCoopGen (k : ℕ) = X k := by
  rw [bpRatCoopGen_def, dite_eq_left k.pos]; rfl

@[simp, grind =] theorem bpRatCoopGen_succ (k : ℕ) : bpRatCoopGen (k + 1) = X k.succPNat := by
  simpa [Nat.succPNat_coe] using bpRatCoopGen_pnat k.succPNat

/-- Ravenel's $n$-th target logarithm coefficient $\sum_{i = 0}^n \ell_i t_{n - i}^{p^i}$. -/
noncomputable def bpRightLogCoeff (p n : ℕ) : BrownPetersonRatCoopRing :=
  ∑ i ∈ Finset.range (n + 1), C (bpLogCoeff p i) * bpRatCoopGen (n - i) ^ p ^ i

theorem bpRightLogCoeff_def (p n : ℕ) : bpRightLogCoeff p n =
    ∑ i ∈ Finset.range (n + 1), C (bpLogCoeff p i) * bpRatCoopGen (n - i) ^ p ^ i := by
  rw [bpRightLogCoeff]

@[simp, grind =] theorem bpRightLogCoeff_zero (p : ℕ) : bpRightLogCoeff p 0 = 1 := by
  simp [bpRightLogCoeff_def]

theorem bpRightLogCoeff_one (p : ℕ) : bpRightLogCoeff p 1 = X 1 + C (bpLogCoeff p 1) := by
  rw [bpRightLogCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [show (0 : ℕ).succPNat = 1 from PNat.eq (Nat.succPNat_coe 0)]

/-- **Ravenel's rational right unit**
$\eta_{R, \mathbb{Q}}^{BP} \colon BP_* \otimes \mathbb{Q} \to (BP_* BP) \otimes \mathbb{Q}$,
formalized as a `RingHom` fixing $\mathbb{Q}$ and characterized by
$\eta_{R, \mathbb{Q}}^{BP}(\ell_n) = \sum_{i = 0}^n \ell_i t_{n - i}^{p^i}$. -/
noncomputable def bpRatRightUnit (p : ℕ) [Fact p.Prime] :
    BrownPetersonRatRing →+* BrownPetersonRatCoopRing :=
  eval₂Hom (C.comp C) (TauCeti.exists_hazewinkelLogCoeff_eq (p := p) (ℓ := bpRightLogCoeff p)
    (Fact.out : p.Prime).ne_zero (bpRightLogCoeff_zero p)).choose

@[simp, grind =] theorem bpRatRightUnit_C (p : ℕ) [Fact p.Prime] (q : ℚ) :
    bpRatRightUnit p (C q) = C (C q) := by rw [bpRatRightUnit]; simp

/-- **Ravenel's logarithm identity**: $\eta_{R, \mathbb{Q}}^{BP}(\ell_n) =
\sum_{i = 0}^n \ell_i t_{n - i}^{p^i}$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem map_bpRatRightUnit_bpLogCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) :
    bpRatRightUnit p (bpLogCoeff p n) = bpRightLogCoeff p n := by
  rw [bpLogCoeff_def, TauCeti.map_hazewinkelLogCoeff,
    show bpRatRightUnit p ∘ X = _ from funext fun j ↦ by
      rw [Function.comp_apply, bpRatRightUnit, eval₂Hom_X']]
  exact congrFun (TauCeti.exists_hazewinkelLogCoeff_eq (p := p) (ℓ := bpRightLogCoeff p)
    (Fact.out : p.Prime).ne_zero (bpRightLogCoeff_zero p)).choose_spec n

/-- Explicit recursion for `bpRatRightUnit p (X n.succPNat)`. -/
theorem bpRatRightUnit_X_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    bpRatRightUnit p (X n.succPNat) = (p : BrownPetersonRatCoopRing) * bpRightLogCoeff p (n + 1) -
      ∑ i ∈ Finset.range n, bpRightLogCoeff p (i + 1) *
        bpRatRightUnit p (X (n - (i + 1)).succPNat) ^ p ^ (i + 1) := by
  have hrec := congrArg (bpRatRightUnit p) (natCast_mul_bpLogCoeff_succ p n)
  rw [map_mul, map_natCast, map_bpRatRightUnit_bpLogCoeff, map_sum, Finset.sum_range_succ'] at hrec
  simp only [map_mul, map_pow, bpLogCoeff_zero, one_mul, Nat.sub_zero, pow_zero, pow_one,
    map_bpRatRightUnit_bpLogCoeff] at hrec
  exact eq_sub_of_add_eq' hrec.symm

/-- **Uniqueness of Ravenel's rational right unit**. -/
theorem bpRatRightUnit_unique (p : ℕ) [Fact p.Prime]
    (φ : BrownPetersonRatRing →+* BrownPetersonRatCoopRing)
    (hφ : ∀ n : ℕ, φ (bpLogCoeff p n) = bpRightLogCoeff p n) : φ = bpRatRightUnit p := by
  have hlog : TauCeti.hazewinkelLogCoeff p (φ ∘ X) =
      TauCeti.hazewinkelLogCoeff p (bpRatRightUnit p ∘ X) := funext fun n ↦ by
    rw [← TauCeti.map_hazewinkelLogCoeff, ← TauCeti.map_hazewinkelLogCoeff,
      ← bpLogCoeff_def, hφ n, map_bpRatRightUnit_bpLogCoeff]
  refine ringHom_ext (fun q ↦ ?_)
    (fun j ↦ congrFun (TauCeti.hazewinkelLogCoeff_injective (Fact.out : p.Prime).ne_zero hlog) j)
  rw [bpRatRightUnit_C,
    show (C (C q) : BrownPetersonRatCoopRing) = q • 1 by
      rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply ℚ BrownPetersonRatRing,
        algebraMap_eq, algebraMap_eq],
    show (C q : BrownPetersonRatRing) = q • 1 by rw [Algebra.smul_def, mul_one, algebraMap_eq],
    map_rat_smul, map_one]

/-! ### Integrality of Ravenel's right unit via Hazewinkel's functional equation -/

private noncomputable def bpRatCoopFrob (p : ℕ) :
    BrownPetersonRatCoopRing →+* BrownPetersonRatCoopRing :=
  (mapAlgHom (expand p)).toRingHom.comp (expand p).toRingHom

private lemma bpRatCoopFrob_pow_C (p k : ℕ) (f : BrownPetersonRatRing) :
    (bpRatCoopFrob p ^ k) (C f) = C (((expand p :
      BrownPetersonRatRing →ₐ[ℚ] BrownPetersonRatRing).toRingHom ^ k) f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, pow_succ', RingHom.mul_def,
      RingHom.comp_apply]; simp [bpRatCoopFrob]

private lemma bpRatCoopFrob_pow_bpRatCoopGen (p k m : ℕ) :
    (bpRatCoopFrob p ^ k) (bpRatCoopGen m) = bpRatCoopGen m ^ p ^ k := by
  have hX (j : ℕ+) : (bpRatCoopFrob p ^ k) (X j) = X j ^ p ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, map_pow,
        show bpRatCoopFrob p (X j) = X j ^ p by simp [bpRatCoopFrob, expand_X],
        ← pow_mul, ← pow_succ']
  rw [bpRatCoopGen_def]; split_ifs <;> [exact hX _; simp]

private lemma lifts_frobenius_mvPolynomial {R σ : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (φ : R →+* R) (hφ : ∀ r : R, ∃ s : R, φ r - r ^ p = (p : R) * s) (F : MvPolynomial σ R) :
    ∃ G : MvPolynomial σ R,
      (map φ).comp (expand p).toRingHom F - F ^ p = (p : MvPolynomial σ R) * G := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    obtain ⟨s, hs⟩ := hφ r; refine ⟨C s, ?_⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C, map_C]
    rw [← map_pow, ← map_sub, hs, map_mul, map_natCast]
  | add F₁ F₂ ih₁ ih₂ =>
    obtain ⟨G₁, hG₁⟩ := ih₁; obtain ⟨G₂, hG₂⟩ := ih₂
    obtain ⟨q, hq⟩ := natCast_dvd_expand_sub_pow p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ)
    rw [map_add, expand_X, expand_X] at hq
    have hev := congrArg (eval₂Hom (Int.castRingHom (MvPolynomial σ R)) ![F₁, F₂]) hq
    simp only [map_sub, map_add, map_pow, map_mul, map_natCast, eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one] at hev
    refine ⟨G₁ + G₂ + eval₂Hom (Int.castRingHom (MvPolynomial σ R)) ![F₁, F₂] q, ?_⟩
    rw [map_add]; linear_combination hG₁ + hG₂ + hev
  | mul_X F i ih =>
    obtain ⟨G, hG⟩ := ih; refine ⟨G * X i ^ p, ?_⟩
    simp only [map_mul, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_X,
      map_pow, map_X, mul_pow]; linear_combination hG * X i ^ p

private lemma bpRatCoopFrob_lifts_frobenius (p : ℕ) [Fact p.Prime] :
    ∀ a ∈ (bpCoopToRat p).range,
      ∃ b ∈ (bpCoopToRat p).range, bpRatCoopFrob p a - a ^ p = p * b := by
  have hbase (r : IntLocalAtPrime p) : ∃ s, r - r ^ p = (p : IntLocalAtPrime p) * s := by
    have hker : intLocalAtPrimeToZMod p (r - r ^ p) = 0 := by
      rw [map_sub, map_pow, ZMod.pow_card, sub_self]
    rwa [← intLocalAtPrimeQuotientSpanEquivZMod_mk,
      (intLocalAtPrimeQuotientSpanEquivZMod p).map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hker
  let φBP : BrownPetersonRing p →+* BrownPetersonRing p :=
    (expand p : BrownPetersonRing p →ₐ[IntLocalAtPrime p] _).toRingHom
  let σA : BrownPetersonCoopRing p →+* BrownPetersonCoopRing p :=
    (map φBP).comp (expand p).toRingHom
  have hσA_comm : (bpCoopToRat p).comp σA = (bpRatCoopFrob p).comp (bpCoopToRat p) :=
    ringHom_ext' (ringHom_ext
      (fun _ ↦ by simp [σA, φBP, bpRatCoopFrob, bpCoopToRat_def, bpToRat_def])
      (fun _ ↦ by simp [σA, φBP, bpRatCoopFrob, bpCoopToRat_def, bpToRat_def, expand_X]))
      fun _ ↦ by simp [σA, bpRatCoopFrob, bpCoopToRat_def, expand_X]
  rintro a ⟨F, rfl⟩
  obtain ⟨G, hG⟩ := lifts_frobenius_mvPolynomial (σ := ℕ+) p φBP
    (fun f ↦ by simpa [φBP, map_id] using
      lifts_frobenius_mvPolynomial (σ := ℕ+) p (RingHom.id (IntLocalAtPrime p)) hbase f) F
  refine ⟨bpCoopToRat p G, ⟨G, rfl⟩, ?_⟩
  have hcomm := RingHom.congr_fun hσA_comm F
  simp only [RingHom.comp_apply] at hcomm
  rw [← hcomm, ← map_pow, ← map_sub, hG, map_mul, map_natCast]

private lemma bpRightLogCoeff_sub_functionalEquationSum (p : ℕ) [Fact p.Prime] (n : ℕ) :
    bpRightLogCoeff p n - ∑ i ∈ Finset.Icc 1 n,
      TauCeti.hazewinkelFunctionalCoeff (K := BrownPetersonRatCoopRing) p
        (C ∘ (X : ℕ+ → BrownPetersonRatRing)) i *
        (bpRatCoopFrob p ^ i) (bpRightLogCoeff p (n - i)) = bpRatCoopGen n := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let v : ℕ+ → BrownPetersonRatRing := X
  let L (i r : ℕ) : BrownPetersonRatRing := TauCeti.hazewinkelLogCoeff p (fun j ↦ v j ^ p ^ i) r
  let F (i r : ℕ) : BrownPetersonRatCoopRing :=
    ((p : ℚ)⁻¹ • (C (v (i - 1).succPNat) * C (L i r))) * bpRatCoopGen (n - (i + r)) ^ p ^ (i + r)
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      TauCeti.hazewinkelFunctionalCoeff (K := BrownPetersonRatCoopRing) p (C ∘ v) i *
        (bpRatCoopFrob p ^ i) (bpRightLogCoeff p (n - i)) = ∑ r ∈ Finset.range (n - i + 1), F i r :=
    fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [show TauCeti.hazewinkelFunctionalCoeff (K := BrownPetersonRatCoopRing) p (C ∘ v) i =
            (p : ℚ)⁻¹ • C (v (i - 1).succPNat) by
          simpa [show ((i - 1).succPNat : ℕ) = i by simp [Nat.succPNat_coe]; omega] using
            TauCeti.hazewinkelFunctionalCoeff_pos (K := BrownPetersonRatCoopRing) (p := p)
              (C ∘ v) (i - 1).succPNat, bpRightLogCoeff_def, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [map_mul, map_pow, bpRatCoopFrob_pow_C, bpRatCoopFrob_pow_bpRatCoopGen, ← pow_mul,
          ← pow_add, bpLogCoeff_def, TauCeti.pow_apply_hazewinkelLogCoeff _ _ (expand_X p),
          show n - i - r = n - (i + r) by omega, smul_mul_assoc, ← mul_assoc, ← smul_mul_assoc]
  have hdouble :
      ∑ i ∈ Finset.Icc 1 n, TauCeti.hazewinkelFunctionalCoeff (K := BrownPetersonRatCoopRing) p
          (C ∘ v) i * (bpRatCoopFrob p ^ i) (bpRightLogCoeff p (n - i)) =
      ∑ k ∈ Finset.Icc 1 n, C (bpLogCoeff p k) * bpRatCoopGen (n - k) ^ p ^ k := by
    calc _ = ∑ x ∈ (Finset.Icc 1 n).sigma (fun i ↦ Finset.range (n - i + 1)), F x.1 x.2 := by
            rw [Finset.sum_sigma]; exact Finset.sum_congr rfl hterm
      _ = ∑ y ∈ (Finset.Icc 1 n).sigma (fun k ↦ Finset.Icc 1 k), F y.2 (y.1 - y.2) :=
            Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1 - y.2⟩)
              (fun _ h ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h ⊢
                            omega)
              (fun _ h ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h ⊢
                            omega)
              (fun ⟨_, _⟩ _ ↦ by simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega)
              (fun ⟨_, _⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at h
                                 simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega)
              (fun _ _ ↦ by simp)
      _ = _ := by
            rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
            rw [show ∑ i ∈ Finset.Icc 1 (m + 1), F i (m + 1 - i) =
                (∑ i ∈ Finset.Icc 1 (m + 1),
                  (p : ℚ)⁻¹ • (C (v (i - 1).succPNat) * C (L i (m + 1 - i)))) *
                  bpRatCoopGen (n - (m + 1)) ^ p ^ (m + 1) by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by
                    simp [F, Nat.add_sub_of_le (Finset.mem_Icc.mp hi).2]]
            congr 1
            rw [show (∑ i ∈ Finset.Icc 1 (m + 1), (p : ℚ)⁻¹ •
                  (C (v (i - 1).succPNat) * C (L i (m + 1 - i))) : BrownPetersonRatCoopRing) =
                  (p : ℚ)⁻¹ • C ((p : BrownPetersonRatRing) * bpLogCoeff p (m + 1)) by
                rw [bpLogCoeff_def, TauCeti.natCast_mul_hazewinkelLogCoeff_succ' (p := p) v hp m,
                  map_sum, Finset.smul_sum, ← Finset.Ico_succ_right_eq_Icc,
                  Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
                  show m + 1 + 1 - 1 = m + 1 by omega]
                exact Finset.sum_congr rfl fun i _ ↦ by
                  rw [map_mul, show 1 + i - 1 = i by omega, show m + 1 - (1 + i) = m - i by omega,
                    Nat.add_comm 1 i],
              map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
              smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp), one_smul]
  rw [hdouble, bpRightLogCoeff_def, Finset.sum_range_succ']
  simp only [bpLogCoeff_zero, map_one, one_mul, Nat.sub_zero, pow_zero, pow_one]
  rw [show ∑ i ∈ Finset.range n,
      C (bpLogCoeff p (i + 1)) * bpRatCoopGen (n - (i + 1)) ^ p ^ (i + 1) =
      ∑ k ∈ Finset.Icc 1 n, C (bpLogCoeff p k) * bpRatCoopGen (n - k) ^ p ^ k by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
      show n + 1 - 1 = n by omega]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm 1 i], add_sub_cancel_left]

private lemma satisfiesFunctionalEquation_bpRightLog (p : ℕ) [Fact p.Prime] :
    TauCeti.SatisfiesFunctionalEquation p (bpRatCoopFrob p)
      (TauCeti.hazewinkelFunctionalCoeff p (C ∘ (X : ℕ+ → BrownPetersonRatRing)))
      (bpCoopToRat p).range
      (TauCeti.hazewinkelLog p (bpRatRightUnit p ∘ X)).toPowerSeries := by
  have hp : p.Prime := Fact.out
  rw [TauCeti.powerSeries_satisfiesFunctionalEquation_iff]; intro k
  rw [map_sub, TauCeti.powerSeries_coeff_functionalEquationSum]
  by_cases hpow : ∃ n : ℕ, p ^ n = k
  · obtain ⟨n, rfl⟩ := hpow
    have hcoeff (m : ℕ) : PowerSeries.coeff (p ^ m)
        (TauCeti.hazewinkelLog p (bpRatRightUnit p ∘ X)).toPowerSeries = bpRightLogCoeff p m := by
      rw [TauCeti.coeff_hazewinkelLog_pow _ hp.one_lt, ← TauCeti.map_hazewinkelLogCoeff,
        ← bpLogCoeff_def, map_bpRatRightUnit_bpLogCoeff]
    rw [hcoeff n, show ∑ i ∈ Finset.Icc 1 (p ^ n),
          TauCeti.hazewinkelFunctionalCoeff (K := BrownPetersonRatCoopRing) p
            (C ∘ (X : ℕ+ → BrownPetersonRatRing)) i *
            (if p ^ i ∣ p ^ n then (bpRatCoopFrob p ^ i) (PowerSeries.coeff (p ^ n / p ^ i)
              (TauCeti.hazewinkelLog p (bpRatRightUnit p ∘ X)).toPowerSeries) else 0) =
        ∑ i ∈ Finset.Icc 1 n, TauCeti.hazewinkelFunctionalCoeff (K := BrownPetersonRatCoopRing) p
          (C ∘ (X : ℕ+ → BrownPetersonRatRing)) i *
          (bpRatCoopFrob p ^ i) (bpRightLogCoeff p (n - i)) by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.lt_pow_self hp.one_lt).le)]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
          rw [ite_eq_left (pow_dvd_pow p hin), Nat.pow_div hin hp.pos, hcoeff]
      · intro i hi hni
        rw [ite_eq_right (by
          simp only [Finset.mem_Icc, not_and, not_le] at hi hni
          simpa [Nat.pow_dvd_pow_iff_le_right hp.one_lt] using hni hi.1), mul_zero],
      bpRightLogCoeff_sub_functionalEquationSum, bpRatCoopGen_def]
    split_ifs with h <;> [exact ⟨X ⟨n, h⟩, bpCoopToRat_X p _⟩; exact ⟨1, map_one _⟩]
  · push Not at hpow
    rw [TauCeti.coeff_hazewinkelLog_eq_zero _ hpow, Finset.sum_eq_zero, sub_zero]
    · exact zero_mem _
    · intro i _; split_ifs with hdvd
      · rw [TauCeti.coeff_hazewinkelLog_eq_zero, map_zero, mul_zero]
        exact fun m hm ↦ hpow (m + i) (by rw [pow_add, hm, Nat.div_mul_cancel hdvd])
      · rw [mul_zero]

/-- One-variable $p$-series integrality step: if Hazewinkel parameter sequences `w` and `u` agree
below `n + 1` with `u (n + 1) = 0` and their $p$-series `nsmulSeries p` both have degree-$p^{n+1}$
coefficient in $BP_* BP$, then $(1 - p^{p^{n+1} - 1}) w_{n+1} \in BP_* BP$ and hence
$w_{n+1} \in BP_* BP$ since $1 - p^{p^{n+1} - 1} \in \mathbb{Z}_{(p)}^\times$. -/
private lemma hazewinkel_param_mem_of_nsmul_coeff_mem (p : ℕ) [Fact p.Prime]
    (w u : ℕ+ → BrownPetersonRatCoopRing) (n : ℕ)
    (hagree : ∀ i : ℕ+, (i : ℕ) ≤ n → u i = w i) (hu0 : u n.succPNat = 0)
    (hFw_mem : PowerSeries.coeff (p ^ (n + 1))
      ((TauCeti.hazewinkelFormalGroup p w).nsmulSeries p) ∈ (bpCoopToRat p).range)
    (hFu_mem : PowerSeries.coeff (p ^ (n + 1))
      ((TauCeti.hazewinkelFormalGroup p u).nsmulSeries p) ∈ (bpCoopToRat p).range) :
    w n.succPNat ∈ (bpCoopToRat p).range := by
  have hp : p.Prime := Fact.out
  have hlog_eq : ∀ m ≤ n, TauCeti.hazewinkelLogCoeff p w m = TauCeti.hazewinkelLogCoeff p u m := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro hm; rcases m with _ | m
      · simp
      · rw [TauCeti.hazewinkelLogCoeff_succ, TauCeti.hazewinkelLogCoeff_succ]; congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [ihm i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega),
            hagree _ (by simp [Nat.succPNat_coe]; omega)]
  have hlog_succ : TauCeti.hazewinkelLogCoeff p w (n + 1) - TauCeti.hazewinkelLogCoeff p u (n + 1)
      = (p : ℚ)⁻¹ • w n.succPNat := by
    apply smul_right_injective BrownPetersonRatCoopRing (Nat.cast_ne_zero (R := ℚ).mpr hp.ne_zero)
    dsimp only
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_smul,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      TauCeti.natCast_mul_hazewinkelLogCoeff_succ w hp.ne_zero,
      TauCeti.natCast_mul_hazewinkelLogCoeff_succ u hp.ne_zero,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [TauCeti.hazewinkelLogCoeff_zero, one_mul, Nat.sub_zero, pow_zero, pow_one, hu0,
      add_zero]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      have := Finset.mem_range.mp hi
      rw [hlog_eq (i + 1) (by omega), ← hagree _ (by simp [Nat.succPNat_coe]; omega)]]; ring
  set N : ℕ := p ^ (n + 1)
  have hN2 : 2 ≤ N := hp.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  set Lw := TauCeti.hazewinkelLog p w; set Lu := TauCeti.hazewinkelLog p u
  set Fw := TauCeti.hazewinkelFormalGroup p w; set Fu := TauCeti.hazewinkelFormalGroup p u
  set δ : PowerSeries BrownPetersonRatCoopRing := Lw.toPowerSeries - Lu.toPowerSeries
  have hdegU (d : Unit →₀ ℕ) : d () = d.degree := by
    rw [show d = Finsupp.single () (d ()) from Finsupp.ext fun _ ↦ by simp]; simp
  have hδ_lt (k : ℕ) (hk : k < N) : PowerSeries.coeff k δ = 0 := by
    rw [map_sub, sub_eq_zero]
    by_cases hpk : ∃ m : ℕ, p ^ m = k
    · obtain ⟨m, rfl⟩ := hpk
      rw [TauCeti.coeff_hazewinkelLog_pow _ hp.one_lt, TauCeti.coeff_hazewinkelLog_pow _ hp.one_lt,
        hlog_eq m (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hk))]
    · push Not at hpk
      rw [TauCeti.coeff_hazewinkelLog_eq_zero _ hpk, TauCeti.coeff_hazewinkelLog_eq_zero _ hpk]
  have hLu_diff : PowerSeries.subst (Fw.nsmulSeries p) Lu.toPowerSeries -
        PowerSeries.subst (Fu.nsmulSeries p) Lu.toPowerSeries =
      p • δ - PowerSeries.subst (Fw.nsmulSeries p) δ := by
    rw [PowerSeries.subst_sub (.of_constantCoeff_zero' (Fw.constantCoeff_nsmulSeries p)), smul_sub,
      show PowerSeries.subst (Fw.nsmulSeries p) Lw.toPowerSeries = p • Lw.toPowerSeries by
        simpa [Fw, Lw, TauCeti.log_hazewinkelFormalGroup] using Fw.subst_nsmulSeries_log p,
      show PowerSeries.subst (Fu.nsmulSeries p) Lu.toPowerSeries = p • Lu.toPowerSeries by
        simpa [Fu, Lu, TauCeti.log_hazewinkelFormalGroup] using Fu.subst_nsmulSeries_log p]; ring
  have hRHS_ord : (N : ℕ∞) ≤ MvPowerSeries.order (p • δ - PowerSeries.subst (Fw.nsmulSeries p) δ) :=
    MvPowerSeries.le_order_sub
      (MvPowerSeries.nat_le_order fun d hd ↦ by
        rw [← PowerSeries.coeff_def (hdegU d), map_nsmul, hδ_lt _ hd, smul_zero])
      (MvPowerSeries.nat_le_order fun d hd ↦ by
        rw [PowerSeries.coeff_subst_eq_sum_range_degree (Fw.constantCoeff_nsmulSeries p)]
        exact Finset.sum_eq_zero fun m hm ↦ by
          rw [hδ_lt m (by have := Finset.mem_range.mp hm; omega), zero_smul])
  have hlin_of {k : ℕ} (hk : (k : ℕ∞) ≤ MvPowerSeries.order (Fw.nsmulSeries p - Fu.nsmulSeries p)) :
      PowerSeries.coeff k (PowerSeries.subst (Fw.nsmulSeries p) Lu.toPowerSeries -
        PowerSeries.subst (Fu.nsmulSeries p) Lu.toPowerSeries) =
      PowerSeries.coeff k (Fw.nsmulSeries p - Fu.nsmulSeries p) := by
    have hlin := MvPowerSeries.coeff_subst_sub_subst_of_degree_le
      (H := (Lu.toPowerSeries : MvPowerSeries Unit BrownPetersonRatCoopRing))
      (a := fun _ : Unit ↦ Fw.nsmulSeries p) (b := fun _ : Unit ↦ Fu.nsmulSeries p)
      (fun _ ↦ Fw.constantCoeff_nsmulSeries p) (fun _ ↦ Fu.constantCoeff_nsmulSeries p)
      (fun _ ↦ hk) (by simp : (Finsupp.single () k).degree ≤ k)
    simp only [Fintype.sum_unique, ← PowerSeries.subst_def,
      ← PowerSeries.coeff_def Finsupp.single_eq_same] at hlin
    rwa [TauCeti.coeff_one_hazewinkelLog, one_mul] at hlin
  have hΔ_ord : (N : ℕ∞) ≤ MvPowerSeries.order (Fw.nsmulSeries p - Fu.nsmulSeries p) := by
    have hlt : ∀ k < N, PowerSeries.coeff k (Fw.nsmulSeries p - Fu.nsmulSeries p) = 0 := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro hk
        rw [← hlin_of (MvPowerSeries.nat_le_order fun e he ↦ by
              rw [← PowerSeries.coeff_def (hdegU e)]; exact ihk _ he (he.trans hk)),
          hLu_diff, PowerSeries.coeff_def Finsupp.single_eq_same]
        exact MvPowerSeries.coeff_of_lt_order
          ((Nat.cast_lt.mpr (by simpa using hk)).trans_le hRHS_ord)
    exact MvPowerSeries.nat_le_order fun d hd ↦ by
      rw [← PowerSeries.coeff_def (hdegU d)]; exact hlt _ hd
  have hsub_N : PowerSeries.coeff N (PowerSeries.subst (Fw.nsmulSeries p) δ) =
      (p : BrownPetersonRatCoopRing) ^ N * PowerSeries.coeff N δ := by
    have hhc := congrArg (MvPowerSeries.coeff (Finsupp.single () N))
      (PowerSeries.homogeneousComponent_subst_of_le_order (Fw.constantCoeff_nsmulSeries p)
        (PowerSeries.nat_le_order _ N hδ_lt))
    rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left (by simp),
      MvPowerSeries.homogeneousComponent_one_eq_C_mul_X,
      ← PowerSeries.coeff_def Finsupp.single_eq_same,
      ← PowerSeries.coeff_def Finsupp.single_eq_same, Fw.coeff_one_nsmulSeries, mul_pow,
      ← mul_assoc, ← map_pow, ← map_mul, PowerSeries.coeff_def Finsupp.single_eq_same,
      MvPowerSeries.coeff_C_mul, ← PowerSeries.coeff_def Finsupp.single_eq_same,
      show (MvPowerSeries.X () : PowerSeries BrownPetersonRatCoopRing) = PowerSeries.X from rfl,
      PowerSeries.coeff_X_pow_self, mul_one, Algebra.algebraMap_self, RingHom.id_apply,
      mul_comm] at hhc; exact hhc
  have hcoeff_eq : PowerSeries.coeff N (Fw.nsmulSeries p) -
      PowerSeries.coeff N (Fu.nsmulSeries p) =
      ((1 : BrownPetersonRatCoopRing) - (p : BrownPetersonRatCoopRing) ^ (N - 1)) *
        w n.succPNat := by
    rw [← map_sub, ← hlin_of hΔ_ord, hLu_diff, map_sub, map_nsmul, hsub_N,
      show PowerSeries.coeff N δ = (p : ℚ)⁻¹ • w n.succPNat by
        rw [map_sub, TauCeti.coeff_hazewinkelLog_pow _ hp.one_lt,
          TauCeti.coeff_hazewinkelLog_pow _ hp.one_lt, hlog_succ],
      nsmul_eq_mul, mul_smul_comm, TauCeti.inv_natCast_smul_natCast_mul hp.ne_zero,
      show (p : BrownPetersonRatCoopRing) ^ N =
        (p : BrownPetersonRatCoopRing) ^ (N - 1) * (p : BrownPetersonRatCoopRing) by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)],
      mul_assoc, mul_smul_comm, TauCeti.inv_natCast_smul_natCast_mul hp.ne_zero]; ring
  obtain ⟨uUnit, huUnit⟩ := isUnit_sub_pow_in_intLocalAtPrime p (m := N - 1) (by omega)
  have hinv_mem : bpCoopToRat p (C (C (↑uUnit⁻¹ : IntLocalAtPrime p))) *
      (PowerSeries.coeff N (Fw.nsmulSeries p) - PowerSeries.coeff N (Fu.nsmulSeries p)) ∈
      (bpCoopToRat p).range :=
    (bpCoopToRat p).range.mul_mem ⟨_, rfl⟩ ((bpCoopToRat p).range.sub_mem hFw_mem hFu_mem)
  rw [hcoeff_eq, ← mul_assoc, show bpCoopToRat p (C (C (↑uUnit⁻¹ : IntLocalAtPrime p))) *
      ((1 : BrownPetersonRatCoopRing) - (p : BrownPetersonRatCoopRing) ^ (N - 1)) = 1 by
    rw [show ((1 : BrownPetersonRatCoopRing) - (p : BrownPetersonRatCoopRing) ^ (N - 1)) =
        bpCoopToRat p (C (C (↑uUnit : IntLocalAtPrime p))) by rw [huUnit]; simp,
      ← map_mul, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, map_one],
    one_mul] at hinv_mem; exact hinv_mem

/-- **Key integrality theorem**: every rational right-unit image $\eta_{R, \mathbb{Q}}^{BP}(v_j)$
lies in the integral subring $(BP_* BP) \hookrightarrow (BP_* BP) \otimes \mathbb{Q}$, proved via
Hazewinkel's functional equation lemma and strong induction on the one-variable $p$-series
`nsmulSeries p`. -/
theorem bpRatRightUnit_X_mem_range (p : ℕ) [Fact p.Prime] (j : ℕ+) :
    bpRatRightUnit p (X j) ∈ (bpCoopToRat p).range := by
  have hp : p.Prime := Fact.out
  set A : Subring BrownPetersonRatCoopRing := (bpCoopToRat p).range
  set s := TauCeti.hazewinkelFunctionalCoeff p (C ∘ (X : ℕ+ → BrownPetersonRatRing))
  have hσp := bpRatCoopFrob_lifts_frobenius p
  have hσA : Set.MapsTo (bpRatCoopFrob p) A A := fun a ha ↦ by
    obtain ⟨b, hb, hab⟩ := hσp a ha
    rw [← sub_add_cancel (bpRatCoopFrob p a) (a ^ p), hab]
    exact A.add_mem (A.mul_mem (natCast_mem A p) hb) (A.pow_mem ha p)
  have hs : ∀ i, (p : BrownPetersonRatCoopRing) * s i ∈ A := fun i ↦ by
    rcases i with _ | i
    · simp [s]
    · rw [show i + 1 = (i.succPNat : ℕ) from rfl,
        show s i.succPNat = (p : ℚ)⁻¹ • C (X i.succPNat) by
          simpa [s, Function.comp_apply] using TauCeti.hazewinkelFunctionalCoeff_pos (p := p)
            (C ∘ (X : ℕ+ → BrownPetersonRatRing)) i.succPNat,
        mul_smul_comm, TauCeti.inv_natCast_smul_natCast_mul hp.ne_zero]
      exact ⟨C (X i.succPNat), by simp⟩
  set w : ℕ+ → BrownPetersonRatCoopRing := bpRatRightUnit p ∘ X
  have hFR_mem (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff d (TauCeti.hazewinkelFormalGroup p w).toPowerSeries ∈ A := by
    rw [TauCeti.hazewinkelFormalGroup_def]
    exact TauCeti.coeff_inv_smul_𝔾ₐ_toPowerSeries_mem hσA hσp hs
      (TauCeti.hazewinkelLog p w) ⟨1, A.one_mem, by simp⟩
      (satisfiesFunctionalEquation_bpRightLog p) d
  have hFR_nsmul (k : ℕ) :
      PowerSeries.coeff k ((TauCeti.hazewinkelFormalGroup p w).nsmulSeries p) ∈ A := by
    rw [← FormalGroup.map_ofMap (bpCoopToRat p) (bpCoopToRat_injective p)
        (fun d ↦ (hFR_mem d).choose) (TauCeti.hazewinkelFormalGroup p w)
        (MvPowerSeries.ext fun d ↦ (hFR_mem d).choose_spec),
      FormalGroup.coeff_nsmulSeries_map]; exact ⟨_, rfl⟩
  have hmain : ∀ n : ℕ, w n.succPNat ∈ A := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      set u : ℕ+ → BrownPetersonRatCoopRing := fun i ↦ if (i : ℕ) ≤ n then w i else 0
      have hu_mem (i : ℕ+) : u i ∈ A := by
        by_cases hi : (i : ℕ) ≤ n
        · simp only [u, hi, ↓reduceIte]
          simpa using ih i.natPred (by have := i.pos; simp [PNat.natPred]; omega)
        · simp [u, hi, A.zero_mem]
      have hFu_nsmul : PowerSeries.coeff (p ^ (n + 1))
          ((TauCeti.hazewinkelFormalGroup p u).nsmulSeries p) ∈ A := by
        rw [← show (TauCeti.hazewinkelIntegralFormalGroup p (fun i ↦ (hu_mem i).choose)).map
            (bpCoopToRat p) = TauCeti.hazewinkelFormalGroup p u by
          rw [TauCeti.map_hazewinkelIntegralFormalGroup,
            show bpCoopToRat p ∘ (fun i ↦ (hu_mem i).choose) = u from
              funext fun i ↦ (hu_mem i).choose_spec,
            TauCeti.hazewinkelIntegralFormalGroup_eq_hazewinkelFormalGroup],
          FormalGroup.coeff_nsmulSeries_map]; exact ⟨_, rfl⟩
      exact hazewinkel_param_mem_of_nsmul_coeff_mem p w u n
        (fun i hi ↦ ite_eq_left hi) (by simp [u, Nat.succPNat_coe])
        (hFR_nsmul (p ^ (n + 1))) hFu_nsmul
  simpa [w] using hmain j.natPred

/-- The **integral Brown–Peterson right unit** $\eta_R^{BP} \colon BP_* \to BP_* BP$,
formalized as a `RingHom` fixing $\mathbb{Z}_{(p)}$ (see `bpRightUnitAlgHom` for the
$\mathbb{Z}_{(p)}$-algebra homomorphism). -/
noncomputable def bpRightUnit (p : ℕ) [Fact p.Prime] :
    BrownPetersonRing p →+* BrownPetersonCoopRing p :=
  eval₂Hom (C.comp C) (fun j : ℕ+ ↦ (bpRatRightUnit_X_mem_range p j).choose)

theorem bpRightUnit_def (p : ℕ) [Fact p.Prime] :
    bpRightUnit p = eval₂Hom (C.comp C) (fun j : ℕ+ ↦ (bpRatRightUnit_X_mem_range p j).choose) :=
  by rw [bpRightUnit]

@[simp, grind =] theorem bpRightUnit_C (p : ℕ) [Fact p.Prime] (r : IntLocalAtPrime p) :
    bpRightUnit p (C r) = C (C r) := by simp [bpRightUnit_def]

/-- **Rational compatibility of `bpRightUnit`**. -/
@[simp, grind =] theorem bpCoopToRat_comp_bpRightUnit (p : ℕ) [Fact p.Prime] :
    (bpCoopToRat p).comp (bpRightUnit p) = (bpRatRightUnit p).comp (bpToRat p) :=
  ringHom_ext (fun _ ↦ by simp [bpRightUnit_def, bpCoopToRat_def, bpToRat_def])
    fun j ↦ by simpa [bpRightUnit_def] using (bpRatRightUnit_X_mem_range p j).choose_spec

@[simp, grind =] theorem bpCoopToRat_bpRightUnit (p : ℕ) [Fact p.Prime] (x) :
    bpCoopToRat p (bpRightUnit p x) = bpRatRightUnit p (bpToRat p x) :=
  RingHom.congr_fun (bpCoopToRat_comp_bpRightUnit p) x

/-- **Counit retraction of the right unit**: $\varepsilon^{BP} \circ \eta_R^{BP} =
\mathrm{id}_{BP_*}$. -/
@[simp, grind =] theorem bpCounit_comp_bpRightUnit (p : ℕ) [Fact p.Prime] :
    (bpCounit p).comp (bpRightUnit p) = RingHom.id (BrownPetersonRing p) := by
  let ratCounit : BrownPetersonRatCoopRing →+* BrownPetersonRatRing :=
    eval₂Hom (RingHom.id BrownPetersonRatRing) (fun _ ↦ 0)
  have hcomm : (bpToRat p).comp (bpCounit p) = ratCounit.comp (bpCoopToRat p) :=
    ringHom_ext' (ringHom_ext (fun _ ↦ by simp [ratCounit]) (fun _ ↦ by simp [ratCounit]))
      (fun _ ↦ by simp [ratCounit])
  have hrat_counit : ratCounit.comp (bpRatRightUnit p) = RingHom.id BrownPetersonRatRing := by
    have hlog : TauCeti.hazewinkelLogCoeff p ((ratCounit.comp (bpRatRightUnit p)) ∘ X) =
        TauCeti.hazewinkelLogCoeff p X := funext fun n ↦ by
      rw [← TauCeti.map_hazewinkelLogCoeff, ← bpLogCoeff_def, RingHom.comp_apply,
        map_bpRatRightUnit_bpLogCoeff, bpRightLogCoeff_def, map_sum, Finset.sum_eq_single n]
      · simp [ratCounit]
      · intro i hi hne
        have hpos : 0 < n - i := by
          have := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne; omega
        rw [map_mul, map_pow, bpRatCoopGen_def, dite_eq_left hpos,
          show ratCounit (X ⟨n - i, hpos⟩) = 0 from eval₂Hom_X' _ _ _,
          zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero), mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
    exact ringHom_ext (fun _ ↦ by simp [ratCounit])
      (fun j ↦ congrFun (TauCeti.hazewinkelLogCoeff_injective (Fact.out : p.Prime).ne_zero hlog) j)
  refine RingHom.ext fun x ↦ bpToRat_injective p ?_
  have h1 := RingHom.congr_fun hcomm (bpRightUnit p x)
  simp only [RingHom.comp_apply, bpCoopToRat_bpRightUnit] at h1
  rw [RingHom.comp_apply, h1]; exact RingHom.congr_fun hrat_counit (bpToRat p x)

@[simp, grind =] theorem bpCounit_bpRightUnit (p : ℕ) [Fact p.Prime] (x) :
    bpCounit p (bpRightUnit p x) = x := RingHom.congr_fun (bpCounit_comp_bpRightUnit p) x

/-- **Exact formula at $n = 1$**: $\eta_R^{BP}(v_1) = \eta_L^{BP}(v_1) + p \cdot t_1$. -/
@[simp, grind =] theorem bpRightUnit_X_one (p : ℕ) [Fact p.Prime] :
    bpRightUnit p (X 1) = bpLeftUnit p (X 1) + (p : BrownPetersonCoopRing p) * X 1 := by
  apply bpCoopToRat_injective p
  rw [bpCoopToRat_bpRightUnit, bpToRat_X, map_add, map_mul, map_natCast, bpLeftUnit_apply,
    bpCoopToRat_C, bpToRat_X, bpCoopToRat_X]
  have h1 := bpRatRightUnit_X_succ p 0
  rw [show (0 : ℕ).succPNat = 1 from PNat.eq (Nat.succPNat_coe 0), Finset.range_zero,
    Finset.sum_empty, sub_zero, bpRightLogCoeff_one, bpLogCoeff_one,
    show (C ((p : ℚ)⁻¹ • (X 1 : BrownPetersonRatRing)) : BrownPetersonRatCoopRing) =
      (p : ℚ)⁻¹ • C (X 1) by rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl, mul_add] at h1
  rw [h1, mul_smul_comm, TauCeti.inv_natCast_smul_natCast_mul (Fact.out : p.Prime).ne_zero,
    add_comm]

/-! ### Exact modulo-$I^2$ linear congruence and cotangent action -/

private noncomputable def bpRatAug : BrownPetersonRatCoopRing →+* ℚ :=
  eval₂Hom (eval (fun _ ↦ (0 : ℚ))) (fun _ ↦ 0)

private noncomputable def bpRatAugIdeal : Ideal BrownPetersonRatCoopRing := RingHom.ker bpRatAug

private lemma mem_nested_augIdeal_sq_iff {R : Type*} [CommRing R]
    (f : MvPolynomial ℕ+ (MvPolynomial ℕ+ R)) :
    f ∈ (RingHom.ker (eval₂Hom (eval (fun _ : ℕ+ ↦ (0 : R))) (fun _ : ℕ+ ↦ (0 : R)))) ^ 2 ↔
      (f.coeff 0).coeff 0 = 0 ∧ (∀ i : ℕ+, (f.coeff 0).coeff (Finsupp.single i 1) = 0) ∧
        (∀ j : ℕ+, (f.coeff (Finsupp.single j 1)).coeff 0 = 0) := by
  let aug : MvPolynomial ℕ+ (MvPolynomial ℕ+ R) →+* R :=
    eval₂Hom (eval (fun _ : ℕ+ ↦ (0 : R))) (fun _ : ℕ+ ↦ (0 : R))
  set J : Ideal (MvPolynomial ℕ+ (MvPolynomial ℕ+ R)) := RingHom.ker aug
  have haug_eq (g) : aug g = (g.coeff 0).coeff 0 := by
    induction g using MvPolynomial.induction_on with
    | C _ => simp [aug, constantCoeff_eq]
    | add _ _ h₁ h₂ => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
    | mul_X g j _ =>
      have h0 : (g * X j).coeff 0 = 0 := by rw [mul_comm, coeff_X_mul']; simp
      simp [aug, h0]
  have hmemJ (g) : g ∈ J ↔ (g.coeff 0).coeff 0 = 0 := by rw [RingHom.mem_ker, haug_eq]
  have hdeg_split (d : ℕ+ →₀ ℕ) (hd : 1 ≤ d.degree) :
      ∃ j d', Finsupp.single j 1 + d' = d := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < d j := by
      by_contra! hall
      have h0 : d = 0 := Finsupp.ext fun s ↦ Nat.eq_zero_of_le_zero (hall s); simp [h0] at hd
    refine ⟨j, d - Finsupp.single j 1, Finsupp.ext fun s ↦ ?_⟩
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hs <;> [subst hs; skip] <;> omega
  have hdeg1_eq (d : ℕ+ →₀ ℕ) (hd : d.degree = 1) : ∃ j, d = Finsupp.single j 1 := by
    obtain ⟨j, d', hd'⟩ := hdeg_split d (by omega)
    have h0 : d' = 0 := (Finsupp.degree_eq_zero_iff _).mp
      (by have := congrArg Finsupp.degree hd'; simp at this; omega)
    exact ⟨j, by simpa [h0] using hd'.symm⟩
  have hdeg2_split (d : ℕ+ →₀ ℕ) (hd : 2 ≤ d.degree) :
      ∃ i₁ i₂ d₂, Finsupp.single i₁ 1 + (Finsupp.single i₂ 1 + d₂) = d := by
    obtain ⟨i₁, d₁, hd₁⟩ := hdeg_split d (by omega)
    obtain ⟨i₂, d₂, hd₂⟩ := hdeg_split d₁
      (by have := congrArg Finsupp.degree hd₁; simp at this; omega)
    exact ⟨i₁, i₂, d₂, by rw [hd₂, hd₁]⟩
  constructor
  · intro hf; rw [pow_two] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_)
      (fun _ _ ⟨ha0, hai, haj⟩ ⟨hb0, hbi, hbj⟩ ↦
        ⟨by simp [AddMonoidAlgebra.coeff_add, ha0, hb0],
          fun i ↦ by simp [AddMonoidAlgebra.coeff_add, hai i, hbi i],
          fun j ↦ by simp [AddMonoidAlgebra.coeff_add, haj j, hbj j]⟩)
    have ha0 := (hmemJ a).mp ha; have hb0 := (hmemJ b).mp hb
    have hdeg1_zero (pq : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) (h : pq.1.degree + pq.2.degree = 1) :
        pq.1 = 0 ∨ pq.2 = 0 := by
      rcases Nat.eq_zero_or_pos pq.1.degree with h1 | h1
      · exact Or.inl ((Finsupp.degree_eq_zero_iff _).mp h1)
      · exact Or.inr ((Finsupp.degree_eq_zero_iff _).mp (by omega))
    refine ⟨by rw [← haug_eq, map_mul, haug_eq, ha0, zero_mul], fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have h1 := hdeg1_zero pq (by rw [← map_add, Finset.mem_antidiagonal.mp hpq]; simp)
      rcases h1 with h1 | h2 <;> [simp [h1, ha0]; simp [h2, hb0]]
    · rw [coeff_mul, ← constantCoeff_eq, map_sum]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [map_mul, constantCoeff_eq, constantCoeff_eq]
      have h1 := hdeg1_zero pq (by rw [← map_add, Finset.mem_antidiagonal.mp hpq]; simp)
      rcases h1 with h1 | h2 <;> [simp [h1, ha0]; simp [h2, hb0]]
  · rintro ⟨hc0, hci, hcj⟩; rw [f.as_sum]; refine Ideal.sum_mem _ fun d _ ↦ ?_
    by_cases hd0 : d.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff _).mp hd0, monomial_zero', (f.coeff 0).as_sum, map_sum]
      refine Ideal.sum_mem _ fun e he ↦ ?_
      have he2 : 2 ≤ e.degree := by
        by_contra hlt
        rcases (show e.degree = 0 ∨ e.degree = 1 by omega) with he0 | he1
        · exact mem_support_iff.mp he (((Finsupp.degree_eq_zero_iff _).mp he0) ▸ hc0)
        · obtain ⟨i, rfl⟩ := hdeg1_eq e he1; exact mem_support_iff.mp he (hci i)
      obtain ⟨i₁, i₂, e₂, he⟩ := hdeg2_split e he2
      rw [show monomial e ((f.coeff 0).coeff e) = X i₁ * (X i₂ * monomial e₂ ((f.coeff 0).coeff e))
        by rw [X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul, he],
        map_mul, map_mul, pow_two]
      exact Ideal.mul_mem_mul ((hmemJ _).mpr (by simp))
        (Ideal.mul_mem_right _ _ ((hmemJ _).mpr (by simp)))
    · by_cases hd1 : d.degree = 1
      · obtain ⟨j, rfl⟩ := hdeg1_eq d hd1; rw [← C_mul_X_eq_monomial, pow_two]
        exact Ideal.mul_mem_mul ((hmemJ _).mpr (by simp [hcj j])) ((hmemJ _).mpr (by simp))
      · obtain ⟨j₁, j₂, d₂, hd⟩ := hdeg2_split d (by omega)
        rw [show monomial d (f.coeff d) = X j₁ * (X j₂ * monomial d₂ (f.coeff d)) by
          rw [X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul, hd], pow_two]
        exact Ideal.mul_mem_mul ((hmemJ _).mpr (by simp))
          (Ideal.mul_mem_right _ _ ((hmemJ _).mpr (by simp)))

private lemma mem_bpAugIdeal_sq_iff_rat (p : ℕ) [Fact p.Prime] (x : BrownPetersonCoopRing p) :
    x ∈ bpAugIdeal p ^ 2 ↔ bpCoopToRat p x ∈ bpRatAugIdeal ^ 2 := by
  have hinj (r : IntLocalAtPrime p) : intLocalAtPrimeToRat p r = 0 ↔ r = 0 :=
    ⟨fun hr ↦ intLocalAtPrimeToRat_injective p (hr.trans (map_zero _).symm), (· ▸ map_zero _)⟩
  rw [show bpAugIdeal p = RingHom.ker (eval₂Hom
      (eval (fun _ : ℕ+ ↦ (0 : IntLocalAtPrime p))) (fun _ : ℕ+ ↦ 0)) by
        rw [bpAugIdeal_def, bpAugmentation_def, bpBaseAugmentation_def],
    mem_nested_augIdeal_sq_iff, bpRatAugIdeal, bpRatAug, mem_nested_augIdeal_sq_iff]
  simp only [bpCoopToRat_def, bpToRat_def, coeff_map, hinj]

private lemma bpLogCoeff_mem_bpRatAugIdeal_and_linear (p : ℕ) [Fact p.Prime] (n : ℕ) :
    C (bpLogCoeff p (n + 1)) ∈ bpRatAugIdeal ∧
      (p : BrownPetersonRatCoopRing) * C (bpLogCoeff p (n + 1)) - C (X n.succPNat) ∈
        bpRatAugIdeal ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hrec := congrArg (C : BrownPetersonRatRing →+* BrownPetersonRatCoopRing)
      (natCast_mul_bpLogCoeff_succ p n)
    rw [map_mul, map_natCast, map_sum, Finset.sum_range_succ'] at hrec
    simp only [bpLogCoeff_zero, one_mul, Nat.sub_zero, pow_zero, pow_one, map_mul, map_pow] at hrec
    have hsub : (p : BrownPetersonRatCoopRing) * C (bpLogCoeff p (n + 1)) - C (X n.succPNat) ∈
        bpRatAugIdeal ^ 2 := by
      rw [hrec, add_sub_cancel_right]
      exact Ideal.sum_mem _ fun i hi ↦ by
        rw [pow_two]; exact Ideal.mul_mem_mul (ih i (Finset.mem_range.mp hi)).1
          (Ideal.pow_mem_of_mem _ (by change bpRatAug _ = 0; simp [bpRatAug]) _
            (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos))
    refine ⟨?_, hsub⟩
    have hpmem : (p : BrownPetersonRatCoopRing) * C (bpLogCoeff p (n + 1)) ∈ bpRatAugIdeal := by
      simpa using Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero hsub)
        (show C (X n.succPNat) ∈ bpRatAugIdeal by change bpRatAug _ = 0; simp [bpRatAug])
    have h0 : bpRatAug ((p : BrownPetersonRatCoopRing) * C (bpLogCoeff p (n + 1))) = 0 := hpmem
    rw [map_mul, map_natCast] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- **Exact modulo-$I^2$ congruence for the Brown–Peterson right unit**: for every prime $p$ and
every $n \in \mathbb{N}_+$, $\eta_R^{BP}(v_n) - (\eta_L^{BP}(v_n) + p t_n) \in I^2$ in $BP_* BP$. -/
theorem bpRightUnit_X_sub_mem_sq (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    bpRightUnit p (X n) - (bpLeftUnit p (X n) + (p : BrownPetersonCoopRing p) * X n) ∈
      bpAugIdeal p ^ 2 := by
  rw [mem_bpAugIdeal_sq_iff_rat]
  simp only [map_sub, map_add, map_mul, map_natCast, bpCoopToRat_bpRightUnit, bpToRat_X,
    bpLeftUnit_apply, bpCoopToRat_C, bpCoopToRat_X]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, m.succPNat = n := ⟨n.natPred, PNat.succPNat_natPred n⟩
  have hp : p.Prime := Fact.out
  have hRL_mem (k : ℕ) : bpRightLogCoeff p (k + 1) ∈ bpRatAugIdeal := by
    rw [bpRightLogCoeff_def]; refine Ideal.sum_mem _ fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simpa [bpRatCoopGen_succ] using (show (X k.succPNat : BrownPetersonRatCoopRing) ∈
        bpRatAugIdeal from eval₂Hom_X' _ _ _)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact Ideal.mul_mem_right _ _ (bpLogCoeff_mem_bpRatAugIdeal_and_linear p j).1
  have hRU_mem (k : ℕ) : bpRatRightUnit p (X k.succPNat) ∈ bpRatAugIdeal := by
    rw [bpRatRightUnit_X_succ]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hRL_mem k))
      (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hRL_mem i))
  have hRL_lin : (p : BrownPetersonRatCoopRing) * bpRightLogCoeff p (m + 1) -
        (C (X m.succPNat) + (p : BrownPetersonRatCoopRing) * X m.succPNat) ∈
      bpRatAugIdeal ^ 2 := by
    rw [bpRightLogCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [bpLogCoeff_zero, map_one, one_mul, Nat.sub_zero, pow_zero, pow_one,
      bpRatCoopGen_succ, Nat.sub_self, bpRatCoopGen_zero, one_pow, mul_one]
    have hmid : ∑ i ∈ Finset.range m, C (bpLogCoeff p (i + 1)) *
        bpRatCoopGen (m + 1 - (i + 1)) ^ p ^ (i + 1) ∈ bpRatAugIdeal ^ 2 :=
      Ideal.sum_mem _ fun i hi ↦ by
        have hpos : 0 < m + 1 - (i + 1) := by have := Finset.mem_range.mp hi; omega
        rw [pow_two]; exact Ideal.mul_mem_mul (bpLogCoeff_mem_bpRatAugIdeal_and_linear p i).1
          (Ideal.pow_mem_of_mem _
            (by rw [bpRatCoopGen_def, dite_eq_left hpos]; exact eval₂Hom_X' _ _ _) _
            (Nat.one_le_pow _ _ hp.pos))
    rw [show (p : BrownPetersonRatCoopRing) * ((∑ i ∈ Finset.range m,
          C (bpLogCoeff p (i + 1)) * bpRatCoopGen (m + 1 - (i + 1)) ^ p ^ (i + 1)) +
          X m.succPNat + C (bpLogCoeff p (m + 1))) -
        (C (X m.succPNat) + (p : BrownPetersonRatCoopRing) * X m.succPNat) =
        (p : BrownPetersonRatCoopRing) * (∑ i ∈ Finset.range m,
          C (bpLogCoeff p (i + 1)) * bpRatCoopGen (m + 1 - (i + 1)) ^ p ^ (i + 1)) +
          ((p : BrownPetersonRatCoopRing) * C (bpLogCoeff p (m + 1)) - C (X m.succPNat)) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmid)
      (bpLogCoeff_mem_bpRatAugIdeal_and_linear p m).2
  rw [bpRatRightUnit_X_succ, sub_right_comm]
  exact Ideal.sub_mem _ hRL_lin (Ideal.sum_mem _ fun i _ ↦ by
    rw [pow_two]; exact Ideal.mul_mem_mul (hRL_mem i)
      (Ideal.pow_mem_of_mem _ (hRU_mem _) _ (Nat.one_le_pow _ _ hp.pos)))

/-- The integral right unit sends `bpBaseAugIdeal p` into `bpAugIdeal p`. -/
theorem bpBaseAugIdeal_le_comap_bpRightUnit (p : ℕ) [Fact p.Prime] :
    bpBaseAugIdeal p ≤ (bpAugIdeal p).comap (bpRightUnit p) := by
  intro x hx
  have haug : (bpAugmentation p).comp (bpRightUnit p) = bpBaseAugmentation p :=
    ringHom_ext (fun _ ↦ by simp) fun j ↦ by
      simp only [RingHom.comp_apply, bpBaseAugmentation_X]
      exact (mem_bpAugIdeal_iff p).mp (by
        simpa using Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero (bpRightUnit_X_sub_mem_sq p j))
          (Ideal.add_mem _ (bpLeftUnit_X_mem_bpAugIdeal p j)
            (Ideal.mul_mem_left _ (p : BrownPetersonCoopRing p) (X_mem_bpAugIdeal p j))))
  rw [Ideal.mem_comap, mem_bpAugIdeal_iff]
  simpa [RingHom.comp_apply] using
    (RingHom.congr_fun haug x).trans ((mem_bpBaseAugIdeal_iff p).mp hx)

/-- `bpRightUnit p` as a $\mathbb{Z}_{(p)}$-algebra homomorphism $BP_* \to BP_* BP$. -/
noncomputable def bpRightUnitAlgHom (p : ℕ) [Fact p.Prime] :
    BrownPetersonRing p →ₐ[IntLocalAtPrime p] BrownPetersonCoopRing p where
  __ := bpRightUnit p
  commutes' r := bpRightUnit_C p r

@[simp, grind =] theorem bpRightUnitAlgHom_apply (p : ℕ) [Fact p.Prime] (x) :
    bpRightUnitAlgHom p x = bpRightUnit p x := by rw [bpRightUnitAlgHom]; rfl

/-- The **induced cotangent-space right unit**
$\overline{\eta_R^{BP}} \colon I_{BP} / I_{BP}^2 \to_{\mathbb{Z}_{(p)}} I / I^2$. -/
noncomputable def bpRightUnitCotangent (p : ℕ) [Fact p.Prime] :
    (bpBaseAugIdeal p).Cotangent →ₗ[IntLocalAtPrime p] (bpAugIdeal p).Cotangent :=
  Ideal.mapCotangent (bpBaseAugIdeal p) (bpAugIdeal p) (bpRightUnitAlgHom p)
    (fun x hx ↦ by
      rw [Ideal.mem_comap]; change bpRightUnitAlgHom p x ∈ bpAugIdeal p
      rw [bpRightUnitAlgHom_apply]; exact bpBaseAugIdeal_le_comap_bpRightUnit p hx)

theorem bpRightUnitCotangent_def (p : ℕ) [Fact p.Prime] :
    bpRightUnitCotangent p =
      Ideal.mapCotangent (bpBaseAugIdeal p) (bpAugIdeal p) (bpRightUnitAlgHom p)
        (fun x hx ↦ by
          rw [Ideal.mem_comap]; change bpRightUnitAlgHom p x ∈ bpAugIdeal p
          rw [bpRightUnitAlgHom_apply]; exact bpBaseAugIdeal_le_comap_bpRightUnit p hx) := by
  rw [bpRightUnitCotangent]

/-- **Cotangent formula for the Brown–Peterson right unit**: on $I / I^2$,
$\overline{\eta_R^{BP}}(\bar{v}_n) = \bar{v}_n + p \cdot \bar{t}_n$. -/
@[simp, grind =] theorem bpRightUnitCotangent_toCotangent_X (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    bpRightUnitCotangent p ((bpBaseAugIdeal p).toCotangent ⟨X n, by simp⟩) =
      (bpAugIdeal p).toCotangent ⟨bpLeftUnit p (X n), bpLeftUnit_X_mem_bpAugIdeal p n⟩ +
        (p : IntLocalAtPrime p) • (bpAugIdeal p).toCotangent ⟨X n, X_mem_bpAugIdeal p n⟩ := by
  have hsmul : (p : IntLocalAtPrime p) • (bpAugIdeal p).toCotangent ⟨X n, X_mem_bpAugIdeal p n⟩ =
      (bpAugIdeal p).toCotangent ⟨(p : BrownPetersonCoopRing p) * X n,
        Ideal.mul_mem_left _ _ (X_mem_bpAugIdeal p n)⟩ := by
    rw [← algebraMap_smul (BrownPetersonCoopRing p) (p : IntLocalAtPrime p), ← map_smul]
    exact congrArg (bpAugIdeal p).toCotangent (Subtype.ext (by simp))
  rw [bpRightUnitCotangent_def, Ideal.mapCotangent_toCotangent, hsmul, ← map_add,
    Ideal.toCotangent_eq]
  simpa [bpRightUnitAlgHom_apply] using bpRightUnit_X_sub_mem_sq p n

/-! ### Non-degeneracy and source-typo witnesses -/

private lemma eval_zero_C_bpLogCoeff (p : ℕ) [Fact p.Prime] (f : ℕ+ → ℚ) (k : ℕ) :
    eval₂Hom (eval (fun _ ↦ (0 : ℚ))) f (C (bpLogCoeff p (k + 1))) = 0 := by
  have h0 : bpRatAug (C (bpLogCoeff p (k + 1))) = 0 :=
    (bpLogCoeff_mem_bpRatAugIdeal_and_linear p k).1
  simpa [bpRatAug] using h0

/-- **Non-degeneracy of the $I^2$ remainder at $n = 2$**:
$\eta_R^{BP}(v_2) \ne \eta_L^{BP}(v_2) + p t_2$ in $BP_* BP$. -/
theorem bpRightUnit_X_two_ne_linear (p : ℕ) [Fact p.Prime] :
    bpRightUnit p (X 2) ≠ bpLeftUnit p (X 2) + (p : BrownPetersonCoopRing p) * X 2 := by
  have hp : p.Prime := Fact.out
  intro heq
  have hrat := congrArg (bpCoopToRat p) heq
  rw [bpCoopToRat_bpRightUnit, bpToRat_X, map_add, map_mul, map_natCast, bpLeftUnit_apply,
    bpCoopToRat_C, bpToRat_X, bpCoopToRat_X] at hrat
  let ev : BrownPetersonRatCoopRing →+* ℚ :=
    eval₂Hom (eval (fun _ ↦ (0 : ℚ))) (fun j : ℕ+ ↦ if j = 1 then 1 else 0)
  have hev_RL2 : ev (bpRightLogCoeff p 2) = 0 := by
    rw [bpRightLogCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [bpLogCoeff_zero, map_one, one_mul, Nat.sub_zero, pow_zero, pow_one, map_add,
      map_mul, map_pow, ev, eval_zero_C_bpLogCoeff, zero_mul, add_zero, Nat.sub_self,
      bpRatCoopGen_zero, one_pow, mul_one]
    rw [show bpRatCoopGen 2 = X 2 by simpa using bpRatCoopGen_pnat 2]; simp
  have hev_RU1 : ev (bpRatRightUnit p (X 1)) = (p : ℚ) := by
    have h1 := congrArg (bpCoopToRat p) (bpRightUnit_X_one p)
    simp only [bpCoopToRat_bpRightUnit, bpToRat_X, map_add, map_mul, map_natCast, bpLeftUnit_apply,
      bpCoopToRat_C, bpCoopToRat_X] at h1
    rw [h1, map_add, map_mul, map_natCast]; simp [ev]
  have h2_rec := congrArg ev (bpRatRightUnit_X_succ p 1)
  rw [show (1 : ℕ).succPNat = 2 from PNat.eq (Nat.succPNat_coe 1), map_sub, map_mul, map_natCast,
    hev_RL2, mul_zero, Finset.sum_range_one, map_mul, map_pow, Nat.sub_self,
    show (0 : ℕ).succPNat = 1 from PNat.eq (Nat.succPNat_coe 0), bpRightLogCoeff_one, map_add,
    eval_zero_C_bpLogCoeff, add_zero, show ev (X 1) = 1 by simp [ev], hev_RU1, one_mul, zero_sub,
    zero_add, pow_one] at h2_rec
  have h2_lin : ev (bpRatRightUnit p (X 2)) = 0 := by
    rw [hrat, map_add, map_mul, map_natCast]; simp [ev]
  exact pow_ne_zero p (Nat.cast_ne_zero.mpr hp.ne_zero) (neg_eq_zero.mp (h2_rec.symm.trans h2_lin))

/-- **Lower-bound index sharpness witness**: at $n = 1$,
$\sum_{i \in \mathrm{Ico}\,1\,1} \ell_i v_{1 - i}^{p^i} = 0 \ne p \ell_1$. -/
theorem bpLogCoeff_source_typo_one (p : ℕ) [Fact p.Prime] :
    (∑ i ∈ Finset.Ico 1 1, bpLogCoeff p i * X (1 - i).succPNat ^ p ^ i) ≠
      (p : BrownPetersonRatRing) * bpLogCoeff p 1 := by
  rw [Finset.Ico_self, Finset.sum_empty, bpLogCoeff_one, mul_smul_comm,
    TauCeti.inv_natCast_smul_natCast_mul (Fact.out : p.Prime).ne_zero]
  intro h0; have h1 := congrArg (eval (fun _ ↦ (1 : ℚ))) h0; simp at h1

/-- **Exponent sharpness witness**: at $n = 2$, replacing the exponent $p^i$ in
$\sum_{i = 0}^2 \ell_i t_{2 - i}^{p^i}$ by $p^2$ yields a distinct element. -/
theorem bpRightLogCoeff_source_typo_two (p : ℕ) [Fact p.Prime] :
    (∑ i ∈ Finset.range 3, C (bpLogCoeff p i) * bpRatCoopGen (2 - i) ^ p ^ 2) ≠
      bpRightLogCoeff p 2 := by
  have hp : p.Prime := Fact.out
  intro heq
  have h := congrArg (eval₂Hom (eval (fun _ ↦ (0 : ℚ))) (fun j : ℕ+ ↦ if j = 2 then 2 else 0)) heq
  rw [bpRightLogCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [bpLogCoeff_zero, map_one, one_mul, Nat.sub_zero, pow_zero, pow_one, map_add,
    map_mul, map_pow, eval_zero_C_bpLogCoeff, zero_mul, add_zero, Nat.sub_self,
    bpRatCoopGen_zero, one_pow, mul_one] at h
  rw [show bpRatCoopGen 2 = X 2 by simpa using bpRatCoopGen_pnat 2] at h
  simp only [eval₂Hom_X', ↓reduceIte] at h
  have hgt : (2 : ℚ) < (2 : ℚ) ^ p ^ 2 := by
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by nlinarith [hp.two_le] : 1 < p ^ 2)
  linarith

end BrownPeterson
