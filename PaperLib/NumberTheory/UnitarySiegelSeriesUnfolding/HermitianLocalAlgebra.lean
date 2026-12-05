module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Local Unramified Quadratic Étale Algebras, Hermitian Dual Lattices, and Denominator Norms

This module develops the foundational local non-archimedean algebra for Hermitian Siegel series
over an unramified quadratic étale algebra $E/F$ (both split and inert) over a local discrete
valuation ring $\mathcal{O}_F$ with uniformizer $\varpi$ and finite residue field of cardinality
$q$.

## Main Definitions and Results

* `UnitarySiegel.SwapProd`, `UnitarySiegel.UnramifiedQuadEtale`: Canonical unramified quadratic
  étale algebra structure over a DVR with finite residue field, with split (`SwapProd`) and inert
  (`QuadraticAlgebra`) constructors.
* `UnitarySiegel.isDualIntegralHerm_iff_isIntegralHerm`: Self-duality
  $\mathrm{Herm}_n^*(\mathcal{O}_E) = \mathrm{Herm}_n(\mathcal{O}_E)$.
* `UnitarySiegel.QuotO`, `UnitarySiegel.QuotOE`, `UnitarySiegel.HermQuot`,
  `UnitarySiegel.denomExpQuot`, `UnitarySiegel.denomExp`, `UnitarySiegel.denomNorm`: Finite
  Hermitian quotients with exact cardinality $q^{n^2 e}$, and canonical elementary-divisor
  denominator exponent and norm with $\mathrm{GL}_n(\mathcal{O}_E)$- and integral-shift invariance.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

/-! ### Section 1: Canonical Split Quadratic Étale Algebra (`SwapProd`) -/

/-- Canonical split quadratic étale algebra $R \times R$ with swap involution. -/
structure SwapProd (R : Type*) where
  /-- First coordinate. -/
  fst : R
  /-- Second coordinate. -/
  snd : R
  deriving DecidableEq

namespace SwapProd

variable {R S T : Type*}

@[ext] theorem ext {x y : SwapProd R} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

instance [SMul S R] : SMul S (SwapProd R) := ⟨fun s x ↦ ⟨s • x.fst, s • x.snd⟩⟩

instance : Star (SwapProd R) := ⟨fun x ↦ ⟨x.snd, x.fst⟩⟩

instance [SMul S T] [SMul T R] [SMul S R] [IsScalarTower S T R] :
    IsScalarTower S T (SwapProd R) := ⟨fun _ _ _ ↦ by ext <;> exact smul_assoc _ _ _⟩

instance [CommRing R] : CommRing (SwapProd R) where
  zero := ⟨0, 0⟩
  one := ⟨1, 1⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.snd * y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  npow n x := ⟨x.fst ^ n, x.snd ^ n⟩
  natCast n := ⟨n, n⟩
  intCast n := ⟨n, n⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x :=
    ext (by change ((n : ℤ) + 1) • x.fst = (n : ℤ) • x.fst + x.fst; rw [add_zsmul, one_zsmul])
      (by change ((n : ℤ) + 1) • x.snd = (n : ℤ) • x.snd + x.snd; rw [add_zsmul, one_zsmul])
  zsmul_neg' n x :=
    ext (by
          change Int.negSucc n • x.fst = -(((n : ℤ) + 1) • x.fst)
          rw [negSucc_zsmul, ← natCast_zsmul]; norm_cast)
      (by
          change Int.negSucc n • x.snd = -(((n : ℤ) + 1) • x.snd)
          rw [negSucc_zsmul, ← natCast_zsmul]; norm_cast)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _) (one_mul _)
  mul_one _ := ext (mul_one _) (mul_one _)
  zero_mul _ := ext (zero_mul _) (zero_mul _)
  mul_zero _ := ext (mul_zero _) (mul_zero _)
  left_distrib _ _ _ := ext (left_distrib _ _ _) (left_distrib _ _ _)
  right_distrib _ _ _ := ext (right_distrib _ _ _) (right_distrib _ _ _)
  mul_comm _ _ := ext (mul_comm _ _) (mul_comm _ _)
  npow_zero _ := ext (pow_zero _) (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _) (pow_succ _ _)
  natCast_zero := ext Nat.cast_zero Nat.cast_zero
  natCast_succ _ := ext (Nat.cast_succ _) (Nat.cast_succ _)
  intCast_ofNat _ := ext (Int.cast_natCast _) (Int.cast_natCast _)
  intCast_negSucc _ := ext (Int.cast_negSucc _) (Int.cast_negSucc _)

@[simp] theorem fst_zero [CommRing R] : (0 : SwapProd R).fst = 0 := rfl

@[simp] theorem snd_zero [CommRing R] : (0 : SwapProd R).snd = 0 := rfl

@[simp] theorem fst_one [CommRing R] : (1 : SwapProd R).fst = 1 := rfl

@[simp] theorem snd_one [CommRing R] : (1 : SwapProd R).snd = 1 := rfl

@[simp] theorem fst_add [CommRing R] (x y : SwapProd R) : (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem snd_add [CommRing R] (x y : SwapProd R) : (x + y).snd = x.snd + y.snd := rfl

@[simp] theorem fst_neg [CommRing R] (x : SwapProd R) : (-x).fst = -x.fst := rfl

@[simp] theorem snd_neg [CommRing R] (x : SwapProd R) : (-x).snd = -x.snd := rfl

@[simp] theorem fst_sub [CommRing R] (x y : SwapProd R) : (x - y).fst = x.fst - y.fst := rfl

@[simp] theorem snd_sub [CommRing R] (x y : SwapProd R) : (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem fst_mul [CommRing R] (x y : SwapProd R) : (x * y).fst = x.fst * y.fst := rfl

@[simp] theorem snd_mul [CommRing R] (x y : SwapProd R) : (x * y).snd = x.snd * y.snd := rfl

@[simp] theorem fst_pow [CommRing R] (x : SwapProd R) (n : ℕ) : (x ^ n).fst = x.fst ^ n := rfl

@[simp] theorem snd_pow [CommRing R] (x : SwapProd R) (n : ℕ) : (x ^ n).snd = x.snd ^ n := rfl

@[simp] theorem fst_smul [SMul S R] (s : S) (x : SwapProd R) : (s • x).fst = s • x.fst := rfl

@[simp] theorem snd_smul [SMul S R] (s : S) (x : SwapProd R) : (s • x).snd = s • x.snd := rfl

@[simp] theorem fst_star (x : SwapProd R) : (star x).fst = x.snd := rfl

@[simp] theorem snd_star (x : SwapProd R) : (star x).snd = x.fst := rfl

instance [CommRing R] : StarRing (SwapProd R) where
  star_involutive _ := ext rfl rfl
  star_mul _ _ := ext (mul_comm _ _) (mul_comm _ _)
  star_add _ _ := ext rfl rfl

instance [CommSemiring S] [CommRing R] [Algebra S R] : Algebra S (SwapProd R) where
  algebraMap :=
    { toFun := fun s ↦ ⟨algebraMap S R s, algebraMap S R s⟩
      map_one' := ext (map_one _) (map_one _)
      map_mul' := fun _ _ ↦ ext (map_mul _ _ _) (map_mul _ _ _)
      map_zero' := ext (map_zero _) (map_zero _)
      map_add' := fun _ _ ↦ ext (map_add _ _ _) (map_add _ _ _) }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := ext (Algebra.smul_def _ _) (Algebra.smul_def _ _)

@[simp] theorem fst_algebraMap [CommSemiring S] [CommRing R] [Algebra S R] (s : S) :
    (algebraMap S (SwapProd R) s).fst = algebraMap S R s := rfl

@[simp] theorem snd_algebraMap [CommSemiring S] [CommRing R] [Algebra S R] (s : S) :
    (algebraMap S (SwapProd R) s).snd = algebraMap S R s := rfl

/-- Coordinatewise ring homomorphism `SwapProd R →+* SwapProd S`. -/
@[expose] def mapRingHom [CommRing R] [CommRing S] (f : R →+* S) : SwapProd R →+* SwapProd S where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_one' := ext (map_one f) (map_one f)
  map_mul' _ _ := ext (map_mul f _ _) (map_mul f _ _)
  map_zero' := ext (map_zero f) (map_zero f)
  map_add' _ _ := ext (map_add f _ _) (map_add f _ _)

@[simp] theorem fst_mapRingHom [CommRing R] [CommRing S] (f : R →+* S) (x : SwapProd R) :
    (mapRingHom f x).fst = f x.fst := rfl

@[simp] theorem snd_mapRingHom [CommRing R] [CommRing S] (f : R →+* S) (x : SwapProd R) :
    (mapRingHom f x).snd = f x.snd := rfl

/-- Non-instance algebra `SwapProd R → SwapProd S` induced by `[Algebra R S]`. -/
@[instance_reducible, expose] def algebra (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    Algebra (SwapProd R) (SwapProd S) := (mapRingHom (algebraMap R S)).toAlgebra

/-- Canonical rank-2 `R`-basis of `SwapProd R`. -/
noncomputable def basis (R : Type*) [CommRing R] : Module.Basis (Fin 2) R (SwapProd R) :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x.fst, x.snd], invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun _ ↦ ext rfl rfl
      right_inv := fun _ ↦ by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> rfl }

/-- Trace `⟨a, b⟩ ↦ a + b` on `SwapProd R`. -/
@[expose] def quadTrace [CommRing R] : SwapProd R →ₗ[R] R where
  toFun x := x.fst + x.snd
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp [mul_add]

/-- Norm `⟨a, b⟩ ↦ a * b` on `SwapProd R`. -/
@[expose] def quadNorm [CommRing R] : SwapProd R →* R where
  toFun x := x.fst * x.snd
  map_one' := by simp
  map_mul' _ _ := by simp; ring

@[simp] theorem quadTrace_apply [CommRing R] (x : SwapProd R) : quadTrace x = x.fst + x.snd := rfl

@[simp] theorem quadNorm_apply [CommRing R] (x : SwapProd R) : quadNorm x = x.fst * x.snd := rfl

end SwapProd

/-! ### Section 2: Unramified Quadratic Étale Algebra over a Local DVR -/

/-- Canonical structure of an unramified quadratic étale algebra `E/F` (with maximal order
`O_E/O`) over a DVR `O` with uniformizer `ϖ` and finite residue field. -/
structure UnramifiedQuadEtale (O F O_E E : Type*)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F]
    [CommRing O_E] [StarRing O_E] [Algebra O O_E]
    [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
    [IsScalarTower O O_E E] [IsScalarTower O F E] where
  /-- Uniformizer of `O`. -/
  ϖ : O
  /-- Irreducibility of `ϖ`. -/
  hϖ : Irreducible ϖ
  /-- Finiteness of the residue field `O ⧸ (ϖ)`. -/
  finiteRes : Finite (O ⧸ Ideal.span {ϖ})
  /-- Quadratic sign $\epsilon = \omega_{E/F}(\varpi) \in \{+1, -1\}$. -/
  quadSign : ℤ
  /-- Dichotomy `quadSign = 1 ∨ quadSign = -1`. -/
  quadSign_eq : quadSign = 1 ∨ quadSign = -1
  /-- `algebraMap O_E E` commutes with `star`. -/
  star_algebraMap_OE_E : ∀ x : O_E, algebraMap O_E E (star x) = star (algebraMap O_E E x)
  /-- Injectivity of `O_E → E`. -/
  algebraMap_OE_E_inj : Function.Injective (algebraMap O_E E)
  /-- Injectivity of `O → O_E`. -/
  algebraMap_O_OE_inj : Function.Injective (algebraMap O O_E)
  /-- Injectivity of `F → E`. -/
  algebraMap_F_E_inj : Function.Injective (algebraMap F E)
  /-- Fixed ring of `star` on `O_E` is `O`. -/
  star_eq_self_int_iff : ∀ x : O_E, star x = x ↔ ∃ a : O, algebraMap O O_E a = x
  /-- Fixed ring of `star` on `E` is `F`. -/
  star_eq_self_field_iff : ∀ x : E, star x = x ↔ ∃ a : F, algebraMap F E a = x
  /-- Trace `E →ₗ[F] F`. -/
  quadTrace : E →ₗ[F] F
  /-- `algebraMap F E (quadTrace x) = x + star x`. -/
  algebraMap_quadTrace : ∀ x : E, algebraMap F E (quadTrace x) = x + star x
  /-- Norm `E →* F`. -/
  quadNorm : E →* F
  /-- `algebraMap F E (quadNorm x) = x * star x`. -/
  algebraMap_quadNorm : ∀ x : E, algebraMap F E (quadNorm x) = x * star x
  /-- Integral trace `O_E →ₗ[O] O`. -/
  quadTraceInt : O_E →ₗ[O] O
  /-- Trace compatibility. -/
  algebraMap_quadTraceInt :
    ∀ x : O_E, algebraMap O F (quadTraceInt x) = quadTrace (algebraMap O_E E x)
  /-- Integral norm `O_E →* O`. -/
  quadNormInt : O_E →* O
  /-- Norm compatibility. -/
  algebraMap_quadNormInt :
    ∀ x : O_E, algebraMap O F (quadNormInt x) = quadNorm (algebraMap O_E E x)
  /-- Free rank-2 `O`-basis of `O_E`. -/
  basisInt : Module.Basis (Fin 2) O O_E
  /-- Unimodularity of the trace pairing on `O_E`. -/
  trace_unimodular :
    ∀ x : E, (∀ y : O_E, quadTrace (x * algebraMap O_E E y) ∈ Set.range (algebraMap O F)) →
      x ∈ Set.range (algebraMap O_E E)
  /-- Norm surjectivity `O_Eˣ → Oˣ`. -/
  norm_surj_units : ∀ u : Oˣ, ∃ a : O_Eˣ, quadNormInt (a : O_E) = (u : O)
  /-- Compatible star-algebra equivalences with `SwapProd` in the split case. -/
  split_compat : quadSign = 1 →
    ∃ (eO : O_E ≃⋆ₐ[O] SwapProd O) (eE : E ≃⋆ₐ[F] SwapProd F),
      ∀ x : O_E, eE (algebraMap O_E E x) = SwapProd.mapRingHom (algebraMap O F) (eO x)
  /-- Inert case: `O_E` is a domain. -/
  inert_isDomain : quadSign = -1 → IsDomain O_E
  /-- Inert case: `O_E` is a DVR. -/
  inert_dvr : ∀ h : quadSign = -1, @IsDiscreteValuationRing O_E _ (inert_isDomain h)
  /-- Inert case: `ϖ` remains irreducible in `O_E`. -/
  inert_irr : quadSign = -1 → Irreducible (algebraMap O O_E ϖ)
  /-- Inert case: `E` is the fraction ring of `O_E`. -/
  inert_isFractionRing : quadSign = -1 → IsFractionRing O_E E
  /-- Inert case: `E` is a field. -/
  inert_isField : quadSign = -1 → IsField E

namespace UnramifiedQuadEtale

section BasicAPI

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-- Cardinality `q` of the residue field `O ⧸ Ideal.span {U.ϖ}`. -/
@[expose] noncomputable def resCard (U : UnramifiedQuadEtale O F O_E E) : ℕ :=
  Nat.card (O ⧸ Ideal.span {U.ϖ})

theorem star_algebraMap_O_OE (U : UnramifiedQuadEtale O F O_E E) (a : O) :
    star (algebraMap O O_E a) = algebraMap O O_E a := (U.star_eq_self_int_iff _).2 ⟨a, rfl⟩

theorem star_algebraMap_F_E (U : UnramifiedQuadEtale O F O_E E) (a : F) :
    star (algebraMap F E a) = algebraMap F E a := (U.star_eq_self_field_iff _).2 ⟨a, rfl⟩

theorem star_algebraMap_O_E (U : UnramifiedQuadEtale O F O_E E) (a : O) :
    star (algebraMap O E a) = algebraMap O E a := by
  rw [IsScalarTower.algebraMap_apply O F E, U.star_algebraMap_F_E]

theorem algebraMap_O_OE_quadTraceInt (U : UnramifiedQuadEtale O F O_E E) (x : O_E) :
    algebraMap O O_E (U.quadTraceInt x) = x + star x := U.algebraMap_OE_E_inj (by
  rw [← IsScalarTower.algebraMap_apply O O_E E, IsScalarTower.algebraMap_apply O F E,
    U.algebraMap_quadTraceInt, U.algebraMap_quadTrace, map_add, U.star_algebraMap_OE_E])

theorem algebraMap_O_OE_quadNormInt (U : UnramifiedQuadEtale O F O_E E) (x : O_E) :
    algebraMap O O_E (U.quadNormInt x) = x * star x := U.algebraMap_OE_E_inj (by
  rw [← IsScalarTower.algebraMap_apply O O_E E, IsScalarTower.algebraMap_apply O F E,
    U.algebraMap_quadNormInt, U.algebraMap_quadNorm, map_mul, U.star_algebraMap_OE_E])

@[simp] theorem quadTrace_star (U : UnramifiedQuadEtale O F O_E E) (x : E) :
    U.quadTrace (star x) = U.quadTrace x :=
  U.algebraMap_F_E_inj (by rw [U.algebraMap_quadTrace, U.algebraMap_quadTrace, star_star, add_comm])

@[simp] theorem quadNorm_star (U : UnramifiedQuadEtale O F O_E E) (x : E) :
    U.quadNorm (star x) = U.quadNorm x :=
  U.algebraMap_F_E_inj (by rw [U.algebraMap_quadNorm, U.algebraMap_quadNorm, star_star, mul_comm])

@[simp] theorem quadTraceInt_star (U : UnramifiedQuadEtale O F O_E E) (x : O_E) :
    U.quadTraceInt (star x) = U.quadTraceInt x := U.algebraMap_O_OE_inj (by
  rw [U.algebraMap_O_OE_quadTraceInt, U.algebraMap_O_OE_quadTraceInt, star_star, add_comm])

@[simp] theorem quadNormInt_star (U : UnramifiedQuadEtale O F O_E E) (x : O_E) :
    U.quadNormInt (star x) = U.quadNormInt x := U.algebraMap_O_OE_inj (by
  rw [U.algebraMap_O_OE_quadNormInt, U.algebraMap_O_OE_quadNormInt, star_star, mul_comm])

@[simp] theorem quadNormInt_algebraMap (U : UnramifiedQuadEtale O F O_E E) (a : O) :
    U.quadNormInt (algebraMap O O_E a) = a ^ 2 := U.algebraMap_O_OE_inj (by
  rw [U.algebraMap_O_OE_quadNormInt, U.star_algebraMap_O_OE, map_pow, sq])

theorem quadSign_ne_zero (U : UnramifiedQuadEtale O F O_E E) : U.quadSign ≠ 0 := by
  rcases U.quadSign_eq with h | h <;> simp [h]

theorem two_le_resCard (U : UnramifiedQuadEtale O F O_E E) : 2 ≤ U.resCard := by
  have := U.finiteRes
  have : Nontrivial (O ⧸ Ideal.span {U.ϖ}) := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    exact fun h ↦ U.hϖ.not_isUnit (isUnit_of_dvd_one h))
  exact Finite.one_lt_card (α := O ⧸ Ideal.span {U.ϖ})

theorem resCard_pos (U : UnramifiedQuadEtale O F O_E E) : 0 < U.resCard :=
  lt_of_lt_of_le (by omega) U.two_le_resCard

/-- Existence of an element of `O_E` with trace `1` (all residue characteristics). -/
theorem exists_quadTraceInt_eq_one (U : UnramifiedQuadEtale O F O_E E) :
    ∃ t : O_E, U.quadTraceInt t = 1 := by
  have hϖF : algebraMap O F U.ϖ ≠ 0 :=
    (FaithfulSMul.algebraMap_injective O F).ne_iff' (map_zero _) |>.mpr U.hϖ.ne_zero
  let x : E := algebraMap F E (algebraMap O F U.ϖ)⁻¹
  have hx : x ∉ Set.range (algebraMap O_E E) := fun ⟨z, hz⟩ ↦ by
    have h2 : algebraMap O O_E U.ϖ * z = 1 := U.algebraMap_OE_E_inj (by
      rw [map_mul, hz, ← IsScalarTower.algebraMap_apply O O_E E,
        IsScalarTower.algebraMap_apply O F E, ← map_mul, mul_inv_cancel₀ hϖF, map_one, map_one])
    have h3 : U.ϖ ^ 2 * U.quadNormInt z = 1 := by
      simpa [map_mul, U.quadNormInt_algebraMap] using congrArg U.quadNormInt h2
    exact U.hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨U.ϖ * U.quadNormInt z, by
      rw [← mul_assoc, ← sq]; exact h3⟩)
  have hnot := mt (U.trace_unimodular x) hx; push Not at hnot; rcases hnot with ⟨y, hy⟩
  have htr : U.quadTrace (x * algebraMap O_E E y) =
      (algebraMap O F U.ϖ)⁻¹ * algebraMap O F (U.quadTraceInt y) := by
    rw [show x * algebraMap O_E E y = (algebraMap O F U.ϖ)⁻¹ • algebraMap O_E E y by
      simp [x, Algebra.smul_def], map_smul, smul_eq_mul, U.algebraMap_quadTraceInt]
  have hu : IsUnit (U.quadTraceInt y) := by
    by_contra hnu
    rcases Ideal.mem_span_singleton.mp
      (U.hϖ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).2 hnu) with ⟨c, hc⟩
    exact hy ⟨c, by rw [htr, hc, map_mul, inv_mul_cancel_left₀ hϖF]⟩
  rcases hu with ⟨u, hu⟩
  exact ⟨((u⁻¹ : Oˣ) : O) • y, by rw [map_smul, smul_eq_mul, ← hu, Units.inv_mul]⟩

/-- Any element of `O_E` fixed by `star` mod `ϖ^e` is congruent mod `ϖ^e` to an element of `O`. -/
theorem exists_algebraMap_sub_mem_of_star_sub_mem (U : UnramifiedQuadEtale O F O_E E) (e : ℕ)
    {x : O_E} (hx : star x - x ∈ Ideal.span {algebraMap O O_E (U.ϖ ^ e)}) :
    ∃ a : O, x - algebraMap O O_E a ∈ Ideal.span {algebraMap O O_E (U.ϖ ^ e)} := by
  rcases U.exists_quadTraceInt_eq_one with ⟨t, ht⟩
  refine ⟨U.quadTraceInt (t * x), ?_⟩
  have h1t : (1 : O_E) - t = star t :=
    (eq_sub_of_add_eq' (by rw [← U.algebraMap_O_OE_quadTraceInt, ht, map_one])).symm
  have hid : x - algebraMap O O_E (U.quadTraceInt (t * x)) = -(star t * (star x - x)) := by
    rw [U.algebraMap_O_OE_quadTraceInt, star_mul, mul_comm (star x) (star t)]
    linear_combination x * h1t
  rw [hid]; exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hx)

/-- `algebraMap O O_E a ∈ (ϖ^e)` iff `ϖ^e ∣ a`. -/
theorem algebraMap_mem_span_pow_iff (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (a : O) :
    algebraMap O O_E a ∈ Ideal.span {algebraMap O O_E (U.ϖ ^ e)} ↔ U.ϖ ^ e ∣ a := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨algebraMap O O_E c, by rw [hc, map_mul]⟩⟩
  rcases U.exists_quadTraceInt_eq_one with ⟨t, ht⟩
  refine ⟨U.quadTraceInt (t * z), ?_⟩
  have h1 := congrArg (fun w ↦ U.quadTraceInt (t * w)) hz
  have hl : U.quadTraceInt (t * algebraMap O O_E a) = a := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, ht, smul_eq_mul, mul_one]
  have hr : U.quadTraceInt (t * (algebraMap O O_E (U.ϖ ^ e) * z)) =
      U.ϖ ^ e * U.quadTraceInt (t * z) := by
    rw [show t * (algebraMap O O_E (U.ϖ ^ e) * z) = U.ϖ ^ e • (t * z) by
      rw [Algebra.smul_def]; ring, map_smul, smul_eq_mul]
  rwa [hl, hr] at h1

/-- Left multiplication by `algebraMap O O_E U.ϖ` is cancellative on `O_E`. -/
theorem mul_varpi_cancel_OE (U : UnramifiedQuadEtale O F O_E E) {x y : O_E}
    (h : algebraMap O O_E U.ϖ * x = algebraMap O O_E U.ϖ * y) : x = y := by
  apply U.basisInt.repr.injective; ext i
  have h1 := congrArg (fun w ↦ U.basisInt.repr w i) h
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul] at h1
  exact mul_left_cancel₀ U.hϖ.ne_zero h1

/-- Finiteness and cardinality `q^e` of `O ⧸ Ideal.span {U.ϖ ^ e}`. -/
theorem finite_and_card_quot_O_pow (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Finite (O ⧸ Ideal.span {U.ϖ ^ e}) ∧ Nat.card (O ⧸ Ideal.span {U.ϖ ^ e}) = U.resCard ^ e := by
  induction e with
  | zero =>
    have : Subsingleton (O ⧸ Ideal.span {U.ϖ ^ 0}) := by
      rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
    exact ⟨Finite.of_subsingleton, by simp⟩
  | succ e ih =>
    rcases ih with ⟨hfin_e, hcard_e⟩; have := hfin_e; have := U.finiteRes
    have hle : Ideal.span {U.ϖ ^ (e + 1)} ≤ Ideal.span {U.ϖ ^ e} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow U.ϖ (Nat.le_succ e))
    let π := Ideal.Quotient.factor hle; let K := π.toAddMonoidHom.ker
    let φ : O ⧸ Ideal.span {U.ϖ} →+ K :=
      { toFun := fun y ↦ Quotient.liftOn' y (fun a ↦ ⟨Ideal.Quotient.mk _ (U.ϖ ^ e * a), by
            change π (Ideal.Quotient.mk _ (U.ϖ ^ e * a)) = 0
            rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _⟩) (fun a b hab ↦ Subtype.ext (by
            rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
            exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
              ⟨c, by rw [← mul_sub, hc, pow_succ]; ring⟩)))
        map_zero' := Subtype.ext (by change Ideal.Quotient.mk _ (U.ϖ ^ e * 0) = 0; simp)
        map_add' := fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ Subtype.ext (by
          change Ideal.Quotient.mk _ (U.ϖ ^ e * (a + b)) =
            Ideal.Quotient.mk _ (U.ϖ ^ e * a) + Ideal.Quotient.mk _ (U.ϖ ^ e * b)
          rw [mul_add, map_add]) }
    have hφ_bij : Function.Bijective φ :=
      ⟨fun x y hxy ↦ Quotient.inductionOn₂' x y (fun a b h ↦ by
        have h' : Ideal.Quotient.mk (Ideal.span {U.ϖ ^ (e + 1)}) (U.ϖ ^ e * a) =
            Ideal.Quotient.mk (Ideal.span {U.ϖ ^ (e + 1)}) (U.ϖ ^ e * b) := congrArg Subtype.val h
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h') with ⟨c, hc⟩
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
          ⟨c, mul_left_cancel₀ (pow_ne_zero e U.hϖ.ne_zero)
            (by rw [mul_sub, hc, pow_succ, mul_assoc])⟩)) hxy,
      fun ⟨z, hz⟩ ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change π (Ideal.Quotient.mk _ a) = 0 at hz
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
        rcases Ideal.mem_span_singleton.mp hz with ⟨c, rfl⟩
        exact ⟨Ideal.Quotient.mk _ c, Subtype.ext rfl⟩⟩
    have : Finite K := Finite.of_equiv _ (Equiv.ofBijective φ hφ_bij)
    let eQ := QuotientAddGroup.quotientKerEquivOfSurjective π.toAddMonoidHom
      (Ideal.Quotient.factor_surjective hle)
    have : Finite ((O ⧸ Ideal.span {U.ϖ ^ (e + 1)}) ⧸ K) := Finite.of_equiv _ eQ.symm.toEquiv
    have hcard : Nat.card (O ⧸ Ideal.span {U.ϖ ^ (e + 1)}) = U.resCard ^ (e + 1) := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K,
        Nat.card_congr eQ.toEquiv, hcard_e, ← Nat.card_congr (Equiv.ofBijective φ hφ_bij), pow_succ]
      rfl
    exact ⟨Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ U.resCard_pos.ne'), hcard⟩

theorem finite_quot_O_pow (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Finite (O ⧸ Ideal.span {U.ϖ ^ e}) := (U.finite_and_card_quot_O_pow e).1

theorem card_quot_O_pow (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Nat.card (O ⧸ Ideal.span {U.ϖ ^ e}) = U.resCard ^ e := (U.finite_and_card_quot_O_pow e).2

/-- Equivalence `O_E ⧸ (ϖ^e) ≃ (Fin 2 → O ⧸ (ϖ^e))` induced by `U.basisInt`. -/
noncomputable def quotOEEquivFun (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    (O_E ⧸ Ideal.span {algebraMap O O_E (U.ϖ ^ e)}) ≃ (Fin 2 → O ⧸ Ideal.span {U.ϖ ^ e}) := by
  let f : O_E →+ (Fin 2 → O ⧸ Ideal.span {U.ϖ ^ e}) :=
    ⟨⟨fun x i ↦ Ideal.Quotient.mk _ (U.basisInt.repr x i), by funext i; simp⟩,
      fun _ _ ↦ by funext i; simp⟩
  have hker : ∀ x : O_E, f x = 0 ↔ x ∈ Ideal.span {algebraMap O O_E (U.ϖ ^ e)} := fun x ↦ by
    rw [Ideal.mem_span_singleton]
    refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · choose c hc using fun i ↦ by
        simpa [f, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using congrFun hx i
      refine ⟨U.basisInt.repr.symm (Finsupp.equivFunOnFinite.symm c), U.basisInt.repr.injective ?_⟩
      ext i; rw [← Algebra.smul_def, map_smul]; simpa using hc i
    · rw [hz]; funext i
      change Ideal.Quotient.mk _ (U.basisInt.repr (algebraMap O O_E (U.ϖ ^ e) * z) i) = 0
      rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
  let g := QuotientAddGroup.lift (Ideal.span {algebraMap O O_E (U.ϖ ^ e)}).toAddSubgroup f
    (fun x hx ↦ (hker x).2 hx)
  refine Equiv.ofBijective g ⟨fun x y hxy ↦ Quotient.inductionOn₂' x y (fun a b h ↦
      Ideal.Quotient.eq.mpr ((hker (a - b)).1 (by rw [map_sub, sub_eq_zero]; exact h))) hxy,
    fun v ↦ ?_⟩
  choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (v i)
  refine ⟨Ideal.Quotient.mk _ (U.basisInt.repr.symm (Finsupp.equivFunOnFinite.symm a)), ?_⟩
  funext i
  change Ideal.Quotient.mk _ (U.basisInt.repr (U.basisInt.repr.symm
    (Finsupp.equivFunOnFinite.symm a)) i) = v i
  simpa using ha i

theorem finite_quot_OE_pow (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Finite (O_E ⧸ Ideal.span {algebraMap O O_E (U.ϖ ^ e)}) :=
  have := U.finite_quot_O_pow e; Finite.of_equiv _ (U.quotOEEquivFun e).symm

theorem card_quot_OE_pow (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Nat.card (O_E ⧸ Ideal.span {algebraMap O O_E (U.ϖ ^ e)}) = U.resCard ^ (2 * e) := by
  rw [Nat.card_congr (U.quotOEEquivFun e), Nat.card_fun, U.card_quot_O_pow e, Nat.card_fin,
    ← pow_mul, mul_comm]

/-- In the inert case, the residue norm `(k_E)ˣ →* (k_F)ˣ` is surjective with fiber size `q + 1`. -/
theorem inert_card_resNorm_fiber (U : UnramifiedQuadEtale O F O_E E) (hinert : U.quadSign = -1) :
    let _ : IsDomain O_E := U.inert_isDomain hinert
    let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
    ∃ f : (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ})ˣ →* (O ⧸ Ideal.span {U.ϖ})ˣ,
      (∀ x : O_Eˣ,
        (f (Units.map (Ideal.Quotient.mk _).toMonoidHom x) : O ⧸ Ideal.span {U.ϖ}) =
          Ideal.Quotient.mk _ (U.quadNormInt x)) ∧
      Function.Surjective f ∧
      ∀ u : (O ⧸ Ideal.span {U.ϖ})ˣ,
        Nat.card { y : (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ})ˣ // f y = u } =
          U.resCard + 1 := by
  classical
  dsimp only
  let _ : IsDomain O_E := U.inert_isDomain hinert
  let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
  have : (Ideal.span {U.ϖ}).IsMaximal := U.hϖ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have : (Ideal.span {algebraMap O O_E U.ϖ}).IsMaximal :=
    (U.inert_irr hinert).maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O_E
  let _ : Field (O ⧸ Ideal.span {U.ϖ}) := Ideal.Quotient.field _
  let _ : Field (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ}) := Ideal.Quotient.field _
  have := U.finiteRes
  have : Finite (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ}) := by
    simpa [pow_one] using U.finite_quot_OE_pow 1
  let normRes : (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ}) →* (O ⧸ Ideal.span {U.ϖ}) :=
    { toFun := fun y ↦ Quotient.liftOn' y (fun a ↦ Ideal.Quotient.mk _ (U.quadNormInt a))
        (fun a b hab ↦ by
          rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
          have h1 : algebraMap O O_E (U.quadNormInt a - U.quadNormInt b) =
              algebraMap O O_E U.ϖ *
                (b * star c + star b * c + algebraMap O O_E U.ϖ * (c * star c)) := by
            rw [map_sub, U.algebraMap_O_OE_quadNormInt, U.algebraMap_O_OE_quadNormInt,
              eq_add_of_sub_eq' hc, star_add, star_mul, U.star_algebraMap_O_OE]; ring
          exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (by
            simpa [pow_one] using (U.algebraMap_mem_span_pow_iff 1 _).1
              (by rw [pow_one, Ideal.mem_span_singleton]; exact ⟨_, h1⟩))))
      map_one' := by change Ideal.Quotient.mk _ (U.quadNormInt 1) = 1; simp
      map_mul' := fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ by
        change Ideal.Quotient.mk _ (U.quadNormInt (a * b)) =
          Ideal.Quotient.mk _ (U.quadNormInt a) * Ideal.Quotient.mk _ (U.quadNormInt b)
        rw [map_mul, map_mul] }
  let f := Units.map normRes
  have hsurj : Function.Surjective f := fun u ↦ by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : O ⧸ Ideal.span {U.ϖ})
    have ha_unit : IsUnit a := by
      by_contra hnu; exact u.ne_zero (by
        rw [← ha, Ideal.Quotient.eq_zero_iff_mem, ← U.hϖ.maximalIdeal_eq]
        exact (IsLocalRing.mem_maximalIdeal _).2 hnu)
    rcases ha_unit with ⟨ua, hua⟩; rcases U.norm_surj_units ua with ⟨b, hb⟩
    refine ⟨Units.map (Ideal.Quotient.mk _).toMonoidHom b, Units.ext ?_⟩
    change Ideal.Quotient.mk _ (U.quadNormInt (b : O_E)) = _; rw [hb, hua, ha]
  refine ⟨f, fun _ ↦ rfl, hsurj, fun u ↦ ?_⟩
  rcases hsurj u with ⟨y₀, rfl⟩
  let eF : { y : (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ})ˣ // f y = f y₀ } ≃ f.ker :=
    ⟨fun ⟨y, hy⟩ ↦ ⟨y * y₀⁻¹, by simp [MonoidHom.mem_ker, hy]⟩,
     fun ⟨k, hk⟩ ↦ ⟨k * y₀, by simp [MonoidHom.mem_ker.mp hk]⟩,
     fun ⟨_, _⟩ ↦ Subtype.ext (by simp), fun ⟨_, _⟩ ↦ Subtype.ext (by simp)⟩
  rw [Nat.card_congr eF]
  let _ : Fintype (O ⧸ Ideal.span {U.ϖ}) := Fintype.ofFinite _
  let _ : Fintype (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ}) := Fintype.ofFinite _
  have hcardO : Nat.card (O ⧸ Ideal.span {U.ϖ})ˣ = U.resCard - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]; rfl
  have hcardE : Nat.card (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ})ˣ = U.resCard ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
    simpa [pow_one] using congrArg (· - 1) (U.card_quot_OE_pow 1)
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [hcardE, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv,
    hcardO] at hlag
  have hq := U.two_le_resCard
  have hfac : U.resCard ^ 2 - 1 = (U.resCard - 1) * (U.resCard + 1) := by
    zify [show 1 ≤ U.resCard ^ 2 by nlinarith, show 1 ≤ U.resCard by omega]; ring
  rw [hfac] at hlag; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < U.resCard - 1) hlag.symm

end BasicAPI

/-! #### Canonical Split & Inert Constructors -/

/-- Canonical split unramified quadratic étale algebra `SwapProd F / F`. -/
noncomputable def split (O F : Type*)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F]
    (ϖ : O) (hϖ : Irreducible ϖ) [Finite (O ⧸ Ideal.span {ϖ})] :
    let _ : Algebra (SwapProd O) (SwapProd F) := SwapProd.algebra O F
    have _ : IsScalarTower O (SwapProd O) (SwapProd F) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    UnramifiedQuadEtale O F (SwapProd O) (SwapProd F) := by
  let _ : Algebra (SwapProd O) (SwapProd F) := SwapProd.algebra O F
  have _ : IsScalarTower O (SwapProd O) (SwapProd F) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
  have hinj := FaithfulSMul.algebraMap_injective O F
  exact
    { ϖ := ϖ, hϖ := hϖ, finiteRes := inferInstance, quadSign := 1, quadSign_eq := Or.inl rfl
      star_algebraMap_OE_E := fun _ ↦ SwapProd.ext rfl rfl
      algebraMap_OE_E_inj := fun _ _ h ↦
        SwapProd.ext (hinj (congrArg SwapProd.fst h)) (hinj (congrArg SwapProd.snd h))
      algebraMap_O_OE_inj := fun _ _ h ↦ congrArg SwapProd.fst h
      algebraMap_F_E_inj := fun _ _ h ↦ congrArg SwapProd.fst h
      star_eq_self_int_iff := fun x ↦
        ⟨fun h ↦ ⟨x.fst, SwapProd.ext rfl (congrArg SwapProd.fst h).symm⟩,
         fun ⟨_, ha⟩ ↦ by rw [← ha]; exact SwapProd.ext rfl rfl⟩
      star_eq_self_field_iff := fun x ↦
        ⟨fun h ↦ ⟨x.fst, SwapProd.ext rfl (congrArg SwapProd.fst h).symm⟩,
         fun ⟨_, ha⟩ ↦ by rw [← ha]; exact SwapProd.ext rfl rfl⟩
      quadTrace := SwapProd.quadTrace
      algebraMap_quadTrace := fun _ ↦ SwapProd.ext rfl (add_comm _ _)
      quadNorm := SwapProd.quadNorm
      algebraMap_quadNorm := fun _ ↦ SwapProd.ext rfl (mul_comm _ _)
      quadTraceInt := SwapProd.quadTrace
      algebraMap_quadTraceInt := fun _ ↦ map_add _ _ _
      quadNormInt := SwapProd.quadNorm
      algebraMap_quadNormInt := fun _ ↦ map_mul _ _ _
      basisInt := SwapProd.basis O
      trace_unimodular := fun x hx ↦ by
        rcases hx ⟨1, 0⟩ with ⟨a, ha⟩; rcases hx ⟨0, 1⟩ with ⟨b, hb⟩
        have ha' : algebraMap O F a = x.fst := by
          have h1 : algebraMap O F a = x.fst * algebraMap O F 1 + x.snd * algebraMap O F 0 := ha
          simpa using h1
        have hb' : algebraMap O F b = x.snd := by
          have h2 : algebraMap O F b = x.fst * algebraMap O F 0 + x.snd * algebraMap O F 1 := hb
          simpa using h2
        exact ⟨⟨a, b⟩, SwapProd.ext ha' hb'⟩
      norm_surj_units := fun u ↦
        ⟨⟨⟨(u : O), 1⟩, ⟨((u⁻¹ : Oˣ) : O), 1⟩, by ext <;> simp, by ext <;> simp⟩, by simp⟩
      split_compat := fun _ ↦ ⟨StarAlgEquiv.refl O _, StarAlgEquiv.refl F _, fun _ ↦ rfl⟩
      inert_isDomain := fun h ↦ by norm_num at h
      inert_dvr := fun h ↦ by norm_num at h
      inert_irr := fun h ↦ by norm_num at h
      inert_isFractionRing := fun h ↦ by norm_num at h
      inert_isField := fun h ↦ by norm_num at h }

/-- Non-instance algebra `QuadraticAlgebra O d 0 → QuadraticAlgebra F (algebraMap O F d) 0`. -/
@[instance_reducible, expose] def quadAlgBaseChange (O F : Type*) [CommRing O] [CommRing F]
    [Algebra O F] (d : O) :
    Algebra (QuadraticAlgebra O d 0) (QuadraticAlgebra F (algebraMap O F d) 0) :=
  RingHom.toAlgebra
    { toFun := fun z ↦ ⟨algebraMap O F z.re, algebraMap O F z.im⟩
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun _ _ ↦ by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }

private theorem not_isSquare_algebraMap_of_quot {O F : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F]
    {ϖ d : O} (hϖ : Irreducible ϖ) (hd_unit : IsUnit d)
    (hd_nonsq : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {ϖ}) d)) :
    ¬ IsSquare (algebraMap O F d) := by
  rintro ⟨x, hx⟩
  have hϖF : algebraMap O F ϖ ≠ 0 :=
    (FaithfulSMul.algebraMap_injective O F).ne_iff' (map_zero _) |>.mpr hϖ.ne_zero
  have hx0 : x ≠ 0 := fun h ↦ hd_unit.ne_zero
    (FaithfulSMul.algebraMap_injective O F (by simpa [h] using hx))
  obtain ⟨k, u, hxu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (R := O) hϖ hx0
  have hsq : algebraMap O F d = algebraMap O F ((u : O) ^ 2) * algebraMap O F ϖ ^ (2 * k) := by
    rw [hx, hxu]; simp only [Units.smul_def, Algebra.smul_def, sq, two_mul, zpow_add₀ hϖF, map_mul]
    ring
  have hk0 : k = 0 := by
    by_contra hk; rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [show algebraMap O F ϖ ^ (2 * k) = (algebraMap O F ϖ ^ (-2 * k).toNat)⁻¹ by
        rw [← zpow_natCast, ← zpow_neg]; congr 1; omega,
        eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hϖF), ← map_pow, ← map_mul] at hsq
      exact hϖ.not_isUnit (isUnit_of_dvd_unit (FaithfulSMul.algebraMap_injective O F hsq ▸
        dvd_mul_of_dvd_right (dvd_pow_self ϖ (by omega)) d) (u ^ 2).isUnit)
    · rw [show algebraMap O F ϖ ^ (2 * k) = algebraMap O F ϖ ^ (2 * k).toNat by
        rw [← zpow_natCast]; congr 1; omega, ← map_pow, ← map_mul] at hsq
      exact hϖ.not_isUnit (isUnit_of_dvd_unit (FaithfulSMul.algebraMap_injective O F hsq ▸
        dvd_mul_of_dvd_right (dvd_pow_self ϖ (by omega)) _) hd_unit)
  rw [hk0, mul_zero, zpow_zero, mul_one] at hsq
  exact hd_nonsq ⟨Ideal.Quotient.mk _ (u : O), by
    rw [← map_mul, ← sq, ← FaithfulSMul.algebraMap_injective O F hsq]⟩

private theorem quadAlg_factor_pow {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ d : O} (hϖ : Irreducible ϖ)
    (hd_nonsq : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {ϖ}) d))
    (z : QuadraticAlgebra O d 0) (hz : z ≠ 0) :
    ∃ (n : ℕ) (u : (QuadraticAlgebra O d 0)ˣ),
      z = (u : QuadraticAlgebra O d 0) * (algebraMap O (QuadraticAlgebra O d 0) ϖ) ^ n := by
  classical
  have : (Ideal.span {ϖ}).IsMaximal := hϖ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  let _ : Field (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  let qk := Ideal.Quotient.mk (Ideal.span {ϖ})
  have hnorm_u : ∀ w : QuadraticAlgebra O d 0, (IsUnit w.re ∨ IsUnit w.im) → IsUnit w.norm := by
    intro w hw; by_contra hnu
    have hq0 : qk w.re ^ 2 - qk d * qk w.im ^ 2 = 0 := by
      have h0 : qk w.norm = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (hϖ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).2 hnu)
      rw [QuadraticAlgebra.norm_def] at h0; simpa [sq, mul_assoc] using h0
    by_cases him : qk w.im = 0
    · have hre : qk w.re = 0 := by simpa [him] using hq0
      rcases hw with hU | hU
      · exact (IsLocalRing.mem_maximalIdeal _).1
          (hϖ.maximalIdeal_eq ▸ Ideal.Quotient.eq_zero_iff_mem.mp hre) hU
      · exact (IsLocalRing.mem_maximalIdeal _).1
          (hϖ.maximalIdeal_eq ▸ Ideal.Quotient.eq_zero_iff_mem.mp him) hU
    · exact hd_nonsq ⟨qk w.re / qk w.im, by
        simpa [sq] using (show (qk w.re / qk w.im) ^ 2 = qk d by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]; linear_combination hq0).symm⟩
  have hv_lt : min (IsDiscreteValuationRing.addVal O z.re)
      (IsDiscreteValuationRing.addVal O z.im) ≠ ⊤ := fun h ↦
    hz (QuadraticAlgebra.ext (IsDiscreteValuationRing.addVal_eq_top_iff.mp (min_eq_top.mp h).1)
      (IsDiscreteValuationRing.addVal_eq_top_iff.mp (min_eq_top.mp h).2))
  set n : ℕ := (min (IsDiscreteValuationRing.addVal O z.re)
    (IsDiscreteValuationRing.addVal O z.im)).toNat
  have hn : (n : ENat) = min (IsDiscreteValuationRing.addVal O z.re)
      (IsDiscreteValuationRing.addVal O z.im) := ENat.natCast_toNat hv_lt
  have hval_p : IsDiscreteValuationRing.addVal O (ϖ ^ n) = n := by
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
      nsmul_one]
  rcases (IsDiscreteValuationRing.addVal_le_iff_dvd).mp (hval_p ▸ hn ▸ min_le_left _ _) with
    ⟨x', hx'⟩
  rcases (IsDiscreteValuationRing.addVal_le_iff_dvd).mp (hval_p ▸ hn ▸ min_le_right _ _) with
    ⟨y', hy'⟩
  have hunit_of_eq : ∀ a : O, IsDiscreteValuationRing.addVal O (ϖ ^ n * a) = n → IsUnit a := by
    intro a ha; rw [IsDiscreteValuationRing.addVal_mul, hval_p] at ha
    rw [← IsDiscreteValuationRing.addVal_eq_zero_iff]
    cases h : IsDiscreteValuationRing.addVal O a with
    | top => rw [h, add_top] at ha; exact absurd ha (ENat.natCast_ne_top n).symm
    | coe m =>
      rw [h, ← Nat.cast_add] at ha
      have : n + m = n := Nat.cast_injective ha
      simp [show m = 0 by omega]
  have hunit_c : IsUnit x' ∨ IsUnit y' := by
    rcases le_total (IsDiscreteValuationRing.addVal O z.re)
      (IsDiscreteValuationRing.addVal O z.im) with hle | hle
    · exact Or.inl (hunit_of_eq x' (by rw [← hx', ← min_eq_left hle, ← hn]))
    · exact Or.inr (hunit_of_eq y' (by rw [← hy', ← min_eq_right hle, ← hn]))
  rcases QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hnorm_u ⟨x', y'⟩ hunit_c) with ⟨u, hu⟩
  exact ⟨n, u, by rw [hu]; ext <;> simp [← map_pow, hx', hy', mul_comm]⟩

/-- Canonical inert unramified quadratic étale algebra `QuadraticAlgebra F d 0 / F` over a DVR
`O` with finite residue field, `IsUnit (2 : O)`, nonsquare unit `d ∈ Oˣ`, and surjective norm on
units. -/
noncomputable def inertQuadratic (O F : Type*)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F]
    (ϖ : O) (hϖ : Irreducible ϖ) [Finite (O ⧸ Ideal.span {ϖ})]
    (d : O) (h2 : IsUnit (2 : O)) (hd_unit : IsUnit d)
    (hd_nonsq : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {ϖ}) d))
    (hnorm_surj : ∀ u : Oˣ, ∃ z : QuadraticAlgebra O d 0, z.norm = (u : O)) :
    let _ : Algebra (QuadraticAlgebra O d 0) (QuadraticAlgebra F (algebraMap O F d) 0) :=
      quadAlgBaseChange O F d
    have _ : IsScalarTower O (QuadraticAlgebra O d 0)
        (QuadraticAlgebra F (algebraMap O F d) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    UnramifiedQuadEtale O F (QuadraticAlgebra O d 0) (QuadraticAlgebra F (algebraMap O F d) 0) := by
  let _ : Algebra (QuadraticAlgebra O d 0) (QuadraticAlgebra F (algebraMap O F d) 0) :=
    quadAlgBaseChange O F d
  have _ : IsScalarTower O (QuadraticAlgebra O d 0)
      (QuadraticAlgebra F (algebraMap O F d) 0) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  have hre_map : ∀ z : QuadraticAlgebra O d 0,
      (algebraMap (QuadraticAlgebra O d 0) (QuadraticAlgebra F (algebraMap O F d) 0) z).re =
        algebraMap O F z.re := fun _ ↦ rfl
  have him_map : ∀ z : QuadraticAlgebra O d 0,
      (algebraMap (QuadraticAlgebra O d 0) (QuadraticAlgebra F (algebraMap O F d) 0) z).im =
        algebraMap O F z.im := fun _ ↦ rfl
  have _ : Fact (¬ IsSquare (algebraMap O F d)) :=
    ⟨not_isSquare_algebraMap_of_quot hϖ hd_unit hd_nonsq⟩
  let _ : Field (QuadraticAlgebra F (algebraMap O F d) 0) := inferInstance
  have hinjOF := FaithfulSMul.algebraMap_injective O F
  have hinj_OE : Function.Injective
      (algebraMap (QuadraticAlgebra O d 0) (QuadraticAlgebra F (algebraMap O F d) 0)) :=
    fun _ _ h ↦ QuadraticAlgebra.ext
      (hinjOF (congrArg QuadraticAlgebra.re h)) (hinjOF (congrArg QuadraticAlgebra.im h))
  have hdom : IsDomain (QuadraticAlgebra O d 0) :=
    Function.Injective.isDomain
      (algebraMap (QuadraticAlgebra O d 0) (QuadraticAlgebra F (algebraMap O F d) 0)) hinj_OE
  let ϖE : QuadraticAlgebra O d 0 := algebraMap O (QuadraticAlgebra O d 0) ϖ
  have hϖE_irr : Irreducible ϖE := ⟨fun hu ↦ by
    have := QuadraticAlgebra.isUnit_iff_norm_isUnit.1 hu
    rw [QuadraticAlgebra.norm_algebraMap, sq] at this
    exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left this), fun a b hab ↦ by
    have h0 : ϖE ≠ 0 := fun h ↦ hϖ.ne_zero
      (QuadraticAlgebra.algebraMap_injective (a := d) (b := 0) (by simpa [ϖE] using h))
    rcases quadAlg_factor_pow hϖ hd_nonsq a (left_ne_zero_of_mul (hab ▸ h0)) with ⟨n, u, rfl⟩
    rcases quadAlg_factor_pow hϖ hd_nonsq b (right_ne_zero_of_mul (hab ▸ h0)) with ⟨m, v, rfl⟩
    have hnorm : ϖ ^ 2 = (u : QuadraticAlgebra O d 0).norm *
        (v : QuadraticAlgebra O d 0).norm * ϖ ^ (2 * (n + m)) := by
      have := congrArg QuadraticAlgebra.norm hab
      simp only [ϖE, map_mul, map_pow, QuadraticAlgebra.norm_algebraMap] at this
      calc ϖ ^ 2 = (u : QuadraticAlgebra O d 0).norm * (ϖ ^ 2) ^ n *
            ((v : QuadraticAlgebra O d 0).norm * (ϖ ^ 2) ^ m) := this
        _ = _ := by rw [← pow_mul, ← pow_mul, mul_add, pow_add]; ring
    rcases (QuadraticAlgebra.isUnit_iff_norm_isUnit.1 u.isUnit).mul
        (QuadraticAlgebra.isUnit_iff_norm_isUnit.1 v.isUnit) with ⟨w, hw⟩
    have hnm := IsDiscreteValuationRing.unit_mul_pow_congr_pow hϖ hϖ 1 w 2 (2 * (n + m))
      (by simpa [hw] using hnorm)
    rcases (show n = 0 ∨ m = 0 by omega) with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)⟩
  have hdvr : IsDiscreteValuationRing (QuadraticAlgebra O d 0) :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨ϖE, hϖE_irr, fun {z} hz ↦ by
      rcases quadAlg_factor_pow hϖ hd_nonsq z hz with ⟨n, u, rfl⟩
      exact ⟨n, ⟨u, mul_comm _ _⟩⟩⟩
  have hfrac : IsFractionRing (QuadraticAlgebra O d 0)
      (QuadraticAlgebra F (algebraMap O F d) 0) :=
    { map_units := fun y ↦ isUnit_iff_ne_zero.mpr
        (hinj_OE.ne_iff' (map_zero _) |>.mpr (nonZeroDivisors.ne_zero y.2))
      surj := fun z ↦ by
        obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors O) z.re
        obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors O) z.im
        refine ⟨⟨⟨a₁ * s₂, a₂ * s₁⟩, ⟨algebraMap O _ ((s₁ : O) * s₂),
          QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr (Submonoid.mul_mem _ s₁.2 s₂.2)⟩⟩,
          QuadraticAlgebra.ext ?_ ?_⟩
        · simp only [QuadraticAlgebra.re_mul, hre_map, him_map]
          change z.re * algebraMap O F ((s₁ : O) * s₂) + algebraMap O F d * z.im *
            algebraMap O F 0 = algebraMap O F (a₁ * s₂)
          rw [map_zero, mul_zero, add_zero, map_mul, map_mul, ← mul_assoc, h₁]
        · simp only [QuadraticAlgebra.im_mul, hre_map, him_map]
          change z.re * algebraMap O F 0 + z.im * algebraMap O F ((s₁ : O) * s₂) +
            0 * z.im * algebraMap O F 0 = algebraMap O F (a₂ * s₁)
          rw [map_zero, mul_zero, zero_add, zero_mul, zero_mul, add_zero, map_mul, map_mul,
            mul_comm (algebraMap O F s₁), ← mul_assoc, h₂]
      exists_of_eq := fun h ↦ ⟨1, by simp [hinj_OE h]⟩ }
  exact
    { ϖ := ϖ, hϖ := hϖ, finiteRes := inferInstance, quadSign := -1, quadSign_eq := Or.inr rfl
      star_algebraMap_OE_E := fun _ ↦ QuadraticAlgebra.ext (by simp [hre_map])
        (by simp [him_map, map_neg])
      algebraMap_OE_E_inj := hinj_OE
      algebraMap_O_OE_inj := QuadraticAlgebra.algebraMap_injective
      algebraMap_F_E_inj := QuadraticAlgebra.algebraMap_injective
      star_eq_self_int_iff := fun x ↦ ⟨fun h ↦ ⟨x.re, QuadraticAlgebra.ext rfl (by
          rcases h2 with ⟨u2, hu2⟩
          have him : (2 : O) * x.im = 0 := by
            have h0 : -x.im = x.im := by simpa using congrArg QuadraticAlgebra.im h
            linear_combination -h0
          simpa [← hu2, ← mul_assoc] using
            (congrArg (fun r : O ↦ ((u2⁻¹ : Oˣ) : O) * r) him).symm)⟩,
        fun ⟨_, ha⟩ ↦ by rw [← ha]; ext <;> simp⟩
      star_eq_self_field_iff := fun x ↦ ⟨fun h ↦ ⟨x.re, QuadraticAlgebra.ext rfl (by
          have h2F : (2 : F) ≠ 0 := by
            have := (h2.map (algebraMap O F)).ne_zero; rwa [map_ofNat] at this
          have him : (2 : F) * x.im = 0 := by
            have h0 : -x.im = x.im := by simpa using congrArg QuadraticAlgebra.im h
            linear_combination -h0
          exact ((mul_eq_zero.mp him).resolve_left h2F).symm)⟩,
        fun ⟨_, ha⟩ ↦ by rw [← ha]; ext <;> simp⟩
      quadTrace := QuadraticAlgebra.trace
      algebraMap_quadTrace := QuadraticAlgebra.algebraMap_trace_eq_add_star
      quadNorm := QuadraticAlgebra.norm
      algebraMap_quadNorm := QuadraticAlgebra.algebraMap_norm_eq_mul_star
      quadTraceInt := QuadraticAlgebra.trace
      algebraMap_quadTraceInt := fun _ ↦ by simp [QuadraticAlgebra.trace_def, hre_map, map_ofNat]
      quadNormInt := QuadraticAlgebra.norm
      algebraMap_quadNormInt := fun _ ↦ by simp [QuadraticAlgebra.norm_def, hre_map, him_map]
      basisInt := QuadraticAlgebra.basis d 0
      trace_unimodular := fun x hx ↦ by
        rcases h2 with ⟨u2, hu2⟩; rcases hd_unit with ⟨ud, hud⟩
        rcases hx 1 with ⟨a, ha⟩; rcases hx QuadraticAlgebra.omega with ⟨b, hb⟩
        have ha' : algebraMap O F a = 2 * x.re := by simpa [QuadraticAlgebra.trace_def] using ha
        have hb' : algebraMap O F b = 2 * (algebraMap O F d * x.im) := by
          have hom : algebraMap (QuadraticAlgebra O d 0) (QuadraticAlgebra F (algebraMap O F d) 0)
              QuadraticAlgebra.omega = QuadraticAlgebra.omega :=
            QuadraticAlgebra.ext (by simp [hre_map]) (by simp [him_map])
          rw [hom, QuadraticAlgebra.trace_def, QuadraticAlgebra.re_mul,
            QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] at hb
          linear_combination hb
        have h2inv : algebraMap O F (u2⁻¹ : Oˣ) * 2 = 1 := by
          rw [← map_ofNat (algebraMap O F) 2, ← hu2, ← map_mul, Units.inv_mul, map_one]
        have hdinv : algebraMap O F (ud⁻¹ : Oˣ) * algebraMap O F d = 1 := by
          rw [← hud, ← map_mul, Units.inv_mul, map_one]
        refine ⟨⟨(u2⁻¹ : Oˣ) * a, (u2⁻¹ : Oˣ) * (ud⁻¹ : Oˣ) * b⟩, QuadraticAlgebra.ext ?_ ?_⟩
        · change algebraMap O F ((u2⁻¹ : Oˣ) * a) = x.re
          rw [map_mul, ha']; linear_combination x.re * h2inv
        · change algebraMap O F ((u2⁻¹ : Oˣ) * (ud⁻¹ : Oˣ) * b) = x.im
          rw [map_mul, map_mul, hb']
          calc algebraMap O F (u2⁻¹ : Oˣ) * algebraMap O F (ud⁻¹ : Oˣ) *
                (2 * (algebraMap O F d * x.im))
              = (algebraMap O F (u2⁻¹ : Oˣ) * 2) *
                (algebraMap O F (ud⁻¹ : Oˣ) * algebraMap O F d) * x.im := by ring
            _ = x.im := by rw [h2inv, hdinv, one_mul, one_mul]
      norm_surj_units := fun u ↦ by
        rcases hnorm_surj u with ⟨z, hz⟩
        rcases QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hz ▸ u.isUnit) with ⟨uz, huz⟩
        exact ⟨uz, by rwa [huz]⟩
      split_compat := fun h ↦ by norm_num at h
      inert_isDomain := fun _ ↦ hdom, inert_dvr := fun _ ↦ hdvr, inert_irr := fun _ ↦ hϖE_irr
      inert_isFractionRing := fun _ ↦ hfrac, inert_isField := fun _ ↦ Field.toIsField _ }

end UnramifiedQuadEtale

/-! ### Section 3: Hermitian Matrices & Self-Duality of the Integral Hermitian Lattice -/

/-- The subtype of $n \times n$ Hermitian matrices over a star ring `E`. -/
abbrev HermMatrix (E : Type*) [CommRing E] [StarRing E] (n : ℕ) :=
  { B : Matrix (Fin n) (Fin n) E // B.IsHermitian }

/-- Integral Hermitian predicate on `Matrix (Fin n) (Fin n) E`. -/
def IsIntegralHerm {E : Type*} [CommRing E] [StarRing E] (O_E : Type*) [CommRing O_E]
    [Algebra O_E E] {n : ℕ} (B : Matrix (Fin n) (Fin n) E) : Prop :=
  B.IsHermitian ∧ ∀ i j, B i j ∈ Set.range (algebraMap O_E E)

theorem isIntegralHerm_iff {E : Type*} [CommRing E] [StarRing E] (O_E : Type*) [CommRing O_E]
    [Algebra O_E E] {n : ℕ} (B : Matrix (Fin n) (Fin n) E) :
    IsIntegralHerm O_E B ↔ B.IsHermitian ∧ ∀ i j, B i j ∈ Set.range (algebraMap O_E E) := Iff.rfl

/-- Dual integral Hermitian predicate $\mathrm{Herm}_n^*(\mathcal{O}_E)$. -/
def IsDualIntegralHerm {E : Type*} [CommRing E] [StarRing E] (O O_E : Type*) [CommRing O]
    [CommRing O_E] [StarRing O_E] [Algebra O E] [Algebra O_E E] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) E) : Prop :=
  B.IsHermitian ∧ ∀ R : Matrix (Fin n) (Fin n) O_E, R.IsHermitian →
    Matrix.trace (B * R.map (algebraMap O_E E)) ∈ Set.range (algebraMap O E)

theorem isDualIntegralHerm_iff {E : Type*} [CommRing E] [StarRing E] (O O_E : Type*) [CommRing O]
    [CommRing O_E] [StarRing O_E] [Algebra O E] [Algebra O_E E] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) E) :
    IsDualIntegralHerm O O_E B ↔ B.IsHermitian ∧ ∀ R : Matrix (Fin n) (Fin n) O_E, R.IsHermitian →
      Matrix.trace (B * R.map (algebraMap O_E E)) ∈ Set.range (algebraMap O E) := Iff.rfl

/-- The trace of a product of two Hermitian matrices is `star`-invariant. -/
theorem star_trace_mul_of_isHermitian {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
  calc star (Matrix.trace (A * B))
      = Matrix.trace ((A * B)ᴴ) := by simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
    _ = Matrix.trace (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = Matrix.trace (B * A) := by rw [hA.eq, hB.eq]
    _ = Matrix.trace (A * B) := Matrix.trace_mul_comm B A

section DualLattice

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-- An integral Hermitian matrix `B` lifts uniquely to a Hermitian matrix over `O_E`. -/
theorem exists_integral_lift_of_isIntegralHerm (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) E} (hB : IsIntegralHerm O_E B) :
    ∃ B₀ : Matrix (Fin n) (Fin n) O_E, B₀.IsHermitian ∧ B₀.map (algebraMap O_E E) = B := by
  choose B₀ hB₀ using hB.2
  exact ⟨B₀, Matrix.IsHermitian.ext fun i j ↦ U.algebraMap_OE_E_inj (by
    rw [U.star_algebraMap_OE_E, hB₀ j i, hB₀ i j, hB.1.apply]), Matrix.ext hB₀⟩

/-- Canonical `F`-valued trace pairing `hermTracePair U A B` of two matrices over `E`. -/
noncomputable def hermTracePair (_U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) E) : F := by
  classical
  exact if h : ∃ t : F, algebraMap F E t = Matrix.trace (A * B) then h.choose else 0

theorem algebraMap_hermTracePair (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) E} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    algebraMap F E (hermTracePair U A B) = Matrix.trace (A * B) := by
  classical
  have hex : ∃ t : F, algebraMap F E t = Matrix.trace (A * B) :=
    (U.star_eq_self_field_iff _).1 (star_trace_mul_of_isHermitian hA hB)
  dsimp only [hermTracePair]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

private theorem trace_mul_single {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (p q : Fin n) (c : R) :
    Matrix.trace (B * Matrix.single p q c) = B q p * c := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro k _ hk; apply Finset.sum_eq_zero; intro l _; simp [hk.symm]
  · intro hq; exact absurd (Finset.mem_univ q) hq

/-- **Self-duality of the integral Hermitian lattice**: $\mathrm{Herm}_n^*(\mathcal{O}_E) =
\mathrm{Herm}_n(\mathcal{O}_E)$. -/
theorem isDualIntegralHerm_iff_isIntegralHerm (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) E) :
    IsDualIntegralHerm O O_E B ↔ IsIntegralHerm O_E B := by
  constructor
  · rintro ⟨hBh, hdual⟩; refine ⟨hBh, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      let R : Matrix (Fin n) (Fin n) O_E := Matrix.single i i 1
      have hRh : R.IsHermitian := Matrix.IsHermitian.ext fun a b ↦ by
        simp only [R, Matrix.single_apply, and_comm (a := i = b)]; split_ifs <;> simp
      rcases hdual R hRh with ⟨a, ha⟩
      have hmap : R.map (algebraMap O_E E) = Matrix.single i i 1 := by
        ext a b; simp only [R, Matrix.map_apply, Matrix.single_apply]; split_ifs <;> simp
      exact ⟨algebraMap O O_E a, by
        rw [← IsScalarTower.algebraMap_apply O O_E E, ha, hmap, trace_mul_single, mul_one]⟩
    · apply U.trace_unimodular; intro y
      let R : Matrix (Fin n) (Fin n) O_E := Matrix.single j i y + Matrix.single i j (star y)
      have hRh : R.IsHermitian := Matrix.IsHermitian.ext fun a b ↦ by
        simp only [R, Matrix.add_apply, star_add, Matrix.single_apply,
          and_comm (a := j = b), and_comm (a := i = b)]; split_ifs <;> simp_all
      rcases hdual R hRh with ⟨a, ha⟩
      refine ⟨a, U.algebraMap_F_E_inj ?_⟩
      rw [← IsScalarTower.algebraMap_apply O F E, ha, U.algebraMap_quadTrace]
      have hmap : R.map (algebraMap O_E E) = Matrix.single j i (algebraMap O_E E y) +
          Matrix.single i j (algebraMap O_E E (star y)) := by
        ext a b; simp only [R, Matrix.map_apply, Matrix.add_apply, map_add, Matrix.single_apply]
        split_ifs <;> simp
      rw [hmap, mul_add, Matrix.trace_add, trace_mul_single, trace_mul_single,
        U.star_algebraMap_OE_E, star_mul, mul_comm (B j i), hBh.apply j i]
  · intro hB; refine ⟨hB.1, fun R hRh ↦ ?_⟩
    rcases exists_integral_lift_of_isIntegralHerm U hB with ⟨B₀, hB₀h, rfl⟩
    have htr : Matrix.trace (B₀.map (algebraMap O_E E) * R.map (algebraMap O_E E)) =
        algebraMap O_E E (Matrix.trace (B₀ * R)) := by
      rw [← Matrix.map_mul]; simp [Matrix.trace, Matrix.diag]
    rcases (U.star_eq_self_int_iff _).1 (star_trace_mul_of_isHermitian hB₀h hRh) with ⟨a, ha⟩
    exact ⟨a, by rw [htr, ← ha, IsScalarTower.algebraMap_apply O O_E E]⟩

end DualLattice

/-! ### Section 4: Finite Quotient Rings, `HermQuot`, and Canonical Denominator `denomExp` -/

section QuotAndDenom

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-- Quotient ring `O ⧸ Ideal.span {U.ϖ ^ e}`. -/
@[expose] def QuotO (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : Type _ :=
  O ⧸ Ideal.span {U.ϖ ^ e}

/-- Quotient ring `O_E ⧸ Ideal.span {algebraMap O O_E (U.ϖ ^ e)}`. -/
@[expose] def QuotOE (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : Type _ :=
  O_E ⧸ Ideal.span {algebraMap O O_E (U.ϖ ^ e)}

instance (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : CommRing (QuotO U e) :=
  inferInstanceAs (CommRing (O ⧸ Ideal.span {U.ϖ ^ e}))

instance (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : Finite (QuotO U e) :=
  U.finite_quot_O_pow e

instance (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : CommRing (QuotOE U e) :=
  inferInstanceAs (CommRing (O_E ⧸ Ideal.span {algebraMap O O_E (U.ϖ ^ e)}))

instance (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : Finite (QuotOE U e) :=
  U.finite_quot_OE_pow e

/-- Canonical quotient map `O →+* QuotO U e`. -/
@[expose] def QuotO.mk (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : O →+* QuotO U e :=
  Ideal.Quotient.mk (Ideal.span {U.ϖ ^ e})

/-- Canonical quotient map `O_E →+* QuotOE U e`. -/
@[expose] def QuotOE.mk (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : O_E →+* QuotOE U e :=
  Ideal.Quotient.mk (Ideal.span {algebraMap O O_E (U.ϖ ^ e)})

theorem QuotO.card (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Nat.card (QuotO U e) = U.resCard ^ e := U.card_quot_O_pow e

theorem QuotOE.card (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Nat.card (QuotOE U e) = U.resCard ^ (2 * e) := U.card_quot_OE_pow e

instance (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : StarRing (QuotOE U e) where
  star y := Quotient.liftOn' y (fun a ↦ QuotOE.mk U e (star a)) fun a b hab ↦ by
    rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨star c, by
      rw [← star_sub, hc, star_mul, U.star_algebraMap_O_OE, mul_comm]⟩)
  star_involutive x := Quotient.inductionOn' x fun a ↦ congrArg (QuotOE.mk U e) (star_star a)
  star_mul x y := Quotient.inductionOn₂' x y fun a b ↦ by
    change QuotOE.mk U e (star (a * b)) = QuotOE.mk U e (star b) * QuotOE.mk U e (star a)
    rw [star_mul, map_mul]
  star_add x y := Quotient.inductionOn₂' x y fun a b ↦ by
    change QuotOE.mk U e (star (a + b)) = QuotOE.mk U e (star a) + QuotOE.mk U e (star b)
    rw [star_add, map_add]

@[simp] theorem QuotOE.mk_star (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (a : O_E) :
    star (QuotOE.mk U e a) = QuotOE.mk U e (star a) := rfl

/-- Canonical embedding `QuotO U e →+* QuotOE U e`. -/
def QuotOE.ofQuotO (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : QuotO U e →+* QuotOE U e :=
  Ideal.Quotient.lift (Ideal.span {U.ϖ ^ e}) ((QuotOE.mk U e).comp (algebraMap O O_E)) fun a ha ↦ by
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ⟨algebraMap O O_E c, map_mul _ _ _⟩)

@[simp] theorem QuotOE.ofQuotO_mk (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (a : O) :
    QuotOE.ofQuotO U e (QuotO.mk U e a) = QuotOE.mk U e (algebraMap O O_E a) := by
  unfold QuotOE.ofQuotO QuotO.mk QuotOE.mk; rfl

theorem QuotOE.ofQuotO_injective (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Function.Injective (QuotOE.ofQuotO U e) := fun x y h ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  change QuotOE.ofQuotO U e (QuotO.mk U e a) = QuotOE.ofQuotO U e (QuotO.mk U e b) at h
  rw [QuotOE.ofQuotO_mk, QuotOE.ofQuotO_mk] at h
  have hmem : algebraMap O O_E (a - b) ∈ Ideal.span {algebraMap O O_E (U.ϖ ^ e)} := by
    rw [map_sub]; exact Ideal.Quotient.eq.mp h
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    ((U.algebraMap_mem_span_pow_iff e _).mp hmem))

theorem QuotOE.star_eq_self_iff (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (x : QuotOE U e) :
    star x = x ↔ ∃ a : QuotO U e, QuotOE.ofQuotO U e a = x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · rcases U.exists_algebraMap_sub_mem_of_star_sub_mem e (Ideal.Quotient.eq.mp h) with ⟨c, hc⟩
    exact ⟨QuotO.mk U e c, by rw [QuotOE.ofQuotO_mk]; exact (Ideal.Quotient.eq.mpr hc).symm⟩
  · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : QuotOE.ofQuotO U e (QuotO.mk U e c) = QuotOE.mk U e a := hb
    rw [QuotOE.ofQuotO_mk] at hb'
    change star (QuotOE.mk U e a) = QuotOE.mk U e a
    rw [← hb', QuotOE.mk_star, U.star_algebraMap_O_OE]

/-- Additive embedding `QuotOE U e →+ QuotOE U (e + 1)` given by multiplication by `ϖ`. -/
def QuotOE.embed (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : QuotOE U e →+ QuotOE U (e + 1) where
  toFun y := Quotient.liftOn' y (fun a ↦ QuotOE.mk U (e + 1) (algebraMap O O_E U.ϖ * a))
    fun a b hab ↦ by
      rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, by
        rw [← mul_sub, hc, pow_succ', map_mul]; ring⟩)
  map_zero' := by change QuotOE.mk U (e + 1) (algebraMap O O_E U.ϖ * 0) = 0; simp
  map_add' x y := Quotient.inductionOn₂' x y fun a b ↦ by
    change QuotOE.mk U (e + 1) (algebraMap O O_E U.ϖ * (a + b)) =
      QuotOE.mk U (e + 1) (algebraMap O O_E U.ϖ * a) +
        QuotOE.mk U (e + 1) (algebraMap O O_E U.ϖ * b)
    rw [mul_add, map_add]

@[simp] theorem QuotOE.embed_mk (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (a : O_E) :
    QuotOE.embed U e (QuotOE.mk U e a) = QuotOE.mk U (e + 1) (algebraMap O O_E U.ϖ * a) := by
  unfold QuotOE.embed QuotOE.mk; rfl

theorem QuotOE.embed_injective (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Function.Injective (QuotOE.embed U e) := fun x y h ↦
  Quotient.inductionOn₂' x y (fun a b hab ↦ by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hab) with ⟨c, hc⟩
    rw [← mul_sub, pow_succ', map_mul, mul_assoc] at hc
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, U.mul_varpi_cancel_OE hc⟩)) h

/-- Projection `QuotOE U (e + 1) →+* QuotOE U e`. -/
def QuotOE.proj (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) : QuotOE U (e + 1) →+* QuotOE U e :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (map_dvd (algebraMap O O_E) (pow_dvd_pow U.ϖ (Nat.le_succ e))))

@[simp] theorem QuotOE.proj_mk (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (a : O_E) :
    QuotOE.proj U e (QuotOE.mk U (e + 1) a) = QuotOE.mk U e a := by
  unfold QuotOE.proj QuotOE.mk; rfl

theorem QuotOE.proj_surjective (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Function.Surjective (QuotOE.proj U e) := Ideal.Quotient.factor_surjective _

/-- Additive subgroup of Hermitian matrices over `QuotOE U e`. -/
def hermQuotAddSubgroup (U : UnramifiedQuadEtale O F O_E E) (e n : ℕ) :
    AddSubgroup (Matrix (Fin n) (Fin n) (QuotOE U e)) where
  carrier := { R | R.IsHermitian }
  zero_mem' := Matrix.isHermitian_zero
  add_mem' hA hB := hA.add hB
  neg_mem' hA := hA.neg

@[simp] theorem mem_hermQuotAddSubgroup (U : UnramifiedQuadEtale O F O_E E) (e n : ℕ)
    (R : Matrix (Fin n) (Fin n) (QuotOE U e)) :
    R ∈ hermQuotAddSubgroup U e n ↔ R.IsHermitian := by
  unfold hermQuotAddSubgroup; rfl

/-- Finite Hermitian quotient `Herm_n(ϖ^{-e} O_E) / Herm_n(O_E)`. -/
abbrev HermQuot (U : UnramifiedQuadEtale O F O_E E) (e n : ℕ) :=
  hermQuotAddSubgroup U e n

/-- Exact cardinality `|HermQuot U e n| = q ^ (n ^ 2 * e)`. -/
theorem card_hermQuot (U : UnramifiedQuadEtale O F O_E E) (e n : ℕ) :
    Nat.card (HermQuot U e n) = U.resCard ^ (n ^ 2 * e) := by
  classical
  let Upper := { p : Fin n × Fin n // p.1 < p.2 }
  let equiv : HermQuot U e n ≃ (Fin n → QuotO U e) × (Upper → QuotOE U e) :=
    { toFun := fun R ↦
        (fun i ↦ ((QuotOE.star_eq_self_iff U e (R.1 i i)).mp (R.2.apply i i)).choose,
         fun p ↦ R.1 p.1.1 p.1.2)
      invFun := fun ⟨d, u⟩ ↦
        ⟨Matrix.of fun i j ↦ if h : i = j then QuotOE.ofQuotO U e (d i)
          else if hlt : i < j then u ⟨(i, j), hlt⟩
          else star (u ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩),
        Matrix.IsHermitian.ext fun i j ↦ by
          by_cases h : j = i
          · subst h; simp only [Matrix.of_apply, ↓reduceDIte]
            exact (QuotOE.star_eq_self_iff U e _).mpr ⟨d j, rfl⟩
          · by_cases hlt : j < i
            · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt, Ne.symm h, not_lt.mpr (le_of_lt hlt)]
            · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt, Ne.symm h,
                lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h), star_star]⟩
      left_inv := fun R ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        by_cases h : i = j
        · subst h; simp only [Matrix.of_apply, ↓reduceDIte]
          exact ((QuotOE.star_eq_self_iff U e (R.1 i i)).mp (R.2.apply i i)).choose_spec
        · by_cases hlt : i < j
          · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt]
          · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt]; exact R.2.apply i j)
      right_inv := fun ⟨d, u⟩ ↦ Prod.ext
        (funext fun i ↦ QuotOE.ofQuotO_injective U e (by
          simpa using ((QuotOE.star_eq_self_iff U e (QuotOE.ofQuotO U e (d i))).mp
            ((QuotOE.star_eq_self_iff U e _).mpr ⟨d i, rfl⟩)).choose_spec))
        (funext fun ⟨⟨i, j⟩, hlt⟩ ↦ by simp [ne_of_lt hlt, hlt]) }
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    QuotO.card, QuotOE.card, Nat.card_fin, ← pow_mul, ← pow_mul, ← pow_add]
  have hup : 2 * Nat.card Upper = n * (n - 1) := by
    rw [Nat.card_eq_fintype_card]
    have h2 : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } = n * n - n := by
      have hsplit : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } +
          Fintype.card { p : Fin n × Fin n // p.1 = p.2 } = Fintype.card (Fin n × Fin n) := by
        simpa [Fintype.card_subtype_compl] using
          Nat.sub_add_cancel (Fintype.card_subtype_le (fun p : Fin n × Fin n ↦ p.1 = p.2))
      have hdiag : Fintype.card { p : Fin n × Fin n // p.1 = p.2 } = n := by
        rw [Fintype.card_congr (Equiv.mk (fun p ↦ p.1.1) (fun i ↦ ⟨(i, i), rfl⟩)
          (fun ⟨⟨_, _⟩, h⟩ ↦ by cases h; rfl) (fun _ ↦ rfl)), Fintype.card_fin]
      rw [hdiag, Fintype.card_prod, Fintype.card_fin] at hsplit; omega
    have hne : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } = 2 * Fintype.card Upper := by
      let e2 : { p : Fin n × Fin n // p.1 ≠ p.2 } ≃ Upper ⊕ Upper :=
        ⟨fun ⟨⟨i, j⟩, h⟩ ↦ if hlt : i < j then Sum.inl ⟨(i, j), hlt⟩
            else Sum.inr ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩,
         fun s ↦ match s with
            | Sum.inl ⟨p, hp⟩ => ⟨p, ne_of_lt hp⟩
            | Sum.inr ⟨p, hp⟩ => ⟨(p.2, p.1), (ne_of_lt hp).symm⟩,
         fun ⟨⟨i, j⟩, h⟩ ↦ by by_cases hlt : i < j <;> simp [hlt],
         fun s ↦ by rcases s with ⟨⟨i, j⟩, hp⟩ | ⟨⟨i, j⟩, hp⟩
                    · simp [hp]
                    · simp [not_lt.mpr (le_of_lt hp)]⟩
      rw [Fintype.card_congr e2, Fintype.card_sum, two_mul]
    rw [← hne, h2, Nat.mul_sub_one]
  congr 1
  have h1 : e * n + 2 * e * Nat.card Upper = e * (n + 2 * Nat.card Upper) := by ring
  rw [h1, hup, mul_comm]; congr 1
  cases n with | zero => simp | succ m => simp [sq]; ring

/-- Canonical elementary-divisor denominator exponent on `Matrix (Fin n) (Fin n) (QuotOE U e)`. -/
noncomputable def denomExpQuot (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (R : Matrix (Fin n) (Fin n) (QuotOE U e)) : ℕ :=
  Nat.log (U.resCard ^ 2) (Nat.card (Set.range R.mulVec))

theorem denomExpQuot_def (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (R : Matrix (Fin n) (Fin n) (QuotOE U e)) :
    denomExpQuot U R = Nat.log (U.resCard ^ 2) (Nat.card (Set.range R.mulVec)) := by
  unfold denomExpQuot; rfl

theorem denomExpQuot_zero (U : UnramifiedQuadEtale O F O_E E) (e n : ℕ) :
    denomExpQuot U (0 : Matrix (Fin n) (Fin n) (QuotOE U e)) = 0 := by
  have hrange : Set.range (0 : Matrix (Fin n) (Fin n) (QuotOE U e)).mulVec = {0} := by
    ext v; simp [Matrix.zero_mulVec, eq_comm]
  rw [denomExpQuot, hrange, Nat.card_unique, Nat.log_one_right]

theorem denomExpQuot_neg (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (R : Matrix (Fin n) (Fin n) (QuotOE U e)) :
    denomExpQuot U (-R) = denomExpQuot U R := by
  simp only [denomExpQuot]; congr 1
  have heq : Set.range (-R).mulVec = Neg.neg '' Set.range R.mulVec := by
    ext v; simp only [Set.mem_range, Matrix.neg_mulVec, Set.mem_image]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨-v, ⟨y, by rw [← hy, neg_neg]⟩, neg_neg v⟩,
      fun ⟨w, ⟨y, hy⟩, hw⟩ ↦ ⟨y, by rw [hy, hw]⟩⟩
  rw [heq, Nat.card_image_of_injective neg_injective]

theorem denomExpQuot_mul_gl (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (P Q : GL (Fin n) (QuotOE U e)) (R : Matrix (Fin n) (Fin n) (QuotOE U e)) :
    denomExpQuot U (P.val * R * Q.val) = denomExpQuot U R := by
  simp only [denomExpQuot]; congr 1
  have hQ : Function.Surjective Q.val.mulVec := fun v ↦
    ⟨Q.inv.mulVec v, by rw [Matrix.mulVec_mulVec, Q.val_inv, Matrix.one_mulVec]⟩
  have hP : Function.Injective P.val.mulVec := fun v w h ↦ by
    simpa [Matrix.mulVec_mulVec, P.inv_val] using congrArg P.inv.mulVec h
  have hrange : Set.range (P.val * R * Q.val).mulVec = P.val.mulVec '' Set.range R.mulVec := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨R.mulVec (Q.val.mulVec x), ⟨_, rfl⟩, by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩; rcases hQ x with ⟨w, rfl⟩
      exact ⟨w, by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  rw [hrange, Nat.card_image_of_injective hP]

theorem denomExpQuot_conj_gl (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (g : GL (Fin n) (QuotOE U e)) (R : Matrix (Fin n) (Fin n) (QuotOE U e)) :
    denomExpQuot U (g.valᴴ * R * g.val) = denomExpQuot U R :=
  denomExpQuot_mul_gl U ⟨g.valᴴ, g.invᴴ,
    by rw [← Matrix.conjTranspose_mul, g.inv_val, Matrix.conjTranspose_one],
    by rw [← Matrix.conjTranspose_mul, g.val_inv, Matrix.conjTranspose_one]⟩ g R

/-- Invariance of `denomExpQuot` under `A mod ϖ^e ↦ (ϖ • A) mod ϖ^(e+1)`. -/
theorem denomExpQuot_embed (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (A : Matrix (Fin n) (Fin n) O_E) :
    denomExpQuot U ((algebraMap O O_E U.ϖ • A).map (QuotOE.mk U (e + 1))) =
      denomExpQuot U (A.map (QuotOE.mk U e)) := by
  simp only [denomExpQuot]; congr 1
  let ι : (Fin n → QuotOE U e) → (Fin n → QuotOE U (e + 1)) := fun v i ↦ QuotOE.embed U e (v i)
  have hι : Function.Injective ι :=
    fun _ _ h ↦ funext fun i ↦ QuotOE.embed_injective U e (congrFun h i)
  have hproj : Function.Surjective
      (fun v : Fin n → QuotOE U (e + 1) ↦ fun i ↦ QuotOE.proj U e (v i)) :=
    fun w ↦ by choose v hv using fun i ↦ QuotOE.proj_surjective U e (w i); exact ⟨v, funext hv⟩
  have hcomm : ∀ v : Fin n → QuotOE U (e + 1),
      ((algebraMap O O_E U.ϖ • A).map (QuotOE.mk U (e + 1))).mulVec v =
        ι ((A.map (QuotOE.mk U e)).mulVec (fun j ↦ QuotOE.proj U e (v j))) := fun v ↦ by
    funext i
    simp only [ι, Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (v j); rw [← hx]
    change QuotOE.mk U (e + 1) (algebraMap O O_E U.ϖ * A i j) * QuotOE.mk U (e + 1) x =
      QuotOE.mk U (e + 1) (algebraMap O O_E U.ϖ * (A i j * x))
    rw [← map_mul, mul_assoc]
  have hrange : Set.range ((algebraMap O O_E U.ϖ • A).map (QuotOE.mk U (e + 1))).mulVec =
      ι '' Set.range (A.map (QuotOE.mk U e)).mulVec := by
    ext y; constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, ⟨_, rfl⟩, (hcomm v).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; rcases hproj w with ⟨v, rfl⟩; exact ⟨v, hcomm v⟩
  rw [hrange, Nat.card_image_of_injective hι]

/-- Every matrix over `E` becomes integral after multiplying by a power of `ϖ`. -/
theorem exists_pow_smul_integral (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (R : Matrix (Fin n) (Fin n) E) :
    ∃ (e : ℕ) (A : Matrix (Fin n) (Fin n) O_E),
      A.map (algebraMap O_E E) = algebraMap O E (U.ϖ ^ e) • R := by
  have hentry : ∀ x : E, ∃ (k : ℕ) (y : O_E),
      algebraMap O_E E y = algebraMap O E (U.ϖ ^ k) * x := fun x ↦ by
    rcases U.quadSign_eq with hsplit | hinert
    · rcases U.split_compat hsplit with ⟨eO, eE, hcompat⟩
      have hF : ∀ a : F, ∃ (k : ℕ) (b : O), algebraMap O F b = algebraMap O F (U.ϖ ^ k) * a := by
        intro a; by_cases ha : a = 0
        · exact ⟨0, 0, by simp [ha]⟩
        · obtain ⟨m, u, rfl⟩ :=
            IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (R := O) U.hϖ ha
          have hϖF : algebraMap O F U.ϖ ≠ 0 :=
            (FaithfulSMul.algebraMap_injective O F).ne_iff' (map_zero _) |>.mpr U.hϖ.ne_zero
          refine ⟨(-m).toNat, (u : O) * U.ϖ ^ (m + (-m).toNat).toNat, ?_⟩
          simp only [Units.smul_def, Algebra.smul_def, map_mul, map_pow]
          rw [mul_left_comm, ← zpow_natCast (algebraMap O F U.ϖ) (-m).toNat,
            ← zpow_add₀ hϖF, ← zpow_natCast]; congr 2; omega
      obtain ⟨k₁, b₁, hb₁⟩ := hF (eE x).fst; obtain ⟨k₂, b₂, hb₂⟩ := hF (eE x).snd
      refine ⟨k₁ + k₂, eO.symm ⟨U.ϖ ^ k₂ * b₁, U.ϖ ^ k₁ * b₂⟩, eE.toEquiv.injective ?_⟩
      change eE (algebraMap O_E E (eO.symm _)) = eE (algebraMap O E (U.ϖ ^ (k₁ + k₂)) * x)
      rw [hcompat, eO.apply_symm_apply, map_mul]
      have halg : eE (algebraMap O E (U.ϖ ^ (k₁ + k₂))) =
          algebraMap O (SwapProd F) (U.ϖ ^ (k₁ + k₂)) := by
        rw [IsScalarTower.algebraMap_apply O F E, AlgHomClass.commutes,
          ← IsScalarTower.algebraMap_apply O F (SwapProd F)]
      rw [halg]; ext
      · simp only [SwapProd.fst_mapRingHom, SwapProd.fst_mul, SwapProd.fst_pow,
          SwapProd.fst_algebraMap, map_mul, map_pow, pow_add, hb₁]; ring
      · simp only [SwapProd.snd_mapRingHom, SwapProd.snd_mul, SwapProd.snd_pow,
          SwapProd.snd_algebraMap, map_mul, map_pow, pow_add, hb₂]; ring
    · let _ : IsDomain O_E := U.inert_isDomain hinert
      let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
      let _ : Field E := (U.inert_isField hinert).toField
      have _ : IsFractionRing O_E E := U.inert_isFractionRing hinert
      by_cases hx : x = 0
      · exact ⟨0, 0, by simp [hx]⟩
      · obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
          (R := O_E) (U.inert_irr hinert) hx
        have hϖE : algebraMap O E U.ϖ ≠ 0 := by
          rw [IsScalarTower.algebraMap_apply O O_E E]
          exact U.algebraMap_OE_E_inj.ne_iff' (map_zero _) |>.mpr
            (U.algebraMap_O_OE_inj.ne_iff' (map_zero _) |>.mpr U.hϖ.ne_zero)
        refine ⟨(-m).toNat, (u : O_E) * (algebraMap O O_E U.ϖ) ^ (m + (-m).toNat).toNat, ?_⟩
        simp only [Units.smul_def, Algebra.smul_def, map_mul, map_pow,
          ← IsScalarTower.algebraMap_apply O O_E E]
        rw [mul_left_comm, ← zpow_natCast (algebraMap O E U.ϖ) (-m).toNat,
          ← zpow_add₀ hϖE, ← zpow_natCast]; congr 2; omega
  choose k y hy using fun p : Fin n × Fin n ↦ hentry (R p.1 p.2)
  let e : ℕ := Finset.univ.sup k
  refine ⟨e, Matrix.of fun i j ↦ algebraMap O O_E (U.ϖ ^ (e - k (i, j))) * y (i, j),
    Matrix.ext fun i j ↦ ?_⟩
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hy (i, j),
    ← mul_assoc, ← IsScalarTower.algebraMap_apply O O_E E, ← map_mul, ← pow_add,
    Nat.sub_add_cancel (Finset.le_sup (f := k) (Finset.mem_univ (i, j)))]

/-- Canonical elementary-divisor denominator exponent `denomExp U R : ℕ`. -/
noncomputable def denomExp (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (R : Matrix (Fin n) (Fin n) E) : ℕ :=
  let h := exists_pow_smul_integral U R
  denomExpQuot U (h.choose_spec.choose.map (QuotOE.mk U h.choose))

/-- Canonical elementary-divisor denominator norm $\nu_v(R) = q^{d(R)}$. -/
noncomputable def denomNorm (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (R : Matrix (Fin n) (Fin n) E) : ℕ :=
  U.resCard ^ denomExp U R

theorem denomNorm_def (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (R : Matrix (Fin n) (Fin n) E) :
    denomNorm U R = U.resCard ^ denomExp U R := by
  unfold denomNorm; rfl

theorem denomExp_eq_denomExpQuot (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    {R : Matrix (Fin n) (Fin n) E} {A : Matrix (Fin n) (Fin n) O_E}
    (hA : A.map (algebraMap O_E E) = algebraMap O E (U.ϖ ^ e) • R) :
    denomExp U R = denomExpQuot U (A.map (QuotOE.mk U e)) := by
  have hshift : ∀ (d e₀ : ℕ) (M : Matrix (Fin n) (Fin n) O_E),
      denomExpQuot U ((algebraMap O O_E (U.ϖ ^ d) • M).map (QuotOE.mk U (e₀ + d))) =
        denomExpQuot U (M.map (QuotOE.mk U e₀)) := by
    intro d; induction d with
    | zero => intro e₀ M; simp
    | succ d ih =>
      intro e₀ M
      have h1 : algebraMap O O_E (U.ϖ ^ (d + 1)) • M =
          algebraMap O O_E U.ϖ • (algebraMap O O_E (U.ϖ ^ d) • M) := by
        ext i j; simp [pow_succ', map_mul, mul_assoc]
      rw [h1, ← Nat.add_assoc, denomExpQuot_embed, ih]
  have hcompat : ∀ (e₁ e₂ : ℕ) (A₁ A₂ : Matrix (Fin n) (Fin n) O_E),
      A₁.map (algebraMap O_E E) = algebraMap O E (U.ϖ ^ e₁) • R →
      A₂.map (algebraMap O_E E) = algebraMap O E (U.ϖ ^ e₂) • R →
      denomExpQuot U (A₁.map (QuotOE.mk U e₁)) = denomExpQuot U (A₂.map (QuotOE.mk U e₂)) := by
    intro e₁ e₂ A₁ A₂ h₁ h₂
    have heq : algebraMap O O_E (U.ϖ ^ e₂) • A₁ = algebraMap O O_E (U.ϖ ^ e₁) • A₂ := by
      ext i j; apply U.algebraMap_OE_E_inj
      have hi₁ := congrFun (congrFun h₁ i) j; have hi₂ := congrFun (congrFun h₂ i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hi₁ hi₂ ⊢
      rw [map_mul, map_mul, hi₁, hi₂, ← IsScalarTower.algebraMap_apply O O_E E,
        ← IsScalarTower.algebraMap_apply O O_E E]; ring
    rw [← hshift e₂ e₁ A₁, ← hshift e₁ e₂ A₂, heq, Nat.add_comm e₁ e₂]
  let h := exists_pow_smul_integral U R
  exact hcompat h.choose e h.choose_spec.choose A h.choose_spec.choose_spec hA

theorem denomExp_of_isIntegral (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) O_E) :
    denomExp U (A.map (algebraMap O_E E)) = 0 := by
  rw [denomExp_eq_denomExpQuot U (e := 0) (A := A) (by simp)]
  have h0 : A.map (QuotOE.mk U 0) = 0 := Matrix.ext fun i j ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [pow_zero, map_one, Ideal.span_singleton_one]; exact Submodule.mem_top)
  rw [h0, denomExpQuot_zero]

theorem denomExp_add_integral (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (R : Matrix (Fin n) (Fin n) E) (S : Matrix (Fin n) (Fin n) O_E) :
    denomExp U (R + S.map (algebraMap O_E E)) = denomExp U R := by
  rcases exists_pow_smul_integral U R with ⟨e, A, hA⟩
  have hRS : (A + algebraMap O O_E (U.ϖ ^ e) • S).map (algebraMap O_E E) =
      algebraMap O E (U.ϖ ^ e) • (R + S.map (algebraMap O_E E)) := by
    ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, ← IsScalarTower.algebraMap_apply O O_E E, mul_add]
    have hi := congrFun (congrFun hA i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hi; rw [hi]
  rw [denomExp_eq_denomExpQuot U hRS, denomExp_eq_denomExpQuot U hA]
  congr 1; ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
  have hz : QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [hz, zero_mul, add_zero]

theorem denomExp_conj_gl (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (g : GL (Fin n) O_E) (R : Matrix (Fin n) (Fin n) E) :
    denomExp U ((g.val.map (algebraMap O_E E))ᴴ * R * g.val.map (algebraMap O_E E)) =
      denomExp U R := by
  rcases exists_pow_smul_integral U R with ⟨e, A, hA⟩
  have hmapH : (g.valᴴ).map (algebraMap O_E E) = (g.val.map (algebraMap O_E E))ᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply, U.star_algebraMap_OE_E]
  have hconj : (g.valᴴ * A * g.val).map (algebraMap O_E E) =
      algebraMap O E (U.ϖ ^ e) •
        ((g.val.map (algebraMap O_E E))ᴴ * R * g.val.map (algebraMap O_E E)) := by
    rw [Matrix.map_mul, Matrix.map_mul, hmapH, hA, Matrix.mul_smul, Matrix.smul_mul]
  rw [denomExp_eq_denomExpQuot U hconj, denomExp_eq_denomExpQuot U hA]
  have hmapQ : (g.valᴴ * A * g.val).map (QuotOE.mk U e) =
      ((Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g).val)ᴴ * A.map (QuotOE.mk U e) *
        (Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g).val := by
    rw [Matrix.map_mul, Matrix.map_mul]; rfl
  rw [hmapQ, denomExpQuot_conj_gl]

end QuotAndDenom

end UnitarySiegel
