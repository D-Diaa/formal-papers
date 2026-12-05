module

public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Perrin-Riou's Big Regulator, Mahler--Tate Twist Calculus, and Kato's Critical Interpolation

Under standard Lean axioms, this module develops the cyclotomic Mahler--Tate differential twist
calculus on formal $D$-valued Iwasawa series (`FormalDSeries`, `scalarTateDiff`, `tateDiffOp`,
`evalTwist`), Perrin-Riou's constructive big logarithm (`bigLogarithm`) and crystalline Euler
regulator interpolation across critical Tate twists (`syntomicTwistRegulator`, `criticalRegulator`),
finite-layer root-of-unity evaluations and `Iwasawa.omegaPoly` / `Iwasawa.nuPoly` norm transitions
(`evalAtCyclotomicShift`, `finiteLayerEvalAlgHom`, `finiteLayerTowerAlgHom`, `finiteLayerNormMap`),
and concrete rank-$1$ (`p = 5`) and irreducible rank-$2$ CM weight-$4$ (`p = 3`) crystalline
regulators together with trivial-zero, singular-pole, and `ZMod p` factorial sharpness theorems.

## References

* B. Perrin-Riou (1994), *Invent. Math.* **115**, 81--161.
* P. Colmez (1998), *Ann. of Math.* (2) **148**, 485--571.
* K. Kato (2004), *Astérisque* **295**, 117--290, §§12.5, 16.4--16.6.
-/

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace NumberTheory.Iwasawa.KatoSyntomic.PerrinRiouSeries

/-- Formal Iwasawa power series `∑_{n ≥ 0} c_n X^n` with coefficients in a module `D`. -/
structure FormalDSeries (D : Type*) where
  /-- The `n`-th formal power-series coefficient in `D`. -/
  coeff : ℕ → D

/-- Two formal `D`-series are equal if all of their coefficients agree. -/
theorem FormalDSeries.ext {D : Type*} {F G : FormalDSeries D} (h : ∀ n : ℕ, F.coeff n = G.coeff n) :
    F = G := by
  rcases F with ⟨f⟩
  rcases G with ⟨g⟩
  exact congrArg mk (funext h)

/-- Coefficientwise additive commutative group structure on `FormalDSeries D`. -/
scoped instance instAddCommGroupFormalDSeries {D : Type*} [AddCommGroup D] :
    AddCommGroup (FormalDSeries D) where
  zero := ⟨fun _ ↦ 0⟩
  add F G := ⟨fun n ↦ F.coeff n + G.coeff n⟩
  neg F := ⟨fun n ↦ -F.coeff n⟩
  sub F G := ⟨fun n ↦ F.coeff n - G.coeff n⟩
  add_assoc F G H := FormalDSeries.ext fun n ↦ add_assoc (F.coeff n) (G.coeff n) (H.coeff n)
  zero_add F := FormalDSeries.ext fun n ↦ zero_add (F.coeff n)
  add_zero F := FormalDSeries.ext fun n ↦ add_zero (F.coeff n)
  nsmul m F := ⟨fun n ↦ m • F.coeff n⟩
  nsmul_zero F := FormalDSeries.ext fun n ↦ zero_nsmul (F.coeff n)
  nsmul_succ m F := FormalDSeries.ext fun n ↦ succ_nsmul (F.coeff n) m
  zsmul z F := ⟨fun n ↦ z • F.coeff n⟩
  zsmul_zero' F := FormalDSeries.ext fun n ↦ zero_zsmul (F.coeff n)
  zsmul_succ' m F := FormalDSeries.ext fun n ↦ SubNegMonoid.zsmul_succ' m (F.coeff n)
  zsmul_neg' m F := FormalDSeries.ext fun n ↦ SubNegMonoid.zsmul_neg' m (F.coeff n)
  neg_add_cancel F := FormalDSeries.ext fun n ↦ neg_add_cancel (F.coeff n)
  add_comm F G := FormalDSeries.ext fun n ↦ add_comm (F.coeff n) (G.coeff n)
  sub_eq_add_neg F G := FormalDSeries.ext fun n ↦ sub_eq_add_neg (F.coeff n) (G.coeff n)

/-- Coefficientwise `K`-module structure on `FormalDSeries D`. -/
scoped instance instModuleFormalDSeries {K D : Type*} [Semiring K] [AddCommGroup D] [Module K D] :
    Module K (FormalDSeries D) where
  smul c F := ⟨fun n ↦ c • F.coeff n⟩
  one_smul F := FormalDSeries.ext fun n ↦ one_smul K (F.coeff n)
  mul_smul a b F := FormalDSeries.ext fun n ↦ mul_smul a b (F.coeff n)
  smul_zero c := FormalDSeries.ext fun _ ↦ smul_zero c
  smul_add c F G := FormalDSeries.ext fun n ↦ smul_add c (F.coeff n) (G.coeff n)
  add_smul a b F := FormalDSeries.ext fun n ↦ add_smul a b (F.coeff n)
  zero_smul F := FormalDSeries.ext fun n ↦ zero_smul K (F.coeff n)

@[scoped simp] theorem FormalDSeries.zero_coeff {D : Type*} [AddCommGroup D] (n : ℕ) :
    (0 : FormalDSeries D).coeff n = 0 := rfl

@[scoped simp] theorem FormalDSeries.add_coeff {D : Type*} [AddCommGroup D]
    (F G : FormalDSeries D) (n : ℕ) : (F + G).coeff n = F.coeff n + G.coeff n := rfl

@[scoped simp] theorem FormalDSeries.sub_coeff {D : Type*} [AddCommGroup D]
    (F G : FormalDSeries D) (n : ℕ) : (F - G).coeff n = F.coeff n - G.coeff n := rfl

@[scoped simp] theorem FormalDSeries.smul_coeff {K D : Type*} [Semiring K] [AddCommGroup D]
    [Module K D] (c : K) (F : FormalDSeries D) (n : ℕ) : (c • F).coeff n = c • F.coeff n := rfl

/-- Coefficient of a finite sum of formal `D`-series. -/
theorem FormalDSeries.sum_coeff {ι D : Type*} [AddCommGroup D] (s : Finset ι)
    (f : ι → FormalDSeries D) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FormalDSeries.add_coeff, ih]

/-- Constant-term projection `F ↦ F.coeff 0` on `FormalDSeries D`. -/
def constantTerm (K D : Type*) [CommRing K] [AddCommGroup D] [Module K D] :
    FormalDSeries D →ₗ[K] D :=
  { toFun := fun F ↦ F.coeff 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Augmentation projection setting `coeff 0` to `0` and preserving positive-degree coefficients. -/
def augmentSeries (K D : Type*) [CommRing K] [AddCommGroup D] [Module K D] :
    FormalDSeries D →ₗ[K] FormalDSeries D where
  toFun F := ⟨fun n ↦ if n = 0 then 0 else F.coeff n⟩
  map_add' F G := FormalDSeries.ext fun n ↦ by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, FormalDSeries.add_coeff, add_zero]
    · simp only [hn, ↓reduceIte, FormalDSeries.add_coeff]
  map_smul' c F := FormalDSeries.ext fun n ↦ by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, RingHom.id_apply, FormalDSeries.smul_coeff, smul_zero]
    · simp only [hn, ↓reduceIte, RingHom.id_apply, FormalDSeries.smul_coeff]

/-- Pure tensor embedding `f(X) ⊗ v ↦ ∑_{n ≥ 0} (coeff n f • v) X^n` into `FormalDSeries D`. -/
noncomputable def pureSeries (K D : Type*) [CommRing K] [AddCommGroup D] [Module K D] :
    K⟦X⟧ →ₗ[K] D →ₗ[K] FormalDSeries D where
  toFun f :=
    { toFun := fun v ↦ ⟨fun n ↦ PowerSeries.coeff n f • v⟩
      map_add' := fun v w ↦ FormalDSeries.ext fun n ↦ smul_add (PowerSeries.coeff n f) v w
      map_smul' := fun c v ↦ FormalDSeries.ext fun n ↦ smul_comm (PowerSeries.coeff n f) c v }
  map_add' f g := LinearMap.ext fun v ↦ FormalDSeries.ext fun n ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_smul, FormalDSeries.add_coeff,
      LinearMap.add_apply]
  map_smul' c f := LinearMap.ext fun v ↦ FormalDSeries.ext fun n ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, mul_smul, RingHom.id_apply,
      LinearMap.smul_apply, FormalDSeries.smul_coeff]

/-- Scalar Mahler--Tate differential operator `(1 + X) d/dX` on `K⟦X⟧`. -/
noncomputable def scalarTateDiff (K : Type*) [CommRing K] : K⟦X⟧ →ₗ[K] K⟦X⟧ where
  toFun f := (1 + PowerSeries.X) * PowerSeries.derivative f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by simp only [Derivation.map_smul, RingHom.id_apply, mul_smul_comm]

/-- Coefficientwise Mahler--Tate differential twist operator `(1 + X) d/dX` on `FormalDSeries D`. -/
def tateDiffOp (K D : Type*) [CommRing K] [AddCommGroup D] [Module K D] :
    FormalDSeries D →ₗ[K] FormalDSeries D where
  toFun F := ⟨fun n ↦ ((n + 1 : K) • F.coeff (n + 1)) + ((n : K) • F.coeff n)⟩
  map_add' F G := FormalDSeries.ext fun n ↦ by
    simp only [FormalDSeries.add_coeff, smul_add]
    abel
  map_smul' c F := FormalDSeries.ext fun n ↦ by
    simp only [FormalDSeries.smul_coeff, RingHom.id_apply, smul_add, smul_comm c]

/-- Evaluation at the `j`-th cyclotomic twist (`χ_cyc^j` specialization / Coates--Wiles moment). -/
def evalTwist (K D : Type*) [CommRing K] [AddCommGroup D] [Module K D] (j : ℕ) :
    FormalDSeries D →ₗ[K] D :=
  constantTerm K D ∘ₗ (tateDiffOp K D ^ j)

/-- Binomial `D`-series `∑_{n ≥ 0} C(z, n) X^n • v` with exponent `z` in a binomial ring `R`. -/
noncomputable def binomialDSeries {R : Type*} (K D : Type*) [CommRing R] [BinomialRing R]
    [CommRing K] [Algebra R K] [AddCommGroup D] [Module K D] (z : R) (v : D) : FormalDSeries D :=
  pureSeries K D (PowerSeries.binomialSeries K z) v

/-- Group-like Iwasawa `D`-series `(1 + X)^a ⊗ v = ∑_{n ≥ 0} C(a, n) X^n • v` for `a : ℕ`. -/
noncomputable def groupLikeDSeries (K D : Type*) [CommRing K] [AddCommGroup D] [Module K D]
    (a : ℕ) (v : D) : FormalDSeries D :=
  pureSeries K D ((1 + PowerSeries.X) ^ a) v

section FormalDSeriesLemmas
variable {K D D' : Type*} [CommRing K] [AddCommGroup D] [Module K D]
  [AddCommGroup D'] [Module K D']

@[scoped simp] theorem coeff_zero_augmentSeries (F : FormalDSeries D) :
    (augmentSeries K D F).coeff 0 = 0 := rfl

@[scoped simp] theorem coeff_pureSeries (f : K⟦X⟧) (v : D) (n : ℕ) :
    (pureSeries K D f v).coeff n = PowerSeries.coeff n f • v := rfl

@[scoped simp] theorem constantTerm_pureSeries (f : K⟦X⟧) (v : D) :
    constantTerm K D (pureSeries K D f v) = PowerSeries.constantCoeff f • v := by
  change PowerSeries.coeff 0 f • v = PowerSeries.constantCoeff f • v
  rw [PowerSeries.coeff_zero_eq_constantCoeff]

/-- Functorial pushforward `(1 ⊗ u)(F)` of `FormalDSeries D` along `u : D →ₗ[K] D'`. -/
def mapSeries (u : D →ₗ[K] D') : FormalDSeries D →ₗ[K] FormalDSeries D' where
  toFun F := ⟨fun n ↦ u (F.coeff n)⟩
  map_add' F G := FormalDSeries.ext fun n ↦ map_add u (F.coeff n) (G.coeff n)
  map_smul' c F := FormalDSeries.ext fun n ↦ map_smul u c (F.coeff n)

@[scoped simp] theorem coeff_mapSeries (u : D →ₗ[K] D') (F : FormalDSeries D) (n : ℕ) :
    (mapSeries u F).coeff n = u (F.coeff n) := rfl

theorem constantTerm_mapSeries (u : D →ₗ[K] D') (F : FormalDSeries D) :
    constantTerm K D' (mapSeries u F) = u (constantTerm K D F) := rfl

/-- Explicit `n`-th coefficient of `(1 + X) d/dX f` in `K⟦X⟧`. -/
theorem coeff_scalarTateDiff (f : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (scalarTateDiff K f) =
      (n + 1 : K) * PowerSeries.coeff (n + 1) f + (n : K) * PowerSeries.coeff n f := by
  change PowerSeries.coeff n ((1 + PowerSeries.X) * PowerSeries.derivative f) = _
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_X_mul]
    simp only [Nat.cast_zero, zero_add, one_mul, mul_one, zero_mul, add_zero]
  | succ m =>
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Leibniz derivation law for `scalarTateDiff`. -/
theorem scalarTateDiff_mul (f g : K⟦X⟧) :
    scalarTateDiff K (f * g) = f * scalarTateDiff K g + g * scalarTateDiff K f := by
  change (1 + PowerSeries.X) * PowerSeries.derivative (f * g) =
    f * ((1 + PowerSeries.X) * PowerSeries.derivative g) +
      g * ((1 + PowerSeries.X) * PowerSeries.derivative f)
  rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul]
  ring

@[scoped simp] theorem scalarTateDiff_one : scalarTateDiff K 1 = 0 := by
  change (1 + PowerSeries.X) * PowerSeries.derivative (1 : K⟦X⟧) = 0
  rw [PowerSeries.derivative_one, mul_zero]

/-- Absorption identity `(n + 1) * C(z, n + 1) + n * C(z, n) = z * C(z, n)` in a binomial ring. -/
theorem binomial_tate_absorption {R : Type*} [CommRing R] [BinomialRing R] (z : R) (n : ℕ) :
    (n + 1 : R) * Ring.choose z (n + 1) + (n : R) * Ring.choose z n = z * Ring.choose z n := by
  have habs := Ring.choose_smul_choose z (Nat.le_succ n)
  have hsub : n.succ - n = 1 := by omega
  rw [Nat.choose_succ_self_right, hsub, Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at habs
  calc
    (n + 1 : R) * Ring.choose z (n + 1) + (n : R) * Ring.choose z n
        = Ring.choose z n * (z - (n : R)) + (n : R) * Ring.choose z n := by rw [habs]
    _ = z * Ring.choose z n := by ring

/-- Eigenseries identity for `scalarTateDiff` on `PowerSeries.binomialSeries K z`. -/
theorem scalarTateDiff_binomialSeries {R : Type*} [CommRing R] [BinomialRing R] [Algebra R K]
    (z : R) : scalarTateDiff K (PowerSeries.binomialSeries K z) =
      algebraMap R K z • PowerSeries.binomialSeries K z := by
  ext n
  rw [coeff_scalarTateDiff, PowerSeries.coeff_smul, PowerSeries.binomialSeries_coeff,
    PowerSeries.binomialSeries_coeff, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
    smul_eq_mul]
  simpa only [map_add, map_mul, map_natCast, map_one] using
    congrArg (algebraMap R K) (binomial_tate_absorption z n)

/-- Eigenfunction identity `(1 + X) d/dX ((1 + X)^a) = a • (1 + X)^a` in `K⟦X⟧`. -/
theorem scalarTateDiff_one_add_X_pow (a : ℕ) :
    scalarTateDiff K ((1 + PowerSeries.X) ^ a) = (a : K) • (1 + PowerSeries.X) ^ a := by
  have hb := scalarTateDiff_binomialSeries (K := K) (a : ℤ)
  rw [PowerSeries.binomialSeries_nat] at hb
  simpa only [eq_intCast, Int.cast_natCast] using hb

@[scoped simp] theorem coeff_tateDiffOp (F : FormalDSeries D) (n : ℕ) :
    (tateDiffOp K D F).coeff n = ((n + 1 : K) • F.coeff (n + 1)) + ((n : K) • F.coeff n) := rfl

@[scoped simp] theorem tateDiffOp_augmentSeries (F : FormalDSeries D) :
    tateDiffOp K D (augmentSeries K D F) = tateDiffOp K D F := by
  refine FormalDSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp only [coeff_tateDiffOp, augmentSeries, LinearMap.coe_mk, AddHom.coe_mk,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.cast_zero, zero_smul]
  | succ m => simp only [coeff_tateDiffOp, augmentSeries, LinearMap.coe_mk, AddHom.coe_mk,
      Nat.add_one_ne_zero, ↓reduceIte]

/-- `tateDiffOp` on pure tensors `f(X) ⊗ v` acts on the scalar factor via `scalarTateDiff`. -/
theorem tateDiffOp_pureSeries (f : K⟦X⟧) (v : D) :
    tateDiffOp K D (pureSeries K D f v) = pureSeries K D (scalarTateDiff K f) v :=
  FormalDSeries.ext fun n ↦ by
    simp only [coeff_tateDiffOp, coeff_pureSeries, coeff_scalarTateDiff, add_smul, mul_smul,
      one_smul]

/-- `tateDiffOp` commutes with every `K`-linear map `u : D →ₗ[K] D'`. -/
theorem mapSeries_tateDiffOp (u : D →ₗ[K] D') (F : FormalDSeries D) :
    mapSeries u (tateDiffOp K D F) = tateDiffOp K D' (mapSeries u F) :=
  FormalDSeries.ext fun n ↦ by simp only [coeff_mapSeries, coeff_tateDiffOp, map_add, map_smul]

theorem mapSeries_pow_tateDiffOp (u : D →ₗ[K] D') (j : ℕ) (F : FormalDSeries D) :
    mapSeries u ((tateDiffOp K D ^ j) F) = (tateDiffOp K D' ^ j) (mapSeries u F) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, mapSeries_tateDiffOp, ih]

theorem evalTwist_apply (j : ℕ) (F : FormalDSeries D) :
    evalTwist K D j F = ((tateDiffOp K D)^[j] F).coeff 0 := by
  change constantTerm K D ((tateDiffOp K D ^ j) F) = _
  rw [pow_apply_eq_iterate]
  rfl

@[scoped simp] theorem evalTwist_zero (F : FormalDSeries D) : evalTwist K D 0 F = F.coeff 0 := rfl

@[scoped simp] theorem evalTwist_one (F : FormalDSeries D) : evalTwist K D 1 F = F.coeff 1 := by
  rw [evalTwist_apply, Function.iterate_one, coeff_tateDiffOp]
  simp only [Nat.cast_zero, zero_add, one_smul, zero_smul, add_zero]

/-- Exact twist shift law `evalTwist K D (j + m) F = evalTwist K D j ((tateDiffOp K D)^[m] F)`. -/
theorem evalTwist_add (j m : ℕ) (F : FormalDSeries D) :
    evalTwist K D (j + m) F = evalTwist K D j ((tateDiffOp K D)^[m] F) := by
  change constantTerm K D ((tateDiffOp K D ^ (j + m)) F) =
    constantTerm K D ((tateDiffOp K D ^ j) ((tateDiffOp K D)^[m] F))
  rw [pow_add, mul_apply_eq_comp, ← pow_apply_eq_iterate (tateDiffOp K D) m F]

theorem evalTwist_augmentSeries_of_pos {j : ℕ} (hj : 1 ≤ j) (F : FormalDSeries D) :
    evalTwist K D j (augmentSeries K D F) = evalTwist K D j F := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, evalTwist_add m 1, evalTwist_add m 1, Function.iterate_one,
    tateDiffOp_augmentSeries]

theorem map_evalTwist (u : D →ₗ[K] D') (j : ℕ) (F : FormalDSeries D) :
    u (evalTwist K D j F) = evalTwist K D' j (mapSeries u F) := by
  change u (constantTerm K D ((tateDiffOp K D ^ j) F)) =
    constantTerm K D' ((tateDiffOp K D' ^ j) (mapSeries u F))
  rw [← constantTerm_mapSeries, mapSeries_pow_tateDiffOp]

theorem tateDiffOp_binomialDSeries {R : Type*} [CommRing R] [BinomialRing R] [Algebra R K]
    (z : R) (v : D) :
    tateDiffOp K D (binomialDSeries K D z v) = algebraMap R K z • binomialDSeries K D z v := by
  rw [binomialDSeries, tateDiffOp_pureSeries, scalarTateDiff_binomialSeries, map_smul,
    LinearMap.smul_apply]

/-- Evaluating `binomialDSeries K D z v` (`∑_n C(z, n) X^n • v`) at twist `j` yields `z^j • v`. -/
theorem evalTwist_binomialDSeries {R : Type*} [CommRing R] [BinomialRing R] [Algebra R K]
    (j : ℕ) (z : R) (v : D) :
    evalTwist K D j (binomialDSeries K D z v) = (algebraMap R K z ^ j) • v := by
  have hpow : (tateDiffOp K D ^ j) (binomialDSeries K D z v) =
      (algebraMap R K z ^ j) • binomialDSeries K D z v := by
    induction j with
    | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, tateDiffOp_binomialDSeries, smul_smul,
        pow_succ, mul_comm]
  change constantTerm K D ((tateDiffOp K D ^ j) (binomialDSeries K D z v)) = _
  rw [hpow, map_smul, binomialDSeries, constantTerm_pureSeries,
    PowerSeries.binomialSeries_constantCoeff, one_smul]

theorem binomialDSeries_intCast_eq_groupLikeDSeries (a : ℕ) (v : D) :
    binomialDSeries K D (a : ℤ) v = groupLikeDSeries K D a v := by
  rw [binomialDSeries, groupLikeDSeries, PowerSeries.binomialSeries_nat]

theorem tateDiffOp_groupLikeDSeries (a : ℕ) (v : D) :
    tateDiffOp K D (groupLikeDSeries K D a v) = (a : K) • groupLikeDSeries K D a v := by
  rw [groupLikeDSeries, tateDiffOp_pureSeries, scalarTateDiff_one_add_X_pow, map_smul,
    LinearMap.smul_apply]

/-- Evaluating `(1 + X)^a ⊗ v` at the `j`-th cyclotomic twist yields `(a : K)^j • v`. -/
theorem evalTwist_groupLikeDSeries (j a : ℕ) (v : D) :
    evalTwist K D j (groupLikeDSeries K D a v) = ((a : K) ^ j) • v := by
  rw [← binomialDSeries_intCast_eq_groupLikeDSeries, evalTwist_binomialDSeries]
  simp only [eq_intCast, Int.cast_natCast]

end FormalDSeriesLemmas

theorem hasSubst_omegaSeries_one (K : Type*) [CommRing K] (p : ℕ) :
    PowerSeries.HasSubst (Iwasawa.omegaSeries p K 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (Iwasawa.constantCoeff_omegaSeries p K 1)

theorem coeff_omegaSeries_one_pow_of_lt (K : Type*) [CommRing K] (p : ℕ) {n d : ℕ} (hnd : n < d) :
    PowerSeries.coeff n (Iwasawa.omegaSeries p K 1 ^ d) = 0 := by
  obtain ⟨g, hg⟩ := pow_dvd_pow_of_dvd
    (PowerSeries.X_dvd_iff.mpr (Iwasawa.constantCoeff_omegaSeries p K 1)) d
  rw [hg, PowerSeries.coeff_X_pow_mul']
  simp only [Nat.not_le.mpr hnd, ↓reduceIte]

/-- Diagonal leading coefficient `coeff n (ω_{p, 1}(X)^n) = p^n` in `K⟦X⟧`. -/
theorem coeff_diag_omegaSeries_one_pow (K : Type*) [CommRing K] (p n : ℕ) :
    PowerSeries.coeff n (Iwasawa.omegaSeries p K 1 ^ n) = (p : K) ^ n := by
  have h1 : PowerSeries.coeff 1 (Iwasawa.omegaSeries p K 1) = (p : K) := by
    rw [Iwasawa.omegaSeries_def, Iwasawa.omegaPoly_def, pow_one, Polynomial.coeff_coe,
      Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one]
    simp only [one_ne_zero, ↓reduceIte, sub_zero, Nat.choose_one_right]
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr (Iwasawa.constantCoeff_omegaSeries p K 1)
  have hg0 : PowerSeries.constantCoeff g = (p : K) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_succ_X_mul, ← hg, h1]
  have hsh := PowerSeries.coeff_X_pow_mul (g ^ n) n 0
  rw [zero_add, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hg0] at hsh
  rw [hg, mul_pow, hsh]

/-- Scalar cyclotomic Frobenius stretch `f(X) ↦ f((1 + X)^p - 1)` on `K⟦X⟧`. -/
noncomputable def scalarFrobeniusStretch (K : Type*) [CommRing K] (p : ℕ) : K⟦X⟧ →ₐ[K] K⟦X⟧ :=
  PowerSeries.substAlgHom (hasSubst_omegaSeries_one K p)

theorem scalarFrobeniusStretch_one_add_X_pow (K : Type*) [CommRing K] (p a : ℕ) :
    scalarFrobeniusStretch K p ((1 + PowerSeries.X) ^ a) = (1 + PowerSeries.X) ^ (p * a) := by
  rw [map_pow, map_add, map_one]
  have hX : scalarFrobeniusStretch K p PowerSeries.X = Iwasawa.omegaSeries p K 1 := by
    rw [scalarFrobeniusStretch, PowerSeries.coe_substAlgHom]
    exact PowerSeries.subst_X (R := K) (hasSubst_omegaSeries_one K p)
  rw [hX, Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, pow_one, add_sub_cancel, ← pow_mul]

private theorem scalarTateDiff_omegaSeries_one_pow (K : Type*) [CommRing K] (p d : ℕ) :
    scalarTateDiff K (Iwasawa.omegaSeries p K 1 ^ d) =
      match d with
      | 0 => 0
      | k + 1 => (p : K) • (((k + 1 : K) • Iwasawa.omegaSeries p K 1 ^ (k + 1)) +
          ((k + 1 : K) • Iwasawa.omegaSeries p K 1 ^ k)) := by
  cases d with
  | zero => simp only [pow_zero, scalarTateDiff_one]
  | succ k =>
    let ω : K⟦X⟧ := Iwasawa.omegaSeries p K 1
    have hd1 : scalarTateDiff K ω = (p : K) • (ω + 1) := by
      have homega : ω = (1 + PowerSeries.X) ^ p - 1 := by
        dsimp only [ω]
        rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, pow_one]
      rw [homega, map_sub, scalarTateDiff_one, sub_zero, scalarTateDiff_one_add_X_pow,
        sub_add_cancel]
    change scalarTateDiff K (ω ^ (k + 1)) =
      (p : K) • (((k + 1 : K) • ω ^ (k + 1)) + ((k + 1 : K) • ω ^ k))
    induction k with
    | zero => simp only [Nat.cast_zero, zero_add, pow_one, pow_zero, one_smul, hd1]
    | succ m ih =>
      rw [pow_succ ω (m + 1), scalarTateDiff_mul, hd1, ih]
      simp only [Algebra.smul_def, map_add, map_natCast, map_one, pow_succ]
      push_cast
      ring

/-- Cyclotomic Frobenius stretch `F(X) ↦ F((1 + X)^p - 1)` on `FormalDSeries D`. -/
noncomputable def frobeniusStretch (K D : Type*) [CommRing K] [AddCommGroup D] [Module K D]
    (p : ℕ) : FormalDSeries D →ₗ[K] FormalDSeries D where
  toFun F := ⟨fun n ↦
    ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (Iwasawa.omegaSeries p K 1 ^ d) • F.coeff d⟩
  map_add' F G := FormalDSeries.ext fun n ↦ by
    simp only [FormalDSeries.add_coeff, smul_add, Finset.sum_add_distrib]
  map_smul' c F := FormalDSeries.ext fun n ↦ by
    simp only [FormalDSeries.smul_coeff, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ smul_comm _ c (F.coeff d)

/-- Invertible crystalline `φ`-module over `K`, consisting of `φ : D ≃ₗ[K] D` and `p ∈ Kˣ`. -/
structure CrystallinePhiModule (K D : Type*) [CommRing K] [AddCommGroup D] [Module K D] where
  /-- Invertible crystalline Frobenius operator `φ : D ≃ₗ[K] D`. -/
  frobenius : D ≃ₗ[K] D
  /-- Residue prime `p : ℕ`. -/
  primeNat : ℕ
  /-- Invertible scalar image of `p` in `Kˣ`. -/
  primeUnit : Kˣ
  /-- Compatibility between `primeNat` and `primeUnit`. -/
  prime_coe_eq : (primeNat : K) = primeUnit.val

section PerrinRiouInterpolation
variable {K D D' : Type*} [CommRing K] [AddCommGroup D] [Module K D]
  [AddCommGroup D'] [Module K D']

@[scoped simp] theorem constantTerm_frobeniusStretch (p : ℕ) (F : FormalDSeries D) :
    constantTerm K D (frobeniusStretch K D p F) = constantTerm K D F := by
  change (∑ d ∈ Finset.range 1,
    PowerSeries.coeff 0 (Iwasawa.omegaSeries p K 1 ^ d) • F.coeff d) = F.coeff 0
  rw [Finset.sum_range_one, pow_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_one, one_smul]

theorem mapSeries_frobeniusStretch (u : D →ₗ[K] D') (p : ℕ) (F : FormalDSeries D) :
    mapSeries u (frobeniusStretch K D p F) = frobeniusStretch K D' p (mapSeries u F) := by
  refine FormalDSeries.ext fun n ↦ ?_
  change u (∑ d ∈ Finset.range (n + 1),
    PowerSeries.coeff n (Iwasawa.omegaSeries p K 1 ^ d) • F.coeff d) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ map_smul u _ (F.coeff d)

/-- `frobeniusStretch` on pure tensors agrees with `scalarFrobeniusStretch` on the scalar factor. -/
theorem frobeniusStretch_pureSeries (p : ℕ) (f : K⟦X⟧) (v : D) :
    frobeniusStretch K D p (pureSeries K D f v) =
      pureSeries K D (scalarFrobeniusStretch K p f) v := by
  refine FormalDSeries.ext fun n ↦ ?_
  rw [coeff_pureSeries, scalarFrobeniusStretch, PowerSeries.coe_substAlgHom]
  change (∑ d ∈ Finset.range (n + 1),
    PowerSeries.coeff n (Iwasawa.omegaSeries p K 1 ^ d) • (PowerSeries.coeff d f • v)) =
    PowerSeries.coeff n (PowerSeries.subst (Iwasawa.omegaSeries p K 1) f) • v
  rw [PowerSeries.coeff_subst' (hasSubst_omegaSeries_one K p) f n]
  have hsupp : Function.support
      (fun d : ℕ ↦ PowerSeries.coeff d f • PowerSeries.coeff n (Iwasawa.omegaSeries p K 1 ^ d)) ⊆
      ↑(Finset.range (n + 1)) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    rw [coeff_omegaSeries_one_pow_of_lt K p (by omega), smul_zero] at hd
    exact hd rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_smul]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [smul_eq_mul, mul_comm, mul_smul]

theorem frobeniusStretch_pureSeries_X_pow (p d : ℕ) (v : D) :
    frobeniusStretch K D p (pureSeries K D (PowerSeries.X ^ d) v) =
      pureSeries K D (Iwasawa.omegaSeries p K 1 ^ d) v := by
  rw [frobeniusStretch_pureSeries, map_pow]
  have hX : scalarFrobeniusStretch K p PowerSeries.X = Iwasawa.omegaSeries p K 1 := by
    rw [scalarFrobeniusStretch, PowerSeries.coe_substAlgHom]
    exact PowerSeries.subst_X (R := K) (hasSubst_omegaSeries_one K p)
  rw [hX]

theorem frobeniusStretch_groupLikeDSeries (p a : ℕ) (v : D) :
    frobeniusStretch K D p (groupLikeDSeries K D a v) = groupLikeDSeries K D (p * a) v := by
  rw [groupLikeDSeries, frobeniusStretch_pureSeries, scalarFrobeniusStretch_one_add_X_pow,
    groupLikeDSeries]

theorem tateDiffOp_frobeniusStretch_groupLikeDSeries (p a : ℕ) (v : D) :
    tateDiffOp K D (frobeniusStretch K D p (groupLikeDSeries K D a v)) =
      ((p * a : ℕ) : K) • frobeniusStretch K D p (groupLikeDSeries K D a v) := by
  rw [frobeniusStretch_groupLikeDSeries, tateDiffOp_groupLikeDSeries]

/-- Mahler--Frobenius commutation `tateDiffOp ∘ frobeniusStretch p = p • (frobeniusStretch p ∘
tateDiffOp)` on all formal `D`-series. -/
theorem tateDiffOp_frobeniusStretch (p : ℕ) (F : FormalDSeries D) :
    tateDiffOp K D (frobeniusStretch K D p F) =
      (p : K) • frobeniusStretch K D p (tateDiffOp K D F) := by
  have hmon : ∀ (d : ℕ) (v : D),
      tateDiffOp K D (frobeniusStretch K D p (pureSeries K D (PowerSeries.X ^ d) v)) =
        (p : K) • frobeniusStretch K D p
          (tateDiffOp K D (pureSeries K D (PowerSeries.X ^ d) v)) := by
    intro d v
    cases d with
    | zero =>
      rw [pow_zero, frobeniusStretch_pureSeries, map_one, tateDiffOp_pureSeries, scalarTateDiff_one,
        map_zero, LinearMap.zero_apply, map_zero, smul_zero]
    | succ k =>
      have hX : scalarTateDiff K (PowerSeries.X ^ (k + 1)) =
          ((k + 1 : K) • PowerSeries.X ^ (k + 1)) + ((k + 1 : K) • PowerSeries.X ^ k) := by
        change (1 + PowerSeries.X) * PowerSeries.derivative ((PowerSeries.X : K⟦X⟧) ^ (k + 1)) = _
        rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, PowerSeries.derivative_X, mul_one]
        have hk : ((k + 1 : ℕ) : K) = (k + 1 : K) := by
          push_cast
          rfl
        rw [← hk, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, nsmul_eq_mul,
          pow_succ]
        ring
      rw [frobeniusStretch_pureSeries_X_pow, tateDiffOp_pureSeries,
        scalarTateDiff_omegaSeries_one_pow, tateDiffOp_pureSeries, hX]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        frobeniusStretch_pureSeries_X_pow]
  refine FormalDSeries.ext fun n ↦ ?_
  let G : FormalDSeries D :=
    ∑ d ∈ Finset.range (n + 2), pureSeries K D (PowerSeries.X ^ d) (F.coeff d)
  have hG : ∀ m : ℕ, m < n + 2 → G.coeff m = F.coeff m := by
    intro m hm
    rw [FormalDSeries.sum_coeff, Finset.sum_eq_single m]
    · rw [coeff_pureSeries, PowerSeries.coeff_X_pow_self, one_smul]
    · intro d _ hdm
      rw [coeff_pureSeries, PowerSeries.coeff_X_pow]
      simp only [hdm.symm, ↓reduceIte, zero_smul]
    · exact fun habs ↦ absurd (Finset.mem_range.mpr hm) habs
  have hS : ∀ (A B : FormalDSeries D) (m : ℕ), (∀ d : ℕ, d < m + 1 → A.coeff d = B.coeff d) →
      (frobeniusStretch K D p A).coeff m = (frobeniusStretch K D p B).coeff m := fun A B m hAB ↦ by
    change (∑ d ∈ Finset.range (m + 1),
        PowerSeries.coeff m (Iwasawa.omegaSeries p K 1 ^ d) • A.coeff d) =
      ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff m (Iwasawa.omegaSeries p K 1 ^ d) • B.coeff d
    exact Finset.sum_congr rfl fun d hd ↦ by rw [hAB d (Finset.mem_range.mp hd)]
  have hLHS : (tateDiffOp K D (frobeniusStretch K D p F)).coeff n =
      (tateDiffOp K D (frobeniusStretch K D p G)).coeff n := by
    rw [coeff_tateDiffOp, coeff_tateDiffOp, hS F G (n + 1) (fun d hd ↦ (hG d hd).symm),
      hS F G n (fun d hd ↦ (hG d (by omega)).symm)]
  have hRHS : ((p : K) • frobeniusStretch K D p (tateDiffOp K D F)).coeff n =
      ((p : K) • frobeniusStretch K D p (tateDiffOp K D G)).coeff n := by
    rw [FormalDSeries.smul_coeff, FormalDSeries.smul_coeff,
      hS (tateDiffOp K D F) (tateDiffOp K D G) n (fun d hd ↦ by
        rw [coeff_tateDiffOp, coeff_tateDiffOp, hG (d + 1) (by omega), hG d (by omega)])]
  have hG_id : tateDiffOp K D (frobeniusStretch K D p G) =
      (p : K) • frobeniusStretch K D p (tateDiffOp K D G) := by
    simp only [G, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ hmon d (F.coeff d)
  rw [hLHS, hRHS, hG_id]

theorem pow_tateDiffOp_frobeniusStretch (p j : ℕ) (F : FormalDSeries D) :
    (tateDiffOp K D ^ j) (frobeniusStretch K D p F) =
      ((p : K) ^ j) • frobeniusStretch K D p ((tateDiffOp K D ^ j) F) := by
  induction j with
  | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, map_smul,
      tateDiffOp_frobeniusStretch, smul_smul, mul_comm]

/-- Twist specialization of a Frobenius-stretched formal `D`-series scales by `p^j`. -/
theorem evalTwist_frobeniusStretch (p j : ℕ) (F : FormalDSeries D) :
    evalTwist K D j (frobeniusStretch K D p F) = ((p : K) ^ j) • evalTwist K D j F := by
  change constantTerm K D ((tateDiffOp K D ^ j) (frobeniusStretch K D p F)) = _
  rw [pow_tateDiffOp_frobeniusStretch, map_smul, constantTerm_frobeniusStretch]
  rfl

/-- Denominator Euler operator `1 - p^(-j) φ` on `D` at cyclotomic twist `j : ℕ`. -/
def eulerDenomEnd (M : CrystallinePhiModule K D) (j : ℕ) : Module.End K D :=
  LinearMap.id - ((M.primeUnit⁻¹ : Kˣ).val ^ j) • M.frobenius.toLinearMap

/-- Numerator Euler operator `1 - p^(j - 1) φ⁻¹` on `D` at cyclotomic twist `j : ℕ`. -/
def eulerNumerEnd (M : CrystallinePhiModule K D) (j : ℕ) : Module.End K D :=
  LinearMap.id - ((M.primeUnit ^ ((j : ℤ) - 1) : Kˣ).val) • M.frobenius.symm.toLinearMap

/-- Syntomic twist Euler regulator `(1 - p^(-j) φ)⁻¹ ∘ (1 - p^(j - 1) φ⁻¹)` on `D`. -/
def syntomicTwistRegulator (M : CrystallinePhiModule K D) (j : ℕ) (u_j : D ≃ₗ[K] D) : D →ₗ[K] D :=
  u_j.symm.toLinearMap ∘ₗ eulerNumerEnd M j

/-- Weighted Perrin-Riou--Kato critical regulator `(1 / (j - 1)!) • syntomicTwistRegulator`. -/
noncomputable def criticalRegulator {F_K V : Type*} [Field F_K] [AddCommGroup V] [Module F_K V]
    (M : CrystallinePhiModule F_K V) (j : ℕ) (u_j : V ≃ₗ[F_K] V) : V →ₗ[F_K] V :=
  (((j - 1).factorial : F_K)⁻¹) • syntomicTwistRegulator M j u_j

/-- Euler regularity of `M` at twist `j`: `1 - p^(-j) φ` is a unit in `Module.End K D`. -/
def CrystallinePhiModule.IsEulerRegularAt (M : CrystallinePhiModule K D) (j : ℕ) : Prop :=
  IsUnit (eulerDenomEnd M j)

/-- Linear equivalence `D ≃ₗ[K] D` representing `1 - p^(-j) φ` from `M.IsEulerRegularAt j`. -/
noncomputable def CrystallinePhiModule.IsEulerRegularAt.equiv
    {M : CrystallinePhiModule K D} {j : ℕ} (h : M.IsEulerRegularAt j) : D ≃ₗ[K] D :=
  LinearEquiv.ofLinearMap (eulerDenomEnd M j) h.unit.inv
    (LinearMap.ext (Module.End.isUnit_apply_inv_apply_of_isUnit h))
    (LinearMap.ext (Module.End.isUnit_inv_apply_apply_of_isUnit h))

@[scoped simp] theorem CrystallinePhiModule.IsEulerRegularAt.toLinearMap_equiv
    {M : CrystallinePhiModule K D} {j : ℕ} (h : M.IsEulerRegularAt j) :
    h.equiv.toLinearMap = eulerDenomEnd M j := rfl

/-- Positive-integer slope regularity: `1 - p^(-n) φ` is invertible on `D` for every `n ≥ 1`. -/
def CrystallinePhiModule.IsSlopeRegular (M : CrystallinePhiModule K D) : Prop :=
  ∀ n : ℕ, 1 ≤ n → M.IsEulerRegularAt n

/-- Coleman `p`-stabilization operator `F - p⁻¹ • (φ⁻¹ ⊗ φ_cyc)(F)` on `FormalDSeries D`. -/
noncomputable def colemanStabilize (M : CrystallinePhiModule K D) :
    FormalDSeries D →ₗ[K] FormalDSeries D :=
  LinearMap.id - (M.primeUnit⁻¹ : Kˣ).val •
    (mapSeries M.frobenius.symm.toLinearMap ∘ₗ frobeniusStretch K D M.primeNat)

/-- Frobenius pullback difference operator `φ_cyc(L) - φ(L)` on `FormalDSeries D`. -/
noncomputable def frobeniusPullbackDiff (M : CrystallinePhiModule K D) :
    FormalDSeries D →ₗ[K] FormalDSeries D :=
  frobeniusStretch K D M.primeNat - mapSeries M.frobenius.toLinearMap

/-- Specializing `colemanStabilize M F` at twist `j` applies `1 - p^(j - 1) φ⁻¹`. -/
theorem evalTwist_colemanStabilize (M : CrystallinePhiModule K D) (j : ℕ) (F : FormalDSeries D) :
    evalTwist K D j (colemanStabilize M F) = eulerNumerEnd M j (evalTwist K D j F) := by
  simp only [colemanStabilize, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
    LinearMap.coe_comp, Function.comp_apply, map_sub, map_smul, ← map_evalTwist,
    evalTwist_frobeniusStretch, M.prime_coe_eq, LinearEquiv.coe_coe, map_smul, smul_smul]
  have hp : (M.primeUnit⁻¹ : Kˣ).val * M.primeUnit.val ^ j =
      (M.primeUnit ^ ((j : ℤ) - 1) : Kˣ).val := by
    rw [sub_eq_add_neg, zpow_add, zpow_natCast, zpow_neg_one, Units.val_mul,
      Units.val_pow_eq_pow_val, mul_comm]
  rw [hp]
  rfl

/-- Specializing `frobeniusPullbackDiff M L` at twist `j` yields `p^j • (1 - p^(-j) φ)(ev_j L)`. -/
theorem evalTwist_frobeniusPullbackDiff (M : CrystallinePhiModule K D) (j : ℕ)
    (L : FormalDSeries D) :
    evalTwist K D j (frobeniusPullbackDiff M L) =
      (M.primeUnit.val ^ j) • eulerDenomEnd M j (evalTwist K D j L) := by
  simp only [frobeniusPullbackDiff, LinearMap.sub_apply, map_sub, evalTwist_frobeniusStretch,
    M.prime_coe_eq, ← map_evalTwist, eulerDenomEnd, LinearMap.id_coe, id_eq,
    LinearMap.smul_apply, smul_sub, smul_smul]
  have hp : M.primeUnit.val ^ j * (M.primeUnit⁻¹ : Kˣ).val ^ j = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [hp, one_smul]

/-- Perrin-Riou's algebraic interpolation identity for solutions of the pullback equation. -/
theorem interpolation_of_frobeniusPullback_eq (M : CrystallinePhiModule K D) (j : ℕ)
    (u_j : D ≃ₗ[K] D) (hu : u_j.toLinearMap = eulerDenomEnd M j) {L F : FormalDSeries D}
    (hLF : frobeniusPullbackDiff M L = frobeniusStretch K D M.primeNat (colemanStabilize M F)) :
    evalTwist K D j L = syntomicTwistRegulator M j u_j (evalTwist K D j F) := by
  have heval := congrArg (evalTwist K D j) hLF
  rw [evalTwist_frobeniusPullbackDiff, evalTwist_frobeniusStretch, M.prime_coe_eq,
    evalTwist_colemanStabilize, ← hu] at heval
  have hcancel : u_j (evalTwist K D j L) = eulerNumerEnd M j (evalTwist K D j F) := by
    have hmul := congrArg (fun x : D ↦ ((M.primeUnit⁻¹ : Kˣ).val ^ j) • x) heval
    simpa only [LinearEquiv.coe_coe, smul_smul, ← mul_pow, Units.inv_mul, one_pow,
      one_smul] using hmul
  exact (u_j.symm_apply_apply _).symm.trans (congrArg u_j.symm hcancel)

/-- Lower-triangular coefficient solver for `frobeniusPullbackDiff M L = R`. -/
noncomputable def solveFrobDiffCoeff (M : CrystallinePhiModule K D) (hM : M.IsSlopeRegular)
    (R : FormalDSeries D) : ℕ → D
  | 0 => 0
  | m + 1 =>
    let prev : D := ∑ d ∈ (Finset.range (m + 1)).attach,
      PowerSeries.coeff (m + 1) (Iwasawa.omegaSeries M.primeNat K 1 ^ d.1) •
        solveFrobDiffCoeff M hM R d.1
    ((M.primeUnit⁻¹ : Kˣ).val ^ (m + 1)) •
      (hM (m + 1) (Nat.succ_pos m)).equiv.symm (R.coeff (m + 1) - prev)
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp d.2

private theorem coeff_succ_frobPullback (M : CrystallinePhiModule K D) (L : FormalDSeries D)
    (m : ℕ) : (frobeniusPullbackDiff M L).coeff (m + 1) =
      (∑ d ∈ Finset.range (m + 1),
        PowerSeries.coeff (m + 1) (Iwasawa.omegaSeries M.primeNat K 1 ^ d) • L.coeff d) +
      (M.primeUnit.val ^ (m + 1)) • eulerDenomEnd M (m + 1) (L.coeff (m + 1)) := by
  change (∑ d ∈ Finset.range (m + 2),
      PowerSeries.coeff (m + 1) (Iwasawa.omegaSeries M.primeNat K 1 ^ d) • L.coeff d) -
      M.frobenius (L.coeff (m + 1)) = _
  rw [Finset.sum_range_succ, coeff_diag_omegaSeries_one_pow, M.prime_coe_eq, add_sub_assoc]
  congr 1
  simp only [eulerDenomEnd, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
    LinearEquiv.coe_coe, smul_sub, smul_smul]
  have hp : M.primeUnit.val ^ (m + 1) * (M.primeUnit⁻¹ : Kˣ).val ^ (m + 1) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [hp, one_smul]

/-- Uniqueness of augmented solutions to `frobeniusPullbackDiff M L = 0` under slope regularity. -/
theorem eq_zero_of_frobeniusPullbackDiff_eq_zero {M : CrystallinePhiModule K D}
    (hM : M.IsSlopeRegular) {L : FormalDSeries D} (h0 : L.coeff 0 = 0)
    (hL : frobeniusPullbackDiff M L = 0) : L = 0 := by
  refine FormalDSeries.ext fun n ↦ ?_
  rw [FormalDSeries.zero_coeff]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      have hstep := congrArg (fun H : FormalDSeries D ↦ H.coeff (m + 1)) hL
      rw [coeff_succ_frobPullback, FormalDSeries.zero_coeff] at hstep
      have hsum : (∑ d ∈ Finset.range (m + 1),
          PowerSeries.coeff (m + 1) (Iwasawa.omegaSeries M.primeNat K 1 ^ d) • L.coeff d) = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by rw [ih d (Finset.mem_range.mp hd), smul_zero]
      rw [hsum, zero_add] at hstep
      have hunit : eulerDenomEnd M (m + 1) (L.coeff (m + 1)) = 0 := by
        have hmul := congrArg (fun x : D ↦ ((M.primeUnit⁻¹ : Kˣ).val ^ (m + 1)) • x) hstep
        simpa only [smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul, smul_zero] using hmul
      simpa only [← CrystallinePhiModule.IsEulerRegularAt.toLinearMap_equiv
        (hM (m + 1) (Nat.succ_pos m)), LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        map_zero] using congrArg (hM (m + 1) (Nat.succ_pos m)).equiv.symm hunit

private theorem frobPullback_solve (M : CrystallinePhiModule K D) (hM : M.IsSlopeRegular)
    (F : FormalDSeries D) :
    frobeniusPullbackDiff M ⟨solveFrobDiffCoeff M hM
      (frobeniusStretch K D M.primeNat (colemanStabilize M (augmentSeries K D F)))⟩ =
      frobeniusStretch K D M.primeNat (colemanStabilize M (augmentSeries K D F)) := by
  let R := frobeniusStretch K D M.primeNat (colemanStabilize M (augmentSeries K D F))
  refine FormalDSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    change constantTerm K D (frobeniusStretch K D M.primeNat ⟨solveFrobDiffCoeff M hM R⟩) -
      M.frobenius (solveFrobDiffCoeff M hM R 0) = constantTerm K D R
    rw [constantTerm_frobeniusStretch]
    dsimp only [R]
    rw [constantTerm_frobeniusStretch]
    change solveFrobDiffCoeff M hM _ 0 - M.frobenius (solveFrobDiffCoeff M hM _ 0) =
      (augmentSeries K D F).coeff 0 - (M.primeUnit⁻¹ : Kˣ).val • M.frobenius.symm
        (constantTerm K D (frobeniusStretch K D M.primeNat (augmentSeries K D F)))
    rw [constantTerm_frobeniusStretch]
    simp only [solveFrobDiffCoeff, coeff_zero_augmentSeries, constantTerm, LinearMap.coe_mk,
      AddHom.coe_mk, map_zero, smul_zero, sub_zero]
  | succ m =>
    rw [coeff_succ_frobPullback]
    dsimp only
    have hrec : solveFrobDiffCoeff M hM R (m + 1) = ((M.primeUnit⁻¹ : Kˣ).val ^ (m + 1)) •
        (hM (m + 1) (Nat.succ_pos m)).equiv.symm (R.coeff (m + 1) -
          ∑ d ∈ Finset.range (m + 1),
            PowerSeries.coeff (m + 1) (Iwasawa.omegaSeries M.primeNat K 1 ^ d) •
              solveFrobDiffCoeff M hM R d) := by
      rw [solveFrobDiffCoeff]
      congr 3
      exact Finset.sum_attach (Finset.range (m + 1)) fun d ↦
        PowerSeries.coeff (m + 1) (Iwasawa.omegaSeries M.primeNat K 1 ^ d) •
          solveFrobDiffCoeff M hM R d
    change (∑ d ∈ Finset.range (m + 1),
        PowerSeries.coeff (m + 1) (Iwasawa.omegaSeries M.primeNat K 1 ^ d) •
          solveFrobDiffCoeff M hM R d) +
      M.primeUnit.val ^ (m + 1) • eulerDenomEnd M (m + 1) (solveFrobDiffCoeff M hM R (m + 1)) =
      R.coeff (m + 1)
    rw [hrec, map_smul, ← CrystallinePhiModule.IsEulerRegularAt.toLinearMap_equiv
      (hM (m + 1) (Nat.succ_pos m)), LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, smul_smul]
    have hp : M.primeUnit.val ^ (m + 1) * (M.primeUnit⁻¹ : Kˣ).val ^ (m + 1) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hp, one_smul, add_sub_cancel]

/-- Constructive formal Perrin-Riou big logarithm solving the Frobenius--Coleman difference
equation on `augmentSeries K D F`. -/
noncomputable def bigLogarithm (M : CrystallinePhiModule K D) (hM : M.IsSlopeRegular) :
    FormalDSeries D →ₗ[K] FormalDSeries D where
  toFun F := ⟨solveFrobDiffCoeff M hM
    (frobeniusStretch K D M.primeNat (colemanStabilize M (augmentSeries K D F)))⟩
  map_add' F G := by
    apply sub_eq_zero.mp
    refine eq_zero_of_frobeniusPullbackDiff_eq_zero hM ?_ ?_
    · simp only [FormalDSeries.sub_coeff, FormalDSeries.add_coeff, solveFrobDiffCoeff, add_zero,
        sub_self]
    · rw [map_sub, frobPullback_solve M hM (F + G), map_add (frobeniusPullbackDiff M),
        frobPullback_solve M hM F, frobPullback_solve M hM G, map_add, map_add, map_add, sub_self]
  map_smul' c F := by
    apply sub_eq_zero.mp
    refine eq_zero_of_frobeniusPullbackDiff_eq_zero hM ?_ ?_
    · simp only [FormalDSeries.sub_coeff, FormalDSeries.smul_coeff, solveFrobDiffCoeff, smul_zero,
        sub_self]
    · rw [map_sub, frobPullback_solve M hM (c • F), map_smul (frobeniusPullbackDiff M),
        frobPullback_solve M hM F, map_smul, map_smul, map_smul, RingHom.id_apply, sub_self]

theorem frobeniusPullbackDiff_bigLogarithm (M : CrystallinePhiModule K D) (hM : M.IsSlopeRegular)
    (F : FormalDSeries D) : frobeniusPullbackDiff M (bigLogarithm M hM F) =
      frobeniusStretch K D M.primeNat (colemanStabilize M (augmentSeries K D F)) :=
  frobPullback_solve M hM F

/-- **Perrin-Riou--Kato Twist Specialization Theorem**: for every `j ≥ 1`, specializing
`bigLogarithm M hM F` at twist `j` applies `(1 - p^(-j) φ)⁻¹ (1 - p^(j - 1) φ⁻¹)`. -/
theorem evalTwist_bigLogarithm (M : CrystallinePhiModule K D) (hM : M.IsSlopeRegular) {j : ℕ}
    (hj : 1 ≤ j) (u_j : D ≃ₗ[K] D) (hu : u_j.toLinearMap = eulerDenomEnd M j)
    (F : FormalDSeries D) :
    evalTwist K D j (bigLogarithm M hM F) = syntomicTwistRegulator M j u_j (evalTwist K D j F) := by
  rw [interpolation_of_frobeniusPullback_eq M j u_j hu (frobeniusPullbackDiff_bigLogarithm M hM F),
    evalTwist_augmentSeries_of_pos hj]

/-- Characteristic-zero Taylor divided-power recovery formula in `F_K⟦X⟧`. -/
theorem taylorCoeff_eq_inv_factorial_iterate_derivative {F_K : Type*} [Field F_K] [CharZero F_K]
    (G : F_K⟦X⟧) (j : ℕ) : PowerSeries.coeff (j - 1) G =
      (((j - 1).factorial : F_K)⁻¹) *
        PowerSeries.constantCoeff ((PowerSeries.derivative)^[j - 1] G) := by
  rw [PowerSeries.constantCoeff_iterate_derivative, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))), one_mul]

/-- **Perrin-Riou--Kato Critical Regulator Interpolation Theorem** (Perrin-Riou 1994, Kato 2004,
Theorem 16.4) across critical Tate twists `1 ≤ j` and `j + 1 ≤ k`. -/
theorem criticalRegulator_bigLogarithm_eq {F_K V : Type*} [Field F_K] [CharZero F_K]
    [AddCommGroup V] [Module F_K V] (M : CrystallinePhiModule F_K V) (hM : M.IsSlopeRegular)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k) (u_j : V ≃ₗ[F_K] V)
    (hu : u_j.toLinearMap = eulerDenomEnd M j) (F : FormalDSeries V) :
    (((j - 1).factorial : F_K)⁻¹) • evalTwist F_K V j (bigLogarithm M hM F) =
      criticalRegulator M j u_j (evalTwist F_K V j F) ∧
    ((j - 1).factorial : F_K) • criticalRegulator M j u_j (evalTwist F_K V j F) =
      evalTwist F_K V j (bigLogarithm M hM F) ∧
    criticalRegulator M j u_j (evalTwist F_K V j F) = (((j - 1).factorial : F_K)⁻¹) •
      syntomicTwistRegulator M j u_j (evalTwist F_K V (j - 1) (tateDiffOp F_K V F)) ∧
    evalTwist F_K V (k - j) (augmentSeries F_K V F) = evalTwist F_K V (k - j) F := by
  refine ⟨?_, ?_, ?_, evalTwist_augmentSeries_of_pos (by omega) F⟩
  · rw [evalTwist_bigLogarithm M hM hj u_j hu F]
    rfl
  · rw [evalTwist_bigLogarithm M hM hj u_j hu F, criticalRegulator, LinearMap.smul_apply,
      smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))), one_smul]
  · have hshift : evalTwist F_K V j F = evalTwist F_K V (j - 1) (tateDiffOp F_K V F) := by
      nth_rw 1 [← Nat.sub_add_cancel hj]
      rw [evalTwist_add (j - 1) 1 F, Function.iterate_one]
    rw [hshift]
    rfl
end PerrinRiouInterpolation

/-- Canonical finite-layer tower quotient `K`-algebra homomorphism (`m ≤ n`). -/
noncomputable def finiteLayerTowerAlgHom (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    {m n : ℕ} (hmn : m ≤ n) : (K[X] ⧸ Ideal.span {Iwasawa.omegaPoly p K n}) →ₐ[K]
      (K[X] ⧸ Ideal.span {Iwasawa.omegaPoly p K m}) :=
  Ideal.Quotient.liftₐ (Ideal.span {Iwasawa.omegaPoly p K n})
    (Ideal.Quotient.mkₐ K (Ideal.span {Iwasawa.omegaPoly p K m}))
    (fun P hP ↦ by
      change Ideal.Quotient.mk (Ideal.span {Iwasawa.omegaPoly p K m}) P = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.span_singleton_le_span_singleton.mpr (Iwasawa.omegaPoly_dvd_omegaPoly p K hmn) hP)

/-- Relative norm `K`-linear transition map (`m ≤ n`) induced by `Iwasawa.nuPoly p K m n`. -/
noncomputable def finiteLayerNormMap (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    {m n : ℕ} (hmn : m ≤ n) : (K[X] ⧸ Ideal.span {Iwasawa.omegaPoly p K m}) →ₗ[K]
      (K[X] ⧸ Ideal.span {Iwasawa.omegaPoly p K n}) :=
  ((Ideal.span {Iwasawa.omegaPoly p K m}).liftQ
    ((Ideal.span {Iwasawa.omegaPoly p K n}).mkQ ∘ₗ LinearMap.mulLeft K[X] (Iwasawa.nuPoly p K m n))
    (fun P hP ↦ by
      rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      rw [Ideal.mem_span_singleton] at hP
      obtain ⟨Q, rfl⟩ := hP
      refine ⟨Q, ?_⟩
      change Iwasawa.nuPoly p K m n * (Iwasawa.omegaPoly p K m * Q) = _
      rw [← mul_assoc, Iwasawa.nuPoly_mul_omegaPoly p K hmn])).restrictScalars K

@[scoped simp] theorem finiteLayerNormMap_mk (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    {m n : ℕ} (hmn : m ≤ n) (P : K[X]) :
    finiteLayerNormMap p K hmn (Ideal.Quotient.mk (Ideal.span {Iwasawa.omegaPoly p K m}) P) =
      Ideal.Quotient.mk (Ideal.span {Iwasawa.omegaPoly p K n}) (Iwasawa.nuPoly p K m n * P) := rfl

@[scoped simp] theorem finiteLayerNormMap_self (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    (n : ℕ) : finiteLayerNormMap p K (le_rfl : n ≤ n) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [finiteLayerNormMap_mk, Iwasawa.nuPoly_self, one_mul, LinearMap.id_apply]

theorem finiteLayerNormMap_comp (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    finiteLayerNormMap p K hmn ∘ₗ finiteLayerNormMap p K hkm =
      finiteLayerNormMap p K (hkm.trans hmn) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.coe_comp, Function.comp_apply, finiteLayerNormMap_mk, finiteLayerNormMap_mk,
    finiteLayerNormMap_mk, ← mul_assoc, mul_comm (Iwasawa.nuPoly p K m n),
    Iwasawa.nuPoly_mul_nuPoly p K hkm hmn]

theorem scalarFrobeniusStretch_omegaSeries (K : Type*) [CommRing K] (p n : ℕ) :
    scalarFrobeniusStretch K p (Iwasawa.omegaSeries p K n) = Iwasawa.omegaSeries p K (n + 1) := by
  rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one,
    map_sub, map_one, scalarFrobeniusStretch_one_add_X_pow, pow_succ']

theorem scalarFrobeniusStretch_nuSeries (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    {m n : ℕ} (hmn : m ≤ n) : scalarFrobeniusStretch K p (Iwasawa.nuSeries p K m n) =
      Iwasawa.nuSeries p K (m + 1) (n + 1) := by
  rw [Iwasawa.nuSeries_eq_sum_one_add_X_pow p K hmn,
    Iwasawa.nuSeries_eq_sum_one_add_X_pow p K (Nat.succ_le_succ hmn),
    Nat.succ_sub_succ_eq_sub, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [scalarFrobeniusStretch_one_add_X_pow, ← mul_assoc, mul_comm p i, mul_assoc, ← pow_succ']

section FiniteLayerOmegaNuProjections
variable {K L D : Type*} [CommRing K] [CommRing L] [Algebra K L] [AddCommGroup D] [Module K D]

/-- Finite-layer cyclotomic-shift evaluation `P(X) ↦ P(ζ - 1)` of `P ∈ K[X]` in `L`. -/
noncomputable def evalAtCyclotomicShift (P : K[X]) (ζ : L) : L :=
  Polynomial.aeval (ζ - 1) P

@[scoped simp] theorem evalAtCyclotomicShift_one_add_X_pow (a : ℕ) (ζ : L) :
    evalAtCyclotomicShift ((1 + Polynomial.X : K[X]) ^ a) ζ = ζ ^ a := by
  simp only [evalAtCyclotomicShift, map_pow, map_add, map_one, Polynomial.aeval_X, add_sub_cancel]

theorem evalAtCyclotomicShift_omegaPoly_eq_zero (p n : ℕ) {ζ : L} (hζ : ζ ^ p ^ n = 1) :
    evalAtCyclotomicShift (Iwasawa.omegaPoly p K n) ζ = 0 := by
  rw [evalAtCyclotomicShift, Iwasawa.omegaPoly_def, map_sub, map_pow, map_add, map_one,
    Polynomial.aeval_X, add_sub_cancel, hζ, sub_self]

theorem evalAtCyclotomicShift_eq_of_omegaPoly_dvd_sub (p n : ℕ) {P Q : K[X]}
    (hdvd : Iwasawa.omegaPoly p K n ∣ P - Q) {ζ : L} (hζ : ζ ^ p ^ n = 1) :
    evalAtCyclotomicShift P ζ = evalAtCyclotomicShift Q ζ := by
  obtain ⟨R, hR⟩ := hdvd
  refine sub_eq_zero.mp ?_
  rw [evalAtCyclotomicShift, evalAtCyclotomicShift, ← map_sub, hR, map_mul,
    ← evalAtCyclotomicShift, evalAtCyclotomicShift_omegaPoly_eq_zero p n hζ, zero_mul]

/-- Finite-layer `K`-algebra evaluation `(K[X] ⧸ (ω_{p, n})) →ₐ[K] L` at `ζ` (`ζ ^ p^n = 1`). -/
noncomputable def finiteLayerEvalAlgHom (p n : ℕ) (ζ : L) (hζ : ζ ^ p ^ n = 1) :
    (K[X] ⧸ Ideal.span {Iwasawa.omegaPoly p K n}) →ₐ[K] L :=
  Ideal.Quotient.liftₐ (Ideal.span {Iwasawa.omegaPoly p K n}) (Polynomial.aeval (ζ - 1))
    (fun P hP ↦ by
      rw [Ideal.mem_span_singleton] at hP
      obtain ⟨Q, rfl⟩ := hP
      rw [map_mul, ← evalAtCyclotomicShift, evalAtCyclotomicShift_omegaPoly_eq_zero p n hζ,
        zero_mul])

@[scoped simp] theorem finiteLayerEvalAlgHom_mk (p n : ℕ) (ζ : L) (hζ : ζ ^ p ^ n = 1) (P : K[X]) :
    finiteLayerEvalAlgHom p n ζ hζ
      (Ideal.Quotient.mk (Ideal.span {Iwasawa.omegaPoly p K n}) P) =
      evalAtCyclotomicShift P ζ := rfl

theorem finiteLayerEvalAlgHom_comp_tower (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n)
    (ζ : L) (hζ : ζ ^ p ^ m = 1) :
    (finiteLayerEvalAlgHom p m ζ hζ).comp (finiteLayerTowerAlgHom p K hmn) =
      finiteLayerEvalAlgHom p n ζ
        (by rw [← Nat.add_sub_of_le hmn, pow_add, pow_mul, hζ, one_pow]) := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- At any `p^m`-th root of unity `ζ`, `Iwasawa.nuPoly p K m n` (`m ≤ n`) evaluates to
`p^(n - m)`. -/
theorem evalAtCyclotomicShift_nuPoly_of_pow_eq_one (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (hmn : m ≤ n) {ζ : L} (hζ : ζ ^ p ^ m = 1) :
    evalAtCyclotomicShift (Iwasawa.nuPoly p K m n) ζ = (p : L) ^ (n - m) := by
  rw [evalAtCyclotomicShift, Iwasawa.nuPoly_eq_sum_one_add_X_pow p K hmn, map_sum]
  have hterm : ∀ i ∈ Finset.range (p ^ (n - m)),
      Polynomial.aeval (ζ - 1) ((1 + Polynomial.X : K[X]) ^ (i * p ^ m)) = (1 : L) := fun i _ ↦ by
    rw [map_pow, map_add, map_one, Polynomial.aeval_X, add_sub_cancel, mul_comm, pow_mul, hζ,
      one_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one, Nat.cast_pow]

/-- Over an integral domain `L`, at `ζ` with `ζ ^ p^n = 1` and `ζ ^ p^m ≠ 1`, `nuPoly` evaluates
to `0`. -/
theorem evalAtCyclotomicShift_nuPoly_eq_zero_of_ne_one (p : ℕ) [Fact p.Prime] [IsDomain L]
    {m n : ℕ} (hmn : m ≤ n) {ζ : L} (hζn : ζ ^ p ^ n = 1) (hζm : ζ ^ p ^ m ≠ 1) :
    evalAtCyclotomicShift (Iwasawa.nuPoly p K m n) ζ = 0 := by
  have hfac := congrArg (fun P : K[X] ↦ evalAtCyclotomicShift P ζ)
    (Iwasawa.nuPoly_mul_omegaPoly p K hmn)
  rw [evalAtCyclotomicShift, map_mul, ← evalAtCyclotomicShift,
    evalAtCyclotomicShift_omegaPoly_eq_zero p n hζn, Iwasawa.omegaPoly_def, map_sub, map_pow,
    map_add, map_one, Polynomial.aeval_X, add_sub_cancel] at hfac
  exact (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hζm)

theorem evalTwist_omegaSeries_pureSeries (p n : ℕ) {j : ℕ} (hj : 1 ≤ j) (v : D) :
    evalTwist K D j (pureSeries K D (Iwasawa.omegaSeries p K n) v) = (((p : K) ^ n) ^ j) • v := by
  have h1 : evalTwist K D j (pureSeries K D 1 v) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, evalTwist_add m 1, Function.iterate_one, tateDiffOp_pureSeries,
      scalarTateDiff_one, map_zero, LinearMap.zero_apply, map_zero]
  rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, map_sub, LinearMap.sub_apply, map_sub, h1,
    sub_zero]
  change evalTwist K D j (groupLikeDSeries K D (p ^ n) v) = _
  rw [evalTwist_groupLikeDSeries, Nat.cast_pow]

end FiniteLayerOmegaNuProjections

/-- Rank-`1` crystalline `φ`-module `K(α)` over `K`, with `φ(x) = α * x`. -/
def rankOnePhiModule (K : Type*) [CommRing K] (p : ℕ) (pUnit : Kˣ)
    (hp : (p : K) = pUnit.val) (α : Kˣ) : CrystallinePhiModule K K where
  frobenius :=
    { toFun := fun x ↦ α.val * x, invFun := fun x ↦ (α⁻¹ : Kˣ).val * x
      left_inv := fun x ↦ by
        change (α⁻¹ : Kˣ).val * (α.val * x) = x
        rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun x ↦ by
        change α.val * ((α⁻¹ : Kˣ).val * x) = x
        rw [← mul_assoc, Units.mul_inv, one_mul]
      map_add' := fun x y ↦ mul_add α.val x y
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        ring }
  primeNat := p
  primeUnit := pUnit
  prime_coe_eq := hp

/-- Over a field `K`, `rankOnePhiModule K p pUnit hp α` is Euler-regular when `1 - p^(-j) α ≠ 0`. -/
theorem isEulerRegularAt_rankOnePhiModule {K : Type*} [Field K] {p : ℕ} {pUnit : Kˣ}
    {hp : (p : K) = pUnit.val} {α : Kˣ} {j : ℕ}
    (hne : 1 - ((pUnit⁻¹ : Kˣ).val ^ j) * α.val ≠ 0) :
    (rankOnePhiModule K p pUnit hp α).IsEulerRegularAt j := by
  let c : K := 1 - ((pUnit⁻¹ : Kˣ).val ^ j) * α.val
  have hend : eulerDenomEnd (rankOnePhiModule K p pUnit hp α) j = c • LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    change x - ((pUnit⁻¹ : Kˣ).val ^ j) * (α.val * x) = c * x
    dsimp only [c]
    ring
  refine ⟨⟨c • LinearMap.id, c⁻¹ • LinearMap.id, LinearMap.ext fun x ↦ ?_,
    LinearMap.ext fun x ↦ ?_⟩, hend.symm⟩
  · change c * (c⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · change c⁻¹ * (c * x) = x
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Closed-form scalar formula for `criticalRegulator` on any rank-`1` crystalline module `K(α)`. -/
theorem criticalRegulator_rankOnePhiModule_apply {K : Type*} [Field K] {p : ℕ} {pUnit : Kˣ}
    {hp : (p : K) = pUnit.val} {α : Kˣ} {j : ℕ}
    (hreg : (rankOnePhiModule K p pUnit hp α).IsEulerRegularAt j) (x : K) :
    criticalRegulator (rankOnePhiModule K p pUnit hp α) j hreg.equiv x =
      (((j - 1).factorial : K)⁻¹ * (1 - ((pUnit⁻¹ : Kˣ).val ^ j) * α.val)⁻¹ *
        (1 - (pUnit ^ ((j : ℤ) - 1) : Kˣ).val * (α⁻¹ : Kˣ).val)) * x := by
  let c : K := 1 - ((pUnit⁻¹ : Kˣ).val ^ j) * α.val
  have hc_app : ∀ y : K, hreg.equiv y = c * y := fun y ↦ by
    change y - ((pUnit⁻¹ : Kˣ).val ^ j) * (α.val * y) = c * y
    dsimp only [c]
    ring
  have hc_ne : c ≠ 0 := fun hc0 ↦
    one_ne_zero (hreg.equiv.injective (by rw [hc_app 1, hc_app 0, hc0, zero_mul, zero_mul]))
  have hnum : eulerNumerEnd (rankOnePhiModule K p pUnit hp α) j x =
      (1 - (pUnit ^ ((j : ℤ) - 1) : Kˣ).val * (α⁻¹ : Kˣ).val) * x := by
    change x - (pUnit ^ ((j : ℤ) - 1) : Kˣ).val * ((α⁻¹ : Kˣ).val * x) = _
    ring
  have hsymm : hreg.equiv.symm (eulerNumerEnd (rankOnePhiModule K p pUnit hp α) j x) =
      c⁻¹ * ((1 - (pUnit ^ ((j : ℤ) - 1) : Kˣ).val * (α⁻¹ : Kˣ).val) * x) :=
    hreg.equiv.injective (by
      rw [hreg.equiv.apply_symm_apply, hc_app, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul, hnum])
  rw [criticalRegulator, LinearMap.smul_apply, syntomicTwistRegulator, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, hsymm, smul_eq_mul]
  ring

/-- **Producer #1a**: Rank-`1` cyclotomic crystalline module over `ℚ` at `p = 5` with `φ = id`. -/
def ratCyclotomicFiveTrivial : CrystallinePhiModule ℚ ℚ :=
  rankOnePhiModule ℚ 5 (Units.mk0 5 (by norm_num)) rfl 1

theorem isSlopeRegular_ratCyclotomicFiveTrivial :
    ratCyclotomicFiveTrivial.IsSlopeRegular := fun n hn ↦ by
  refine isEulerRegularAt_rankOnePhiModule ?_
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one, mul_one, inv_pow]
  have h5pos : (5 : ℚ) ≤ (5 : ℚ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 5) hn
  have hinv : ((5 : ℚ) ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

/-- At `p = 5, φ = id`, `Reg_1 = 0` whereas `Reg_2 = -25 / 6 ≠ 0`. -/
theorem ratCyclotomicFiveTrivial_regulators :
    criticalRegulator ratCyclotomicFiveTrivial 1
      (isSlopeRegular_ratCyclotomicFiveTrivial 1 le_rfl).equiv 1 = 0 ∧
    criticalRegulator ratCyclotomicFiveTrivial 2
      (isSlopeRegular_ratCyclotomicFiveTrivial 2 (by decide)).equiv 1 = -25 / 6 ∧
    evalTwist ℚ ℚ 2 (bigLogarithm ratCyclotomicFiveTrivial isSlopeRegular_ratCyclotomicFiveTrivial
      (groupLikeDSeries ℚ ℚ 1 1)) = -25 / 6 := by
  have h1 : criticalRegulator ratCyclotomicFiveTrivial 1
      (isSlopeRegular_ratCyclotomicFiveTrivial 1 le_rfl).equiv 1 = 0 :=
    (criticalRegulator_rankOnePhiModule_apply
      (isSlopeRegular_ratCyclotomicFiveTrivial 1 le_rfl) 1).trans (by
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one, inv_one,
        Units.val_zpow_eq_zpow_val]
      norm_num)
  have h2 : criticalRegulator ratCyclotomicFiveTrivial 2
      (isSlopeRegular_ratCyclotomicFiveTrivial 2 (by decide)).equiv 1 = -25 / 6 :=
    (criticalRegulator_rankOnePhiModule_apply
      (isSlopeRegular_ratCyclotomicFiveTrivial 2 (by decide)) 1).trans (by
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one, inv_one,
        Units.val_zpow_eq_zpow_val]
      norm_num)
  refine ⟨h1, h2, ?_⟩
  rw [evalTwist_bigLogarithm ratCyclotomicFiveTrivial isSlopeRegular_ratCyclotomicFiveTrivial
    (by decide : 1 ≤ 2) (isSlopeRegular_ratCyclotomicFiveTrivial 2 (by decide)).equiv rfl _,
    evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul]
  have hf2 : (((2 - 1).factorial : ℚ)⁻¹) = 1 := by norm_num
  have h2' := h2
  rw [criticalRegulator, LinearMap.smul_apply, hf2, one_smul] at h2'
  exact h2'

/-- **Producer #1b**: Rank-`1` crystalline module over `ℚ` at `p = 5` with `φ = 2 • id`. -/
def ratCrystallineFiveDoubling : CrystallinePhiModule ℚ ℚ :=
  rankOnePhiModule ℚ 5 (Units.mk0 5 (by norm_num)) rfl (Units.mk0 2 (by norm_num))

theorem isSlopeRegular_ratCrystallineFiveDoubling :
    ratCrystallineFiveDoubling.IsSlopeRegular := fun n hn ↦ by
  refine isEulerRegularAt_rankOnePhiModule ?_
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]
  have h5pos : (5 : ℚ) ≤ (5 : ℚ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 5) hn
  have hinv : ((5 : ℚ) ^ n)⁻¹ * 2 < 1 := by
    rw [mul_comm, ← div_eq_mul_inv, div_lt_one (by linarith)]
    linarith
  linarith

/-- For `p = 5, φ = 2 • id`, `Reg_1 = 5 / 6 ≠ 0` and `Reg_2 = -75 / 46 ≠ 0`. -/
theorem ratCrystallineFiveDoubling_regulators :
    criticalRegulator ratCrystallineFiveDoubling 1
      (isSlopeRegular_ratCrystallineFiveDoubling 1 le_rfl).equiv 1 = 5 / 6 ∧
    evalTwist ℚ ℚ 1 (bigLogarithm ratCrystallineFiveDoubling
      isSlopeRegular_ratCrystallineFiveDoubling (groupLikeDSeries ℚ ℚ 1 1)) = 5 / 6 ∧
    criticalRegulator ratCrystallineFiveDoubling 2
      (isSlopeRegular_ratCrystallineFiveDoubling 2 (by decide)).equiv 1 = -75 / 46 := by
  have h1 : criticalRegulator ratCrystallineFiveDoubling 1
      (isSlopeRegular_ratCrystallineFiveDoubling 1 le_rfl).equiv 1 = 5 / 6 :=
    (criticalRegulator_rankOnePhiModule_apply
      (isSlopeRegular_ratCrystallineFiveDoubling 1 le_rfl) 1).trans (by
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_zpow_eq_zpow_val]
      norm_num)
  have h2 : criticalRegulator ratCrystallineFiveDoubling 2
      (isSlopeRegular_ratCrystallineFiveDoubling 2 (by decide)).equiv 1 = -75 / 46 :=
    (criticalRegulator_rankOnePhiModule_apply
      (isSlopeRegular_ratCrystallineFiveDoubling 2 (by decide)) 1).trans (by
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_zpow_eq_zpow_val]
      norm_num)
  refine ⟨h1, ?_, h2⟩
  rw [evalTwist_bigLogarithm ratCrystallineFiveDoubling isSlopeRegular_ratCrystallineFiveDoubling
    le_rfl (isSlopeRegular_ratCrystallineFiveDoubling 1 le_rfl).equiv rfl _,
    evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul]
  have hf1 : (((1 - 1).factorial : ℚ)⁻¹) = 1 := by norm_num
  have h1' := h1
  rw [criticalRegulator, LinearMap.smul_apply, hf1, one_smul] at h1'
  exact h1'

/-- **Producer #2**: Rank-`2` (`deg = 2`) weight-`4` (`k = 4`) supersingular CM crystalline
newform module on `ℚ × ℚ` at `p = 3`, with `φ(x, y) = (-27 * y, x)` (`φ² + 27 id = 0`). -/
def ratWeightFourCMThree : CrystallinePhiModule ℚ (ℚ × ℚ) where
  frobenius :=
    { toFun := fun p ↦ (-27 * p.2, p.1), invFun := fun p ↦ (p.2, -(27 : ℚ)⁻¹ * p.1)
      left_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (by
        change -(27 : ℚ)⁻¹ * (-27 * y) = y
        ring)
      right_inv := fun ⟨x, _⟩ ↦ Prod.ext (by
        change -27 * (-(27 : ℚ)⁻¹ * x) = x
        ring) rfl
      map_add' := fun ⟨_, y₁⟩ ⟨_, y₂⟩ ↦ Prod.ext (by
        change -27 * (y₁ + y₂) = -27 * y₁ + -27 * y₂
        ring) rfl
      map_smul' := fun c ⟨_, y⟩ ↦ Prod.ext (by
        change -27 * (c * y) = c * (-27 * y)
        ring) rfl }
  primeNat := 3
  primeUnit := Units.mk0 3 (by norm_num)
  prime_coe_eq := rfl

private theorem eulerDenom_cm_apply (j : ℕ) (x y : ℚ) :
    eulerDenomEnd ratWeightFourCMThree j (x, y) =
      (x + 27 * ((3 : ℚ)⁻¹ ^ j) * y, y - ((3 : ℚ)⁻¹ ^ j) * x) :=
  Prod.ext (by
    change x - ((3 : ℚ)⁻¹ ^ j) * (-27 * y) = _
    ring) rfl

private theorem eulerNumer_cm_apply (j : ℕ) (x y : ℚ) :
    eulerNumerEnd ratWeightFourCMThree j (x, y) =
      (x - ((3 : ℚ) ^ ((j : ℤ) - 1)) * y, y + (27 : ℚ)⁻¹ * ((3 : ℚ) ^ ((j : ℤ) - 1)) * x) := by
  have hu : (ratWeightFourCMThree.primeUnit ^ ((j : ℤ) - 1) : ℚˣ).val =
      (3 : ℚ) ^ ((j : ℤ) - 1) := by
    simp only [ratWeightFourCMThree, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  refine Prod.ext ?_ ?_
  · change x - (ratWeightFourCMThree.primeUnit ^ ((j : ℤ) - 1) : ℚˣ).val * y = _
    rw [hu]
  · change y - (ratWeightFourCMThree.primeUnit ^ ((j : ℤ) - 1) : ℚˣ).val * (-(27 : ℚ)⁻¹ * x) = _
    rw [hu]
    ring

/-- Supersingular weight-`4` CM relation `φ² + 27 • id = 0` and irreducibility over `ℚ`. -/
theorem ratWeightFourCMThree_quadratic_and_irreducible :
    (∀ v : ℚ × ℚ,
      ratWeightFourCMThree.frobenius (ratWeightFourCMThree.frobenius v) + (27 : ℚ) • v = 0) ∧
    (∀ (v : ℚ × ℚ) (c : ℚ), v ≠ 0 → ratWeightFourCMThree.frobenius v ≠ c • v) := by
  have hf : ∀ x y : ℚ, ratWeightFourCMThree.frobenius (x, y) = (-27 * y, x) := fun _ _ ↦ rfl
  refine ⟨fun ⟨x, y⟩ ↦ ?_, fun ⟨x, y⟩ c hv heig ↦ ?_⟩
  · rw [hf, hf]
    exact Prod.ext (by
      change -27 * x + 27 * x = 0
      ring) (by
      change -27 * y + 27 * y = 0
      ring)
  · rw [hf] at heig
    have h1 : -27 * y = c * x := congrArg Prod.fst heig
    have h2 : x = c * y := congrArg Prod.snd heig
    have hy0 : y = 0 := by
      by_contra hyne
      have hsub : -27 * y = c ^ 2 * y := by
        rw [h1, h2]
        ring
      have hsq : c ^ 2 = -27 := (mul_left_inj' hyne).mp hsub.symm
      have hnonneg : (0 : ℚ) ≤ c ^ 2 := sq_nonneg c
      linarith
    have hx0 : x = 0 := by rw [h2, hy0, mul_zero]
    exact hv (Prod.ext hx0 hy0)

theorem isSlopeRegular_ratWeightFourCMThree : ratWeightFourCMThree.IsSlopeRegular := fun n _ ↦ by
  let r : ℚ := (3 : ℚ)⁻¹ ^ n
  let d : ℚ := 1 + 27 * r ^ 2
  have hd : d ≠ 0 := by
    have hsq : (0 : ℚ) ≤ r ^ 2 := sq_nonneg r
    dsimp only [d]
    linarith
  let invEnd : Module.End ℚ (ℚ × ℚ) :=
    d⁻¹ • (LinearMap.id + r • ratWeightFourCMThree.frobenius.toLinearMap)
  have hinv_app : ∀ x y : ℚ, invEnd (x, y) = (d⁻¹ * (x - 27 * r * y), d⁻¹ * (y + r * x)) :=
    fun x y ↦ Prod.ext (by
      change d⁻¹ * (x + r * (-27 * y)) = _
      ring) rfl
  have h1 : d⁻¹ * d = 1 := inv_mul_cancel₀ hd
  refine ⟨⟨eulerDenomEnd ratWeightFourCMThree n, invEnd, LinearMap.ext fun ⟨x, y⟩ ↦ ?_,
    LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩, rfl⟩
  · rw [mul_apply_eq_comp, hinv_app, eulerDenom_cm_apply, one_apply_eq_self]
    refine Prod.ext ?_ ?_
    · dsimp only [d, r] at h1 ⊢
      linear_combination x * h1
    · dsimp only [d, r] at h1 ⊢
      linear_combination y * h1
  · rw [mul_apply_eq_comp, eulerDenom_cm_apply, hinv_app, one_apply_eq_self]
    refine Prod.ext ?_ ?_
    · dsimp only [d, r] at h1 ⊢
      linear_combination x * h1
    · dsimp only [d, r] at h1 ⊢
      linear_combination y * h1

/-- Explicit non-zero `2 × 2` critical regulators for `ratWeightFourCMThree` at `j = 1, 2, 3`. -/
theorem criticalRegulator_ratWeightFourCMThree_all_critical (x y : ℚ) :
    criticalRegulator ratWeightFourCMThree 1
      (isSlopeRegular_ratWeightFourCMThree 1 le_rfl).equiv (x, y) =
      (1 / 6 * x - 5 / 2 * y, 5 / 54 * x + 1 / 6 * y) ∧
    criticalRegulator ratWeightFourCMThree 2
      (isSlopeRegular_ratWeightFourCMThree 2 (by decide)).equiv (x, y) =
      (1 / 2 * x - 9 / 2 * y, 1 / 6 * x + 1 / 2 * y) ∧
    criticalRegulator ratWeightFourCMThree 3
      (isSlopeRegular_ratWeightFourCMThree 3 (by decide)).equiv (x, y) =
      (9 / 28 * x - 135 / 28 * y, 5 / 28 * x + 9 / 28 * y) := by
  have hcheck : ∀ (j : ℕ) (hj : 1 ≤ j) (p : ℚ × ℚ),
      eulerDenomEnd ratWeightFourCMThree j p = eulerNumerEnd ratWeightFourCMThree j (x, y) →
      syntomicTwistRegulator ratWeightFourCMThree j
        (isSlopeRegular_ratWeightFourCMThree j hj).equiv (x, y) = p := fun j hj p hp ↦ by
    let u := (isSlopeRegular_ratWeightFourCMThree j hj).equiv
    have hu : u p = eulerNumerEnd ratWeightFourCMThree j (x, y) := hp
    change u.symm (eulerNumerEnd ratWeightFourCMThree j (x, y)) = p
    rw [← hu, u.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hcheck 1 le_rfl (1 / 6 * x - 5 / 2 * y, 5 / 54 * x + 1 / 6 * y) (by
      rw [eulerDenom_cm_apply, eulerNumer_cm_apply]
      exact Prod.ext (by
        norm_num
        ring) (by
        norm_num
        ring))
    have hf1 : (((1 - 1).factorial : ℚ)⁻¹) = 1 := by norm_num
    rw [criticalRegulator, LinearMap.smul_apply, hf1, one_smul, h1]
  · have h2 := hcheck 2 (by decide) (1 / 2 * x - 9 / 2 * y, 1 / 6 * x + 1 / 2 * y) (by
      rw [eulerDenom_cm_apply, eulerNumer_cm_apply]
      exact Prod.ext (by
        norm_num
        ring) (by
        norm_num
        ring))
    have hf2 : (((2 - 1).factorial : ℚ)⁻¹) = 1 := by norm_num
    rw [criticalRegulator, LinearMap.smul_apply, hf2, one_smul, h2]
  · have h3 := hcheck 3 (by decide) (9 / 14 * x - 135 / 14 * y, 5 / 14 * x + 9 / 14 * y) (by
      rw [eulerDenom_cm_apply, eulerNumer_cm_apply]
      exact Prod.ext (by
        norm_num
        ring) (by
        norm_num
        ring))
    have hf3 : (((3 - 1).factorial : ℚ)⁻¹) = (2 : ℚ)⁻¹ := by norm_num
    rw [criticalRegulator, LinearMap.smul_apply, hf3, h3]
    exact Prod.ext (by
      change (2 : ℚ)⁻¹ * (9 / 14 * x - 135 / 14 * y) = _
      ring) (by
      change (2 : ℚ)⁻¹ * (5 / 14 * x + 9 / 14 * y) = _
      ring)

/-- Big-logarithm critical specialization values on `(1 + X) ⊗ (1, 0)` at `j = 1, 2, 3`. -/
theorem bigLogarithm_ratWeightFourCMThree_critical_values :
    (((1 - 1).factorial : ℚ)⁻¹) • evalTwist ℚ (ℚ × ℚ) 1
      (bigLogarithm ratWeightFourCMThree isSlopeRegular_ratWeightFourCMThree
        (groupLikeDSeries ℚ (ℚ × ℚ) 1 (1, 0))) = (1 / 6, 5 / 54) ∧
    (((2 - 1).factorial : ℚ)⁻¹) • evalTwist ℚ (ℚ × ℚ) 2
      (bigLogarithm ratWeightFourCMThree isSlopeRegular_ratWeightFourCMThree
        (groupLikeDSeries ℚ (ℚ × ℚ) 1 (1, 0))) = (1 / 2, 1 / 6) ∧
    (((3 - 1).factorial : ℚ)⁻¹) • evalTwist ℚ (ℚ × ℚ) 3
      (bigLogarithm ratWeightFourCMThree isSlopeRegular_ratWeightFourCMThree
        (groupLikeDSeries ℚ (ℚ × ℚ) 1 (1, 0))) = (9 / 28, 5 / 28) := by
  obtain ⟨hc1, hc2, hc3⟩ := criticalRegulator_ratWeightFourCMThree_all_critical 1 0
  refine ⟨?_, ?_, ?_⟩
  · rw [(criticalRegulator_bigLogarithm_eq ratWeightFourCMThree
      isSlopeRegular_ratWeightFourCMThree (k := 4) le_rfl (by decide)
      (isSlopeRegular_ratWeightFourCMThree 1 le_rfl).equiv rfl _).1,
      evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul, hc1]
    norm_num
  · rw [(criticalRegulator_bigLogarithm_eq ratWeightFourCMThree
      isSlopeRegular_ratWeightFourCMThree (k := 4) (by decide) (by decide)
      (isSlopeRegular_ratWeightFourCMThree 2 (by decide)).equiv rfl _).1,
      evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul, hc2]
    norm_num
  · rw [(criticalRegulator_bigLogarithm_eq ratWeightFourCMThree
      isSlopeRegular_ratWeightFourCMThree (k := 4) (by decide) le_rfl
      (isSlopeRegular_ratWeightFourCMThree 3 (by decide)).equiv rfl _).1,
      evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul, hc3]
    norm_num

/-- **Sharpness #1a (Trivial Zero)**: `φ v = p^(j - 1) • v` annihilates `eulerNumerEnd`. -/
theorem syntomicTwistRegulator_eq_zero_of_eigenvalue {K D : Type*} [CommRing K] [AddCommGroup D]
    [Module K D] (M : CrystallinePhiModule K D) (j : ℕ) (u_j : D ≃ₗ[K] D) {v : D}
    (hv : M.frobenius v = (M.primeUnit ^ ((j : ℤ) - 1) : Kˣ).val • v) :
    eulerNumerEnd M j v = 0 ∧ syntomicTwistRegulator M j u_j v = 0 := by
  have hsymm : M.frobenius.symm v = ((M.primeUnit ^ ((j : ℤ) - 1))⁻¹ : Kˣ).val • v :=
    M.frobenius.injective (by
      rw [M.frobenius.apply_symm_apply, map_smul, hv, smul_smul, Units.inv_mul, one_smul])
  have hnum : eulerNumerEnd M j v = 0 := by
    simp only [eulerNumerEnd, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
      LinearEquiv.coe_coe, hsymm, smul_smul, Units.mul_inv, one_smul, sub_self]
  refine ⟨hnum, ?_⟩
  rw [syntomicTwistRegulator, LinearMap.coe_comp, Function.comp_apply, hnum, map_zero]

/-- **Sharpness #1b (Singular Pole)**: `v ≠ 0` with `φ v = p^j • v` refutes `IsEulerRegularAt j`. -/
theorem not_isEulerRegularAt_of_eigenvalue {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    (M : CrystallinePhiModule K D) (j : ℕ) {v : D} (hv_ne : v ≠ 0)
    (hv : M.frobenius v = (M.primeUnit.val ^ j) • v) :
    eulerDenomEnd M j v = 0 ∧ ¬ M.IsEulerRegularAt j := by
  have hden : eulerDenomEnd M j v = 0 := by
    simp only [eulerDenomEnd, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
      LinearEquiv.coe_coe, hv, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul, sub_self]
  refine ⟨hden, fun hreg ↦ hv_ne (hreg.equiv.injective ?_)⟩
  rw [map_zero]
  exact hden

/-- Concrete singular crystalline module over `ℚ` at `p = 5` with `φ = 5 • id`. -/
def ratSingularFiveAtOne : CrystallinePhiModule ℚ ℚ :=
  rankOnePhiModule ℚ 5 (Units.mk0 5 (by norm_num)) rfl (Units.mk0 5 (by norm_num))

theorem not_isEulerRegularAt_ratSingularFiveAtOne :
    ¬ ratSingularFiveAtOne.IsEulerRegularAt 1 ∧ ¬ ratSingularFiveAtOne.IsSlopeRegular := by
  have hsing := not_isEulerRegularAt_of_eigenvalue ratSingularFiveAtOne 1
    (v := (1 : ℚ)) one_ne_zero (by
      simp only [ratSingularFiveAtOne, rankOnePhiModule, pow_one, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul])
  exact ⟨hsing.2, fun hslope ↦ hsing.2 (hslope 1 le_rfl)⟩

/-- **Sharpness #2 (Positive-Characteristic Factorial Obstruction)** in `ZMod p` for `j ≥ p + 1`. -/
theorem factorial_obstruction_zmod (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : p + 1 ≤ j) :
    ((j - 1).factorial : ZMod p) = 0 ∧ ¬ IsUnit (((j - 1).factorial : ZMod p)) ∧
    ∀ G : (ZMod p)⟦X⟧, PowerSeries.constantCoeff ((PowerSeries.derivative)^[j - 1] G) = 0 := by
  have hzero : ((j - 1).factorial : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos (by omega))
  refine ⟨hzero, ?_, fun G ↦ ?_⟩
  · rw [hzero]
    exact not_isUnit_zero
  · rw [PowerSeries.constantCoeff_iterate_derivative, hzero, zero_mul]

/-- Explicit characteristic-`5` counterexample at `j = 6` (`5! = 0` in `ZMod 5`) on `X^5`. -/
theorem zmod_five_weight_six_counterexample :
    ((6 - 1).factorial : ZMod 5) = 0 ∧
    PowerSeries.coeff 5 (PowerSeries.X ^ 5 : (ZMod 5)⟦X⟧) = 1 ∧ (1 : ZMod 5) ≠ 0 ∧
    PowerSeries.constantCoeff
      ((PowerSeries.derivative)^[6 - 1] (PowerSeries.X ^ 5 : (ZMod 5)⟦X⟧)) = 0 := by
  have h_fact : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hobs := @factorial_obstruction_zmod 5 h_fact 6 (by decide)
  exact ⟨hobs.1, PowerSeries.coeff_X_pow_self 5, one_ne_zero, hobs.2.2 (PowerSeries.X ^ 5)⟩

end NumberTheory.Iwasawa.KatoSyntomic.PerrinRiouSeries
