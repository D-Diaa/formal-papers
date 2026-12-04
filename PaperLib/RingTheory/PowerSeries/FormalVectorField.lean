module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal 1D Vector Fields, the Witt Lie Algebra, and the Vanishing-Order Filtration

This module develops the Lie algebra `PowerSeries.FormalVectorField R` of one-dimensional formal
vector fields `f(X) ∂_X` over a commutative ring `R`, its faithful Lie-algebra realization inside
`Derivation R R⟦X⟧ R⟦X⟧`, the Witt bracket on monomial vector fields, the canonical
vanishing-order filtration `F^p`, and order-resonance rigidity lemmas for eigenvectors of the
adjoint action.

Representing a formal vector field `v = f(X) ∂_X` by its coefficient power series `v.val : R⟦X⟧`,
the Wronskian bracket `⁅u, v⁆ = (u.val * d⁄dX v.val - v.val * d⁄dX u.val) ∂_X` defines a
`LieAlgebra R` structure embedded injectively into `Derivation R R⟦X⟧ R⟦X⟧` via
`v ↦ v.val • PowerSeries.derivative`. On monomial fields `monomial n r = r X^n ∂_X`, the bracket
recovers the Witt relation `⁅r X^p ∂_X, s X^q ∂_X⁆ = (q - p) r s X^{p + q - 1} ∂_X`. The
vanishing-order submodules `F^p = {v | ∀ n < p, v.coeff n = 0}` satisfy
`⁅F^p, F^q⁆ ⊆ F^{p + q - 1}` and `⁅F^p, F^p⁆ ⊆ F^{2 p}`, with leading bracket coefficient
`((q : ℤ) - (p : ℤ)) • (u.coeff p * v.coeff q)`. Over a ring without nonzero zero divisors, this
filtration forces every `ad u`-eigenvector with nonzero eigenvalue to vanish when `u ∈ F^2`, pins
down the eigenvalue of any nonzero eigenvector of `u ∈ F^1` in terms of its vanishing order, and
forbids two nonzero commuting eigenvectors of `u ∈ F^1` with distinct eigenvalues.

## Main declarations

* `PowerSeries.FormalVectorField`, `PowerSeries.FormalVectorField.ofPowerSeries`,
  `PowerSeries.FormalVectorField.coeff`, `PowerSeries.FormalVectorField.coeff_def`,
  `PowerSeries.FormalVectorField.instAddCommGroup`, `PowerSeries.FormalVectorField.instModule`,
  `PowerSeries.FormalVectorField.instLieRing`, `PowerSeries.FormalVectorField.instLieAlgebra`.
* `PowerSeries.FormalVectorField.toDerivation`, `PowerSeries.FormalVectorField.toDerivation_apply`,
  `PowerSeries.FormalVectorField.toDerivation_X`,
  `PowerSeries.FormalVectorField.toDerivation_injective`.
* `PowerSeries.FormalVectorField.monomial`, `PowerSeries.FormalVectorField.monomial_def`,
  `PowerSeries.FormalVectorField.coeff_monomial`,
  `PowerSeries.FormalVectorField.lie_monomial_monomial`,
  `PowerSeries.FormalVectorField.lie_monomial_zero_zero`.
* `PowerSeries.FormalVectorField.vanishingSubmodule`,
  `PowerSeries.FormalVectorField.mem_vanishingSubmodule_iff`,
  `PowerSeries.FormalVectorField.mem_vanishingSubmodule_iff_X_pow_dvd`,
  `PowerSeries.FormalVectorField.vanishingSubmodule_antitone`,
  `PowerSeries.FormalVectorField.vanishingSubmodule_zero`,
  `PowerSeries.FormalVectorField.lie_mem_vanishingSubmodule_of_mem`,
  `PowerSeries.FormalVectorField.coeff_lie_add_sub_one`,
  `PowerSeries.FormalVectorField.lie_mem_vanishingSubmodule_self`,
  `PowerSeries.FormalVectorField.vanishingLieSubalgebraOne`,
  `PowerSeries.FormalVectorField.vanishingLieIdeal`.
* `PowerSeries.FormalVectorField.exists_vanishing_and_coeff_ne_zero`,
  `PowerSeries.FormalVectorField.eq_zero_of_lie_eq_smul_of_mem_vanishing_two`,
  `PowerSeries.FormalVectorField.coeff_one_ne_zero_of_lie_eq_smul`,
  `PowerSeries.FormalVectorField.coeff_one_mul_order_sub_one_eq_of_lie_eq_smul`,
  `PowerSeries.FormalVectorField.eq_zero_or_eq_zero_of_lie_eq_zero_of_eigen`,
  `PowerSeries.FormalVectorField.order_eq_of_lie_eq_zero`.
* `PowerSeries.FormalVectorField.exists_ne_zero_lie_of_nontrivial`,
  `PowerSeries.FormalVectorField.exists_commuting_eigenvectors_of_eq_eigenvalue`,
  `PowerSeries.FormalVectorField.lie_monomial_one_three_zmod_two`.
-/

public section

namespace PowerSeries

/-- A one-dimensional formal vector field `f(X) ∂_X` over a commutative ring `R`, represented by
its formal power series coefficient `val : R⟦X⟧`. -/
@[ext]
structure FormalVectorField (R : Type*) [CommRing R] where
  /-- The underlying formal power series `f(X)` of the formal vector field `f(X) ∂_X`. -/
  val : R⟦X⟧

namespace FormalVectorField

section LieAlgebraStructure

variable {R : Type*} [CommRing R]

/-- The `n`-th power-series coefficient of a formal vector field `v = f(X) ∂_X`. -/
@[expose]
noncomputable def coeff (n : ℕ) (v : FormalVectorField R) : R :=
  PowerSeries.coeff n v.val

/-- Definitional expansion of `FormalVectorField.coeff`. -/
theorem coeff_def (n : ℕ) (v : FormalVectorField R) :
    v.coeff n = PowerSeries.coeff n v.val := rfl

/-- Two formal vector fields are equal iff all their power-series coefficients agree. -/
theorem ext_coeff {u v : FormalVectorField R} (h : ∀ n : ℕ, u.coeff n = v.coeff n) : u = v := by
  ext n
  exact h n

/-- Zero formal vector field `0 · ∂_X`. -/
noncomputable instance instZero : Zero (FormalVectorField R) := ⟨⟨0⟩⟩

/-- Addition of formal vector fields. -/
noncomputable instance instAdd : Add (FormalVectorField R) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

/-- Negation of formal vector fields. -/
noncomputable instance instNeg : Neg (FormalVectorField R) := ⟨fun v ↦ ⟨-v.val⟩⟩

/-- Subtraction of formal vector fields. -/
noncomputable instance instSub : Sub (FormalVectorField R) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

/-- Scalar multiplication of formal vector fields by `R`. -/
noncomputable instance instSMul : SMul R (FormalVectorField R) := ⟨fun r v ↦ ⟨r • v.val⟩⟩

@[simp, grind =]
theorem val_zero : (0 : FormalVectorField R).val = 0 := rfl

@[simp, grind =]
theorem val_add (u v : FormalVectorField R) : (u + v).val = u.val + v.val := rfl

@[simp, grind =]
theorem val_neg (v : FormalVectorField R) : (-v).val = -v.val := rfl

@[simp, grind =]
theorem val_sub (u v : FormalVectorField R) : (u - v).val = u.val - v.val := rfl

@[simp, grind =]
theorem val_smul (r : R) (v : FormalVectorField R) : (r • v).val = r • v.val := rfl

/-- Additive commutative group structure on `FormalVectorField R` transferred from `R⟦X⟧`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FormalVectorField R) where
  add_assoc u v w := FormalVectorField.ext <| add_assoc u.val v.val w.val
  zero_add v := FormalVectorField.ext <| zero_add v.val
  add_zero v := FormalVectorField.ext <| add_zero v.val
  nsmul n v := ⟨n • v.val⟩
  nsmul_zero v := FormalVectorField.ext <| zero_nsmul v.val
  nsmul_succ n v := FormalVectorField.ext <| succ_nsmul v.val n
  zsmul z v := ⟨z • v.val⟩
  zsmul_zero' v := FormalVectorField.ext <| zero_zsmul v.val
  zsmul_succ' n v := FormalVectorField.ext <| by
    change ((n.succ : ℕ) : ℤ) • v.val = (n : ℤ) • v.val + v.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n v := FormalVectorField.ext <| by
    change (Int.negSucc n) • v.val = -(((n.succ : ℕ) : ℤ) • v.val)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel v := FormalVectorField.ext <| neg_add_cancel v.val
  add_comm u v := FormalVectorField.ext <| add_comm u.val v.val
  sub_eq_add_neg u v := FormalVectorField.ext <| sub_eq_add_neg u.val v.val

@[simp, grind =]
theorem val_nsmul (n : ℕ) (v : FormalVectorField R) : (n • v).val = n • v.val := rfl

@[simp, grind =]
theorem val_zsmul (z : ℤ) (v : FormalVectorField R) : (z • v).val = z • v.val := rfl

/-- `R`-module structure on `FormalVectorField R` transferred from `R⟦X⟧`. -/
noncomputable instance instModule : Module R (FormalVectorField R) where
  one_smul v := FormalVectorField.ext <| one_smul R v.val
  mul_smul r s v := FormalVectorField.ext <| mul_smul r s v.val
  smul_zero r := FormalVectorField.ext <| smul_zero r
  smul_add r u v := FormalVectorField.ext <| smul_add r u.val v.val
  add_smul r s v := FormalVectorField.ext <| add_smul r s v.val
  zero_smul v := FormalVectorField.ext <| zero_smul R v.val

@[simp, grind =]
theorem coeff_zero (n : ℕ) : (0 : FormalVectorField R).coeff n = 0 := by
  simp [coeff_def]

@[simp, grind =]
theorem coeff_add (n : ℕ) (u v : FormalVectorField R) :
    (u + v).coeff n = u.coeff n + v.coeff n := by
  simp [coeff_def]

@[simp, grind =]
theorem coeff_neg (n : ℕ) (v : FormalVectorField R) : (-v).coeff n = -v.coeff n := by
  simp [coeff_def]

@[simp, grind =]
theorem coeff_sub (n : ℕ) (u v : FormalVectorField R) :
    (u - v).coeff n = u.coeff n - v.coeff n := by
  simp [coeff_def]

@[simp, grind =]
theorem coeff_smul (n : ℕ) (r : R) (v : FormalVectorField R) :
    (r • v).coeff n = r * v.coeff n := by
  simp [coeff_def]

@[simp, grind =]
theorem coeff_nsmul (n m : ℕ) (v : FormalVectorField R) :
    (m • v).coeff n = m • v.coeff n := by
  simp [coeff_def]

@[simp, grind =]
theorem coeff_zsmul (n : ℕ) (z : ℤ) (v : FormalVectorField R) :
    (z • v).coeff n = z • v.coeff n := by
  simp [coeff_def]

/-- The canonical `R`-linear isomorphism `f(X) ↦ f(X) ∂_X` from `R⟦X⟧` onto
`FormalVectorField R`. -/
@[expose]
noncomputable def ofPowerSeries : R⟦X⟧ ≃ₗ[R] FormalVectorField R where
  toFun := FormalVectorField.mk
  invFun := FormalVectorField.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `FormalVectorField.ofPowerSeries`. -/
theorem ofPowerSeries_def (f : R⟦X⟧) : ofPowerSeries f = ⟨f⟩ := rfl

@[simp, grind =]
theorem val_ofPowerSeries (f : R⟦X⟧) : (ofPowerSeries f).val = f := rfl

@[simp, grind =]
theorem ofPowerSeries_symm_apply (v : FormalVectorField R) :
    (ofPowerSeries (R := R)).symm v = v.val := rfl

@[simp, grind =]
theorem coeff_ofPowerSeries (n : ℕ) (f : R⟦X⟧) :
    (ofPowerSeries f).coeff n = PowerSeries.coeff n f := rfl

/-- The Wronskian Lie bracket `⁅f ∂_X, g ∂_X⁆ = (f g' - g f') ∂_X` on formal vector fields. -/
noncomputable instance instBracket : Bracket (FormalVectorField R) (FormalVectorField R) :=
  ⟨fun u v ↦ ⟨u.val * PowerSeries.derivative v.val - v.val * PowerSeries.derivative u.val⟩⟩

/-- Coefficient power series of the Wronskian Lie bracket. -/
@[simp, grind =]
theorem val_lie (u v : FormalVectorField R) :
    ⁅u, v⁆.val = u.val * PowerSeries.derivative v.val - v.val * PowerSeries.derivative u.val := rfl

/-- Lie ring structure on `FormalVectorField R` under the Wronskian bracket. -/
noncomputable instance instLieRing : LieRing (FormalVectorField R) where
  add_lie u v w := FormalVectorField.ext <| by
    simp only [val_lie, val_add, map_add]
    ring
  lie_add u v w := FormalVectorField.ext <| by
    simp only [val_lie, val_add, map_add]
    ring
  lie_self v := FormalVectorField.ext <| by
    simp only [val_lie, val_zero, sub_self]
  leibniz_lie u v w := FormalVectorField.ext <| by
    simp only [val_lie, val_add, map_sub, Derivation.leibniz, smul_eq_mul]
    ring

/-- Lie algebra structure on `FormalVectorField R` over `R`. -/
noncomputable instance instLieAlgebra : LieAlgebra R (FormalVectorField R) where
  lie_smul r u v := FormalVectorField.ext <| by
    simp only [val_lie, val_smul, Derivation.map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The canonical Lie algebra embedding `f(X) ∂_X ↦ (h ↦ f(X) h'(X))` of formal vector fields
into `R`-derivations of `R⟦X⟧`. -/
@[expose]
noncomputable def toDerivation : FormalVectorField R →ₗ⁅R⁆ Derivation R R⟦X⟧ R⟦X⟧ where
  toFun v := v.val • PowerSeries.derivative
  map_add' u v := by
    apply Derivation.ext
    intro h
    simp only [val_add, add_apply, smul_apply, smul_eq_mul, add_mul]
  map_smul' r v := by
    apply Derivation.ext
    intro h
    simp only [val_smul, RingHom.id_apply, smul_apply, smul_eq_mul, smul_mul_assoc]
  map_lie' {u v} := by
    apply Derivation.ext
    intro h
    simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul, val_lie, Derivation.leibniz]
    ring

/-- Definitional expansion of `FormalVectorField.toDerivation`. -/
theorem toDerivation_def (v : FormalVectorField R) :
    v.toDerivation = v.val • PowerSeries.derivative := rfl

/-- Evaluation of `v.toDerivation` on a formal power series `h`. -/
@[simp, grind =]
theorem toDerivation_apply (v : FormalVectorField R) (h : R⟦X⟧) :
    v.toDerivation h = v.val * PowerSeries.derivative h := rfl

/-- Evaluating `v.toDerivation` at the indeterminate `X` recovers `v.val`. -/
theorem toDerivation_X (v : FormalVectorField R) :
    v.toDerivation (PowerSeries.X : R⟦X⟧) = v.val := by
  rw [toDerivation_apply, PowerSeries.derivative_X, mul_one]

/-- The Lie algebra homomorphism `FormalVectorField.toDerivation` is injective. -/
theorem toDerivation_injective : Function.Injective (toDerivation (R := R)) := fun u v h ↦ by
  have hx := congrArg (fun d : Derivation R R⟦X⟧ R⟦X⟧ ↦ d (PowerSeries.X : R⟦X⟧)) h
  simpa only [toDerivation_X] using FormalVectorField.ext hx

/-- The monomial formal vector field `r X^n ∂_X`. -/
@[expose]
noncomputable def monomial (n : ℕ) (r : R) : FormalVectorField R :=
  ⟨PowerSeries.monomial n r⟩

/-- Definitional expansion of `FormalVectorField.monomial`. -/
theorem monomial_def (n : ℕ) (r : R) : monomial n r = ⟨PowerSeries.monomial n r⟩ := rfl

@[simp, grind =]
theorem val_monomial (n : ℕ) (r : R) : (monomial n r).val = PowerSeries.monomial n r := rfl

@[simp, grind =]
theorem coeff_monomial (m n : ℕ) (r : R) :
    (monomial n r).coeff m = if m = n then r else 0 := by
  rw [coeff_def, val_monomial, PowerSeries.coeff_monomial]

@[simp]
theorem monomial_zero (n : ℕ) : monomial n (0 : R) = 0 := by
  apply FormalVectorField.ext
  simp

/-- Monomial vector fields are additive in the scalar coefficient. -/
theorem monomial_add (n : ℕ) (a b : R) :
    monomial n (a + b) = monomial n a + monomial n b := by
  apply FormalVectorField.ext
  simp [map_add]

/-- Monomial vector fields are `R`-linear in the scalar coefficient. -/
theorem monomial_smul (n : ℕ) (c r : R) :
    monomial n (c * r) = c • monomial n r := by
  ext k
  simp only [val_monomial, val_smul, PowerSeries.coeff_monomial, PowerSeries.coeff_smul,
    smul_eq_mul, mul_ite, mul_zero]

private lemma derivative_monomial (n : ℕ) (a : R) :
    PowerSeries.derivative (PowerSeries.monomial n a) =
      if n = 0 then 0 else PowerSeries.monomial (n - 1) ((n : R) * a) := by
  cases n with
  | zero =>
    simp [PowerSeries.monomial_zero_eq_C_apply]
  | succ m =>
    ext k
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_derivative,
      PowerSeries.coeff_monomial]
    split_ifs with h1 h2
    · rw [h2]; push_cast; ring
    · omega
    · omega
    · simp

/-- The Witt Lie bracket on monomial formal vector fields:
`⁅a X^p ∂_X, b X^q ∂_X⁆ = ((q : ℤ) - (p : ℤ)) • (a * b) X^{p + q - 1} ∂_X` for all `p, q : ℕ`. -/
theorem lie_monomial_monomial (p q : ℕ) (a b : R) :
    ⁅monomial p a, monomial q b⁆ =
      monomial (p + q - 1) (((q : ℤ) - (p : ℤ)) • (a * b)) := by
  ext k
  simp only [val_lie, val_monomial, derivative_monomial]
  cases p with
  | zero =>
    cases q with
    | zero => simp
    | succ q' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel,
        PowerSeries.monomial_mul_monomial, mul_zero, sub_zero, Nat.cast_zero,
        zsmul_eq_mul, PowerSeries.coeff_monomial]
      split_ifs
      · push_cast; ring
      · rfl
  | succ p' =>
    cases q with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, zero_add, Nat.add_sub_cancel,
        PowerSeries.monomial_mul_monomial, mul_zero, zero_sub, Nat.cast_zero,
        zsmul_eq_mul, map_neg, PowerSeries.coeff_monomial]
      split_ifs
      · push_cast; ring
      · simp
    | succ q' =>
      have hidx : p' + 1 + q' = q' + 1 + p' := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        PowerSeries.monomial_mul_monomial, map_sub, PowerSeries.coeff_monomial,
        show p' + 1 + (q' + 1) - 1 = p' + 1 + q' by omega, hidx, zsmul_eq_mul]
      split_ifs
      · push_cast; ring
      · simp

/-- Constant formal vector fields commute: `⁅a ∂_X, b ∂_X⁆ = 0`. -/
@[simp]
theorem lie_monomial_zero_zero (a b : R) :
    ⁅monomial 0 a, monomial 0 b⁆ = 0 := by
  rw [lie_monomial_monomial]
  simp

end LieAlgebraStructure

section VanishingFiltration

variable {R : Type*} [CommRing R]

variable (R) in
/-- The `p`-th stage `F^p` of the canonical vanishing-order filtration on `FormalVectorField R`,
consisting of formal vector fields `f(X) ∂_X` whose coefficients of degree `< p` vanish. -/
@[expose]
noncomputable def vanishingSubmodule (p : ℕ) : Submodule R (FormalVectorField R) where
  carrier := {v | ∀ n < p, v.coeff n = 0}
  zero_mem' n _ := coeff_zero n
  add_mem' {u v} hu hv n hn := by rw [coeff_add, hu n hn, hv n hn, add_zero]
  smul_mem' r {v} hv n hn := by rw [coeff_smul, hv n hn, mul_zero]

/-- Membership in the `p`-th vanishing-order filtration submodule `F^p`. -/
theorem mem_vanishingSubmodule_iff {p : ℕ} {v : FormalVectorField R} :
    v ∈ vanishingSubmodule R p ↔ ∀ n < p, v.coeff n = 0 := Iff.rfl

/-- Characterization of `F^p` by divisibility by `X ^ p` in `R⟦X⟧`. -/
theorem mem_vanishingSubmodule_iff_X_pow_dvd {p : ℕ} {v : FormalVectorField R} :
    v ∈ vanishingSubmodule R p ↔ (PowerSeries.X : R⟦X⟧) ^ p ∣ v.val := by
  rw [mem_vanishingSubmodule_iff, PowerSeries.X_pow_dvd_iff]
  rfl

/-- Step characterization of the vanishing filtration: `v ∈ F^{p + 1}` iff `v ∈ F^p` and
`v.coeff p = 0`. -/
theorem mem_vanishingSubmodule_succ_iff {p : ℕ} {v : FormalVectorField R} :
    v ∈ vanishingSubmodule R (p + 1) ↔ v ∈ vanishingSubmodule R p ∧ v.coeff p = 0 := by
  simp only [mem_vanishingSubmodule_iff]
  refine ⟨fun h ↦ ⟨fun n hn ↦ h n (Nat.lt_succ_of_lt hn), h p (Nat.lt_succ_self p)⟩,
    fun ⟨hp, hpeq⟩ n hn ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
  · exact hp n hlt
  · exact hpeq

/-- A formal vector field belongs to `F^1` iff its constant coefficient vanishes. -/
theorem mem_vanishingSubmodule_one_iff {v : FormalVectorField R} :
    v ∈ vanishingSubmodule R 1 ↔ v.coeff 0 = 0 := by
  simp only [mem_vanishingSubmodule_iff, Nat.lt_one_iff, forall_eq]

/-- The vanishing-order filtration `p ↦ F^p` is antitone. -/
theorem vanishingSubmodule_antitone : Antitone (vanishingSubmodule R) :=
  fun _ _ hpq _ hv n hn ↦ hv n (lt_of_lt_of_le hn hpq)

/-- The zeroth stage `F^0` of the vanishing-order filtration is the entire module. -/
@[simp]
theorem vanishingSubmodule_zero : vanishingSubmodule R 0 = ⊤ := by
  ext v
  simp [mem_vanishingSubmodule_iff]

/-- A monomial vector field `r X^n ∂_X` belongs to `F^p` iff `p ≤ n` or `r = 0`. -/
theorem monomial_mem_vanishingSubmodule_iff {p n : ℕ} {r : R} :
    monomial n r ∈ vanishingSubmodule R p ↔ p ≤ n ∨ r = 0 := by
  simp only [mem_vanishingSubmodule_iff, coeff_monomial]
  constructor
  · intro h
    by_cases hpn : p ≤ n
    · exact Or.inl hpn
    · right
      have hlt : n < p := Nat.lt_of_not_ge hpn
      simpa using h n hlt
  · rintro (hpn | rfl) m hm
    · exact ite_eq_right (by omega)
    · simp

/-- Any monomial vector field `r X^n ∂_X` with `p ≤ n` belongs to `F^p`. -/
theorem monomial_mem_vanishingSubmodule {p n : ℕ} (h : p ≤ n) (r : R) :
    monomial n r ∈ vanishingSubmodule R p :=
  monomial_mem_vanishingSubmodule_iff.mpr (Or.inl h)

private lemma coeff_mul_derivative_eq_zero_of_lt {p q n : ℕ} {u v : FormalVectorField R}
    (hu : u ∈ vanishingSubmodule R p) (hv : v ∈ vanishingSubmodule R q) (hn : n + 1 < p + q) :
    PowerSeries.coeff n (u.val * PowerSeries.derivative v.val) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rw [PowerSeries.coeff_derivative]
  by_cases hi : ij.1 < p
  · have h0 : PowerSeries.coeff ij.1 u.val = 0 := hu ij.1 hi
    rw [h0, zero_mul]
  · have hj : ij.2 + 1 < q := by omega
    have h0 : PowerSeries.coeff (ij.2 + 1) v.val = 0 := hv (ij.2 + 1) hj
    rw [h0, zero_mul, mul_zero]

private lemma coeff_mul_derivative_add_sub_one {p q : ℕ} (hpq : 1 ≤ p + q)
    {u v : FormalVectorField R} (hu : u ∈ vanishingSubmodule R p)
    (hv : v ∈ vanishingSubmodule R q) :
    PowerSeries.coeff (p + q - 1) (u.val * PowerSeries.derivative v.val) =
      (q : R) * (u.coeff p * v.coeff q) := by
  cases q with
  | zero =>
    have hp : 1 ≤ p := by omega
    rw [Nat.cast_zero, zero_mul, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = p + 0 - 1 := Finset.mem_antidiagonal.mp hij
    have hi : ij.1 < p := by omega
    have h0 : PowerSeries.coeff ij.1 u.val = 0 := hu ij.1 hi
    rw [h0, zero_mul]
  | succ q' =>
    have hidx : p + (q' + 1) - 1 = p + q' := by omega
    rw [hidx, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (p, q')]
    · rw [PowerSeries.coeff_derivative]
      simp only [coeff_def, Nat.cast_add, Nat.cast_one]
      ring
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = p + q' := Finset.mem_antidiagonal.mp hij
      rw [PowerSeries.coeff_derivative]
      by_cases hi : ij.1 < p
      · have h0 : PowerSeries.coeff ij.1 u.val = 0 := hu ij.1 hi
        rw [h0, zero_mul]
      · have hj : ij.2 + 1 < q' + 1 := by
          rcases lt_or_eq_of_le (Nat.le_of_not_lt hi) with hgt | heq
          · omega
          · exfalso
            apply hne
            exact Prod.ext heq.symm (by omega)
        have h0 : PowerSeries.coeff (ij.2 + 1) v.val = 0 := hv (ij.2 + 1) hj
        rw [h0, zero_mul, mul_zero]
    · intro hmem
      have hmem' : (p, q') ∈ Finset.antidiagonal (p + q') := Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem' hmem

/-- Filtration compatibility of the Lie bracket: `⁅F^p, F^q⁆ ⊆ F^{p + q - 1}` for all
`p, q : ℕ`. -/
theorem lie_mem_vanishingSubmodule_of_mem {p q : ℕ} {u v : FormalVectorField R}
    (hu : u ∈ vanishingSubmodule R p) (hv : v ∈ vanishingSubmodule R q) :
    ⁅u, v⁆ ∈ vanishingSubmodule R (p + q - 1) := by
  intro n hn
  have hn1 : n + 1 < p + q := by omega
  rw [coeff_def, val_lie, map_sub,
    coeff_mul_derivative_eq_zero_of_lt hu hv hn1,
    coeff_mul_derivative_eq_zero_of_lt hv hu (by omega), sub_zero]

/-- Leading bracket coefficient formula for filtered formal vector fields: if `u ∈ F^p`, `v ∈ F^q`,
and `1 ≤ p + q`, then `⁅u, v⁆.coeff (p + q - 1) = ((q : ℤ) - (p : ℤ)) • (u.coeff p * v.coeff q)`. -/
theorem coeff_lie_add_sub_one {p q : ℕ} (hpq : 1 ≤ p + q) {u v : FormalVectorField R}
    (hu : u ∈ vanishingSubmodule R p) (hv : v ∈ vanishingSubmodule R q) :
    ⁅u, v⁆.coeff (p + q - 1) = ((q : ℤ) - (p : ℤ)) • (u.coeff p * v.coeff q) := by
  rw [coeff_def, val_lie, map_sub,
    coeff_mul_derivative_add_sub_one hpq hu hv,
    show p + q - 1 = q + p - 1 by omega,
    coeff_mul_derivative_add_sub_one (by omega) hv hu,
    zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

/-- Self-filtration bracket cancellation: if `u, v ∈ F^p`, then `⁅u, v⁆ ∈ F^{2 p}` (the degree
`2 p - 1` leading coefficient cancels because `p - p = 0`). -/
theorem lie_mem_vanishingSubmodule_self {p : ℕ} {u v : FormalVectorField R}
    (hu : u ∈ vanishingSubmodule R p) (hv : v ∈ vanishingSubmodule R p) :
    ⁅u, v⁆ ∈ vanishingSubmodule R (2 * p) := by
  cases p with
  | zero =>
    simp
  | succ p' =>
    have hprev : ⁅u, v⁆ ∈ vanishingSubmodule R (2 * p' + 1) := by
      simpa [show p' + 1 + (p' + 1) - 1 = 2 * p' + 1 by omega] using
        lie_mem_vanishingSubmodule_of_mem hu hv
    have hlead : ⁅u, v⁆.coeff (2 * p' + 1) = 0 := by
      have h := coeff_lie_add_sub_one (p := p' + 1) (q := p' + 1) (by omega) hu hv
      simpa [show p' + 1 + (p' + 1) - 1 = 2 * p' + 1 by omega] using h
    have hsucc : ⁅u, v⁆ ∈ vanishingSubmodule R (2 * p' + 1 + 1) :=
      mem_vanishingSubmodule_succ_iff.mpr ⟨hprev, hlead⟩
    simpa [show 2 * (p' + 1) = 2 * p' + 1 + 1 by omega] using hsucc

/-- Every filtration stage `F^p` (`1 ≤ p`) is preserved under the adjoint action of `F^1`. -/
theorem lie_mem_vanishingSubmodule_of_mem_one {p : ℕ} (hp : 1 ≤ p) {u v : FormalVectorField R}
    (hu : u ∈ vanishingSubmodule R 1) (hv : v ∈ vanishingSubmodule R p) :
    ⁅u, v⁆ ∈ vanishingSubmodule R p := by
  simpa [show 1 + p - 1 = p by omega] using lie_mem_vanishingSubmodule_of_mem hu hv

variable (R) in
/-- The Lie subalgebra `F^1` of formal vector fields vanishing at the origin (`v.coeff 0 = 0`). -/
@[expose]
noncomputable def vanishingLieSubalgebraOne : LieSubalgebra R (FormalVectorField R) where
  toSubmodule := vanishingSubmodule R 1
  lie_mem' hu hv := lie_mem_vanishingSubmodule_of_mem_one (le_refl 1) hu hv

/-- Membership in `vanishingLieSubalgebraOne R` holds iff the constant coefficient vanishes. -/
@[simp, grind =]
theorem mem_vanishingLieSubalgebraOne_iff {v : FormalVectorField R} :
    v ∈ vanishingLieSubalgebraOne R ↔ v.coeff 0 = 0 :=
  mem_vanishingSubmodule_one_iff

variable (R) in
/-- For every `p ≥ 1`, the `p`-th vanishing-order filtration stage `F^p` forms a Lie ideal of the
Lie subalgebra `F^1` (`vanishingLieSubalgebraOne R`). -/
@[expose]
noncomputable def vanishingLieIdeal (p : ℕ) (hp : 1 ≤ p) :
    LieIdeal R (vanishingLieSubalgebraOne R) where
  carrier := {v : vanishingLieSubalgebraOne R | (v : FormalVectorField R) ∈ vanishingSubmodule R p}
  zero_mem' := (vanishingSubmodule R p).zero_mem
  add_mem' hu hv := (vanishingSubmodule R p).add_mem hu hv
  smul_mem' r _ hv := (vanishingSubmodule R p).smul_mem r hv
  lie_mem {u _} hv :=
    lie_mem_vanishingSubmodule_of_mem_one hp
      (mem_vanishingSubmodule_one_iff.mpr (mem_vanishingLieSubalgebraOne_iff.mp u.2)) hv

/-- Membership in `vanishingLieIdeal R p hp` in terms of coefficient vanishing. -/
theorem mem_vanishingLieIdeal_iff {p : ℕ} (hp : 1 ≤ p) {v : vanishingLieSubalgebraOne R} :
    v ∈ vanishingLieIdeal R p hp ↔ ∀ n < p, (v : FormalVectorField R).coeff n = 0 := Iff.rfl

/-- Membership in `vanishingLieIdeal R p hp` agrees with membership in `vanishingSubmodule R p`. -/
theorem mem_vanishingLieIdeal_iff_mem_vanishingSubmodule {p : ℕ} (hp : 1 ≤ p)
    {v : vanishingLieSubalgebraOne R} :
    v ∈ vanishingLieIdeal R p hp ↔ (v : FormalVectorField R) ∈ vanishingSubmodule R p := Iff.rfl

end VanishingFiltration

section OrderResonance

variable {R : Type*} [CommRing R]

/-- Every nonzero formal vector field has a minimal index `q` with nonzero `q`-th coefficient
(i.e. `v ∈ F^q` and `v.coeff q ≠ 0`). -/
theorem exists_vanishing_and_coeff_ne_zero {v : FormalVectorField R} (hv : v ≠ 0) :
    ∃ q : ℕ, v ∈ vanishingSubmodule R q ∧ v.coeff q ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, v.coeff n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (ext_coeff fun n ↦ by simpa using hall n)
  refine ⟨Nat.find hex, fun n hn ↦ ?_, Nat.find_spec hex⟩
  by_contra hne
  exact Nat.find_min hex hn hne

/-- Over a commutative ring without nonzero zero divisors, a formal vector field `u ∈ F^2` admits
no nonzero `ad u`-eigenvector with nonzero eigenvalue. -/
theorem eq_zero_of_lie_eq_smul_of_mem_vanishing_two [NoZeroDivisors R]
    {u v : FormalVectorField R} {c : R}
    (hu : u ∈ vanishingSubmodule R 2) (hc : c ≠ 0) (hlie : ⁅u, v⁆ = c • v) :
    v = 0 := by
  refine ext_coeff fun n ↦ ?_
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hv : v ∈ vanishingSubmodule R n := fun k hk ↦ ih k hk
    have hmem : ⁅u, v⁆ ∈ vanishingSubmodule R (n + 1) := by
      simpa [show 2 + n - 1 = n + 1 by omega] using lie_mem_vanishingSubmodule_of_mem hu hv
    have h0 : ⁅u, v⁆.coeff n = 0 := hmem n (Nat.lt_succ_self n)
    rw [hlie, coeff_smul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc

/-- Over a commutative ring without nonzero zero divisors, if `u ∈ F^1` has a nonzero
`ad u`-eigenvector with nonzero eigenvalue, then its linear coefficient `u.coeff 1` is nonzero. -/
theorem coeff_one_ne_zero_of_lie_eq_smul [NoZeroDivisors R]
    {u v : FormalVectorField R} {c : R}
    (hu : u ∈ vanishingSubmodule R 1) (hc : c ≠ 0) (hv : v ≠ 0) (hlie : ⁅u, v⁆ = c • v) :
    u.coeff 1 ≠ 0 := by
  intro hu1
  have hu2 : u ∈ vanishingSubmodule R 2 := mem_vanishingSubmodule_succ_iff.mpr ⟨hu, hu1⟩
  exact hv (eq_zero_of_lie_eq_smul_of_mem_vanishing_two hu2 hc hlie)

/-- Order-resonance identity: over a commutative ring without nonzero zero divisors, if `u ∈ F^1`,
`⁅u, v⁆ = c • v`, and `v` has vanishing order `q` (`v ∈ F^q` with `v.coeff q ≠ 0`), then
`((q : ℤ) - 1) • u.coeff 1 = c`. -/
theorem coeff_one_mul_order_sub_one_eq_of_lie_eq_smul [NoZeroDivisors R]
    {u v : FormalVectorField R} {c : R} {q : ℕ}
    (hu : u ∈ vanishingSubmodule R 1) (hlie : ⁅u, v⁆ = c • v)
    (hv : v ∈ vanishingSubmodule R q) (hvq : v.coeff q ≠ 0) :
    ((q : ℤ) - 1) • u.coeff 1 = c := by
  have hlead : ⁅u, v⁆.coeff q = ((q : ℤ) - 1) • (u.coeff 1 * v.coeff q) := by
    simpa [show 1 + q - 1 = q by omega] using
      coeff_lie_add_sub_one (p := 1) (q := q) (by omega) hu hv
  rw [hlie, coeff_smul, zsmul_eq_mul] at hlead
  have hsub : (c - ((q : ℤ) - 1) • u.coeff 1) * v.coeff q = 0 := by
    rw [zsmul_eq_mul, sub_mul, mul_assoc, ← hlead, sub_self]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hvq)).symm

/-- Commuting-eigenvector rigidity: over a commutative ring without nonzero zero divisors, if
`u ∈ F^1` has two commuting `ad u`-eigenvectors `v₁, v₂` with distinct eigenvalues `c₁ ≠ c₂`, then
at least one of `v₁` or `v₂` is zero. -/
theorem eq_zero_or_eq_zero_of_lie_eq_zero_of_eigen [NoZeroDivisors R]
    {u v₁ v₂ : FormalVectorField R} {c₁ c₂ : R}
    (hu : u ∈ vanishingSubmodule R 1)
    (h₁ : ⁅u, v₁⁆ = c₁ • v₁) (h₂ : ⁅u, v₂⁆ = c₂ • v₂)
    (h₁₂ : ⁅v₁, v₂⁆ = 0) (hc : c₁ ≠ c₂) :
    v₁ = 0 ∨ v₂ = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hv₁, hv₂⟩ := hne
  obtain ⟨q₁, hq₁_mem, hq₁_ne⟩ := exists_vanishing_and_coeff_ne_zero hv₁
  obtain ⟨q₂, hq₂_mem, hq₂_ne⟩ := exists_vanishing_and_coeff_ne_zero hv₂
  have he₁ : ((q₁ : ℤ) - 1) • u.coeff 1 = c₁ :=
    coeff_one_mul_order_sub_one_eq_of_lie_eq_smul hu h₁ hq₁_mem hq₁_ne
  have he₂ : ((q₂ : ℤ) - 1) • u.coeff 1 = c₂ :=
    coeff_one_mul_order_sub_one_eq_of_lie_eq_smul hu h₂ hq₂_mem hq₂_ne
  have hdiff_ne : (((q₂ : ℤ) - (q₁ : ℤ) : ℤ) : R) ≠ 0 := by
    intro hzero
    apply hc
    have hsub : c₂ - c₁ = ((q₂ : ℤ) - (q₁ : ℤ)) • u.coeff 1 := by
      rw [← he₁, ← he₂, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    rw [zsmul_eq_mul, hzero, zero_mul] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have hq_ne : q₁ ≠ q₂ := by
    rintro rfl
    apply hdiff_ne
    simp
  have hlead := coeff_lie_add_sub_one (by omega : 1 ≤ q₁ + q₂) hq₁_mem hq₂_mem
  rw [h₁₂, coeff_zero, zsmul_eq_mul] at hlead
  exact mul_ne_zero hdiff_ne (mul_ne_zero hq₁_ne hq₂_ne) hlead.symm

/-- In characteristic zero without nonzero zero divisors, any two commuting nonzero formal vector
fields have the same vanishing order. -/
theorem order_eq_of_lie_eq_zero [NoZeroDivisors R] [CharZero R]
    {v₁ v₂ : FormalVectorField R} {q₁ q₂ : ℕ}
    (h₁₂ : ⁅v₁, v₂⁆ = 0)
    (hv₁ : v₁ ∈ vanishingSubmodule R q₁) (hq₁ : v₁.coeff q₁ ≠ 0)
    (hv₂ : v₂ ∈ vanishingSubmodule R q₂) (hq₂ : v₂.coeff q₂ ≠ 0) :
    q₁ = q₂ := by
  by_contra hne
  have hlead := coeff_lie_add_sub_one (by omega : 1 ≤ q₁ + q₂) hv₁ hv₂
  rw [h₁₂, coeff_zero, zsmul_eq_mul] at hlead
  have hdiff_ne : (((q₂ : ℤ) - (q₁ : ℤ) : ℤ) : R) ≠ 0 :=
    Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega))
  exact mul_ne_zero hdiff_ne (mul_ne_zero hq₁ hq₂) hlead.symm

end OrderResonance

section Witnesses

/-- Over any nontrivial commutative ring `R`, `FormalVectorField R` is non-abelian:
`⁅X ∂_X, X^2 ∂_X⁆ = X^2 ∂_X ≠ 0`. -/
theorem exists_ne_zero_lie_of_nontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ u v : FormalVectorField R, ⁅u, v⁆ ≠ 0 := by
  refine ⟨monomial 1 1, monomial 2 1, fun h ↦ one_ne_zero (α := R) ?_⟩
  have h2 := congrArg (coeff 2) h
  rw [lie_monomial_monomial] at h2
  simp at h2

/-- Over any nontrivial commutative ring `R`, every filtration stage `F^p` is nontrivial, and for
`1 ≤ p` it is a proper submodule of `FormalVectorField R`. -/
theorem exists_mem_and_not_mem_vanishingSubmodule {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} (hp : 1 ≤ p) :
    (∃ v : FormalVectorField R, v ≠ 0 ∧ v ∈ vanishingSubmodule R p) ∧
    (∃ w : FormalVectorField R, w ∉ vanishingSubmodule R p) := by
  refine ⟨⟨monomial p 1, ?_, monomial_mem_vanishingSubmodule (le_refl p) 1⟩,
    ⟨monomial 0 1, ?_⟩⟩
  · intro h
    have hp0 := congrArg (coeff p) h
    simp at hp0
  · rw [monomial_mem_vanishingSubmodule_iff]
    push Not
    exact ⟨by omega, one_ne_zero⟩

/-- Sharpness witness for `eq_zero_or_eq_zero_of_lie_eq_zero_of_eigen`: when the eigenvalues
coincide (`c₁ = c₂ = 1`), `u = X ∂_X ∈ F^1` admits nonzero commuting eigenvectors
`v₁ = v₂ = X^2 ∂_X ∈ F^1` over every nontrivial commutative ring `R`. -/
theorem exists_commuting_eigenvectors_of_eq_eigenvalue {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ u v₁ v₂ : FormalVectorField R, ∃ c : R,
      u ∈ vanishingSubmodule R 1 ∧ v₁ ∈ vanishingSubmodule R 1 ∧ v₂ ∈ vanishingSubmodule R 1 ∧
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ ⁅u, v₁⁆ = c • v₁ ∧ ⁅u, v₂⁆ = c • v₂ ∧ ⁅v₁, v₂⁆ = 0 := by
  refine ⟨monomial 1 1, monomial 2 1, monomial 2 1, 1,
    monomial_mem_vanishingSubmodule (le_refl 1) 1,
    monomial_mem_vanishingSubmodule (by omega) 1,
    monomial_mem_vanishingSubmodule (by omega) 1,
    ?_, ?_, ?_, ?_, lie_self _⟩
  · intro h
    have h2 := congrArg (coeff 2) h
    simp at h2
  · intro h
    have h2 := congrArg (coeff 2) h
    simp at h2
  · rw [lie_monomial_monomial, one_smul]
    norm_num
  · rw [lie_monomial_monomial, one_smul]
    norm_num

/-- Sharpness witness for `order_eq_of_lie_eq_zero`: in characteristic `2` (over `ZMod 2`),
`X ∂_X` and `X^3 ∂_X` commute despite having distinct vanishing orders `1 ≠ 3`. -/
theorem lie_monomial_one_three_zmod_two :
    ⁅monomial (R := ZMod 2) 1 1, monomial (R := ZMod 2) 3 1⁆ = 0 := by
  rw [lie_monomial_monomial]
  have h2 : (((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) • ((1 : ZMod 2) * 1) = 0 := by decide
  rw [h2, monomial_zero]

end Witnesses

end FormalVectorField

end PowerSeries
